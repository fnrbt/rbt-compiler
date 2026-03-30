module Js.Compile.BaselineJIT2

open System
open System.Collections.Generic
open Js.Compile.BaselineIR
open Js.Lang.Parser
open Js.Runtime.HostInterop
open Js.Runtime.HostInteropRegistry
open Js.Runtime.HostObjectRegistry

/// Baseline-v2 entry point scaffold.
/// Contract:
/// - input is BaselineIR.Program, not JsIR
/// - names are already resolved to locals/captures/globals
/// - lexical scope layout is explicit
/// - codegen should be mechanical and near-linear
///
/// This module is intentionally not wired into execution yet.

let lowerProgram (program: Js.Lang.Ast.Program) : Program =
    let resolved = Js.Compile.BaselineResolve.compileProgram program
    Js.Compile.BaselineValidate.validateProgram resolved
    resolved

let lowerProgramText (program: Js.Lang.Ast.Program) : string =
    program |> lowerProgram |> Js.Compile.BaselineIR.Pretty.program

let lowerSourceText (source: string) : string =
    source |> parse |> lowerProgramText

exception UnsupportedBaselineExec of string

let private unsupportedExec fmt =
    Printf.ksprintf (UnsupportedBaselineExec >> raise) fmt

type ExecFrame = {
    Scope: ScopeLayout
    Parent: ExecFrame option
    Locals: ExecValue array
    ThisValue: ExecValue
}

and ExecClosure = {
    Fn: FunctionDef
    ParentFrame: ExecFrame option
}

and ExecObject = {
    Props: Dictionary<string, ExecValue>
}

and ExecArray = {
    Items: ResizeArray<ExecValue>
    Props: Dictionary<string, ExecValue>
}

and ExecNativeFunction = HostCallable<ExecValue>

and ExecNativeObject = HostObject<ExecValue>

and ExecValue =
    | EUndefined
    | ENull
    | EBool of bool
    | ENumber of float
    | EString of string
    | EClosure of ExecClosure
    | EObject of ExecObject
    | EArray of ExecArray
    | ENativeFn of ExecNativeFunction
    | ENativeObj of ExecNativeObject

exception ExecThrow of ExecValue

module ExecValue =
    let toDebugString = function
        | EUndefined -> "undefined"
        | ENull -> "null"
        | EBool false -> "false"
        | EBool true -> "true"
        | ENumber n when Double.IsNaN n -> "NaN"
        | ENumber n -> string n
        | EString s -> sprintf "%A" s
        | EClosure closure -> sprintf "<function %s>" (closure.Fn.Name |> Option.defaultValue "<anon>")
        | EObject _ -> "<object>"
        | EArray arr -> sprintf "<array len=%d>" arr.Items.Count
        | ENativeFn fn -> sprintf "<native-function %s>" (fn.Name |> Option.defaultValue "<anon>")
        | ENativeObj obj -> sprintf "<native-object %s>" (obj.Name |> Option.defaultValue "<anon>")

    let isTruthy = function
        | EUndefined
        | ENull -> false
        | EBool b -> b
        | ENumber n -> not (n = 0.0 || Double.IsNaN n)
        | EString s -> s <> ""
        | EClosure _ -> true
        | EObject _
        | EArray _
        | ENativeFn _
        | ENativeObj _ -> true

    let typeofString = function
        | EUndefined -> "undefined"
        | ENull -> "object"
        | EBool _ -> "boolean"
        | ENumber _ -> "number"
        | EString _ -> "string"
        | EClosure _ -> "function"
        | EObject _
        | EArray _ -> "object"
        | ENativeFn _ -> "function"
        | ENativeObj _ -> "object"

    let strictEq a b =
        match a, b with
        | EUndefined, EUndefined
        | ENull, ENull -> true
        | EBool x, EBool y -> x = y
        | ENumber x, ENumber y -> x = y
        | EString x, EString y -> x = y
        | EClosure x, EClosure y -> obj.ReferenceEquals(x, y)
        | EObject x, EObject y -> obj.ReferenceEquals(x, y)
        | EArray x, EArray y -> obj.ReferenceEquals(x, y)
        | ENativeFn x, ENativeFn y -> obj.ReferenceEquals(x, y)
        | ENativeObj x, ENativeObj y -> x.Ref = y.Ref
        | _ -> false

    let eq a b =
        match a, b with
        | EUndefined, ENull
        | ENull, EUndefined -> true
        | _ -> strictEq a b

    let toNumber = function
        | EUndefined -> Double.NaN
        | ENull -> 0.0
        | EBool false -> 0.0
        | EBool true -> 1.0
        | ENumber n -> n
        | EString s ->
            match Double.TryParse s with
            | true, n -> n
            | _ -> Double.NaN
        | EClosure _ -> Double.NaN
        | EObject _
        | EArray _
        | ENativeFn _
        | ENativeObj _ -> Double.NaN

    let rec toString = function
        | EUndefined -> "undefined"
        | ENull -> "null"
        | EBool false -> "false"
        | EBool true -> "true"
        | ENumber n when Double.IsNaN n -> "NaN"
        | ENumber n -> string n
        | EString s -> s
        | EClosure _ -> "function () { [baseline-v2 closure] }"
        | EObject _ -> "[object Object]"
        | EArray arr ->
            arr.Items
            |> Seq.map toString
            |> String.concat ","
        | ENativeFn _ -> "function () { [baseline-v2 native] }"
        | ENativeObj _ -> "[object NativeObject]"

type private ExecState = {
    Globals: Dictionary<string, ExecValue>
}

type private ExecControl =
    | ControlNormal
    | ControlReturn of ExecValue
    | ControlBreak of string option
    | ControlContinue of string option

let private allocFrame (scope: ScopeLayout) (parent: ExecFrame option) (thisValue: ExecValue) =
    let slotCount =
        scope.Slots
        |> List.fold (fun maxSlot (_, slot, _) -> max maxSlot (slot + 1)) 0
    {
        Scope = scope
        Parent = parent
        Locals = Array.create slotCount EUndefined
        ThisValue = thisValue
    }

let private lookupCaptureFrame (frame: ExecFrame) (depth: int) =
    let mutable remaining = depth
    let mutable cur = Some frame
    while remaining > 0 && cur.IsSome do
        cur <- cur.Value.Parent
        remaining <- remaining - 1
    match cur with
    | Some found when remaining = 0 -> found
    | _ -> unsupportedExec "capture depth %d escapes runtime frame chain from scope %d" depth frame.Scope.ScopeId

let private readName (state: ExecState) (frame: ExecFrame) = function
    | Local slot -> frame.Locals.[slot]
    | Capture(depth, slot) -> (lookupCaptureFrame frame depth).Locals.[slot]
    | Global name ->
        match state.Globals.TryGetValue name with
        | true, value -> value
        | _ -> EUndefined

let private writeName (state: ExecState) (frame: ExecFrame) nameRef value =
    match nameRef with
    | Local slot -> frame.Locals.[slot] <- value
    | Capture(depth, slot) -> (lookupCaptureFrame frame depth).Locals.[slot] <- value
    | Global name -> state.Globals.[name] <- value

let private makeClosure (frame: ExecFrame option) (fn: FunctionDef) =
    EClosure { Fn = fn; ParentFrame = frame }

let private emptyObject () =
    EObject { Props = Dictionary<string, ExecValue>() }

let private emptyArray () =
    EArray { Items = ResizeArray<ExecValue>(); Props = Dictionary<string, ExecValue>() }

let private toPropertyName = function
    | Named name -> name
    | Computed keyExpr -> failwithf "computed property key expr should be evaluated before conversion: %A" keyExpr

let private keyToString (value: ExecValue) =
    ExecValue.toString value

let private tryParseArrayIndex (key: string) =
    match Int32.TryParse key with
    | true, idx when idx >= 0 -> Some idx
    | _ -> None

let rec private readPropValue (objValue: ExecValue) (key: string) =
    match objValue with
    | EObject obj ->
        match obj.Props.TryGetValue key with
        | true, value -> value
        | _ -> EUndefined
    | EArray arr ->
        match key with
        | "length" -> ENumber(float arr.Items.Count)
        | _ ->
            match tryParseArrayIndex key with
            | Some idx when idx < arr.Items.Count -> arr.Items.[idx]
            | Some _ -> EUndefined
            | None ->
                match arr.Props.TryGetValue key with
                | true, value -> value
                | _ -> EUndefined
    | ENativeObj obj ->
        match obj.TryGet key with
        | Some value -> value
        | None ->
            match obj.Prototype with
            | Some proto -> readPropValue proto key
            | None -> EUndefined
    | _ -> unsupportedExec "property read on non-object value %s" (ExecValue.toDebugString objValue)

let private writePropValue (objValue: ExecValue) (key: string) (value: ExecValue) =
    match objValue with
    | EObject obj ->
        obj.Props.[key] <- value
        value
    | EArray arr ->
        match tryParseArrayIndex key with
        | Some idx ->
            while arr.Items.Count <= idx do
                arr.Items.Add EUndefined
            arr.Items.[idx] <- value
            value
        | None ->
            arr.Props.[key] <- value
            value
    | ENativeObj obj ->
        match obj.Set with
        | Some setter ->
            setter key value
            value
        | None ->
            unsupportedExec "property write on read-only native object %s.%s" (obj.Name |> Option.defaultValue "<anon>") key
    | _ -> unsupportedExec "property write on non-object value %s" (ExecValue.toDebugString objValue)

type BrowserHostContext = {
    Globals: IDictionary<string, ExecValue>
    HostRegistry: HostObjectRegistry<ExecValue>
    ScriptBindings: Dictionary<string, ExecValue>
    BaseGlobals: Dictionary<string, ExecValue>
}

let makeBrowserHostContext () : BrowserHostContext =
    let hooks = getDomHooks ()
    let globals = Dictionary<string, ExecValue>()
    let hostRegistry = HostObjectRegistry<ExecValue>()
    let mkNativeMethod name impl =
        ENativeFn {
            Name = Some name
            Call = impl
            Construct = None
        }
    let nodeListPrototype =
        let props = Dictionary<string, ExecValue>()
        props["forEach"] <-
            mkNativeMethod "forEach" (fun hostCtx thisValue args ->
                match args with
                | callback :: rest ->
                    let thisArg =
                        match rest with
                        | value :: _ -> value
                        | [] -> EUndefined
                    let length =
                        match readPropValue thisValue "length" with
                        | ENumber n -> int n
                        | _ -> 0
                    for idx in 0 .. length - 1 do
                        let item = readPropValue thisValue (string idx)
                        hostCtx.InvokeJs thisArg callback [ item; ENumber(float idx); thisValue ] |> ignore
                    EUndefined
                | [] -> EUndefined)
        EObject { Props = props }
    let mutable elementPrototypeCache : ExecValue option = None
    let rec getElementPrototype () =
        match elementPrototypeCache with
        | Some value -> value
        | None ->
            let props = Dictionary<string, ExecValue>()
            props["querySelector"] <-
                mkNativeMethod "querySelector" (fun _ thisValue args ->
                    match thisValue, hooks.QuerySelectorAllNth, args with
                    | ENativeObj obj, Some qsaNth, [arg] when obj.Ref.Kind = "node" ->
                        let next = qsaNth (int obj.Ref.Id) (ExecValue.toString arg) 0
                        if next > 0 then wrapNode next else EUndefined
                    | _ -> EUndefined)
            props["querySelectorAll"] <-
                mkNativeMethod "querySelectorAll" (fun _ thisValue args ->
                    match thisValue, args with
                    | ENativeObj obj, [arg] when obj.Ref.Kind = "node" -> makeNodeList (int obj.Ref.Id) (ExecValue.toString arg)
                    | ENativeObj obj, _ when obj.Ref.Kind = "node" -> makeNodeList (int obj.Ref.Id) ""
                    | _ -> EUndefined)
            props["matches"] <-
                mkNativeMethod "matches" (fun _ thisValue args ->
                    match thisValue, hooks.Matches, args with
                    | ENativeObj obj, Some matches, [arg] when obj.Ref.Kind = "node" -> EBool(matches (int obj.Ref.Id) (ExecValue.toString arg))
                    | _ -> EBool false)
            props["getAttribute"] <-
                mkNativeMethod "getAttribute" (fun _ thisValue args ->
                    match thisValue, hooks.GetAttribute, args with
                    | ENativeObj obj, Some getter, [arg] when obj.Ref.Kind = "node" ->
                        getter (int obj.Ref.Id) (ExecValue.toString arg)
                        |> Option.map EString
                        |> Option.defaultValue EUndefined
                    | _ -> EUndefined)
            props["setAttribute"] <-
                mkNativeMethod "setAttribute" (fun _ thisValue args ->
                    match thisValue, hooks.SetAttribute, args with
                    | ENativeObj obj, Some setter, [nameArg; valueArg] when obj.Ref.Kind = "node" ->
                        setter (int obj.Ref.Id) (ExecValue.toString nameArg) (ExecValue.toString valueArg) |> ignore
                        EUndefined
                    | _ -> EUndefined)
            let value = EObject { Props = props }
            elementPrototypeCache <- Some value
            value
    and makeNodeList (ownerHandle: int) (selector: string) : ExecValue =
        let hostRef = { Kind = sprintf "nodelist:%d:%s" ownerHandle selector; Id = 0L }
        hostRegistry.GetOrAdd(hostRef, fun () ->
                ENativeObj {
                    Ref = hostRef
                    Name = Some (sprintf "nodelist(%d,%s)" ownerHandle selector)
                    TryGet = (fun key ->
                        match key, hooks.QuerySelectorAllNth with
                        | "length", Some qsaNth ->
                            let mutable count = 0
                            let mutable keepGoing = true
                            while keepGoing do
                                let next = qsaNth ownerHandle selector count
                                if next > 0 then
                                    count <- count + 1
                                else
                                    keepGoing <- false
                            Some(ENumber(float count))
                        | "item", Some qsaNth ->
                            Some(mkNativeMethod "item" (fun _ _ args ->
                                match args with
                                | [arg] ->
                                    let idx =
                                        match arg with
                                        | ENumber n -> int n
                                        | _ -> ExecValue.toString arg |> int
                                    let next = qsaNth ownerHandle selector idx
                                    if next > 0 then wrapNode next else EUndefined
                                | _ -> EUndefined))
                        | _, Some qsaNth ->
                            match tryParseArrayIndex key with
                            | Some idx ->
                                let next = qsaNth ownerHandle selector idx
                                if next > 0 then Some(wrapNode next) else Some EUndefined
                            | None -> None
                        | _ -> None)
                    Prototype = Some nodeListPrototype
                    Set = None
                })
    and wrapNode (handle: int) : ExecValue =
        let hostRef = { Kind = "node"; Id = int64 handle }
        hostRegistry.GetOrAdd(hostRef, fun () ->
                ENativeObj {
                    Ref = hostRef
                    Name = Some (sprintf "node#%d" handle)
                    TryGet = (fun key ->
                        match key with
                        | "textContent" ->
                            match hooks.GetTextContent with
                            | Some getter -> Some(EString(getter handle))
                            | None -> Some EUndefined
                        | _ -> None)
                    Prototype = Some(getElementPrototype ())
                    Set = Some(fun key value ->
                        match key, hooks.SetTextContent with
                        | "textContent", Some setter -> setter handle (ExecValue.toString value) |> ignore
                        | _ -> ())
                })
    let rec makeDocument () =
        ENativeObj {
            Ref = { Kind = "document"; Id = 1L }
            Name = Some "document"
            TryGet = (fun key ->
                match key with
                | "querySelector" ->
                    Some(mkNativeMethod "querySelector" (fun _ _ args ->
                        match hooks.QuerySelector, args with
                        | Some query, [arg] ->
                            let handle = query (ExecValue.toString arg)
                            if handle > 0 then wrapNode handle else EUndefined
                        | _ -> EUndefined))
                | "querySelectorAll" ->
                    Some(mkNativeMethod "querySelectorAll" (fun _ _ args ->
                        match args with
                        | [arg] -> makeNodeList 0 (ExecValue.toString arg)
                        | _ -> makeNodeList 0 ""))
                | "getElementById" ->
                    Some(mkNativeMethod "getElementById" (fun _ _ args ->
                        match hooks.GetElementById, args with
                        | Some getById, [arg] ->
                            let handle = getById (ExecValue.toString arg)
                            if handle > 0 then wrapNode handle else EUndefined
                        | _ -> EUndefined))
                | "body" ->
                    match hooks.GetBody with
                    | Some getBody ->
                        let handle = getBody ()
                        if handle > 0 then Some(wrapNode handle) else Some EUndefined
                    | None -> Some EUndefined
                | _ -> None)
            Prototype = None
            Set = None
        }
    let documentValue = makeDocument ()
    let windowValue =
        ENativeObj {
            Ref = { Kind = "window"; Id = 1L }
            Name = Some "window"
            TryGet = (fun key ->
                match key with
                | "document" -> Some documentValue
                | "window"
                | "self"
                | "globalThis" -> Some globals.["window"]
                | _ -> None)
            Prototype = None
            Set = Some(fun key value ->
                match key with
                | "document" -> globals.["document"] <- value
                | _ -> globals.[key] <- value)
        }
    globals["document"] <- documentValue
    globals["window"] <- windowValue
    globals["self"] <- windowValue
    globals["globalThis"] <- windowValue
    let baseGlobals = Dictionary<string, ExecValue>(globals)
    {
        Globals = (globals :> IDictionary<string, ExecValue>)
        HostRegistry = hostRegistry
        ScriptBindings = Dictionary<string, ExecValue>()
        BaseGlobals = baseGlobals
    }

let makeBrowserGlobals () : IDictionary<string, ExecValue> =
    (makeBrowserHostContext ()).Globals

let resetBrowserHostContext (ctx: BrowserHostContext) =
    ctx.ScriptBindings.Clear()
    ctx.HostRegistry.Clear()
    match ctx.Globals with
    | :? Dictionary<string, ExecValue> as globals ->
        let toRemove =
            globals.Keys
            |> Seq.filter (fun key -> not (ctx.BaseGlobals.ContainsKey key))
            |> Seq.toArray
        for key in toRemove do
            globals.Remove key |> ignore
        for KeyValue(key, value) in ctx.BaseGlobals do
            globals.[key] <- value
    | _ -> unsupportedExec "BrowserHostContext.Globals must be backed by Dictionary<string, ExecValue>"

let private bindFunctionSelf (fn: FunctionDef) (closure: ExecValue) (callFrame: ExecFrame) =
    fn.Scope.Slots
    |> List.tryFind (fun (_, _, kind) -> kind = FunctionName)
    |> Option.iter (fun (_, slot, _) -> callFrame.Locals.[slot] <- closure)

let rec private hoistFunctionDecls (state: ExecState) (frame: ExecFrame) (stmts: Stmt list) =
    for stmt in stmts do
        match stmt with
        | FunctionDecl(decl, fn) ->
            let closure = makeClosure (Some frame) fn
            frame.Locals.[decl.Slot] <- closure
        | _ -> ()

and private callClosure (state: ExecState) (closure: ExecClosure) (thisValue: ExecValue) (args: ExecValue list) =
    let callFrame = allocFrame closure.Fn.Scope closure.ParentFrame thisValue
    bindFunctionSelf closure.Fn (EClosure closure) callFrame
    closure.Fn.Parameters
    |> List.iteri (fun idx (_, slot) ->
        let arg = if idx < args.Length then args[idx] else EUndefined
        callFrame.Locals.[slot] <- arg)
    closure.Fn.RestParameter
    |> Option.iter (fun (_, slot) -> callFrame.Locals.[slot] <- EUndefined)
    hoistFunctionDecls state callFrame closure.Fn.Body
    match evalStmtList state callFrame closure.Fn.Body with
    | ControlReturn value -> value
    | ControlNormal -> EUndefined
    | ControlBreak label -> unsupportedExec "function break escaped with label %A" label
    | ControlContinue label -> unsupportedExec "function continue escaped with label %A" label

and private makeHostCallContext (state: ExecState) : HostCallContext<ExecValue> =
    {
        InvokeJs = fun thisValue calleeValue argValues -> callValue state thisValue calleeValue argValues
    }

and private callValue (state: ExecState) (thisValue: ExecValue) (calleeValue: ExecValue) (argValues: ExecValue list) =
    match calleeValue with
    | EClosure closure -> callClosure state closure thisValue argValues
    | ENativeFn fn -> fn.Call (makeHostCallContext state) thisValue argValues
    | _ -> unsupportedExec "attempted to call non-function value %s" (ExecValue.toDebugString calleeValue)

and private evalExpr (state: ExecState) (frame: ExecFrame) = function
    | Literal Undefined -> EUndefined
    | Literal Null -> ENull
    | Literal(Bool b) -> EBool b
    | Literal(Number n) -> ENumber n
    | Literal(String s) -> EString s
    | This -> frame.ThisValue
    | Read nameRef -> readName state frame nameRef
    | LoadProp(obj, Named name) ->
        let objValue = evalExpr state frame obj
        readPropValue objValue name
    | LoadProp(obj, Computed key) ->
        let objValue = evalExpr state frame obj
        let keyValue = evalExpr state frame key
        readPropValue objValue (keyToString keyValue)
    | Unary(op, inner) ->
        let value = evalExpr state frame inner
        match op with
        | Js.Lang.Ast.Neg -> ENumber(-(ExecValue.toNumber value))
        | Js.Lang.Ast.Pos -> ENumber(ExecValue.toNumber value)
        | Js.Lang.Ast.Not -> EBool(not (ExecValue.isTruthy value))
        | Js.Lang.Ast.Void -> EUndefined
        | Js.Lang.Ast.TypeOf -> EString(ExecValue.typeofString value)
        | Js.Lang.Ast.BitNot -> ENumber(float (~~~(int (ExecValue.toNumber value))))
        | _ -> unsupportedExec "unary op %A is not yet implemented in BaselineJIT2.Exec" op
    | Binary(op, a, b) ->
        match op with
        | Js.Lang.Ast.And ->
            let left = evalExpr state frame a
            if ExecValue.isTruthy left then evalExpr state frame b else left
        | Js.Lang.Ast.Or ->
            let left = evalExpr state frame a
            if ExecValue.isTruthy left then left else evalExpr state frame b
        | Js.Lang.Ast.NullCoalesce ->
            let left = evalExpr state frame a
            match left with
            | EUndefined
            | ENull -> evalExpr state frame b
            | _ -> left
        | _ ->
            let left = evalExpr state frame a
            let right = evalExpr state frame b
            match op with
            | Js.Lang.Ast.Add ->
                match left, right with
                | EString _, _
                | _, EString _ -> EString(ExecValue.toString left + ExecValue.toString right)
                | _ -> ENumber(ExecValue.toNumber left + ExecValue.toNumber right)
            | Js.Lang.Ast.Sub -> ENumber(ExecValue.toNumber left - ExecValue.toNumber right)
            | Js.Lang.Ast.Mul -> ENumber(ExecValue.toNumber left * ExecValue.toNumber right)
            | Js.Lang.Ast.Div -> ENumber(ExecValue.toNumber left / ExecValue.toNumber right)
            | Js.Lang.Ast.Mod -> ENumber(ExecValue.toNumber left % ExecValue.toNumber right)
            | Js.Lang.Ast.Lt -> EBool(ExecValue.toNumber left < ExecValue.toNumber right)
            | Js.Lang.Ast.Gt -> EBool(ExecValue.toNumber left > ExecValue.toNumber right)
            | Js.Lang.Ast.Le -> EBool(ExecValue.toNumber left <= ExecValue.toNumber right)
            | Js.Lang.Ast.Ge -> EBool(ExecValue.toNumber left >= ExecValue.toNumber right)
            | Js.Lang.Ast.Eq -> EBool(ExecValue.eq left right)
            | Js.Lang.Ast.Ne -> EBool(not (ExecValue.eq left right))
            | Js.Lang.Ast.StrictEq -> EBool(ExecValue.strictEq left right)
            | Js.Lang.Ast.StrictNe -> EBool(not (ExecValue.strictEq left right))
            | _ -> unsupportedExec "binary op %A is not yet implemented in BaselineJIT2.Exec" op
    | AssignName(nameRef, valueExpr) ->
        let value = evalExpr state frame valueExpr
        writeName state frame nameRef value
        value
    | Function fn -> makeClosure (Some frame) fn
    | ObjectLit props ->
        let obj = emptyObject ()
        match obj with
        | EObject o ->
            for (key, valueExpr) in props do
                let value = evalExpr state frame valueExpr
                let keyName =
                    match key with
                    | Named name -> name
                    | Computed keyExpr -> keyToString (evalExpr state frame keyExpr)
                o.Props.[keyName] <- value
            obj
        | _ -> failwith "unreachable"
    | ArrayLit items ->
        let arr = emptyArray ()
        match arr with
        | EArray a ->
            for item in items do
                a.Items.Add(evalExpr state frame item)
            arr
        | _ -> failwith "unreachable"
    | StoreProp(obj, Named name, valueExpr) ->
        let objValue = evalExpr state frame obj
        let value = evalExpr state frame valueExpr
        writePropValue objValue name value
    | StoreProp(obj, Computed key, valueExpr) ->
        let objValue = evalExpr state frame obj
        let keyValue = evalExpr state frame key
        let value = evalExpr state frame valueExpr
        writePropValue objValue (keyToString keyValue) value
    | Conditional(cond, thn, els) ->
        if ExecValue.isTruthy (evalExpr state frame cond) then
            evalExpr state frame thn
        else
            evalExpr state frame els
    | Sequence exprs ->
        exprs
        |> List.fold (fun _ expr -> evalExpr state frame expr) EUndefined
    | Call(callee, Some thisArg, args) ->
        let calleeValue = evalExpr state frame callee
        let thisValue = evalExpr state frame thisArg
        let argValues = args |> List.map (evalExpr state frame)
        callValue state thisValue calleeValue argValues
    | Call(callee, None, args) ->
        let calleeValue = evalExpr state frame callee
        let argValues = args |> List.map (evalExpr state frame)
        callValue state EUndefined calleeValue argValues
    | Construct(callee, args) ->
        let calleeValue = evalExpr state frame callee
        let argValues = args |> List.map (evalExpr state frame)
        match calleeValue with
        | EClosure closure ->
            let receiver = emptyObject ()
            let result = callClosure state closure receiver argValues
            match result with
            | EObject _
            | EArray _
            | EClosure _ -> result
            | _ -> receiver
        | ENativeFn fn ->
            match fn.Construct with
            | Some ctor -> ctor (makeHostCallContext state) argValues
            | None -> unsupportedExec "attempted to construct non-constructable native function %s" (fn.Name |> Option.defaultValue "<anon>")
        | _ -> unsupportedExec "attempted to construct non-function value %s" (ExecValue.toDebugString calleeValue)
    | expr ->
        unsupportedExec "expr %A is not yet executable in BaselineJIT2.Exec" expr

and private evalStmtList (state: ExecState) (frame: ExecFrame) (stmts: Stmt list) : ExecControl =
    hoistFunctionDecls state frame stmts
    match stmts with
    | [] -> ControlNormal
    | stmt :: rest ->
        match evalStmt state frame stmt with
        | ControlNormal -> evalStmtList state frame rest
        | control -> control

and private evalStmt (state: ExecState) (frame: ExecFrame) = function
    | VarDecls decls ->
        for decl in decls do
            let value = decl.Init |> Option.map (evalExpr state frame) |> Option.defaultValue EUndefined
            frame.Locals.[decl.Slot] <- value
        ControlNormal
    | ExprStmt expr ->
        evalExpr state frame expr |> ignore
        ControlNormal
    | Block(scope, body) ->
        let blockFrame = allocFrame scope (Some frame) frame.ThisValue
        evalStmtList state blockFrame body
    | If(cond, thn, els) ->
        if ExecValue.isTruthy (evalExpr state frame cond) then
            evalStmtList state frame thn
        else
            els |> Option.map (evalStmtList state frame) |> Option.defaultValue ControlNormal
    | While(cond, body) ->
        let mutable doneLoop = false
        let mutable control = ControlNormal
        while not doneLoop && ExecValue.isTruthy (evalExpr state frame cond) do
            match evalStmtList state frame body with
            | ControlNormal
            | ControlContinue None -> ()
            | ControlContinue(Some _) as c -> control <- c; doneLoop <- true
            | ControlBreak None -> doneLoop <- true
            | ControlBreak(Some _) as c -> control <- c; doneLoop <- true
            | ControlReturn _ as c -> control <- c; doneLoop <- true
        control
    | DoWhile(body, cond) ->
        let mutable doneLoop = false
        let mutable control = ControlNormal
        while not doneLoop do
            match evalStmtList state frame body with
            | ControlNormal
            | ControlContinue None -> ()
            | ControlContinue(Some _) as c -> control <- c; doneLoop <- true
            | ControlBreak None -> doneLoop <- true
            | ControlBreak(Some _) as c -> control <- c; doneLoop <- true
            | ControlReturn _ as c -> control <- c; doneLoop <- true
            if not doneLoop && not (ExecValue.isTruthy (evalExpr state frame cond)) then
                doneLoop <- true
        control
    | For(init, cond, step, body) ->
        init |> Option.iter (fun stmt ->
            match evalStmt state frame stmt with
            | ControlNormal -> ()
            | control -> unsupportedExec "non-local control from for-init not yet supported: %A" control)
        let mutable doneLoop = false
        let mutable control = ControlNormal
        let loopCond () = cond |> Option.map (evalExpr state frame >> ExecValue.isTruthy) |> Option.defaultValue true
        while not doneLoop && loopCond () do
            match evalStmtList state frame body with
            | ControlNormal
            | ControlContinue None -> ()
            | ControlContinue(Some _) as c -> control <- c; doneLoop <- true
            | ControlBreak None -> doneLoop <- true
            | ControlBreak(Some _) as c -> control <- c; doneLoop <- true
            | ControlReturn _ as c -> control <- c; doneLoop <- true
            if not doneLoop then step |> Option.iter (evalExpr state frame >> ignore)
        control
    | Return value -> ControlReturn(value |> Option.map (evalExpr state frame) |> Option.defaultValue EUndefined)
    | Break label -> ControlBreak label
    | Continue label -> ControlContinue label
    | Throw expr -> raise (ExecThrow (evalExpr state frame expr))
    | Try(body, catchClause, finallyBody) ->
        let inline ok control : Choice<ExecControl, ExecValue> = Choice1Of2 control
        let inline rethrow value : Choice<ExecControl, ExecValue> = Choice2Of2 value
        let runFinally prior =
            match finallyBody with
            | None -> prior
            | Some stmts ->
                match evalStmtList state frame stmts with
                | ControlNormal -> prior
                | control -> ok control
        let bodyResult : Choice<ExecControl, ExecValue> =
            try
                ok (evalStmtList state frame body)
            with
            | ExecThrow thrownValue ->
                match catchClause with
                | Some catchClause ->
                    let catchFrame = allocFrame catchClause.Scope (Some frame) frame.ThisValue
                    catchClause.BindingSlot |> Option.iter (fun slot -> catchFrame.Locals.[slot] <- thrownValue)
                    ok (evalStmtList state catchFrame catchClause.Body)
                | None ->
                    rethrow thrownValue
        match runFinally bodyResult with
        | Choice1Of2 control -> control
        | Choice2Of2 thrownValue -> raise (ExecThrow thrownValue)
    | Switch(expr, cases) ->
        let discr = evalExpr state frame expr
        let defaultIdx = cases |> List.tryFindIndex (fun c -> c.Test.IsNone)
        let startIdx =
            cases
            |> List.tryFindIndex (fun c ->
                match c.Test with
                | Some testExpr -> ExecValue.strictEq discr (evalExpr state frame testExpr)
                | None -> false)
            |> Option.orElse defaultIdx
        match startIdx with
        | None -> ControlNormal
        | Some idx ->
            let mutable caseIdx = idx
            let mutable doneSwitch = false
            let mutable control = ControlNormal
            while not doneSwitch && caseIdx < cases.Length do
                match evalStmtList state frame cases.[caseIdx].Body with
                | ControlNormal -> caseIdx <- caseIdx + 1
                | ControlBreak None -> doneSwitch <- true
                | other -> control <- other; doneSwitch <- true
            control
    | Label(label, body) ->
        match evalStmtList state frame body with
        | ControlBreak(Some breakLabel) when breakLabel = label -> ControlNormal
        | ControlContinue(Some continueLabel) when continueLabel = label -> ControlContinue None
        | control -> control
    | FunctionDecl _ -> ControlNormal
    | Empty -> ControlNormal
    | stmt ->
        unsupportedExec "stmt %A is not yet executable in BaselineJIT2.Exec" stmt

let evalProgram (globals: IDictionary<string, ExecValue>) (program: Program) : ExecValue * IReadOnlyDictionary<string, ExecValue> =
    Js.Compile.BaselineValidate.validateProgram program
    let state = { Globals = Dictionary<string, ExecValue>(globals) }
    let topFrame = allocFrame program.TopScope None EUndefined
    match evalStmtList state topFrame program.Body with
    | ControlReturn value -> value, upcast state.Globals
    | ControlNormal -> EUndefined, upcast state.Globals
    | ControlBreak label -> unsupportedExec "top-level break escaped with label %A" label
    | ControlContinue label -> unsupportedExec "top-level continue escaped with label %A" label

let evalProgramText (program: Js.Lang.Ast.Program) : ExecValue * IReadOnlyDictionary<string, ExecValue> =
    program |> lowerProgram |> evalProgram (dict [])

let evalSourceText (source: string) : string * (string * string) list =
    let value, globals = source |> parse |> evalProgramText
    let globalsOut =
        globals
        |> Seq.map (fun kv -> kv.Key, ExecValue.toDebugString kv.Value)
        |> Seq.sortBy fst
        |> Seq.toList
    ExecValue.toDebugString value, globalsOut

let evalProgramWithBrowserGlobals (program: Program) : ExecValue * IReadOnlyDictionary<string, ExecValue> =
    evalProgram (makeBrowserGlobals ()) program

let evalProgramTextWithBrowserGlobals (program: Js.Lang.Ast.Program) : ExecValue * IReadOnlyDictionary<string, ExecValue> =
    program |> lowerProgram |> evalProgramWithBrowserGlobals

let evalSourceTextWithBrowserGlobals (source: string) : string * (string * string) list =
    let value, globals = source |> parse |> evalProgramTextWithBrowserGlobals
    let globalsOut =
        globals
        |> Seq.map (fun kv -> kv.Key, ExecValue.toDebugString kv.Value)
        |> Seq.sortBy fst
        |> Seq.toList
    ExecValue.toDebugString value, globalsOut

let evalProgramWithHostContext (ctx: BrowserHostContext) (program: Program) : ExecValue * IReadOnlyDictionary<string, ExecValue> =
    match ctx.Globals with
    | :? Dictionary<string, ExecValue> as globals ->
        Js.Compile.BaselineValidate.validateProgram program
        let state = { Globals = globals }
        let topFrame = allocFrame program.TopScope None EUndefined
        for (name, slot, _) in program.TopScope.Slots do
            match ctx.ScriptBindings.TryGetValue name with
            | true, value -> topFrame.Locals.[slot] <- value
            | _ ->
                match globals.TryGetValue name with
                | true, value -> topFrame.Locals.[slot] <- value
                | _ -> ()
        let result, outGlobals : ExecValue * IReadOnlyDictionary<string, ExecValue> =
            match evalStmtList state topFrame program.Body with
            | ControlReturn value -> value, (state.Globals :> IReadOnlyDictionary<string, ExecValue>)
            | ControlNormal -> EUndefined, (state.Globals :> IReadOnlyDictionary<string, ExecValue>)
            | ControlBreak label -> unsupportedExec "top-level break escaped with label %A" label
            | ControlContinue label -> unsupportedExec "top-level continue escaped with label %A" label
        for (name, slot, kind) in program.TopScope.Slots do
            match kind with
            | Parameter
            | FunctionName -> ()
            | Var ->
                let value = topFrame.Locals.[slot]
                ctx.ScriptBindings.[name] <- value
                globals.[name] <- value
            | Let
            | Const
            | Catch -> ctx.ScriptBindings.[name] <- topFrame.Locals.[slot]
        result, outGlobals
    | _ -> unsupportedExec "BrowserHostContext.Globals must be backed by Dictionary<string, ExecValue>"

let evalProgramTextWithHostContext (ctx: BrowserHostContext) (program: Js.Lang.Ast.Program) : ExecValue * IReadOnlyDictionary<string, ExecValue> =
    program |> lowerProgram |> evalProgramWithHostContext ctx

let evalSourceTextWithHostContext (ctx: BrowserHostContext) (source: string) : string * (string * string) list =
    let value, globals = source |> parse |> evalProgramTextWithHostContext ctx
    let globalsOut =
        globals
        |> Seq.map (fun kv -> kv.Key, ExecValue.toDebugString kv.Value)
        |> Seq.sortBy fst
        |> Seq.toList
    ExecValue.toDebugString value, globalsOut
