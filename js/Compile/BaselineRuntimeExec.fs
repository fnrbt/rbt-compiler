module Js.Compile.BaselineRuntimeExec

open System
open Js.Asm.Jit
open Js.Compile.BaselineIR
open Js.Lang.Parser
open Js.Runtime.Context
open Js.Runtime.Heap
open Js.Runtime.NetRuntime
open Js.Runtime.ObjectDef
open Js.Value.Tagged

/// Runtime-backed baseline-v2 scaffold.
/// This is the architectural switch away from the private ExecValue world:
/// - values are real tagged runtime values (int64 bits)
/// - globals/properties use the existing runtime/global object machinery
/// - coverage is intentionally narrow; unsupported features should fail fast

exception UnsupportedBaselineRuntimeExec of string

let private unsupported fmt =
    Printf.ksprintf (UnsupportedBaselineRuntimeExec >> raise) fmt

type private Frame = {
    Scope: ScopeLayout
    Parent: Frame option
    Locals: int64 array
    ThisValue: int64
}

type RuntimeExecContext = {
    Jit: JitCompiler option
}

let emptyContext = { Jit = None }

type private Control =
    | ExecNormal
    | ExecReturn of int64
    | ExecBreak of string option
    | ExecContinue of string option

let private allocFrame (scope: ScopeLayout) (parent: Frame option) (thisValue: int64) =
    let slotCount =
        scope.Slots
        |> List.fold (fun maxSlot (_, slot, _) -> max maxSlot (slot + 1)) 0
    {
        Scope = scope
        Parent = parent
        Locals = Array.create slotCount (int64 jsUndefined)
        ThisValue = thisValue
    }

let private lookupCaptureFrame (frame: Frame) (depth: int) =
    let mutable remaining = depth
    let mutable cur = Some frame
    while remaining > 0 && cur.IsSome do
        cur <- cur.Value.Parent
        remaining <- remaining - 1
    match cur with
    | Some found when remaining = 0 -> found
    | _ -> unsupported "capture depth %d escapes runtime frame chain from scope %d" depth frame.Scope.ScopeId

let private boxNumber (n: float) =
    if Double.IsFinite n && Math.Floor n = n && n >= float Int32.MinValue && n <= float Int32.MaxValue then
        int64 (mkSmi (int n))
    else
        unsupported "runtime-backed scaffold only supports Smi-range integer literals for now: %s" (n.ToString("R"))

let private boxString (s: string) =
    int64 (allocStringValue s).Bits

let private boxLiteral = function
    | Number n -> boxNumber n
    | String s -> boxString s
    | Bool true -> int64 jsTrue
    | Bool false -> int64 jsFalse
    | Null -> int64 jsNull
    | Undefined -> int64 jsUndefined

let private valueToStringBits (bits: int64) =
    valueToString (JsValue.FromBits(int32 bits))

let private keyNameOf = function
    | Named name -> name
    | Computed _ -> failwith "computed property key must be evaluated first"

let private objectPrototypeBits () =
    readCtx64 (int ContextOffsets.ObjectProtoAddr)

let private readName (frame: Frame) = function
    | Local slot -> frame.Locals.[slot]
    | Capture(depth, slot) -> (lookupCaptureFrame frame depth).Locals.[slot]
    | Global name ->
        let live = getGlobalProperty name
        if live <> int64 jsUndefined then live
        else tryGetGlobal name |> Option.defaultValue (int64 jsUndefined)

let private writeName (frame: Frame) nameRef value =
    match nameRef with
    | Local slot -> frame.Locals.[slot] <- value
    | Capture(depth, slot) -> (lookupCaptureFrame frame depth).Locals.[slot] <- value
    | Global name ->
        setGlobal name value
        setGlobalProperty name value

let private isTruthyBits (bits: int64) =
    let v = JsValue.FromBits(int32 bits)
    v.IsTruthy

let private strictEqBits (a: int64) (b: int64) = a = b

let rec private evalExpr (ctx: RuntimeExecContext) (frame: Frame) = function
    | Literal lit -> boxLiteral lit
    | This -> frame.ThisValue
    | Read nameRef -> readName frame nameRef
    | LoadProp(obj, Named name) ->
        let objBits = evalExpr ctx frame obj
        getNamedProperty objBits name
    | LoadProp(obj, Computed key) ->
        let objBits = evalExpr ctx frame obj
        let keyBits = evalExpr ctx frame key
        getNamedProperty objBits (valueToStringBits keyBits)
    | AssignName(nameRef, valueExpr) ->
        let valueBits = evalExpr ctx frame valueExpr
        writeName frame nameRef valueBits
        valueBits
    | StoreProp(obj, Named name, valueExpr) ->
        let objBits = evalExpr ctx frame obj
        let valueBits = evalExpr ctx frame valueExpr
        setNamedProperty objBits name valueBits
        valueBits
    | StoreProp(obj, Computed key, valueExpr) ->
        let objBits = evalExpr ctx frame obj
        let keyBits = evalExpr ctx frame key
        let valueBits = evalExpr ctx frame valueExpr
        setNamedProperty objBits (valueToStringBits keyBits) valueBits
        valueBits
    | Unary(Not, inner) ->
        if isTruthyBits (evalExpr ctx frame inner) then int64 jsFalse else int64 jsTrue
    | Unary(TypeOf, inner) ->
        let value = evalExpr ctx frame inner |> int32 |> JsValue.FromBits
        let text =
            if value.IsUndefined then "undefined"
            elif value.IsBool then "boolean"
            elif value.IsNumber then "number"
            elif value.IsString then "string"
            elif value.IsFunction then "function"
            else "object"
        boxString text
    | Unary(Void, inner) ->
        evalExpr ctx frame inner |> ignore
        int64 jsUndefined
    | Unary(op, _) ->
        unsupported "runtime-backed scaffold does not yet implement unary op %A" op
    | Binary(Add, a, b) ->
        let av = evalExpr ctx frame a
        let bv = evalExpr ctx frame b
        let aVal = JsValue.FromBits(int32 av)
        let bVal = JsValue.FromBits(int32 bv)
        if aVal.IsString || bVal.IsString then
            boxString (valueToString aVal + valueToString bVal)
        elif aVal.IsNumber && bVal.IsNumber && aVal.IsInt32 && bVal.IsInt32 then
            int64 (mkSmi (aVal.ToInt32() + bVal.ToInt32()))
        else
            unsupported "runtime-backed scaffold only supports Add on strings and int32 smis"
    | Binary(StrictEq, a, b) ->
        if strictEqBits (evalExpr ctx frame a) (evalExpr ctx frame b) then int64 jsTrue else int64 jsFalse
    | Binary(StrictNe, a, b) ->
        if strictEqBits (evalExpr ctx frame a) (evalExpr ctx frame b) then int64 jsFalse else int64 jsTrue
    | Binary(And, a, b) ->
        let av = evalExpr ctx frame a
        if isTruthyBits av then evalExpr ctx frame b else av
    | Binary(Or, a, b) ->
        let av = evalExpr ctx frame a
        if isTruthyBits av then av else evalExpr ctx frame b
    | Binary(NullCoalesce, a, b) ->
        let av = evalExpr ctx frame a
        if av = int64 jsUndefined || av = int64 jsNull then evalExpr ctx frame b else av
    | Binary(op, _, _) ->
        unsupported "runtime-backed scaffold does not yet implement binary op %A" op
    | Conditional(cond, thn, els) ->
        if isTruthyBits (evalExpr ctx frame cond) then evalExpr ctx frame thn else evalExpr ctx frame els
    | Sequence exprs ->
        exprs |> List.fold (fun _ expr -> evalExpr ctx frame expr) (int64 jsUndefined)
    | ObjectLit props ->
        let objBits =
            defineObjectRaw {
                DebugName = Some "BaselineRuntimeExec.ObjectLit"
                Prototype = Some (objectPrototypeBits ())
                SlotCapacity = Some (max 8 (props.Length + 2))
                Properties = []
            }
        for key, valueExpr in props do
            let keyName =
                match key with
                | Named name -> name
                | Computed keyExpr -> valueToStringBits (evalExpr ctx frame keyExpr)
            let valueBits = evalExpr ctx frame valueExpr
            defineProperty objBits {
                Name = keyName
                Value = valueBits
                Flags = PropertyFlags.data
            }
        objBits
    | ArrayLit items ->
        match ctx.Jit with
        | Some jit ->
            let arrBits = Js.Compile.Compile.invokeArrAllocManaged jit 0
            for itemExpr in items do
                let valueBits = evalExpr ctx frame itemExpr
                Js.Compile.Compile.invokeMethodArrPushManaged jit arrBits valueBits |> ignore
            arrBits
        | None ->
            unsupported "runtime-backed scaffold needs a JIT context for array literals"
    | unsupportedExpr ->
        unsupported "runtime-backed scaffold does not yet implement expr shape %A" unsupportedExpr

let rec private hoistFunctionDecls (_frame: Frame) (_stmts: Stmt list) =
    ()

let rec private evalStmtList (ctx: RuntimeExecContext) (frame: Frame) (stmts: Stmt list) =
    let stmtArr = List.toArray stmts
    let mutable control = ExecNormal
    let mutable idx = 0
    while idx < stmtArr.Length && control = ExecNormal do
        control <- evalStmt ctx frame stmtArr.[idx]
        idx <- idx + 1
    control

and private evalStmt (ctx: RuntimeExecContext) (frame: Frame) = function
    | Empty -> ExecNormal
    | ExprStmt expr ->
        evalExpr ctx frame expr |> ignore
        ExecNormal
    | VarDecls decls ->
        for decl in decls do
            let value =
                decl.Init
                |> Option.map (evalExpr ctx frame)
                |> Option.defaultValue (int64 jsUndefined)
            frame.Locals.[decl.Slot] <- value
        ExecNormal
    | Block(scope, body) ->
        let inner = allocFrame scope (Some frame) frame.ThisValue
        hoistFunctionDecls inner body
        evalStmtList ctx inner body
    | If(cond, thn, els) ->
        if isTruthyBits (evalExpr ctx frame cond) then evalStmtList ctx frame thn
        else els |> Option.map (evalStmtList ctx frame) |> Option.defaultValue ExecNormal
    | Stmt.Return exprOpt ->
        ExecReturn (exprOpt |> Option.map (evalExpr ctx frame) |> Option.defaultValue (int64 jsUndefined))
    | Stmt.Break label -> ExecBreak label
    | Stmt.Continue label -> ExecContinue label
    | Label(_, body) ->
        match evalStmtList ctx frame body with
        | ExecBreak None -> ExecNormal
        | other -> other
    | While _
    | DoWhile _
    | For _
    | ForIn _
    | ForOf _
    | FunctionDecl _
    | Throw _
    | Try _
    | Switch _ ->
        unsupported "runtime-backed scaffold does not yet implement stmt shape %A" (box 0)

let evalProgramWithContext (ctx: RuntimeExecContext) (program: Program) : int64 =
    initGlobalThis () |> ignore
    let globalThis = getGlobalThis ()
    let frame = allocFrame program.TopScope None globalThis
    hoistFunctionDecls frame program.Body
    match evalStmtList ctx frame program.Body with
    | ExecReturn value -> value
    | ExecNormal -> int64 jsUndefined
    | ExecBreak label -> unsupported "top-level break escaped with label %A" label
    | ExecContinue label -> unsupported "top-level continue escaped with label %A" label

let evalProgramWithJit (jit: JitCompiler) (program: Program) : int64 =
    evalProgramWithContext { Jit = Some jit } program

let evalProgram (program: Program) : int64 =
    evalProgramWithContext emptyContext program

let evalProgramText (program: Js.Lang.Ast.Program) : int64 =
    program |> Js.Compile.BaselineResolve.compileProgram |> evalProgram

let evalProgramTextWithJit (jit: JitCompiler) (program: Js.Lang.Ast.Program) : int64 =
    program |> Js.Compile.BaselineResolve.compileProgram |> evalProgramWithJit jit

let evalSourceText (source: string) : int64 =
    source |> parse |> evalProgramText

let evalSourceTextWithJit (jit: JitCompiler) (source: string) : int64 =
    source |> parse |> evalProgramTextWithJit jit

let evalSourceTextToDisplayString (source: string) : string =
    valueToStringBits (evalSourceText source)

let evalSourceTextToDisplayStringWithJit (jit: JitCompiler) (source: string) : string =
    valueToStringBits (evalSourceTextWithJit jit source)
