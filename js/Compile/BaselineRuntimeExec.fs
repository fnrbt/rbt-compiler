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
open System.Collections.Generic
open System.Runtime.InteropServices

/// Runtime-backed baseline-v2 scaffold.
/// This is the architectural switch away from the private ExecValue world:
/// - values are real tagged runtime values (int64 bits)
/// - globals/properties use the existing runtime/global object machinery
/// - coverage is intentionally narrow; unsupported features should fail fast

exception UnsupportedBaselineRuntimeExec of string
exception RuntimeThrow of int64

let private unsupported fmt =
    Printf.ksprintf (UnsupportedBaselineRuntimeExec >> raise) fmt

type private Frame = {
    Scope: ScopeLayout
    Parent: Frame option
    Locals: int64 array
    ThisValue: int64
}

type private RuntimeExecClosure = {
    ParentFrame: Frame option
    Function: FunctionDef
}

type private RuntimeExecContext = {
    Jit: JitCompiler option
    FunctionClosures: Dictionary<int64, RuntimeExecClosure>
}

let private emptyContext = {
    Jit = None
    FunctionClosures = Dictionary()
}

let private runtimeExecTraceStmtsEnabled () =
    System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_STMTS") = "1"

let private stmtKindName = function
    | Empty -> "Empty"
    | ExprStmt _ -> "ExprStmt"
    | VarDecls _ -> "VarDecls"
    | Block _ -> "Block"
    | If _ -> "If"
    | Stmt.Return _ -> "Return"
    | Stmt.Break _ -> "Break"
    | Stmt.Continue _ -> "Continue"
    | Label _ -> "Label"
    | While _ -> "While"
    | DoWhile _ -> "DoWhile"
    | For _ -> "For"
    | Switch _ -> "Switch"
    | FunctionDecl _ -> "FunctionDecl"
    | Throw _ -> "Throw"
    | Try _ -> "Try"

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
    | Js.Compile.BaselineIR.Number n -> boxNumber n
    | Js.Compile.BaselineIR.String s -> boxString s
    | Js.Compile.BaselineIR.Bool true -> int64 jsTrue
    | Js.Compile.BaselineIR.Bool false -> int64 jsFalse
    | Js.Compile.BaselineIR.Null -> int64 jsNull
    | Js.Compile.BaselineIR.Undefined -> int64 jsUndefined

let private valueToStringBits (bits: int64) =
    valueToString (JsValue.FromBits(int32 bits))

let private keyNameOf = function
    | Named name -> name
    | Computed _ -> failwith "computed property key must be evaluated first"

let private runtimeExecTracePropsEnabled () =
    System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_PROPS") = "1"

let private tracePropLoad (kind: string) (objBits: int64) (name: string) (valueBits: int64) =
    if runtimeExecTracePropsEnabled() then
        let valueTag =
            if Js.Value.Tagged.isHeap (int32 valueBits) then
                int (Js.Value.Tagged.readHeapTagVal (int32 valueBits))
            else
                -1
        eprintfn "[bre-prop] %s obj=%d name=%s value=%d tag=%d" kind objBits name valueBits valueTag

let private isTrackedPropName (name: string) =
    name = "querySelectorAll"
    || name = "innerHTML"
    || name = "children"
    || name = "classList"
    || name = "style"
    || name = "className"
    || name = "textContent"
    || name = "innerText"

let private objectPrototypeBits () =
    readCtx64 (int ContextOffsets.ObjectProtoAddr)

let private allocArgsArray (jit: JitCompiler) (argValues: int64 list) =
    argValues |> List.toArray |> Js.Runtime.ObjectDef.arrayValue

let private getRuntimeGlobalValue (name: string) =
    match tryGetGlobal name with
    | Some stored when stored <> 0L -> stored
    | _ -> getGlobalProperty name

let private tryGetOwnNamedProperty (ctx: RuntimeExecContext) (objBits: int64) (name: string) =
    let valueBits =
        match ctx.Jit with
        | Some jit -> Js.Compile.Compile.invokeObjGetByNameManaged jit objBits (boxString name)
        | None -> getNamedProperty objBits name
    let valueBits =
        match ctx.Jit with
        | Some jit when valueBits = 7L -> Js.Compile.Compile.invokeAccessorGetterManaged jit
        | _ -> valueBits
    if valueBits <> 3L && valueBits <> int64 jsUndefined then Some valueBits else None

let private setOwnNamedProperty (ctx: RuntimeExecContext) (objBits: int64) (name: string) (valueBits: int64) =
    match ctx.Jit with
    | Some jit -> Js.Compile.Compile.invokeObjSetByValManaged jit objBits (boxString name) valueBits |> ignore
    | None -> setNamedProperty objBits name valueBits

let private bridgeProtoGlobal (name: string) =
    match tryGetGlobal name with
    | Some stored when stored <> 0L -> stored
    | _ -> getGlobalProperty name

let private wrapBridgeHandle (ctx: RuntimeExecContext) (handleBits: int64) (protoGlobalName: string) =
    match ctx.Jit with
    | None -> int64 jsUndefined
    | Some jit ->
        if handleBits = 0L || handleBits = int64 jsNull || handleBits = int64 jsUndefined then
            int64 jsNull
        else
            let wrapFn = getRuntimeGlobalValue "bridgeWrapNode"
            let protoBits = bridgeProtoGlobal protoGlobalName
            if wrapFn = 0L || wrapFn = 3L || wrapFn = int64 jsUndefined || protoBits = 0L || protoBits = 3L || protoBits = int64 jsUndefined then
                int64 jsUndefined
            else
                let argsBits = allocArgsArray jit [handleBits; protoBits]
                Js.Compile.Compile.invokeFnApplyManaged jit wrapFn (getGlobalThis ()) argsBits

let private tryResolveArrayAbsAndLen (arrBits: int64) =
    let rec resolve (absPtr: nativeint) =
        let headerTag = int64 (Marshal.ReadInt32(absPtr)) &&& 0xFFL
        if headerTag = 7L then
            let forwarded = int64 (Marshal.ReadInt32(absPtr + 4n))
            if (forwarded &&& int64 Tag.Mask) = int64 Tag.Heap && forwarded <> 0L then
                resolve (nativeint (heapAbsolute (int32 forwarded)))
            else
                None
        elif headerTag = int64 HeapTag.Array then
            let header = Marshal.ReadInt32(absPtr)
            let len = (header >>> 16) &&& 0xFFFF
            Some(absPtr, len)
        else
            None

    let value = JsValue.FromBits(int32 arrBits)
    if value.IsArray then resolve (nativeint (heapAbsolute (int32 arrBits))) else None

let private normalizeForwardedArrayBits (arrBits: int64) =
    match tryResolveArrayAbsAndLen arrBits with
    | Some(absPtr, _) -> int64 (int32 (int64 absPtr - int64 heapBase))
    | None -> arrBits

let private appendArrayFresh (arrBits: int64) (valueBits: int64) =
    match tryResolveArrayAbsAndLen arrBits with
    | None -> unsupported "fresh array append requires an array receiver"
    | Some(absPtr, len) ->
        let items = Array.zeroCreate<int64> (len + 1)
        for i = 0 to len - 1 do
            items.[i] <- int64 (Marshal.ReadInt32(absPtr + nativeint (8 + i * 4)))
        items.[len] <- valueBits
        let newArrBits = Js.Runtime.ObjectDef.arrayValue items
        newArrBits, int64 (mkSmi (len + 1))

let private tryArrayIndexKey (keyBits: int64) =
    let keyVal = JsValue.FromBits(int32 keyBits)
    if keyVal.IsNumber && keyVal.IsInt32 then
        let idx = keyVal.ToInt32()
        if idx >= 0 then Some idx else None
    else
        None

let private isObjectLikeBits (bits: int64) =
    let value = JsValue.FromBits(int32 bits)
    value.IsObject || value.IsArray || value.IsFunction

let private materializeAccessorIfNeeded (ctx: RuntimeExecContext) (valueBits: int64) =
    match ctx.Jit with
    | Some jit when valueBits = 7L -> Js.Compile.Compile.invokeAccessorGetterManaged jit
    | _ -> valueBits

let private makeManagedClosureValue (jit: JitCompiler) (debugName: string) (handler: nativeint -> int64) : int64 =
    let codeAddr = Js.Compile.Compile.registerJsCallTrampoline jit debugName handler
    int64 (Js.Compile.BridgeClass.createFunction codeAddr)

let private synthesizeClassListObject (ctx: RuntimeExecContext) (objBits: int64) =
    match ctx.Jit with
    | None -> int64 jsUndefined
    | Some jit ->
        let handleBits = Js.Compile.Compile.invokeObjGetByNameManaged jit objBits (boxString "__h")
        let makeBridgeCall1 (bridgeName: string) (invoke: int64 -> int64 -> int64) (argBits: int64) =
            if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_CALLS") = "1" then
                eprintfn "[bre-classList] bridge=%s handle=%d arg=%d" bridgeName handleBits argBits
            invoke handleBits argBits
        let addFn =
            makeManagedClosureValue jit "bre_classList_add" (fun methodFrame ->
                let argc = int (Js.Compile.Compile.MethodFrame.argCount methodFrame)
                for i in 0 .. argc - 1 do
                    makeBridgeCall1 "bridge_addClass" (Js.Compile.Compile.invokeBridgeAddClassManaged jit) (Js.Compile.Compile.MethodFrame.arg methodFrame i) |> ignore
                int64 jsUndefined)
        let removeFn =
            makeManagedClosureValue jit "bre_classList_remove" (fun methodFrame ->
                let argc = int (Js.Compile.Compile.MethodFrame.argCount methodFrame)
                for i in 0 .. argc - 1 do
                    makeBridgeCall1 "bridge_removeClass" (Js.Compile.Compile.invokeBridgeRemoveClassManaged jit) (Js.Compile.Compile.MethodFrame.arg methodFrame i) |> ignore
                int64 jsUndefined)
        let containsFn =
            makeManagedClosureValue jit "bre_classList_contains" (fun methodFrame ->
                let arg0 = if Js.Compile.Compile.MethodFrame.argCount methodFrame > 0L then Js.Compile.Compile.MethodFrame.arg methodFrame 0 else int64 jsUndefined
                makeBridgeCall1 "bridge_hasClass" (Js.Compile.Compile.invokeBridgeHasClassManaged jit) arg0)
        let toggleFn =
            makeManagedClosureValue jit "bre_classList_toggle" (fun methodFrame ->
                let argc = int (Js.Compile.Compile.MethodFrame.argCount methodFrame)
                let nameArg = if argc > 0 then Js.Compile.Compile.MethodFrame.arg methodFrame 0 else int64 jsUndefined
                let forceArg = if argc > 1 then Js.Compile.Compile.MethodFrame.arg methodFrame 1 else int64 jsUndefined
                if forceArg = int64 jsTrue then
                    makeBridgeCall1 "bridge_addClass" (Js.Compile.Compile.invokeBridgeAddClassManaged jit) nameArg |> ignore
                    int64 jsTrue
                elif forceArg = int64 jsFalse then
                    makeBridgeCall1 "bridge_removeClass" (Js.Compile.Compile.invokeBridgeRemoveClassManaged jit) nameArg |> ignore
                    int64 jsFalse
                else
                    makeBridgeCall1 "bridge_toggleClass" (Js.Compile.Compile.invokeBridgeToggleClassManaged jit) nameArg)
        let classListBits =
            defineObjectRaw {
                DebugName = Some "BaselineRuntimeExec.ClassList"
                Prototype = Some (objectPrototypeBits ())
                SlotCapacity = Some 8
                Properties = []
            }
        defineProperty classListBits { Name = "add"; Value = addFn; Flags = PropertyFlags.data }
        defineProperty classListBits { Name = "remove"; Value = removeFn; Flags = PropertyFlags.data }
        defineProperty classListBits { Name = "contains"; Value = containsFn; Flags = PropertyFlags.data }
        defineProperty classListBits { Name = "toggle"; Value = toggleFn; Flags = PropertyFlags.data }
        classListBits

let private synthesizeStyleObject (ctx: RuntimeExecContext) (objBits: int64) =
    match ctx.Jit with
    | None -> int64 jsUndefined
    | Some jit ->
        match tryGetOwnNamedProperty ctx objBits "__bre_styleObj" with
        | Some cached -> cached
        | None ->
            let handleBits = Js.Compile.Compile.invokeObjGetByNameManaged jit objBits (boxString "__h")
            let styleBits =
                defineObjectRaw {
                    DebugName = Some "BaselineRuntimeExec.Style"
                    Prototype = Some (objectPrototypeBits ())
                    SlotCapacity = Some 16
                    Properties = []
                }
            defineProperty styleBits { Name = "__bre_styleTarget"; Value = handleBits; Flags = PropertyFlags.data }
            setOwnNamedProperty ctx objBits "__bre_styleObj" styleBits
            styleBits

let private synthesizeChildrenObject (ctx: RuntimeExecContext) (objBits: int64) =
    match ctx.Jit with
    | None -> int64 jsUndefined
    | Some jit ->
        let handleBits = Js.Compile.Compile.invokeObjGetByNameManaged jit objBits (boxString "__h")
        let childrenBits =
            defineObjectRaw {
                DebugName = Some "BaselineRuntimeExec.Children"
                Prototype = Some (objectPrototypeBits ())
                SlotCapacity = Some 16
                Properties = []
            }
        let mutable idx = 0
        let mutable nodeHandle = Js.Compile.Compile.invokeBridgeFirstChildManaged jit handleBits
        let seen = HashSet<int64>()
        let mutable guard = 0
        while nodeHandle <> 0L
              && nodeHandle <> int64 jsNull
              && nodeHandle <> int64 jsUndefined
              && guard < 1024
              && seen.Add(nodeHandle) do
            let isElement = Js.Compile.Compile.invokeBridgeIsElementManaged jit nodeHandle
            if JsValue.FromBits(int32 isElement).IsTruthy then
                let wrapped = wrapBridgeHandle ctx nodeHandle "__bridgeElementProto"
                defineProperty childrenBits { Name = string idx; Value = wrapped; Flags = PropertyFlags.data }
                idx <- idx + 1
            nodeHandle <- Js.Compile.Compile.invokeBridgeNextSiblingManaged jit nodeHandle
            guard <- guard + 1
        if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_PROPS") = "1" && guard >= 1024 then
            eprintfn "[bre-children] traversal guard hit handle=%d count=%d" handleBits idx
        elif System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_PROPS") = "1" && nodeHandle <> 0L && nodeHandle <> int64 jsNull && nodeHandle <> int64 jsUndefined then
            eprintfn "[bre-children] repeated handle=%d parent=%d count=%d" nodeHandle handleBits idx
        defineProperty childrenBits { Name = "length"; Value = boxNumber idx; Flags = PropertyFlags.data }
        childrenBits

let private tryGetBridgeHandleBits (ctx: RuntimeExecContext) (objBits: int64) =
    tryGetOwnNamedProperty ctx objBits "__h"

let private synthesizeComputedStyleObject (ctx: RuntimeExecContext) (targetBits: int64) =
    match ctx.Jit, tryGetBridgeHandleBits ctx targetBits, Js.Runtime.HostInteropRegistry.getDomHooks().GetComputedStyle with
    | Some jit, Some handleBits, Some getComputedStyle ->
        let styleBits =
            defineObjectRaw {
                DebugName = Some "BaselineRuntimeExec.ComputedStyle"
                Prototype = Some (objectPrototypeBits ())
                SlotCapacity = Some 24
                Properties = []
            }
        defineProperty styleBits { Name = "__bre_computedStyleTarget"; Value = handleBits; Flags = PropertyFlags.data }
        let getPropertyValueFn =
            makeManagedClosureValue jit "bre_computedStyle_getPropertyValue" (fun methodFrame ->
                let thisBits = Js.Compile.Compile.MethodFrame.thisArg methodFrame
                let nameBits =
                    if Js.Compile.Compile.MethodFrame.argCount methodFrame > 0L then
                        Js.Compile.Compile.MethodFrame.arg methodFrame 0
                    else
                        int64 jsUndefined
                match tryGetOwnNamedProperty ctx thisBits "__bre_computedStyleTarget" with
                | Some innerHandleBits ->
                    let handleVal = JsValue.FromBits(int32 innerHandleBits)
                    if handleVal.IsNumber && handleVal.IsInt32 then
                        getComputedStyle (handleVal.ToInt32()) (valueToStringBits nameBits)
                        |> Option.map boxString
                        |> Option.defaultValue (boxString "")
                    else
                        boxString ""
                | None ->
                    boxString "")
        defineProperty styleBits { Name = "getPropertyValue"; Value = getPropertyValueFn; Flags = PropertyFlags.data }
        styleBits
    | _ ->
        int64 jsUndefined

let private tryGetComputedStyleProperty (ctx: RuntimeExecContext) (objBits: int64) (name: string) =
    match tryGetOwnNamedProperty ctx objBits "__bre_computedStyleTarget", Js.Runtime.HostInteropRegistry.getDomHooks().GetComputedStyle with
    | Some handleBits, Some getComputedStyle when name <> "__bre_computedStyleTarget" ->
        let handleVal = JsValue.FromBits(int32 handleBits)
        if handleVal.IsNumber && handleVal.IsInt32 then
            getComputedStyle (handleVal.ToInt32()) name
            |> Option.map boxString
            |> Option.defaultValue (boxString "")
            |> Some
        else
            None
    | _ ->
        None

let private tryQuerySelectorAllDirect (ctx: RuntimeExecContext) (rootBits: int64) (selector: string) =
    let hooks = Js.Runtime.HostInteropRegistry.getDomHooks()
    match hooks.QuerySelectorAllCount, hooks.QuerySelectorAllNth with
    | Some countFn, Some nthFn ->
        let rootHandle =
            match tryGetBridgeHandleBits ctx rootBits with
            | Some handleBits ->
                let handleVal = JsValue.FromBits(int32 handleBits)
                if handleVal.IsNumber && handleVal.IsInt32 then handleVal.ToInt32() else 0
            | None ->
                0
        let count = max 0 (countFn rootHandle selector)
        let items =
            [|
                for i in 0 .. count - 1 do
                    let handle = nthFn rootHandle selector i
                    if handle > 0 then
                        let wrapped = wrapBridgeHandle ctx (int64 (mkSmi handle)) "__bridgeElementProto"
                        if wrapped <> int64 jsNull && wrapped <> int64 jsUndefined then
                            yield wrapped
            |]
        Some (Js.Runtime.ObjectDef.arrayValue items)
    | _ ->
        None

let private tryQuerySelectorDirect (ctx: RuntimeExecContext) (rootBits: int64) (selector: string) =
    let hooks = Js.Runtime.HostInteropRegistry.getDomHooks()
    match hooks.QuerySelectorAllNth with
    | Some nthFn ->
        let rootHandle =
            match tryGetBridgeHandleBits ctx rootBits with
            | Some handleBits ->
                let handleVal = JsValue.FromBits(int32 handleBits)
                if handleVal.IsNumber && handleVal.IsInt32 then handleVal.ToInt32() else 0
            | None ->
                0
        let handle = nthFn rootHandle selector 0
        if handle > 0 then
            Some (wrapBridgeHandle ctx (int64 (mkSmi handle)) "__bridgeElementProto")
        else
            Some (int64 jsNull)
    | None ->
        None

let private tryGetByShadowProto (ctx: RuntimeExecContext) (objBits: int64) (name: string) =
    if name = "__proto_shadow__" then
        None
    else
        let protoShadowBits =
            match ctx.Jit with
            | Some jit -> Js.Compile.Compile.invokeObjGetByNameManaged jit objBits (boxString "__proto_shadow__")
            | None -> getNamedProperty objBits "__proto_shadow__"
        if runtimeExecTracePropsEnabled() && isTrackedPropName name then
            tracePropLoad "shadow-proto" objBits "__proto_shadow__" protoShadowBits
        if isObjectLikeBits protoShadowBits then
            let valueBits =
                match ctx.Jit with
                | Some jit -> Js.Compile.Compile.invokeObjGetByNameManaged jit protoShadowBits (boxString name)
                | None -> getNamedProperty protoShadowBits name
            let valueBits = materializeAccessorIfNeeded ctx valueBits
            if runtimeExecTracePropsEnabled() && isTrackedPropName name then
                tracePropLoad "shadow-hit" protoShadowBits name valueBits
            if valueBits <> 3L && valueBits <> int64 jsUndefined then Some valueBits else None
        else
            None

let private tryGetByBridgeProto (ctx: RuntimeExecContext) (objBits: int64) (name: string) =
    let protoBits =
        match tryGetGlobal "__bridgeElementProto" with
        | Some stored when stored <> 0L -> stored
        | _ -> getGlobalProperty "__bridgeElementProto"
    if isObjectLikeBits protoBits then
        let valueBits =
            match ctx.Jit with
            | Some jit -> Js.Compile.Compile.invokeObjGetByNameManaged jit protoBits (boxString name)
            | None -> getNamedProperty protoBits name
        let valueBits = materializeAccessorIfNeeded ctx valueBits
        if runtimeExecTracePropsEnabled() && isTrackedPropName name then
            tracePropLoad "bridge-proto" protoBits name valueBits
        if valueBits <> 3L && valueBits <> int64 jsUndefined then Some valueBits else None
    else
        None

let private readName (frame: Frame) = function
    | Local slot -> frame.Locals.[slot]
    | Capture(depth, slot) -> (lookupCaptureFrame frame depth).Locals.[slot]
    | Global name ->
        match tryGetGlobal name with
        | Some stored when stored <> 0L -> stored
        | _ ->
            let live = getGlobalProperty name
            if live <> 0L && live <> int64 jsUndefined then live
            else int64 jsUndefined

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

let private expectInt32SmiOp name (aBits: int64) (bBits: int64) =
    let aVal = JsValue.FromBits(int32 aBits)
    let bVal = JsValue.FromBits(int32 bBits)
    if aVal.IsNumber && bVal.IsNumber && aVal.IsInt32 && bVal.IsInt32 then
        aVal.ToInt32(), bVal.ToInt32()
    else
        unsupported "runtime-backed scaffold only supports %s on int32 smis" name

let rec private evalFunctionBody (ctx: RuntimeExecContext) (parentFrame: Frame option) (selfBits: int64) (thisBits: int64) (fn: FunctionDef) (argValues: int64 list) =
    let callFrame = allocFrame fn.Scope parentFrame thisBits
    fn.Scope.Slots
    |> List.tryFind (fun (_, _, kind) -> kind = FunctionName)
    |> Option.iter (fun (_, slot, _) -> callFrame.Locals.[slot] <- selfBits)
    fn.Parameters
    |> List.iteri (fun idx (_, slot) ->
        let arg = if idx < argValues.Length then argValues[idx] else int64 jsUndefined
        callFrame.Locals.[slot] <- arg)
    fn.RestParameter
    |> Option.iter (fun (_, slot) ->
        match ctx.Jit with
        | Some jit ->
            let restValues =
                if argValues.Length > fn.Parameters.Length then argValues |> List.skip fn.Parameters.Length
                else []
            callFrame.Locals.[slot] <- allocArgsArray jit restValues
        | None ->
            callFrame.Locals.[slot] <- int64 jsUndefined)
    hoistFunctionDecls ctx callFrame fn.Body
    match evalStmtList ctx callFrame fn.Body with
    | ExecReturn value -> value
    | ExecNormal -> int64 jsUndefined
    | ExecBreak label -> unsupported "function break escaped with label %A" label
    | ExecContinue label -> unsupported "function continue escaped with label %A" label

and private makeFunctionValue (ctx: RuntimeExecContext) (parentFrame: Frame option) (fn: FunctionDef) : int64 =
    match ctx.Jit with
    | Some jit ->
        let fnBitsRef = ref 0L
        let handler (methodFrame: nativeint) =
            try
                let thisBits = Js.Compile.Compile.MethodFrame.thisArg methodFrame
                let argc = int (Js.Compile.Compile.MethodFrame.argCount methodFrame)
                let args = Array.init argc (fun i -> Js.Compile.Compile.MethodFrame.arg methodFrame i) |> Array.toList
                evalFunctionBody ctx parentFrame fnBitsRef.Value thisBits fn args
            with ex ->
                eprintfn "[baseline-runtime-exec] managed fn callback failed name=%s scope=%d ex=%s" (fn.Name |> Option.defaultValue "<anonymous>") fn.Scope.ScopeId (ex.ToString())
                int64 jsUndefined
        let codeAddr =
            Js.Compile.Compile.registerJsCallTrampoline
                jit
                (fn.Name |> Option.defaultValue "<baseline-v2>")
                handler
        let bits = int64 (Js.Compile.BridgeClass.createFunction codeAddr)
        fnBitsRef.Value <- bits
        ctx.FunctionClosures.[bits] <- { ParentFrame = parentFrame; Function = fn }
        bits
    | None ->
        unsupported "runtime-backed scaffold needs a JIT context for function values"

and private evalExpr (ctx: RuntimeExecContext) (frame: Frame) = function
    | Literal lit -> boxLiteral lit
    | This -> frame.ThisValue
    | Read nameRef -> readName frame nameRef
    | LoadProp(obj, Named name) ->
        let objBits = evalExpr ctx frame obj
        let styleMarker =
            if name <> "__bre_styleTarget" then
                tryGetOwnNamedProperty ctx objBits "__bre_styleTarget"
            else
                None
        let valueBits =
            match styleMarker with
            | Some _ when name <> "__bre_styleTarget" ->
                tryGetOwnNamedProperty ctx objBits name |> Option.defaultValue (int64 jsUndefined)
            | _ ->
                match tryGetComputedStyleProperty ctx objBits name with
                | Some computedStyleBits ->
                    computedStyleBits
                | None ->
                    let valueBits =
                        match ctx.Jit with
                        | Some jit -> Js.Compile.Compile.invokeObjGetByNameManaged jit objBits (boxString name)
                        | None -> getNamedProperty objBits name
                    let valueBits = materializeAccessorIfNeeded ctx valueBits
                    if valueBits = 3L || valueBits = int64 jsUndefined then
                        tryGetByShadowProto ctx objBits name
                        |> Option.orElseWith (fun () -> tryGetByBridgeProto ctx objBits name)
                        |> Option.orElseWith (fun () ->
                            if name = "classList" then
                                let synthesized = synthesizeClassListObject ctx objBits
                                if synthesized <> int64 jsUndefined then Some synthesized else None
                            elif name = "style" then
                                let synthesized = synthesizeStyleObject ctx objBits
                                if synthesized <> int64 jsUndefined then Some synthesized else None
                            elif name = "children" then
                                let synthesized = synthesizeChildrenObject ctx objBits
                                if synthesized <> int64 jsUndefined then Some synthesized else None
                            elif name = "className" then
                                match ctx.Jit with
                                | Some jit ->
                                    let handleBits = Js.Compile.Compile.invokeObjGetByNameManaged jit objBits (boxString "__h")
                                    Some (Js.Compile.Compile.invokeBridgeGetClassNameManaged jit handleBits)
                                | None -> None
                            elif name = "textContent" || name = "innerText" then
                                match ctx.Jit with
                                | Some jit ->
                                    let handleBits = Js.Compile.Compile.invokeObjGetByNameManaged jit objBits (boxString "__h")
                                    Some (Js.Compile.Compile.invokeBridgeGetTextContentManaged jit handleBits)
                                | None -> None
                            else
                                None)
                        |> Option.defaultValue valueBits
                    else
                        valueBits
        if isTrackedPropName name then
            tracePropLoad "named" objBits name valueBits
        valueBits
    | LoadProp(obj, Computed key) ->
        let objBits = evalExpr ctx frame obj
        let keyBits = evalExpr ctx frame key
        match tryResolveArrayAbsAndLen objBits, tryArrayIndexKey keyBits with
        | Some(absPtr, len), Some idx when idx < len ->
            int64 (Marshal.ReadInt32(absPtr + nativeint (8 + idx * 4)))
        | _ ->
            let keyName = valueToStringBits keyBits
            let valueBits =
                match tryGetComputedStyleProperty ctx objBits keyName with
                | Some computedStyleBits ->
                    computedStyleBits
                | None ->
                    let valueBits =
                        match ctx.Jit with
                        | Some jit -> Js.Compile.Compile.invokeObjGetByNameManaged jit objBits (boxString keyName)
                        | None -> getNamedProperty objBits keyName
                    let valueBits = materializeAccessorIfNeeded ctx valueBits
                    if valueBits = 3L || valueBits = int64 jsUndefined then
                        tryGetByShadowProto ctx objBits keyName
                        |> Option.orElseWith (fun () -> tryGetByBridgeProto ctx objBits keyName)
                        |> Option.defaultValue valueBits
                    else
                        valueBits
            if isTrackedPropName keyName then
                tracePropLoad "computed" objBits keyName valueBits
            valueBits
    | AssignName(nameRef, valueExpr) ->
        let valueBits = evalExpr ctx frame valueExpr
        writeName frame nameRef valueBits
        valueBits
    | StoreProp(obj, Named name, valueExpr) ->
        let objBits = evalExpr ctx frame obj
        let valueBits = evalExpr ctx frame valueExpr
        match tryGetOwnNamedProperty ctx objBits "__bre_styleTarget", ctx.Jit with
        | Some handleBits, Some jit when name <> "__bre_styleTarget" ->
            Js.Compile.Compile.invokeBridgeSetStyleManaged jit handleBits (boxString name) valueBits |> ignore
            setOwnNamedProperty ctx objBits name valueBits
        | _, Some jit when name = "className" ->
            let handleBits = Js.Compile.Compile.invokeObjGetByNameManaged jit objBits (boxString "__h")
            Js.Compile.Compile.invokeBridgeSetClassNameManaged jit handleBits valueBits |> ignore
        | _, Some jit when name = "textContent" || name = "innerText" ->
            let handleBits = Js.Compile.Compile.invokeObjGetByNameManaged jit objBits (boxString "__h")
            Js.Compile.Compile.invokeBridgeSetTextContentManaged jit handleBits valueBits |> ignore
        | _, Some jit -> Js.Compile.Compile.invokeObjSetByValManaged jit objBits (boxString name) valueBits |> ignore
        | _, None -> setNamedProperty objBits name valueBits
        valueBits
    | StoreProp(obj, Computed key, valueExpr) ->
        let objBits = evalExpr ctx frame obj
        let keyBits = evalExpr ctx frame key
        let valueBits = evalExpr ctx frame valueExpr
        match tryResolveArrayAbsAndLen objBits, tryArrayIndexKey keyBits with
        | Some(absPtr, len), Some idx when idx < len ->
            Marshal.WriteInt32(absPtr + nativeint (8 + idx * 4), int32 valueBits)
            valueBits
        | _ ->
            match ctx.Jit with
            | Some jit -> Js.Compile.Compile.invokeObjSetByValManaged jit objBits keyBits valueBits |> ignore
            | None -> setNamedProperty objBits (valueToStringBits keyBits) valueBits
            valueBits
    | Unary(Js.Lang.Ast.UnaryOp.Not, inner) ->
        if isTruthyBits (evalExpr ctx frame inner) then int64 jsFalse else int64 jsTrue
    | Unary(Js.Lang.Ast.UnaryOp.Neg, inner) ->
        let valueBits = evalExpr ctx frame inner
        let value = JsValue.FromBits(int32 valueBits)
        if value.IsNumber && value.IsInt32 then int64 (mkSmi (-value.ToInt32()))
        else unsupported "runtime-backed scaffold only supports unary Neg on int32 smis"
    | Unary(Js.Lang.Ast.UnaryOp.Pos, inner) ->
        let valueBits = evalExpr ctx frame inner
        let value = JsValue.FromBits(int32 valueBits)
        if value.IsNumber && value.IsInt32 then valueBits
        else unsupported "runtime-backed scaffold only supports unary Pos on int32 smis"
    | Unary(Js.Lang.Ast.UnaryOp.BitNot, inner) ->
        let valueBits = evalExpr ctx frame inner
        let value = JsValue.FromBits(int32 valueBits)
        if value.IsNumber && value.IsInt32 then int64 (mkSmi (~~~(value.ToInt32())))
        else unsupported "runtime-backed scaffold only supports unary BitNot on int32 smis"
    | Unary(Js.Lang.Ast.UnaryOp.TypeOf, inner) ->
        let value = evalExpr ctx frame inner |> int32 |> JsValue.FromBits
        let text =
            if value.IsUndefined then "undefined"
            elif value.IsBool then "boolean"
            elif value.IsNumber then "number"
            elif value.IsString then "string"
            elif value.IsFunction then "function"
            else "object"
        boxString text
    | Unary(Js.Lang.Ast.UnaryOp.Void, inner) ->
        evalExpr ctx frame inner |> ignore
        int64 jsUndefined
    | Unary(op, _) ->
        unsupported "runtime-backed scaffold does not yet implement unary op %A" op
    | Binary(Js.Lang.Ast.BinOp.Add, a, b) ->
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
    | Binary(Js.Lang.Ast.BinOp.Sub, a, b) ->
        let ai, bi = expectInt32SmiOp "Sub" (evalExpr ctx frame a) (evalExpr ctx frame b)
        int64 (mkSmi (ai - bi))
    | Binary(Js.Lang.Ast.BinOp.Mul, a, b) ->
        let ai, bi = expectInt32SmiOp "Mul" (evalExpr ctx frame a) (evalExpr ctx frame b)
        int64 (mkSmi (ai * bi))
    | Binary(Js.Lang.Ast.BinOp.Div, a, b) ->
        let ai, bi = expectInt32SmiOp "Div" (evalExpr ctx frame a) (evalExpr ctx frame b)
        if bi = 0 then unsupported "runtime-backed scaffold does not yet implement division by zero"
        int64 (mkSmi (ai / bi))
    | Binary(Js.Lang.Ast.BinOp.Mod, a, b) ->
        let ai, bi = expectInt32SmiOp "Mod" (evalExpr ctx frame a) (evalExpr ctx frame b)
        if bi = 0 then unsupported "runtime-backed scaffold does not yet implement modulo by zero"
        int64 (mkSmi (ai % bi))
    | Binary(Js.Lang.Ast.BinOp.Lt, a, b) ->
        let ai, bi = expectInt32SmiOp "Lt" (evalExpr ctx frame a) (evalExpr ctx frame b)
        if ai < bi then int64 jsTrue else int64 jsFalse
    | Binary(Js.Lang.Ast.BinOp.Gt, a, b) ->
        let ai, bi = expectInt32SmiOp "Gt" (evalExpr ctx frame a) (evalExpr ctx frame b)
        if ai > bi then int64 jsTrue else int64 jsFalse
    | Binary(Js.Lang.Ast.BinOp.Le, a, b) ->
        let ai, bi = expectInt32SmiOp "Le" (evalExpr ctx frame a) (evalExpr ctx frame b)
        if ai <= bi then int64 jsTrue else int64 jsFalse
    | Binary(Js.Lang.Ast.BinOp.Ge, a, b) ->
        let ai, bi = expectInt32SmiOp "Ge" (evalExpr ctx frame a) (evalExpr ctx frame b)
        if ai >= bi then int64 jsTrue else int64 jsFalse
    | Binary(Js.Lang.Ast.BinOp.Eq, a, b) ->
        if strictEqBits (evalExpr ctx frame a) (evalExpr ctx frame b) then int64 jsTrue else int64 jsFalse
    | Binary(Js.Lang.Ast.BinOp.Ne, a, b) ->
        if strictEqBits (evalExpr ctx frame a) (evalExpr ctx frame b) then int64 jsFalse else int64 jsTrue
    | Binary(Js.Lang.Ast.BinOp.StrictEq, a, b) ->
        if strictEqBits (evalExpr ctx frame a) (evalExpr ctx frame b) then int64 jsTrue else int64 jsFalse
    | Binary(Js.Lang.Ast.BinOp.StrictNe, a, b) ->
        if strictEqBits (evalExpr ctx frame a) (evalExpr ctx frame b) then int64 jsFalse else int64 jsTrue
    | Binary(Js.Lang.Ast.BinOp.And, a, b) ->
        let av = evalExpr ctx frame a
        if isTruthyBits av then evalExpr ctx frame b else av
    | Binary(Js.Lang.Ast.BinOp.Or, a, b) ->
        let av = evalExpr ctx frame a
        if isTruthyBits av then av else evalExpr ctx frame b
    | Binary(Js.Lang.Ast.BinOp.NullCoalesce, a, b) ->
        let av = evalExpr ctx frame a
        if av = int64 jsUndefined || av = int64 jsNull then evalExpr ctx frame b else av
    | Binary(op, _, _) ->
        unsupported "runtime-backed scaffold does not yet implement binary op %A" op
    | Conditional(cond, thn, els) ->
        if isTruthyBits (evalExpr ctx frame cond) then evalExpr ctx frame thn else evalExpr ctx frame els
    | Sequence exprs ->
        exprs |> List.fold (fun _ expr -> evalExpr ctx frame expr) (int64 jsUndefined)
    | Function fn ->
        makeFunctionValue ctx (Some frame) fn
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
        items |> List.map (evalExpr ctx frame) |> List.toArray |> Js.Runtime.ObjectDef.arrayValue
    | Call(LoadProp(objExpr, Named "push"), Some thisExpr, args) ->
        match ctx.Jit with
        | Some jit ->
            let rawThisBits = evalExpr ctx frame thisExpr
            let rawObjBits = evalExpr ctx frame objExpr
            let thisBits = normalizeForwardedArrayBits rawThisBits
            let objBits = normalizeForwardedArrayBits rawObjBits
            match thisExpr with
            | Read nameRef when thisBits <> rawThisBits -> writeName frame nameRef thisBits
            | _ -> ()
            match objExpr with
            | Read nameRef when objBits <> rawObjBits -> writeName frame nameRef objBits
            | _ -> ()
            if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_PUSH") = "1" then
                eprintfn "[bre-push-pre] this=%d obj=%d rawThis=%d rawObj=%d" thisBits objBits rawThisBits rawObjBits
            if thisBits <> objBits then
                unsupported "runtime-backed scaffold expected method receiver and object expression to agree for push"
            match tryResolveArrayAbsAndLen thisBits with
            | Some _ ->
                match args with
                | [argExpr] ->
                    let valueBits = evalExpr ctx frame argExpr
                    let resultBits =
                        match thisExpr, objExpr with
                        | Read nameRef, Read _ ->
                            let newArrBits, lenBits = appendArrayFresh thisBits valueBits
                            writeName frame nameRef newArrBits
                            lenBits
                        | _ -> Js.Runtime.ObjectDef.arrayPushValue thisBits valueBits
                    if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_PUSH") = "1" then
                        eprintfn "[bre-push-call] this=%d value=%d result=%d" thisBits valueBits resultBits
                    resultBits
                | _ ->
                    unsupported "runtime-backed scaffold only supports Array.prototype.push with one argument for now"
            | _ ->
                let calleeBits = getNamedProperty thisBits "push"
                let argValues = args |> List.map (evalExpr ctx frame)
                let argsArrayBits = allocArgsArray jit argValues
                Js.Compile.Compile.invokeFnApplyManaged jit calleeBits thisBits argsArrayBits
        | None ->
            unsupported "runtime-backed scaffold needs a JIT context for calls"
    | Call(LoadProp(objExpr, Named "querySelectorAll"), Some _, [selectorExpr]) ->
        let objBits = evalExpr ctx frame objExpr
        let selector = valueToStringBits (evalExpr ctx frame selectorExpr)
        match tryQuerySelectorAllDirect ctx objBits selector with
        | Some resultBits -> resultBits
        | None -> unsupported "runtime-backed scaffold could not resolve querySelectorAll directly"
    | Call(LoadProp(objExpr, Named "querySelector"), Some _, [selectorExpr]) ->
        let objBits = evalExpr ctx frame objExpr
        let selector = valueToStringBits (evalExpr ctx frame selectorExpr)
        match tryQuerySelectorDirect ctx objBits selector with
        | Some resultBits -> resultBits
        | None -> unsupported "runtime-backed scaffold could not resolve querySelector directly"
    | Call(LoadProp(objExpr, Named "matches"), Some _, [selectorExpr]) ->
        let objBits = evalExpr ctx frame objExpr
        let selector = valueToStringBits (evalExpr ctx frame selectorExpr)
        let hooks = Js.Runtime.HostInteropRegistry.getDomHooks()
        match hooks.Matches, tryGetBridgeHandleBits ctx objBits with
        | Some matchesFn, Some handleBits ->
            let handleVal = JsValue.FromBits(int32 handleBits)
            if handleVal.IsNumber && handleVal.IsInt32 then
                if matchesFn (handleVal.ToInt32()) selector then int64 jsTrue else int64 jsFalse
            else
                int64 jsFalse
        | _ ->
            unsupported "runtime-backed scaffold could not resolve matches directly"
    | Call(LoadProp(objExpr, Named "getComputedStyle"), Some _, [targetExpr]) ->
        let objBits = evalExpr ctx frame objExpr
        let globalThisBits = getGlobalThis ()
        let windowBits = getRuntimeGlobalValue "window"
        if strictEqBits objBits globalThisBits || strictEqBits objBits windowBits then
            let targetBits = evalExpr ctx frame targetExpr
            let styleBits = synthesizeComputedStyleObject ctx targetBits
            if styleBits <> int64 jsUndefined then styleBits
            else unsupported "runtime-backed scaffold could not resolve getComputedStyle directly"
        else
            unsupported "runtime-backed scaffold only supports window.getComputedStyle directly"
    | Call(calleeExpr, thisArgOpt, args) ->
        match ctx.Jit with
        | Some jit ->
            let calleeBits = evalExpr ctx frame calleeExpr
            let thisBits =
                match thisArgOpt with
                | Some thisExpr -> evalExpr ctx frame thisExpr
                | None -> getGlobalThis ()
            let argValues = args |> List.map (evalExpr ctx frame)
            let argsArrayBits = allocArgsArray jit argValues
            if System.Environment.GetEnvironmentVariable("JS_BASELINE_RUNTIME_EXEC_TRACE_CALLS") = "1" then
                let calleeTag =
                    if Js.Value.Tagged.isHeap (int32 calleeBits) then
                        int (Js.Value.Tagged.readHeapTagVal (int32 calleeBits))
                    else
                        -1
                eprintfn "[bre-call] callee=%d tag=%d this=%d argc=%d hasThis=%b"
                    calleeBits calleeTag thisBits argValues.Length thisArgOpt.IsSome
            match ctx.FunctionClosures.TryGetValue calleeBits with
            | true, closure ->
                evalFunctionBody ctx closure.ParentFrame calleeBits thisBits closure.Function argValues
            | _ ->
                Js.Compile.Compile.invokeFnApplyManaged jit calleeBits thisBits argsArrayBits
        | None ->
            unsupported "runtime-backed scaffold needs a JIT context for calls"
    | Construct(calleeExpr, args) ->
        match ctx.Jit with
        | Some jit ->
            let calleeBits = evalExpr ctx frame calleeExpr
            let prototypeBits =
                let proto = getNamedProperty calleeBits "prototype"
                if isObjectLikeBits proto then proto else objectPrototypeBits ()
            let thisObjBits =
                defineObjectRaw {
                    DebugName = Some "BaselineRuntimeExec.ConstructThis"
                    Prototype = Some prototypeBits
                    SlotCapacity = Some 8
                    Properties = []
                }
            let argValues = args |> List.map (evalExpr ctx frame)
            let resultBits =
                match ctx.FunctionClosures.TryGetValue calleeBits with
                | true, closure -> evalFunctionBody ctx closure.ParentFrame calleeBits thisObjBits closure.Function argValues
                | _ ->
                    let argsArrayBits = allocArgsArray jit argValues
                    Js.Compile.Compile.invokeFnApplyManaged jit calleeBits thisObjBits argsArrayBits
            if isObjectLikeBits resultBits then resultBits else thisObjBits
        | None ->
            unsupported "runtime-backed scaffold needs a JIT context for construct"
    | unsupportedExpr ->
        unsupported "runtime-backed scaffold does not yet implement expr shape %A" unsupportedExpr

and private hoistFunctionDecls (ctx: RuntimeExecContext) (frame: Frame) (stmts: Stmt list) =
    for stmt in stmts do
        match stmt with
        | FunctionDecl(decl, fn) ->
            frame.Locals.[decl.Slot] <- makeFunctionValue ctx (Some frame) fn
        | _ -> ()

and private evalStmtList (ctx: RuntimeExecContext) (frame: Frame) (stmts: Stmt list) =
    let stmtArr = List.toArray stmts
    let mutable control = ExecNormal
    let mutable idx = 0
    while idx < stmtArr.Length && control = ExecNormal do
        if runtimeExecTraceStmtsEnabled() then
            eprintfn "[bre-stmt] scope=%d idx=%d kind=%s" frame.Scope.ScopeId idx (stmtKindName stmtArr.[idx])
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
        hoistFunctionDecls ctx inner body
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
    | While(cond, body) ->
        let mutable finished = false
        let mutable result = ExecNormal
        let mutable iter = 0
        while not finished && isTruthyBits (evalExpr ctx frame cond) do
            iter <- iter + 1
            if runtimeExecTraceStmtsEnabled() && iter % 1000 = 0 then
                eprintfn "[bre-loop] while scope=%d iter=%d" frame.Scope.ScopeId iter
            match evalStmtList ctx frame body with
            | ExecNormal
            | ExecContinue None -> ()
            | ExecBreak None ->
                finished <- true
                result <- ExecNormal
            | other ->
                finished <- true
                result <- other
        result
    | DoWhile(body, cond) ->
        let mutable first = true
        let mutable finished = false
        let mutable result = ExecNormal
        let mutable iter = 0
        while not finished && (first || isTruthyBits (evalExpr ctx frame cond)) do
            first <- false
            iter <- iter + 1
            if runtimeExecTraceStmtsEnabled() && iter % 1000 = 0 then
                eprintfn "[bre-loop] do-while scope=%d iter=%d" frame.Scope.ScopeId iter
            match evalStmtList ctx frame body with
            | ExecNormal
            | ExecContinue None -> ()
            | ExecBreak None ->
                finished <- true
                result <- ExecNormal
            | other ->
                finished <- true
                result <- other
        result
    | For(init, cond, step, body) ->
        init |> Option.iter (fun stmt -> evalStmt ctx frame stmt |> ignore)
        let testCond () = cond |> Option.map (evalExpr ctx frame >> isTruthyBits) |> Option.defaultValue true
        let mutable finished = false
        let mutable result = ExecNormal
        let mutable iter = 0
        while not finished && testCond() do
            iter <- iter + 1
            if runtimeExecTraceStmtsEnabled() && iter % 1000 = 0 then
                eprintfn "[bre-loop] for scope=%d iter=%d" frame.Scope.ScopeId iter
            match evalStmtList ctx frame body with
            | ExecNormal ->
                step |> Option.iter (evalExpr ctx frame >> ignore)
            | ExecContinue None ->
                step |> Option.iter (evalExpr ctx frame >> ignore)
            | ExecBreak None ->
                finished <- true
                result <- ExecNormal
            | other ->
                finished <- true
                result <- other
        result
    | Switch(discrExpr, cases) ->
        let discr = evalExpr ctx frame discrExpr
        let defaultIdx = cases |> List.tryFindIndex (fun c -> c.Test.IsNone)
        let startIdx =
            cases
            |> List.tryFindIndex (fun c ->
                match c.Test with
                | Some testExpr -> strictEqBits discr (evalExpr ctx frame testExpr)
                | None -> false)
            |> Option.orElse defaultIdx
        match startIdx with
        | None -> ExecNormal
        | Some idx ->
            let caseArr = List.toArray cases
            let mutable caseIdx = idx
            let mutable doneSwitch = false
            let mutable control = ExecNormal
            while not doneSwitch && caseIdx < caseArr.Length do
                match evalStmtList ctx frame caseArr.[caseIdx].Body with
                | ExecNormal -> caseIdx <- caseIdx + 1
                | ExecBreak None -> doneSwitch <- true
                | other -> control <- other; doneSwitch <- true
            control
    | FunctionDecl _ -> ExecNormal
    | Throw expr ->
        raise (RuntimeThrow (evalExpr ctx frame expr))
    | Try(body, catchClause, finallyBody) ->
        let mutable pendingThrow : int64 option = None
        let mutable control = ExecNormal
        try
            control <- evalStmtList ctx frame body
        with RuntimeThrow thrown ->
            match catchClause with
            | Some clause ->
                let catchFrame = allocFrame clause.Scope (Some frame) frame.ThisValue
                clause.BindingSlot |> Option.iter (fun slot -> catchFrame.Locals.[slot] <- thrown)
                hoistFunctionDecls ctx catchFrame clause.Body
                try
                    control <- evalStmtList ctx catchFrame clause.Body
                with RuntimeThrow thrown2 ->
                    pendingThrow <- Some thrown2
            | None ->
                pendingThrow <- Some thrown
        match finallyBody with
        | Some finallyStmts ->
            try
                match evalStmtList ctx frame finallyStmts with
                | ExecNormal ->
                    match pendingThrow with
                    | Some thrown -> raise (RuntimeThrow thrown)
                    | None -> control
                | abrupt -> abrupt
            with RuntimeThrow thrown -> raise (RuntimeThrow thrown)
        | None ->
            match pendingThrow with
            | Some thrown -> raise (RuntimeThrow thrown)
            | None -> control
    | ForIn _
    | ForOf _ ->
        unsupported "runtime-backed scaffold does not yet implement for-in/of"

let private evalProgramWithContext (ctx: RuntimeExecContext) (program: Program) : int64 =
    initGlobalThis () |> ignore
    let globalThis = getGlobalThis ()
    let frame = allocFrame program.TopScope None globalThis
    hoistFunctionDecls ctx frame program.Body
    match evalStmtList ctx frame program.Body with
    | ExecReturn value -> value
    | ExecNormal -> int64 jsUndefined
    | ExecBreak label -> unsupported "top-level break escaped with label %A" label
    | ExecContinue label -> unsupported "top-level continue escaped with label %A" label

let evalProgramWithJit (jit: JitCompiler) (program: Program) : int64 =
    evalProgramWithContext { emptyContext with Jit = Some jit } program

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

let compileWithJit (jit: JitCompiler) (source: string) : Js.Compile.Compile.CompiledFuncWithHeap =
    let program = source |> parse |> Js.Compile.BaselineResolve.compileProgram
    Js.Compile.Compile.CompiledFuncWithHeap(fun _ ->
        try
            evalProgramWithJit jit program
        with ex ->
            eprintfn "[baseline-runtime-exec] top-level script failed: %s" (ex.ToString())
            raise ex)

let ensureInstalled () =
    Js.Compile.Compile.baselineRuntimeExecCompileHook <- Some compileWithJit

do ensureInstalled ()
