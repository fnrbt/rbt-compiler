/// QuoteLang Compiler: F# quotation to IR compiler
/// Translates F# quotations (<@ ... @>) to imperative IR (HighLang)
module Js.QuoteLang.Compile

open System
open System.Reflection
open System.Collections.Generic
open System.Threading
open Microsoft.FSharp.Quotations
open Microsoft.FSharp.Quotations.ExprShape
open Microsoft.FSharp.Quotations.Patterns
open Microsoft.FSharp.Quotations.DerivedPatterns
open Microsoft.FSharp.Reflection
open Js.IR.Types
open Js.IR.StructLayout

module Ident = Js.IR.Ident

/// Alias for HighLang to avoid conflicts with Quotations.Expr
module HL = Js.IR.HighLang

// ============================================================================
// Builtin Registry Integration
// ============================================================================

/// HashSet of registered builtin MethodInfos (uses reference equality)
/// This is populated by BuiltinRegistry when builtins are registered
let private registeredBuiltins = HashSet<MethodInfo>()

/// Check if a MethodInfo is a registered builtin
let isRegisteredBuiltin (mi: MethodInfo) : bool =
    registeredBuiltins.Contains(mi)

/// Register a MethodInfo as a builtin (called by BuiltinRegistry)
let registerBuiltinMethod (mi: MethodInfo) : unit =
    registeredBuiltins.Add(mi) |> ignore

// Markers are defined in QuoteLang.fs - compiler recognizes them by name

// ============================================================================
// Type tracking during compilation
// ============================================================================

/// Tracked type information for a variable
type TrackedType =
    | TInt64
    | TInt32
    | TInt16
    | TInt8
    | TPtr                           // Untyped pointer
    | TFieldPtr of ValueKind         // Pointer to a primitive layout field of the kind its layout declares
    | TStructPtr of StructLayout     // Pointer to struct
    | TArrayPtr of LayoutType        // Pointer to array elements (full type info)
    | TJsVal                         // JsVal discriminated union
    | THeapVal                       // HeapVal discriminated union
    | TJsArgs                        // Opaque current JS-call argument list

type MemoryAccessMode =
    | GcManagedOnly
    | TypedPointers
    | RawMemory

type AllocationMode =
    | NoGcAllocation
    | GcAllocation

type CompileOptions = {
    MemoryAccess: MemoryAccessMode
    Allocation: AllocationMode
}

type BuiltinMode =
    | RuntimeGc
    | LowLevelNoGc

let gcSafeOptions = { MemoryAccess = GcManagedOnly; Allocation = GcAllocation }
let typedUnsafeOptions = { MemoryAccess = TypedPointers; Allocation = NoGcAllocation }
let rawMemoryOptions = { MemoryAccess = RawMemory; Allocation = NoGcAllocation }

let optionsForBuiltinMode = function
    | RuntimeGc -> gcSafeOptions
    | LowLevelNoGc -> typedUnsafeOptions

let private activeOptions = new System.Threading.AsyncLocal<CompileOptions>()

let private currentOptions () =
    let options = activeOptions.Value
    if obj.ReferenceEquals(options, null) then rawMemoryOptions else options

let private withOptions (options: CompileOptions) (compile: unit -> 'T) =
    let previous = activeOptions.Value
    activeOptions.Value <- options
    try compile()
    finally activeOptions.Value <- previous

let mutable private tempCounter = 0

let private freshIdent prefix =
    let n = Interlocked.Increment(&tempCounter)
    Ident.gen (sprintf "%s_%d" prefix n)

/// `value`, a JS value - one the compiler computes (an immediate, a Smi, a number) or the result of
/// a builtin that returns one -, bound to an identifier stated a JS value: whatever it joins with or
/// flows into holds a JS value.
let private statedJsValue (value: HL.Expr) =
    let v = freshIdent "__js_value" |> Ident.withKind ValueKind.Value
    HL.Let([v], value, HL.Var v)

let private requireRawMemory (name: string) =
    match (currentOptions()).MemoryAccess with
    | RawMemory -> ()
    | GcManagedOnly
    | TypedPointers ->
        failwithf "QuoteLang raw memory marker '%s' is not available in this mode; use typed pointer/array accessors instead" name

let private requireTypedPointerMemory (name: string) =
    match (currentOptions()).MemoryAccess with
    | TypedPointers
    | RawMemory -> ()
    | GcManagedOnly ->
        failwithf "QuoteLang typed pointer marker '%s' requires typed-unsafe mode" name

let private requireTypedPointerNoByteArithmetic (name: string) =
    match (currentOptions()).MemoryAccess with
    | RawMemory -> ()
    | TypedPointers ->
        failwithf "QuoteLang pointer byte arithmetic marker '%s' is not available in typed-unsafe mode; use fieldPtr/elemPtr/typed arrays" name
    | GcManagedOnly ->
        failwithf "QuoteLang pointer marker '%s' requires typed-unsafe mode" name

/// Type/id environment for quotation-local variables.
///
/// HighLang source-name uniquification is not currently active in the main
/// runtime pipeline, so QuoteLang must emit already-distinct generated
/// identifiers for lexical binders. NameIds is kept for older helper paths that
/// only carry variable names after quotation analysis.
type TypeEnv = {
    Types: Map<string, TrackedType>
    VarIds: Map<Var, Ident.Ident>
    NameIds: Map<string, Ident.Ident>
    /// The local functions in scope (`let rec`): a call of one is a direct call whose result kind
    /// the function's name states.
    Functions: Set<Ident.Ident>
}

let private emptyTypeEnv = {
    Types = Map.empty
    VarIds = Map.empty
    NameIds = Map.empty
    Functions = Set.empty
}

/// The value kind of a variable of this F# type, when the type says it (the kind its identifier carries).
/// A JS value is a tagged word; bool / char / 8- and 16-bit integers are raw integers; float is raw
/// f64 bits; a QuoteLang `Val` (the 32-bit form of a JS value) is a JS value. In the GC-managed mode
/// a JS value is always a JsHeap.Value, so an int64 or an int32 is an integer; in the raw-memory
/// modes they say nothing yet: the int64-style runtime code keeps references in int64 variables.
let private valueKindOfType (ty: System.Type) : ValueKind option =
    if ty = typeof<int64> || ty = typeof<int32> || ty = typeof<uint32> || ty = typeof<uint64> then
        Some ValueKind.Int
    elif ty = typeof<Js.QuoteLang.JsHeap.Value>
       || ty = typeof<Js.QuoteLang.JsHeap.Name>
       || ty = typeof<Js.QuoteLang.QuoteLang.Val>
       || FSharpType.IsFunction ty
       || (ty.IsGenericType
           && (ty.GetGenericTypeDefinition() = typedefof<Js.QuoteLang.JsClass.Class<_>>
               || ty.GetGenericTypeDefinition() = typedefof<Js.QuoteLang.JsClass.Prototype<_>>)) then
        Some ValueKind.Value
    elif ty = typeof<int16> || ty = typeof<uint16>
         || ty = typeof<byte> || ty = typeof<sbyte> || ty = typeof<bool> || ty = typeof<char>
         || ty = typeof<unit> then
        Some ValueKind.Int
    elif ty = typeof<float> || ty = typeof<float32> then
        Some ValueKind.Float
    // A typed pointer, a typed array (its base address) or a native address: an address, never
    // a root.
    elif ty = typeof<nativeint>
         || (ty.IsGenericType
             && (ty.GetGenericTypeDefinition() = typedefof<Js.QuoteLang.TypedPtr.Ptr<_>>
                 || ty.GetGenericTypeDefinition() = typedefof<Js.QuoteLang.TypedPtr.Arr<_>>)) then
        Some ValueKind.RawAddr
    // An opaque host handle (a single-case union over an int64: HostBuffer.Chain, HostDom.NodeHandle, ...)
    // is an integer id.
    elif FSharpType.IsUnion(ty, true)
         && (let cases = FSharpType.GetUnionCases(ty, true)
             cases.Length = 1
             && (let fields = cases.[0].GetFields() in fields.Length = 1 && fields.[0].PropertyType = typeof<int64>)) then
        Some ValueKind.Int
    // F# records and tuples are heap records (NewRecord).
    elif not ty.IsValueType && (FSharpType.IsRecord ty || FSharpType.IsTuple ty) then
        Some ValueKind.Ref
    else
        None

/// `id` carrying the kind `var`'s F# type states, if it states one.
let private withVarKind (var: Var) (id: Ident.Ident) : Ident.Ident =
    match valueKindOfType var.Type with
    | Some kind -> Ident.withKind kind id
    | None -> id

/// The identifier of a builtin's parameter `var` (referenced by its name in the body), carrying
/// the kind its F# type states.
let parameterIdent (var: Var) : Ident.Ident = withVarKind var (Ident.gen var.Name)

/// The identifier of a builtin named `name` whose body has F# type `resultType`, carrying the kind
/// of what calls of it return.
let builtinNameIdent (name: string) (resultType: System.Type) : Ident.Ident =
    match valueKindOfType resultType with
    | Some kind -> Ident.genStated name kind
    | None -> Ident.gen name

let private bindVar (env: TypeEnv) (var: Var) (typ: TrackedType) =
    let id = withVarKind var (freshIdent var.Name)
    { env with
        Types = Map.add var.Name typ env.Types
        VarIds = Map.add var id env.VarIds
        NameIds = Map.add var.Name id env.NameIds },
    id

/// Bind `var` to `id` as given (its creator chose the kind `id` carries).
let private bindVarWithId (env: TypeEnv) (var: Var) (typ: TrackedType) (id: Ident.Ident) =
    { env with
        Types = Map.add var.Name typ env.Types
        VarIds = Map.add var id env.VarIds
        NameIds = Map.add var.Name id env.NameIds }

// ----------------------------------------------------------------------------
// JS-callable local functions
// ----------------------------------------------------------------------------
// Whether a quotation-local function takes a receiver is decided by how the
// quotation REGISTERS it, never by what its first parameter is called: a local
// function passed to a DSL marker parameter carrying [<JsCallable>]
// (JsHeap.functionValue, JsObjectDef/JsClass method and class definitions) is
// handed to JavaScript, JavaScript calls it with a receiver, and so its first
// parameter is its `this`. Every other local function is an ordinary helper.

/// The JS-callable local functions of the quotation being compiled.
let private jsCallableFunctions = new ThreadLocal<HashSet<Var>>(fun () -> HashSet<Var>())

let private isJsCallableParameter (p: ParameterInfo) =
    p.IsDefined(typeof<Js.QuoteLang.QuoteLang.JsCallableAttribute>, false)

/// Split a marker call's arguments into the local functions it registers as
/// JS-callable and everything else.
let private splitJsCallableArgs (mi: MethodInfo) (args: Expr list) : Var list * Expr list =
    let pars = mi.GetParameters()
    let registered = ResizeArray<Var>()
    let others = ResizeArray<Expr>()
    args
    |> List.iteri (fun i arg ->
        match arg with
        | Var v when i < pars.Length && isJsCallableParameter pars.[i] && FSharpType.IsFunction v.Type ->
            registered.Add v
        | _ -> others.Add arg)
    List.ofSeq registered, List.ofSeq others

/// Collect arguments in call order without rebuilding prefixes of the application spine.
let collectAppArgs (expr: Expr) : Expr * Expr list =
    let rec collect args = function
        | Application(f, arg) -> collect (arg :: args) f
        | head -> head, args
    collect [] expr

let private pushChildren (work: Stack<Expr>) args =
    for child in List.rev args do work.Push child

/// Find the JS-callable local functions of a quotation, and reject the uses
/// that would give such a function two calling conventions.
let private collectJsCallableFunctions (name: string) (expr: Expr) : HashSet<Var> =
    let registered = HashSet<Var>()
    let localFunctions = HashSet<Var>()
    let work = Stack<Expr>()
    work.Push expr
    while work.Count > 0 do
        let e = work.Pop()
        match e with
        | Let(v, Lambda(_, _), _) -> localFunctions.Add v |> ignore
        | LetRecursive(bindings, _) -> for (v, _) in bindings do localFunctions.Add v |> ignore
        | _ -> ()
        match e with
        | Call(target, mi, args) ->
            let vars, _ = splitJsCallableArgs mi args
            for v in vars do registered.Add v |> ignore
            pushChildren work args
            target |> Option.iter work.Push
        | ShapeVar _ -> ()
        | ShapeLambda(_, body) -> work.Push body
        | ShapeCombination(_, args) -> pushChildren work args
    for v in registered do
        if not (localFunctions.Contains v) then
            failwithf
                "QuoteLang (%s): '%s' is handed to JavaScript as a function but is not a let-bound local function, so its calling convention is unknown. Register the function where it is defined."
                name v.Name
    if registered.Count > 0 then
        // A JS-callable function is entered with the JS convention (receiver in
        // the `this` slot). A call through an F# function VALUE uses the plain
        // closure convention and cannot know its callee, so a JS-callable
        // function must never become one: it may only be called by name or be
        // registered.
        work.Push expr
        while work.Count > 0 do
            let e = work.Pop()
            match e with
            | Application(_, _) ->
                let callee, args = collectAppArgs e
                pushChildren work args
                match callee with
                | Var _ -> ()
                | _ -> work.Push callee
            | Call(target, mi, args) ->
                let _, others = splitJsCallableArgs mi args
                pushChildren work others
                target |> Option.iter work.Push
            | Var v when registered.Contains v ->
                failwithf
                    "QuoteLang (%s): '%s' is registered as a JS-callable function (its first parameter is the JS receiver), so it cannot also be used as an F# function value. Call it by name, or pass the JsHeap.functionValue it was registered as."
                    name v.Name
            | ShapeVar _ -> ()
            | ShapeLambda(_, body) -> work.Push body
            | ShapeCombination(_, args) -> pushChildren work args
    registered

let private withJsCallableFunctions (name: string) (expr: Expr) (compile: unit -> 'T) : 'T =
    let previous = jsCallableFunctions.Value
    jsCallableFunctions.Value <- collectJsCallableFunctions name expr
    try compile()
    finally jsCallableFunctions.Value <- previous

/// Bind the parameters of a local function and state its convention. The
/// receiver of a JS-callable function is its first parameter, and it must be
/// declared as a JS value: a function registered with JavaScript that has no
/// such parameter would read every argument from the wrong position.
let private bindFunctionParams (env: TypeEnv) (funcVar: Var) (parameters: Var list) : TypeEnv * HL.Params =
    if jsCallableFunctions.Value.Contains funcVar then
        match parameters with
        | receiver :: rest when receiver.Type = typeof<Js.QuoteLang.JsHeap.Value> ->
            let receiverId = withVarKind receiver (Ident.gen "this")
            let envWithReceiver = bindVarWithId env receiver TInt64 receiverId
            let envForBody, restIds =
                rest |> List.fold (fun (curEnv, ids) p ->
                    let nextEnv, paramId = bindVar curEnv p TInt64
                    (nextEnv, paramId :: ids)) (envWithReceiver, [])
            envForBody, HL.Params.withThis receiverId (List.rev restIds)
        | receiver :: _ ->
            failwithf
                "QuoteLang: JS-callable function '%s' does not declare its receiver. JavaScript passes `this` as the first argument, so the first parameter must be a JsHeap.Value (it is '%s: %s')."
                funcVar.Name receiver.Name receiver.Type.Name
        | [] ->
            failwithf "QuoteLang: JS-callable function '%s' has no parameters; it must declare its receiver (a JsHeap.Value) first." funcVar.Name
    else
        let envForBody, paramIds =
            parameters |> List.fold (fun (curEnv, ids) p ->
                let nextEnv, paramId = bindVar curEnv p TInt64
                (nextEnv, paramId :: ids)) (env, [])
        envForBody, HL.Params.plain (List.rev paramIds)

let private bindName (env: TypeEnv) (name: string) (typ: TrackedType) =
    let id = freshIdent name
    { env with
        Types = Map.add name typ env.Types
        NameIds = Map.add name id env.NameIds },
    id

let private tryFindType (env: TypeEnv) (name: string) =
    Map.tryFind name env.Types

let private identForVar (env: TypeEnv) (var: Var) =
    match Map.tryFind var env.VarIds with
    | Some id -> id
    | None ->
        match Map.tryFind var.Name env.NameIds with
        | Some id -> id
        | None -> Ident.gen var.Name

let private identForName (env: TypeEnv) (name: string) =
    Map.tryFind name env.NameIds |> Option.defaultValue (Ident.gen name)

/// Compilation context for tracking local functions
type CompileCtx = {
    TypeEnv: TypeEnv
    LocalFuncs: Set<string>  // Names of lifted local functions
    FuncFreeVars: Map<string, string list>  // Function name -> extra params (captured vars)
}

let emptyCtx = { TypeEnv = emptyTypeEnv; LocalFuncs = Set.empty; FuncFreeVars = Map.empty }

let private zext32To64 (expr: HL.Expr) =
    HL.Op(IAnd W64, [expr; HL.Lit (HL.LInt 0xFFFFFFFFL)])

let private flattenSequential (expr: Expr) =
    let pending = Stack<Expr>()
    let parts = ResizeArray<Expr>()
    pending.Push(expr)
    while pending.Count > 0 do
        match pending.Pop() with
        | Sequential(first, second) ->
            pending.Push(second)
            pending.Push(first)
        | part ->
            parts.Add(part)
    parts |> Seq.toList

let private intLit n = HL.Lit(HL.LInt n)

let private jsBuiltin name args =
    HL.javaScriptBuiltin name args

let private fsharpBuiltin name args =
    HL.fsharpBuiltin name args

let private sourceNeutralBuiltin name args =
    HL.sourceNeutralBuiltin name args

let private sharedAbiBuiltin name args =
    HL.sharedAbiBuiltin name args

let private runtimeBuiltin name args =
    HL.runtimeBuiltin name args

/// A call of a host builtin: the host ABI passes and returns tagged values (Smis, handles), so
/// its result is bound to an identifier stated a JS value.
let private hostBuiltin name args =
    match name with
    | "microtask_checkpoint"
    | "microtask_enqueue" ->
        statedJsValue (runtimeBuiltin name args)
    | _ ->
        statedJsValue (sharedAbiBuiltin name args)

let private registeredBuiltin name args =
    match Js.IR.BuiltinMetadata.semanticDomain name with
    | Js.IR.SemanticDomains.SourceNeutralSemantics ->
        sourceNeutralBuiltin name args
    | Js.IR.SemanticDomains.JavaScriptSemantics ->
        jsBuiltin name args
    | Js.IR.SemanticDomains.FSharpSemantics ->
        fsharpBuiltin name args
    | Js.IR.SemanticDomains.RuntimeSemantics ->
        runtimeBuiltin name args
    | Js.IR.SemanticDomains.SharedAbiSemantics ->
        sharedAbiBuiltin name args
    | Js.IR.SemanticDomains.UnknownSemantics ->
        failwithf "registered builtin marker has no semantic domain: %s" name

/// The Smi of the integer `value`: a JS value. obj_set_prop_flags takes its flags as one:
/// it reads a raw argument whose low three bits are 1 (flags 1, writable only) as a Smi.
let private mkSmiExpr (value: HL.Expr) =
    statedJsValue (HL.Op(IOr W64, [HL.Op(IShl W64, [value; intLit 3L]); intLit Tag.Smi]))

let private decodeSmiExpr (value: HL.Expr) =
    let signExt = HL.Op(IShl W64, [value; intLit 32L])
    let signExt = HL.Op(IShr W64, [signExt; intLit 32L])
    HL.Op(IShr W64, [signExt; intLit 3L])

let private jsStringHeaderConst (len: int) =
    1L ||| (int64 len <<< 8)

let private jsStringHeaderExpr (len: HL.Expr) =
    HL.Op(IOr W64, [intLit 1L; HL.Op(IShl W64, [len; intLit 8L])])

/// A read of a 32-bit integer field of an array header (the large layout's length and
/// capacity): the layout states the field an integer, so the load does (no mask).
let private arrayIntLoad (address: HL.Expr) =
    HL.Load(W32, LoadKind.stated ValueKind.Int, address)

/// The block of a new string of `len` code units (Str.create, Str.sub). A short one is
/// written at the allocation pointer, inside the nursery reserve (Context.nurseryReserveBytes,
/// 64 KB); a long one is allocated with its size (AllocBytes: checked against the nursery,
/// twice), so it cannot run past the semispace. A length the header cannot hold (24 bits:
/// TypedPtr.PrebuiltRangeError.MaxStringLength) or a negative one throws RangeError "Invalid
/// string length"; it used to wrap the length field silently (`s + s` past 2^24 code units). A
/// block the heap has no room for throws the same error.
let private jsStringAllocExpr (len: HL.Expr) =
    let limits = Js.QuoteLang.TypedPtr.PrebuiltRangeError.MaxStringLength
    let bytes =
        HL.Op(IAnd W64,
            [HL.Op(IAdd W64, [HL.Op(IShl W64, [len; HL.Lit (HL.LInt 1L)]); HL.Lit (HL.LInt 11L)])
             HL.Lit (HL.LInt -8L)])
    HL.IfRawBool(
        HL.Op(ICmp(W64, Lt), [len; HL.Lit (HL.LInt 16384L)]),
        HL.IfRawBool(
            HL.Op(ICmp(W64, Lt), [len; HL.Lit (HL.LInt 0L)]),
            HL.Seq(statedJsValue (HL.javaScriptBuiltin "js_throw_invalid_string_length" []), HL.Lit (HL.LInt 0L)),
            HL.runtimeBuiltin "AllocPtr" []),
        HL.IfRawBool(
            HL.Op(ICmp(W64, Gt), [len; HL.Lit (HL.LInt limits)]),
            HL.Seq(statedJsValue (HL.javaScriptBuiltin "js_throw_invalid_string_length" []), HL.Lit (HL.LInt 0L)),
            HL.runtimeBuiltin "AllocBytes"
                [bytes; HL.Lit (HL.LInt Js.QuoteLang.TypedPtr.PrebuiltRangeError.InvalidStringLength)]))

let private jsStringLengthFromHeaderExpr (header: HL.Expr) =
    HL.Op(IShrU W64, [header; intLit 8L])

/// The heap reference of the object at address `addr` (`addr - heapBase`). It is bound to an
/// identifier stated a reference, so the register holding it is a root by its kind.
let private heapRefOfAddress (addr: HL.Expr) =
    let r = freshIdent "__heap_ref" |> Ident.withKind ValueKind.Ref
    HL.Let([r], HL.Op(ISub W64, [addr; runtimeBuiltin "HeapBase" []]), HL.Var r)

let private stringFromCodeUnitExpr (code: HL.Expr) =
    let v = freshIdent "__js_string_char"
    let charRef = HL.Var v
    let header = jsStringHeaderConst 1
    let storeHeader = HL.Store(W32, charRef, HL.Lit(HL.LInt header))
    let storeCodeUnit = HL.Store(W16, HL.Op(IAdd W64, [charRef; intLit 4L]), code)
    let bump = runtimeBuiltin "AllocPtrSet" [HL.Op(IAdd W64, [charRef; intLit 8L])]
    let offset = heapRefOfAddress charRef
    HL.Let([v], runtimeBuiltin "AllocPtr" [], HL.Seq(storeHeader, HL.Seq(storeCodeUnit, HL.Seq(bump, offset))))

let private boolValueExpr (value: HL.Expr) =
    HL.IfRawBool(value, HL.Lit(HL.LBool true), HL.Lit(HL.LBool false))

let private jsStringLiteralExpr (s: string) =
    HL.Lit(HL.LString s)

let private jsRuntimeStringLiteralExpr (s: string) =
    let chars = s.ToCharArray()
    let len = chars.Length
    let stringId = freshIdent "__js_string_lit"
    let stringRef = HL.Var stringId
    let header = jsStringHeaderConst len
    let stores =
        [
            yield HL.Store(W32, stringRef, intLit header)
            for i = 0 to len - 1 do
                let addr = HL.Op(IAdd W64, [stringRef; intLit (int64 (4 + i * 2))])
                yield HL.Store(W16, addr, intLit (int64 (uint16 chars.[i])))
        ]
    let alignedSize = (4 + len * 2 + 7) &&& ~~~7
    let bump = runtimeBuiltin "AllocPtrSet" [HL.Op(IAdd W64, [stringRef; intLit (int64 alignedSize)])]
    let offset = heapRefOfAddress stringRef
    let body = (stores @ [bump; offset]) |> List.rev |> List.reduce (fun acc stmt -> HL.Seq(stmt, acc))
    HL.Let([stringId], runtimeBuiltin "AllocPtr" [], body)

let private jsHeapAbsExpr (value: HL.Expr) =
    HL.Op(IAdd W64, [zext32To64 value; runtimeBuiltin "HeapBase" []])

let mutable private hiddenSlotICNextIndex = -1L

let private allocHiddenSlotICIndex () =
    Interlocked.Increment(&hiddenSlotICNextIndex)

let private ctxAddrExpr (offset: int64) =
    HL.Op(IAdd W64, [runtimeBuiltin "CtxPtr" []; intLit offset])

let private loadCtx64Expr (offset: int64) =
    HL.Load(W64, Js.IR.RuntimeContextLayout.loadKindAt offset, ctxAddrExpr offset)

/// The address an expression of literals and additions denotes.
let private constantAddress (e: HL.Expr) : int64 option =
    let rec sum pending total node =
        match node with
        | HL.Lit(HL.LInt n) ->
            match pending with
            | [] -> Some(total + n)
            | next :: rest -> sum rest (total + n) next
        | HL.Op(IAdd W64, [a; b]) -> sum (b :: pending) total a
        | _ -> None
    sum [] 0L e

/// The kind of a load a marker call `mi` compiles to: what its F# result type states.
let private markerLoadKind (mi: MethodInfo) : LoadKind =
    match valueKindOfType mi.ReturnType with
    | Some kind -> LoadKind.stated kind
    | None -> failwithf "QuoteLang: %s returns %s, which states no value kind" mi.Name mi.ReturnType.Name

/// The kind of a 64-bit load of `addr`: a context field at a literal address has the kind the
/// context layout declares for it.
let private load64Kind (addr: HL.Expr) =
    match constantAddress addr with
    | Some address -> Js.IR.RuntimeContextLayout.loadKindAtAddress address
    | None -> LoadKind.stated ValueKind.Int

module private HiddenShapeContext =
    let TransitionBucketsBase = Js.IR.RuntimeContextLayout.HiddenShapeTransitionBucketsBase
    let TransitionCount = Js.IR.RuntimeContextLayout.HiddenShapeTransitionCount
    let EntriesBase = Js.IR.RuntimeContextLayout.HiddenShapeEntriesBase
    let ShapeEntryCapacity = Js.IR.RuntimeContextLayout.HiddenShapeEntryCapacity
    let ShapeCount = Js.IR.RuntimeContextLayout.HiddenShapeCount

module private HiddenSlotICContext =
    let EntriesBase = Js.IR.RuntimeContextLayout.HiddenSlotICEntriesBase
    let EntryCapacity = Js.IR.RuntimeContextLayout.HiddenSlotICEntryCapacity

let private jsNumberFromFloat64BitsExpr (bits: HL.Expr) =
    jsBuiltin "num_from_f64_bits" [bits]

let private jsNumberFloat64BitsExpr (value: HL.Expr) =
    let numberId = freshIdent "__js_number_value"
    let absId = freshIdent "__js_number_abs"
    let numberRef = HL.Var numberId
    let absRef = HL.Var absId
    let tagExpr = HL.Op(IAnd W64, [numberRef; intLit Tag.Mask])
    let isSmi = HL.Op(ICmp(W64, Eq), [tagExpr; intLit Tag.Smi])
    let isHeapTag = HL.Op(ICmp(W64, Eq), [tagExpr; intLit Tag.Heap])
    let isNonZero = HL.Op(ICmp(W64, Ne), [numberRef; intLit 0L])
    let isHeap = HL.IfRawBool(isHeapTag, isNonZero, intLit 0L)
    let nanBits = intLit 0x7FF8000000000000L
    let heapBits =
        HL.Let(
            [absId],
            jsHeapAbsExpr numberRef,
            HL.IfRawBool(
                HL.Op(ICmp(W64, Eq), [HL.Load(W8, LoadKind.stated ValueKind.Int, absRef); intLit HeapTag.Number]),
                HL.Load(W64, LoadKind.stated ValueKind.Int, HL.Op(IAdd W64, [absRef; intLit 4L])),
                nanBits))
    HL.Let(
        [numberId],
        jsBuiltin "to_number" [value],
        HL.IfRawBool(
            isSmi,
            HL.Intrinsic(FloatFromInt, [decodeSmiExpr numberRef]),
            HL.IfRawBool(isHeap, heapBits, nanBits)))

/// writable / enumerable / configurable are RAW bools (0 / 1), as F# `true` / `false`
/// compile. They must not be converted to JS booleans first: a tagged `false` is non-zero,
/// which made every attribute passed to JsObjectDef.defineProperty / defineAccessor /
/// property come out true.
let private dataPropertyFlagsExpr writable enumerable configurable =
    let flag bit cond = HL.IfRawBool(cond, intLit bit, intLit 0L)
    HL.Op(
        IOr W64,
        [
            HL.Op(IOr W64, [flag 1L writable; flag 2L enumerable])
            flag 4L configurable
        ])

let private defineDataPropertyWithFlagsExpr target name value flags =
    match flags with
    | HL.Lit(HL.LInt 7L) ->
        HL.Seq(
            statedJsValue (jsBuiltin "obj_define_own_data_by_name" [target; name; value]),
            value)
    | _ ->
        let targetId = freshIdent "__js_define_target"
        let nameId = freshIdent "__js_define_name"
        let valueId = freshIdent "__js_define_value"
        let flagsId = freshIdent "__js_define_flags"
        let fusedOk = freshIdent "__js_define_flags_ok" |> Ident.withKind ValueKind.Value
        let targetRef = HL.Var targetId
        let nameRef = HL.Var nameId
        let valueRef = HL.Var valueId
        let flagsRef = HL.Var flagsId
        HL.Let(
            [targetId],
            target,
            HL.Let(
                [nameId],
                name,
                HL.Let(
                    [valueId],
                    value,
                    HL.Let(
                        [flagsId],
                        flags,
                        HL.Let(
                            [fusedOk],
                            (jsBuiltin "objDefineOwnPropertyByNameFlags" [targetRef; nameRef; valueRef; HL.Lit HL.LUndefined; mkSmiExpr flagsRef]),
                            HL.IfRawBool(
                                HL.Op(ICmp(W64, Eq), [HL.Var fusedOk; intLit 5L]),
                                valueRef,
                                HL.Seq(
                                    statedJsValue (jsBuiltin "obj_define_own_data_by_name" [targetRef; nameRef; valueRef]),
                                    HL.Seq(
                                        statedJsValue (jsBuiltin "obj_set_prop_flags" [targetRef; nameRef; mkSmiExpr flagsRef]),
                                        valueRef))))))))

let private definePropertyValueExpr
    (target: HL.Expr)
    (name: HL.Expr)
    (value: HL.Expr)
    (writable: HL.Expr)
    (enumerable: HL.Expr)
    (configurable: HL.Expr)
    =
    defineDataPropertyWithFlagsExpr
        target
        name
        value
        (dataPropertyFlagsExpr writable enumerable configurable)

let private definePropertyExpr target name value writable enumerable configurable =
    let flags =
        (if writable then 1L else 0L)
        ||| (if enumerable then 2L else 0L)
        ||| (if configurable then 4L else 0L)
    defineDataPropertyWithFlagsExpr target name value (intLit flags)

let private defineDataPropertyExpr target name value =
    defineDataPropertyWithFlagsExpr target name value (intLit 7L)

let private defineMethodPropertyExpr target name value =
    HL.Seq(
        defineDataPropertyWithFlagsExpr target name value (intLit 5L),
        target)

/// The result of `callIndirectN` (an int64 by the marker's type: a caller that holds a JS value from
/// it says so with `Val (int32 ..)`), bound to an identifier stated an integer.
let private indirectCallResult (call: HL.Expr) =
    let r = freshIdent "__calli" |> Ident.withKind ValueKind.Int
    HL.Let([r], call, HL.Var r)


let private bindExpr name value body =
    let id = freshIdent name
    HL.Let([id], value, body (HL.Var id))

let private newClassRecordExpr constructorRef prototypeRef =
    let classId = freshIdent "__js_class_record"
    let classRef = HL.Var classId
    HL.Let([classId], jsBuiltin "obj_create_default" [intLit 0L],
        HL.Seq(
            statedJsValue (sharedAbiBuiltin "hidden_slot_set" [classRef; intLit Js.QuoteLang.JsHeap.HiddenSlot.classConstructor; constructorRef]),
            HL.Seq(
                statedJsValue (sharedAbiBuiltin "hidden_slot_set" [classRef; intLit Js.QuoteLang.JsHeap.HiddenSlot.classPrototype; prototypeRef]),
                classRef)))

let private classConstructorExpr classRef =
    sharedAbiBuiltin "hidden_slot_get" [classRef; intLit Js.QuoteLang.JsHeap.HiddenSlot.classConstructor]

let private classPrototypeExpr classRef =
    sharedAbiBuiltin "hidden_slot_get" [classRef; intLit Js.QuoteLang.JsHeap.HiddenSlot.classPrototype]

let private defineAccessorPropertyValueExpr
    (target: HL.Expr)
    (name: HL.Expr)
    (getter: HL.Expr)
    (setter: HL.Expr)
    (enumerable: HL.Expr)
    (configurable: HL.Expr)
    (hasGetter: bool)
    (hasSetter: bool)
    =
    let flag bit cond = HL.IfRawBool(cond, intLit bit, intLit 0L)
    let flags =
        [ flag 2L enumerable
          flag 4L configurable
          if hasGetter then intLit 8L
          if hasSetter then intLit 16L ]
        |> function
            | [] -> intLit 0L
            | first :: rest -> rest |> List.fold (fun acc item -> HL.Op(IOr W64, [acc; item])) first
    bindExpr "__js_accessor_name" name (fun nameRef ->
        bindExpr "__js_accessor_getter" getter (fun getterRef ->
            bindExpr "__js_accessor_setter" setter (fun setterRef ->
                let mainValue = if hasGetter then getterRef else HL.Lit HL.LUndefined
                let actions = ResizeArray<HL.Expr>()
                actions.Add(statedJsValue (jsBuiltin "obj_define_own_data_by_name" [target; nameRef; mainValue]))
                if hasSetter then
                    actions.Add(statedJsValue (jsBuiltin "obj_set_accessor_setter" [target; nameRef; setterRef]))
                actions.Add(statedJsValue (jsBuiltin "obj_set_prop_flags" [target; nameRef; mkSmiExpr flags]))
                HL.seqList (Seq.toList actions))))

/// [[Set]]: obj_set_by_val answers 7 when the property is an accessor (own or up the
/// prototype chain) and leaves its setter, receiver and value in the context; the
/// setter is then run, as the baseline write words do.
let private setPropertyExpr target name value =
    bindExpr "__js_set_result" (statedJsValue (jsBuiltin "obj_set_by_val" [target; name; value])) (fun result ->
        HL.IfRawBool(
            HL.Op(ICmp(W64, Eq), [result; intLit 7L]),
            statedJsValue (jsBuiltin "invoke_accessor_setter" [result]),
            result))

let private isModuleCall (moduleName: string) (mi: MethodInfo) =
    not (isNull mi.DeclaringType) && mi.DeclaringType.Name = moduleName

let private tryNameLiteralExpr expr =
    match expr with
    | Call(None, mi, [Patterns.Value((:? string as s), _)]) when isModuleCall "JsHeap" mi && mi.Name = "nameLiteral" ->
        Some s
    | _ -> None

type private TypeStep =
    | FunctionOf of Type
    | ApplicationResult
    | QuotedType
    | AddressType

let private quotationType expr =
    let finish ty = function
        | FunctionOf arg -> FSharpType.MakeFunctionType(arg, ty)
        | ApplicationResult -> snd (FSharpType.GetFunctionElements ty)
        | QuotedType -> typedefof<Expr<_>>.MakeGenericType([|ty|])
        | AddressType -> ty.MakeByRefType()
    let rec walk pending e =
        match e with
        | Let(_, _, body) | LetRecursive(_, body) | Sequential(_, body)
        | IfThenElse(_, body, _) | TryFinally(body, _) | TryWith(body, _, _, _, _) -> walk pending body
        | Application(Lambda(_, body), _) -> walk pending body
        | Application(f, _) -> walk (ApplicationResult :: pending) f
        | Lambda(v, body) -> walk (FunctionOf v.Type :: pending) body
        | QuoteTyped body -> walk (QuotedType :: pending) body
        | AddressOf body -> walk (AddressType :: pending) body
        | _ -> List.fold finish e.Type pending
    walk [] expr

let private isJsHeapValueExpr (expr: Expr) =
    quotationType expr = typeof<Js.QuoteLang.JsHeap.Value>

let private isExplicitFunctionValueExpr expr =
    match expr with
    | Call(None, mi, [_; _]) when isModuleCall "JsHeap" mi && mi.Name = "functionValue" -> true
    | _ -> false

/// The JS-visible `name` of a runtime function, from the label its author wrote
/// (`"Array.prototype.map"`, `"Node.parentNode.get"`, a property key such as `"@@1"`).
/// The label stays what diagnostics and the compiler see; `name` follows the spec:
/// the last dotted segment, `get x` / `set x` for an accessor function, and
/// `[Symbol.iterator]` for a well-known-symbol key.
let jsVisibleFunctionName (label: string) : string =
    let symbolName (segment: string) =
        match segment with
        | "@@0" -> "[Symbol.matchAll]"
        | "@@1" | "@@iterator" -> "[Symbol.iterator]"
        | "@@2" | "@@toPrimitive" -> "[Symbol.toPrimitive]"
        | "@@3" | "@@toStringTag" -> "[Symbol.toStringTag]"
        | "@@4" | "@@hasInstance" -> "[Symbol.hasInstance]"
        | other -> other
    if System.String.IsNullOrEmpty label || label.StartsWith("[", System.StringComparison.Ordinal) then label
    else
        // Split on dots outside brackets ("ThinStyle.[[Get]]", "X.[Symbol.iterator]").
        let segments = ResizeArray<string>()
        let current = System.Text.StringBuilder()
        let mutable depth = 0
        for ch in label do
            if ch = '[' then depth <- depth + 1
            elif ch = ']' then depth <- max 0 (depth - 1)
            if ch = '.' && depth = 0 then
                segments.Add(current.ToString())
                current.Clear() |> ignore
            else
                current.Append(ch) |> ignore
        segments.Add(current.ToString())
        let count = segments.Count
        let last = segments.[count - 1]
        if count >= 2 && (last = "get" || last = "set") && segments.[count - 2] <> "prototype" then
            last + " " + symbolName segments.[count - 2]
        elif last = "" then label
        else symbolName last

let private preseedFunctionNameFromDirectExpr apiName functionExpr jsName =
    match functionExpr with
    | Var v when not (isJsHeapValueExpr functionExpr) ->
        let funcLabel = Ident.toLabel (Ident.gen v.Name)
        let jsName = jsVisibleFunctionName jsName
        Js.IR.LowerToLowIR.preseedFunctionNames <- (funcLabel, jsName) :: Js.IR.LowerToLowIR.preseedFunctionNames
    | _ ->
        ()

let private preseedFunctionNameFromProperty apiName nameExpr functionExpr =
    match tryNameLiteralExpr nameExpr with
    | Some jsName ->
        preseedFunctionNameFromDirectExpr apiName functionExpr jsName
    | None when isJsHeapValueExpr functionExpr || isExplicitFunctionValueExpr functionExpr ->
        ()
    | None ->
        failwithf "%s requires a compile-time JsHeap.nameLiteral for automatic function naming; use JsHeap.functionValue for an explicit function name" apiName

let private preseedFunctionNameFromExplicit apiName functionNameExpr functionExpr =
    match tryNameLiteralExpr functionNameExpr with
    | Some jsName ->
        preseedFunctionNameFromDirectExpr apiName functionExpr jsName
    | None ->
        failwithf "%s requires a compile-time JsHeap.nameLiteral function name" apiName

let private isInlineableQuotationLiteral (expr: Expr) =
    match expr with
    | Patterns.Value _ -> true
    | Call(None, mi, [Patterns.Value((:? string), _)])
        when isModuleCall "JsHeap" mi && (mi.Name = "nameLiteral" || mi.Name = "stringLiteral") ->
        true
    | _ -> false

// Map.Count walks the tree. Keep its size alongside it so composing scopes
// folds the smaller operand and shares the larger one.
[<Struct>]
type private Literals = { Bindings: Map<Var, Expr>; Size: int }
let private noLiterals = { Bindings = Map.empty; Size = 0 }
let private setLiteral v value vars =
    let size = if Map.containsKey v vars.Bindings then vars.Size else vars.Size + 1
    { Bindings = Map.add v value vars.Bindings; Size = size }

type private ScopedExpr = Expr * Literals

/// Only these literal marker calls inspect a string syntactically. Expose their
/// substituted argument without rebuilding any enclosing quotation. The new
/// leaf call has a closed, constant-depth argument.
let private literalView (vars: Literals) expr =
    if vars.Size = 0 then expr
    else
        match expr with
        | Var v -> Map.tryFind v vars.Bindings |> Option.defaultValue expr
        | Call(None, mi, [Var v]) when
            (isModuleCall "JsHeap" mi && (mi.Name = "nameLiteral" || mi.Name = "stringLiteral"))
            || (mi.Name = "literal" && mi.DeclaringType.Name = "Str") ->
            match Map.tryFind v vars.Bindings with
            | Some arg -> Expr.Call(mi, [arg])
            | None -> expr
        | _ -> expr

/// First substitute the older environment, then the newer. A replaced
/// occurrence is a closed literal, so the older replacement wins a tie. Like
/// Expr.Substitute, these keys denote occurrences by Var identity, not name:
/// a manually reused Var object is still the same substitution key under a binder.
let private composeLiterals old newer =
    if old.Size = 0 then newer
    elif newer.Size = 0 || obj.ReferenceEquals(old.Bindings, newer.Bindings) then old
    elif old.Size <= newer.Size then (newer, old.Bindings) ||> Map.fold (fun acc v value -> setLiteral v value acc)
    else (old, newer.Bindings) ||> Map.fold (fun acc v value ->
        if Map.containsKey v acc.Bindings then acc
        else { Bindings = Map.add v value acc.Bindings; Size = acc.Size + 1 })

/// Apply a curried argument list without repeatedly rebuilding the lambda's
/// remaining body. A literal binding disappears when an application crosses
/// its Let, not when the Let is created. Only literals crossed in *this*
/// application can substitute into an argument supplied from outside.
let private tryApplyQuotationFunctionArgs promote (outer: Literals) (funcExpr: Expr) (argExprs: Expr list)
    : ((Var * ScopedExpr) list * ScopedExpr) option =
    match funcExpr, argExprs with
    | _, [] -> Some([], (funcExpr, outer))
    | Lambda(v, body), [arg] -> Some([v, (arg, outer)], (body, outer))
    | (Let _ | Lambda _), _ ->
        let mutable cursor = funcExpr
        let mutable inherited = outer
        let mutable stable = [] // reversed; none can become a literal on a subsequent application
        let mutable pending = [] // potentially changing prefix, in source order
        let rec apply remaining =
            match remaining with
            | [] -> Some(List.fold (fun tail binding -> binding :: tail) pending stable, (cursor, inherited))
            | arg :: rest ->
                let mutable crossed = noLiterals
                // Consecutive retained bindings usually share their original
                // scope. Extend its composed view once per crossed literal, so
                // the bindings share map paths instead of re-merging prefixes.
                let mutable baseScope = inherited
                let mutable composed = inherited
                let withCrossed vars =
                    if obj.ReferenceEquals(vars.Bindings, baseScope.Bindings) then composed
                    elif vars.Size = 0 then crossed
                    else
                        baseScope <- vars
                        composed <- composeLiterals vars crossed
                        composed
                let mutable retained = []
                let keep v (value, vars) =
                    if List.isEmpty retained && not (isInlineableQuotationLiteral (literalView vars value)) then
                        stable <- (v, (value, vars)) :: stable
                    else retained <- (v, (value, vars)) :: retained
                let cross v (value, vars) =
                    let view = literalView vars value
                    if isInlineableQuotationLiteral view then
                        crossed <- setLiteral v view crossed
                        if baseScope.Size = 0 then composed <- crossed
                        elif not (Map.containsKey v baseScope.Bindings) then composed <- setLiteral v view composed
                    else
                        keep v (value, withCrossed vars)
                for v, value in pending do cross v value
                let rec peel () =
                    match cursor with
                    | Let(_, Lambda _, _) when promote -> () // this source Let denotes a helper group
                    | Let(v, value, body) ->
                        cross v (value, inherited)
                        cursor <- body
                        peel ()
                    | _ -> ()
                peel ()
                match cursor with
                | Lambda(param, body) ->
                    let bodyVars = withCrossed inherited
                    keep param (arg, withCrossed outer)
                    pending <- List.rev retained
                    inherited <- bodyVars
                    cursor <- body
                    apply rest
                | _ -> None
        apply argExprs
    | _ -> None

let private callFunctionExpr fn thisArg argsArray =
    jsBuiltin "fn_apply" [fn; thisArg; argsArray]

let private callProtectedFunctionExpr fn thisArg argsArray =
    jsBuiltin "fn_apply_protected" [fn; thisArg; argsArray]

let private callFunctionWithArgListExpr fn thisArg args =
    let argsId = freshIdent "__js_call_args"
    let argsRef = HL.Var argsId
    HL.Let(
        [argsId],
        HL.JsNewArray args,
        callFunctionExpr fn thisArg argsRef)

let private callProtectedFunctionWithArgListExpr fn thisArg args =
    let argsId = freshIdent "__js_call_args"
    let argsRef = HL.Var argsId
    HL.Let(
        [argsId],
        HL.JsNewArray args,
        callProtectedFunctionExpr fn thisArg argsRef)

let private isFSharpListCase (caseInfo: UnionCaseInfo) =
    let declaring = caseInfo.DeclaringType
    not (isNull declaring)
    && declaring.IsGenericType
    && declaring.GetGenericTypeDefinition() = typedefof<list<_>>

let private tryListLiteralElements expr =
    let rec collect acc = function
        | NewUnionCase(c, []) when isFSharpListCase c && c.Name = "Empty" -> Some(List.rev acc)
        | NewUnionCase(c, [head; tail]) when isFSharpListCase c && c.Name = "Cons" -> collect (head :: acc) tail
        | _ -> None
    collect [] expr

let private listLiteralElements apiName expr =
    match tryListLiteralElements expr with
    | Some elements -> elements
    | None -> failwithf "%s requires a literal F# list of JsObjectDef member expressions" apiName

// ============================================================================
// JsVal/HeapVal Pattern Matching Helpers
// ============================================================================


/// The operator templates of the SpecificCall patterns below. A quotation literal is deserialised
/// every time it is evaluated: written in the patterns, each node the compiler visited ran up to 21
/// of them before reaching its case (thin DOM install: 16k nodes, 95 s of the front-end).
let private specificCallTemplateMod : Expr = <@ (%) @> :> Expr
let private specificCallTemplateBitAnd : Expr = <@ (&&&) @> :> Expr
let private specificCallTemplateAnd : Expr = <@ (&&) @> :> Expr
let private specificCallTemplateMul : Expr = <@ (*) @> :> Expr
let private specificCallTemplateAdd : Expr = <@ (+) @> :> Expr
let private specificCallTemplateSub : Expr = <@ (-) @> :> Expr
let private specificCallTemplateDiv : Expr = <@ (/) @> :> Expr
let private specificCallTemplateLt : Expr = <@ (<) @> :> Expr
let private specificCallTemplateShl : Expr = <@ (<<<) @> :> Expr
let private specificCallTemplateLe : Expr = <@ (<=) @> :> Expr
let private specificCallTemplateNe : Expr = <@ (<>) @> :> Expr
let private specificCallTemplateEq : Expr = <@ (=) @> :> Expr
let private specificCallTemplateGt : Expr = <@ (>) @> :> Expr
let private specificCallTemplateGe : Expr = <@ (>=) @> :> Expr
let private specificCallTemplateShr : Expr = <@ (>>>) @> :> Expr
let private specificCallTemplateBitXor : Expr = <@ (^^^) @> :> Expr
let private specificCallTemplateOr : Expr = <@ (||) @> :> Expr
let private specificCallTemplateBitOr : Expr = <@ (|||) @> :> Expr
let private specificCallTemplateBitNot : Expr = <@ (~~~) @> :> Expr
let private specificCallTemplateNot : Expr = <@ not @> :> Expr

let private containsDiscriminator name expr =
    let rec visit pending e =
        match e with
        | Call(None, mi, _) when mi.Name = name && mi.DeclaringType.Name = "JsTypes" -> true
        | Call(None, mi, [left; right]) when mi.Name = "op_Equality" -> visit (right :: pending) left
        | SpecificCall specificCallTemplateEq (_, _, [left; right]) -> visit (right :: pending) left
        | _ ->
            match pending with
            | next :: rest -> visit rest next
            | [] -> false
    visit [] expr

let containsJsValCall expr = containsDiscriminator "jsVal" expr
let containsHeapValCall expr = containsDiscriminator "heapVal" expr

let rec isJsValMatch = function
    | IfThenElse(cond, _, rest) -> containsJsValCall cond || isJsValMatch rest
    | _ -> false

let rec isHeapValMatch = function
    | IfThenElse(cond, _, rest) -> containsHeapValCall cond || isHeapValMatch rest
    | _ -> false

/// Extract the discriminated variable from a match expression
let rec extractMatchTarget (expr: Expr) : Expr option =
    match expr with
    | IfThenElse(cond, _, _) -> extractTargetFromCond cond
    | _ -> None

and extractTargetFromCond (expr: Expr) : Expr option =
    match expr with
    | Call(None, mi, [arg]) when mi.Name = "jsVal" || mi.Name = "heapVal" -> Some arg
    | SpecificCall specificCallTemplateEq (_, _, [left; _]) -> extractTargetFromCond left
    | Call(None, mi, [left; _]) when mi.Name = "op_Equality" -> extractTargetFromCond left
    | _ -> None

// ============================================================================
// Width inference helpers
// ============================================================================

/// Pick operand width from two tracked types: both TInt32 → W32, else W64
let private inferWidth (a: TrackedType) (b: TrackedType) : Width =
    match a, b with
    | TInt32, TInt32 -> W32
    | _ -> W64

/// Result type from an arithmetic operation at a given width
let private resultType (w: Width) : TrackedType =
    match w with W32 -> TInt32 | _ -> TInt64

/// The kind an expression's value is stated to have: a load's stated kind, an identifier's
/// stated kind.
let rec private statedKindOf (e: HL.Expr) : ValueKind option =
    match e with
    | HL.Load(_, LoadKind kind, _) -> Some kind
    | HL.Var id -> match Ident.kind id with ValueSome kind -> Some kind | ValueNone -> None
    | HL.Let(_, _, body) | HL.Seq(_, body) -> statedKindOf body
    | _ -> None

/// `converted`, a width conversion of `source`, bound to an identifier of the kind `source` is
/// stated to have: a conversion between integer widths does not change what a value is.
let private keepKind (source: HL.Expr) (converted: HL.Expr) : HL.Expr =
    match statedKindOf source with
    | Some kind ->
        let t = freshIdent "__conv" |> Ident.withKind kind
        HL.Let([t], converted, HL.Var t)
    | None -> converted

/// A field of a layout, by name.
let private fieldOf (layout: StructLayout) (fieldName: string) : StructField =
    match findField layout fieldName with
    | Some field -> field
    | None -> failwithf "Field '%s' not found in struct '%s'" fieldName layout.Name

/// A read of the packed header word (offset 0) of a heap object: an integer (tag, magic, a length).
let private headerWordLoad (addr: HL.Expr) =
    HL.Load(W32, LoadKind.stated ValueKind.Int, addr)

/// The type of a pointer to `field`: a struct field's layout, or a primitive field of the kind its
/// layout declares (StructField.Kind).
let private fieldPointerType (field: StructField) : TrackedType =
    match field.Type with
    | Struct s -> TStructPtr s
    | Prim _ -> TFieldPtr field.Kind
    | _ -> TPtr

/// The kind of a load of a `pointee` through a pointer of type `ptrType`: a primitive field states
/// the kind its layout declares, a one-field struct its field's, any other primitive is a number
/// (floating-point bits or an integer: a layout's JS values are its marked fields).
let private pointeeLoadKind (ptrType: TrackedType) (pointee: LayoutType) (width: Width) : LoadKind =
    match ptrType, pointee with
    | TFieldPtr kind, Prim _ -> LoadKind.stated kind
    | _, Struct { Fields = [ { Type = Prim _; Kind = kind } ] } -> LoadKind.stated kind
    | _, Prim (Float32 | Float64) -> LoadKind.stated ValueKind.Float
    | _, Prim _ -> LoadKind.stated ValueKind.Int
    | _ -> failwithf "QuoteLang: a %A load of %A has no value kind" width pointee

/// A load of `field` of `layout` at `addr`: the field's width, the kind its layout declares.
let private fieldLoad (layout: StructLayout) (fieldName: string) (addr: HL.Expr) =
    match findField layout fieldName with
    | Some field ->
        let width =
            match layoutSize field.Type with
            | 1 -> W8
            | 2 -> W16
            | 4 -> W32
            | _ -> W64
        HL.Load(width, LoadKind.stated field.Kind, addr)
    | None -> failwithf "Field '%s' not found in struct '%s'" fieldName layout.Name

/// Map F# System.Type to TrackedType
let private typeToTracked (ty: System.Type) : TrackedType =
    if ty.IsGenericType && ty.GetGenericTypeDefinition() = typedefof<Js.QuoteLang.TypedPtr.Ptr<_>> then
        let elemType = ty.GetGenericArguments().[0]
        match typeToLayout elemType with
        | Struct layout -> TStructPtr layout
        | _ -> TPtr
    elif ty.IsGenericType && ty.GetGenericTypeDefinition() = typedefof<Js.QuoteLang.TypedPtr.Arr<_>> then
        let elemType = ty.GetGenericArguments().[0]
        TArrayPtr (typeToLayout elemType)
    elif ty = typeof<int32> || ty = typeof<int> || ty = typeof<Js.QuoteLang.QuoteLang.Val> then TInt32
    elif ty = typeof<int64> then TInt64
    elif ty = typeof<Js.QuoteLang.JsArgs.Args> then TJsArgs
    else TInt64

let private tryRecordFieldIndex (propInfo: PropertyInfo) =
    let declaring = propInfo.DeclaringType
    if isNull declaring || not (FSharpType.IsRecord declaring) then None
    else
        FSharpType.GetRecordFields declaring
        |> Array.tryFindIndex (fun p -> p.Name = propInfo.Name)

let private tupleOrItemIndex (propName: string) =
    if propName.StartsWith("Item", StringComparison.Ordinal) then
        let suffix = propName.Substring(4)
        if suffix = "" then Some 0
        else
            match Int32.TryParse suffix with
            | true, n when n > 0 -> Some (n - 1)
            | _ -> None
    else
        None

let private tryUnionFieldIndex (propInfo: PropertyInfo) =
    let declaring = propInfo.DeclaringType
    if isNull declaring || not (FSharpType.IsUnion declaring) then None
    else
        match tupleOrItemIndex propInfo.Name with
        | Some idx -> Some idx
        | None ->
            FSharpType.GetUnionCases declaring
            |> Array.tryPick (fun caseInfo ->
                caseInfo.GetFields()
                |> Array.tryFindIndex (fun p -> p.Name = propInfo.Name))

// ============================================================================
// Quotation to Expr with type tracking
// ============================================================================

/// `compiled`, the code of the F# expression `expr`. A call of a builtin or a closure is bound to an
/// identifier stating the kind of what the expression's F# type holds: the call node says nothing
/// about what its callee returns. A call of a local function is left as it is: the function's name
/// states its result kind, and a call in tail position must stay one.
let private stateCallResult (env: TypeEnv) (expr: Expr) (compiled: HL.Expr) : HL.Expr =
    match compiled with
    | HL.RuntimeCall(HL.Var f, _) | HL.PlainClosureCall(HL.Var f, _) when env.Functions.Contains f -> compiled
    | HL.SemanticBuiltin _ | HL.RuntimeCall _ | HL.PlainClosureCall _ | HL.JsCall _ ->
        match valueKindOfType (quotationType expr) with
        | Some kind ->
            let r = freshIdent "__call" |> Ident.withKind kind
            HL.Let([r], compiled, HL.Var r)
        | None -> compiled
    | _ -> compiled

// A pending child and its finish action run on the caller's thread, one step at a
// time. Delay guards descent (including return!), and Bind guards the return path.
// Neither an input branch nor a chain of completed children nests host calls.
type private LowerStep =
    | Finished
    | Next of (unit -> LowerStep)

type private Lowering<'a> = ('a -> LowerStep) -> LowerStep

type private LowerBuilder() =
    member _.Return(value: 'a) : Lowering<'a> = fun finish -> finish value
    member _.ReturnFrom(work: Lowering<'a>) = work
    member _.Delay(start: unit -> Lowering<'a>) : Lowering<'a> =
        fun finish -> Next(fun () -> start() finish)
    member _.Bind(child: Lowering<'a>, after: 'a -> Lowering<'b>) : Lowering<'b> =
        fun finish -> child (fun value -> Next(fun () -> after value finish))

let private lower = LowerBuilder()

let private runLower (job: Lowering<'a>) =
    let mutable result = Unchecked.defaultof<'a>
    let rec run = function
        | Finished -> result
        | Next advance -> run (advance())
    run (job (fun value -> result <- value; Finished))

let private mapFoldLower step initial items =
    let rec loop acc state remaining = lower {
        match remaining with
        | [] -> return List.rev acc, state
        | item :: rest ->
            let! value, next = step state item
            return! loop (value :: acc) next rest
    }
    loop [] initial items

let private mapLower step items =
    let rec loop acc remaining = lower {
        match remaining with
        | [] -> return List.rev acc
        | item :: rest ->
            let! value = step item
            return! loop (value :: acc) rest
    }
    loop [] items

// Ordinary conditionals ask whether the *remaining* else ladder contains a
// discriminator too. Remember scanned suffixes for this compilation only.
type private MatchIndex() =
    let js = Dictionary<Expr, bool>(HashIdentity.Reference)
    let heap = Dictionary<Expr, bool>(HashIdentity.Reference)
    let contains (cache: Dictionary<Expr, bool>) test expr =
        let rec scan visited e =
            let finish value =
                for node in visited do cache.[node] <- value
                value
            match cache.TryGetValue e with
            | true, result -> finish result
            | _ ->
                match e with
                | IfThenElse(cond, _, rest) ->
                    if test cond then finish true
                    else scan (e :: visited) rest
                | _ -> finish false
        scan [] expr
    member _.Js expr = contains js containsJsValCall expr
    member _.Heap expr = contains heap containsHeapValCall expr

type private QuoteScope = {
    Index: MatchIndex
    Literals: Literals
    PromoteHelpers: bool
}

let private rootScope promote = { Index = MatchIndex(); Literals = noLiterals; PromoteHelpers = promote }
let private withLiterals (scope: QuoteScope) (vars: Literals) = if obj.ReferenceEquals(scope.Literals.Bindings, vars.Bindings) then scope else { scope with Literals = vars }

/// Extract parameters from nested lambdas
let private extractLambdaParams expr =
    let rec collect acc = function
        | Lambda(v, body) -> collect (v :: acc) body
        | body -> List.rev acc, body
    collect [] expr

// ---------------------------------------------------------------------------
// Raw captures
//
// A variable captured by a closure lives in the closure's environment, and the
// collector traces every environment slot as a JS value. A raw int64 / bool / float
// there is indistinguishable from a compressed heap reference: index 32 is the
// object at heap offset 32, and the collector rewrites it to wherever that object
// moved (Promise.all's element index, 4fdb5886). The front-end knows the F# type of
// every variable, so a closure that ESCAPES (is used as a value, not only called)
// and captures a variable whose type is not a JS value is rejected here, naming
// the variable and the closure. Capture a tagged value instead (JsHeap.int /
// JsHeap.bool) and untag it inside. A closure that is only called captures through
// the same analysis only when an escaping closure calls it.
// QL_RAW_CAPTURE_REPORT=1 lists every finding instead of failing at the first.
// ---------------------------------------------------------------------------
let rawCaptureFindings = System.Collections.Generic.List<string>()

let private isTracedCaptureType (ty: System.Type) =
    ty = typeof<Js.QuoteLang.JsHeap.Value>
    || ty = typeof<Js.QuoteLang.JsHeap.Name>
    || ty = typeof<unit>
    || FSharpType.IsFunction ty
    // JsClass.Class / JsClass.Prototype: typed handles of a JS value.
    || (ty.IsGenericType
        && (ty.GetGenericTypeDefinition() = typedefof<Js.QuoteLang.JsClass.Class<_>>
            || ty.GetGenericTypeDefinition() = typedefof<Js.QuoteLang.JsClass.Prototype<_>>))

let private quotationFreeVars expr =
    let pending = Stack<Expr * Set<Var>>()
    let mutable free = Set.empty
    pending.Push((expr, Set.empty))
    while pending.Count > 0 do
        let e, bound = pending.Pop()
        match e with
        | ShapeVar v -> if not (bound.Contains v) then free <- free.Add v
        | ShapeLambda(v, body) -> pending.Push((body, bound.Add v))
        | Let(v, value, body) ->
            pending.Push((body, bound.Add v))
            pending.Push((value, bound))
        | LetRecursive(bindings, body) ->
            let inner = (bound, bindings) ||> List.fold (fun s (v, _) -> s.Add v)
            pending.Push((body, inner))
            for _, b in bindings do pending.Push((b, inner))
        | ShapeCombination(_, args) ->
            for arg in args do pending.Push((arg, bound))
    free

let private reportCapture text =
    if Environment.GetEnvironmentVariable "QL_RAW_CAPTURE_REPORT" = "1" then
        rawCaptureFindings.Add text
        eprintfn "[ql-raw-capture] %s" text
    else failwith text

/// A curried lambda denotes a closure at each parameter. An outer parameter
/// becomes a raw capture only when its last binder leaves the remaining
/// suffix. Scan the common body once, binding and reporting in source order.
let private bindAnonymousParameters literals env lambda =
    let parameters, body = extractLambdaParams lambda
    let raw = quotationFreeVars body |> Set.filter (fun v ->
        not (Map.containsKey v literals.Bindings || isTracedCaptureType v.Type))
    let bind (env, ids) (v: Var) =
        let next, id = bindVar env v (typeToTracked v.Type)
        next, id :: ids
    let bodyEnv, ids =
        if raw.IsEmpty then List.fold bind (env, []) parameters
        else
            let remaining = Dictionary<Var, int>()
            for v in parameters do
                if raw.Contains v then
                    match remaining.TryGetValue v with
                    | true, n -> remaining.[v] <- n + 1
                    | _ -> remaining.Add(v, 1)
            let mutable captures = raw |> Set.filter (remaining.ContainsKey >> not)
            let rec visit state suffix =
                match suffix with
                | [] -> state
                | p :: tail ->
                    if not captures.IsEmpty then
                        let names = suffix |> List.map (fun (v: Var) -> v.Name) |> String.concat " "
                        for v in captures do
                            sprintf "QuoteLang raw capture: anonymous closure (fun %s -> ...) captures '%s' : %s, which is not a JS value. A captured variable lives in a traced environment slot; capture a JsHeap.Value (JsHeap.int / JsHeap.bool) and untag it inside the closure."
                                names v.Name v.Type.Name |> reportCapture
                    let next = bind state p
                    match remaining.TryGetValue p with
                    | true, 1 -> captures <- Set.add p captures; remaining.Remove p |> ignore
                    | true, n -> remaining.[p] <- n - 1
                    | _ -> ()
                    visit next tail
            visit (env, []) parameters
    bodyEnv, ids, body

type private ExprResult = HL.Expr * TrackedType * TypeEnv

let rec private lowerExpr matches (env: TypeEnv) (expr: Expr) : Lowering<ExprResult> = lower {
    let expr = literalView matches.Literals expr
    let! compiled, tracked, nextEnv = lowerExprNode matches env expr
    return stateCallResult env expr compiled, tracked, nextEnv
}

and private lowerExprNode (matches: QuoteScope) (env: TypeEnv) (expr: Expr) : Lowering<ExprResult> = lower {
    let child env e = lowerExpr matches env e
    let view e = literalView matches.Literals e
    let lowerObjectMember (objectRef: HL.Expr) (curEnv: TypeEnv) (memberExpr: Expr) = lower {
        match memberExpr with
        | Call(None, mi, [nameExpr; valueExpr]) when isModuleCall "JsObjectDef" mi && mi.Name = "data" ->
            let! (nameImp, _, env') = child curEnv nameExpr
            let! (valueImp, _, env'') = child env' valueExpr
            let action =
                bindExpr "__js_object_member_value" valueImp (fun valueRef ->
                    bindExpr "__js_object_member_name" nameImp (fun nameRef ->
                        defineDataPropertyExpr objectRef nameRef valueRef))
            return action, env''

        | Call(None, mi, [nameExpr; functionExpr]) when isModuleCall "JsObjectDef" mi && mi.Name = "method_" ->
            preseedFunctionNameFromProperty "JsObjectDef.method_" (view nameExpr) (view functionExpr)
            let! (nameImp, _, env') = child curEnv nameExpr
            let! (functionImp, _, env'') = child env' functionExpr
            let action =
                bindExpr "__js_object_member_method_value" functionImp (fun functionRef ->
                    bindExpr "__js_object_member_method_name" nameImp (fun nameRef ->
                        defineMethodPropertyExpr objectRef nameRef functionRef))
            return action, env''

        | Call(None, mi, [nameExpr; functionNameExpr; functionExpr])
            when isModuleCall "JsObjectDef" mi && mi.Name = "namedMethod" ->
            preseedFunctionNameFromExplicit "JsObjectDef.namedMethod" (view functionNameExpr) (view functionExpr)
            let! (nameImp, _, env') = child curEnv nameExpr
            let! (functionImp, _, env'') = child env' functionExpr
            let action =
                bindExpr "__js_object_member_method_value" functionImp (fun functionRef ->
                    bindExpr "__js_object_member_method_name" nameImp (fun nameRef ->
                        defineMethodPropertyExpr objectRef nameRef functionRef))
            return action, env''

        | Call(None, mi, [nameExpr; valueExpr; writableExpr; enumerableExpr; configurableExpr])
            when isModuleCall "JsObjectDef" mi && mi.Name = "property" ->
            let! (nameImp, _, env') = child curEnv nameExpr
            let! (valueImp, _, env'') = child env' valueExpr
            let! (writableImp, _, env''') = child env'' writableExpr
            let! (enumerableImp, _, env'''') = child env''' enumerableExpr
            let! (configurableImp, _, env''''') = child env'''' configurableExpr
            let action =
                bindExpr "__js_object_member_value" valueImp (fun valueRef ->
                    bindExpr "__js_object_member_name" nameImp (fun nameRef ->
                        definePropertyValueExpr
                            objectRef
                            nameRef
                            valueRef
                            writableImp
                            enumerableImp
                            configurableImp))
            return action, env'''''

        | Call(None, mi, [nameExpr; valueExpr]) when isModuleCall "JsObjectDef" mi && mi.Name = "frozen" ->
            let! (nameImp, _, env') = child curEnv nameExpr
            let! (valueImp, _, env'') = child env' valueExpr
            let action =
                bindExpr "__js_object_member_value" valueImp (fun valueRef ->
                    bindExpr "__js_object_member_name" nameImp (fun nameRef ->
                        definePropertyExpr objectRef nameRef valueRef false false false))
            return action, env''

        | _ ->
            return failwithf "Unsupported JsObjectDef member expression: %A" memberExpr
    }

    let lowerObjectMembers objectRef curEnv members = lower {
        let! actions, nextEnv = mapFoldLower (lowerObjectMember objectRef) curEnv members
        let body = if List.isEmpty actions then objectRef else HL.seqList (actions @ [objectRef])
        return body, nextEnv
    }

    let fields curEnv items =
        mapFoldLower (fun env field -> lower {
            let! imp, _, nextEnv = child env field
            return imp, nextEnv
        }) curEnv items

    let arguments items =
        mapLower (fun arg -> lower {
            let! imp, _, _ = child env arg
            return imp
        }) items

    match expr with
    | DerivedPatterns.Int32 n -> return (HL.Lit (HL.LInt (int64 n)), TInt32, env)
    | DerivedPatterns.Int64 n -> return (HL.Lit (HL.LInt n), TInt64, env)

    // Value patterns for literals and constants
    | Patterns.Value (obj, ty) ->
        match obj with
        | null when ty = typeof<unit> -> return (HL.Lit(HL.LInt 0L), TInt64, env)
        | null -> return (HL.Lit(HL.LInt 0L), TInt64, env)
        | :? int64 as n -> return (HL.Lit(HL.LInt n), TInt64, env)
        | :? int32 as n -> return (HL.Lit(HL.LInt (int64 n)), TInt32, env)
        | :? uint64 as n -> return (HL.Lit(HL.LInt (int64 n)), TInt64, env)
        | :? uint32 as n -> return (HL.Lit(HL.LInt (int64 n)), TInt32, env)
        | :? Js.QuoteLang.Val as v -> return (HL.Lit(HL.LInt (int64 (int32 v))), TInt32, env)
        | :? bool as b -> return (HL.Lit(HL.LInt (if b then 1L else 0L)), TInt64, env)
        | :? char as c -> return (HL.Lit(HL.LInt (int64 c)), TInt64, env)
        | :? string as s -> return (HL.Lit(HL.LString s), TInt64, env)
        | :? unit -> return (HL.Lit(HL.LInt 0L), TInt64, env)
        | _ -> return failwithf "Unsupported value: %A (type: %s)" obj (ty.Name)

    | Var v ->
        let typ = tryFindType env v.Name |> Option.defaultValue TInt64
        return (HL.Var (identForVar env v), typ, env)

    // Ordinary F# records/tuples/DUs lower to structured IR values. This keeps
    // GC-safe QuoteLang on value-shaped operations instead of raw memory markers.
    | NewRecord(_, items) | NewTuple items ->
        let! compiled, env' = fields env items
        return (sourceNeutralBuiltin "NewRecord" compiled, TInt64, env')

    | TupleGet(tupleExpr, idx) ->
        let! (tupleImp, _, env') = child env tupleExpr
        return (sourceNeutralBuiltin "FieldGet" [tupleImp; HL.Lit(HL.LInt(int64 idx))], TInt64, env')

    | NewUnionCase(unionCase, items) ->
        let tag = HL.Lit(HL.LInt(int64 unionCase.Tag))
        let! compiled, env' = fields env items
        return (sourceNeutralBuiltin "NewRecord" (tag :: compiled), TInt64, env')

    // fromPtr<T>(ptr) - reinterpret pointer as struct
    | Call(None, mi, [ptrExpr]) when mi.Name = "fromPtr" ->
        requireRawMemory mi.Name
        let! (ptrImp, _, env') = child env ptrExpr
        let structType = mi.GetGenericArguments().[0]
        let layout = getStructLayout structType
        // fromPtr is a no-op - just pass through the pointer with type info
        return (ptrImp, TStructPtr layout, env')

    // fromPtrArray<T>(ptr, len) - reinterpret pointer as array
    | Call(None, mi, [ptrExpr; _lenExpr]) when mi.Name = "fromPtrArray" ->
        requireRawMemory mi.Name
        let! (ptrImp, _, env') = child env ptrExpr
        let elemType = mi.GetGenericArguments().[0]
        let elemLayout = typeToLayout elemType
        return (ptrImp, TArrayPtr elemLayout, env')

    // toPtr(value) - extract pointer from typed reference
    | Call(None, mi, [valueExpr]) when mi.Name = "toPtr" ->
        requireRawMemory mi.Name
        let! (valueImp, _, env') = child env valueExpr
        return (valueImp, TPtr, env')

    // load8/load16/load32/load64 (nativeint address)
    | Call(None, mi, [ptrExpr]) when mi.Name = "load8" ->
        requireRawMemory mi.Name
        let! (ptrImp, _, env') = child env ptrExpr
        return (HL.Load(W8, markerLoadKind mi, ptrImp), TInt64, env')

    | Call(None, mi, [ptrExpr]) when mi.Name = "load16" ->
        requireRawMemory mi.Name
        let! (ptrImp, _, env') = child env ptrExpr
        return (HL.Load(W16, markerLoadKind mi, ptrImp), TInt64, env')

    | Call(None, mi, [ptrExpr]) when mi.Name = "load32" ->
        requireRawMemory mi.Name
        let! (ptrImp, _, env') = child env ptrExpr
        return (HL.Load(W32, markerLoadKind mi, ptrImp), TInt64, env')

    | Call(None, mi, [ptrExpr]) when mi.Name = "load64" ->
        requireRawMemory mi.Name
        let! (ptrImp, _, env') = child env ptrExpr
        return (HL.Load(W64, markerLoadKind mi, ptrImp), TInt64, env')

    // load8i/load32i/load64i (int64 address)
    | Call(None, mi, [addrExpr]) when mi.Name = "load8i" ->
        requireRawMemory mi.Name
        let! (addrImp, _, env') = child env addrExpr
        return (HL.Load(W8, markerLoadKind mi, addrImp), TInt64, env')

    | Call(None, mi, [addrExpr]) when mi.Name = "load16i" ->
        requireRawMemory mi.Name
        let! (addrImp, _, env') = child env addrExpr
        return (HL.Load(W16, markerLoadKind mi, addrImp), TInt64, env')

    // load32i: a 32-bit JS value slot (QuoteLang.Val)
    | Call(None, mi, [addrExpr]) when mi.Name = "load32i" ->
        requireRawMemory mi.Name
        let! (addrImp, _, env') = child env addrExpr
        return (HL.Load(W32, LoadKind.stated ValueKind.Value, addrImp), TInt64, env')

    // load32int: a 32-bit integer (not a JS value)
    | Call(None, mi, [addrExpr]) when mi.Name = "load32int" ->
        requireRawMemory mi.Name
        let! (addrImp, _, env') = child env addrExpr
        return (HL.Load(W32, LoadKind.stated ValueKind.Int, addrImp), TInt64, env')

    | Call(None, mi, [addrExpr]) when mi.Name = "load64i" ->
        requireRawMemory mi.Name
        let! (addrImp, _, env') = child env addrExpr
        return (HL.Load(W64, load64Kind addrImp, addrImp), TInt64, env')

    // Ignore - evaluate for side effects, return unit (0)
    | Call(None, mi, [arg]) when mi.Name = "Ignore" ->
        let! (argImp, _, env') = child env arg
        // Evaluate arg for side effects, result is unit (0)
        return (HL.Seq(argImp, HL.Lit(HL.LInt 0L)), TInt64, env')

    // store8/store16/store32/store64
    | Call(None, mi, [ptrExpr; valueExpr]) when mi.Name = "store8" ->
        requireRawMemory mi.Name
        let! (ptrImp, _, env') = child env ptrExpr
        let! (valueImp, _, env'') = child env' valueExpr
        return (HL.Store(W8, ptrImp, valueImp), TInt64, env'')

    | Call(None, mi, [ptrExpr; valueExpr]) when mi.Name = "store16" ->
        requireRawMemory mi.Name
        let! (ptrImp, _, env') = child env ptrExpr
        let! (valueImp, _, env'') = child env' valueExpr
        return (HL.Store(W16, ptrImp, valueImp), TInt64, env'')

    | Call(None, mi, [ptrExpr; valueExpr]) when mi.Name = "store32" ->
        requireRawMemory mi.Name
        let! (ptrImp, _, env') = child env ptrExpr
        let! (valueImp, _, env'') = child env' valueExpr
        return (HL.Store(W32, ptrImp, valueImp), TInt64, env'')

    | Call(None, mi, [ptrExpr; valueExpr]) when mi.Name = "store64" ->
        requireRawMemory mi.Name
        let! (ptrImp, _, env') = child env ptrExpr
        let! (valueImp, _, env'') = child env' valueExpr
        return (HL.Store(W64, ptrImp, valueImp), TInt64, env'')

    // store8i/store16i/store32i/store64i (int64 address)
    | Call(None, mi, [addrExpr; valueExpr]) when mi.Name = "store8i" ->
        requireRawMemory mi.Name
        let! (addrImp, _, env') = child env addrExpr
        let! (valueImp, _, env'') = child env' valueExpr
        return (HL.Store(W8, addrImp, valueImp), TInt64, env'')

    | Call(None, mi, [addrExpr; valueExpr]) when mi.Name = "store16i" ->
        requireRawMemory mi.Name
        let! (addrImp, _, env') = child env addrExpr
        let! (valueImp, _, env'') = child env' valueExpr
        return (HL.Store(W16, addrImp, valueImp), TInt64, env'')

    | Call(None, mi, [addrExpr; valueExpr]) when mi.Name = "store32i" ->
        requireRawMemory mi.Name
        let! (addrImp, _, env') = child env addrExpr
        let! (valueImp, _, env'') = child env' valueExpr
        return (HL.Store(W32, addrImp, valueImp), TInt64, env'')

    | Call(None, mi, [addrExpr; valueExpr]) when mi.Name = "store64i" ->
        requireRawMemory mi.Name
        let! (addrImp, _, env') = child env addrExpr
        let! (valueImp, _, env'') = child env' valueExpr
        return (HL.Store(W64, addrImp, valueImp), TInt64, env'')

    // memBarrier - memory fence for lock-free data structures
    | Call(None, mi, []) when mi.Name = "memBarrier" ->
        return (HL.Intrinsic(MemBarrier, []), TInt64, env)

    // numToStr - convert heap number to heap string via JIT runtime builtin
    | Call(None, mi, [absPtrExpr]) when mi.Name = "numToStr" ->
        let! (absPtrImp, _, env') = child env absPtrExpr
        return (jsBuiltin "num_to_str" [absPtrImp], TInt64, env')

    // callIndirect1/2/3/4 - indirect function calls (used by Intrinsics and Builtins)
    | Call(None, mi, [funcPtrExpr; arg1Expr]) when mi.Name = "callIndirect1" ->
        requireTypedPointerMemory mi.Name
        let! (funcPtrImp, _, env') = child env funcPtrExpr
        let! (arg1Imp, _, env'') = child env' arg1Expr
        return (indirectCallResult (HL.RuntimeCall(funcPtrImp, [arg1Imp])), TInt64, env'')

    | Call(None, mi, [funcPtrExpr; arg1Expr; arg2Expr]) when mi.Name = "callIndirect2" ->
        requireTypedPointerMemory mi.Name
        let! (funcPtrImp, _, env') = child env funcPtrExpr
        let! (arg1Imp, _, env'') = child env' arg1Expr
        let! (arg2Imp, _, env''') = child env'' arg2Expr
        return (indirectCallResult (HL.RuntimeCall(funcPtrImp, [arg1Imp; arg2Imp])), TInt64, env''')

    | Call(None, mi, [funcPtrExpr; arg1Expr; arg2Expr; arg3Expr]) when mi.Name = "callIndirect3" ->
        requireTypedPointerMemory mi.Name
        let! (funcPtrImp, _, env') = child env funcPtrExpr
        let! (arg1Imp, _, env'') = child env' arg1Expr
        let! (arg2Imp, _, env''') = child env'' arg2Expr
        let! (arg3Imp, _, env'''') = child env''' arg3Expr
        return (indirectCallResult (HL.RuntimeCall(funcPtrImp, [arg1Imp; arg2Imp; arg3Imp])), TInt64, env'''')

    | Call(None, mi, [funcPtrExpr; arg1Expr; arg2Expr; arg3Expr; arg4Expr]) when mi.Name = "callIndirect4" ->
        requireTypedPointerMemory mi.Name
        let! (funcPtrImp, _, env') = child env funcPtrExpr
        let! (arg1Imp, _, env'') = child env' arg1Expr
        let! (arg2Imp, _, env''') = child env'' arg2Expr
        let! (arg3Imp, _, env'''') = child env''' arg3Expr
        let! (arg4Imp, _, env''''') = child env'''' arg4Expr
        return (indirectCallResult (HL.RuntimeCall(funcPtrImp, [arg1Imp; arg2Imp; arg3Imp; arg4Imp])), TInt64, env''''')

    // sizeOf<T>
    | Call(None, mi, []) when mi.Name = "sizeOf" ->
        let elemType = mi.GetGenericArguments().[0]
        let layout = typeToLayout elemType
        let size = layoutSize layout
        return (HL.Lit (HL.LInt (int64 size)), TInt64, env)

    // allocPtr() - get current heap allocation pointer
    | Call(None, mi, []) when mi.Name = "allocPtr" ->
        requireRawMemory mi.Name
        return (runtimeBuiltin "AllocPtr" [], TInt64, env)

    // allocPtrSet(value) - set heap allocation pointer, return old value
    | Call(None, mi, [valueExpr]) when mi.Name = "allocPtrSet" ->
        requireRawMemory mi.Name
        let! (valueImp, _, env') = child env valueExpr
        return (runtimeBuiltin "AllocPtrSet" [valueImp], TInt64, env')

    // allocBytes(n) - checked allocation of n bytes, returns the absolute address
    | Call(None, mi, [bytesExpr]) when mi.Name = "allocBytes" ->
        requireRawMemory mi.Name
        let! (bytesImp, _, env') = child env bytesExpr
        return (runtimeBuiltin "AllocBytes" [bytesImp], TInt64, env')

    // heapBase() - get heap base register (R14)
    | Call(None, mi, []) when mi.Name = "heapBase" ->
        requireRawMemory mi.Name
        return (runtimeBuiltin "HeapBase" [], TInt64, env)

    // contextBase() - get context pointer register (R13)
    | Call(None, mi, []) when mi.Name = "contextBase" ->
        requireRawMemory mi.Name
        return (runtimeBuiltin "CtxPtr" [], TInt64, env)

    // Static property/module value access (e.g., Sizes.TrieLeaf)
    | PropertyGet(None, propInfo, []) ->
        // Try to evaluate at compile time
        let value = propInfo.GetValue(null)
        match value with
        | :? int64 as v -> return (HL.Lit (HL.LInt v), TInt64, env)
        | :? int32 as v -> return (HL.Lit (HL.LInt (int64 v)), TInt32, env)
        | :? Js.QuoteLang.Val as v -> return (HL.Lit (HL.LInt (int64 (int32 v))), TInt32, env)
        | _ -> return failwithf "Unsupported static property type: %A = %A" propInfo.PropertyType value

    // Struct field access: obj.Field
    | PropertyGet(Some objExpr, propInfo, []) ->
        let! (objImp, objType, env') = child env objExpr
        match objType with
        | TStructPtr layout ->
            // Known struct type - compute field offset
            let fieldName = propInfo.Name
            match findField layout fieldName with
            | Some field ->
                let fieldSize = layoutSize field.Type
                let loadWidth = match fieldSize with
                                | 1 -> W8
                                | 2 -> W32  // We don't have 16-bit load yet
                                | 4 -> W32
                                | 8 -> W64
                                | _ -> W64
                if field.Offset = 0 then
                    return (HL.Load(loadWidth, LoadKind.stated field.Kind, objImp), TInt64, env')
                else
                    let ptrWithOffset = HL.Op(IAdd W64, [objImp; HL.Lit (HL.LInt (int64 field.Offset))])
                    return (HL.Load(loadWidth, LoadKind.stated field.Kind, ptrWithOffset), TInt64, env')
            | None ->
                return failwithf "Field '%s' not found in struct '%s'" fieldName layout.Name
        | _ ->
            // Fall back to record field access by index
            let fieldIdx =
                match tryRecordFieldIndex propInfo with
                | Some idx -> idx
                | None ->
                    match tryUnionFieldIndex propInfo with
                    | Some idx -> idx + 1
                    | None -> tupleOrItemIndex propInfo.Name |> Option.defaultValue 0
            return (sourceNeutralBuiltin "FieldGet" [objImp; HL.Lit (HL.LInt (int64 fieldIdx))], TInt64, env')

    // Array indexing: arr.[i]
    | Call(None, mi, [arrExpr; idxExpr]) when mi.Name = "GetArray" ->
        let! (arrImp, arrType, env') = child env arrExpr
        let! (idxImp, _, env'') = child env' idxExpr
        match arrType with
        | TArrayPtr elemLayout ->
            // Typed array - compute offset: ptr + idx * elemSize
            let elemSize = layoutSize elemLayout
            let loadWidth = match elemSize with
                            | 1 -> W8
                            | 4 -> W32
                            | 8 -> W64
                            | _ -> W64
            if elemSize = 1 then
                // No multiplication needed
                let addr = HL.Op(IAdd W64, [arrImp; idxImp])
                return (HL.Load(loadWidth, pointeeLoadKind TPtr elemLayout loadWidth, addr), TInt64, env'')
            else
                // Multiply index by element size
                let scaledIdx = HL.Op(IMul W64, [idxImp; HL.Lit (HL.LInt (int64 elemSize))])
                let addr = HL.Op(IAdd W64, [arrImp; scaledIdx])
                return (HL.Load(loadWidth, pointeeLoadKind TPtr elemLayout loadWidth, addr), TInt64, env'')
        | _ ->
            // Fall back to stack-allocated array access
            return (sourceNeutralBuiltin "ArrayGet" [arrImp; idxImp], TInt64, env'')

    // Arithmetic: +, -, *, /
    | SpecificCall specificCallTemplateAdd (_, _, [left; right]) ->
        let! (leftImp, leftTy, env') = child env left
        let! (rightImp, rightTy, env'') = child env' right
        let w = inferWidth leftTy rightTy
        return (HL.Op(IAdd w, [leftImp; rightImp]), resultType w, env'')

    | SpecificCall specificCallTemplateSub (_, _, [left; right]) ->
        let! (leftImp, leftTy, env') = child env left
        let! (rightImp, rightTy, env'') = child env' right
        let w = inferWidth leftTy rightTy
        return (HL.Op(ISub w, [leftImp; rightImp]), resultType w, env'')

    | SpecificCall specificCallTemplateMul (_, _, [left; right]) ->
        let! (leftImp, leftTy, env') = child env left
        let! (rightImp, rightTy, env'') = child env' right
        let w = inferWidth leftTy rightTy
        return (HL.Op(IMul w, [leftImp; rightImp]), resultType w, env'')

    | SpecificCall specificCallTemplateDiv (_, _, [left; right]) ->
        let! (leftImp, leftTy, env') = child env left
        let! (rightImp, rightTy, env'') = child env' right
        let w = inferWidth leftTy rightTy
        return (HL.Op(IDiv w, [leftImp; rightImp]), resultType w, env'')

    | SpecificCall specificCallTemplateMod (_, _, [left; right]) ->
        let! (leftImp, leftTy, env') = child env left
        let! (rightImp, rightTy, env'') = child env' right
        let w = inferWidth leftTy rightTy
        return (HL.Op(IRem w, [leftImp; rightImp]), resultType w, env'')

    // Unary negation: -x becomes 0 - x
    | Call(None, mi, [arg]) when mi.Name = "op_UnaryNegation" ->
        let! (argImp, argTy, env') = child env arg
        let w = inferWidth argTy argTy
        return (HL.Op(ISub w, [HL.Lit (HL.LInt 0L); argImp]), resultType w, env')

    // Comparisons
    | SpecificCall specificCallTemplateEq (_, _, [left; right]) ->
        let! (leftImp, leftTy, env') = child env left
        let! (rightImp, rightTy, env'') = child env' right
        let w = inferWidth leftTy rightTy
        return (HL.Op(ICmp(w, Eq), [leftImp; rightImp]), TInt64, env'')

    | SpecificCall specificCallTemplateNe (_, _, [left; right]) ->
        let! (leftImp, leftTy, env') = child env left
        let! (rightImp, rightTy, env'') = child env' right
        let w = inferWidth leftTy rightTy
        return (HL.Op(ICmp(w, Ne), [leftImp; rightImp]), TInt64, env'')

    | SpecificCall specificCallTemplateLt (_, _, [left; right]) ->
        let! (leftImp, leftTy, env') = child env left
        let! (rightImp, rightTy, env'') = child env' right
        let w = inferWidth leftTy rightTy
        return (HL.Op(ICmp(w, Lt), [leftImp; rightImp]), TInt64, env'')

    | SpecificCall specificCallTemplateLe (_, _, [left; right]) ->
        let! (leftImp, leftTy, env') = child env left
        let! (rightImp, rightTy, env'') = child env' right
        let w = inferWidth leftTy rightTy
        return (HL.Op(ICmp(w, Le), [leftImp; rightImp]), TInt64, env'')

    | SpecificCall specificCallTemplateGt (_, _, [left; right]) ->
        let! (leftImp, leftTy, env') = child env left
        let! (rightImp, rightTy, env'') = child env' right
        let w = inferWidth leftTy rightTy
        return (HL.Op(ICmp(w, Gt), [leftImp; rightImp]), TInt64, env'')

    | SpecificCall specificCallTemplateGe (_, _, [left; right]) ->
        let! (leftImp, leftTy, env') = child env left
        let! (rightImp, rightTy, env'') = child env' right
        let w = inferWidth leftTy rightTy
        return (HL.Op(ICmp(w, Ge), [leftImp; rightImp]), TInt64, env'')

    // Bitwise operations
    | SpecificCall specificCallTemplateBitAnd (_, _, [left; right]) ->
        let! (leftImp, leftTy, env') = child env left
        let! (rightImp, rightTy, env'') = child env' right
        let w = inferWidth leftTy rightTy
        return (HL.Op(IAnd w, [leftImp; rightImp]), resultType w, env'')

    | SpecificCall specificCallTemplateBitOr (_, _, [left; right]) ->
        let! (leftImp, leftTy, env') = child env left
        let! (rightImp, rightTy, env'') = child env' right
        let w = inferWidth leftTy rightTy
        return (HL.Op(IOr w, [leftImp; rightImp]), resultType w, env'')

    | SpecificCall specificCallTemplateBitXor (_, _, [left; right]) ->
        let! (leftImp, leftTy, env') = child env left
        let! (rightImp, rightTy, env'') = child env' right
        let w = inferWidth leftTy rightTy
        return (HL.Op(IXor w, [leftImp; rightImp]), resultType w, env'')

    | SpecificCall specificCallTemplateShl (_, _, [left; right]) ->
        let! (leftImp, leftTy, env') = child env left
        let! (rightImp, rightTy, env'') = child env' right
        let w = inferWidth leftTy rightTy
        return (HL.Op(IShl w, [leftImp; rightImp]), resultType w, env'')

    | SpecificCall specificCallTemplateShr (_, _, [left; right]) ->
        let! (leftImp, leftTy, env') = child env left
        let! (rightImp, rightTy, env'') = child env' right
        let w = inferWidth leftTy rightTy
        return (HL.Op(IShr w, [leftImp; rightImp]), resultType w, env'')

    // Bitwise NOT (~~~)
    | SpecificCall specificCallTemplateBitNot (_, _, [arg]) ->
        let! (argImp, argTy, env') = child env arg
        let w = inferWidth argTy argTy
        // Implement as XOR with -1 (all bits set)
        return (HL.Op(IXor w, [argImp; HL.Lit (HL.LInt -1L)]), resultType w, env')

    // ========================================================================
    // Conditional expressions (if-then-else, &&, ||)
    // ========================================================================

    // If-then-else as expression
    | IfThenElse(cond, thenExpr, elseExpr) ->
        // Check if this is a JsVal or HeapVal match expression
        if matches.Index.Js expr then
            return! lowerJsValMatch matches env expr
        elif matches.Index.Heap expr then
            return! lowerHeapValMatch matches env expr
        else
            let! (condImp, _, env') = child env cond
            let! (thenImp, thenType, env'') = child env' thenExpr
            let! (elseImp, _, env''') = child env'' elseExpr
            // F# bools use the raw-bool branch lane.
            return (HL.IfRawBool(condImp, thenImp, elseImp), thenType, env''')

    // Boolean && (short-circuit AND) - F# compiles to IfThenElse but we can also match directly
    | SpecificCall specificCallTemplateAnd (_, _, [left; right]) ->
        let! (leftImp, _, env') = child env left
        let! (rightImp, _, env'') = child env' right
        // a && b = if a then b else false
        return (HL.IfRawBool(leftImp, rightImp, HL.Lit (HL.LInt 0L)), TInt64, env'')

    // Boolean || (short-circuit OR)
    | SpecificCall specificCallTemplateOr (_, _, [left; right]) ->
        let! (leftImp, _, env') = child env left
        let! (rightImp, _, env'') = child env' right
        // a || b = if a then true (1) else b
        return (HL.IfRawBool(leftImp, HL.Lit (HL.LInt 1L), rightImp), TInt64, env'')

    // Boolean not
    | SpecificCall specificCallTemplateNot (_, _, [arg]) ->
        let! (argImp, _, env') = child env arg
        // not x = x == 0 (comparing to 0 gives 1 if false, 0 if true... wait that's backwards)
        // not x = 1 - x (for boolean 0/1 values)
        return (HL.Op(ISub W64, [HL.Lit (HL.LInt 1L); argImp]), TInt64, env')

    // ========================================================================
    // Pipe operator and type conversions
    // ========================================================================

    // |> (pipe right): x |> f = f x
    | Call(None, mi, [arg; func]) when mi.Name = "op_PipeRight" ->
        // Apply the function to the argument
        match tryApplyQuotationFunctionArgs matches.PromoteHelpers matches.Literals func [arg] with
        | Some applied ->
            return! lowerApplied matches env applied
        | None ->
            let! (argImp, _, env') = child env arg
            let! (funcImp, _, env'') = child env' func
            return (HL.PlainClosureCall(funcImp, [argImp]), TInt64, env'')

    // Val bits: the 32-bit word `bits` is a JS value (QuoteLang.Val); bound to an identifier stated so
    | NewObject(ctor, [arg]) when ctor.DeclaringType = typeof<Js.QuoteLang.QuoteLang.Val> ->
        let! (argImp, _, env') = child env arg
        // The bits bound to an identifier stated a JS value. When they are already bound to
        // an identifier of their own (a width conversion keeps its operand's kind), that binder
        // states it instead: a copy that only changes the kind does not survive the CPS passes.
        let v = freshIdent "__val" |> Ident.withKind ValueKind.Value
        let stated =
            match argImp with
            | HL.Let([t], bits, HL.Var t') when t = t' -> HL.Let([v], bits, HL.Var v)
            | _ -> HL.Let([v], argImp, HL.Var v)
        return (stated, TInt32, env')

    // int64: 'T -> int64 (type conversion)
    | Call(None, mi, [arg]) when mi.Name = "ToInt64" || (mi.Name = "op_Explicit" && mi.ReturnType = typeof<int64>) ->
        let! (argImp, argType, env') = child env arg
        // If arg is int32, sign-extend by shifting left then right (arithmetic)
        // Or we can just use the value as-is since Load W32 already sign-extends
        match argType with
        | TInt32 ->
            // Sign extend 32-bit to 64-bit: (x << 32) >> 32 (arithmetic shift)
            let shifted = HL.Op(IShl W64, [argImp; HL.Lit (HL.LInt 32L)])
            let extended = HL.Op(IShr W64, [shifted; HL.Lit (HL.LInt 32L)])
            return (keepKind argImp extended, TInt64, env')
        | TInt8 ->
            // Sign extend 8-bit to 64-bit: (x << 56) >> 56
            let shifted = HL.Op(IShl W64, [argImp; HL.Lit (HL.LInt 56L)])
            let extended = HL.Op(IShr W64, [shifted; HL.Lit (HL.LInt 56L)])
            return (extended, TInt64, env')
        | TInt16 ->
            // Zero extend 16-bit to 64-bit: mask with 0xFFFF (unsigned code units)
            return (HL.Op(IAnd W64, [argImp; HL.Lit (HL.LInt 0xFFFFL)]), TInt64, env')
        | _ -> return (argImp, TInt64, env')  // Already 64-bit or unknown

    // int32: 'T -> int32 (type conversion)
    | Call(None, mi, [arg]) when mi.Name = "ToInt32" || mi.Name = "ToInt" ->
        let! (argImp, argType, env') = child env arg
        // Sign-extend from 32 to 64 bits: shift left 32, arithmetic shift right 32
        let shifted = HL.Op(IShl W64, [argImp; HL.Lit (HL.LInt 32L)])
        return (keepKind argImp (HL.Op(IShr W64, [shifted; HL.Lit (HL.LInt 32L)])), TInt32, env')

    // uint32: 'T -> uint32 (type conversion; stored with W32 width)
    | Call(None, mi, [arg]) when mi.Name = "ToUInt32" || (mi.Name = "op_Explicit" && mi.ReturnType = typeof<uint32>) ->
        let! (argImp, _, env') = child env arg
        return (keepKind argImp (HL.Op(IAnd W64, [argImp; HL.Lit (HL.LInt 0xFFFFFFFFL)])), TInt32, env')

    // ========================================================================
    // Typed pointer functions (from TypedPtr module)
    // ========================================================================

    // deref: Ptr<'T> -> 'T (load through typed pointer)
    // Also matches: !*p (op_TwiddleBangMultiply)
    | Call(None, mi, [ptrExpr]) when mi.Name = "deref" || mi.Name = "op_TwiddleBangMultiply" ->
        requireTypedPointerMemory mi.Name
        let! (ptrImp, ptrType, env') = child env ptrExpr
        // Get element type from generic arg of Ptr<'T>
        let elemType = mi.GetGenericArguments().[0]
        let elemLayout = typeToLayout elemType
        let elemSize = layoutSize elemLayout
        let loadWidth = match elemSize with
                        | 1 -> W8
                        | 2 -> W16
                        | 4 -> W32
                        | 8 -> W64
                        | _ -> W64
        let resultType = match elemSize with
                         | 1 -> TInt8
                         | 2 -> TInt16
                         | 4 -> TInt32
                         | _ -> TInt64
        return (HL.Load(loadWidth, pointeeLoadKind ptrType elemLayout loadWidth, ptrImp), resultType, env')

    // fieldPtr: ('T -> 'F) -> Ptr<'T> -> Ptr<'F> (get pointer to struct field)
    // Also matches: p .*-> (fun x -> x.Field) (op_DotMultiplyMinusGreater)
    | Call(None, mi, [fieldLambda; ptrExpr]) when mi.Name = "fieldPtr" ->
        requireTypedPointerMemory mi.Name
        let! (ptrImp, ptrType, env') = child env ptrExpr
        // Extract field name from lambda
        let fieldName, fieldType =
            match fieldLambda with
            | Lambda(_, PropertyGet(_, pi, _)) -> pi.Name, pi.PropertyType
            | Lambda(_, FieldGet(_, fi)) -> fi.Name, fi.FieldType
            | _ -> failwithf "Expected field access lambda, got: %A" fieldLambda
        // Get struct type from first generic arg
        let structType = mi.GetGenericArguments().[0]
        let structLayout = getStructLayout structType
        match findField structLayout fieldName with
        | Some field ->
            let offset = field.Offset
            let ptr = if offset = 0 then ptrImp
                      else HL.Op(IAdd W64, [ptrImp; HL.Lit (HL.LInt (int64 offset))])
            return (ptr, fieldPointerType field, env')
        | None -> return failwithf "Field '%s' not found in struct '%s'" fieldName structLayout.Name

    // p .*-> f (infix operator version - args are swapped)
    | Call(None, mi, [ptrExpr; fieldLambda]) when mi.Name = "op_DotMultiplyMinusGreater" ->
        requireTypedPointerMemory mi.Name
        let! (ptrImp, ptrType, env') = child env ptrExpr
        // Extract field name from lambda
        let fieldName, fieldType =
            match fieldLambda with
            | Lambda(_, PropertyGet(_, pi, _)) -> pi.Name, pi.PropertyType
            | Lambda(_, FieldGet(_, fi)) -> fi.Name, fi.FieldType
            | _ -> failwithf "Expected field access lambda, got: %A" fieldLambda
        // Get struct type from first generic arg
        let structType = mi.GetGenericArguments().[0]
        let structLayout = getStructLayout structType
        match findField structLayout fieldName with
        | Some field ->
            let offset = field.Offset
            let ptr = if offset = 0 then ptrImp
                      else HL.Op(IAdd W64, [ptrImp; HL.Lit (HL.LInt (int64 offset))])
            return (ptr, fieldPointerType field, env')
        | None -> return failwithf "Field '%s' not found in struct '%s'" fieldName structLayout.Name

    // elemPtr: Arr<'T> -> int64 -> Ptr<'T> (get pointer to array element)
    // Also matches: arr .@. i (op_DotAtDot)
    | Call(None, mi, [arrExpr; idxExpr]) when mi.Name = "elemPtr" || mi.Name = "op_DotAtDot" ->
        requireTypedPointerMemory mi.Name
        let! (arrImp, arrType, env') = child env arrExpr
        let! (idxImp, _, env'') = child env' idxExpr
        // Get element type from generic arg of Arr<'T>
        let elemType = mi.GetGenericArguments().[0]
        let elemLayout = typeToLayout elemType
        let elemSize = layoutSize elemLayout
        // Compute address: base + idx * elemSize
        let addr = if elemSize = 1 then
                       HL.Op(IAdd W64, [arrImp; idxImp])
                   else
                       let scaledIdx = HL.Op(IMul W64, [idxImp; HL.Lit (HL.LInt (int64 elemSize))])
                       HL.Op(IAdd W64, [arrImp; scaledIdx])
        // Result is typed pointer
        let resultType = match elemLayout with
                         | Struct s -> TStructPtr s
                         | _ -> TPtr
        return (addr, resultType, env'')

    // tailArr: Ptr<'Header> -> int64 -> Arr<'Elem>
    | Call(None, mi, [hdrExpr; lenExpr]) when mi.Name = "tailArr" ->
        requireTypedPointerMemory mi.Name
        let! (hdrImp, _, env') = child env hdrExpr
        let! (_, _, env'') = child env' lenExpr
        let genericArgs = mi.GetGenericArguments()
        let headerLayout = typeToLayout genericArgs.[0]
        let elemLayout = typeToLayout genericArgs.[1]
        let headerSize = layoutSize headerLayout
        let baseAddr =
            if headerSize = 0 then hdrImp
            else HL.Op(IAdd W64, [hdrImp; HL.Lit(HL.LInt(int64 headerSize))])
        return (baseAddr, TArrayPtr elemLayout, env'')

    // tailPtr: Ptr<'Header> -> int64 -> Ptr<'Elem>
    | Call(None, mi, [hdrExpr; idxExpr]) when mi.Name = "tailPtr" ->
        requireTypedPointerMemory mi.Name
        let! (hdrImp, _, env') = child env hdrExpr
        let! (idxImp, _, env'') = child env' idxExpr
        let genericArgs = mi.GetGenericArguments()
        let headerLayout = typeToLayout genericArgs.[0]
        let elemLayout = typeToLayout genericArgs.[1]
        let headerSize = layoutSize headerLayout
        let elemSize = layoutSize elemLayout
        let baseAddr =
            if headerSize = 0 then hdrImp
            else HL.Op(IAdd W64, [hdrImp; HL.Lit(HL.LInt(int64 headerSize))])
        let addr =
            if elemSize = 1 then HL.Op(IAdd W64, [baseAddr; idxImp])
            else HL.Op(IAdd W64, [baseAddr; HL.Op(IMul W64, [idxImp; HL.Lit(HL.LInt(int64 elemSize))])])
        let resultType =
            match elemLayout with
            | Struct s -> TStructPtr s
            | _ -> TPtr
        return (addr, resultType, env'')

    // tailAfterArrPtr: Ptr<'Header> -> int64 -> Ptr<'Tail>
    | Call(None, mi, [hdrExpr; countExpr]) when mi.Name = "tailAfterArrPtr" ->
        requireTypedPointerMemory mi.Name
        let! (hdrImp, _, env') = child env hdrExpr
        let! (countImp, _, env'') = child env' countExpr
        let genericArgs = mi.GetGenericArguments()
        let headerLayout = typeToLayout genericArgs.[0]
        let elemLayout = typeToLayout genericArgs.[1]
        let tailLayout = typeToLayout genericArgs.[2]
        let headerSize = layoutSize headerLayout
        let elemSize = layoutSize elemLayout
        let baseAddr =
            if headerSize = 0 then hdrImp
            else HL.Op(IAdd W64, [hdrImp; HL.Lit(HL.LInt(int64 headerSize))])
        let addr =
            if elemSize = 1 then HL.Op(IAdd W64, [baseAddr; countImp])
            else HL.Op(IAdd W64, [baseAddr; HL.Op(IMul W64, [countImp; HL.Lit(HL.LInt(int64 elemSize))])])
        let resultType =
            match tailLayout with
            | Struct s -> TStructPtr s
            | _ -> TPtr
        return (addr, resultType, env'')

    // ptrAdd: int64 -> Ptr<'T> -> Ptr<'T> (pointer arithmetic, offset in bytes)
    | Call(None, mi, [offsetExpr; ptrExpr]) when mi.Name = "ptrAdd" ->
        requireTypedPointerNoByteArithmetic mi.Name
        let! (ptrImp, ptrType, env') = child env ptrExpr
        let! (offsetImp, _, env'') = child env' offsetExpr
        let addr = HL.Op(IAdd W64, [ptrImp; offsetImp])
        return (addr, ptrType, env'')  // Preserve pointer type

    // p .+. offset (op_DotPlusDot)
    | Call(None, mi, [ptrExpr; offsetExpr]) when mi.Name = "op_DotPlusDot" ->
        requireTypedPointerNoByteArithmetic mi.Name
        let! (ptrImp, ptrType, env') = child env ptrExpr
        let! (offsetImp, _, env'') = child env' offsetExpr
        let addr = HL.Op(IAdd W64, [ptrImp; offsetImp])
        return (addr, ptrType, env'')

    // ptr<'T>(addr) - create typed pointer from raw address
    | Call(None, mi, [addrExpr]) when mi.Name = "ptr" ->
        requireTypedPointerMemory mi.Name
        let! (addrImp, _, env') = child env addrExpr
        let elemType = mi.GetGenericArguments().[0]
        let elemLayout = typeToLayout elemType
        let resultType = match elemLayout with
                         | Struct s -> TStructPtr s
                         | _ -> TPtr
        return (addrImp, resultType, env')

    // heapPtr<'T>(bits) - typed pointer from compressed heap value.
    | Call(None, mi, [bitsExpr]) when mi.Name = "heapPtr" ->
        requireTypedPointerMemory mi.Name
        let! (bitsImp, _, env') = child env bitsExpr
        let elemType = mi.GetGenericArguments().[0]
        let elemLayout = typeToLayout elemType
        let addr = runtimeBuiltin "heap_abs_from_ref" [bitsImp]
        let resultType =
            match elemLayout with
            | Struct s -> TStructPtr s
            | _ -> TPtr
        return (addr, resultType, env')

    // hiddenShapeEntry(shapeId) - context-owned hidden-shape descriptor.
    | Call(None, mi, [shapeIdExpr]) when mi.Name = "hiddenShapeEntry" ->
        requireTypedPointerMemory mi.Name
        let! (shapeIdImp, _, env') = child env shapeIdExpr
        let entryLayout = typeToLayout typeof<Js.QuoteLang.TypedPtr.HiddenShapeEntry>
        let entrySize = layoutSize entryLayout
        let shapeIndex =
            HL.Op(
                IShrU W64,
                [shapeIdImp; intLit (int64 Js.QuoteLang.TypedPtr.HiddenShapeLayout.ShapeIdShift)])
        let addr =
            HL.Op(
                IAdd W64,
                [
                    loadCtx64Expr HiddenShapeContext.EntriesBase
                    HL.Op(IMul W64, [shapeIndex; intLit (int64 entrySize)])
                ])
        return (addr, TStructPtr (getStructLayout typeof<Js.QuoteLang.TypedPtr.HiddenShapeEntry>), env')

    // hiddenShapeTransitionEntry(index) - transition table entry after shape entries.
    | Call(None, mi, [indexExpr]) when mi.Name = "hiddenShapeTransitionEntry" ->
        requireTypedPointerMemory mi.Name
        let! (indexImp, _, env') = child env indexExpr
        let shapeEntryLayout = typeToLayout typeof<Js.QuoteLang.TypedPtr.HiddenShapeEntry>
        let transitionLayout = typeToLayout typeof<Js.QuoteLang.TypedPtr.HiddenShapeTransitionEntry>
        let shapeEntriesBytes =
            int64 Js.QuoteLang.TypedPtr.HiddenShapeLayout.EntryCapacity * int64 (layoutSize shapeEntryLayout)
        let transitionSize = layoutSize transitionLayout
        let transitionBase =
            HL.Op(IAdd W64, [loadCtx64Expr HiddenShapeContext.EntriesBase; intLit shapeEntriesBytes])
        let addr =
            HL.Op(
                IAdd W64,
                [transitionBase; HL.Op(IMul W64, [indexImp; intLit (int64 transitionSize)])])
        return (addr, TStructPtr (getStructLayout typeof<Js.QuoteLang.TypedPtr.HiddenShapeTransitionEntry>), env')

    // hiddenShapeTransitionBucket(hash) - bucket head for transition lookup.
    | Call(None, mi, [hashExpr]) when mi.Name = "hiddenShapeTransitionBucket" ->
        requireTypedPointerMemory mi.Name
        let! (hashImp, _, env') = child env hashExpr
        let bucketLayout = typeToLayout typeof<Js.QuoteLang.TypedPtr.HiddenShapeBucket>
        let bucketSize = layoutSize bucketLayout
        let bucketIndex =
            HL.Op(
                IAnd W64,
                [
                    hashImp
                    intLit (int64 Js.QuoteLang.TypedPtr.HiddenShapeLayout.TransitionBucketMask)
                ])
        let addr =
            HL.Op(
                IAdd W64,
                [
                    loadCtx64Expr HiddenShapeContext.TransitionBucketsBase
                    HL.Op(IMul W64, [bucketIndex; intLit (int64 bucketSize)])
                ])
        return (addr, TStructPtr (getStructLayout typeof<Js.QuoteLang.TypedPtr.HiddenShapeBucket>), env')

    | Call(None, mi, []) when mi.Name = "hiddenShapeCountPtr" ->
        requireTypedPointerMemory mi.Name
        return (ctxAddrExpr HiddenShapeContext.ShapeCount, TPtr, env)

    | Call(None, mi, []) when mi.Name = "hiddenShapeTransitionCountPtr" ->
        requireTypedPointerMemory mi.Name
        return (ctxAddrExpr HiddenShapeContext.TransitionCount, TPtr, env)

    | Call(None, mi, []) when mi.Name = "hiddenShapeEntryCapacity" ->
        requireTypedPointerMemory mi.Name
        return (intLit (int64 Js.QuoteLang.TypedPtr.HiddenShapeLayout.EntryCapacity), TInt64, env)

    | Call(None, mi, []) when mi.Name = "hiddenShapeTransitionEntryCapacity" ->
        requireTypedPointerMemory mi.Name
        return (intLit (int64 Js.QuoteLang.TypedPtr.HiddenShapeLayout.TransitionEntryCapacity), TInt64, env)

    // hiddenSlotICEntry(index) - per-callsite hidden-slot monomorphic cache.
    | Call(None, mi, [indexExpr]) when mi.Name = "hiddenSlotICEntry" ->
        requireTypedPointerMemory mi.Name
        let! (indexImp, _, env') = child env indexExpr
        let entryLayout = typeToLayout typeof<Js.QuoteLang.TypedPtr.HiddenSlotICEntry>
        let entrySize = layoutSize entryLayout
        let addr =
            HL.Op(
                IAdd W64,
                [
                    loadCtx64Expr HiddenSlotICContext.EntriesBase
                    HL.Op(IMul W64, [indexImp; intLit (int64 entrySize)])
                ])
        return (addr, TStructPtr (getStructLayout typeof<Js.QuoteLang.TypedPtr.HiddenSlotICEntry>), env')

    | Call(None, mi, []) when mi.Name = "hiddenSlotICEntryCapacity" ->
        requireTypedPointerMemory mi.Name
        return (loadCtx64Expr HiddenSlotICContext.EntryCapacity, TInt64, env)

    // header(addr) - typed pointer constructor wrapper used by accessor modules
    | Call(None, mi, [addrExpr]) when mi.Name = "header" ->
        requireTypedPointerMemory mi.Name
        let! (addrImp, _, env') = child env addrExpr
        let elemType =
            if not mi.ReturnType.IsGenericType then
                failwithf "header wrapper must return Ptr<_>, got %A" mi.ReturnType
            mi.ReturnType.GetGenericArguments().[0]
        let elemLayout = typeToLayout elemType
        let resultType =
            match elemLayout with
            | Struct s -> TStructPtr s
            | _ -> TPtr
        return (addrImp, resultType, env')

    // Typed field-pointer wrappers used by memory accessor modules
    | Call(None, mi, [ptrExpr])
        when mi.Name = "propCountPtr"
          || mi.Name = "objectSizePtr"
          || mi.Name = "flagsPtr"
          || mi.Name = "validityCellIdxPtr"
          || mi.Name = "nameHashPtr"
          || mi.Name = "slotIndexPtr"
          || mi.Name = "nameStrPtr"
          || mi.Name = "nameSymbolPtr" ->
        requireTypedPointerMemory mi.Name
        let! (ptrImp, _, env') = child env ptrExpr
        let structType =
            let pt = mi.GetParameters().[0].ParameterType
            if pt.IsGenericType then pt.GetGenericArguments().[0]
            else failwithf "Expected Ptr<_> parameter for %s, got %A" mi.Name pt
        let fieldName =
            match mi.Name with
            | "propCountPtr" -> "PropCount"
            | "objectSizePtr" -> "ObjectSize"
            | "flagsPtr" -> "Flags"
            | "validityCellIdxPtr" -> "ValidityCellIdx"
            | "nameHashPtr" -> "NameHash"
            | "slotIndexPtr" -> "SlotIndex"
            | "nameStrPtr" -> "NameStr"
            | "nameSymbolPtr" -> "NameSymbol"
            | _ -> failwithf "Unhandled typed ptr wrapper %s" mi.Name
        let structLayout = getStructLayout structType
        match findField structLayout fieldName with
        | Some field ->
            let ptr =
                if field.Offset = 0 then ptrImp
                else HL.Op(IAdd W64, [ptrImp; HL.Lit(HL.LInt(int64 field.Offset))])
            return (ptr, fieldPointerType field, env')
        | None ->
            return failwithf "Field '%s' not found in struct '%s'" fieldName structLayout.Name

    // Shape.props(hdr) - array view over property descriptors in a shape block
    | Call(None, mi, [hdrExpr]) when mi.Name = "props" ->
        requireTypedPointerMemory mi.Name
        let! (hdrImp, _, env') = child env hdrExpr
        let elemLayout = typeToLayout typeof<Js.QuoteLang.TypedPtr.NativePropDescriptor>
        let headerSize = layoutSize (typeToLayout typeof<Js.QuoteLang.TypedPtr.NativeShapeHeader>)
        let baseAddr =
            if headerSize = 0 then hdrImp
            else HL.Op(IAdd W64, [hdrImp; HL.Lit(HL.LInt(int64 headerSize))])
        return (baseAddr, TArrayPtr elemLayout, env')

    // Shape.propPtr(hdr, i) - pointer to property descriptor in a shape block
    | Call(None, mi, [hdrExpr; idxExpr]) when mi.Name = "propPtr" ->
        requireTypedPointerMemory mi.Name
        let! (hdrImp, _, env') = child env hdrExpr
        let! (idxImp, _, env'') = child env' idxExpr
        let headerSize = layoutSize (typeToLayout typeof<Js.QuoteLang.TypedPtr.NativeShapeHeader>)
        let elemLayout = typeToLayout typeof<Js.QuoteLang.TypedPtr.NativePropDescriptor>
        let elemSize = layoutSize elemLayout
        let baseAddr =
            if headerSize = 0 then hdrImp
            else HL.Op(IAdd W64, [hdrImp; HL.Lit(HL.LInt(int64 headerSize))])
        let scaledIdx = HL.Op(IMul W64, [idxImp; HL.Lit(HL.LInt(int64 elemSize))])
        let addr = HL.Op(IAdd W64, [baseAddr; scaledIdx])
        let resultType =
            match elemLayout with
            | Struct s -> TStructPtr s
            | _ -> TPtr
        return (addr, resultType, env'')

    // Shape.nextBlockPtr(hdr) - pointer to overflow link slot in a shape block
    | Call(None, mi, [hdrExpr]) when mi.Name = "nextBlockPtr" ->
        requireTypedPointerMemory mi.Name
        let! (hdrImp, _, env') = child env hdrExpr
        let headerSize = layoutSize (typeToLayout typeof<Js.QuoteLang.TypedPtr.NativeShapeHeader>)
        let elemSize = layoutSize (typeToLayout typeof<Js.QuoteLang.TypedPtr.NativePropDescriptor>)
        let linkOffset = headerSize + Js.QuoteLang.TypedPtr.Sizes.ShapePropsPerBlock * elemSize
        let addr = HL.Op(IAdd W64, [hdrImp; HL.Lit(HL.LInt(int64 linkOffset))])
        return (addr, TPtr, env')

    // arr<'T>(base, len) - create typed array from base + length
    | Call(None, mi, [baseExpr; _lenExpr]) when mi.Name = "arr" ->
        requireTypedPointerMemory mi.Name
        let! (baseImp, _, env') = child env baseExpr
        let elemType = mi.GetGenericArguments().[0]
        let elemLayout = typeToLayout elemType
        return (baseImp, TArrayPtr elemLayout, env')

    // raw(ptr) - extract raw address from typed pointer
    | Call(None, mi, [ptrExpr]) when mi.Name = "raw" ->
        requireRawMemory mi.Name
        let! (ptrImp, _, env') = child env ptrExpr
        return (ptrImp, TInt64, env')

    // cast<'T,'U>(ptr) / Ptr<'T>.cast<'U>() - cast pointer type
    | Call(None, mi, [ptrExpr]) when mi.Name = "cast" ->
        requireTypedPointerMemory mi.Name
        let! (ptrImp, _, env') = child env ptrExpr
        let genericArgs = mi.GetGenericArguments()
        let targetType = genericArgs.[genericArgs.Length - 1]
        let targetLayout = typeToLayout targetType
        let resultType = match targetLayout with
                         | Struct s -> TStructPtr s
                         | _ -> TPtr
        return (ptrImp, resultType, env')

    // basePtr(arr) - get base pointer from array
    | Call(None, mi, [arrExpr]) when mi.Name = "basePtr" ->
        requireTypedPointerMemory mi.Name
        let! (arrImp, arrType, env') = child env arrExpr
        let elemType = mi.GetGenericArguments().[0]
        let elemLayout = typeToLayout elemType
        let resultType = match elemLayout with
                         | Struct s -> TStructPtr s
                         | _ -> TPtr
        return (arrImp, resultType, env')

    // arrLen(arr) - get array length
    | Call(None, mi, [arrExpr]) when mi.Name = "arrLen" ->
        requireTypedPointerMemory mi.Name
        let! (arrImp, _, env') = child env arrExpr
        // For Arr struct, length is second field (offset 8)
        let lenAddr = HL.Op(IAdd W64, [arrImp; HL.Lit (HL.LInt 8L)])
        return (HL.Load(W64, LoadKind.stated ValueKind.Int, lenAddr), TInt64, env')

    // sizeOf<'T>() - compile-time size
    | Call(None, mi, []) when mi.Name = "sizeOf" ->
        let elemType = mi.GetGenericArguments().[0]
        let elemLayout = typeToLayout elemType
        let size = layoutSize elemLayout
        return (HL.Lit (HL.LInt (int64 size)), TInt64, env)

    // ========================================================================
    // JsHeap module: opaque JS heap value operations
    // ========================================================================

    | Call(None, mi, []) when isModuleCall "JsHeap" mi && mi.Name = "undefined" ->
        return (statedJsValue (HL.Lit HL.LUndefined), TInt64, env)

    | Call(None, mi, []) when isModuleCall "JsHeap" mi && mi.Name = "null_" ->
        return (statedJsValue (HL.Lit HL.LNull), TInt64, env)

    | Call(None, mi, [valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "bool" ->
        let! (valueImp, _, env') = child env valueExpr
        return (statedJsValue (boolValueExpr valueImp), TInt64, env')

    | Call(None, mi, [valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "int" ->
        let! (valueImp, _, env') = child env valueExpr
        return (statedJsValue (mkSmiExpr valueImp), TInt64, env')

    | Call(None, mi, [bitsExpr]) when isModuleCall "JsHeap" mi && mi.Name = "numberFromFloat64Bits" ->
        let! (bitsImp, _, env') = child env bitsExpr
        return (statedJsValue (jsNumberFromFloat64BitsExpr bitsImp), TInt64, env')

    | Call(None, mi, [valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "intValue" ->
        let! (valueImp, _, env') = child env valueExpr
        return (decodeSmiExpr valueImp, TInt64, env')

    | Call(None, mi, [valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "float64Bits" ->
        let! (valueImp, _, env') = child env valueExpr
        return (jsNumberFloat64BitsExpr valueImp, TInt64, env')

    | Call(None, mi, [Patterns.Value((:? string as s), _)]) when isModuleCall "JsHeap" mi && mi.Name = "nameLiteral" ->
        return (jsStringLiteralExpr s, TInt64, env)

    | Call(None, mi, [Patterns.Value((:? string as s), _)]) when isModuleCall "JsHeap" mi && mi.Name = "stringLiteral" ->
        return (jsRuntimeStringLiteralExpr s, TInt64, env)

    | Call(None, mi, [_]) when isModuleCall "JsHeap" mi && (mi.Name = "nameLiteral" || mi.Name = "stringLiteral") ->
        return failwithf "JsHeap.%s requires a compile-time string literal" mi.Name

    | Call(None, mi, [valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "toString" ->
        let! (valueImp, _, env') = child env valueExpr
        return (jsBuiltin "to_string" [valueImp], TInt64, env')

    | Call(None, mi, [symbolExpr]) when isModuleCall "JsHeap" mi && mi.Name = "symbolKey" ->
        let! (symbolImp, _, env') = child env symbolExpr
        // An indirect call through a fixed native cell (JsHeap.symbolToKeyCellAddress) to `symbol_to_key`.
        return (HL.RuntimeCall(HL.Load(W64, LoadKind.stated ValueKind.RawAddr, intLit Js.QuoteLang.JsHeap.symbolToKeyCellAddress), [symbolImp]), TInt64, env')

    | Call(None, mi, [valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "objectToStringTag" ->
        let! (valueImp, _, env') = child env valueExpr
        return (jsBuiltin "obj_tostring_tag" [valueImp], TInt64, env')

    | Call(None, mi, [leftExpr; rightExpr]) when isModuleCall "JsHeap" mi && mi.Name = "concat" ->
        let! (leftImp, _, env') = child env leftExpr
        let! (rightImp, _, env'') = child env' rightExpr
        return (statedJsValue (jsBuiltin "js_add_slow" [leftImp; rightImp]), TInt64, env'')

    | Call(None, mi, [arrayExpr; separatorExpr]) when isModuleCall "JsHeap" mi && mi.Name = "arrayJoinFast" ->
        let! (arrayImp, _, env') = child env arrayExpr
        let! (separatorImp, _, env'') = child env' separatorExpr
        return (jsBuiltin "method_arr_join" [arrayImp; separatorImp], TInt64, env'')

    | Call(None, mi, [valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "base64EncodeLatin1" ->
        let! (valueImp, _, env') = child env valueExpr
        return (jsBuiltin "js_base64_encode_latin1" [valueImp], TInt64, env')

    | Call(None, mi, [valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "base64DecodeLatin1" ->
        let! (valueImp, _, env') = child env valueExpr
        return (jsBuiltin "js_base64_decode_latin1" [valueImp], TInt64, env')

    | Call(None, mi, [leftExpr; rightExpr]) when isModuleCall "JsHeap" mi && mi.Name = "strictEquals" ->
        let! (leftImp, _, env') = child env leftExpr
        let! (rightImp, _, env'') = child env' rightExpr
        return (jsBuiltin "strictEqual" [leftImp; rightImp], TInt64, env'')

    | Call(None, mi, [leftExpr; rightExpr]) when isModuleCall "JsHeap" mi && mi.Name = "sameValue" ->
        let! (leftImp, _, env') = child env leftExpr
        let! (rightImp, _, env'') = child env' rightExpr
        return (jsBuiltin "js_same_value" [leftImp; rightImp], TInt64, env'')

    | Call(None, mi, [valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "kind" ->
        let! (valueImp, _, env') = child env valueExpr
        return (jsBuiltin "js_value_kind" [valueImp], TInt64, env')

    | Call(None, mi, [valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "stringLength" ->
        let! (valueImp, _, env') = child env valueExpr
        return (jsBuiltin "js_string_length_value" [valueImp], TInt64, env')

    | Call(None, mi, [valueExpr; indexExpr]) when isModuleCall "JsHeap" mi && mi.Name = "stringCharCodeAt" ->
        let! (valueImp, _, env') = child env valueExpr
        let! (indexImp, _, env'') = child env' indexExpr
        return (jsBuiltin "js_string_char_code_at" [valueImp; indexImp], TInt64, env'')

    | Call(None, mi, [valueExpr; startExpr; lengthExpr]) when isModuleCall "JsHeap" mi && mi.Name = "stringSlice" ->
        let! (valueImp, _, env') = child env valueExpr
        let! (startImp, _, env'') = child env' startExpr
        let! (lengthImp, _, env''') = child env'' lengthExpr
        return (jsBuiltin "method_str_substr" [valueImp; mkSmiExpr startImp; mkSmiExpr lengthImp], TInt64, env''')

    | Call(None, mi, [fillExpr; countExpr]) when isModuleCall "JsHeap" mi && mi.Name = "stringRepeatFill" ->
        let! (fillImp, _, env') = child env fillExpr
        let! (countImp, _, env'') = child env' countExpr
        return (jsBuiltin "str_repeat_fill" [fillImp; mkSmiExpr countImp], TInt64, env'')

    | Call(None, mi, [valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "stringAsciiUpper" ->
        let! (valueImp, _, env') = child env valueExpr
        return (jsBuiltin "method_str_toUpperCase" [valueImp], TInt64, env')

    | Call(None, mi, [valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "stringAsciiLower" ->
        let! (valueImp, _, env') = child env valueExpr
        return (jsBuiltin "method_str_toLowerCase" [valueImp], TInt64, env')

    | Call(None, mi, [codeUnitExpr]) when isModuleCall "JsHeap" mi && mi.Name = "stringFromCodeUnit" ->
        let! (codeUnitImp, _, env') = child env codeUnitExpr
        return (stringFromCodeUnitExpr codeUnitImp, TInt64, env')

    | Call(None, mi, [valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "isRegex" ->
        let! (valueImp, _, env') = child env valueExpr
        return (jsBuiltin "is_regex" [valueImp], TInt64, env')

    | Call(None, mi, [sourceExpr; flagsExpr]) when isModuleCall "JsHeap" mi && mi.Name = "regexCompile" ->
        let! (sourceImp, _, env') = child env sourceExpr
        let! (flagsImp, _, env'') = child env' flagsExpr
        return (jsBuiltin "regex_compile" [sourceImp; flagsImp], TInt64, env'')

    | Call(None, mi, [valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "regexIsGlobal" ->
        let! (valueImp, _, env') = child env valueExpr
        return (jsBuiltin "regex_is_global" [valueImp], TInt64, env')

    | Call(None, mi, [valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "regexGetLastIndex" ->
        let! (valueImp, _, env') = child env valueExpr
        return (jsBuiltin "regex_get_last_index" [valueImp], TInt64, env')

    | Call(None, mi, [regexExpr; indexExpr]) when isModuleCall "JsHeap" mi && mi.Name = "regexSetLastIndex" ->
        let! (regexImp, _, env') = child env regexExpr
        let! (indexImp, _, env'') = child env' indexExpr
        return (jsBuiltin "regex_set_last_index" [regexImp; indexImp], TInt64, env'')

    | Call(None, mi, [valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "regexGetSource" ->
        let! (valueImp, _, env') = child env valueExpr
        return (jsBuiltin "regex_get_source" [valueImp], TInt64, env')

    | Call(None, mi, [valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "regexGetFlagsBits" ->
        let! (valueImp, _, env') = child env valueExpr
        return (jsBuiltin "regex_get_flags_bits" [valueImp], TInt64, env')

    | Call(None, mi, [regexExpr; strExpr; startExpr]) when isModuleCall "JsHeap" mi && mi.Name = "regexExecFrom" ->
        let! (regexImp, _, env') = child env regexExpr
        let! (strImp, _, env'') = child env' strExpr
        let! (startImp, _, env''') = child env'' startExpr
        return (jsBuiltin "regex_exec_from" [regexImp; strImp; startImp], TInt64, env''')

    | Call(None, mi, [regexExpr; strExpr]) when isModuleCall "JsHeap" mi && mi.Name = "regexTest" ->
        let! (regexImp, _, env') = child env regexExpr
        let! (strImp, _, env'') = child env' strExpr
        return (jsBuiltin "regex_test" [regexImp; strImp], TInt64, env'')

    | Call(None, mi, [strExpr; regexExpr]) when isModuleCall "JsHeap" mi && mi.Name = "strSearchRegex" ->
        let! (strImp, _, env') = child env strExpr
        let! (regexImp, _, env'') = child env' regexExpr
        return (jsBuiltin "str_search_re" [strImp; regexImp], TInt64, env'')

    | Call(None, mi, [strExpr; regexExpr]) when isModuleCall "JsHeap" mi && mi.Name = "strMatchRegex" ->
        let! (strImp, _, env') = child env strExpr
        let! (regexImp, _, env'') = child env' regexExpr
        return (jsBuiltin "str_match_re" [strImp; regexImp], TInt64, env'')

    | Call(None, mi, [valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "parseIntValue" ->
        let! (valueImp, _, env') = child env valueExpr
        return (jsBuiltin "parseInt" [valueImp], TInt64, env')

    | Call(None, mi, [valueExpr; radixExpr]) when isModuleCall "JsHeap" mi && mi.Name = "parseIntRadixValue" ->
        let! (valueImp, _, env') = child env valueExpr
        let! (radixImp, _, env'') = child env' radixExpr
        return (jsBuiltin "parseInt_radix" [valueImp; radixImp], TInt64, env'')

    | Call(None, mi, [valueExpr; radixExpr]) when isModuleCall "JsHeap" mi && mi.Name = "numberToStringRadix" ->
        let! (valueImp, _, env') = child env valueExpr
        let! (radixImp, _, env'') = child env' radixExpr
        return (jsBuiltin "num_toString_radix" [valueImp; radixImp], TInt64, env'')

    // `num_toFixed` is the two-argument entry of the number formatter: the number and the
    // Smi `mode * 256 + argument` (JsHeap.NumFormatMode; the argument is at most 100).
    | Call(None, mi, [valueExpr; modeExpr; argExpr]) when isModuleCall "JsHeap" mi && mi.Name = "numberFormat" ->
        let! (valueImp, _, envA) = child env valueExpr
        let! (modeImp, _, envB) = child envA modeExpr
        let! (argImp, _, envC) = child envB argExpr
        let spec = HL.Op(IOr W64, [HL.Op(IShl W64, [modeImp; intLit 8L]); argImp])
        return (jsBuiltin "num_toFixed" [valueImp; mkSmiExpr spec], TInt64, envC)

    | Call(None, mi, [valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "mathFloor" ->
        let! (valueImp, _, env') = child env valueExpr
        return (jsBuiltin "math_floor" [valueImp], TInt64, env')

    | Call(None, mi, [valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "mathCeil" ->
        let! (valueImp, _, env') = child env valueExpr
        return (jsBuiltin "math_ceil" [valueImp], TInt64, env')

    | Call(None, mi, [valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "mathRound" ->
        let! (valueImp, _, env') = child env valueExpr
        return (jsBuiltin "math_round" [valueImp], TInt64, env')

    | Call(None, mi, []) when isModuleCall "JsHeap" mi && mi.Name = "mathRandom" ->
        return (jsBuiltin "math_random" [HL.Lit(HL.LInt 0L)], TInt64, env)

    | Call(None, mi, [valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "mathClz32" ->
        let! (valueImp, _, env') = child env valueExpr
        return (jsBuiltin "math_clz32" [valueImp], TInt64, env')

    | Call(None, mi, [leftExpr; rightExpr]) when isModuleCall "JsHeap" mi && mi.Name = "mathImul" ->
        let! (leftImp, _, env') = child env leftExpr
        let! (rightImp, _, env'') = child env' rightExpr
        return (jsBuiltin "math_imul" [leftImp; rightImp], TInt64, env'')

    | Call(None, mi, [valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "consoleLogValue" ->
        let! (valueImp, _, env') = child env valueExpr
        return (statedJsValue (jsBuiltin "console_log_val" [valueImp]), TInt64, env')

    | Call(None, mi, []) when isModuleCall "JsHeap" mi && mi.Name = "consoleLogSpace" ->
        return (jsBuiltin "console_log_space" [HL.Lit(HL.LInt 0L)], TInt64, env)

    | Call(None, mi, []) when isModuleCall "JsHeap" mi && mi.Name = "consoleLogNewline" ->
        return (jsBuiltin "console_log_newline" [HL.Lit(HL.LInt 0L)], TInt64, env)

    | Call(None, mi, []) when isModuleCall "JsHeap" mi && mi.Name = "symbolAlloc" ->
        return (jsBuiltin "symbol_alloc" [intLit 0L], TInt64, env)

    | Call(None, mi, [idExpr]) when isModuleCall "JsHeap" mi && mi.Name = "wellKnownSymbol" ->
        let! (idImp, _, env') = child env idExpr
        return (jsBuiltin "symbol_wellknown" [mkSmiExpr idImp], TInt64, env')

    | Call(None, mi, [ctorExpr; protoExpr; iteratorExpr; toPrimitiveExpr; toStringTagExpr; hasInstanceExpr])
        when isModuleCall "JsHeap" mi && mi.Name = "publishSymbolContext" ->
        let! (ctorImp, _, env') = child env ctorExpr
        let! (protoImp, _, env'') = child env' protoExpr
        let! (iteratorImp, _, env''') = child env'' iteratorExpr
        let! (toPrimitiveImp, _, env'''') = child env''' toPrimitiveExpr
        let! (toStringTagImp, _, env''''') = child env'''' toStringTagExpr
        let! (hasInstanceImp, _, env'''''') = child env''''' hasInstanceExpr
        return (jsBuiltin
                   "symbol_publish_context"
                    [ctorImp; protoImp; iteratorImp; toPrimitiveImp; toStringTagImp; hasInstanceImp],
                TInt64,
                env'''''')

    | Call(None, mi, [typeErrorNullExpr; typeErrorUndefinedExpr; rangeErrorExpr])
        when isModuleCall "JsHeap" mi && mi.Name = "publishErrorContext" ->
        let! (typeErrorNullImp, _, env') = child env typeErrorNullExpr
        let! (typeErrorUndefinedImp, _, env'') = child env' typeErrorUndefinedExpr
        let! (rangeErrorImp, _, env''') = child env'' rangeErrorExpr
        return (jsBuiltin
                   "error_publish_context"
                   [typeErrorNullImp; typeErrorUndefinedImp; rangeErrorImp],
                TInt64,
                env''')

    | Call(None, mi, []) when isModuleCall "JsHeap" mi && mi.Name = "runtimeScratchRoot0" ->
        return (runtimeBuiltin "runtime_scratch_root0" [], TInt64, env)

    | Call(None, mi, []) when isModuleCall "JsHeap" mi && mi.Name = "runtimeScratchRoot1" ->
        return (runtimeBuiltin "runtime_scratch_root1" [], TInt64, env)

    | Call(None, mi, []) when isModuleCall "JsHeap" mi && mi.Name = "runtimeScratchRoot2" ->
        return (runtimeBuiltin "runtime_scratch_root2" [], TInt64, env)

    | Call(None, mi, []) when isModuleCall "JsHeap" mi && mi.Name = "runtimeScratchRoot3" ->
        return (runtimeBuiltin "runtime_scratch_root3" [], TInt64, env)

    | Call(None, mi, []) when isModuleCall "JsHeap" mi && mi.Name = "runtimeScratchInt3" ->
        return (runtimeBuiltin "runtime_scratch_root3" [], TInt64, env)

    | Call(None, mi, [slotExpr]) when isModuleCall "JsHeap" mi && mi.Name = "runtimeContextGet" ->
        let! (slotImp, _, env') = child env slotExpr
        let slotAddr =
            HL.Op(
                IAdd W64,
                [
                    ctxAddrExpr Js.IR.RuntimeContextLayout.RuntimeContextHeapSlotsBase
                    HL.Op(IMul W64, [slotImp; intLit 8L])
                ])
        // A context heap slot holds a JS value. The load width is what tells the
        // backend whether the result is a GC root: only a W32 load is one
        // (LowCodeGen's LetLoad rule - a W64 load is raw bits). The slot is 8 bytes
        // with the value zero-extended, so its low word is the whole value.
        return (HL.Load(W32, markerLoadKind mi, slotAddr), TInt64, env')

    | Call(None, mi, [slotExpr; valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "runtimeContextSet" ->
        let! (slotImp, _, env') = child env slotExpr
        let! (valueImp, _, env'') = child env' valueExpr
        let body slotRef =
            bindExpr "__runtime_context_slot_value" valueImp (fun valueRef ->
                let slotAddr =
                    HL.Op(
                        IAdd W64,
                        [
                            ctxAddrExpr Js.IR.RuntimeContextLayout.RuntimeContextHeapSlotsBase
                            HL.Op(IMul W64, [slotRef; intLit 8L])
                        ])
                HL.Seq(HL.Store(W64, slotAddr, valueRef), valueRef))
        return (bindExpr "__runtime_context_slot_id" slotImp body, TInt64, env'')

    | Call(None, mi, [functionExpr; nameExpr]) when isModuleCall "JsHeap" mi && mi.Name = "functionValue" ->
        match view functionExpr, tryNameLiteralExpr (view nameExpr) with
        | Var _, Some jsName ->
            preseedFunctionNameFromDirectExpr "JsHeap.functionValue" (view functionExpr) jsName
            let! (functionImp, _, env') = child env functionExpr
            return (functionImp, TInt64, env')
        | _ ->
            return failwith "JsHeap.functionValue requires a local function value and compile-time JsHeap.nameLiteral"

    | Call(None, mi, [fnExpr; thisExpr; argsArrayExpr]) when isModuleCall "JsHeap" mi && mi.Name = "call" ->
        let! (fnImp, _, env') = child env fnExpr
        let! (thisImp, _, env'') = child env' thisExpr
        let! (argsArrayImp, _, env''') = child env'' argsArrayExpr
        return (callFunctionExpr fnImp thisImp argsArrayImp, TInt64, env''')

    | Call(None, mi, [fnExpr; thisExpr; argsArrayExpr]) when isModuleCall "JsHeap" mi && mi.Name = "callProtected" ->
        let! (fnImp, _, env') = child env fnExpr
        let! (thisImp, _, env'') = child env' thisExpr
        let! (argsArrayImp, _, env''') = child env'' argsArrayExpr
        return (callProtectedFunctionExpr fnImp thisImp argsArrayImp, TInt64, env''')

    | Call(None, mi, [fnExpr; thisExpr]) when isModuleCall "JsHeap" mi && mi.Name = "call0" ->
        let! (fnImp, _, env') = child env fnExpr
        let! (thisImp, _, env'') = child env' thisExpr
        return (callFunctionWithArgListExpr fnImp thisImp [], TInt64, env'')

    | Call(None, mi, [fnExpr; thisExpr; arg0Expr]) when isModuleCall "JsHeap" mi && mi.Name = "call1" ->
        let! (fnImp, _, env') = child env fnExpr
        let! (thisImp, _, env'') = child env' thisExpr
        let! (arg0Imp, _, env''') = child env'' arg0Expr
        return (callFunctionWithArgListExpr fnImp thisImp [arg0Imp], TInt64, env''')

    | Call(None, mi, [fnExpr; thisExpr; arg0Expr; arg1Expr]) when isModuleCall "JsHeap" mi && mi.Name = "call2" ->
        let! (fnImp, _, env') = child env fnExpr
        let! (thisImp, _, env'') = child env' thisExpr
        let! (arg0Imp, _, env''') = child env'' arg0Expr
        let! (arg1Imp, _, env'''') = child env''' arg1Expr
        return (callFunctionWithArgListExpr fnImp thisImp [arg0Imp; arg1Imp], TInt64, env'''')

    | Call(None, mi, [fnExpr; thisExpr; arg0Expr; arg1Expr; arg2Expr]) when isModuleCall "JsHeap" mi && mi.Name = "call3" ->
        let! (fnImp, _, env') = child env fnExpr
        let! (thisImp, _, env'') = child env' thisExpr
        let! (arg0Imp, _, env''') = child env'' arg0Expr
        let! (arg1Imp, _, env'''') = child env''' arg1Expr
        let! (arg2Imp, _, env''''') = child env'''' arg2Expr
        return (callFunctionWithArgListExpr fnImp thisImp [arg0Imp; arg1Imp; arg2Imp], TInt64, env''''')

    | Call(None, mi, [fnExpr; thisExpr; arg0Expr; arg1Expr; arg2Expr; arg3Expr]) when isModuleCall "JsHeap" mi && mi.Name = "call4" ->
        let! (fnImp, _, env') = child env fnExpr
        let! (thisImp, _, env'') = child env' thisExpr
        let! (arg0Imp, _, env''') = child env'' arg0Expr
        let! (arg1Imp, _, env'''') = child env''' arg1Expr
        let! (arg2Imp, _, env''''') = child env'''' arg2Expr
        let! (arg3Imp, _, env'''''') = child env''''' arg3Expr
        return (callFunctionWithArgListExpr fnImp thisImp [arg0Imp; arg1Imp; arg2Imp; arg3Imp], TInt64, env'''''')

    | Call(None, mi, [fnExpr; thisExpr; arg0Expr; arg1Expr; arg2Expr; arg3Expr; arg4Expr]) when isModuleCall "JsHeap" mi && mi.Name = "call5" ->
        let! (fnImp, _, env') = child env fnExpr
        let! (thisImp, _, env'') = child env' thisExpr
        let! (arg0Imp, _, env''') = child env'' arg0Expr
        let! (arg1Imp, _, env'''') = child env''' arg1Expr
        let! (arg2Imp, _, env''''') = child env'''' arg2Expr
        let! (arg3Imp, _, env'''''') = child env''''' arg3Expr
        let! (arg4Imp, _, env''''''') = child env'''''' arg4Expr
        return (callFunctionWithArgListExpr fnImp thisImp [arg0Imp; arg1Imp; arg2Imp; arg3Imp; arg4Imp], TInt64, env''''''')

    | Call(None, mi, [fnExpr; thisExpr]) when isModuleCall "JsHeap" mi && mi.Name = "call0Protected" ->
        let! (fnImp, _, env') = child env fnExpr
        let! (thisImp, _, env'') = child env' thisExpr
        return (callProtectedFunctionWithArgListExpr fnImp thisImp [], TInt64, env'')

    | Call(None, mi, [fnExpr; thisExpr; arg0Expr]) when isModuleCall "JsHeap" mi && mi.Name = "call1Protected" ->
        let! (fnImp, _, env') = child env fnExpr
        let! (thisImp, _, env'') = child env' thisExpr
        let! (arg0Imp, _, env''') = child env'' arg0Expr
        return (callProtectedFunctionWithArgListExpr fnImp thisImp [arg0Imp], TInt64, env''')

    | Call(None, mi, [fnExpr; thisExpr; arg0Expr; arg1Expr]) when isModuleCall "JsHeap" mi && mi.Name = "call2Protected" ->
        let! (fnImp, _, env') = child env fnExpr
        let! (thisImp, _, env'') = child env' thisExpr
        let! (arg0Imp, _, env''') = child env'' arg0Expr
        let! (arg1Imp, _, env'''') = child env''' arg1Expr
        return (callProtectedFunctionWithArgListExpr fnImp thisImp [arg0Imp; arg1Imp], TInt64, env'''')

    | Call(None, mi, [fnExpr; thisExpr; arg0Expr; arg1Expr; arg2Expr]) when isModuleCall "JsHeap" mi && mi.Name = "call3Protected" ->
        let! (fnImp, _, env') = child env fnExpr
        let! (thisImp, _, env'') = child env' thisExpr
        let! (arg0Imp, _, env''') = child env'' arg0Expr
        let! (arg1Imp, _, env'''') = child env''' arg1Expr
        let! (arg2Imp, _, env''''') = child env'''' arg2Expr
        return (callProtectedFunctionWithArgListExpr fnImp thisImp [arg0Imp; arg1Imp; arg2Imp], TInt64, env''''')

    | Call(None, mi, [fnExpr; thisExpr; arg0Expr; arg1Expr; arg2Expr; arg3Expr]) when isModuleCall "JsHeap" mi && mi.Name = "call4Protected" ->
        let! (fnImp, _, env') = child env fnExpr
        let! (thisImp, _, env'') = child env' thisExpr
        let! (arg0Imp, _, env''') = child env'' arg0Expr
        let! (arg1Imp, _, env'''') = child env''' arg1Expr
        let! (arg2Imp, _, env''''') = child env'''' arg2Expr
        let! (arg3Imp, _, env'''''') = child env''''' arg3Expr
        return (callProtectedFunctionWithArgListExpr fnImp thisImp [arg0Imp; arg1Imp; arg2Imp; arg3Imp], TInt64, env'''''')

    | Call(None, mi, [fnExpr; thisExpr; arg0Expr; arg1Expr; arg2Expr; arg3Expr; arg4Expr]) when isModuleCall "JsHeap" mi && mi.Name = "call5Protected" ->
        let! (fnImp, _, env') = child env fnExpr
        let! (thisImp, _, env'') = child env' thisExpr
        let! (arg0Imp, _, env''') = child env'' arg0Expr
        let! (arg1Imp, _, env'''') = child env''' arg1Expr
        let! (arg2Imp, _, env''''') = child env'''' arg2Expr
        let! (arg3Imp, _, env'''''') = child env''''' arg3Expr
        let! (arg4Imp, _, env''''''') = child env'''''' arg4Expr
        return (callProtectedFunctionWithArgListExpr fnImp thisImp [arg0Imp; arg1Imp; arg2Imp; arg3Imp; arg4Imp], TInt64, env''''''')

    | Call(None, mi, []) when isModuleCall "JsHeap" mi && mi.Name = "hasException" ->
        return (jsBuiltin "js_has_exception" [], TInt64, env)

    | Call(None, mi, []) when isModuleCall "JsHeap" mi && mi.Name = "takeException" ->
        return (jsBuiltin "js_take_exception" [], TInt64, env)
    | Call(None, mi, [source; direct; strict; thrower]) when isModuleCall "JsHeap" mi && mi.Name = "compileEval" ->
        let! (s, _, e1) = child env source
        let! (d, _, e2) = child e1 direct
        let! (flags, _, e3) = child e2 strict
        let! (fail, _, e4) = child e3 thrower
        return (jsBuiltin "eval_compile" [s;d;flags;fail], TInt64, e4)
    | Call(None, mi, [kindExpr; textExpr]) when isModuleCall "JsHeap" mi && mi.Name = "dynamicFunctionPart" ->
        let! (kindImp, _, e1) = child env kindExpr
        let! (textImp, _, e2) = child e1 textExpr
        return (hostBuiltin "dynamic_function_part" [mkSmiExpr kindImp; textImp] |> decodeSmiExpr, TInt64, e2)
    | Call(None, mi, [countExpr; throwerExpr]) when isModuleCall "JsHeap" mi && mi.Name = "compileDynamicFunction" ->
        let! (count, _, e1) = child env countExpr
        let! (fail, _, e2) = child e1 throwerExpr
        return (jsBuiltin "dynamic_function_compile" [count; count; count; fail], TInt64, e2)
    | Call(None, mi, []) when isModuleCall "JsHeap" mi && mi.Name = "dynamicFunctionError" ->
        return (hostBuiltin "dynamic_function_error" [], TInt64, env)
    | Call(None, mi, []) when isModuleCall "JsHeap" mi && mi.Name = "captureStackFrames" ->
        return (hostBuiltin "error_capture_stack" [], TInt64, env)
    | Call(None, mi, []) when isModuleCall "JsHeap" mi && mi.Name = "engineErrorFrames" ->
        return (hostBuiltin "engine_error_frames" [], TInt64, env)
    | Call(None, mi, [urlExpr]) when isModuleCall "JsHeap" mi && mi.Name = "setScriptUrl" ->
        let! (urlImp, _, env') = child env urlExpr
        return (hostBuiltin "script_source_url" [urlImp] |> decodeSmiExpr, TInt64, env')
    | Call(None, mi, [chainExpr; factoryExpr]) when isModuleCall "JsHeap" mi && mi.Name = "executeClassicScript" ->
        let! (chainImp, _, env') = child env chainExpr
        let! (factoryImp, _, env'') = child env' factoryExpr
        return (jsBuiltin "browser_execute_classic_script" [mkSmiExpr chainImp; factoryImp], TInt64, env'')

    | Call(None, mi, [chainExpr; factoryExpr]) when isModuleCall "JsHeap" mi && mi.Name = "executeModuleScript" ->
        let! (chainImp, _, env') = child env chainExpr
        let! (factoryImp, _, env'') = child env' factoryExpr
        return (jsBuiltin "browser_execute_module_script" [mkSmiExpr chainImp; factoryImp], TInt64, env'')

    | Call(None, mi, [chainExpr; factoryExpr]) when isModuleCall "JsHeap" mi && mi.Name = "executePageScript" ->
        let! (chainImp, _, env') = child env chainExpr
        let! (factoryImp, _, env'') = child env' factoryExpr
        return (jsBuiltin "browser_execute_page_script" [mkSmiExpr chainImp; factoryImp], TInt64, env'')

    | Call(None, mi, [valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "throwValue" ->
        let! (valueImp, _, env') = child env valueExpr
        return (HL.Throw(0, [valueImp]), TInt64, env')

    | Call(None, mi, []) when isModuleCall "JsHeap" mi && mi.Name = "globalThis" ->
        return (jsBuiltin "load_global_this" [], TInt64, env)

    | Call(None, mi, []) when isModuleCall "JsHeap" mi && mi.Name = "intrinsicArrayPrototype" ->
        return (jsBuiltin "load_array_prototype" [], TInt64, env)

    | Call(None, mi, []) when isModuleCall "JsHeap" mi && mi.Name = "intrinsicStringPrototype" ->
        return (jsBuiltin "load_string_prototype" [], TInt64, env)

    | Call(None, mi, []) when isModuleCall "JsHeap" mi && mi.Name = "newObject" ->
        return (jsBuiltin "obj_create_default" [intLit 0L], TInt64, env)

    | Call(None, mi, [prototypeExpr]) when isModuleCall "JsHeap" mi && mi.Name = "newObjectWithPrototype" ->
        let! (prototypeImp, _, env') = child env prototypeExpr
        return (jsBuiltin "obj_create" [prototypeImp], TInt64, env')

    | Call(None, mi, [targetExpr; handlerExpr]) when isModuleCall "JsHeap" mi && mi.Name = "proxyCreate" ->
        let! (targetImp, _, env') = child env targetExpr
        let! (handlerImp, _, env'') = child env' handlerExpr
        return (jsBuiltin "proxy_create" [targetImp; handlerImp], TInt64, env'')

    | Call(None, mi, [objExpr]) when isModuleCall "JsHeap" mi && mi.Name = "proxyTarget" ->
        let! (objImp, _, env') = child env objExpr
        return (jsBuiltin "proxy_get_target" [objImp], TInt64, env')

    | Call(None, mi, [objExpr]) when isModuleCall "JsHeap" mi && mi.Name = "prototypeOf" ->
        let! (objImp, _, env') = child env objExpr
        return (jsBuiltin "obj_get_prototype" [objImp], TInt64, env')

    | Call(None, mi, [objExpr; prototypeExpr]) when isModuleCall "JsHeap" mi && mi.Name = "setPrototype" ->
        let! (objImp, _, env') = child env objExpr
        let! (prototypeImp, _, env'') = child env' prototypeExpr
        return (statedJsValue (jsBuiltin "js_object_set_prototype_static" [objImp; prototypeImp]), TInt64, env'')

    | Call(None, mi, [objExpr; nameExpr]) when isModuleCall "JsHeap" mi && mi.Name = "get" ->
        let! (objImp, _, env') = child env objExpr
        let! (nameImp, _, env'') = child env' nameExpr
        return (jsBuiltin "obj_get_by_name" [objImp; nameImp], TInt64, env'')

    | Call(None, mi, [objExpr; nameExpr]) when isModuleCall "JsHeap" mi && mi.Name = "getInvokingAccessors" ->
        let! (objImp, _, env') = child env objExpr
        let! (nameImp, _, env'') = child env' nameExpr
        return (jsBuiltin "baseline_named_get" [objImp; nameImp], TInt64, env'')

    | Call(None, mi, [objExpr; keyExpr]) when isModuleCall "JsHeap" mi && mi.Name = "getByValue" ->
        let! (objImp, _, env') = child env objExpr
        let! (keyImp, _, env'') = child env' keyExpr
        return (jsBuiltin "obj_get_by_val" [objImp; keyImp], TInt64, env'')

    | Call(None, mi, [objExpr; keyExpr]) when isModuleCall "JsHeap" mi && mi.Name = "getByStringInvokingAccessors" ->
        let! (objImp, _, env') = child env objExpr
        let! (keyImp, _, env'') = child env' keyExpr
        return (jsBuiltin "baseline_indexed_get" [objImp; keyImp], TInt64, env'')

    | Call(None, mi, [prototypeExpr; receiverExpr; keyExpr]) when isModuleCall "JsHeap" mi && mi.Name = "getFromPrototypeByString" ->
        let! (prototypeImp, _, env') = child env prototypeExpr
        let! (receiverImp, _, env'') = child env' receiverExpr
        let! (keyImp, _, env''') = child env'' keyExpr
        let result =
            bindExpr "__prototype_value" (statedJsValue (jsBuiltin "objGetProtoByName" [prototypeImp; receiverImp; keyImp])) (fun value ->
                HL.IfRawBool(
                    HL.Op(ICmp(W64, Eq), [value; intLit 7L]),
                    statedJsValue (jsBuiltin "invoke_accessor_getter" [value]),
                    value))
        return (result, TInt64, env''')

    | Call(None, mi, [objExpr; keyExpr]) when isModuleCall "JsHeap" mi && mi.Name = "hasByValue" ->
        let! (objImp, _, env') = child env objExpr
        let! (keyImp, _, env'') = child env' keyExpr
        return (statedJsValue (jsBuiltin "js_in" [keyImp; objImp]), TInt64, env'')

    | Call(None, mi, [objExpr; keyExpr]) when isModuleCall "JsHeap" mi && mi.Name = "getOwnPropertyDescriptor" ->
        let! (objImp, _, env') = child env objExpr
        let! (keyImp, _, env'') = child env' keyExpr
        return (jsBuiltin "js_object_get_own_property_descriptor" [HL.Lit HL.LUndefined; objImp; keyImp], TInt64, env'')

    | Call(None, mi, [objExpr; nameExpr; valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "set" ->
        let! (objImp, _, env') = child env objExpr
        let! (nameImp, _, env'') = child env' nameExpr
        let! (valueImp, _, env''') = child env'' valueExpr
        let body objRef =
            bindExpr "__js_set_value" valueImp (fun valueRef ->
                bindExpr "__js_set_name" nameImp (fun nameRef ->
                    setPropertyExpr objRef nameRef valueRef))
        return (bindExpr "__js_set_obj" objImp body, TInt64, env''')

    | Call(None, mi, [objExpr; keyExpr; valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "setByValue" ->
        let! (objImp, _, env') = child env objExpr
        let! (keyImp, _, env'') = child env' keyExpr
        let! (valueImp, _, env''') = child env'' valueExpr
        return (setPropertyExpr objImp keyImp valueImp, TInt64, env''')

    | Call(None, mi, [objExpr; slotExpr]) when isModuleCall "JsHeap" mi && mi.Name = "hiddenGet" ->
        let! (objImp, _, env') = child env objExpr
        let! (slotImp, _, env'') = child env' slotExpr
        let cacheIndex = allocHiddenSlotICIndex()
        if cacheIndex < int64 (Js.QuoteLang.TypedPtr.HiddenSlotICLayout.EntryCapacity - Js.QuoteLang.TypedPtr.HiddenSlotICLayout.PrivateFieldEntries) then
            return (sharedAbiBuiltin "hidden_slot_get_ic" [objImp; slotImp; intLit cacheIndex], TInt64, env'')
        else
            return (sharedAbiBuiltin "hidden_slot_get" [objImp; slotImp], TInt64, env'')

    | Call(None, mi, [objExpr; slotExpr; valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "hiddenSet" ->
        let! (objImp, _, env') = child env objExpr
        let! (slotImp, _, env'') = child env' slotExpr
        let! (valueImp, _, env''') = child env'' valueExpr
        return (statedJsValue (sharedAbiBuiltin "hidden_slot_set" [objImp; slotImp; valueImp]), TInt64, env''')

    | Call(None, mi, [objExpr; nameExpr]) when isModuleCall "JsHeap" mi && mi.Name = "internalGet" ->
        let! (objImp, _, env') = child env objExpr
        let! (nameImp, _, env'') = child env' nameExpr
        return (jsBuiltin "internal_prop_get" [objImp; nameImp], TInt64, env'')

    | Call(None, mi, [objExpr; nameExpr; valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "internalSet" ->
        let! (objImp, _, env') = child env objExpr
        let! (nameImp, _, env'') = child env' nameExpr
        let! (valueImp, _, env''') = child env'' valueExpr
        return (jsBuiltin "internal_prop_set" [objImp; nameImp; valueImp], TInt64, env''')

    | Call(None, mi, [objExpr; keyExpr]) when isModuleCall "JsHeap" mi && mi.Name = "internalGetByValue" ->
        let! (objImp, _, env') = child env objExpr
        let! (keyImp, _, env'') = child env' keyExpr
        return (jsBuiltin "internal_prop_get" [objImp; keyImp], TInt64, env'')

    | Call(None, mi, [objExpr; keyExpr; valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "internalSetByValue" ->
        let! (objImp, _, env') = child env objExpr
        let! (keyImp, _, env'') = child env' keyExpr
        let! (valueImp, _, env''') = child env'' valueExpr
        return (jsBuiltin "internal_prop_set" [objImp; keyImp; valueImp], TInt64, env''')

    | Call(None, mi, [objExpr; nameExpr; valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "defineOwnData" ->
        let! (objImp, _, env') = child env objExpr
        let! (nameImp, _, env'') = child env' nameExpr
        let! (valueImp, _, env''') = child env'' valueExpr
        let body objRef =
            bindExpr "__js_define_own_value" valueImp (fun valueRef ->
                bindExpr "__js_define_own_name" nameImp (fun nameRef ->
                    defineDataPropertyExpr objRef nameRef valueRef))
        return (bindExpr "__js_define_own_obj" objImp body, TInt64, env''')

    | Call(None, mi, [objExpr; keyExpr; valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "defineOwnDataByValue" ->
        let! (objImp, _, env') = child env objExpr
        let! (keyImp, _, env'') = child env' keyExpr
        let! (valueImp, _, env''') = child env'' valueExpr
        let body objRef =
            bindExpr "__js_define_own_value" valueImp (fun valueRef ->
                bindExpr "__js_define_own_key" keyImp (fun keyRef ->
                    defineDataPropertyExpr objRef keyRef valueRef))
        return (bindExpr "__js_define_own_obj" objImp body, TInt64, env''')

    | Call(None, mi, [objExpr; nameExpr]) when isModuleCall "JsHeap" mi && mi.Name = "deleteOwn" ->
        let! (objImp, _, env') = child env objExpr
        let! (nameImp, _, env'') = child env' nameExpr
        let body objRef =
            bindExpr "__js_delete_own_name" nameImp (fun nameRef ->
                HL.Seq(
                    statedJsValue (jsBuiltin "obj_set_prop_flags" [objRef; nameRef; intLit 7L]),
                    jsBuiltin "objSetNamedObjectPropExisting" [objRef; nameRef; intLit 7L]))
        return (bindExpr "__js_delete_own_obj" objImp body, TInt64, env'')

    | Call(None, mi, [objExpr; keyExpr; descriptorExpr]) when isModuleCall "JsHeap" mi && mi.Name = "defineProperty" ->
        let! (objImp, _, env') = child env objExpr
        let! (keyImp, _, env'') = child env' keyExpr
        let! (descriptorImp, _, env''') = child env'' descriptorExpr
        return (statedJsValue (jsBuiltin "js_object_define_property" [HL.Lit HL.LUndefined; objImp; keyImp; descriptorImp]), TInt64, env''')

    | Call(None, mi, [objExpr; keyExpr; setterExpr]) when isModuleCall "JsHeap" mi && mi.Name = "setAccessorSetter" ->
        let! (objImp, _, env') = child env objExpr
        let! (keyImp, _, env'') = child env' keyExpr
        let! (setterImp, _, env''') = child env'' setterExpr
        return (statedJsValue (jsBuiltin "obj_set_accessor_setter" [objImp; keyImp; setterImp]), TInt64, env''')

    | Call(None, mi, [objExpr; keyExpr; flagsExpr]) when isModuleCall "JsHeap" mi && mi.Name = "setOwnPropertyFlagsByValue" ->
        let! (objImp, _, env') = child env objExpr
        let! (keyImp, _, env'') = child env' keyExpr
        let! (flagsImp, _, env''') = child env'' flagsExpr
        let body objRef =
            bindExpr "__js_prop_flags" flagsImp (fun flagsRef ->
                bindExpr "__js_prop_flags_key" keyImp (fun keyRef ->
                    statedJsValue (jsBuiltin "obj_set_prop_flags" [objRef; keyRef; mkSmiExpr flagsRef])))
        return (bindExpr "__js_prop_flags_obj" objImp body, TInt64, env''')

    | Call(None, mi, [objExpr; keyExpr; valueExpr; flagsExpr]) when isModuleCall "JsHeap" mi && mi.Name = "defineOwnDataWithFlags" ->
        let! (objImp, _, env1) = child env objExpr
        let! (keyImp, _, env2) = child env1 keyExpr
        let! (valueImp, _, env3) = child env2 valueExpr
        let! (flagsImp, _, env4) = child env3 flagsExpr
        let body =
            bindExpr "__js_define_flags_obj" objImp (fun objRef ->
                bindExpr "__js_define_flags_key" keyImp (fun keyRef ->
                    bindExpr "__js_define_flags_value" valueImp (fun valueRef ->
                        bindExpr "__js_define_flags_bits" flagsImp (fun flagsRef ->
                            defineDataPropertyWithFlagsExpr objRef keyRef valueRef flagsRef))))
        return (body, TInt64, env4)

    | Call(None, mi, [nameExpr; valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "setGlobal" ->
        let! (nameImp, _, env') = child env nameExpr
        let! (valueImp, _, env'') = child env' valueExpr
        let body valueRef =
            bindExpr "__js_global_name" nameImp (fun nameRef ->
                statedJsValue (jsBuiltin "global_set_by_val" [nameRef; valueRef]))
        return (bindExpr "__js_global_value" valueImp body, TInt64, env'')

    | Call(None, mi, [lengthExpr]) when isModuleCall "JsHeap" mi && mi.Name = "newArray" ->
        let! (lengthImp, _, env') = child env lengthExpr
        return (jsBuiltin "arr_alloc" [mkSmiExpr lengthImp], TInt64, env')

    | Call(None, mi, [arrayExpr; valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "arrayPush" ->
        let! (arrayImp, _, env') = child env arrayExpr
        let! (valueImp, _, env'') = child env' valueExpr
        return (jsBuiltin "method_arr_push" [arrayImp; valueImp], TInt64, env'')

    | Call(None, mi, [arrayExpr]) when isModuleCall "JsHeap" mi && mi.Name = "arrayLength" ->
        let! (arrayImp, _, env') = child env arrayExpr
        return (jsBuiltin "js_array_length_value" [arrayImp], TInt64, env')

    | Call(None, mi, [arrayExpr; indexExpr]) when isModuleCall "JsHeap" mi && mi.Name = "arrayGet" ->
        let! (arrayImp, _, env') = child env arrayExpr
        let! (indexImp, _, env'') = child env' indexExpr
        return (jsBuiltin "arr_get_index" [arrayImp; indexImp], TInt64, env'')

    | Call(None, mi, [arrayExpr; indexExpr]) when isModuleCall "JsHeap" mi && mi.Name = "arrayGetIndex" ->
        let! (arrayImp, _, env') = child env arrayExpr
        let! (indexImp, _, env'') = child env' indexExpr
        return (jsBuiltin "arr_get_index" [arrayImp; indexImp], TInt64, env'')

    | Call(None, mi, [arrayExpr; indexExpr]) when isModuleCall "JsHeap" mi && mi.Name = "arrayHasIndex" ->
        let! (arrayImp, _, env') = child env arrayExpr
        let! (indexImp, _, env'') = child env' indexExpr
        return (jsBuiltin "arr_has_index" [arrayImp; mkSmiExpr indexImp], TInt64, env'')

    // An indirect call through a fixed native cell (JsHeap.arrayIterPristineCellAddress)
    // to a no-GC builtin; the result is a raw 0/1.
    | Call(None, mi, [valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "arrayIterationPristineFast" ->
        let! (valueImp, _, env') = child env valueExpr
        return (HL.RuntimeCall(HL.Load(W64, LoadKind.stated ValueKind.RawAddr, intLit Js.QuoteLang.JsHeap.arrayIterPristineCellAddress), [valueImp]), TInt64, env')

    // The same for `array_concat_pristine` (JsHeap.arrayConcatPristineCellAddress).
    | Call(None, mi, [valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "arrayConcatPristineFast" ->
        let! (valueImp, _, env') = child env valueExpr
        return (HL.RuntimeCall(HL.Load(W64, LoadKind.stated ValueKind.RawAddr, intLit Js.QuoteLang.JsHeap.arrayConcatPristineCellAddress), [valueImp]), TInt64, env')

    // The same for `obj_assign_target_plain` / `obj_assign_source_plain`.
    | Call(None, mi, [valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "objectAssignTargetPlainFast" ->
        let! (valueImp, _, env') = child env valueExpr
        return (HL.RuntimeCall(HL.Load(W64, LoadKind.stated ValueKind.RawAddr, intLit Js.QuoteLang.JsHeap.objectAssignTargetPlainCellAddress), [valueImp]), TInt64, env')

    | Call(None, mi, [valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "objectAssignSourcePlainFast" ->
        let! (valueImp, _, env') = child env valueExpr
        return (HL.RuntimeCall(HL.Load(W64, LoadKind.stated ValueKind.RawAddr, intLit Js.QuoteLang.JsHeap.objectAssignSourcePlainCellAddress), [valueImp]), TInt64, env')

    | Call(None, mi, [targetExpr; sourceExpr]) when isModuleCall "JsHeap" mi && mi.Name = "objectAssignNative" ->
        let! (targetImp, _, envA) = child env targetExpr
        let! (sourceImp, _, envB) = child envA sourceExpr
        return (jsBuiltin "js_object_assign" [targetImp; sourceImp], TInt64, envB)

    // An indirect call through a fixed native cell (after JsHeap.fnMetaCellAddress) to `fn_meta_set`.
    | Call(None, mi, [tripleExpr]) when isModuleCall "JsHeap" mi && mi.Name = "functionMetaSet" ->
        let! (tripleImp, _, envA) = child env tripleExpr
        return (HL.RuntimeCall(HL.Load(W64, LoadKind.stated ValueKind.RawAddr, intLit (Js.QuoteLang.JsHeap.fnMetaCellAddress + 8L)), [tripleImp]), TInt64, envA)

    | Call(None, mi, [arrayExpr; indexExpr]) when isModuleCall "JsHeap" mi && mi.Name = "arraySetHole" ->
        let! (arrayImp, _, env') = child env arrayExpr
        let! (indexImp, _, env'') = child env' indexExpr
        return (statedJsValue (jsBuiltin "arr_set" [arrayImp; mkSmiExpr indexImp; HL.Lit(HL.LInt 7L)]), TInt64, env'')

    | Call(None, mi, [arrayExpr; indexExpr; valueExpr]) when isModuleCall "JsHeap" mi && mi.Name = "arraySet" ->
        let! (arrayImp, _, env') = child env arrayExpr
        let! (indexImp, _, env'') = child env' indexExpr
        let! (valueImp, _, env''') = child env'' valueExpr
        return (statedJsValue (jsBuiltin "arr_set" [arrayImp; mkSmiExpr indexImp; valueImp]), TInt64, env''')

    | Call(None, mi, [objExpr]) when isModuleCall "JsHeap" mi && mi.Name = "ownEnumerableStringKeys" ->
        let! (objImp, _, env') = child env objExpr
        return (jsBuiltin "obj_keys_enum" [objImp], TInt64, env')

    | Call(None, mi, [objExpr]) when isModuleCall "JsHeap" mi && mi.Name = "ownStringKeys" ->
        let! (objImp, _, env') = child env objExpr
        return (jsBuiltin "obj_keys" [objImp], TInt64, env')

    | Call(None, mi, [objExpr]) when isModuleCall "JsHeap" mi && mi.Name = "ownSymbolKeyStrings" ->
        let! (objImp, _, env') = child env objExpr
        return (jsBuiltin "obj_symbol_keys" [objImp], TInt64, env')

    | Call(None, mi, [objExpr; keyExpr]) when isModuleCall "JsHeap" mi && mi.Name = "getOwnValueByKey" ->
        let! (objImp, _, env') = child env objExpr
        let! (keyImp, _, env'') = child env' keyExpr
        return (jsBuiltin "js_object_own_value_by_key" [objImp; keyImp], TInt64, env'')

    // ========================================================================
    // JsArgs module: opaque current JS-call argument list
    // ========================================================================

    | Call(None, mi, []) when isModuleCall "JsArgs" mi && mi.Name = "current" ->
        return (intLit 0L, TJsArgs, env)

    | Call(None, mi, [_argsExpr]) when isModuleCall "JsArgs" mi && mi.Name = "count" ->
        return (jsBuiltin "js_arg_count" [], TInt64, env)

    | Call(None, mi, [_argsExpr; indexExpr]) when isModuleCall "JsArgs" mi && mi.Name = "at" ->
        let! (indexImp, _, env') = child env indexExpr
        let argcId = freshIdent "__js_args_count"
        let argsBaseId = freshIdent "__js_args_base"
        let indexId = freshIdent "__js_args_index"
        let inRange =
            HL.Op(
                IAnd W64,
                [
                    HL.Op(ICmp(W64, Ge), [HL.Var indexId; intLit 0L])
                    HL.Op(ICmp(W64, Lt), [HL.Var indexId; HL.Var argcId])
                ])
        let byteOffset = HL.Op(IMul W64, [HL.Var indexId; intLit 8L])
        let loadArg =
            HL.Let(
                [argsBaseId],
                jsBuiltin "js_args_base" [],
                // An argument is a JS value: W32, so the local it is bound to is a
                // GC root (a W64 load is raw bits to the backend). The slot is read
                // from the caller-pushed area each time; that area is kept current
                // by the argument-area root frame the backend pushes at every
                // safepoint of a function that uses js_args_base.
                HL.Load(W32, markerLoadKind mi, HL.Op(IAdd W64, [HL.Var argsBaseId; byteOffset])))
        return (HL.Let(
                   [argcId],
                   jsBuiltin "js_arg_count" [],
                   HL.Let([indexId], indexImp, HL.IfRawBool(inRange, loadArg, HL.Lit HL.LUndefined))),
                TInt64,
                env')

    // ========================================================================
    // HostBuffer module: primitive immutable-buffer-chain handles
    // ========================================================================

    | Call(None, mi, []) when isModuleCall "HostBuffer" mi && mi.Name = "none" ->
        return (intLit 0L, TInt64, env)

    | Call(None, mi, [idExpr]) when isModuleCall "HostBuffer" mi && mi.Name = "ofInt" ->
        return! child env idExpr

    | Call(None, mi, [chainExpr]) when isModuleCall "HostBuffer" mi && mi.Name = "id" ->
        return! child env chainExpr

    | Call(None, mi, [textExpr]) when isModuleCall "HostBuffer" mi && mi.Name = "fromString" ->
        let! (textImp, _, env') = child env textExpr
        return (hostBuiltin "browser_buffer_from_string" [textImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [chainExpr]) when isModuleCall "HostBuffer" mi && mi.Name = "length" ->
        let! (chainImp, _, env') = child env chainExpr
        return (hostBuiltin "browser_buffer_length" [mkSmiExpr chainImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [chainExpr; offsetExpr]) when isModuleCall "HostBuffer" mi && mi.Name = "byteAt" ->
        let! (chainImp, _, env') = child env chainExpr
        let! (offsetImp, _, env'') = child env' offsetExpr
        return (hostBuiltin "browser_buffer_u8" [mkSmiExpr chainImp; mkSmiExpr offsetImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [chainExpr]) when isModuleCall "HostBuffer" mi && mi.Name = "retain" ->
        let! (chainImp, _, env') = child env chainExpr
        return (hostBuiltin "browser_buffer_retain" [mkSmiExpr chainImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [chainExpr; offsetExpr; lengthExpr]) when isModuleCall "HostBuffer" mi && mi.Name = "slice" ->
        let! (chainImp, _, env') = child env chainExpr
        let! (offsetImp, _, env'') = child env' offsetExpr
        let! (lengthImp, _, env''') = child env'' lengthExpr
        return (hostBuiltin "browser_buffer_slice" [mkSmiExpr chainImp; mkSmiExpr offsetImp; mkSmiExpr lengthImp] |> decodeSmiExpr, TInt64, env''')

    | Call(None, mi, [leftExpr; rightExpr]) when isModuleCall "HostBuffer" mi && mi.Name = "append" ->
        let! (leftImp, _, env') = child env leftExpr
        let! (rightImp, _, env'') = child env' rightExpr
        return (hostBuiltin "browser_buffer_append" [mkSmiExpr leftImp; mkSmiExpr rightImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [chainExpr]) when isModuleCall "HostBuffer" mi && mi.Name = "release" ->
        let! (chainImp, _, env') = child env chainExpr
        return (hostBuiltin "browser_buffer_release" [mkSmiExpr chainImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, []) when isModuleCall "HostBuffer" mi && mi.Name = "beginBuilder" ->
        return (hostBuiltin "browser_buffer_builder_begin" [] |> decodeSmiExpr, TInt64, env)

    | Call(None, mi, [builderExpr; codeUnitExpr]) when isModuleCall "HostBuffer" mi && mi.Name = "writeBuilderCodeUnit" ->
        let! (builderImp, _, env') = child env builderExpr
        let! (codeUnitImp, _, env'') = child env' codeUnitExpr
        return (hostBuiltin "browser_buffer_builder_code_unit" [mkSmiExpr builderImp; mkSmiExpr codeUnitImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [builderExpr; valueExpr]) when isModuleCall "HostBuffer" mi && mi.Name = "writeBuilderByte" ->
        let! (builderImp, _, env') = child env builderExpr
        let! (valueImp, _, env'') = child env' valueExpr
        return (hostBuiltin "browser_buffer_builder_byte" [mkSmiExpr builderImp; mkSmiExpr valueImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [builderExpr]) when isModuleCall "HostBuffer" mi && mi.Name = "commitBuilder" ->
        let! (builderImp, _, env') = child env builderExpr
        return (hostBuiltin "browser_buffer_builder_commit" [mkSmiExpr builderImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [builderExpr]) when isModuleCall "HostBuffer" mi && mi.Name = "abortBuilder" ->
        let! (builderImp, _, env') = child env builderExpr
        return (hostBuiltin "browser_buffer_builder_abort" [mkSmiExpr builderImp] |> decodeSmiExpr, TInt64, env')

    // ========================================================================
    // HostFetch module: abstract HTTP message emission handles
    // ========================================================================

    | Call(None, mi, [idExpr]) when isModuleCall "HostFetch" mi && mi.Name = "requestId" ->
        return! child env idExpr

    | Call(None, mi, [requestExpr]) when isModuleCall "HostFetch" mi && mi.Name = "id" ->
        return! child env requestExpr

    | Call(None, mi, [requestExpr; chainExpr]) when isModuleCall "HostFetch" mi && mi.Name = "sendMessageChain" ->
        let! (requestImp, _, env') = child env requestExpr
        let! (chainImp, _, env'') = child env' chainExpr
        return (hostBuiltin "browser_fetch_message_chain" [mkSmiExpr requestImp; mkSmiExpr chainImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [chainExpr]) when isModuleCall "HostFetch" mi && mi.Name = "retainBodyChain" ->
        let! (chainImp, _, env') = child env chainExpr
        return (hostBuiltin "browser_fetch_body_retain" [mkSmiExpr chainImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [chainExpr]) when isModuleCall "HostFetch" mi && mi.Name = "releaseBodyChain" ->
        let! (chainImp, _, env') = child env chainExpr
        return (hostBuiltin "browser_fetch_body_release" [mkSmiExpr chainImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, []) when isModuleCall "HostFetch" mi && mi.Name = "responseFactory" ->
        return (hostBuiltin "browser_fetch_response_factory_get" [], TInt64, env)

    | Call(None, mi, [factoryExpr]) when isModuleCall "HostFetch" mi && mi.Name = "setResponseFactory" ->
        let! (factoryImp, _, env') = child env factoryExpr
        return (hostBuiltin "browser_fetch_response_factory_set" [factoryImp], TInt64, env')

    | Call(None, mi, []) when isModuleCall "HostFetch" mi && mi.Name = "completeHandler" ->
        return (hostBuiltin "browser_fetch_complete_get" [], TInt64, env)

    | Call(None, mi, [handlerExpr]) when isModuleCall "HostFetch" mi && mi.Name = "setCompleteHandler" ->
        let! (handlerImp, _, env') = child env handlerExpr
        return (hostBuiltin "browser_fetch_complete_set" [handlerImp], TInt64, env')

    // ========================================================================
    // HostWebSocket module: primitive WebSocket IPC handles
    // ========================================================================

    | Call(None, mi, [idExpr]) when isModuleCall "HostWebSocket" mi && mi.Name = "socketId" ->
        return! child env idExpr

    | Call(None, mi, [socketExpr]) when isModuleCall "HostWebSocket" mi && mi.Name = "id" ->
        return! child env socketExpr

    | Call(None, mi, [socketExpr; urlChainExpr; protocolsChainExpr]) when isModuleCall "HostWebSocket" mi && mi.Name = "connectChains" ->
        let! (socketImp, _, env') = child env socketExpr
        let! (urlChainImp, _, env'') = child env' urlChainExpr
        let! (protocolsChainImp, _, env''') = child env'' protocolsChainExpr
        return (hostBuiltin "browser_ws_connect_chains" [mkSmiExpr socketImp; mkSmiExpr urlChainImp; mkSmiExpr protocolsChainImp] |> decodeSmiExpr, TInt64, env''')

    | Call(None, mi, [socketExpr; opcodeExpr; chainExpr]) when isModuleCall "HostWebSocket" mi && mi.Name = "sendChain" ->
        let! (socketImp, _, env') = child env socketExpr
        let! (opcodeImp, _, env'') = child env' opcodeExpr
        let! (chainImp, _, env''') = child env'' chainExpr
        return (hostBuiltin "browser_ws_send_chain" [mkSmiExpr socketImp; mkSmiExpr opcodeImp; mkSmiExpr chainImp] |> decodeSmiExpr, TInt64, env''')

    | Call(None, mi, [socketExpr; codeExpr]) when isModuleCall "HostWebSocket" mi && mi.Name = "close" ->
        let! (socketImp, _, env') = child env socketExpr
        let! (codeImp, _, env'') = child env' codeExpr
        return (hostBuiltin "browser_ws_close" [mkSmiExpr socketImp; mkSmiExpr codeImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, []) when isModuleCall "HostWebSocket" mi && mi.Name = "dispatchHandler" ->
        return (hostBuiltin "browser_ws_dispatch_get" [], TInt64, env)

    | Call(None, mi, [handlerExpr]) when isModuleCall "HostWebSocket" mi && mi.Name = "setDispatchHandler" ->
        let! (handlerImp, _, env') = child env handlerExpr
        return (hostBuiltin "browser_ws_dispatch_set" [handlerImp], TInt64, env')

    // ========================================================================
    // HostWebRtc module: primitive WebRTC IPC handles
    // ========================================================================

    | Call(None, mi, [idExpr]) when isModuleCall "HostWebRtc" mi && mi.Name = "pcId" ->
        return! child env idExpr

    | Call(None, mi, [pcExpr]) when isModuleCall "HostWebRtc" mi && mi.Name = "id" ->
        return! child env pcExpr

    | Call(None, mi, [iceServersExpr]) when isModuleCall "HostWebRtc" mi && mi.Name = "createPeerConnection" ->
        let! (chainImp, _, env') = child env iceServersExpr
        return (hostBuiltin "browser_rtc_create_peer_connection" [mkSmiExpr chainImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [pcExpr]) when isModuleCall "HostWebRtc" mi && mi.Name = "createOffer" ->
        let! (pcImp, _, env') = child env pcExpr
        return (hostBuiltin "browser_rtc_create_offer" [mkSmiExpr pcImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [pcExpr]) when isModuleCall "HostWebRtc" mi && mi.Name = "createAnswer" ->
        let! (pcImp, _, env') = child env pcExpr
        return (hostBuiltin "browser_rtc_create_answer" [mkSmiExpr pcImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [pcExpr; typeExpr; sdpExpr]) when isModuleCall "HostWebRtc" mi && mi.Name = "setLocalDescription" ->
        let! (pcImp, _, env') = child env pcExpr
        let! (typeImp, _, env'') = child env' typeExpr
        let! (sdpImp, _, env''') = child env'' sdpExpr
        return (hostBuiltin "browser_rtc_set_local_desc" [mkSmiExpr pcImp; mkSmiExpr typeImp; mkSmiExpr sdpImp] |> decodeSmiExpr, TInt64, env''')

    | Call(None, mi, [pcExpr; typeExpr; sdpExpr]) when isModuleCall "HostWebRtc" mi && mi.Name = "setRemoteDescription" ->
        let! (pcImp, _, env') = child env pcExpr
        let! (typeImp, _, env'') = child env' typeExpr
        let! (sdpImp, _, env''') = child env'' sdpExpr
        return (hostBuiltin "browser_rtc_set_remote_desc" [mkSmiExpr pcImp; mkSmiExpr typeImp; mkSmiExpr sdpImp] |> decodeSmiExpr, TInt64, env''')

    | Call(None, mi, [pcExpr; candidateExpr; sdpMidExpr]) when isModuleCall "HostWebRtc" mi && mi.Name = "addIceCandidate" ->
        let! (pcImp, _, env') = child env pcExpr
        let! (candImp, _, env'') = child env' candidateExpr
        let! (midImp, _, env''') = child env'' sdpMidExpr
        return (hostBuiltin "browser_rtc_add_ice_candidate" [mkSmiExpr pcImp; mkSmiExpr candImp; mkSmiExpr midImp] |> decodeSmiExpr, TInt64, env''')

    | Call(None, mi, [pcExpr]) when isModuleCall "HostWebRtc" mi && mi.Name = "closePeerConnection" ->
        let! (pcImp, _, env') = child env pcExpr
        return (hostBuiltin "browser_rtc_close" [mkSmiExpr pcImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [pcExpr]) when isModuleCall "HostWebRtc" mi && mi.Name = "enableMedia" ->
        let! (pcImp, _, env') = child env pcExpr
        return (hostBuiltin "browser_rtc_enable_media" [mkSmiExpr pcImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [idExpr]) when isModuleCall "HostWebRtc" mi && mi.Name = "dcId" ->
        return! child env idExpr

    | Call(None, mi, [dcExpr]) when isModuleCall "HostWebRtc" mi && mi.Name = "dcIdValue" ->
        return! child env dcExpr

    | Call(None, mi, [pcExpr; labelExpr]) when isModuleCall "HostWebRtc" mi && mi.Name = "createDataChannel" ->
        let! (pcImp, _, env') = child env pcExpr
        let! (labImp, _, env'') = child env' labelExpr
        return (hostBuiltin "browser_rtc_create_dc" [mkSmiExpr pcImp; mkSmiExpr labImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [pcExpr; dcExpr; dataExpr]) when isModuleCall "HostWebRtc" mi && mi.Name = "sendDataChannel" ->
        let! (pcImp, _, env') = child env pcExpr
        let! (dcImp, _, env'') = child env' dcExpr
        let! (dataImp, _, env''') = child env'' dataExpr
        return (hostBuiltin "browser_rtc_dc_send" [mkSmiExpr pcImp; mkSmiExpr dcImp; mkSmiExpr dataImp] |> decodeSmiExpr, TInt64, env''')

    | Call(None, mi, []) when isModuleCall "HostWebRtc" mi && mi.Name = "dispatchHandler" ->
        return (hostBuiltin "browser_rtc_dispatch_get" [], TInt64, env)

    | Call(None, mi, [handlerExpr]) when isModuleCall "HostWebRtc" mi && mi.Name = "setDispatchHandler" ->
        let! (handlerImp, _, env') = child env handlerExpr
        return (hostBuiltin "browser_rtc_dispatch_set" [handlerImp], TInt64, env')

    // ========================================================================
    // HostEvent module: primitive current ring-event payload reads
    // ========================================================================

    | Call(None, mi, []) when isModuleCall "HostEvent" mi && mi.Name = "currentType" ->
        return (hostBuiltin "browser_event_current_type" [] |> decodeSmiExpr, TInt64, env)

    | Call(None, mi, [offsetExpr]) when isModuleCall "HostEvent" mi && mi.Name = "i32" ->
        let! (offsetImp, _, env') = child env offsetExpr
        return (hostBuiltin "browser_event_i32" [mkSmiExpr offsetImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [offsetExpr]) when isModuleCall "HostEvent" mi && mi.Name = "u16" ->
        let! (offsetImp, _, env') = child env offsetExpr
        return (hostBuiltin "browser_event_u16" [mkSmiExpr offsetImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [offsetExpr]) when isModuleCall "HostEvent" mi && mi.Name = "u8" ->
        let! (offsetImp, _, env') = child env offsetExpr
        return (hostBuiltin "browser_event_u8" [mkSmiExpr offsetImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [offsetExpr]) when isModuleCall "HostEvent" mi && mi.Name = "f32i" ->
        let! (offsetImp, _, env') = child env offsetExpr
        return (hostBuiltin "browser_event_f32_i32" [mkSmiExpr offsetImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [valueExpr]) when isModuleCall "HostEvent" mi && mi.Name = "defaultPrevented" ->
        let! (valueImp, _, env') = child env valueExpr
        return (hostBuiltin "browser_event_default_prevented" [mkSmiExpr valueImp], TInt64, env')

    // ========================================================================
    // HostDom module: primitive DOM handles and ring-mutation operations
    // ========================================================================

    | Call(None, mi, [idExpr]) when isModuleCall "HostDom" mi && mi.Name = "nodeHandle" ->
        return! child env idExpr

    | Call(None, mi, [handleExpr]) when isModuleCall "HostDom" mi && mi.Name = "id" ->
        return! child env handleExpr

    | Call(None, mi, []) when isModuleCall "HostDom" mi && mi.Name = "nodeForHandleCallback" ->
        return (hostBuiltin "browser_dom_node_for_handle_get" [], TInt64, env)

    | Call(None, mi, [callbackExpr]) when isModuleCall "HostDom" mi && mi.Name = "setNodeForHandleCallback" ->
        let! (callbackImp, _, env') = child env callbackExpr
        return (hostBuiltin "browser_dom_node_for_handle_set" [callbackImp], TInt64, env')

    | Call(None, mi, []) when isModuleCall "HostDom" mi && mi.Name = "hostHandleOfCallback" ->
        return (hostBuiltin "browser_dom_host_handle_of_get" [], TInt64, env)

    | Call(None, mi, [callbackExpr]) when isModuleCall "HostDom" mi && mi.Name = "setHostHandleOfCallback" ->
        let! (callbackImp, _, env') = child env callbackExpr
        return (hostBuiltin "browser_dom_host_handle_of_set" [callbackImp], TInt64, env')

    | Call(None, mi, []) when isModuleCall "HostDom" mi && mi.Name = "scriptDidLoadCallback" ->
        return (hostBuiltin "browser_dom_script_did_load_get" [], TInt64, env)

    | Call(None, mi, [callbackExpr]) when isModuleCall "HostDom" mi && mi.Name = "setScriptDidLoadCallback" ->
        let! (callbackImp, _, env') = child env callbackExpr
        return (hostBuiltin "browser_dom_script_did_load_set" [callbackImp], TInt64, env')

    | Call(None, mi, []) when isModuleCall "HostDom" mi && mi.Name = "bodyHandle" ->
        return (hostBuiltin "browser_dom_body_handle" [] |> decodeSmiExpr, TInt64, env)

    | Call(None, mi, []) when isModuleCall "HostDom" mi && mi.Name = "headHandle" ->
        return (hostBuiltin "browser_dom_head_handle" [] |> decodeSmiExpr, TInt64, env)

    | Call(None, mi, []) when isModuleCall "HostDom" mi && mi.Name = "documentElementHandle" ->
        return (hostBuiltin "browser_dom_document_element_handle" [] |> decodeSmiExpr, TInt64, env)

    | Call(None, mi, []) when isModuleCall "HostDom" mi && mi.Name = "currentScriptHandle" ->
        return (hostBuiltin "browser_dom_current_script_handle" [] |> decodeSmiExpr, TInt64, env)

    | Call(None, mi, []) when isModuleCall "HostDom" mi && mi.Name = "readyState" ->
        return (hostBuiltin "browser_dom_ready_state" [] |> decodeSmiExpr, TInt64, env)

    | Call(None, mi, [componentExpr]) when isModuleCall "HostDom" mi && mi.Name = "locationComponentChain" ->
        let! (componentImp, _, env') = child env componentExpr
        return (hostBuiltin "browser_dom_location_component_chain" [mkSmiExpr componentImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, []) when isModuleCall "HostDom" mi && mi.Name = "viewportWidth" ->
        return (hostBuiltin "browser_dom_viewport_width" [] |> decodeSmiExpr, TInt64, env)

    | Call(None, mi, []) when isModuleCall "HostDom" mi && mi.Name = "viewportHeight" ->
        return (hostBuiltin "browser_dom_viewport_height" [] |> decodeSmiExpr, TInt64, env)

    | Call(None, mi, [xBitsExpr; yBitsExpr]) when isModuleCall "HostDom" mi && mi.Name = "scrollTo" ->
        let! (xBitsImp, _, env') = child env xBitsExpr
        let! (yBitsImp, _, env'') = child env' yBitsExpr
        return (hostBuiltin "browser_dom_scroll_to" [xBitsImp; yBitsImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [xBitsExpr; yBitsExpr]) when isModuleCall "HostDom" mi && mi.Name = "scrollBy" ->
        let! (xBitsImp, _, env') = child env xBitsExpr
        let! (yBitsImp, _, env'') = child env' yBitsExpr
        return (hostBuiltin "browser_dom_scroll_by" [xBitsImp; yBitsImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, []) when isModuleCall "HostDom" mi && mi.Name = "takeResolvedModules" ->
        return (hostBuiltin "browser_take_resolved_modules" [] |> decodeSmiExpr, TInt64, env)

    | Call(None, mi, [modeExpr; inputChainExpr; baseChainExpr]) when isModuleCall "HostDom" mi && mi.Name = "urlParse" ->
        let! (modeImp, _, env') = child env modeExpr
        let! (inputChainImp, _, env'') = child env' inputChainExpr
        let! (baseChainImp, _, env''') = child env'' baseChainExpr
        return (hostBuiltin "browser_url_parse" [mkSmiExpr modeImp; mkSmiExpr inputChainImp; mkSmiExpr baseChainImp] |> decodeSmiExpr, TInt64, env''')

    | Call(None, mi, [queryChainExpr]) when isModuleCall "HostDom" mi && mi.Name = "matchMedia" ->
        let! (queryChainImp, _, env') = child env queryChainExpr
        return (hostBuiltin "browser_dom_match_media" [mkSmiExpr queryChainImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [modeExpr; urlChainExpr]) when isModuleCall "HostDom" mi && mi.Name = "navigate" ->
        let! (modeImp, _, env') = child env modeExpr
        let! (urlChainImp, _, env'') = child env' urlChainExpr
        return (hostBuiltin "browser_dom_navigate" [mkSmiExpr modeImp; mkSmiExpr urlChainImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [modeExpr; deltaExpr; urlChainExpr]) when isModuleCall "HostDom" mi && mi.Name = "history" ->
        let! (modeImp, _, env') = child env modeExpr
        let! (deltaImp, _, env'') = child env' deltaExpr
        let! (urlChainImp, _, env''') = child env'' urlChainExpr
        return (hostBuiltin "browser_dom_history" [mkSmiExpr modeImp; mkSmiExpr deltaImp; mkSmiExpr urlChainImp] |> decodeSmiExpr, TInt64, env''')

    // DOM command-ring native enqueue (Js.QuoteLang.DomRing). These resolve to
    // NATIVE builtins (no managed crossing), and pass/return raw int64 — the
    // builtin calling convention — so no mkSmiExpr/decodeSmiExpr wrapping.
    | Call(None, mi, [opExpr; chainExpr]) when isModuleCall "DomRing" mi && mi.Name = "create" ->
        let! (opImp, _, env') = child env opExpr
        let! (chainImp, _, env'') = child env' chainExpr
        return (hostBuiltin "dom_ring_create" [opImp; chainImp], TInt64, env'')

    | Call(None, mi, [opExpr; aExpr]) when isModuleCall "DomRing" mi && mi.Name = "push2" ->
        let! (opImp, _, env') = child env opExpr
        let! (aImp, _, env'') = child env' aExpr
        return (hostBuiltin "dom_ring_push2" [opImp; aImp], TInt64, env'')

    | Call(None, mi, [opExpr; aExpr; bExpr]) when isModuleCall "DomRing" mi && mi.Name = "push3" ->
        let! (opImp, _, env') = child env opExpr
        let! (aImp, _, env'') = child env' aExpr
        let! (bImp, _, env''') = child env'' bExpr
        return (hostBuiltin "dom_ring_push3" [opImp; aImp; bImp], TInt64, env''')

    | Call(None, mi, [opExpr; aExpr; bExpr; cExpr]) when isModuleCall "DomRing" mi && mi.Name = "push4" ->
        let! (opImp, _, env') = child env opExpr
        let! (aImp, _, env'') = child env' aExpr
        let! (bImp, _, env''') = child env'' bExpr
        let! (cImp, _, env'''') = child env''' cExpr
        return (hostBuiltin "dom_ring_push4" [opImp; aImp; bImp; cImp], TInt64, env'''')

    | Call(None, mi, [slotExpr]) when isModuleCall "DomRing" mi && mi.Name = "read" ->
        let! (slotImp, _, env') = child env slotExpr
        return (hostBuiltin "dom_ring_read" [slotImp], TInt64, env')

    // Thin-DOM weak wrapper cache: NATIVE builtins (no crossing). weakGet returns
    // the wrapper's Value bits (or undefined bits on miss) — Value and int64 are
    // unified at this level, the marker's F# type is shell-side only.
    | Call(None, mi, [idExpr]) when isModuleCall "DomRing" mi && mi.Name = "weakGet" ->
        let! (idImp, _, env') = child env idExpr
        return (hostBuiltin "dom_weak_get" [idImp], TInt64, env')

    | Call(None, mi, [idExpr; wrapperExpr]) when isModuleCall "DomRing" mi && mi.Name = "weakSet" ->
        let! (idImp, _, env') = child env idExpr
        let! (wrapperImp, _, env'') = child env' wrapperExpr
        return (hostBuiltin "dom_weak_set" [idImp; wrapperImp], TInt64, env'')

    // Thin-DOM sync reads: managed I64 primitives (the handler flushes the ring
    // first). Raw int64 args/results — no Smi wrapping.
    | Call(None, mi, [chainExpr]) when isModuleCall "DomRing" mi && mi.Name = "getElementById" ->
        let! (chainImp, _, env') = child env chainExpr
        return (hostBuiltin "dom_thin_get_element_by_id" [chainImp], TInt64, env')

    | Call(None, mi, [chainExpr]) when isModuleCall "DomRing" mi && mi.Name = "querySelector" ->
        let! (chainImp, _, env') = child env chainExpr
        return (hostBuiltin "dom_thin_query_selector" [chainImp], TInt64, env')

    | Call(None, mi, [nodeExpr; chainExpr]) when isModuleCall "DomRing" mi && mi.Name = "getAttribute" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (chainImp, _, env'') = child env' chainExpr
        return (hostBuiltin "dom_thin_get_attribute" [nodeImp; chainImp], TInt64, env'')

    | Call(None, mi, [nodeExpr]) when isModuleCall "DomRing" mi && mi.Name = "textContent" ->
        let! (nodeImp, _, env') = child env nodeExpr
        return (hostBuiltin "dom_thin_text_content" [nodeImp], TInt64, env')

    | Call(None, mi, [nodeExpr]) when isModuleCall "DomRing" mi && mi.Name = "parent" ->
        let! (nodeImp, _, env') = child env nodeExpr
        return (hostBuiltin "dom_thin_parent" [nodeImp], TInt64, env')

    | Call(None, mi, [nodeExpr]) when isModuleCall "DomRing" mi && mi.Name = "childCount" ->
        let! (nodeImp, _, env') = child env nodeExpr
        return (hostBuiltin "dom_thin_child_count" [nodeImp], TInt64, env')

    | Call(None, mi, [nodeExpr; indexExpr]) when isModuleCall "DomRing" mi && mi.Name = "childAt" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (indexImp, _, env'') = child env' indexExpr
        return (hostBuiltin "dom_thin_child_at" [nodeImp; indexImp], TInt64, env'')

    | Call(None, mi, [handleExpr]) when isModuleCall "DomRing" mi && mi.Name = "handleToId" ->
        let! (handleImp, _, env') = child env handleExpr
        return (hostBuiltin "dom_thin_handle_to_id" [handleImp], TInt64, env')

    | Call(None, mi, [nodeExpr; chainExpr]) when isModuleCall "DomRing" mi && mi.Name = "queryScoped" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (chainImp, _, env'') = child env' chainExpr
        return (hostBuiltin "dom_thin_query_scoped" [nodeImp; chainImp], TInt64, env'')

    | Call(None, mi, [nodeExpr; chainExpr]) when isModuleCall "DomRing" mi && mi.Name = "matches" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (chainImp, _, env'') = child env' chainExpr
        return (hostBuiltin "dom_thin_matches" [nodeImp; chainImp], TInt64, env'')

    | Call(None, mi, [nodeExpr; modeExpr; chainExpr]) when isModuleCall "DomRing" mi && mi.Name = "queryAllCount" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (modeImp, _, env'') = child env' modeExpr
        let! (chainImp, _, env''') = child env'' chainExpr
        return (hostBuiltin "dom_thin_query_all_count" [nodeImp; modeImp; chainImp], TInt64, env''')

    | Call(None, mi, [indexExpr]) when isModuleCall "DomRing" mi && mi.Name = "queryAllNth" ->
        let! (indexImp, _, env') = child env indexExpr
        return (hostBuiltin "dom_thin_query_all_nth" [indexImp], TInt64, env')

    | Call(None, mi, [nodeExpr]) when isModuleCall "DomRing" mi && mi.Name = "formValueGet" ->
        let! (nodeImp, _, env') = child env nodeExpr
        return (hostBuiltin "dom_thin_form_value_get" [nodeImp], TInt64, env')

    | Call(None, mi, [nodeExpr; chainExpr]) when isModuleCall "DomRing" mi && mi.Name = "formValueSet" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (chainImp, _, env'') = child env' chainExpr
        return (hostBuiltin "dom_thin_form_value_set" [nodeImp; chainImp], TInt64, env'')

    | Call(None, mi, [nodeExpr]) when isModuleCall "DomRing" mi && mi.Name = "innerHtmlGet" ->
        let! (nodeImp, _, env') = child env nodeExpr
        return (hostBuiltin "dom_thin_inner_html_get" [nodeImp], TInt64, env')

    | Call(None, mi, [nodeExpr; chainExpr]) when isModuleCall "DomRing" mi && mi.Name = "innerHtmlSet" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (chainImp, _, env'') = child env' chainExpr
        return (hostBuiltin "dom_thin_inner_html_set" [nodeImp; chainImp], TInt64, env'')

    | Call(None, mi, [nodeExpr; chainExpr]) when isModuleCall "DomRing" mi && mi.Name = "hasClass" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (chainImp, _, env'') = child env' chainExpr
        return (hostBuiltin "dom_thin_has_class" [nodeImp; chainImp], TInt64, env'')

    | Call(None, mi, [nodeExpr; chainExpr]) when isModuleCall "DomRing" mi && mi.Name = "toggleClass" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (chainImp, _, env'') = child env' chainExpr
        return (hostBuiltin "dom_thin_toggle_class" [nodeImp; chainImp], TInt64, env'')

    | Call(None, mi, [nodeExpr; chainExpr]) when isModuleCall "DomRing" mi && mi.Name = "styleGet" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (chainImp, _, env'') = child env' chainExpr
        return (hostBuiltin "dom_thin_style_get" [nodeImp; chainImp], TInt64, env'')

    | Call(None, mi, [nodeExpr]) when isModuleCall "DomRing" mi && mi.Name = "nodeKind" ->
        let! (nodeImp, _, env') = child env nodeExpr
        return (hostBuiltin "dom_thin_node_kind" [nodeImp], TInt64, env')

    | Call(None, mi, [nodeExpr]) when isModuleCall "DomRing" mi && mi.Name = "tagName" ->
        let! (nodeImp, _, env') = child env nodeExpr
        return (hostBuiltin "dom_thin_tag_name" [nodeImp], TInt64, env')

    | Call(None, mi, [nodeExpr]) when isModuleCall "DomRing" mi && mi.Name = "nextSibling" ->
        let! (nodeImp, _, env') = child env nodeExpr
        return (hostBuiltin "dom_thin_next_sibling" [nodeImp], TInt64, env')

    | Call(None, mi, [nodeExpr]) when isModuleCall "DomRing" mi && mi.Name = "prevSibling" ->
        let! (nodeImp, _, env') = child env nodeExpr
        return (hostBuiltin "dom_thin_prev_sibling" [nodeImp], TInt64, env')

    | Call(None, mi, [nodeExpr; deepExpr]) when isModuleCall "DomRing" mi && mi.Name = "cloneNode" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (deepImp, _, env'') = child env' deepExpr
        return (hostBuiltin "dom_thin_clone_node" [nodeImp; deepImp], TInt64, env'')

    | Call(None, mi, [nodeExpr]) when isModuleCall "DomRing" mi && mi.Name = "templateContent" ->
        let! (nodeImp, _, env') = child env nodeExpr
        return (hostBuiltin "dom_thin_template_content" [nodeImp], TInt64, env')

    | Call(None, mi, [nodeExpr; otherExpr]) when isModuleCall "DomRing" mi && mi.Name = "containsNode" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (otherImp, _, env'') = child env' otherExpr
        return (hostBuiltin "dom_thin_contains" [nodeImp; otherImp], TInt64, env'')

    | Call(None, mi, [nodeExpr]) when isModuleCall "DomRing" mi && mi.Name = "isConnected" ->
        let! (nodeImp, _, env') = child env nodeExpr
        return (hostBuiltin "dom_thin_is_connected" [nodeImp], TInt64, env')

    | Call(None, mi, [nodeExpr]) when isModuleCall "DomRing" mi && mi.Name = "imageState" ->
        let! (nodeImp, _, env') = child env nodeExpr
        return (hostBuiltin "dom_thin_image_state" [nodeImp], TInt64, env')

    | Call(None, mi, [nodeExpr; chainExpr]) when isModuleCall "DomRing" mi && mi.Name = "hasAttribute" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (chainImp, _, env'') = child env' chainExpr
        return (hostBuiltin "dom_thin_has_attribute" [nodeImp; chainImp], TInt64, env'')

    | Call(None, mi, [nodeExpr]) when isModuleCall "DomRing" mi && mi.Name = "idToHandle" ->
        let! (nodeImp, _, env') = child env nodeExpr
        return (hostBuiltin "dom_thin_id_to_handle" [nodeImp], TInt64, env')

    | Call(None, mi, [tagChainExpr]) when isModuleCall "HostDom" mi && mi.Name = "createElement" ->
        let! (tagChainImp, _, env') = child env tagChainExpr
        return (hostBuiltin "browser_dom_create_element" [mkSmiExpr tagChainImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [textChainExpr]) when isModuleCall "HostDom" mi && mi.Name = "createTextNode" ->
        let! (textChainImp, _, env') = child env textChainExpr
        return (hostBuiltin "browser_dom_create_text_node" [mkSmiExpr textChainImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [textChainExpr]) when isModuleCall "HostDom" mi && mi.Name = "createComment" ->
        let! (textChainImp, _, env') = child env textChainExpr
        return (hostBuiltin "browser_dom_create_comment" [mkSmiExpr textChainImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, []) when isModuleCall "HostDom" mi && mi.Name = "createDocumentFragment" ->
        return (hostBuiltin "browser_dom_create_document_fragment" [] |> decodeSmiExpr, TInt64, env)

    | Call(None, mi, [modeChainExpr]) when isModuleCall "HostDom" mi && mi.Name = "createShadowRoot" ->
        let! (modeChainImp, _, env') = child env modeChainExpr
        return (hostBuiltin "browser_dom_create_shadow_root" [mkSmiExpr modeChainImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [idChainExpr]) when isModuleCall "HostDom" mi && mi.Name = "getElementById" ->
        let! (idChainImp, _, env') = child env idChainExpr
        return (hostBuiltin "browser_dom_get_element_by_id" [mkSmiExpr idChainImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [rootExpr; selectorChainExpr]) when isModuleCall "HostDom" mi && mi.Name = "querySelector" ->
        let! (rootImp, _, env') = child env rootExpr
        let! (selectorChainImp, _, env'') = child env' selectorChainExpr
        return (hostBuiltin "browser_dom_query_selector" [mkSmiExpr rootImp; mkSmiExpr selectorChainImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [rootExpr; selectorChainExpr]) when isModuleCall "HostDom" mi && mi.Name = "querySelectorAllCount" ->
        let! (rootImp, _, env') = child env rootExpr
        let! (selectorChainImp, _, env'') = child env' selectorChainExpr
        return (hostBuiltin "browser_dom_query_selector_all_count" [mkSmiExpr rootImp; mkSmiExpr selectorChainImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [rootExpr; selectorChainExpr; indexExpr]) when isModuleCall "HostDom" mi && mi.Name = "querySelectorAllNth" ->
        let! (rootImp, _, env') = child env rootExpr
        let! (selectorChainImp, _, env'') = child env' selectorChainExpr
        let! (indexImp, _, env''') = child env'' indexExpr
        return (hostBuiltin "browser_dom_query_selector_all_nth" [mkSmiExpr rootImp; mkSmiExpr selectorChainImp; mkSmiExpr indexImp] |> decodeSmiExpr, TInt64, env''')

    | Call(None, mi, [rootExpr; classChainExpr]) when isModuleCall "HostDom" mi && mi.Name = "getElementsByClassNameCount" ->
        let! (rootImp, _, env') = child env rootExpr
        let! (classChainImp, _, env'') = child env' classChainExpr
        return (hostBuiltin "browser_dom_get_elements_by_class_name_count" [mkSmiExpr rootImp; mkSmiExpr classChainImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [rootExpr; classChainExpr; indexExpr]) when isModuleCall "HostDom" mi && mi.Name = "getElementsByClassNameNth" ->
        let! (rootImp, _, env') = child env rootExpr
        let! (classChainImp, _, env'') = child env' classChainExpr
        let! (indexImp, _, env''') = child env'' indexExpr
        return (hostBuiltin "browser_dom_get_elements_by_class_name_nth" [mkSmiExpr rootImp; mkSmiExpr classChainImp; mkSmiExpr indexImp] |> decodeSmiExpr, TInt64, env''')

    | Call(None, mi, [rootExpr; tagChainExpr]) when isModuleCall "HostDom" mi && mi.Name = "getElementsByTagNameCount" ->
        let! (rootImp, _, env') = child env rootExpr
        let! (tagChainImp, _, env'') = child env' tagChainExpr
        return (hostBuiltin "browser_dom_get_elements_by_tag_name_count" [mkSmiExpr rootImp; mkSmiExpr tagChainImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [rootExpr; tagChainExpr; indexExpr]) when isModuleCall "HostDom" mi && mi.Name = "getElementsByTagNameNth" ->
        let! (rootImp, _, env') = child env rootExpr
        let! (tagChainImp, _, env'') = child env' tagChainExpr
        let! (indexImp, _, env''') = child env'' indexExpr
        return (hostBuiltin "browser_dom_get_elements_by_tag_name_nth" [mkSmiExpr rootImp; mkSmiExpr tagChainImp; mkSmiExpr indexImp] |> decodeSmiExpr, TInt64, env''')

    | Call(None, mi, [nodeExpr]) when isModuleCall "HostDom" mi && mi.Name = "childNodesCount" ->
        let! (nodeImp, _, env') = child env nodeExpr
        return (hostBuiltin "browser_dom_child_nodes_count" [mkSmiExpr nodeImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [nodeExpr; indexExpr]) when isModuleCall "HostDom" mi && mi.Name = "childNodesNth" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (indexImp, _, env'') = child env' indexExpr
        return (hostBuiltin "browser_dom_child_nodes_nth" [mkSmiExpr nodeImp; mkSmiExpr indexImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [nodeExpr]) when isModuleCall "HostDom" mi && mi.Name = "childrenCount" ->
        let! (nodeImp, _, env') = child env nodeExpr
        return (hostBuiltin "browser_dom_children_count" [mkSmiExpr nodeImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [nodeExpr; indexExpr]) when isModuleCall "HostDom" mi && mi.Name = "childrenNth" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (indexImp, _, env'') = child env' indexExpr
        return (hostBuiltin "browser_dom_children_nth" [mkSmiExpr nodeImp; mkSmiExpr indexImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [nodeExpr]) when isModuleCall "HostDom" mi && mi.Name = "tagNameChain" ->
        let! (nodeImp, _, env') = child env nodeExpr
        return (hostBuiltin "browser_dom_tag_name_chain" [mkSmiExpr nodeImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [nodeExpr]) when isModuleCall "HostDom" mi && mi.Name = "nodeNameChain" ->
        let! (nodeImp, _, env') = child env nodeExpr
        return (hostBuiltin "browser_dom_node_name_chain" [mkSmiExpr nodeImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [nodeExpr]) when isModuleCall "HostDom" mi && mi.Name = "textContentChain" ->
        let! (nodeImp, _, env') = child env nodeExpr
        return (hostBuiltin "browser_dom_text_content_chain" [mkSmiExpr nodeImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [nodeExpr; nameChainExpr]) when isModuleCall "HostDom" mi && mi.Name = "getAttributeChain" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (nameChainImp, _, env'') = child env' nameChainExpr
        return (hostBuiltin "browser_dom_get_attribute_chain" [mkSmiExpr nodeImp; mkSmiExpr nameChainImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [nodeExpr; nameChainExpr]) when isModuleCall "HostDom" mi && mi.Name = "hasAttribute" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (nameChainImp, _, env'') = child env' nameChainExpr
        return (hostBuiltin "browser_dom_has_attribute" [mkSmiExpr nodeImp; mkSmiExpr nameChainImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [nodeExpr]) when isModuleCall "HostDom" mi && mi.Name = "attributeCount" ->
        let! (nodeImp, _, env') = child env nodeExpr
        return (hostBuiltin "browser_dom_attribute_count" [mkSmiExpr nodeImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [nodeExpr; indexExpr]) when isModuleCall "HostDom" mi && mi.Name = "attributeNameChain" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (indexImp, _, env'') = child env' indexExpr
        return (hostBuiltin "browser_dom_attribute_name_chain" [mkSmiExpr nodeImp; mkSmiExpr indexImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [nodeExpr]) when isModuleCall "HostDom" mi && mi.Name = "innerHtmlChain" ->
        let! (nodeImp, _, env') = child env nodeExpr
        return (hostBuiltin "browser_dom_inner_html_chain" [mkSmiExpr nodeImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [nodeExpr]) when isModuleCall "HostDom" mi && mi.Name = "outerHtmlChain" ->
        let! (nodeImp, _, env') = child env nodeExpr
        return (hostBuiltin "browser_dom_outer_html_chain" [mkSmiExpr nodeImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [nodeExpr; nameChainExpr]) when isModuleCall "HostDom" mi && mi.Name = "getStylePropertyChain" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (nameChainImp, _, env'') = child env' nameChainExpr
        return (hostBuiltin "browser_dom_get_style_property_chain" [mkSmiExpr nodeImp; mkSmiExpr nameChainImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [nodeExpr; nameChainExpr]) when isModuleCall "HostDom" mi && mi.Name = "getComputedStylePropertyChain" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (nameChainImp, _, env'') = child env' nameChainExpr
        return (hostBuiltin "browser_dom_get_computed_style_property_chain" [mkSmiExpr nodeImp; mkSmiExpr nameChainImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [nodeExpr; classChainExpr]) when isModuleCall "HostDom" mi && mi.Name = "hasClass" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (classChainImp, _, env'') = child env' classChainExpr
        return (hostBuiltin "browser_dom_has_class" [mkSmiExpr nodeImp; mkSmiExpr classChainImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [nodeExpr; slotExpr]) when isModuleCall "HostDom" mi && mi.Name = "addClass" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (slotImp, _, env'') = child env' slotExpr
        return (hostBuiltin "browser_dom_add_class" [mkSmiExpr nodeImp; mkSmiExpr slotImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [nodeExpr; slotExpr]) when isModuleCall "HostDom" mi && mi.Name = "removeClass" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (slotImp, _, env'') = child env' slotExpr
        return (hostBuiltin "browser_dom_remove_class" [mkSmiExpr nodeImp; mkSmiExpr slotImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [nodeExpr; slotExpr]) when isModuleCall "HostDom" mi && mi.Name = "toggleClass" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (slotImp, _, env'') = child env' slotExpr
        return (hostBuiltin "browser_dom_toggle_class" [mkSmiExpr nodeImp; mkSmiExpr slotImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [parentExpr; childExpr]) when isModuleCall "HostDom" mi && mi.Name = "appendChild" ->
        let! (parentImp, _, env') = child env parentExpr
        let! (childImp, _, env'') = child env' childExpr
        return (hostBuiltin "browser_dom_append_child" [mkSmiExpr parentImp; mkSmiExpr childImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [parentExpr; childExpr]) when isModuleCall "HostDom" mi && mi.Name = "removeChild" ->
        let! (parentImp, _, env') = child env parentExpr
        let! (childImp, _, env'') = child env' childExpr
        return (hostBuiltin "browser_dom_remove_child" [mkSmiExpr parentImp; mkSmiExpr childImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [parentExpr; newChildExpr; refChildExpr]) when isModuleCall "HostDom" mi && mi.Name = "insertBefore" ->
        let! (parentImp, _, env') = child env parentExpr
        let! (newChildImp, _, env'') = child env' newChildExpr
        let! (refChildImp, _, env''') = child env'' refChildExpr
        return (hostBuiltin "browser_dom_insert_before" [mkSmiExpr parentImp; mkSmiExpr newChildImp; mkSmiExpr refChildImp] |> decodeSmiExpr, TInt64, env''')

    | Call(None, mi, [parentExpr; newChildExpr; oldChildExpr]) when isModuleCall "HostDom" mi && mi.Name = "replaceChild" ->
        let! (parentImp, _, env') = child env parentExpr
        let! (newChildImp, _, env'') = child env' newChildExpr
        let! (oldChildImp, _, env''') = child env'' oldChildExpr
        return (hostBuiltin "browser_dom_replace_child" [mkSmiExpr parentImp; mkSmiExpr newChildImp; mkSmiExpr oldChildImp] |> decodeSmiExpr, TInt64, env''')

    | Call(None, mi, [hostExpr; shadowRootExpr]) when isModuleCall "HostDom" mi && mi.Name = "attachShadowRoot" ->
        let! (hostImp, _, env') = child env hostExpr
        let! (shadowRootImp, _, env'') = child env' shadowRootExpr
        return (hostBuiltin "browser_dom_attach_shadow_root" [mkSmiExpr hostImp; mkSmiExpr shadowRootImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [nodeExpr; deepExpr]) when isModuleCall "HostDom" mi && mi.Name = "cloneNode" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (deepImp, _, env'') = child env' deepExpr
        return (hostBuiltin "browser_dom_clone_node" [mkSmiExpr nodeImp; mkSmiExpr deepImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [parentExpr; childExpr]) when isModuleCall "HostDom" mi && mi.Name = "contains" ->
        let! (parentImp, _, env') = child env parentExpr
        let! (childImp, _, env'') = child env' childExpr
        return (hostBuiltin "browser_dom_contains" [mkSmiExpr parentImp; mkSmiExpr childImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [nodeExpr]) when isModuleCall "HostDom" mi && mi.Name = "parentNode" ->
        let! (nodeImp, _, env') = child env nodeExpr
        return (hostBuiltin "browser_dom_parent_node" [mkSmiExpr nodeImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [nodeExpr]) when isModuleCall "HostDom" mi && mi.Name = "firstChild" ->
        let! (nodeImp, _, env') = child env nodeExpr
        return (hostBuiltin "browser_dom_first_child" [mkSmiExpr nodeImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [nodeExpr]) when isModuleCall "HostDom" mi && mi.Name = "lastChild" ->
        let! (nodeImp, _, env') = child env nodeExpr
        return (hostBuiltin "browser_dom_last_child" [mkSmiExpr nodeImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [nodeExpr]) when isModuleCall "HostDom" mi && mi.Name = "nextSibling" ->
        let! (nodeImp, _, env') = child env nodeExpr
        return (hostBuiltin "browser_dom_next_sibling" [mkSmiExpr nodeImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [nodeExpr]) when isModuleCall "HostDom" mi && mi.Name = "previousSibling" ->
        let! (nodeImp, _, env') = child env nodeExpr
        return (hostBuiltin "browser_dom_previous_sibling" [mkSmiExpr nodeImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [nodeExpr]) when isModuleCall "HostDom" mi && mi.Name = "nodeType" ->
        let! (nodeImp, _, env') = child env nodeExpr
        return (hostBuiltin "browser_dom_node_type" [mkSmiExpr nodeImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [nodeExpr; selectorChainExpr]) when isModuleCall "HostDom" mi && mi.Name = "matches" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (selectorChainImp, _, env'') = child env' selectorChainExpr
        return (hostBuiltin "browser_dom_matches" [mkSmiExpr nodeImp; mkSmiExpr selectorChainImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [nodeExpr; nameChainExpr; valueChainExpr]) when isModuleCall "HostDom" mi && mi.Name = "setAttribute" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (nameChainImp, _, env'') = child env' nameChainExpr
        let! (valueChainImp, _, env''') = child env'' valueChainExpr
        return (hostBuiltin "browser_dom_set_attribute" [mkSmiExpr nodeImp; mkSmiExpr nameChainImp; mkSmiExpr valueChainImp] |> decodeSmiExpr, TInt64, env''')

    | Call(None, mi, [nodeExpr; nameChainExpr]) when isModuleCall "HostDom" mi && mi.Name = "removeAttribute" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (nameChainImp, _, env'') = child env' nameChainExpr
        return (hostBuiltin "browser_dom_remove_attribute" [mkSmiExpr nodeImp; mkSmiExpr nameChainImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [nodeExpr; textChainExpr]) when isModuleCall "HostDom" mi && mi.Name = "setTextContent" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (textChainImp, _, env'') = child env' textChainExpr
        return (hostBuiltin "browser_dom_set_text_content" [mkSmiExpr nodeImp; mkSmiExpr textChainImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [nodeExpr; htmlChainExpr]) when isModuleCall "HostDom" mi && mi.Name = "setInnerHtml" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (htmlChainImp, _, env'') = child env' htmlChainExpr
        return (hostBuiltin "browser_dom_set_inner_html" [mkSmiExpr nodeImp; mkSmiExpr htmlChainImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [nodeExpr; positionChainExpr; htmlChainExpr]) when isModuleCall "HostDom" mi && mi.Name = "insertAdjacentHtml" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (positionChainImp, _, env'') = child env' positionChainExpr
        let! (htmlChainImp, _, env''') = child env'' htmlChainExpr
        return (hostBuiltin "browser_dom_insert_adjacent_html" [mkSmiExpr nodeImp; mkSmiExpr positionChainImp; mkSmiExpr htmlChainImp] |> decodeSmiExpr, TInt64, env''')

    | Call(None, mi, [htmlChainExpr]) when isModuleCall "HostDom" mi && mi.Name = "parseHtml" ->
        let! (htmlChainImp, _, env') = child env htmlChainExpr
        return (hostBuiltin "browser_dom_parse_html" [mkSmiExpr htmlChainImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [nodeExpr; nameChainExpr; valueChainExpr]) when isModuleCall "HostDom" mi && mi.Name = "setStyle" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (nameChainImp, _, env'') = child env' nameChainExpr
        let! (valueChainImp, _, env''') = child env'' valueChainExpr
        return (hostBuiltin "browser_dom_set_style" [mkSmiExpr nodeImp; mkSmiExpr nameChainImp; mkSmiExpr valueChainImp] |> decodeSmiExpr, TInt64, env''')

    | Call(None, mi, []) when isModuleCall "HostDom" mi && mi.Name = "mediaMseCreate" ->
        return (hostBuiltin "browser_media_mse_create" [] |> decodeSmiExpr, TInt64, env)

    | Call(None, mi, [nodeExpr; mseIdExpr]) when isModuleCall "HostDom" mi && mi.Name = "mediaMseAttach" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (mseIdImp, _, env'') = child env' mseIdExpr
        return (hostBuiltin "browser_media_mse_attach" [mkSmiExpr nodeImp; mkSmiExpr mseIdImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [mseIdExpr; bytesExpr]) when isModuleCall "HostDom" mi && mi.Name = "mediaMseAppend" ->
        let! (mseIdImp, _, env') = child env mseIdExpr
        let! (bytesImp, _, env'') = child env' bytesExpr
        return (hostBuiltin "browser_media_mse_append" [mkSmiExpr mseIdImp; mkSmiExpr bytesImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [mseIdExpr]) when isModuleCall "HostDom" mi && mi.Name = "mediaMseEnd" ->
        let! (mseIdImp, _, env') = child env mseIdExpr
        return (hostBuiltin "browser_media_mse_end" [mkSmiExpr mseIdImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [nodeExpr; urlExpr]) when isModuleCall "HostDom" mi && mi.Name = "mediaLoadSrc" ->
        let! (nodeImp, _, env') = child env nodeExpr
        let! (urlImp, _, env'') = child env' urlExpr
        return (hostBuiltin "browser_media_load_src" [mkSmiExpr nodeImp; mkSmiExpr urlImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [nodeExpr]) when isModuleCall "HostDom" mi && mi.Name = "mediaPlay" ->
        let! (nodeImp, _, env') = child env nodeExpr
        return (hostBuiltin "browser_media_play" [mkSmiExpr nodeImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [nodeExpr]) when isModuleCall "HostDom" mi && mi.Name = "mediaPause" ->
        let! (nodeImp, _, env') = child env nodeExpr
        return (hostBuiltin "browser_media_pause" [mkSmiExpr nodeImp] |> decodeSmiExpr, TInt64, env')

    // ========================================================================
    // HostCanvas module: primitive canvas context handles and draw commands
    // ========================================================================

    | Call(None, mi, [idExpr]) when isModuleCall "HostCanvas" mi && mi.Name = "contextHandle" ->
        return! child env idExpr

    | Call(None, mi, [handleExpr]) when isModuleCall "HostCanvas" mi && mi.Name = "id" ->
        return! child env handleExpr

    | Call(None, mi, [nodeExpr]) when isModuleCall "HostCanvas" mi && mi.Name = "getContext2D" ->
        let! (nodeImp, _, env') = child env nodeExpr
        return (hostBuiltin "browser_canvas_get_context_2d" [nodeImp], TInt64, env')

    | Call(None, mi, [ctxExpr; indexExpr; bitsExpr]) when isModuleCall "HostCanvas" mi && mi.Name = "setArgF64" ->
        let! (ctxImp, _, env') = child env ctxExpr
        let! (indexImp, _, env'') = child env' indexExpr
        let! (bitsImp, _, env''') = child env'' bitsExpr
        return (hostBuiltin "browser_canvas_set_arg_f64" [ctxImp; indexImp; bitsImp], TInt64, env''')

    | Call(None, mi, [ctxExpr; opExpr]) when isModuleCall "HostCanvas" mi && mi.Name = "command" ->
        let! (ctxImp, _, env') = child env ctxExpr
        let! (opImp, _, env'') = child env' opExpr
        return (hostBuiltin "browser_canvas_command" [ctxImp; opImp], TInt64, env'')

    | Call(None, mi, [ctxExpr; styleExpr; textChainExpr]) when isModuleCall "HostCanvas" mi && mi.Name = "setStyleText" ->
        let! (ctxImp, _, env') = child env ctxExpr
        let! (styleImp, _, env'') = child env' styleExpr
        let! (textChainImp, _, env''') = child env'' textChainExpr
        return (hostBuiltin "browser_canvas_set_style_text" [ctxImp; styleImp; textChainImp], TInt64, env''')

    | Call(None, mi, [ctxExpr; styleExpr; bitsExpr]) when isModuleCall "HostCanvas" mi && mi.Name = "setStyleF64" ->
        let! (ctxImp, _, env') = child env ctxExpr
        let! (styleImp, _, env'') = child env' styleExpr
        let! (bitsImp, _, env''') = child env'' bitsExpr
        return (hostBuiltin "browser_canvas_set_style_f64" [ctxImp; styleImp; bitsImp], TInt64, env''')

    // ========================================================================
    // HostTimer module: primitive host time/wait operations
    // ========================================================================

    | Call(None, mi, []) when isModuleCall "HostTimer" mi && mi.Name = "nowMs" ->
        return (hostBuiltin "browser_host_now_ms" [], TInt64, env)

    | Call(None, mi, []) when isModuleCall "HostTimer" mi && mi.Name = "eventLoopBudgetMs" ->
        return (hostBuiltin "browser_host_event_loop_budget_ms" [] |> decodeSmiExpr, TInt64, env)

    | Call(None, mi, [millisecondsExpr]) when isModuleCall "HostTimer" mi && mi.Name = "waitMs" ->
        let! (millisecondsImp, _, env') = child env millisecondsExpr
        return (HL.Seq(hostBuiltin "browser_host_wait_ms" [mkSmiExpr millisecondsImp], intLit 0L), TInt64, env')

    | Call(None, mi, [countExpr; minAnyExpr; minBrowserTaskExpr]) when isModuleCall "HostTimer" mi && mi.Name = "publishTimerHints" ->
        let! (countImp, _, env') = child env countExpr
        let! (minAnyImp, _, env'') = child env' minAnyExpr
        let! (minBrowserTaskImp, _, env''') = child env'' minBrowserTaskExpr
        return (hostBuiltin "browser_host_timer_publish_hints" [countImp; minAnyImp; minBrowserTaskImp], TInt64, env''')

    | Call(None, mi, []) when isModuleCall "HostTimer" mi && mi.Name = "vmSweepAsync" ->
        return (hostBuiltin "browser_vm_sweep_async" [] |> decodeSmiExpr, TInt64, env)

    | Call(None, mi, []) when isModuleCall "HostTimer" mi && mi.Name = "vmNextEvent" ->
        return (hostBuiltin "browser_vm_next_event" [] |> decodeSmiExpr, TInt64, env)

    | Call(None, mi, []) when isModuleCall "HostTimer" mi && mi.Name = "vmFinishEvent" ->
        return (hostBuiltin "browser_vm_finish_event" [] |> decodeSmiExpr, TInt64, env)

    | Call(None, mi, []) when isModuleCall "HostTimer" mi && mi.Name = "vmYieldActive" ->
        return (hostBuiltin "browser_vm_yield_active" [] |> decodeSmiExpr, TInt64, env)

    | Call(None, mi, []) when isModuleCall "HostTimer" mi && mi.Name = "vmHasNavigation" ->
        return (hostBuiltin "browser_vm_has_navigation" [] |> decodeSmiExpr, TInt64, env)

    // Microtask links are raw tagged JS references in 64-bit context slots.
    // Read their low word as a traced JS value, and keep zero as the empty node.
    | Call(None, mi, []) when isModuleCall "HostTimer" mi && mi.Name = "microtaskEmpty" ->
        return (intLit 0L, TInt64, env)

    | Call(None, mi, []) when isModuleCall "HostTimer" mi && mi.Name = "microtaskHead" ->
        return (HL.Load(W32, markerLoadKind mi, ctxAddrExpr Js.IR.RuntimeContextLayout.MicrotaskQueueHead), TInt64, env)

    | Call(None, mi, []) when isModuleCall "HostTimer" mi && mi.Name = "microtaskTail" ->
        return (HL.Load(W32, markerLoadKind mi, ctxAddrExpr Js.IR.RuntimeContextLayout.MicrotaskQueueTail), TInt64, env)

    | Call(None, mi, [headExpr]) when isModuleCall "HostTimer" mi && mi.Name = "setMicrotaskHead" ->
        let! (headImp, _, env') = child env headExpr
        return (HL.Seq(HL.Store(W64, ctxAddrExpr Js.IR.RuntimeContextLayout.MicrotaskQueueHead, headImp), intLit 0L),
                TInt64, env')

    | Call(None, mi, [tailExpr]) when isModuleCall "HostTimer" mi && mi.Name = "setMicrotaskTail" ->
        let! (tailImp, _, env') = child env tailExpr
        return (HL.Seq(HL.Store(W64, ctxAddrExpr Js.IR.RuntimeContextLayout.MicrotaskQueueTail, tailImp), intLit 0L),
                TInt64, env')

    | Call(None, mi, []) when isModuleCall "HostTimer" mi && mi.Name = "asyncReady" ->
        return (hostBuiltin "browser_host_async_ready" [] |> decodeSmiExpr, TInt64, env)

    | Call(None, mi, []) when isModuleCall "HostTimer" mi && mi.Name = "callbackDebugEnabled" ->
        return (hostBuiltin "browser_host_timer_callback_debug_enabled" [] |> decodeSmiExpr, TInt64, env)

    | Call(None, mi, [timerIdExpr; nameChainExpr]) when isModuleCall "HostTimer" mi && mi.Name = "callbackRegisterName" ->
        let! (timerIdImp, _, env') = child env timerIdExpr
        let! (nameChainImp, _, env'') = child env' nameChainExpr
        return (hostBuiltin "browser_host_timer_callback_register_name" [mkSmiExpr timerIdImp; mkSmiExpr nameChainImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [timerIdExpr; callbackExpr]) when isModuleCall "HostTimer" mi && mi.Name = "callbackRegisterValue" ->
        let! (timerIdImp, _, env') = child env timerIdExpr
        let! (callbackImp, _, env'') = child env' callbackExpr
        return (hostBuiltin "browser_host_timer_callback_register_value" [mkSmiExpr timerIdImp; callbackImp], TInt64, env'')

    | Call(None, mi, [timerIdExpr; kindExpr]) when isModuleCall "HostTimer" mi && mi.Name = "callbackEnter" ->
        let! (timerIdImp, _, env') = child env timerIdExpr
        let! (kindImp, _, env'') = child env' kindExpr
        return (hostBuiltin "browser_host_timer_callback_enter" [mkSmiExpr timerIdImp; mkSmiExpr kindImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [timerIdExpr]) when isModuleCall "HostTimer" mi && mi.Name = "callbackLeave" ->
        let! (timerIdImp, _, env') = child env timerIdExpr
        return (hostBuiltin "browser_host_timer_callback_leave" [mkSmiExpr timerIdImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, []) when isModuleCall "HostTimer" mi && mi.Name = "microtaskCheckpoint" ->
        return (hostBuiltin "microtask_checkpoint" [], TInt64, env)

    | Call(None, mi, [callbackExpr]) when isModuleCall "HostTimer" mi && mi.Name = "enqueueMicrotask" ->
        let! (callbackImp, _, env') = child env callbackExpr
        return (hostBuiltin "microtask_enqueue" [callbackImp], TInt64, env')

    | Call(None, mi, []) when isModuleCall "HostTimer" mi && mi.Name = "runForCallback" ->
        return (hostBuiltin "browser_timer_run_for_get" [], TInt64, env)

    | Call(None, mi, [callbackExpr]) when isModuleCall "HostTimer" mi && mi.Name = "setRunForCallback" ->
        let! (callbackImp, _, env') = child env callbackExpr
        return (hostBuiltin "browser_timer_run_for_set" [callbackImp], TInt64, env')

    // ========================================================================
    // HostClock module: primitive monotonic host clock reads
    // ========================================================================

    | Call(None, mi, []) when isModuleCall "HostClock" mi && mi.Name = "nowMs" ->
        return (hostBuiltin "runtime_host_now_ms" [] |> decodeSmiExpr, TInt64, env)

    // ========================================================================
    // HostDate module: primitive wall-clock reads
    // ========================================================================

    | Call(None, mi, []) when isModuleCall "HostDate" mi && mi.Name = "nowUnixMs" ->
        return (hostBuiltin "runtime_host_date_now_ms" [], TInt64, env)

    // ========================================================================
    // HostTestReport module: primitive browser test-report callbacks
    // ========================================================================

    | Call(None, mi, [idExpr]) when isModuleCall "HostTestReport" mi && mi.Name = "beginReport" ->
        let! (idImp, _, env') = child env idExpr
        return (hostBuiltin "browser_test_report_begin" [mkSmiExpr idImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [idExpr; codeUnitExpr]) when isModuleCall "HostTestReport" mi && mi.Name = "writeCodeUnit" ->
        let! (idImp, _, env') = child env idExpr
        let! (codeUnitImp, _, env'') = child env' codeUnitExpr
        return (hostBuiltin "browser_test_report_code_unit" [mkSmiExpr idImp; mkSmiExpr codeUnitImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [idExpr; passedExpr]) when isModuleCall "HostTestReport" mi && mi.Name = "commitReport" ->
        let! (idImp, _, env') = child env idExpr
        let! (passedImp, _, env'') = child env' passedExpr
        return (hostBuiltin "browser_test_report_commit" [mkSmiExpr idImp; mkSmiExpr passedImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [idExpr]) when isModuleCall "HostTestReport" mi && mi.Name = "beginProgramResult" ->
        let! (idImp, _, env') = child env idExpr
        return (hostBuiltin "program_result_begin" [mkSmiExpr idImp] |> decodeSmiExpr, TInt64, env')

    | Call(None, mi, [idExpr; codeUnitExpr]) when isModuleCall "HostTestReport" mi && mi.Name = "writeProgramResultCodeUnit" ->
        let! (idImp, _, env') = child env idExpr
        let! (codeUnitImp, _, env'') = child env' codeUnitExpr
        return (hostBuiltin "program_result_code_unit" [mkSmiExpr idImp; mkSmiExpr codeUnitImp] |> decodeSmiExpr, TInt64, env'')

    | Call(None, mi, [idExpr; passedExpr]) when isModuleCall "HostTestReport" mi && mi.Name = "commitProgramResult" ->
        let! (idImp, _, env') = child env idExpr
        let! (passedImp, _, env'') = child env' passedExpr
        return (hostBuiltin "program_result_commit" [mkSmiExpr idImp; mkSmiExpr passedImp] |> decodeSmiExpr, TInt64, env'')

    // ========================================================================
    // JsObjectDef module: no-managed-involvement object/prototype definitions
    // ========================================================================

    | Call(None, mi, [prototypeExpr; membersExpr]) when isModuleCall "JsObjectDef" mi && mi.Name = "define" ->
        let members = listLiteralElements "JsObjectDef.define" membersExpr
        let! (prototypeImp, _, env') = child env prototypeExpr
        let objectId = freshIdent "__js_object_def"
        let objectRef = HL.Var objectId
        let! (body, env'') = lowerObjectMembers objectRef env' members
        return (HL.Let([objectId], jsBuiltin "obj_create" [prototypeImp], body), TInt64, env'')

    | Call(None, mi, [membersExpr]) when isModuleCall "JsObjectDef" mi && mi.Name = "defineDefault" ->
        let members = listLiteralElements "JsObjectDef.defineDefault" membersExpr
        let objectId = freshIdent "__js_object_def"
        let objectRef = HL.Var objectId
        let! (body, env') = lowerObjectMembers objectRef env members
        return (HL.Let([objectId], jsBuiltin "obj_create_default" [intLit 0L], body), TInt64, env')

    | Call(None, mi, [membersExpr]) when isModuleCall "JsObjectDef" mi && mi.Name = "defineNullPrototypeObject" ->
        let members = listLiteralElements "JsObjectDef.defineNullPrototypeObject" membersExpr
        let objectId = freshIdent "__js_object_def"
        let objectRef = HL.Var objectId
        let! (body, env') = lowerObjectMembers objectRef env members
        return (HL.Let([objectId], jsBuiltin "obj_create" [HL.Lit HL.LNull], body), TInt64, env')

    | Call(None, mi, [prototypeExpr]) when isModuleCall "JsObjectDef" mi && mi.Name = "create" ->
        let! (prototypeImp, _, env') = child env prototypeExpr
        return (jsBuiltin "obj_create" [prototypeImp], TInt64, env')

    | Call(None, mi, []) when isModuleCall "JsObjectDef" mi && mi.Name = "createDefault" ->
        return (jsBuiltin "obj_create_default" [intLit 0L], TInt64, env)

    | Call(None, mi, []) when isModuleCall "JsObjectDef" mi && mi.Name = "createNullPrototype" ->
        return (jsBuiltin "obj_create" [HL.Lit HL.LNull], TInt64, env)

    | Call(None, mi, [objectExpr])
        when isModuleCall "JsObjectDef" mi
             && (mi.Name = "ofValue"
                 || mi.Name = "value"
                 || mi.Name = "ofPrototype"
                 || mi.Name = "asPrototype") ->
        return! child env objectExpr

    | Call(None, mi, [nameExpr; valueExpr; objectExpr]) when isModuleCall "JsObjectDef" mi && mi.Name = "set" ->
        let! (nameImp, _, env') = child env nameExpr
        let! (valueImp, _, env'') = child env' valueExpr
        let! (objectImp, _, env''') = child env'' objectExpr
        let body objectRef =
            bindExpr "__js_object_set_value" valueImp (fun valueRef ->
                bindExpr "__js_object_set_name" nameImp (fun nameRef ->
                    HL.Seq(setPropertyExpr objectRef nameRef valueRef, objectRef)))
        return (bindExpr "__js_object_set" objectImp body, TInt64, env''')

    | Call(None, mi, [nameExpr; functionExpr; objectExpr]) when isModuleCall "JsObjectDef" mi && mi.Name = "setMethod" ->
        preseedFunctionNameFromProperty "JsObjectDef.setMethod" (view nameExpr) (view functionExpr)
        let! (nameImp, _, env') = child env nameExpr
        let! (functionImp, _, env'') = child env' functionExpr
        let! (objectImp, _, env''') = child env'' objectExpr
        let body objectRef =
            bindExpr "__js_object_set_method_value" functionImp (fun functionRef ->
                bindExpr "__js_object_set_method_name" nameImp (fun nameRef ->
                    HL.Seq(setPropertyExpr objectRef nameRef functionRef, objectRef)))
        return (bindExpr "__js_object_set_method" objectImp body, TInt64, env''')

    | Call(None, mi, [nameExpr; functionNameExpr; functionExpr; objectExpr])
        when isModuleCall "JsObjectDef" mi && mi.Name = "setNamedMethod" ->
        preseedFunctionNameFromExplicit "JsObjectDef.setNamedMethod" (view functionNameExpr) (view functionExpr)
        let! (nameImp, _, env') = child env nameExpr
        let! (functionImp, _, env'') = child env' functionExpr
        let! (objectImp, _, env''') = child env'' objectExpr
        let body objectRef =
            bindExpr "__js_object_set_method_value" functionImp (fun functionRef ->
                bindExpr "__js_object_set_method_name" nameImp (fun nameRef ->
                    HL.Seq(setPropertyExpr objectRef nameRef functionRef, objectRef)))
        return (bindExpr "__js_object_set_method" objectImp body, TInt64, env''')

    | Call(None, mi, [nameExpr; objectExpr]) when isModuleCall "JsObjectDef" mi && mi.Name = "publishGlobal" ->
        let! (nameImp, _, env') = child env nameExpr
        let! (objectImp, _, env'') = child env' objectExpr
        let body objectRef =
            bindExpr "__js_global_name" nameImp (fun nameRef ->
                bindExpr "__js_global_this" (jsBuiltin "load_global_this" []) (fun globalRef ->
                    HL.Seq(setPropertyExpr globalRef nameRef objectRef, objectRef)))
        return (bindExpr "__js_global_object" objectImp body, TInt64, env'')

    | Call(None, mi, [nameExpr; valueExpr; writableExpr; enumerableExpr; configurableExpr; objectExpr])
        when isModuleCall "JsObjectDef" mi && mi.Name = "defineProperty" ->
        let! (nameImp, _, env') = child env nameExpr
        let! (valueImp, _, env'') = child env' valueExpr
        let! (writableImp, _, env''') = child env'' writableExpr
        let! (enumerableImp, _, env'''') = child env''' enumerableExpr
        let! (configurableImp, _, env''''') = child env'''' configurableExpr
        let! (objectImp, _, env'''''') = child env''''' objectExpr
        let body objectRef =
            bindExpr "__js_object_def_value" valueImp (fun valueRef ->
                bindExpr "__js_object_def_name" nameImp (fun nameRef ->
                    HL.Seq(
                        definePropertyValueExpr
                            objectRef
                            nameRef
                            valueRef
                            writableImp
                            enumerableImp
                            configurableImp,
                        objectRef)))
        return (bindExpr "__js_object_def" objectImp body, TInt64, env'''''')

    | Call(None, mi, [nameExpr; valueExpr; objectExpr]) when isModuleCall "JsObjectDef" mi && mi.Name = "defineData" ->
        let! (nameImp, _, env') = child env nameExpr
        let! (valueImp, _, env'') = child env' valueExpr
        let! (objectImp, _, env''') = child env'' objectExpr
        let body objectRef =
            bindExpr "__js_object_def_value" valueImp (fun valueRef ->
                bindExpr "__js_object_def_name" nameImp (fun nameRef ->
                    HL.Seq(defineDataPropertyExpr objectRef nameRef valueRef, objectRef)))
        return (bindExpr "__js_object_def" objectImp body, TInt64, env''')

    | Call(None, mi, [nameExpr; functionExpr; objectExpr]) when isModuleCall "JsObjectDef" mi && mi.Name = "defineMethod" ->
        preseedFunctionNameFromProperty "JsObjectDef.defineMethod" (view nameExpr) (view functionExpr)
        let! (nameImp, _, env') = child env nameExpr
        let! (functionImp, _, env'') = child env' functionExpr
        let! (objectImp, _, env''') = child env'' objectExpr
        let body objectRef =
            bindExpr "__js_object_def_method_value" functionImp (fun functionRef ->
                bindExpr "__js_object_def_method_name" nameImp (fun nameRef ->
                    HL.Seq(defineMethodPropertyExpr objectRef nameRef functionRef, objectRef)))
        return (bindExpr "__js_object_def" objectImp body, TInt64, env''')

    | Call(None, mi, [nameExpr; functionNameExpr; functionExpr; objectExpr])
        when isModuleCall "JsObjectDef" mi && mi.Name = "defineNamedMethod" ->
        preseedFunctionNameFromExplicit "JsObjectDef.defineNamedMethod" (view functionNameExpr) (view functionExpr)
        let! (nameImp, _, env') = child env nameExpr
        let! (functionImp, _, env'') = child env' functionExpr
        let! (objectImp, _, env''') = child env'' objectExpr
        let body objectRef =
            bindExpr "__js_object_def_method_value" functionImp (fun functionRef ->
                bindExpr "__js_object_def_method_name" nameImp (fun nameRef ->
                    HL.Seq(defineMethodPropertyExpr objectRef nameRef functionRef, objectRef)))
        return (bindExpr "__js_object_def" objectImp body, TInt64, env''')

    | Call(None, mi, [nameExpr; valueExpr; objectExpr]) when isModuleCall "JsObjectDef" mi && mi.Name = "defineFrozen" ->
        let! (nameImp, _, env') = child env nameExpr
        let! (valueImp, _, env'') = child env' valueExpr
        let! (objectImp, _, env''') = child env'' objectExpr
        let body objectRef =
            bindExpr "__js_object_def_value" valueImp (fun valueRef ->
                bindExpr "__js_object_def_name" nameImp (fun nameRef ->
                    HL.Seq(definePropertyExpr objectRef nameRef valueRef false false false, objectRef)))
        return (bindExpr "__js_object_def" objectImp body, TInt64, env''')

    | Call(None, mi, [nameExpr; getterExpr; setterExpr; enumerableExpr; configurableExpr; objectExpr])
        when isModuleCall "JsObjectDef" mi && mi.Name = "defineAccessor" ->
        let! (nameImp, _, env') = child env nameExpr
        let! (getterImp, _, env'') = child env' getterExpr
        let! (setterImp, _, env''') = child env'' setterExpr
        let! (enumerableImp, _, env'''') = child env''' enumerableExpr
        let! (configurableImp, _, env''''') = child env'''' configurableExpr
        let! (objectImp, _, env'''''') = child env''''' objectExpr
        let body objectRef =
            HL.Seq(
                defineAccessorPropertyValueExpr
                    objectRef
                    nameImp
                    getterImp
                    setterImp
                    enumerableImp
                    configurableImp
                    true
                    true,
                objectRef)
        return (bindExpr "__js_object_def" objectImp body, TInt64, env'''''')

    | Call(None, mi, [nameExpr; getterExpr; enumerableExpr; configurableExpr; objectExpr])
        when isModuleCall "JsObjectDef" mi && mi.Name = "defineGetter" ->
        let! (nameImp, _, env') = child env nameExpr
        let! (getterImp, _, env'') = child env' getterExpr
        let! (enumerableImp, _, env''') = child env'' enumerableExpr
        let! (configurableImp, _, env'''') = child env''' configurableExpr
        let! (objectImp, _, env''''') = child env'''' objectExpr
        let body objectRef =
            HL.Seq(
                defineAccessorPropertyValueExpr
                    objectRef
                    nameImp
                    getterImp
                    (HL.Lit HL.LUndefined)
                    enumerableImp
                    configurableImp
                    true
                    false,
                objectRef)
        return (bindExpr "__js_object_def" objectImp body, TInt64, env''''')

    | Call(None, mi, [nameExpr; setterExpr; enumerableExpr; configurableExpr; objectExpr])
        when isModuleCall "JsObjectDef" mi && mi.Name = "defineSetter" ->
        let! (nameImp, _, env') = child env nameExpr
        let! (setterImp, _, env'') = child env' setterExpr
        let! (enumerableImp, _, env''') = child env'' enumerableExpr
        let! (configurableImp, _, env'''') = child env''' configurableExpr
        let! (objectImp, _, env''''') = child env'''' objectExpr
        let body objectRef =
            HL.Seq(
                defineAccessorPropertyValueExpr
                    objectRef
                    nameImp
                    (HL.Lit HL.LUndefined)
                    setterImp
                    enumerableImp
                    configurableImp
                    false
                    true,
                objectRef)
        return (bindExpr "__js_object_def" objectImp body, TInt64, env''''')

    // ========================================================================
    // JsClass module: no-managed-involvement class/prototype DSL
    // ========================================================================

    | Call(None, mi, [basePrototypeExpr]) when isModuleCall "JsClass" mi && mi.Name = "createPrototype" ->
        let! (basePrototypeImp, _, env') = child env basePrototypeExpr
        return (jsBuiltin "obj_create" [basePrototypeImp], TInt64, env')

    | Call(None, mi, [prototypeExpr]) when isModuleCall "JsClass" mi && mi.Name = "prototypeValue" ->
        return! child env prototypeExpr

    | Call(None, mi, [nameExpr; valueExpr; prototypeExpr]) when isModuleCall "JsClass" mi && mi.Name = "defineValue" ->
        let! (nameImp, _, env') = child env nameExpr
        let! (valueImp, _, env'') = child env' valueExpr
        let! (prototypeImp, _, env''') = child env'' prototypeExpr
        let body prototypeRef =
            bindExpr "__js_proto_value" valueImp (fun valueRef ->
                bindExpr "__js_proto_name" nameImp (fun nameRef ->
                    HL.Seq(defineDataPropertyExpr prototypeRef nameRef valueRef, prototypeRef)))
        return (bindExpr "__js_proto" prototypeImp body, TInt64, env''')

    | Call(None, mi, [nameExpr; functionExpr; prototypeExpr]) when isModuleCall "JsClass" mi && mi.Name = "defineMethod" ->
        preseedFunctionNameFromProperty "JsClass.defineMethod" (view nameExpr) (view functionExpr)
        let! (nameImp, _, env') = child env nameExpr
        let! (functionImp, _, env'') = child env' functionExpr
        let! (prototypeImp, _, env''') = child env'' prototypeExpr
        let body prototypeRef =
            bindExpr "__js_proto_method_value" functionImp (fun functionRef ->
                bindExpr "__js_proto_method_name" nameImp (fun nameRef ->
                    HL.Seq(defineMethodPropertyExpr prototypeRef nameRef functionRef, prototypeRef)))
        return (bindExpr "__js_proto" prototypeImp body, TInt64, env''')

    | Call(None, mi, [nameExpr; functionNameExpr; functionExpr; prototypeExpr])
        when isModuleCall "JsClass" mi && mi.Name = "defineNamedMethod" ->
        preseedFunctionNameFromExplicit "JsClass.defineNamedMethod" (view functionNameExpr) (view functionExpr)
        let! (nameImp, _, env') = child env nameExpr
        let! (functionImp, _, env'') = child env' functionExpr
        let! (prototypeImp, _, env''') = child env'' prototypeExpr
        let body prototypeRef =
            bindExpr "__js_proto_method_value" functionImp (fun functionRef ->
                bindExpr "__js_proto_method_name" nameImp (fun nameRef ->
                    HL.Seq(defineMethodPropertyExpr prototypeRef nameRef functionRef, prototypeRef)))
        return (bindExpr "__js_proto" prototypeImp body, TInt64, env''')

    | Call(None, mi, [prototypeExpr]) when isModuleCall "JsClass" mi && mi.Name = "newInstance" ->
        let! (prototypeImp, _, env') = child env prototypeExpr
        return (jsBuiltin "obj_create" [prototypeImp], TInt64, env')

    | Call(None, mi, [instanceExpr]) when isModuleCall "JsClass" mi && mi.Name = "instanceValue" ->
        return! child env instanceExpr

    | Call(None, mi, [nameExpr; constructorExpr; basePrototypeExpr]) when isModuleCall "JsClass" mi && mi.Name = "defineClass" ->
        preseedFunctionNameFromProperty "JsClass.defineClass" (view nameExpr) (view constructorExpr)
        let! (constructorImp, _, env') = child env constructorExpr
        let! (basePrototypeImp, _, env'') = child env' basePrototypeExpr
        let body constructorRef =
            let prototype = freshIdent "__js_class_proto"
            let prototypeRef = HL.Var prototype
            let defineCtorPrototype = defineMethodPropertyExpr constructorRef (jsStringLiteralExpr "prototype") prototypeRef
            let defineProtoConstructor = defineMethodPropertyExpr prototypeRef (jsStringLiteralExpr "constructor") constructorRef
            HL.Let([prototype], jsBuiltin "obj_create" [basePrototypeImp],
                HL.Seq(defineCtorPrototype, HL.Seq(defineProtoConstructor, newClassRecordExpr constructorRef prototypeRef)))
        return (bindExpr "__js_ctor" constructorImp body, TInt64, env'')

    | Call(None, mi, [nameExpr; functionNameExpr; constructorExpr; basePrototypeExpr])
        when isModuleCall "JsClass" mi && mi.Name = "defineNamedClass" ->
        preseedFunctionNameFromExplicit "JsClass.defineNamedClass" (view functionNameExpr) (view constructorExpr)
        let! (constructorImp, _, env') = child env constructorExpr
        let! (basePrototypeImp, _, env'') = child env' basePrototypeExpr
        let body constructorRef =
            let prototype = freshIdent "__js_class_proto"
            let prototypeRef = HL.Var prototype
            let defineCtorPrototype = defineMethodPropertyExpr constructorRef (jsStringLiteralExpr "prototype") prototypeRef
            let defineProtoConstructor = defineMethodPropertyExpr prototypeRef (jsStringLiteralExpr "constructor") constructorRef
            HL.Let([prototype], jsBuiltin "obj_create" [basePrototypeImp],
                HL.Seq(defineCtorPrototype, HL.Seq(defineProtoConstructor, newClassRecordExpr constructorRef prototypeRef)))
        return (bindExpr "__js_ctor" constructorImp body, TInt64, env'')

    | Call(None, mi, [classExpr]) when isModuleCall "JsClass" mi && mi.Name = "classConstructor" ->
        let! (classImp, _, env') = child env classExpr
        return (classConstructorExpr classImp, TInt64, env')

    | Call(None, mi, [classExpr]) when isModuleCall "JsClass" mi && mi.Name = "classPrototype" ->
        let! (classImp, _, env') = child env classExpr
        return (classPrototypeExpr classImp, TInt64, env')

    | Call(None, mi, [nameExpr; valueExpr; classExpr]) when isModuleCall "JsClass" mi && mi.Name = "defineClassValue" ->
        let! (nameImp, _, env') = child env nameExpr
        let! (valueImp, _, env'') = child env' valueExpr
        let! (classImp, _, env''') = child env'' classExpr
        let body classRef =
            let prototypeImp = classPrototypeExpr classRef
            bindExpr "__js_class_value" valueImp (fun valueRef ->
                bindExpr "__js_class_name" nameImp (fun nameRef ->
                    HL.Seq(defineDataPropertyExpr prototypeImp nameRef valueRef, classRef)))
        return (bindExpr "__js_class" classImp body, TInt64, env''')

    | Call(None, mi, [nameExpr; functionExpr; classExpr]) when isModuleCall "JsClass" mi && mi.Name = "defineClassMethod" ->
        preseedFunctionNameFromProperty "JsClass.defineClassMethod" (view nameExpr) (view functionExpr)
        let! (nameImp, _, env') = child env nameExpr
        let! (functionImp, _, env'') = child env' functionExpr
        let! (classImp, _, env''') = child env'' classExpr
        let body classRef =
            let prototypeImp = classPrototypeExpr classRef
            bindExpr "__js_class_method_value" functionImp (fun functionRef ->
                bindExpr "__js_class_method_name" nameImp (fun nameRef ->
                    HL.Seq(defineMethodPropertyExpr prototypeImp nameRef functionRef, classRef)))
        return (bindExpr "__js_class" classImp body, TInt64, env''')

    | Call(None, mi, [nameExpr; functionNameExpr; functionExpr; classExpr])
        when isModuleCall "JsClass" mi && mi.Name = "defineNamedClassMethod" ->
        preseedFunctionNameFromExplicit "JsClass.defineNamedClassMethod" (view functionNameExpr) (view functionExpr)
        let! (nameImp, _, env') = child env nameExpr
        let! (functionImp, _, env'') = child env' functionExpr
        let! (classImp, _, env''') = child env'' classExpr
        let body classRef =
            let prototypeImp = classPrototypeExpr classRef
            bindExpr "__js_class_method_value" functionImp (fun functionRef ->
                bindExpr "__js_class_method_name" nameImp (fun nameRef ->
                    HL.Seq(defineMethodPropertyExpr prototypeImp nameRef functionRef, classRef)))
        return (bindExpr "__js_class" classImp body, TInt64, env''')

    | Call(None, mi, [nameExpr; valueExpr; classExpr]) when isModuleCall "JsClass" mi && mi.Name = "defineStaticValue" ->
        let! (nameImp, _, env') = child env nameExpr
        let! (valueImp, _, env'') = child env' valueExpr
        let! (classImp, _, env''') = child env'' classExpr
        let body classRef =
            let constructorImp = classConstructorExpr classRef
            bindExpr "__js_class_static_value" valueImp (fun valueRef ->
                bindExpr "__js_class_static_name" nameImp (fun nameRef ->
                    HL.Seq(defineDataPropertyExpr constructorImp nameRef valueRef, classRef)))
        return (bindExpr "__js_class" classImp body, TInt64, env''')

    | Call(None, mi, [nameExpr; functionExpr; classExpr]) when isModuleCall "JsClass" mi && mi.Name = "defineStaticMethod" ->
        preseedFunctionNameFromProperty "JsClass.defineStaticMethod" (view nameExpr) (view functionExpr)
        let! (nameImp, _, env') = child env nameExpr
        let! (functionImp, _, env'') = child env' functionExpr
        let! (classImp, _, env''') = child env'' classExpr
        let body classRef =
            let constructorImp = classConstructorExpr classRef
            bindExpr "__js_class_static_method_value" functionImp (fun functionRef ->
                bindExpr "__js_class_static_method_name" nameImp (fun nameRef ->
                    HL.Seq(defineMethodPropertyExpr constructorImp nameRef functionRef, classRef)))
        return (bindExpr "__js_class" classImp body, TInt64, env''')

    | Call(None, mi, [nameExpr; functionNameExpr; functionExpr; classExpr])
        when isModuleCall "JsClass" mi && mi.Name = "defineNamedStaticMethod" ->
        preseedFunctionNameFromExplicit "JsClass.defineNamedStaticMethod" (view functionNameExpr) (view functionExpr)
        let! (nameImp, _, env') = child env nameExpr
        let! (functionImp, _, env'') = child env' functionExpr
        let! (classImp, _, env''') = child env'' classExpr
        let body classRef =
            let constructorImp = classConstructorExpr classRef
            bindExpr "__js_class_static_method_value" functionImp (fun functionRef ->
                bindExpr "__js_class_static_method_name" nameImp (fun nameRef ->
                    HL.Seq(defineMethodPropertyExpr constructorImp nameRef functionRef, classRef)))
        return (bindExpr "__js_class" classImp body, TInt64, env''')

    | Call(None, mi, [classExpr]) when isModuleCall "JsClass" mi && mi.Name = "newClassInstance" ->
        let! (classImp, _, env') = child env classExpr
        let prototypeImp = classPrototypeExpr classImp
        return (jsBuiltin "obj_create" [prototypeImp], TInt64, env')

    // ========================================================================
    // JsVal/HeapVal discriminator intrinsics
    // ========================================================================

    // jsVal: int64 -> JsVal (discriminate by 3 low tag bits)
    | Call(None, mi, [arg]) when mi.Name = "jsVal" && mi.DeclaringType.Name = "JsTypes" ->
        requireRawMemory mi.Name
        let! (argImp, _, env') = child env arg
        // The discriminator returns the raw value - pattern matching extracts the DU case
        return (argImp, TJsVal, env')

    // heapVal: int64 -> HeapVal (discriminate by header tag byte)
    | Call(None, mi, [arg]) when mi.Name = "heapVal" && mi.DeclaringType.Name = "JsTypes" ->
        requireRawMemory mi.Name
        let! (argImp, _, env') = child env arg
        // The discriminator returns the raw pointer - pattern matching extracts the DU case
        return (argImp, THeapVal, env')

    // toRaw: JsVal -> int64 (convert DU back to raw)
    | Call(None, mi, [arg]) when mi.Name = "toRaw" && mi.DeclaringType.Name = "JsTypes" ->
        requireRawMemory mi.Name
        let! (argImp, _, env') = child env arg
        return (argImp, TInt64, env')

    // ========================================================================
    // Builtin call recognition (MethodInfo-based)
    // ========================================================================

    // Check if this is a call to a registered builtin marker function
    | Call(None, mi, args) when isRegisteredBuiltin mi ->
        let! compiledArgs = arguments args
        let retType = typeToTracked mi.ReturnType
        return (registeredBuiltin mi.Name compiledArgs, retType, env)

    // UnionCaseTest - for pattern matching on DUs
    // Returns comparison result (used in If condition)
    | UnionCaseTest(target, unionCase) ->
        let! (targetImp, targetType, _) = child env target
        // JsVal tag constants: Heap=0, Smi=1, Null=2, Undefined=3, False=4, True=5
        // HeapVal tag constants (header byte): Number=0, String=1, Object=2, Function=3, Array=4
        match targetType, unionCase.Name with
        | TJsVal, "Null" ->
            let tagExpr = HL.Op(IAnd W64, [targetImp; HL.Lit (HL.LInt Tag.Mask)])
            return (HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt Tag.Null)]), TInt64, env)
        | TJsVal, "Undefined" ->
            let tagExpr = HL.Op(IAnd W64, [targetImp; HL.Lit (HL.LInt Tag.Mask)])
            return (HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt Tag.Undefined)]), TInt64, env)
        | TJsVal, "Bool" ->
            // Bool is 100 or 101, so (tag &&& 6) = 4
            let tagExpr = HL.Op(IAnd W64, [targetImp; HL.Lit (HL.LInt Tag.Mask)])
            let maskedTag = HL.Op(IAnd W64, [tagExpr; HL.Lit (HL.LInt (Tag.False ||| Tag.True))])
            return (HL.Op(ICmp(W64, Eq), [maskedTag; HL.Lit (HL.LInt Tag.False)]), TInt64, env)
        | TJsVal, "Smi" ->
            let tagExpr = HL.Op(IAnd W64, [targetImp; HL.Lit (HL.LInt Tag.Mask)])
            return (HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt Tag.Smi)]), TInt64, env)
        | TJsVal, "Heap" ->
            // Heap is tag = 0 and value != 0
            let tagExpr = HL.Op(IAnd W64, [targetImp; HL.Lit (HL.LInt Tag.Mask)])
            let isTagZero = HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt Tag.Heap)])
            return (isTagZero, TInt64, env)
        // HeapVal cases (header byte)
        | THeapVal, "Number" ->
            let loadTag = HL.Load(W8, LoadKind.stated ValueKind.Int, targetImp)
            return (HL.Op(ICmp(W64, Eq), [loadTag; HL.Lit (HL.LInt HeapTag.Number)]), TInt64, env)
        | THeapVal, "String" ->
            let loadTag = HL.Load(W8, LoadKind.stated ValueKind.Int, targetImp)
            return (HL.Op(ICmp(W64, Eq), [loadTag; HL.Lit (HL.LInt HeapTag.String)]), TInt64, env)
        | THeapVal, "Object" ->
            let loadTag = HL.Load(W8, LoadKind.stated ValueKind.Int, targetImp)
            return (HL.Op(ICmp(W64, Eq), [loadTag; HL.Lit (HL.LInt HeapTag.Object)]), TInt64, env)
        | THeapVal, "Function" ->
            let loadTag = HL.Load(W8, LoadKind.stated ValueKind.Int, targetImp)
            return (HL.Op(ICmp(W64, Eq), [loadTag; HL.Lit (HL.LInt HeapTag.Function)]), TInt64, env)
        | THeapVal, "Array" ->
            let loadTag = HL.Load(W8, LoadKind.stated ValueKind.Int, targetImp)
            return (HL.Op(ICmp(W64, Eq), [loadTag; HL.Lit (HL.LInt HeapTag.Array)]), TInt64, env)
        | _ ->
            let tagExpr = sourceNeutralBuiltin "FieldGet" [targetImp; HL.Lit(HL.LInt 0L)]
            return (HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit(HL.LInt(int64 unionCase.Tag))]), TInt64, env)

    // ========================================================================
    // TypedPtr Accessor Module Functions
    // F# quotations capture inline functions as calls, so we need explicit handlers
    // ========================================================================

    // JsObject.header: int64 -> Ptr<JsObjectHeader>
    | Call(None, mi, [addrExpr]) when mi.Name = "header" && mi.DeclaringType.Name = "JsObject" ->
        requireTypedPointerMemory "JsObject.header"
        let! (addrImp, _, env') = child env addrExpr
        return (addrImp, TStructPtr (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsObjectHeader>), env')

    // JsObject.slots: Ptr<JsObjectHeader> -> int64 -> Arr<JsObjectSlot>
    | Call(None, mi, [hdrExpr; nExpr]) when mi.Name = "slots" && mi.DeclaringType.Name = "JsObject" ->
        requireTypedPointerMemory "JsObject.slots"
        let! (hdrImp, _, env') = child env hdrExpr
        let! (_, _, env'') = child env' nExpr  // n is for type info only
        let layout = getStructLayout typeof<Js.QuoteLang.TypedPtr.JsObjectHeader>
        let propsOff =
            match findField layout "Props" with
            | Some field -> int64 field.Offset
            | None -> failwith "Props field not found on JsObjectHeader"
        let propsRefAddr =
            if propsOff = 0L then hdrImp
            else HL.Op(IAdd W64, [hdrImp; HL.Lit(HL.LInt propsOff)])
        let propsAbs = jsHeapAbsExpr (fieldLoad layout "Props" propsRefAddr)
        let slotsAddr =
            HL.Op(
                IAdd W64,
                [propsAbs; HL.Lit(HL.LInt(int64 (layoutSize (typeToLayout typeof<Js.QuoteLang.TypedPtr.JsPropsArrayHeader>))))])
        return (slotsAddr, TArrayPtr (Struct (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsObjectSlot>)), env'')

    // JsObject.shapeId: Ptr<JsObjectHeader> -> int32
    | Call(None, mi, [hdrExpr]) when mi.Name = "shapeId" && mi.DeclaringType.Name = "JsObject" ->
        requireTypedPointerMemory "JsObject.shapeId"
        let! (hdrImp, _, env') = child env hdrExpr
        let layout = getStructLayout typeof<Js.QuoteLang.TypedPtr.JsObjectHeader>
        match findField layout "ShapeId" with
        | Some field ->
            let addr =
                if field.Offset = 0 then hdrImp
                else HL.Op(IAdd W64, [hdrImp; HL.Lit(HL.LInt(int64 field.Offset))])
            return (HL.Load(W32, LoadKind.stated field.Kind, addr), TInt32, env')
        | None -> return failwith "ShapeId field not found on JsObjectHeader"

    // JsObject.packed: Ptr<JsObjectHeader> -> int32
    | Call(None, mi, [hdrExpr]) when mi.Name = "packed" && mi.DeclaringType.Name = "JsObject" ->
        requireTypedPointerMemory "JsObject.packed"
        let! (hdrImp, _, env') = child env hdrExpr
        let layout = getStructLayout typeof<Js.QuoteLang.TypedPtr.JsObjectHeader>
        match findField layout "Packed" with
        | Some field ->
            let addr =
                if field.Offset = 0 then hdrImp
                else HL.Op(IAdd W64, [hdrImp; HL.Lit(HL.LInt(int64 field.Offset))])
            return (HL.Load(W32, LoadKind.stated field.Kind, addr), TInt32, env')
        | None -> return failwith "Packed field not found on JsObjectHeader"

    // JsObject.gcSlotCount: Ptr<JsObjectHeader> -> int64
    | Call(None, mi, [hdrExpr]) when mi.Name = "gcSlotCount" && mi.DeclaringType.Name = "JsObject" ->
        requireTypedPointerMemory "JsObject.gcSlotCount"
        let! (hdrImp, _, env') = child env hdrExpr
        let packed = zext32To64 (fieldLoad (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsObjectHeader>) "Packed" hdrImp)
        return (HL.Op(IShrU W64, [packed; HL.Lit(HL.LInt 16L)]), TInt64, env')

    // JsObject.valueSlotCount is legacy; public data slots now live in Props.
    | Call(None, mi, [hdrExpr]) when mi.Name = "valueSlotCount" && mi.DeclaringType.Name = "JsObject" ->
        requireTypedPointerMemory "JsObject.valueSlotCount"
        let! (hdrImp, _, env') = child env hdrExpr
        let layout = getStructLayout typeof<Js.QuoteLang.TypedPtr.JsObjectHeader>
        let propsOff =
            match findField layout "Props" with
            | Some field -> int64 field.Offset
            | None -> failwith "Props field not found on JsObjectHeader"
        let propsRefAddr =
            if propsOff = 0L then hdrImp
            else HL.Op(IAdd W64, [hdrImp; HL.Lit(HL.LInt propsOff)])
        let propsRef = fieldLoad layout "Props" propsRefAddr
        let propsPacked = zext32To64 (fieldLoad (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsPropsArrayHeader>) "Packed" (jsHeapAbsExpr propsRef))
        return (HL.IfRawBool(
                   HL.Op(ICmp(W64, Eq), [zext32To64 propsRef; HL.Lit(HL.LInt 0L)]),
                   HL.Lit(HL.LInt 0L),
                   HL.Op(IShrU W64, [propsPacked; HL.Lit(HL.LInt 16L)])),
                TInt64,
                env')

    // JsObject.publicSlotCapacity: Ptr<JsObjectHeader> -> int64
    | Call(None, mi, [hdrExpr]) when mi.Name = "publicSlotCapacity" && mi.DeclaringType.Name = "JsObject" ->
        requireTypedPointerMemory "JsObject.publicSlotCapacity"
        let! (hdrImp, _, env') = child env hdrExpr
        let layout = getStructLayout typeof<Js.QuoteLang.TypedPtr.JsObjectHeader>
        let propsOff =
            match findField layout "Props" with
            | Some field -> int64 field.Offset
            | None -> failwith "Props field not found on JsObjectHeader"
        let propsRefAddr =
            if propsOff = 0L then hdrImp
            else HL.Op(IAdd W64, [hdrImp; HL.Lit(HL.LInt propsOff)])
        let propsRef = fieldLoad layout "Props" propsRefAddr
        let propsPacked = zext32To64 (fieldLoad (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsPropsArrayHeader>) "Packed" (jsHeapAbsExpr propsRef))
        return (HL.IfRawBool(
                   HL.Op(ICmp(W64, Eq), [zext32To64 propsRef; HL.Lit(HL.LInt 0L)]),
                   HL.Lit(HL.LInt 0L),
                   HL.Op(IShrU W64, [propsPacked; HL.Lit(HL.LInt 16L)])),
                TInt64,
                env')

    // JsObject.propsRefPtr: Ptr<JsObjectHeader> -> Ptr<int32>
    | Call(None, mi, [hdrExpr]) when mi.Name = "propsRefPtr" && mi.DeclaringType.Name = "JsObject" ->
        requireTypedPointerMemory "JsObject.propsRefPtr"
        let! (hdrImp, _, env') = child env hdrExpr
        let layout = getStructLayout typeof<Js.QuoteLang.TypedPtr.JsObjectHeader>
        let propsOff =
            match findField layout "Props" with
            | Some field -> int64 field.Offset
            | None -> failwith "Props field not found on JsObjectHeader"
        let addr =
            if propsOff = 0L then hdrImp
            else HL.Op(IAdd W64, [hdrImp; HL.Lit(HL.LInt propsOff)])
        return (addr, TFieldPtr (fieldOf layout "Props").Kind, env')

    // JsObject.propsRef: Ptr<JsObjectHeader> -> int32
    | Call(None, mi, [hdrExpr]) when mi.Name = "propsRef" && mi.DeclaringType.Name = "JsObject" ->
        requireTypedPointerMemory "JsObject.propsRef"
        let! (hdrImp, _, env') = child env hdrExpr
        let layout = getStructLayout typeof<Js.QuoteLang.TypedPtr.JsObjectHeader>
        let propsOff =
            match findField layout "Props" with
            | Some field -> int64 field.Offset
            | None -> failwith "Props field not found on JsObjectHeader"
        let addr =
            if propsOff = 0L then hdrImp
            else HL.Op(IAdd W64, [hdrImp; HL.Lit(HL.LInt propsOff)])
        return (fieldLoad layout "Props" addr, TInt32, env')

    // JsObject.propsArray: Ptr<JsObjectHeader> -> Ptr<JsPropsArrayHeader>
    | Call(None, mi, [hdrExpr]) when mi.Name = "propsArray" && mi.DeclaringType.Name = "JsObject" ->
        requireTypedPointerMemory "JsObject.propsArray"
        let! (hdrImp, _, env') = child env hdrExpr
        let layout = getStructLayout typeof<Js.QuoteLang.TypedPtr.JsObjectHeader>
        let propsOff =
            match findField layout "Props" with
            | Some field -> int64 field.Offset
            | None -> failwith "Props field not found on JsObjectHeader"
        let addr =
            if propsOff = 0L then hdrImp
            else HL.Op(IAdd W64, [hdrImp; HL.Lit(HL.LInt propsOff)])
        return (jsHeapAbsExpr (fieldLoad layout "Props" addr), TStructPtr (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsPropsArrayHeader>), env')

    // JsObject.dynMapSlot: Ptr<JsObjectHeader> -> Ptr<JsObjectSlot>
    | Call(None, mi, [hdrExpr]) when mi.Name = "dynMapSlot" && mi.DeclaringType.Name = "JsObject" ->
        requireTypedPointerMemory "JsObject.dynMapSlot"
        let! (hdrImp, _, env') = child env hdrExpr
        let layout = getStructLayout typeof<Js.QuoteLang.TypedPtr.JsObjectHeader>
        let dynOff =
            match findField layout "DynMap" with
            | Some field -> int64 field.Offset
            | None -> failwith "DynMap field not found on JsObjectHeader"
        let addr =
            if dynOff = 0L then hdrImp
            else HL.Op(IAdd W64, [hdrImp; HL.Lit(HL.LInt dynOff)])
        return (addr, TStructPtr (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsObjectSlot>), env')

    // JsObject.hiddenStorageSlot: Ptr<JsObjectHeader> -> Ptr<JsObjectSlot>
    | Call(None, mi, [hdrExpr]) when mi.Name = "hiddenStorageSlot" && mi.DeclaringType.Name = "JsObject" ->
        requireTypedPointerMemory "JsObject.hiddenStorageSlot"
        let! (hdrImp, _, env') = child env hdrExpr
        let layout = getStructLayout typeof<Js.QuoteLang.TypedPtr.JsObjectHeader>
        let hiddenOff =
            match findField layout "Hidden" with
            | Some field -> int64 field.Offset
            | None -> failwith "Hidden field not found on JsObjectHeader"
        let addr =
            if hiddenOff = 0L then hdrImp
            else HL.Op(IAdd W64, [hdrImp; HL.Lit(HL.LInt hiddenOff)])
        return (addr, TStructPtr (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsObjectSlot>), env')

    // JsObject.slotPtr: Ptr<JsObjectHeader> -> int64 -> Ptr<JsObjectSlot>
    | Call(None, mi, [hdrExpr; idxExpr]) when mi.Name = "slotPtr" && mi.DeclaringType.Name = "JsObject" ->
        requireTypedPointerMemory "JsObject.slotPtr"
        let! (hdrImp, _, env') = child env hdrExpr
        let! (idxImp, _, env'') = child env' idxExpr
        let layout = getStructLayout typeof<Js.QuoteLang.TypedPtr.JsObjectHeader>
        let propsOff =
            match findField layout "Props" with
            | Some field -> int64 field.Offset
            | None -> failwith "Props field not found on JsObjectHeader"
        let propsRefAddr =
            if propsOff = 0L then hdrImp
            else HL.Op(IAdd W64, [hdrImp; HL.Lit(HL.LInt propsOff)])
        let propsAbs = jsHeapAbsExpr (fieldLoad layout "Props" propsRefAddr)
        let headerSize = layoutSize (typeToLayout typeof<Js.QuoteLang.TypedPtr.JsPropsArrayHeader>)
        let elemSize = layoutSize (typeToLayout typeof<Js.QuoteLang.TypedPtr.JsObjectSlot>)
        let baseAddr =
            if headerSize = 0 then propsAbs
            else HL.Op(IAdd W64, [propsAbs; HL.Lit(HL.LInt(int64 headerSize))])
        let addr = HL.Op(IAdd W64, [baseAddr; HL.Op(IMul W64, [idxImp; HL.Lit(HL.LInt(int64 elemSize))])])
        return (addr, TStructPtr (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsObjectSlot>), env'')

    // JsPropsArray.header: int64 -> Ptr<JsPropsArrayHeader>
    | Call(None, mi, [addrExpr]) when mi.Name = "header" && mi.DeclaringType.Name = "JsPropsArray" ->
        requireTypedPointerMemory "JsPropsArray.header"
        let! (addrImp, _, env') = child env addrExpr
        return (addrImp, TStructPtr (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsPropsArrayHeader>), env')

    // JsPropsArray.ofObjectField: int64 -> Ptr<JsPropsArrayHeader>
    | Call(None, mi, [refExpr]) when mi.Name = "ofObjectField" && mi.DeclaringType.Name = "JsPropsArray" ->
        requireTypedPointerMemory "JsPropsArray.ofObjectField"
        let! (refImp, _, env') = child env refExpr
        return (jsHeapAbsExpr refImp, TStructPtr (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsPropsArrayHeader>), env')

    // JsPropsArray.packed: Ptr<JsPropsArrayHeader> -> uint32
    | Call(None, mi, [hdrExpr]) when mi.Name = "packed" && mi.DeclaringType.Name = "JsPropsArray" ->
        requireTypedPointerMemory "JsPropsArray.packed"
        let! (hdrImp, _, env') = child env hdrExpr
        let layout = getStructLayout typeof<Js.QuoteLang.TypedPtr.JsPropsArrayHeader>
        let packedOff =
            match findField layout "Packed" with
            | Some field -> int64 field.Offset
            | None -> failwith "Packed field not found on JsPropsArrayHeader"
        let addr =
            if packedOff = 0L then hdrImp
            else HL.Op(IAdd W64, [hdrImp; HL.Lit(HL.LInt packedOff)])
        return (fieldLoad layout "Packed" addr, TInt32, env')

    // JsPropsArray.capacity: Ptr<JsPropsArrayHeader> -> int64
    | Call(None, mi, [hdrExpr]) when mi.Name = "capacity" && mi.DeclaringType.Name = "JsPropsArray" ->
        requireTypedPointerMemory "JsPropsArray.capacity"
        let! (hdrImp, _, env') = child env hdrExpr
        let layout = getStructLayout typeof<Js.QuoteLang.TypedPtr.JsPropsArrayHeader>
        let packedOff =
            match findField layout "Packed" with
            | Some field -> int64 field.Offset
            | None -> failwith "Packed field not found on JsPropsArrayHeader"
        let packedAddr =
            if packedOff = 0L then hdrImp
            else HL.Op(IAdd W64, [hdrImp; HL.Lit(HL.LInt packedOff)])
        let packed = zext32To64 (fieldLoad layout "Packed" packedAddr)
        return (HL.Op(IShrU W64, [packed; HL.Lit(HL.LInt 16L)]), TInt64, env')

    // JsPropsArray.slotPtr: Ptr<JsPropsArrayHeader> -> int64 -> Ptr<JsObjectSlot>
    | Call(None, mi, [hdrExpr; idxExpr]) when mi.Name = "slotPtr" && mi.DeclaringType.Name = "JsPropsArray" ->
        requireTypedPointerMemory "JsPropsArray.slotPtr"
        let! (hdrImp, _, env') = child env hdrExpr
        let! (idxImp, _, env'') = child env' idxExpr
        let headerSize = layoutSize (typeToLayout typeof<Js.QuoteLang.TypedPtr.JsPropsArrayHeader>)
        let elemSize = layoutSize (typeToLayout typeof<Js.QuoteLang.TypedPtr.JsObjectSlot>)
        let baseAddr =
            if headerSize = 0 then hdrImp
            else HL.Op(IAdd W64, [hdrImp; HL.Lit(HL.LInt(int64 headerSize))])
        let addr = HL.Op(IAdd W64, [baseAddr; HL.Op(IMul W64, [idxImp; HL.Lit(HL.LInt(int64 elemSize))])])
        return (addr, TStructPtr (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsObjectSlot>), env'')

    // JsPropsArray.slots: Ptr<JsPropsArrayHeader> -> int64 -> Arr<JsObjectSlot>
    | Call(None, mi, [hdrExpr; nExpr]) when mi.Name = "slots" && mi.DeclaringType.Name = "JsPropsArray" ->
        requireTypedPointerMemory "JsPropsArray.slots"
        let! (hdrImp, _, env') = child env hdrExpr
        let! (_, _, env'') = child env' nExpr
        let headerSize = layoutSize (typeToLayout typeof<Js.QuoteLang.TypedPtr.JsPropsArrayHeader>)
        let baseAddr =
            if headerSize = 0 then hdrImp
            else HL.Op(IAdd W64, [hdrImp; HL.Lit(HL.LInt(int64 headerSize))])
        return (baseAddr, TArrayPtr (Struct (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsObjectSlot>)), env'')

    // JsArray.header: int64 -> Ptr<JsArrayHeader>
    | Call(None, mi, [addrExpr]) when mi.Name = "header" && mi.DeclaringType.Name = "JsArray" ->
        requireTypedPointerMemory "JsArray.header"
        let! (addrImp, _, env') = child env addrExpr
        return (addrImp, TStructPtr (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsArrayHeader>), env')

    // JsArray.elems: Ptr<JsArrayHeader> -> Arr<JsArrayElem>
    | Call(None, mi, [hdrExpr]) when mi.Name = "elems" && mi.DeclaringType.Name = "JsArray" ->
        requireTypedPointerMemory "JsArray.elems"
        let! (hdrImp, _, env') = child env hdrExpr
        let elemsAddr =
            HL.Op(
                IAdd W64,
                [hdrImp; HL.Lit(HL.LInt(int64 (layoutSize (typeToLayout typeof<Js.QuoteLang.TypedPtr.JsArrayHeader>))))])
        return (elemsAddr, TArrayPtr (Struct (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsArrayElem>)), env')

    // JsArray.elemsN: Ptr<JsArrayHeader> -> int64 -> Arr<JsArrayElem>
    | Call(None, mi, [hdrExpr; _nExpr]) when mi.Name = "elemsN" && mi.DeclaringType.Name = "JsArray" ->
        requireTypedPointerMemory "JsArray.elemsN"
        let! (hdrImp, _, env') = child env hdrExpr
        let elemsAddr =
            HL.Op(
                IAdd W64,
                [hdrImp; HL.Lit(HL.LInt(int64 (layoutSize (typeToLayout typeof<Js.QuoteLang.TypedPtr.JsArrayHeader>))))])
        return (elemsAddr, TArrayPtr (Struct (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsArrayElem>)), env')

    // JsArray.tag: Ptr<JsArrayHeader> -> int32 (low byte of packed header)
    | Call(None, mi, [hdrExpr]) when mi.Name = "tag" && mi.DeclaringType.Name = "JsArray" ->
        requireTypedPointerMemory "JsArray.tag"
        let! (hdrImp, _, env') = child env hdrExpr
        return (HL.Load(W8, LoadKind.stated ValueKind.Int, hdrImp), TInt32, env')  // Tag is byte 0 of packed header

    // JsArray.length: Ptr<JsArrayHeader> -> int32 (bits 16-31 of packed header)
    | Call(None, mi, [hdrExpr]) when mi.Name = "length" && mi.DeclaringType.Name = "JsArray" ->
        requireTypedPointerMemory "JsArray.length"
        let! (hdrImp, _, env') = child env hdrExpr
        let headerWord = headerWordLoad hdrImp  // Packed header at offset 0
        return (HL.Op(IShrU W64, [headerWord; HL.Lit (HL.LInt 16L)]), TInt32, env')

    // JsArray.setLength: Ptr<JsArrayHeader> -> int32 -> unit (update bits 16-31 of packed header)
    | Call(None, mi, [hdrExpr; lenExpr]) when mi.Name = "setLength" && mi.DeclaringType.Name = "JsArray" ->
        requireTypedPointerMemory "JsArray.setLength"
        let! (hdrImp, _, env') = child env hdrExpr
        let! (lenImp, _, env'') = child env' lenExpr
        // Read current header, clear length bits, OR in new length
        let curHeader = headerWordLoad hdrImp
        let cleared = HL.Op(IAnd W64, [curHeader; HL.Lit (HL.LInt 0xFFFFL)])
        let shiftedLen = HL.Op(IShl W64, [lenImp; HL.Lit (HL.LInt 16L)])
        let newHeader = HL.Op(IOr W64, [cleared; shiftedLen])
        return (HL.Store(W32, hdrImp, newHeader), TInt64, env'')

    // JsString.header: int64 -> Ptr<JsStringHeader>
    | Call(None, mi, [addrExpr]) when mi.Name = "header" && mi.DeclaringType.Name = "JsString" ->
        requireTypedPointerMemory "JsString.header"
        let! (addrImp, _, env') = child env addrExpr
        return (addrImp, TStructPtr (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsStringHeader>), env')

    // JsString.chars: Ptr<JsStringHeader> -> Arr<JsStringChar>
    | Call(None, mi, [hdrExpr]) when mi.Name = "chars" && mi.DeclaringType.Name = "JsString" ->
        requireTypedPointerMemory "JsString.chars"
        let! (hdrImp, _, env') = child env hdrExpr
        let charsAddr =
            HL.Op(
                IAdd W64,
                [hdrImp; HL.Lit(HL.LInt(int64 (layoutSize (typeToLayout typeof<Js.QuoteLang.TypedPtr.JsStringHeader>))))])
        return (charsAddr, TArrayPtr (Struct (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsStringChar>)), env')

    // JsString.charsN: Ptr<JsStringHeader> -> int64 -> Arr<JsStringChar>
    | Call(None, mi, [hdrExpr; _nExpr]) when mi.Name = "charsN" && mi.DeclaringType.Name = "JsString" ->
        requireTypedPointerMemory "JsString.charsN"
        let! (hdrImp, _, env') = child env hdrExpr
        let charsAddr =
            HL.Op(
                IAdd W64,
                [hdrImp; HL.Lit(HL.LInt(int64 (layoutSize (typeToLayout typeof<Js.QuoteLang.TypedPtr.JsStringHeader>))))])
        return (charsAddr, TArrayPtr (Struct (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsStringChar>)), env')

    // JsString.tag: Ptr<JsStringHeader> -> int32 (low byte of packed header)
    | Call(None, mi, [hdrExpr]) when mi.Name = "tag" && mi.DeclaringType.Name = "JsString" ->
        requireTypedPointerMemory "JsString.tag"
        let! (hdrImp, _, env') = child env hdrExpr
        return (HL.Load(W8, LoadKind.stated ValueKind.Int, hdrImp), TInt32, env')  // Tag is byte 0 of packed header

    // JsString.length: Ptr<JsStringHeader> -> int32 (bits 8-31 of packed header)
    | Call(None, mi, [hdrExpr]) when mi.Name = "length" && mi.DeclaringType.Name = "JsString" ->
        requireTypedPointerMemory "JsString.length"
        let! (hdrImp, _, env') = child env hdrExpr
        let headerWord = headerWordLoad hdrImp  // Packed header at offset 0
        return (HL.Op(IShrU W64, [headerWord; HL.Lit (HL.LInt 8L)]), TInt32, env')

    // JsNumber.header: int64 -> Ptr<JsNumberHeader>
    | Call(None, mi, [addrExpr]) when mi.Name = "header" && mi.DeclaringType.Name = "JsNumber" ->
        requireTypedPointerMemory "JsNumber.header"
        let! (addrImp, _, env') = child env addrExpr
        return (addrImp, TStructPtr (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsNumberHeader>), env')

    // JsNumber.valuePtr: Ptr<JsNumberHeader> -> Ptr<JsNumberValue>
    | Call(None, mi, [hdrExpr]) when mi.Name = "valuePtr" && mi.DeclaringType.Name = "JsNumber" ->
        requireTypedPointerMemory "JsNumber.valuePtr"
        let! (hdrImp, _, env') = child env hdrExpr
        let valAddr =
            HL.Op(
                IAdd W64,
                [hdrImp; HL.Lit(HL.LInt(int64 (layoutSize (typeToLayout typeof<Js.QuoteLang.TypedPtr.JsNumberHeader>))))])
        return (valAddr, TStructPtr (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsNumberValue>), env')

    // JsNumber.bits: Ptr<JsNumberHeader> -> int64
    | Call(None, mi, [hdrExpr]) when mi.Name = "bits" && mi.DeclaringType.Name = "JsNumber" ->
        requireTypedPointerMemory "JsNumber.bits"
        let! (hdrImp, _, env') = child env hdrExpr
        let bitsAddr =
            HL.Op(
                IAdd W64,
                [hdrImp; HL.Lit(HL.LInt(int64 (layoutSize (typeToLayout typeof<Js.QuoteLang.TypedPtr.JsNumberHeader>))))])
        return (HL.Load(W64, LoadKind.stated ValueKind.Int, bitsAddr), TInt64, env')

    // JsNumber.setBits: Ptr<JsNumberHeader> -> int64 -> unit
    | Call(None, mi, [hdrExpr; bitsExpr]) when mi.Name = "setBits" && mi.DeclaringType.Name = "JsNumber" ->
        requireTypedPointerMemory "JsNumber.setBits"
        let! (hdrImp, _, env') = child env hdrExpr
        let! (bitsImp, _, env'') = child env' bitsExpr
        let bitsAddr =
            HL.Op(
                IAdd W64,
                [hdrImp; HL.Lit(HL.LInt(int64 (layoutSize (typeToLayout typeof<Js.QuoteLang.TypedPtr.JsNumberHeader>))))])
        return (HL.Store(W64, bitsAddr, bitsImp), TInt64, env'')

    // JsForwarding.header: int64 -> Ptr<JsForwardingHeader>
    | Call(None, mi, [addrExpr]) when mi.Name = "header" && mi.DeclaringType.Name = "JsForwarding" ->
        requireTypedPointerMemory "JsForwarding.header"
        let! (addrImp, _, env') = child env addrExpr
        return (addrImp, TStructPtr (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsForwardingHeader>), env')

    // JsForwarding.forwarded: Ptr<JsForwardingHeader> -> int32
    | Call(None, mi, [hdrExpr]) when mi.Name = "forwarded" && mi.DeclaringType.Name = "JsForwarding" ->
        requireTypedPointerMemory "JsForwarding.forwarded"
        let! (hdrImp, _, env') = child env hdrExpr
        let layout = getStructLayout typeof<Js.QuoteLang.TypedPtr.JsForwardingHeader>
        let field =
            match findField layout "Forwarded" with
            | Some field -> field
            | None -> failwith "JsForwardingHeader.Forwarded field missing"
        let fieldAddr =
            if field.Offset = 0 then hdrImp
            else HL.Op(IAdd W64, [hdrImp; HL.Lit(HL.LInt(int64 field.Offset))])
        return (HL.Load(W32, LoadKind.stated field.Kind, fieldAddr), TInt32, env')

    // ========================================================================
    // Let expressions (for struct temporaries from deref)
    // ========================================================================

    | Let(v, (Lambda _ as lambda), body) when matches.PromoteHelpers ->
        return! lowerGroup matches env [v, lambda] body
    | Let(v, value, body) ->
        let field =
            match body with FieldGet(Some(Var receiver), fi) when receiver = v && not (Map.containsKey v matches.Literals.Bindings) -> Some fi | _ -> None
        return! lowerLet matches env v value field (fun bodyEnv -> lowerExpr matches bodyEnv body)

    // FieldGet on a struct variable - load from the struct's address + field offset
    // This handles accessing fields on struct values stored in variables
    | FieldGet(Some(Var v), fi) when not (Map.containsKey v matches.Literals.Bindings) ->
        match tryFindType env v.Name with
        | Some (TStructPtr structLayout) ->
            match findField structLayout fi.Name with
            | Some field ->
                let varRef = HL.Var (identForVar env v)
                let addr = if field.Offset = 0 then varRef
                           else HL.Op(IAdd W64, [varRef; HL.Lit (HL.LInt (int64 field.Offset))])
                let fieldSize = layoutSize field.Type
                let loadWidth = match fieldSize with
                                | 1 -> W8
                                | 4 -> W32
                                | 8 -> W64
                                | _ -> W64
                let resultType = match fieldSize with
                                 | 1 -> TInt8
                                 | 4 -> TInt32
                                 | _ -> TInt64
                return (HL.Load(loadWidth, LoadKind.stated field.Kind, addr), resultType, env)
            | None -> return failwithf "Field '%s' not found in struct '%s'" fi.Name structLayout.Name
        | _ ->
            // Variable not a struct pointer - just load the field value
            // This happens when the struct is stored as a value
            let varRef = HL.Var (identForVar env v)
            return (varRef, TInt64, env)

    // ========================================================================
    // High-level JsVal helpers (inline compilation)
    // ========================================================================

    // mkSmi: (n: int32) -> int32 = (n << 3) | 1
    // Use W64 to preserve sign through 64-bit registers (32-bit ops zero-extend upper bits)
    | Call(None, mi, [arg]) when mi.Name = "mkSmi" ->
        let! (argImp, _argTy, env') = child env arg
        let retTy = typeToTracked mi.ReturnType
        return (mkSmiExpr argImp, retTy, env')

    // decodeSmi: (v: int32) -> int32 = v >>> 3 (arithmetic right shift)
    // The 32-bit Smi is zero-extended in a 64-bit register, so we must
    // sign-extend to 64-bit first, then arithmetic shift right by 3.
    | Call(None, mi, [arg]) when mi.Name = "decodeSmi" ->
        let! (argImp, _argTy, env') = child env arg
        let retTy = typeToTracked mi.ReturnType
        let signExt = HL.Op(IShl W64, [argImp; HL.Lit (HL.LInt 32L)])
        let signExt = HL.Op(IShr W64, [signExt; HL.Lit (HL.LInt 32L)])
        return (HL.Op(IShr W64, [signExt; HL.Lit (HL.LInt 3L)]), retTy, env')

    // toAbsolute: (offset: int32) -> int64 = offset + heapBase
    // Offsets are logically 32-bit even if a spilled vreg carries stale high bits.
    | Call(None, mi, [arg]) when mi.Name = "toAbsolute" ->
        requireRawMemory mi.Name
        let! (argImp, _, env') = child env arg
        return (HL.Op(IAdd W64, [zext32To64 argImp; runtimeBuiltin "HeapBase" []]), TInt64, env')

    // toOffset: (absPtr: int64) -> int32 = absPtr - heapBase
    | Call(None, mi, [arg]) when mi.Name = "toOffset" ->
        requireRawMemory mi.Name
        let! (argImp, _, env') = child env arg
        let retTy = typeToTracked mi.ReturnType
        return (heapRefOfAddress argImp, retTy, env')

    // heapRef: (absPtr: int64) -> int64 = absPtr - heapBase, a reference
    | Call(None, mi, [arg]) when mi.Name = "heapRef" ->
        requireRawMemory mi.Name
        let! (argImp, _, env') = child env arg
        return (heapRefOfAddress argImp, TInt64, env')

    // signExtend32: int64 -> int64 = (x << 32) >> 32
    | Call(None, mi, [arg]) when mi.Name = "signExtend32" ->
        let! (argImp, _, env') = child env arg
        let shifted = HL.Op(IShl W64, [argImp; HL.Lit (HL.LInt 32L)])
        return (HL.Op(IShr W64, [shifted; HL.Lit (HL.LInt 32L)]), TInt64, env')

    // inRange: int64 -> int64 -> int64 -> int64 = (value >= lo && value < hi) ? 1 : 0
    | Call(None, mi, [valueExpr; loExpr; hiExpr]) when mi.Name = "inRange" ->
        let! (valueImp, _, env') = child env valueExpr
        let! (loImp, _, env'') = child env' loExpr
        let! (hiImp, _, env''') = child env'' hiExpr
        let geLo = HL.Op(ICmp(W64, Ge), [valueImp; loImp])
        let ltHi = HL.Op(ICmp(W64, Lt), [valueImp; hiImp])
        return (HL.Op(IAnd W64, [geLo; ltHi]), TInt64, env''')

    // ========================================================================
    // Str module: high-level string operations
    // ========================================================================

    // Str.open_: int64 → int64 (heap offset → absolute pointer)
    | Call(None, mi, [arg]) when mi.Name = "open_" && mi.DeclaringType.Name = "Str" ->
        let! (argImp, _, env') = child env arg
        return (runtimeBuiltin "heap_abs_from_ref" [argImp], TInt64, env')

    // Str.length: int64 -> int64 (bits 8-31 of header at offset 0)
    | Call(None, mi, [arg]) when mi.Name = "length" && mi.DeclaringType.Name = "Str" ->
        let! (argImp, _, env') = child env arg
        return (jsStringLengthFromHeaderExpr (headerWordLoad argImp), TInt64, env')

    // Str.get: int64 → int64 → int64 (load16 at offset 4 + i*2)
    | Call(None, mi, [sExpr; iExpr]) when mi.Name = "get" && mi.DeclaringType.Name = "Str" ->
        let! (sImp, _, env') = child env sExpr
        let! (iImp, _, env'') = child env' iExpr
        let byteOff = HL.Op(IShl W64, [iImp; HL.Lit (HL.LInt 1L)])
        let addr = HL.Op(IAdd W64, [sImp; HL.Op(IAdd W64, [HL.Lit (HL.LInt 4L); byteOff])])
        return (HL.Load(W16, LoadKind.stated ValueKind.Int, addr), TInt64, env'')

    // Str.set: int64 → int64 → int64 → unit (store16 at offset 4 + i*2)
    | Call(None, mi, [sExpr; iExpr; chExpr]) when mi.Name = "set" && mi.DeclaringType.Name = "Str" ->
        let! (sImp, _, env') = child env sExpr
        let! (iImp, _, env'') = child env' iExpr
        let! (chImp, _, env''') = child env'' chExpr
        let byteOff = HL.Op(IShl W64, [iImp; HL.Lit (HL.LInt 1L)])
        let addr = HL.Op(IAdd W64, [sImp; HL.Op(IAdd W64, [HL.Lit (HL.LInt 4L); byteOff])])
        return (HL.Store(W16, addr, chImp), TInt64, env''')

    // Str.create: int64 → int64 (alloc + write uniform header, return absolute ptr)
    | Call(None, mi, [lenExpr]) when mi.Name = "create" && mi.DeclaringType.Name = "Str" ->
        let! (lenImp, _, env') = child env lenExpr
        let v = "__str_alloc"
        // header = tag(1) | (len << 8)
        let lenVar = Ident.gen "__str_len"
        let lenRef = HL.Var lenVar
        let header = jsStringHeaderExpr lenRef
        // jsStringAllocExpr: the length checked, a long string allocated with its
        // size. Str.finish commits the same end address either way.
        let alloc = jsStringAllocExpr lenRef
        return (HL.Let([lenVar], lenImp,
                   HL.Let([Ident.gen v], alloc,
                       HL.Seq(HL.Store(W32, HL.Var (Ident.gen v), header),
                           HL.Var (Ident.gen v)))), TInt64, env')

    // Str.finish: int64 → int64 (read len from uniform header, align(4+len*2), bump alloc, return offset)
    | Call(None, mi, [sExpr]) when mi.Name = "finish" && mi.DeclaringType.Name = "Str" ->
        let! (sImp, _, env') = child env sExpr
        // len = load32(s) >>> 8; total = 4 + len*2; aligned = (total+7) & ~7; allocPtrSet(s+aligned); s - heapBase
        let len = jsStringLengthFromHeaderExpr (headerWordLoad sImp)
        let byteLen = HL.Op(IShl W64, [len; HL.Lit (HL.LInt 1L)])
        let total = HL.Op(IAdd W64, [HL.Lit (HL.LInt 4L); byteLen])
        let aligned = HL.Op(IAnd W64, [HL.Op(IAdd W64, [total; HL.Lit (HL.LInt 7L)]); HL.Lit (HL.LInt -8L)])
        // (AllocPtrSet ignores the end of a string in old space.)
        let bump = runtimeBuiltin "AllocPtrSet" [HL.Op(IAdd W64, [sImp; aligned])]
        let offset = heapRefOfAddress sImp
        return (HL.Seq(bump, offset), TInt64, env')

    // Str.copy: dst dstOff src srcOff len → unit (W16 copy loop, 2-byte stride)
    | Call(None, mi, [dstExpr; dstOffExpr; srcExpr; srcOffExpr; lenExpr])
        when mi.Name = "copy" && mi.DeclaringType.Name = "Str" ->
        let! (dstImp, _, e1) = child env dstExpr
        let! (dstOffImp, _, e2) = child e1 dstOffExpr
        let! (srcImp, _, e3) = child e2 srcExpr
        let! (srcOffImp, _, e4) = child e3 srcOffExpr
        let! (lenImp, _, e5) = child e4 lenExpr
        // len counts UTF-16 code units; MemCopy expects bytes and copies from
        // the character payload, not the string header.
        let srcAddr =
            HL.Op(IAdd W64, [
                srcImp
                HL.Op(IAdd W64, [HL.Lit (HL.LInt 4L); HL.Op(IShl W64, [srcOffImp; HL.Lit (HL.LInt 1L)])])
            ])
        let dstAddr =
            HL.Op(IAdd W64, [
                dstImp
                HL.Op(IAdd W64, [HL.Lit (HL.LInt 4L); HL.Op(IShl W64, [dstOffImp; HL.Lit (HL.LInt 1L)])])
            ])
        let byteLen = HL.Op(IShl W64, [lenImp; HL.Lit (HL.LInt 1L)])
        return (runtimeBuiltin "MemCopy" [dstAddr; srcAddr; byteLen], TInt64, e5)

    // Str.literal: string → int64 (compile-time string → alloc + W16 stores + finish)
    | Call(None, mi, [Patterns.Value((:? string as s), _)])
        when mi.Name = "literal" && mi.DeclaringType.Name = "Str" ->
        let chars = s.ToCharArray()
        let len = chars.Length
        let v = "__str_lit"
        // allocPtr, write uniform header, write each code unit (W16), align, bump, return offset
        let header = jsStringHeaderConst len
        let stores = [
            yield HL.Store(W32, HL.Var (Ident.gen v), HL.Lit (HL.LInt header))  // uniform header
            for i = 0 to len - 1 do
                let addr = HL.Op(IAdd W64, [HL.Var (Ident.gen v); HL.Lit (HL.LInt (int64 (4 + i * 2)))])
                yield HL.Store(W16, addr, HL.Lit (HL.LInt (int64 (uint16 chars.[i]))))
        ]
        let alignedSize = (4 + len * 2 + 7) &&& ~~~7
        let bump = runtimeBuiltin "AllocPtrSet" [HL.Op(IAdd W64, [HL.Var (Ident.gen v); HL.Lit (HL.LInt (int64 alignedSize))])]
        let offset = heapRefOfAddress (HL.Var (Ident.gen v))
        let allStmts = stores @ [bump; offset]
        let seqAll = allStmts |> List.rev |> List.reduce (fun acc s -> HL.Seq(s, acc))
        return (HL.Let([Ident.gen v], runtimeBuiltin "AllocPtr" [], seqAll), TInt64, env)

    // Str.sub: int64 → int64 → int64 → int64 (create + W16 copy + finish in one)
    | Call(None, mi, [sExpr; startExpr; lenExpr])
        when mi.Name = "sub" && mi.DeclaringType.Name = "Str" ->
        let! (sImp, _, e1) = child env sExpr
        let! (startImp, _, e2) = child e1 startExpr
        let! (lenImp, _, e3) = child e2 lenExpr
        // newStr = allocPtr(); write uniform header; copy code units (W16); align+bump; return offset
        let v = "__str_sub"
        let iVar = "__sub_i"
        let endVar = "__sub_len"
        // i counts code units; byte offset = (startImp + i) * 2 for src, i * 2 for dst
        let srcByteOff = HL.Op(IShl W64, [HL.Op(IAdd W64, [startImp; HL.Var (Ident.gen iVar)]); HL.Lit (HL.LInt 1L)])
        let srcAddr = HL.Op(IAdd W64, [sImp; HL.Op(IAdd W64, [HL.Lit (HL.LInt 4L); srcByteOff])])
        let dstByteOff = HL.Op(IShl W64, [HL.Var (Ident.gen iVar); HL.Lit (HL.LInt 1L)])
        let dstAddr = HL.Op(IAdd W64, [HL.Var (Ident.gen v); HL.Op(IAdd W64, [HL.Lit (HL.LInt 4L); dstByteOff])])
        let copyOne = HL.Store(W16, dstAddr, HL.Load(W16, LoadKind.stated ValueKind.Int, srcAddr))
        let loopBody =
            HL.IfRawBool(HL.Op(ICmp(W64, Lt), [HL.Var (Ident.gen iVar); HL.Var (Ident.gen endVar)]),
                HL.Seq(copyOne,
                    HL.Seq(HL.Set(Ident.gen iVar, HL.Op(IAdd W64, [HL.Var (Ident.gen iVar); HL.Lit (HL.LInt 1L)])),
                        HL.Continue 0)),
                HL.Break(0, []))
        let readLen = jsStringLengthFromHeaderExpr (headerWordLoad (HL.Var (Ident.gen v)))
        let byteLen = HL.Op(IShl W64, [readLen; HL.Lit (HL.LInt 1L)])
        let total = HL.Op(IAdd W64, [HL.Lit (HL.LInt 4L); byteLen])
        let aligned = HL.Op(IAnd W64, [HL.Op(IAdd W64, [total; HL.Lit (HL.LInt 7L)]); HL.Lit (HL.LInt -8L)])
        let bump = runtimeBuiltin "AllocPtrSet" [HL.Op(IAdd W64, [HL.Var (Ident.gen v); aligned])]
        let offset = heapRefOfAddress (HL.Var (Ident.gen v))
        // header = tag(1) | (len << 8)
        // Allocated like Str.create: a short string is written at the allocation
        // pointer inside the nursery reserve; a long one is allocated with its size
        // (AllocBytes, checked against the nursery twice). It used to be written at
        // the allocation pointer whatever its length, so `s.toString()` / a substring
        // of more than 64 KB taken when the nursery was nearly full ran past the end
        // of the semispace.
        let lenVar = Ident.gen "__sub_alloc_len"
        let lenRef = HL.Var lenVar
        let header = jsStringHeaderExpr lenRef
        let alloc = jsStringAllocExpr lenRef
        return (HL.Let([lenVar], lenImp,
                   HL.Let([Ident.gen v], alloc,
                       HL.Seq(HL.Store(W32, HL.Var (Ident.gen v), header),
                           HL.Let([Ident.gen iVar], HL.Lit (HL.LInt 0L),
                               HL.Let([Ident.gen endVar], lenRef,
                                   HL.Seq(HL.Loop(loopBody),
                                       HL.Seq(bump, offset))))))), TInt64, e3)

    // Str.find: int64 → int64 → int64 → int64 (find substring, return index or -1)
    | Call(None, mi, [sExpr; searchExpr; fromExpr])
        when mi.Name = "find" && mi.DeclaringType.Name = "Str" ->
        let! (sImp, _, e1) = child env sExpr
        let! (searchImp, _, e2) = child e1 searchExpr
        let! (fromImp, _, e3) = child e2 fromExpr
        // Compare the first UTF-16 code unit before entering the suffix loop.
        // In particular, a one-unit needle never needs that loop.
        let lit n = HL.Lit (HL.LInt n)
        let var name = HL.Var (Ident.gen name)
        let bind name value body = HL.Let([Ident.gen name], value, body)
        let set name value = HL.Set(Ident.gen name, value)
        let add a b = HL.Op(IAdd W64, [a; b])
        let cmp op a b = HL.Op(ICmp(W64, op), [a; b])
        let unitAt baseAddr idx =
            HL.Load(W16, LoadKind.stated ValueKind.Int,
                    add baseAddr (add (lit 4L) (HL.Op(IShl W64, [idx; lit 1L]))))
        let len addr = HL.Op(IShrU W64, [headerWordLoad addr; lit 8L])
        let i, k, n = var "__find_i", var "__find_k", var "__find_n"
        let found = HL.Seq(set "__find_result" i, HL.Break(0, []))
        let advance = HL.Seq(set "__find_i" (add i (lit 1L)), HL.Continue 0)
        let suffix =
            HL.IfRawBool(cmp Lt k n,
                HL.IfRawBool(cmp Eq (unitAt sImp (add i k)) (unitAt searchImp k),
                    HL.Seq(set "__find_k" (add k (lit 1L)), HL.Continue 0),
                    HL.Break(0, [])), HL.Break(0, []))
        let scan =
            HL.IfRawBool(cmp Le i (var "__find_last"),
                HL.IfRawBool(cmp Eq (unitAt sImp i) (var "__find_first"),
                    HL.IfRawBool(cmp Eq n (lit 1L), found,
                        HL.Seq(set "__find_k" (lit 1L),
                            HL.Seq(HL.Loop suffix, HL.IfRawBool(cmp Eq k n, found, advance)))),
                    advance), HL.Break(0, []))
        let nonempty =
            bind "__find_first" (unitAt searchImp (lit 0L))
                (bind "__find_k" (lit 0L) (HL.Loop scan))
        let body =
            bind "__find_last" (HL.Op(ISub W64, [len sImp; n]))
                (HL.IfRawBool(cmp Eq n (lit 0L),
                    HL.IfRawBool(cmp Le i (var "__find_last"), set "__find_result" i, lit 0L),
                    nonempty))
        return (bind "__find_i" fromImp
                    (bind "__find_n" (len searchImp)
                        (bind "__find_result" (lit -1L) (HL.Seq(body, var "__find_result")))), TInt64, e3)

    // Str.char: int64 → int64 (create 1-code-unit string, return JsVal offset)
    | Call(None, mi, [codeExpr]) when mi.Name = "char" && mi.DeclaringType.Name = "Str" ->
        let! (codeImp, _, env') = child env codeExpr
        let v = "__str_char"
        let header = jsStringHeaderConst 1
        let storeHeader = HL.Store(W32, HL.Var (Ident.gen v), HL.Lit (HL.LInt header))
        let storeCodeUnit = HL.Store(W16, HL.Op(IAdd W64, [HL.Var (Ident.gen v); HL.Lit (HL.LInt 4L)]), codeImp)
        let bump = runtimeBuiltin "AllocPtrSet" [HL.Op(IAdd W64, [HL.Var (Ident.gen v); HL.Lit (HL.LInt 8L)])]  // 4+2 aligned to 8
        let offset = heapRefOfAddress (HL.Var (Ident.gen v))
        return (HL.Let([Ident.gen v], runtimeBuiltin "AllocPtr" [],
                   HL.Seq(storeHeader, HL.Seq(storeCodeUnit, HL.Seq(bump, offset)))), TInt64, env')

    // ========================================================================
    // Utf8 module: code-point-level UTF-8 operations
    // ========================================================================

    // Utf8.decode: dataBase → bytePos → (codePoint << 3) | byteWidth
    | Call(None, mi, [baseExpr; posExpr]) when mi.Name = "decode" && mi.DeclaringType.Name = "Utf8" ->
        let! (baseImp, _, e1) = child env baseExpr
        let! (posImp, _, e2) = child e1 posExpr
        let lit n = HL.Lit (HL.LInt n)
        let b0Var = "__utf8_b0"
        let b1Var = "__utf8_b1"
        let b2Var = "__utf8_b2"
        let b3Var = "__utf8_b3"
        let cpVar = "__utf8_cp"
        let addr0 = HL.Op(IAdd W64, [baseImp; posImp])
        let addr1 = HL.Op(IAdd W64, [addr0; lit 1L])
        let addr2 = HL.Op(IAdd W64, [addr0; lit 2L])
        let addr3 = HL.Op(IAdd W64, [addr0; lit 3L])
        // b0 = load8(base + pos)
        // if b0 < 0x80: return (b0 << 3) | 1
        // if b0 < 0xE0: b1; cp = ((b0 & 0x1F) << 6) | (b1 & 0x3F); return (cp << 3) | 2
        // if b0 < 0xF0: b1,b2; cp = ((b0 & 0x0F) << 12) | ((b1 & 0x3F) << 6) | (b2 & 0x3F); return (cp << 3) | 3
        // else: b1,b2,b3; cp = ((b0 & 0x07) << 18) | ((b1 & 0x3F) << 12) | ((b2 & 0x3F) << 6) | (b3 & 0x3F); return (cp << 3) | 4
        let result4byte =
            HL.Let([Ident.gen b1Var], HL.Load(W8, LoadKind.stated ValueKind.Int, addr1),
                HL.Let([Ident.gen b2Var], HL.Load(W8, LoadKind.stated ValueKind.Int, addr2),
                    HL.Let([Ident.gen b3Var], HL.Load(W8, LoadKind.stated ValueKind.Int, addr3),
                        HL.Let([Ident.gen cpVar],
                            HL.Op(IOr W64, [
                                HL.Op(IOr W64, [
                                    HL.Op(IShl W64, [HL.Op(IAnd W64, [HL.Var (Ident.gen b0Var); lit 0x07L]); lit 18L]);
                                    HL.Op(IShl W64, [HL.Op(IAnd W64, [HL.Var (Ident.gen b1Var); lit 0x3FL]); lit 12L])]);
                                HL.Op(IOr W64, [
                                    HL.Op(IShl W64, [HL.Op(IAnd W64, [HL.Var (Ident.gen b2Var); lit 0x3FL]); lit 6L]);
                                    HL.Op(IAnd W64, [HL.Var (Ident.gen b3Var); lit 0x3FL])])]),
                            HL.Op(IOr W64, [HL.Op(IShl W64, [HL.Var (Ident.gen cpVar); lit 3L]); lit 4L])))))
        let result3byte =
            HL.Let([Ident.gen b1Var], HL.Load(W8, LoadKind.stated ValueKind.Int, addr1),
                HL.Let([Ident.gen b2Var], HL.Load(W8, LoadKind.stated ValueKind.Int, addr2),
                    HL.Let([Ident.gen cpVar],
                        HL.Op(IOr W64, [
                            HL.Op(IShl W64, [HL.Op(IAnd W64, [HL.Var (Ident.gen b0Var); lit 0x0FL]); lit 12L]);
                            HL.Op(IOr W64, [
                                HL.Op(IShl W64, [HL.Op(IAnd W64, [HL.Var (Ident.gen b1Var); lit 0x3FL]); lit 6L]);
                                HL.Op(IAnd W64, [HL.Var (Ident.gen b2Var); lit 0x3FL])])]),
                        HL.Op(IOr W64, [HL.Op(IShl W64, [HL.Var (Ident.gen cpVar); lit 3L]); lit 3L]))))
        let result2byte =
            HL.Let([Ident.gen b1Var], HL.Load(W8, LoadKind.stated ValueKind.Int, addr1),
                HL.Let([Ident.gen cpVar],
                    HL.Op(IOr W64, [
                        HL.Op(IShl W64, [HL.Op(IAnd W64, [HL.Var (Ident.gen b0Var); lit 0x1FL]); lit 6L]);
                        HL.Op(IAnd W64, [HL.Var (Ident.gen b1Var); lit 0x3FL])]),
                    HL.Op(IOr W64, [HL.Op(IShl W64, [HL.Var (Ident.gen cpVar); lit 3L]); lit 2L])))
        let result1byte =
            HL.Op(IOr W64, [HL.Op(IShl W64, [HL.Var (Ident.gen b0Var); lit 3L]); lit 1L])
        let decodeBody =
            HL.IfRawBool(HL.Op(ICmp(W64, Lt), [HL.Var (Ident.gen b0Var); lit 0x80L]),
                result1byte,
                HL.IfRawBool(HL.Op(ICmp(W64, Lt), [HL.Var (Ident.gen b0Var); lit 0xE0L]),
                    result2byte,
                    HL.IfRawBool(HL.Op(ICmp(W64, Lt), [HL.Var (Ident.gen b0Var); lit 0xF0L]),
                        result3byte,
                        result4byte)))
        return (HL.Let([Ident.gen b0Var], HL.Load(W8, LoadKind.stated ValueKind.Int, addr0), decodeBody), TInt64, e2)

    // Utf8.encode: dataBase → bytePos → codePoint → bytesWritten (1-4)
    | Call(None, mi, [baseExpr; posExpr; cpExpr]) when mi.Name = "encode" && mi.DeclaringType.Name = "Utf8" ->
        let! (baseImp, _, e1) = child env baseExpr
        let! (posImp, _, e2) = child e1 posExpr
        let! (cpImp, _, e3) = child e2 cpExpr
        let lit n = HL.Lit (HL.LInt n)
        let cpVar = "__utf8e_cp"
        let addr0 = HL.Op(IAdd W64, [baseImp; posImp])
        let addr1 = HL.Op(IAdd W64, [addr0; lit 1L])
        let addr2 = HL.Op(IAdd W64, [addr0; lit 2L])
        let addr3 = HL.Op(IAdd W64, [addr0; lit 3L])
        // 1-byte: cp < 0x80: store cp; return 1
        let enc1 =
            HL.Seq(HL.Store(W8, addr0, HL.Var (Ident.gen cpVar)), lit 1L)
        // 2-byte: cp < 0x800: store (0xC0 | (cp >> 6)), (0x80 | (cp & 0x3F)); return 2
        let enc2 =
            HL.Seq(HL.Store(W8, addr0, HL.Op(IOr W64, [lit 0xC0L; HL.Op(IShr W64, [HL.Var (Ident.gen cpVar); lit 6L])])),
                HL.Seq(HL.Store(W8, addr1, HL.Op(IOr W64, [lit 0x80L; HL.Op(IAnd W64, [HL.Var (Ident.gen cpVar); lit 0x3FL])])),
                    lit 2L))
        // 3-byte: cp < 0x10000
        let enc3 =
            HL.Seq(HL.Store(W8, addr0, HL.Op(IOr W64, [lit 0xE0L; HL.Op(IShr W64, [HL.Var (Ident.gen cpVar); lit 12L])])),
                HL.Seq(HL.Store(W8, addr1, HL.Op(IOr W64, [lit 0x80L; HL.Op(IAnd W64, [HL.Op(IShr W64, [HL.Var (Ident.gen cpVar); lit 6L]); lit 0x3FL])])),
                    HL.Seq(HL.Store(W8, addr2, HL.Op(IOr W64, [lit 0x80L; HL.Op(IAnd W64, [HL.Var (Ident.gen cpVar); lit 0x3FL])])),
                        lit 3L)))
        // 4-byte: cp >= 0x10000
        let enc4 =
            HL.Seq(HL.Store(W8, addr0, HL.Op(IOr W64, [lit 0xF0L; HL.Op(IShr W64, [HL.Var (Ident.gen cpVar); lit 18L])])),
                HL.Seq(HL.Store(W8, addr1, HL.Op(IOr W64, [lit 0x80L; HL.Op(IAnd W64, [HL.Op(IShr W64, [HL.Var (Ident.gen cpVar); lit 12L]); lit 0x3FL])])),
                    HL.Seq(HL.Store(W8, addr2, HL.Op(IOr W64, [lit 0x80L; HL.Op(IAnd W64, [HL.Op(IShr W64, [HL.Var (Ident.gen cpVar); lit 6L]); lit 0x3FL])])),
                        HL.Seq(HL.Store(W8, addr3, HL.Op(IOr W64, [lit 0x80L; HL.Op(IAnd W64, [HL.Var (Ident.gen cpVar); lit 0x3FL])])),
                            lit 4L))))
        let encodeBody =
            HL.IfRawBool(HL.Op(ICmp(W64, Lt), [HL.Var (Ident.gen cpVar); lit 0x80L]),
                enc1,
                HL.IfRawBool(HL.Op(ICmp(W64, Lt), [HL.Var (Ident.gen cpVar); lit 0x800L]),
                    enc2,
                    HL.IfRawBool(HL.Op(ICmp(W64, Lt), [HL.Var (Ident.gen cpVar); lit 0x10000L]),
                        enc3,
                        enc4)))
        return (HL.Let([Ident.gen cpVar], cpImp, encodeBody), TInt64, e3)

    // ========================================================================
    // Arr module: high-level array operations
    // ========================================================================

    // Arr.open_: int64 → int64 (heap offset → absolute pointer)
    // Follows forwarding pointers (heap tag 7) so relocated arrays are transparent.
    | Call(None, mi, [arg]) when mi.Name = "open_" && mi.DeclaringType.Name = "Arr" ->
        let! (argImp, _, env') = child env arg
        let absVar = "__ao_a"
        let absExpr = runtimeBuiltin "heap_abs_from_ref" [argImp]
        // Loop to follow forwarding chain: while tag==7, read forwarding offset at +4
        let loopBody =
            HL.IfRawBool(HL.Op(ICmp(W64, Eq), [HL.Load(W8, LoadKind.stated ValueKind.Int, HL.Var (Ident.gen absVar)); HL.Lit(HL.LInt 7L)]),
                HL.Seq(
                    HL.Set(Ident.gen absVar,
                        HL.Op(IAdd W64, [
                            zext32To64 (fieldLoad (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsForwardingHeader>) "Forwarded" (HL.Op(IAdd W64, [HL.Var (Ident.gen absVar); HL.Lit(HL.LInt 4L)])));
                            runtimeBuiltin "HeapBase" []])),
                    HL.Continue 0),
                HL.Break(0, []))
        return (HL.Let([Ident.gen absVar], absExpr,
                   HL.Seq(HL.Loop(loopBody), HL.Var (Ident.gen absVar))), TInt64, env')

    // Arr.length: int64 → int64. Small arrays keep length in header bits 16-31.
    // The LargeArrayLengthSentinel (0xFFFF) there means the array is in the large
    // (flat 32-bit) layout, with the real length at LargeArrayLength (+4).
    | Call(None, mi, [arg]) when mi.Name = "length" && mi.DeclaringType.Name = "Arr" ->
        let! (argImp, _, env') = child env arg
        let aVar = Ident.gen "__arrlen_a"
        let aRef = HL.Var aVar
        let smallLen = HL.Op(IAnd W64, [HL.Op(IShrU W64, [headerWordLoad aRef; HL.Lit (HL.LInt 16L)]); HL.Lit (HL.LInt 0xFFFFL)])
        let largeLen = arrayIntLoad (HL.Op(IAdd W64, [aRef; HL.Lit (HL.LInt Js.QuoteLang.TypedPtr.Offsets.LargeArrayLength)]))
        let result =
            HL.Let([aVar], argImp,
                HL.IfRawBool(HL.Op(ICmp(W64, Eq), [smallLen; HL.Lit (HL.LInt Js.QuoteLang.TypedPtr.Offsets.LargeArrayLengthSentinel)]),
                      largeLen, smallLen))
        return (result, TInt64, env')

    // Arr.get: int64 -> int64 -> int64. Element base is ArrayData (small) or
    // LargeArrayData (large), discriminated by the length-field sentinel.
    | Call(None, mi, [aExpr; iExpr]) when mi.Name = "get" && mi.DeclaringType.Name = "Arr" ->
        let! (aImp, _, env') = child env aExpr
        let! (iImp, _, env'') = child env' iExpr
        let aId = freshIdent "__arr_get_a"
        let iId = freshIdent "__arr_get_i"
        let aRef = HL.Var aId
        let iRef = HL.Var iId
        let smallLen = HL.Op(IAnd W64, [HL.Op(IShrU W64, [headerWordLoad aRef; HL.Lit (HL.LInt 16L)]); HL.Lit (HL.LInt 0xFFFFL)])
        let elemBase =
            HL.IfRawBool(HL.Op(ICmp(W64, Eq), [smallLen; HL.Lit (HL.LInt Js.QuoteLang.TypedPtr.Offsets.LargeArrayLengthSentinel)]),
                  HL.Lit (HL.LInt Js.QuoteLang.TypedPtr.Offsets.LargeArrayData),
                  HL.Lit (HL.LInt Js.QuoteLang.TypedPtr.Offsets.ArrayData))
        let addr = HL.Op(IAdd W64, [aRef; HL.Op(IAdd W64, [elemBase; HL.Op(IMul W64, [iRef; HL.Lit (HL.LInt 4L)])])])
        return (HL.Let([aId], aImp, HL.Let([iId], iImp, fieldLoad (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsArrayElem>) "Value" addr)), TInt64, env'')

    // Arr.set: int64 → int64 → int64 → unit (store32 at offset 8 + i*4)
    | Call(None, mi, [aExpr; iExpr; vExpr]) when mi.Name = "set" && mi.DeclaringType.Name = "Arr" ->
        let! (aImp, _, env') = child env aExpr
        let! (iImp, _, env'') = child env' iExpr
        let! (vImp, _, env''') = child env'' vExpr
        let aId = freshIdent "__arr_set_a"
        let iId = freshIdent "__arr_set_i"
        let vId = freshIdent "__arr_set_v"
        let aRef = HL.Var aId
        let iRef = HL.Var iId
        let vRef = HL.Var vId
        let smallLen = HL.Op(IAnd W64, [HL.Op(IShrU W64, [headerWordLoad aRef; HL.Lit (HL.LInt 16L)]); HL.Lit (HL.LInt 0xFFFFL)])
        let elemBase =
            HL.IfRawBool(HL.Op(ICmp(W64, Eq), [smallLen; HL.Lit (HL.LInt Js.QuoteLang.TypedPtr.Offsets.LargeArrayLengthSentinel)]),
                  HL.Lit (HL.LInt Js.QuoteLang.TypedPtr.Offsets.LargeArrayData),
                  HL.Lit (HL.LInt Js.QuoteLang.TypedPtr.Offsets.ArrayData))
        let addr = HL.Op(IAdd W64, [aRef; HL.Op(IAdd W64, [elemBase; HL.Op(IMul W64, [iRef; HL.Lit (HL.LInt 4L)])])])
        return (HL.Let(
                   [aId],
                   aImp,
                   HL.Let(
                       [iId],
                       iImp,
                       HL.Let(
                           [vId],
                           vImp,
                           HL.Store(W32, addr, vRef)))),
                TInt64,
                env''')

    // Arr.setLength: int64 → int64 → unit (update upper 16 bits of header)
    | Call(None, mi, [aExpr; nExpr]) when mi.Name = "setLength" && mi.DeclaringType.Name = "Arr" ->
        let! (aImp, _, env') = child env aExpr
        let! (nImp, _, env'') = child env' nExpr
        // Bind both inputs once. `aExpr` is often `Arr.open_ arr`, which lowers to a
        // nontrivial forwarding-pointer walker. Reusing that tree directly in both the
        // load and the store makes the header update fragile and has been observed to
        // leave array length unchanged after push/pop.
        let aVar = Ident.gen "__arr_setlen_a"
        let nVar = Ident.gen "__arr_setlen_n"
        let aRef = HL.Var aVar
        let nRef = HL.Var nVar
        // Small layout: length in header bits 16-31. Large layout (sentinel set):
        // length is the full 32-bit field at LargeArrayLength (+4). Discriminate on
        // the current layout; promotion (small->large) is handled by push.
        let oldLow = HL.Op(IAnd W64, [headerWordLoad aRef; HL.Lit (HL.LInt 0xFFFFL)])
        let smallHeader = HL.Op(IOr W64, [oldLow; HL.Op(IShl W64, [nRef; HL.Lit (HL.LInt 16L)])])
        let smallStore = HL.Store(W32, aRef, smallHeader)
        let largeStore = HL.Store(W32, HL.Op(IAdd W64, [aRef; HL.Lit (HL.LInt Js.QuoteLang.TypedPtr.Offsets.LargeArrayLength)]), nRef)
        let curSmallLen = HL.Op(IShrU W64, [headerWordLoad aRef; HL.Lit (HL.LInt 16L)])
        return (HL.Let([aVar], aImp,
                   HL.Let([nVar], nImp,
                       HL.IfRawBool(HL.Op(ICmp(W64, Eq), [curSmallLen; HL.Lit (HL.LInt Js.QuoteLang.TypedPtr.Offsets.LargeArrayLengthSentinel)]),
                             largeStore, smallStore))), TInt64, env'')

    // Arr.create: int64 → int64 (alloc + write uniform header + capacity, return absolute ptr)
    | Call(None, mi, [countExpr]) when (mi.Name = "create" || mi.Name = "createRaw") && mi.DeclaringType.Name = "Arr" ->
        let arrayMagic = if mi.Name = "createRaw" then Js.QuoteLang.TypedPtr.Offsets.RawPayloadMagic else 0x42L
        let! (countImp, _, env') = child env countExpr
        let v = Ident.gen "__arr_alloc"
        let countVar = Ident.gen "__arr_count"
        let countRef = HL.Var countVar
        let cap =
            HL.IfRawBool(
                HL.Op(ICmp(W64, Eq), [countRef; HL.Lit (HL.LInt 0L)]),
                HL.Lit (HL.LInt 4L),
                countRef)
        let capSmi = HL.Op(IOr W64, [HL.Op(IShl W64, [cap; HL.Lit (HL.LInt 3L)]); HL.Lit (HL.LInt 1L)])
        let sentinel = Js.QuoteLang.TypedPtr.Offsets.LargeArrayLengthSentinel
        let vRef = HL.Var v
        let smallBytes =
            HL.Op(IAnd W64,
                [HL.Op(IAdd W64,
                    [HL.Op(IAdd W64, [HL.Lit (HL.LInt 8L); HL.Op(IMul W64, [cap; HL.Lit (HL.LInt 4L)])])
                     HL.Lit (HL.LInt 7L)])
                 HL.Lit (HL.LInt -8L)])
        let largeBytes =
            HL.Op(IAnd W64,
                [HL.Op(IAdd W64,
                    [HL.Op(IAdd W64,
                        [HL.Lit (HL.LInt Js.QuoteLang.TypedPtr.Offsets.LargeArrayData)
                         HL.Op(IMul W64, [cap; HL.Lit (HL.LInt 4L)])])
                     HL.Lit (HL.LInt 7L)])
                 HL.Lit (HL.LInt -8L)])
        let isLarge = HL.Op(ICmp(W64, Ge), [countRef; HL.Lit (HL.LInt sentinel)])
        let allocBytes = HL.IfRawBool(isLarge, largeBytes, smallBytes)
        // Small: header = tag(4)|magic(0x42<<8)|(count<<16); companion@+4 = capSmi.
        let smallHeader = HL.Op(IOr W64, [HL.Lit (HL.LInt (4L ||| (arrayMagic <<< 8))); HL.Op(IShl W64, [countRef; HL.Lit (HL.LInt 16L)])])
        let smallInit =
            HL.Seq(HL.Store(W32, vRef, smallHeader),
                HL.Seq(HL.Store(W32, HL.Op(IAdd W64, [vRef; HL.Lit (HL.LInt 4L)]), capSmi), vRef))
        // Large (count >= sentinel): header length bits = sentinel; full len32@+4,
        // raw capacity@+8, map ref@+12, elements at LargeArrayData.
        let largeHeader = HL.Lit (HL.LInt (4L ||| (arrayMagic <<< 8) ||| (sentinel <<< 16)))
        let largeInit =
            HL.Seq(HL.Store(W32, vRef, largeHeader),
                HL.Seq(HL.Store(W32, HL.Op(IAdd W64, [vRef; HL.Lit (HL.LInt Js.QuoteLang.TypedPtr.Offsets.LargeArrayLength)]), countRef),
                HL.Seq(HL.Store(W32, HL.Op(IAdd W64, [vRef; HL.Lit (HL.LInt Js.QuoteLang.TypedPtr.Offsets.LargeArrayCapacity)]), cap),
                HL.Seq(HL.Store(W32, HL.Op(IAdd W64, [vRef; HL.Lit (HL.LInt Js.QuoteLang.TypedPtr.Offsets.LargeArrayMapRef)]), HL.Lit (HL.LInt 0L)), vRef))))
        return (HL.Let([countVar], countImp,
                   HL.Let([v], runtimeBuiltin "AllocBytes"
                                   [allocBytes; HL.Lit (HL.LInt Js.QuoteLang.TypedPtr.PrebuiltRangeError.InvalidArrayLength)],
                       HL.IfRawBool(isLarge, largeInit, smallInit))), TInt64, env')

    // Arr.finish: int64 → int64 (reserve capacity, bump alloc, return offset)
    // Only bumps alloc pointer forward — never backward.  This prevents arr_push
    // from overwriting objects allocated after the array.
    | Call(None, mi, [aExpr]) when mi.Name = "finish" && mi.DeclaringType.Name = "Arr" ->
        let! (aImp, _, env') = child env aExpr
        let aVar = Ident.gen "__arrfin_a"
        let curVar = Ident.gen "__arrfin_cur"
        let aRef = HL.Var aVar
        let sentinel = Js.QuoteLang.TypedPtr.Offsets.LargeArrayLengthSentinel
        let smallLen16 = HL.Op(IAnd W64, [HL.Op(IShrU W64, [headerWordLoad aRef; HL.Lit (HL.LInt 16L)]); HL.Lit (HL.LInt 0xFFFFL)])
        let isLarge = HL.Op(ICmp(W64, Eq), [smallLen16; HL.Lit (HL.LInt sentinel)])
        // Small layout: len in bits 16-31, capacity (smi) @+4, elements @+8.
        let len = HL.Op(IShrU W64, [headerWordLoad aRef; HL.Lit (HL.LInt 16L)])
        let capRaw = HL.Load(W32, LoadKind.stated ValueKind.Int, HL.Op(IAdd W64, [aRef; HL.Lit (HL.LInt 4L)]))
        let capValue = HL.Op(IShr W64, [capRaw; HL.Lit (HL.LInt 3L)])
        let hasCap = HL.Op(ICmp(W64, Eq), [HL.Op(IAnd W64, [capRaw; HL.Lit (HL.LInt 7L)]); HL.Lit (HL.LInt 1L)])
        let capBeatsLen = HL.Op(ICmp(W64, Gt), [capValue; len])
        let reserveLen = HL.IfRawBool(HL.Op(IAnd W64, [hasCap; capBeatsLen]), capValue, len)
        let smallTotal = HL.Op(IAdd W64, [HL.Lit (HL.LInt 8L); HL.Op(IMul W64, [reserveLen; HL.Lit (HL.LInt 4L)])])
        // Large layout: len32 @+4, capacity (raw) @+8, map ref @+12,
        // elements at LargeArrayData.
        let largeLen = arrayIntLoad (HL.Op(IAdd W64, [aRef; HL.Lit (HL.LInt Js.QuoteLang.TypedPtr.Offsets.LargeArrayLength)]))
        let largeCap = arrayIntLoad (HL.Op(IAdd W64, [aRef; HL.Lit (HL.LInt Js.QuoteLang.TypedPtr.Offsets.LargeArrayCapacity)]))
        let largeReserve = HL.IfRawBool(HL.Op(ICmp(W64, Gt), [largeCap; largeLen]), largeCap, largeLen)
        let largeTotal = HL.Op(IAdd W64, [HL.Lit (HL.LInt Js.QuoteLang.TypedPtr.Offsets.LargeArrayData); HL.Op(IMul W64, [largeReserve; HL.Lit (HL.LInt 4L)])])
        let total = HL.IfRawBool(isLarge, largeTotal, smallTotal)
        let aligned = HL.Op(IAnd W64, [HL.Op(IAdd W64, [total; HL.Lit (HL.LInt 7L)]); HL.Lit (HL.LInt -8L)])
        let newEnd = HL.Op(IAdd W64, [aRef; aligned])
        // (AllocPtrSet ignores the end of an array in old space.)
        let bump = HL.Let([curVar], runtimeBuiltin "AllocPtr" [],
            HL.IfRawBool(HL.Op(ICmp(W64, Gt), [newEnd; HL.Var curVar]),
                runtimeBuiltin "AllocPtrSet" [newEnd],
                HL.Lit(HL.LInt 0L)))
        let offset = heapRefOfAddress aRef
        return (HL.Let([aVar], aImp, HL.Seq(bump, offset)), TInt64, env')

    // Arr.copy: dst dstIdx src srcIdx len → unit (element copy loop, 32-bit elements)
    | Call(None, mi, [dstExpr; dstIdxExpr; srcExpr; srcIdxExpr; lenExpr])
        when mi.Name = "copy" && mi.DeclaringType.Name = "Arr" ->
        let! (dstImp, _, e1) = child env dstExpr
        let! (dstIdxImp, _, e2) = child e1 dstIdxExpr
        let! (srcImp, _, e3) = child e2 srcExpr
        let! (srcIdxImp, _, e4) = child e3 srcIdxExpr
        let! (lenImp, _, e5) = child e4 lenExpr
        let iVar = "__arrcopy_i"
        let endVar = "__arrcopy_len"
        let srcVar = "__arrcopy_src"
        let dstVar = "__arrcopy_dst"
        let sBaseVar = "__arrcopy_sbase"
        let dBaseVar = "__arrcopy_dbase"
        let srcRef = HL.Var (Ident.gen srcVar)
        let dstRef = HL.Var (Ident.gen dstVar)
        let sentinel = Js.QuoteLang.TypedPtr.Offsets.LargeArrayLengthSentinel
        // Each side's element base is ArrayData (small) or LargeArrayData
        // (large), per its own sentinel.
        let baseOf (r: HL.Expr) =
            HL.IfRawBool(HL.Op(ICmp(W64, Eq), [HL.Op(IAnd W64, [HL.Op(IShrU W64, [headerWordLoad r; HL.Lit (HL.LInt 16L)]); HL.Lit (HL.LInt 0xFFFFL)]); HL.Lit (HL.LInt sentinel)]),
                  HL.Lit (HL.LInt Js.QuoteLang.TypedPtr.Offsets.LargeArrayData),
                  HL.Lit (HL.LInt Js.QuoteLang.TypedPtr.Offsets.ArrayData))
        let srcAddr = HL.Op(IAdd W64, [srcRef; HL.Op(IAdd W64, [HL.Var (Ident.gen sBaseVar); HL.Op(IMul W64, [HL.Op(IAdd W64, [srcIdxImp; HL.Var (Ident.gen iVar)]); HL.Lit (HL.LInt 4L)])])])
        let dstAddr = HL.Op(IAdd W64, [dstRef; HL.Op(IAdd W64, [HL.Var (Ident.gen dBaseVar); HL.Op(IMul W64, [HL.Op(IAdd W64, [dstIdxImp; HL.Var (Ident.gen iVar)]); HL.Lit (HL.LInt 4L)])])])
        let copyOne = HL.Store(W32, dstAddr, fieldLoad (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsArrayElem>) "Value" srcAddr)
        let loopBody =
            HL.IfRawBool(HL.Op(ICmp(W64, Lt), [HL.Var (Ident.gen iVar); HL.Var (Ident.gen endVar)]),
                HL.Seq(copyOne,
                    HL.Seq(HL.Set(Ident.gen iVar, HL.Op(IAdd W64, [HL.Var (Ident.gen iVar); HL.Lit (HL.LInt 1L)])),
                        HL.Continue 0)),
                HL.Break(0, []))
        return (HL.Let([Ident.gen srcVar], srcImp,
                   HL.Let([Ident.gen dstVar], dstImp,
                       HL.Let([Ident.gen sBaseVar], baseOf srcRef,
                           HL.Let([Ident.gen dBaseVar], baseOf dstRef,
                               HL.Let([Ident.gen iVar], HL.Lit (HL.LInt 0L),
                                   HL.Let([Ident.gen endVar], lenImp,
                                       HL.Loop(loopBody))))))), TInt64, e5)

    // ========================================================================
    // Num module: HeapNumber operations
    // ========================================================================

    // Num.create: int64 → int64 (alloc 16 bytes, write uniform header + bits, return offset)
    | Call(None, mi, [bitsExpr]) when mi.Name = "create" && mi.DeclaringType.Name = "Num" ->
        let! (bitsImp, _, env') = child env bitsExpr
        let v = "__num_alloc"
        let storeHeader = HL.Store(W32, HL.Var (Ident.gen v), HL.Lit (HL.LInt 0x4200L))  // uniform header: tag=0, magic=0x42, slotCount=0
        let storeBits = HL.Store(W64, HL.Op(IAdd W64, [HL.Var (Ident.gen v); HL.Lit (HL.LInt 4L)]), bitsImp)
        let bump = runtimeBuiltin "AllocPtrSet" [HL.Op(IAdd W64, [HL.Var (Ident.gen v); HL.Lit (HL.LInt 16L)])]
        let offset = heapRefOfAddress (HL.Var (Ident.gen v))
        return (HL.Let([Ident.gen v], runtimeBuiltin "AllocPtr" [],
                   HL.Seq(storeHeader, HL.Seq(storeBits, HL.Seq(bump, offset)))), TInt64, env')

    // Num.bits: int64 → int64 (load64 at offset 4)
    | Call(None, mi, [arg]) when mi.Name = "bits" && mi.DeclaringType.Name = "Num" ->
        let! (argImp, _, env') = child env arg
        return (HL.Load(W64, LoadKind.stated ValueKind.Int, HL.Op(IAdd W64, [argImp; HL.Lit (HL.LInt 4L)])), TInt64, env')

    // ========================================================================
    // Float module: SSE float intrinsics (markers compiled to inline SSE)
    // ========================================================================

    // Unary float ops: sqrt, sin, cos, tan, log, log2, log10, exp, cbrt, fromInt, toInt
    | Call(None, mi, [arg]) when mi.DeclaringType <> null && mi.DeclaringType.Name = "Float" ->
        let! (argImp, _, env') = child env arg
        let intr = match mi.Name with
                   | "sqrt" -> FloatSqrt | "sin" -> FloatSin | "cos" -> FloatCos
                   | "tan" -> FloatTan | "log" -> FloatLog | "log2" -> FloatLog2
                   | "log10" -> FloatLog10 | "exp" -> FloatExp | "cbrt" -> FloatCbrt
                   | "asin" -> FloatAsin | "acos" -> FloatAcos | "atan" -> FloatAtan
                   | "sinh" -> FloatSinh | "cosh" -> FloatCosh | "tanh" -> FloatTanh
                   | "log1p" -> FloatLog1p | "expm1" -> FloatExpm1
                   | "asinh" -> FloatAsinh | "acosh" -> FloatAcosh | "atanh" -> FloatAtanh
                   | "fromInt" -> FloatFromInt | "toInt" -> FloatToInt
                   | _ -> failwithf "Unknown Float method: %s" mi.Name
        return (HL.Intrinsic(intr, [argImp]), TInt64, env')

    // Binary float ops: pow, atan2, hypot, add, sub, mul, div, cmp
    | Call(None, mi, [arg1; arg2]) when mi.DeclaringType <> null && mi.DeclaringType.Name = "Float" ->
        let! (arg1Imp, _, env') = child env arg1
        let! (arg2Imp, _, env'') = child env' arg2
        let intr = match mi.Name with
                   | "pow" -> FloatPow | "atan2" -> FloatAtan2 | "hypot" -> FloatHypot
                   | "add" -> FloatAdd | "sub" -> FloatSub | "mul" -> FloatMul | "div" -> FloatDiv
                   | "cmp" -> FloatCmp
                   | _ -> failwithf "Unknown binary Float method: %s" mi.Name
        return (HL.Intrinsic(intr, [arg1Imp; arg2Imp]), TInt64, env'')

    // ========================================================================
    // Lambda and Application (local helper functions)
    // ========================================================================

    // Lambda: fun x -> body
    | Lambda _ ->
        let nextEnv, reversed, body = bindAnonymousParameters matches.Literals env expr
        let! compiled, _, _ = child nextEnv body
        let fn = (compiled, reversed) ||> List.fold (fun inner id -> HL.Lambda(HL.Params.plain [id], None, inner))
        return fn, TInt64, env

    // Application: f x (collect all args for nested applications)
    | Application(_, _) ->
        let func, args = collectAppArgs expr
        match tryApplyQuotationFunctionArgs matches.PromoteHelpers matches.Literals func args with
        | Some applied ->
            return! lowerApplied matches env applied
        | _ ->
            let! compiledArgs = arguments args
            match view func with
            | Var v ->
                return (HL.PlainClosureCall(HL.Var (identForVar env v), compiledArgs), TInt64, env)
            | _ ->
                let! (funcImp, _, _) = child env func
                return (HL.PlainClosureCall(funcImp, compiledArgs), TInt64, env)

    // ========================================================================
    // For loops: for i = start to end_ do body
    // ========================================================================
    | ForIntegerRangeLoop(var, startExpr, endExpr, body) ->
        let! (startImp, startTy, env') = child env startExpr
        let! (endImp, _, env'') = child env' endExpr
        let varTy = typeToTracked var.Type
        let env''', loopVarId = bindVar env'' var varTy
        let! (bodyImp, _, _) = child env''' body
        let endVarId = freshIdent (sprintf "__end_%s" var.Name)
        let w = inferWidth varTy varTy
        // let i = start in let __end = end_ in loop { if i <= __end then { body; i := i + 1; continue } else break }
        let loopBody =
            HL.IfRawBool(
                HL.Op(ICmp(w, Le), [HL.Var loopVarId; HL.Var endVarId]),
                HL.Seq(bodyImp,
                    HL.Seq(HL.Set(loopVarId, HL.Op(IAdd w, [HL.Var loopVarId; HL.Lit (HL.LInt 1L)])),
                        HL.Continue 0)),
                HL.Break(0, []))
        return (HL.Let([loopVarId], startImp,
                   HL.Let([endVarId], endImp,
                       HL.Loop(loopBody))), TInt64, env'')

    // ========================================================================
    // LetRecursive: let rec f x = ... and g y = ... in body
    // ========================================================================
    | LetRecursive(bindings, body) -> return! lowerGroup matches env bindings body

    // Sequential: expr1; expr2 (evaluate first for side effects, return second)
    | Sequential(first, second) ->
        let rec parts curEnv lastType acc remaining = lower {
            match remaining with
            | [] -> return acc, lastType, curEnv
            | part :: rest ->
                let! next, typ, nextEnv = child curEnv part
                return! parts nextEnv typ (HL.Seq(acc, next)) rest
        }
        match flattenSequential expr with
        | head :: rest ->
            let! first, typ, nextEnv = child env head
            return! parts nextEnv typ first rest
        | [] -> return HL.Lit(HL.LInt 0L), TInt64, env

    // ========================================================================
    // Statement-like patterns (return unit/TInt64)
    // ========================================================================

    // While loop: while cond do body
    | WhileLoop(cond, body) ->
        let! (condImp, _, env') = child env cond
        let! (bodyImp, _, _) = child env' body
        // while cond do body → loop { if cond then { body; continue } else break }
        return (HL.Loop(HL.IfRawBool(condImp, HL.Seq(bodyImp, HL.Continue 0), HL.Break(0, []))), TInt64, env')

    // Mutable variable assignment: x <- value
    | VarSet(var, value) when not (Map.containsKey var matches.Literals.Bindings) ->
        let! (valueImp, _, env') = child env value
        // Set mutates var, returns the assigned value, sequence with unit
        return (HL.Seq(HL.Set(identForVar env var, valueImp), HL.Lit(HL.LInt 0L)), TInt64, env')

    // Store to struct field: obj.Field <- value
    | PropertySet(Some objExpr, propInfo, [], valueExpr) ->
        let! (objImp, objType, env') = child env objExpr
        let! (valueImp, _, env'') = child env' valueExpr
        match objType with
        | TStructPtr layout ->
            let fieldName = propInfo.Name
            match findField layout fieldName with
            | Some field ->
                let fieldSize = layoutSize field.Type
                let storeWidth = match fieldSize with
                                 | 1 -> W8
                                 | 4 -> W32
                                 | 8 -> W64
                                 | _ -> W64
                let ptr = if field.Offset = 0 then objImp
                          else HL.Op(IAdd W64, [objImp; HL.Lit (HL.LInt (int64 field.Offset))])
                // Store expression - bind result to _ to discard
                let storeExpr = HL.Store(storeWidth, ptr, valueImp)
                return (HL.Let([Ident.gen "_"], storeExpr, HL.Lit(HL.LInt 0L)), TInt64, env'')
            | None ->
                return failwithf "Field '%s' not found in struct '%s'" fieldName layout.Name
        | _ ->
            return failwithf "Cannot assign to field on non-struct type"

    // Store to array element: arr.[i] <- value
    | Call(None, mi, [arrExpr; idxExpr; valueExpr]) when mi.Name = "SetArray" ->
        let! (arrImp, arrType, env') = child env arrExpr
        let! (idxImp, _, env'') = child env' idxExpr
        let! (valueImp, _, env''') = child env'' valueExpr
        match arrType with
        | TArrayPtr elemLayout ->
            let elemSize = layoutSize elemLayout
            let storeWidth = match elemSize with
                             | 1 -> W8
                             | 4 -> W32
                             | 8 -> W64
                             | _ -> W64
            let addr = if elemSize = 1 then HL.Op(IAdd W64, [arrImp; idxImp])
                       else HL.Op(IAdd W64, [arrImp; HL.Op(IMul W64, [idxImp; HL.Lit (HL.LInt (int64 elemSize))])])
            let storeExpr = HL.Store(storeWidth, addr, valueImp)
            return (HL.Let([Ident.gen "_"], storeExpr, HL.Lit(HL.LInt 0L)), TInt64, env''')
        | _ ->
            return failwithf "Cannot index non-array type"

    // Typed pointer store functions
    // store: Ptr<'T> -> 'T -> unit (store through pointer)
    // Also matches: p *<- v (op_MultiplyLessMinus)
    | Call(None, mi, [ptrExpr; valueExpr]) when mi.Name = "store" || mi.Name = "op_MultiplyLessMinus" ->
        let! (ptrImp, ptrType, env') = child env ptrExpr
        let! (valueImp, _, env'') = child env' valueExpr
        // Get element type from generic arg
        let elemType = mi.GetGenericArguments().[0]
        let elemLayout = typeToLayout elemType
        let elemSize = layoutSize elemLayout
        let storeWidth = match elemSize with
                         | 1 -> W8
                         | 4 -> W32
                         | 8 -> W64
                         | _ -> W64
        let storeExpr = HL.Store(storeWidth, ptrImp, valueImp)
        return (HL.Let([Ident.gen "_"], storeExpr, HL.Lit(HL.LInt 0L)), TInt64, env'')

    // modify: Ptr<'T> -> ('T -> 'T) -> unit (load, apply f, store)
    | Call(None, mi, [ptrExpr; funcExpr]) when mi.Name = "modify" ->
        let! (ptrImp, ptrType, env') = child env ptrExpr
        // Get element type from generic arg
        let elemType = mi.GetGenericArguments().[0]
        let elemLayout = typeToLayout elemType
        let elemSize = layoutSize elemLayout
        let width = match elemSize with
                    | 1 -> W8
                    | 4 -> W32
                    | 8 -> W64
                    | _ -> W64
        // Load current value
        let loadExpr = HL.Load(width, pointeeLoadKind ptrType elemLayout width, ptrImp)
        // Apply function (inline the lambda body with substitution)
        let v, body =
            match funcExpr with
            | Lambda(v, body) -> v, body
            | _ -> failwithf "Expected lambda for modify operator"
        let bodyEnv, valueId = bindVar env' v TInt64
        let! bodyImp, _, _ = child bodyEnv body
        let newValueExpr = HL.Let([valueId], loadExpr, bodyImp)
        // Store new value
        let storeExpr = HL.Let([Ident.gen "_newVal"], newValueExpr,
                            HL.Store(width, ptrImp, HL.Var (Ident.gen "_newVal")))
        return (HL.Let([Ident.gen "_"], storeExpr, HL.Lit(HL.LInt 0L)), TInt64, env')

    | _ -> return failwithf "Unsupported expression in typed quotation: %A" expr
}

and private lowerLet valueScope env var value field body : Lowering<ExprResult> = lower {
    let extractDerefPtr expr =
        match expr with
        // Direct deref call
        | Call(None, mi, [ptrExpr]) when mi.Name = "deref" ->
            Some (ptrExpr, mi.GetGenericArguments().[0])
        // Piped: ptr |> deref
        | Call(None, mi, [ptrExpr; Lambda(_, Call(None, derefMi, _))])
            when mi.Name = "op_PipeRight" && derefMi.Name = "deref" ->
            Some (ptrExpr, derefMi.GetGenericArguments().[0])
        | _ -> None
    let dereference =
        match field with
        | Some info -> extractDerefPtr value |> Option.map (fun ptr -> info, ptr)
        | None -> None
    match dereference with
    | Some((fi: FieldInfo), (ptrExpr, structType)) ->
        let! (ptrImp, _, env') = lowerExpr valueScope env ptrExpr
        let structLayout = getStructLayout structType
        match findField structLayout fi.Name with
        | Some field ->
            let addr = if field.Offset = 0 then ptrImp
                       else HL.Op(IAdd W64, [ptrImp; HL.Lit (HL.LInt (int64 field.Offset))])
            let fieldSize = layoutSize field.Type
            let loadWidth = match fieldSize with
                            | 1 -> W8
                            | 4 -> W32
                            | 8 -> W64
                            | _ -> W64
            let resultType = match fieldSize with
                             | 1 -> TInt8
                             | 4 -> TInt32
                             | _ -> TInt64
            return (HL.Load(loadWidth, LoadKind.stated field.Kind, addr), resultType, env')
        | None -> return failwithf "Field '%s' not found in struct '%s'" fi.Name structLayout.Name
    | None ->
        let! valueImp, valueType, next = lowerExpr valueScope env value
        let bodyEnv, id = bindVar next var valueType
        let! bodyImp, bodyType, _ = body bodyEnv
        return HL.Let([id], valueImp, bodyImp), bodyType, next
}

and private lowerApplied matches env (bindings, (result, resultVars)) : Lowering<ExprResult> =
    let rec descend env remaining = lower {
        match remaining with
        | [] -> return! lowerExpr (withLiterals matches resultVars) env result
        | (v, (value, vars)) :: rest ->
            let field =
                match rest, result with
                | [], FieldGet(Some(Var receiver), fi) when receiver = v && not (Map.containsKey v resultVars.Bindings) -> Some fi
                | _ -> None
            return! lowerLet (withLiterals matches vars) env v value field (fun bodyEnv -> descend bodyEnv rest)
    }
    descend env bindings

and private lowerGroup matches env bindings body : Lowering<ExprResult> = lower {
    let rec peel acc = function
        | Lambda(p, b) -> peel (p :: acc) b
        | b -> List.rev acc, b
    let mutable groupEnv = env
    let parts = bindings |> List.map (fun ((v: Var), lambda) ->
        let parameters, funcBody = peel [] lambda
        // The declared function type already carries the result type. Asking
        // FSharp.Core for funcBody.Type would walk its applications and lambdas.
        let resultType = (v.Type, parameters) ||> List.fold (fun ty _ -> snd (FSharpType.GetFunctionElements ty))
        let id =
            match valueKindOfType resultType with
            | Some kind -> Ident.genStated v.Name kind
            | None -> Ident.gen v.Name
        groupEnv <- { bindVarWithId groupEnv v TInt64 id with Functions = groupEnv.Functions.Add id }
        v, id, parameters, funcBody)
    let! functions = parts |> mapLower (fun (v, id, parameters, funcBody) -> lower {
        let bodyEnv, hlParams = bindFunctionParams groupEnv v parameters
        let! compiled, _, _ = lowerExpr matches bodyEnv funcBody
        return id, hlParams, None, compiled
    })
    let! main, typ, _ = lowerExpr matches groupEnv body
    return HL.LetRec(functions, main), typ, env
}

// ============================================================================
// JsVal/HeapVal Pattern Matching Compilation
// ============================================================================

// Tag constants for JsVal (3 low bits) — use Tag module from Js.IR.Types
// Tag constants for HeapVal (header byte) — use HeapTag module from Js.IR.Types

and private caseBindingFromUnion (vars: Literals) caseName index expr =
    match expr with
    | NewUnionCase(uci, args) when uci.Name = caseName ->
        let argument =
            match index, args with
            | None, [arg] -> Some arg
            | Some i, _ when i < args.Length -> Some args.[i]
            | _ -> None
        match argument |> Option.map (literalView vars) with Some(Var v) -> v.Name | _ -> "_"
    | _ -> "_"

and private caseBinding vars cond caseName index =
    match cond with
    | SpecificCall specificCallTemplateEq (_, _, [_; right]) -> caseBindingFromUnion vars caseName index right
    | Call(None, mi, [_; right]) when mi.Name = "op_Equality" -> caseBindingFromUnion vars caseName index right
    | _ -> "_"

/// Compile a JsVal match expression
/// Converts: match jsVal x with | Null -> e1 | Undefined -> e2 | Bool b -> e3 | Smi n -> e4 | Heap p -> e5
/// To: let tag = x &&& 7 in if tag = 2 then e1 elif tag = 3 then e2 elif (tag &&& 6) = 4 then e3 elif tag = 1 then e4 else e5
and private lowerJsValMatch matches (env: TypeEnv) (expr: Expr) : Lowering<ExprResult> = lower {
    requireRawMemory "jsVal match"
    // First, extract the target variable from the match
    let targetVar =
        match extractMatchTarget expr |> Option.map (literalView matches.Literals) with
        | Some (Var v) -> v.Name
        | Some e -> failwithf "JsVal match target must be a variable, got: %A" e
        | None -> failwith "Could not extract JsVal match target"

    // Now compile the cascading if-else to a tag-based switch
    let targetId = identForName env targetVar
    let tagExpr = HL.Op(IAnd W64, [HL.Var targetId; HL.Lit (HL.LInt Tag.Mask)])
    return! lowerJsValCases matches env targetVar targetId tagExpr expr
}

and private lowerJsValCases matches (env: TypeEnv) (targetVar: string) (targetId: Ident.Ident) (tagExpr: HL.Expr) (expr: Expr) : Lowering<ExprResult> = lower {
    match expr with
    | IfThenElse(cond, thenBranch, elseBranch) ->
        // Check what case this condition represents
        match detectJsValCase cond with
        | Some "Null" ->
            let! (thenImp, _, env') = lowerExpr matches env thenBranch
            let! (elseImp, _, _) = lowerJsValCases matches env targetVar targetId tagExpr elseBranch
            // tag = 2 (Null)
            let cmp = HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt Tag.Null)])
            return (HL.IfRawBool(cmp, thenImp, elseImp), TInt64, env')
        | Some "Undefined" ->
            let! (thenImp, _, env') = lowerExpr matches env thenBranch
            let! (elseImp, _, _) = lowerJsValCases matches env targetVar targetId tagExpr elseBranch
            // tag = 3 (Undefined)
            let cmp = HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt Tag.Undefined)])
            return (HL.IfRawBool(cmp, thenImp, elseImp), TInt64, env')
        | Some "Bool" ->
            // Extract bound variable for boolean value
            let boolVar = caseBinding matches.Literals cond "Bool" None
            // Bool case: tag is 4 (false) or 5 (true), check (tag &&& 6) = 4
            let isBool = HL.Op(ICmp(W64, Eq), [HL.Op(IAnd W64, [tagExpr; HL.Lit (HL.LInt (Tag.False ||| Tag.True))]); HL.Lit (HL.LInt Tag.False)])
            // Bind bool value: (tag &&& 1) = 1 means true
            let boolValue = HL.Op(IAnd W64, [tagExpr; HL.Lit (HL.LInt 1L)])
            let env', boolId = bindName env boolVar TInt64
            let! (thenImp, _, env'') = lowerExpr matches env' thenBranch
            let! (elseImp, _, _) = lowerJsValCases matches env targetVar targetId tagExpr elseBranch
            return (HL.IfRawBool(isBool, HL.Let([boolId], boolValue, thenImp), elseImp), TInt64, env'')
        | Some "Smi" ->
            // Extract bound variable for Smi value
            let smiVar = caseBinding matches.Literals cond "Smi" None
            // Smi case: tag = 1
            let isSmi = HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt Tag.Smi)])
            // Bind Smi value: value >>> 3
            let smiValue = HL.Op(IShr W64, [HL.Var targetId; HL.Lit (HL.LInt 3L)])
            let env', smiId = bindName env smiVar TInt32
            let! (thenImp, _, env'') = lowerExpr matches env' thenBranch
            let! (elseImp, _, _) = lowerJsValCases matches env targetVar targetId tagExpr elseBranch
            return (HL.IfRawBool(isSmi, HL.Let([smiId], smiValue, thenImp), elseImp), TInt64, env'')
        | Some "Heap" ->
            // Extract bound variable for heap pointer
            let heapVar = caseBinding matches.Literals cond "Heap" None
            // Heap case: tag = 0 and value != 0
            let isHeap = HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt Tag.Heap)])
            let notZero = HL.Op(ICmp(W64, Ne), [HL.Var targetId; HL.Lit (HL.LInt 0L)])
            let isValidHeap = HL.Op(IAnd W64, [isHeap; notZero])
            // Bind heap pointer: convert offset to absolute address (offset + heapBase)
            let absPtr = HL.Op(IAdd W64, [HL.Var targetId; runtimeBuiltin "HeapBase" []])
            let env', heapId = bindName env heapVar TInt64
            let! (thenImp, _, env'') = lowerExpr matches env' thenBranch
            let! (elseImp, _, _) = lowerJsValCases matches env targetVar targetId tagExpr elseBranch
            return (HL.IfRawBool(isValidHeap, HL.Let([heapId], absPtr, thenImp), elseImp), TInt64, env'')
        | _ ->
            // Unknown case - treat as default
            return! lowerExpr matches env thenBranch
    | _ ->
        // Default case (or non-matching expression)
        return! lowerExpr matches env expr
}

and detectJsValCase (cond: Expr) : string option =
    // Look for patterns like: jsVal x = Null, jsVal x = Bool b, etc.
    match cond with
    | SpecificCall specificCallTemplateEq (_, _, [left; right]) ->
        detectCaseFromUnion right
    | Call(None, mi, [left; right]) when mi.Name = "op_Equality" ->
        detectCaseFromUnion right
    | _ -> None

and detectCaseFromUnion (expr: Expr) : string option =
    match expr with
    | NewUnionCase(uci, _) -> Some uci.Name
    | _ -> None

and extractBoundVar cond caseName = caseBinding noLiterals cond caseName None
and extractVarFromUnion expr caseName = caseBindingFromUnion noLiterals caseName None expr

/// Compile a HeapVal match expression
/// Converts: match heapVal p with | Number n -> e1 | String(len, s) -> e2 | ...
/// To: let tag = load8(p) in if tag = 0 then e1 elif tag = 1 then e2 ...
and private lowerHeapValMatch matches (env: TypeEnv) (expr: Expr) : Lowering<ExprResult> = lower {
    requireRawMemory "heapVal match"
    // Extract the target pointer variable
    let targetVar =
        match extractMatchTarget expr |> Option.map (literalView matches.Literals) with
        | Some (Var v) -> v.Name
        | Some e -> failwithf "HeapVal match target must be a variable, got: %A" e
        | None -> failwith "Could not extract HeapVal match target"

    // Load the header tag byte
    let targetId = identForName env targetVar
    let tagExpr = HL.Load(W8, LoadKind.stated ValueKind.Int, HL.Var targetId)
    return! lowerHeapValCases matches env targetVar targetId tagExpr expr
}

and private lowerHeapValCases matches (env: TypeEnv) (targetVar: string) (targetId: Ident.Ident) (tagExpr: HL.Expr) (expr: Expr) : Lowering<ExprResult> = lower {
    match expr with
    | IfThenElse(cond, thenBranch, elseBranch) ->
        match detectHeapValCase cond with
        | Some "Number" ->
            let ptrVar = caseBinding matches.Literals cond "Number" (Some 0)
            let isNumber = HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt HeapTag.Number)])
            let env', ptrId = bindName env ptrVar TPtr
            let! (thenImp, _, env'') = lowerExpr matches env' thenBranch
            let! (elseImp, _, _) = lowerHeapValCases matches env targetVar targetId tagExpr elseBranch
            return (HL.IfRawBool(isNumber, HL.Let([ptrId], HL.Var targetId, thenImp), elseImp), TInt64, env'')
        | Some "String" ->
            let lenVar = caseBinding matches.Literals cond "String" (Some 0)
            let ptrVar = caseBinding matches.Literals cond "String" (Some 1)
            let isString = HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt HeapTag.String)])
            // Load length from header (offset 4, 32-bit)
            let lenExpr = HL.Load(W32, LoadKind.stated ValueKind.Int, HL.Op(IAdd W64, [HL.Var targetId; HL.Lit (HL.LInt 4L)]))
            let env', ptrId = bindName env ptrVar TPtr
            let env', lenId = bindName env' lenVar TInt32
            let! (thenImp, _, env'') = lowerExpr matches env' thenBranch
            let! (elseImp, _, _) = lowerHeapValCases matches env targetVar targetId tagExpr elseBranch
            return (HL.IfRawBool(isString, HL.Let([lenId], lenExpr, HL.Let([ptrId], HL.Var targetId, thenImp)), elseImp), TInt64, env'')
        | Some "Object" ->
            let shapeVar = caseBinding matches.Literals cond "Object" (Some 0)
            let ptrVar = caseBinding matches.Literals cond "Object" (Some 1)
            let isObject = HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt HeapTag.Object)])
            // Load shapeId from header (offset 4, 32-bit)
            let shapeExpr = HL.Load(W32, LoadKind.stated ValueKind.Int, HL.Op(IAdd W64, [HL.Var targetId; HL.Lit (HL.LInt 4L)]))
            let env', ptrId = bindName env ptrVar TPtr
            let env', shapeId = bindName env' shapeVar TInt32
            let! (thenImp, _, env'') = lowerExpr matches env' thenBranch
            let! (elseImp, _, _) = lowerHeapValCases matches env targetVar targetId tagExpr elseBranch
            return (HL.IfRawBool(isObject, HL.Let([shapeId], shapeExpr, HL.Let([ptrId], HL.Var targetId, thenImp)), elseImp), TInt64, env'')
        | Some "Function" ->
            let funcIdVar = caseBinding matches.Literals cond "Function" (Some 0)
            let ptrVar = caseBinding matches.Literals cond "Function" (Some 1)
            let isFunction = HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt HeapTag.Function)])
            // Load funcId from header (offset 4, 32-bit)
            let funcIdExpr = HL.Load(W32, LoadKind.stated ValueKind.Int, HL.Op(IAdd W64, [HL.Var targetId; HL.Lit (HL.LInt 4L)]))
            let env', ptrId = bindName env ptrVar TPtr
            let env', funcId = bindName env' funcIdVar TInt32
            let! (thenImp, _, env'') = lowerExpr matches env' thenBranch
            let! (elseImp, _, _) = lowerHeapValCases matches env targetVar targetId tagExpr elseBranch
            return (HL.IfRawBool(isFunction, HL.Let([funcId], funcIdExpr, HL.Let([ptrId], HL.Var targetId, thenImp)), elseImp), TInt64, env'')
        | Some "Array" ->
            let lenVar = caseBinding matches.Literals cond "Array" (Some 0)
            let ptrVar = caseBinding matches.Literals cond "Array" (Some 1)
            let isArray = HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt HeapTag.Array)])
            // Load length from header (offset 4, 32-bit)
            let lenExpr = HL.Load(W32, LoadKind.stated ValueKind.Int, HL.Op(IAdd W64, [HL.Var targetId; HL.Lit (HL.LInt 4L)]))
            let env', ptrId = bindName env ptrVar TPtr
            let env', lenId = bindName env' lenVar TInt32
            let! (thenImp, _, env'') = lowerExpr matches env' thenBranch
            let! (elseImp, _, _) = lowerHeapValCases matches env targetVar targetId tagExpr elseBranch
            return (HL.IfRawBool(isArray, HL.Let([lenId], lenExpr, HL.Let([ptrId], HL.Var targetId, thenImp)), elseImp), TInt64, env'')
        | _ ->
            return! lowerExpr matches env thenBranch
    | _ ->
        return! lowerExpr matches env expr
}

and detectHeapValCase (cond: Expr) : string option =
    match cond with
    | SpecificCall specificCallTemplateEq (_, _, [_; right]) ->
        detectCaseFromUnion right
    | Call(None, mi, [_; right]) when mi.Name = "op_Equality" ->
        detectCaseFromUnion right
    | _ -> None

and extractHeapValVar cond caseName idx = caseBinding noLiterals cond caseName (Some idx)
and extractVarFromHeapValUnion expr caseName idx = caseBindingFromUnion noLiterals caseName (Some idx) expr

/// Compile on this pass invocation's own worklist, never recursively through a public entry.
let compileExpr env expr = runLower (lowerExpr (rootScope false) env expr)
let compileJsValMatch env expr = runLower (lowerJsValMatch (rootScope false) env expr)
let compileJsValCases env targetVar targetId tagExpr expr =
    runLower (lowerJsValCases (rootScope false) env targetVar targetId tagExpr expr)
let compileHeapValMatch env expr = runLower (lowerHeapValMatch (rootScope false) env expr)
let compileHeapValCases env targetVar targetId tagExpr expr =
    runLower (lowerHeapValCases (rootScope false) env targetVar targetId tagExpr expr)

// ============================================================================
// Context-aware compilation (handles local functions)
// ============================================================================


/// Compile quotation expression with local function support
let rec private lowerExprWithCtx matches (ctx: CompileCtx) (expr: Expr) : Lowering<HL.Expr * TrackedType * CompileCtx> = lower {
    match expr with
    // Application - check if it's a call to a local function
    | Application(_, _) ->
        let (func, args) = collectAppArgs expr
        match func with
        | Var v when Set.contains v.Name ctx.LocalFuncs ->
            // Call to a local function
            let! argImps, ctx' =
                mapFoldLower (fun c arg -> lower {
                    let! imp, _, c' = lowerExprWithCtx matches c arg
                    return imp, c'
                }) ctx args
            // Add captured variables as extra arguments
            let extraArgs =
                ctx.FuncFreeVars
                |> Map.tryFind v.Name
                |> Option.defaultValue []
                |> List.map (fun n -> HL.Var (identForName ctx.TypeEnv n))
            return (HL.PlainClosureCall(HL.Var (identForVar ctx.TypeEnv v), argImps @ extraArgs), TInt64, ctx')
        | _ ->
            return failwithf "Unsupported application: %A" expr

    // Delegate to the basic version for other cases
    | _ ->
        let! imp, typ, env' = lowerExpr matches ctx.TypeEnv expr
        return imp, typ, { ctx with TypeEnv = env' }
}

let compileExprWithCtx ctx expr = runLower (lowerExprWithCtx (rootScope false) ctx expr)

/// Compile quotation statement with local function support (tracks CompileCtx).
/// Only true tail position emits HL.Return; sequence prefixes and loop bodies
/// must preserve side effects without returning from the containing builtin.
let rec private lowerStmt matches (tail: bool) (ctx: CompileCtx) (expr: Expr) : Lowering<HL.Expr * CompileCtx> = lower {
    let tailResult value =
        if tail then HL.Return [value] else value

    match expr with
    | Let(var, value, body) ->
        let! (valueImp, valueType, ctx') = lowerExprWithCtx matches ctx value
        let nextTypeEnv, varId = bindVar ctx'.TypeEnv var valueType
        let ctx'' = { ctx' with TypeEnv = nextTypeEnv }
        let! (bodyStmt, _) = lowerStmt matches tail ctx'' body
        return (HL.Let([varId], valueImp, bodyStmt), ctx')

    | IfThenElse(cond, thenBranch, elseBranch) ->
        let! (condImp, _, ctx') = lowerExprWithCtx matches ctx cond
        let! (thenStmt, _) = lowerStmt matches tail ctx' thenBranch
        let! (elseStmt, _) = lowerStmt matches tail ctx' elseBranch
        // F# bools use the raw-bool branch lane.
        return (HL.IfRawBool(condImp, thenStmt, elseStmt), ctx')

    | Sequential _ ->
        let rec parts prefixes current remaining = lower {
            match remaining with
            | first :: (_ :: _ as rest) ->
                let! item, next = lowerStmt matches false current first
                return! parts (item :: prefixes) next rest
            | [last] ->
                let! item, next = lowerStmt matches tail current last
                let body = (item, prefixes) ||> List.fold (fun rest first -> HL.Seq(first, rest))
                return body, next
            | [] -> return tailResult (HL.Lit(HL.LInt 0L)), current
        }
        return! parts [] ctx (flattenSequential expr)

    | WhileLoop(cond, body) ->
        let! (condImp, _, ctx') = lowerExprWithCtx matches ctx cond
        let! (bodyStmt, _) = lowerStmt matches false ctx' body
        // while cond do body → loop { if cond then { body; continue } else break }
        // F# bools use the raw-bool branch lane.
        let loop = HL.Loop(HL.IfRawBool(condImp, HL.Seq(bodyStmt, HL.Continue 0), HL.Break(0, [])))
        let stmt =
            if tail then HL.Seq(loop, HL.Return [HL.Lit(HL.LInt 0L)])
            else loop
        return (stmt, ctx')

    // Mutable variable assignment: x <- value
    | VarSet(var, value) ->
        let! (valueImp, _, ctx') = lowerExprWithCtx matches ctx value
        // Set mutates var, returns the assigned value, sequence with unit
        let stmt = HL.Seq(HL.Set(identForVar ctx.TypeEnv var, valueImp), HL.Lit(HL.LInt 0L))
        return (tailResult stmt, ctx')

    // Terminal expression (including Application - return the result)
    | expr ->
        let! (imp, _, ctx') = lowerExprWithCtx matches ctx expr
        return (tailResult imp, ctx')
}

let compileStmtWithCtx (ctx: CompileCtx) (expr: Expr) : HL.Expr * CompileCtx =
    runLower (lowerStmt (rootScope false) true ctx expr)

// ============================================================================
// Named helper capture analysis
// ============================================================================

/// Find all candidate functions used outside application-head position. Scan the
/// group once, and stop when no further candidate could change the result.
let private escapingIn (candidates: HashSet<Var>) body parts =
    let found = HashSet<Var>()
    let work = Stack<Expr>()
    for (_, _, b, _) in List.rev parts do work.Push b
    work.Push body
    while found.Count < candidates.Count && work.Count > 0 do
        let e = work.Pop()
        match e with
        | Application _ ->
            let head, args = collectAppArgs e
            pushChildren work args
            match head with Var _ -> () | _ -> work.Push head
        | ShapeVar v -> if candidates.Contains v then found.Add v |> ignore
        | ShapeLambda(_, child) -> work.Push child
        | ShapeCombination(_, args) -> pushChildren work args
    found

let private checkRawCaptures (unitName: string) (expr: Expr) : unit =
    let report (closureName: string) (v: Var) =
        sprintf "QuoteLang raw capture in '%s': escaping closure '%s' captures '%s' : %s, which is not a JS value. A captured variable lives in a traced environment slot; capture a JsHeap.Value (JsHeap.int / JsHeap.bool) and untag it inside the closure."
            unitName closureName v.Name v.Type.Name |> reportCapture
    /// Raw captures of the local functions in scope (transitive).
    let known = System.Collections.Generic.Dictionary<Var, Set<Var>>()
    let work = Stack<Expr>()
    let group (bindings: (Var * Expr) list) (body: Expr) =
        let names = bindings |> List.map fst |> Set.ofList
        let parts =
            bindings |> List.map (fun (f, lam) ->
                let pars, b = extractLambdaParams lam
                f, Set.ofList pars, b, quotationFreeVars b)
        // Reverse call edges. Propagate each newly discovered (function, raw
        // variable) pair once, rather than rescanning the entire group until a
        // long chain of forward references has converged.
        let callers = Dictionary<Var, ResizeArray<Var * Set<Var>>>()
        let additions = Queue<Var * Var>()
        let add f raw =
            let caps = known.[f]
            if not (caps.Contains raw) then
                known.[f] <- caps.Add raw
                additions.Enqueue((f, raw))
        for (f, _, _, _) in parts do known.[f] <- Set.empty
        for (f, pars, _, free) in parts do
            for v in free do
                if names.Contains v then
                    match callers.TryGetValue v with
                    | true, users -> users.Add((f, pars))
                    | _ ->
                        let users = ResizeArray()
                        users.Add((f, pars))
                        callers.Add(v, users)
                elif not (pars.Contains v) then
                    match known.TryGetValue v with
                    | true, captures -> for raw in captures do if not (pars.Contains raw) then add f raw
                    | _ -> if not (isTracedCaptureType v.Type) then add f v
        while additions.Count > 0 do
            let callee, raw = additions.Dequeue()
            match callers.TryGetValue callee with
            | true, users -> for f, pars in users do if not (pars.Contains raw) then add f raw
            | _ -> ()
        let candidates = HashSet<Var>()
        for (f, _, _, _) in parts do if not known.[f].IsEmpty then candidates.Add f |> ignore
        if candidates.Count > 0 then
            let escapes = escapingIn candidates body parts
            for (f, _, _, _) in parts do
                if escapes.Contains f then for v in known.[f] do report f.Name v
        work.Push body
        for (_, _, b, _) in List.rev parts do work.Push b
    let _, top = extractLambdaParams expr
    work.Push top
    while work.Count > 0 do
        match work.Pop() with
        | Let(f, (Lambda _ as lam), body) -> group [f, lam] body
        | LetRecursive(bindings, body) when bindings |> List.forall (function _, Lambda _ -> true | _ -> false) ->
            group bindings body
        | ShapeLambda(_, body) -> work.Push body
        | ShapeCombination(_, args) -> pushChildren work args
        | ShapeVar _ -> ()

let private qlangCompileProfileEnabled () =
    System.Environment.GetEnvironmentVariable("JS_BUILTIN_COMPILE_PROFILE") = "1"

let private compileTypedQuotationWithOptionsNamed (name: string) (options: CompileOptions) (expr: Expr) : HL.Expr =
    withOptions options (fun () ->
        let profile = qlangCompileProfileEnabled()
        let sw = System.Diagnostics.Stopwatch.StartNew()
        checkRawCaptures name expr
        let tLower = sw.ElapsedMilliseconds
        let (result, _, _) = withJsCallableFunctions name expr (fun () -> runLower (lowerExpr (rootScope true) emptyTypeEnv expr))
        let tCompile = sw.ElapsedMilliseconds
        if profile then
            eprintfn
                "[qlang-compile] kind=expr name=%s lower=%dms compile=%dms total=%dms"
                name
                tLower
                (tCompile - tLower)
                tCompile
        result)

let private compileStmtWithCtxWithOptionsNamed (name: string) (options: CompileOptions) (ctx: CompileCtx) (expr: Expr) : HL.Expr * CompileCtx =
    withOptions options (fun () ->
        let profile = qlangCompileProfileEnabled()
        let sw = System.Diagnostics.Stopwatch.StartNew()
        checkRawCaptures name expr
        let result = withJsCallableFunctions name expr (fun () -> compileStmtWithCtx ctx expr)
        let tCompile = sw.ElapsedMilliseconds
        if profile then
            eprintfn
                "[qlang-compile] kind=stmt name=%s lower=0ms compile=%dms total=%dms"
                name
                tCompile
                tCompile
        result)

let compileTypedQuotationOnCompilerStack (name: string) (expr: Expr) : HL.Expr =
    compileTypedQuotationWithOptionsNamed name rawMemoryOptions expr

let compileBuiltinQuotationOnCompilerStack (mode: BuiltinMode) (name: string) (expr: Expr) : HL.Expr =
    compileTypedQuotationWithOptionsNamed name (optionsForBuiltinMode mode) expr

let compileStmtWithCtxOnCompilerStack (name: string) (ctx: CompileCtx) (expr: Expr) : HL.Expr * CompileCtx =
    compileStmtWithCtxWithOptionsNamed name (currentOptions()) ctx expr

let compileStmtWithCtxOnCompilerStackWithMode (mode: BuiltinMode) (name: string) (ctx: CompileCtx) (expr: Expr) : HL.Expr * CompileCtx =
    compileStmtWithCtxWithOptionsNamed name (optionsForBuiltinMode mode) ctx expr

let compileGcQuotation (expr: Expr) : HL.Expr =
    compileTypedQuotationWithOptionsNamed "quotelang-gc" gcSafeOptions expr
