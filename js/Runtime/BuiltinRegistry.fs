/// BuiltinRegistry: Pre-compiled runtime functions with MethodInfo-based registration
/// Builtins are implemented in QuoteLang, compiled once, and called by MethodInfo
module Js.Runtime.BuiltinRegistry

open System
open System.Reflection
open System.Collections.Generic
open System.Runtime.InteropServices
open Microsoft.FSharp.Quotations
open Microsoft.FSharp.Quotations.Patterns
open Js.Asm.Jit
open Js.Asm.Backend
open Js.Asm.BackendInterface
open Js.Object.JsObject
open Js.QuoteLang.TypedPtr
open Js.QuoteLang.QuoteLang  // For allocPtr, allocPtrSet, load32i, load8i
open Js.Runtime.Context
open Js.Runtime.Promise
open Js.Runtime.Microtask
open Js.IR.SemanticDomains

module HL = Js.IR.HighLang
module Low = Js.IR.LowIR
module Pipeline = Js.IR.Pipeline
module Linearity = Js.IR.Linearity
module LowerToLowIR = Js.IR.LowerToLowIR
module QLang = Js.QuoteLang.Compile
module FloatI = Js.QuoteLang.Float

// ============================================================================
// Registry State
// ============================================================================

/// Compiled builtin: name, address, parameter count.
/// `IsManaged` is true when the entry reaches managed code, either by pointing
/// directly at a .NET P/Invoke stub or by pointing at a JIT-generated trampoline
/// that embeds a managed delegate address. Snapshotting must not persist those
/// addresses; they are process-local and must be rebuilt for the current run.
type CompiledBuiltin = {
    Name: string
    Address: int64
    ParamCount: int
    MethodInfo: MethodInfo option
    IsManaged: bool
    Mode: QLang.BuiltinMode option
}

/// Global registry state - now indexed by MethodInfo
/// Using Dictionary instead of Map because MethodInfo doesn't support comparison
let private builtinsByMethod = Dictionary<MethodInfo, CompiledBuiltin>()
let mutable private builtinsByName: Map<string, CompiledBuiltin> = Map.empty
/// JS_PERFMAP: full (label, absoluteAddress) table of the CPS-compiled builtin
/// batch, captured at cold compile time.  Empty under a hot snapshot.
let mutable private builtinBatchPerfSymbols : (string * int64) list = []
let mutable private jit: JitCompiler option = None
let mutable private backend: IBackend option = None
let mutable private initialized = false

let private callEffectOfMode (mode: QLang.BuiltinMode option) =
    match mode with
    | Some QLang.LowLevelNoGc -> Js.IR.Types.BuiltinCallEffect.NoSafepoint
    | _ -> Js.IR.Types.BuiltinCallEffect.MaySafepoint

let private hashPropertyName (name: string) : int64 =
    let mutable hash = 0xcbf29ce484222325UL
    for c in name do
        hash <- hash ^^^ uint64 c
        hash <- hash * 0x100000001b3UL
    int64 hash

/// One capture group's match in the regex scratch area: code-unit positions, -1 when unset.
[<Struct; StructLayout(LayoutKind.Sequential, Pack=4)>]
type RegexCapture =
    val mutable Start: int32
    val mutable End: int32

[<Struct; StructLayout(LayoutKind.Sequential, Pack=8)>]
type RegexCompileTraceEntry =
    val mutable Hash: int64
    val mutable Flags: int64
    val mutable Length: int64
    val mutable Count: int64
    val mutable PipeCount: int64

[<Struct>]
type RegexCompileTraceCounters = {
    Count: int64
    TotalPatternLen: int64
    MaxPatternLen: int64
    MaxPatternHash: int64
    MaxPatternFlags: int64
    MaxPatternPipes: int64
    RepeatCount: int64
    UniqueCount: int64
    ProbeCount: int64
    MaxBytecodeLen: int64
    FailedCount: int64
}

let private regexCompileTraceCounterSlotCount = 16
let private regexCompileTraceEnabledSlot = 0
let private regexCompileTraceCountSlot = 1
let private regexCompileTraceTotalPatternLenSlot = 2
let private regexCompileTraceMaxPatternLenSlot = 3
let private regexCompileTraceMaxPatternHashSlot = 4
let private regexCompileTraceMaxPatternFlagsSlot = 5
let private regexCompileTraceMaxPatternPipesSlot = 6
let private regexCompileTraceRepeatCountSlot = 7
let private regexCompileTraceUniqueCountSlot = 8
let private regexCompileTraceProbeCountSlot = 9
let private regexCompileTraceMaxBytecodeLenSlot = 10
let private regexCompileTraceFailedCountSlot = 11
let private regexCompileTraceCounterBuf =
    Js.Asm.Memory.StableAlloc.allocFixed
        0x500102000000L
        (regexCompileTraceCounterSlotCount * 8)
let private regexCompileTraceCounterAddr slot =
    int64 (regexCompileTraceCounterBuf + nativeint (slot * 8))

let regexCompileTraceEnabledAddr = regexCompileTraceCounterAddr regexCompileTraceEnabledSlot
let regexCompileTraceCountAddr = regexCompileTraceCounterAddr regexCompileTraceCountSlot
let regexCompileTraceTotalPatternLenAddr = regexCompileTraceCounterAddr regexCompileTraceTotalPatternLenSlot
let regexCompileTraceMaxPatternLenAddr = regexCompileTraceCounterAddr regexCompileTraceMaxPatternLenSlot
let regexCompileTraceMaxPatternHashAddr = regexCompileTraceCounterAddr regexCompileTraceMaxPatternHashSlot
let regexCompileTraceMaxPatternFlagsAddr = regexCompileTraceCounterAddr regexCompileTraceMaxPatternFlagsSlot
let regexCompileTraceMaxPatternPipesAddr = regexCompileTraceCounterAddr regexCompileTraceMaxPatternPipesSlot
let regexCompileTraceRepeatCountAddr = regexCompileTraceCounterAddr regexCompileTraceRepeatCountSlot
let regexCompileTraceUniqueCountAddr = regexCompileTraceCounterAddr regexCompileTraceUniqueCountSlot
let regexCompileTraceProbeCountAddr = regexCompileTraceCounterAddr regexCompileTraceProbeCountSlot
let regexCompileTraceMaxBytecodeLenAddr = regexCompileTraceCounterAddr regexCompileTraceMaxBytecodeLenSlot
let regexCompileTraceFailedCountAddr = regexCompileTraceCounterAddr regexCompileTraceFailedCountSlot

/// Process-local buffer of the array-iteration pristine check (not heap, not part of a
/// snapshot). Cell 0: code address of `array_iter_pristine`, which runtime quotations
/// call indirectly (JsHeap.arrayIterationPristineFast). Cells 1..4: its inline cache,
/// (shapeId, slotIndex) for Array.prototype's @@iterator and for
/// %ArrayIteratorPrototype%'s `next`.
let private arrayIterPristineBuf =
    Js.Asm.Memory.StableAlloc.allocFixed Js.QuoteLang.JsHeap.arrayIterPristineCellAddress (16 * 8)
let private arrayIterPristineCacheAddr = int64 arrayIterPristineBuf + 8L
/// Cell 5: code address of `array_concat_pristine`; cells 6..9 its inline cache:
/// (Array.prototype shape id, slot of its `constructor` or -1), (Object.prototype shape
/// id, 1 when it has no property keyed by Symbol.isConcatSpreadable).
let private arrayConcatPristineCacheAddr = int64 arrayIterPristineBuf + 48L
/// Cells 10 and 14: code addresses of `obj_assign_target_plain` and
/// `obj_assign_source_plain`; cells 11..13 their inline cache: the shape ids last found
/// plain for a target, a source and Object.prototype.
let private objectAssignPlainCacheAddr = int64 arrayIterPristineBuf + 88L

/// Forget the cached shapes. Shape ids are only meaningful within one world: they
/// restart after an engine reset and each tab has its own shape table.
let resetArrayIterPristineCache () =
    for cell in 1 .. 4 do
        Marshal.WriteInt64(arrayIterPristineBuf + nativeint (cell * 8), -1L)
    for cell in 6 .. 9 do
        Marshal.WriteInt64(arrayIterPristineBuf + nativeint (cell * 8), -1L)
    for cell in 11 .. 13 do
        Marshal.WriteInt64(arrayIterPristineBuf + nativeint (cell * 8), -1L)

do resetArrayIterPristineCache()

/// Process-local cells holding the code addresses of `fn_meta` (fn_meta_live), `fn_meta_set`,
/// `symbol_to_key`, `arr_get_proto`, `hidden_slot_set`, `obj_set_inherited`, `obj_get_by_val`,
/// `obj_set_by_val`, `to_number`, `str_eq`, `js_to_bigint`, `objGetArrayByName` and
/// `obj_get_by_name` (JsHeap.fnMetaCellAddress, + 8, ..., + 96).
let private fnMetaCellBuf =
    Js.Asm.Memory.StableAlloc.allocFixed Js.QuoteLang.JsHeap.fnMetaCellAddress 104

let private regexCompileTraceCapacity = 4096
let private regexCompileTraceCapacityL = int64 regexCompileTraceCapacity
let regexCompileTraceTableMaskValue = regexCompileTraceCapacityL - 1L
let private regexCompileTraceEntrySize = Marshal.SizeOf<RegexCompileTraceEntry>()
let private regexCompileTraceBuf =
    Js.Asm.Memory.StableAlloc.allocFixed
        0x500102010000L
        (regexCompileTraceCapacity * regexCompileTraceEntrySize)
let regexCompileTraceTableAddr = int64 regexCompileTraceBuf

let private regexBytecodeCacheCapacity = 512
let private regexBytecodeCacheCapacityL = int64 regexBytecodeCacheCapacity
let private regexBytecodeCacheMaskValue = regexBytecodeCacheCapacityL - 1L
let private regexBytecodeCacheMaxPatLenValue = 512L
let private regexBytecodeCacheMaxBcLenValue = 7120L
let private regexBytecodeCachePatOffsetValue = 48L
let private regexBytecodeCacheBcOffsetValue = 1072L
let private regexBytecodeCacheEntrySizeValue = 8192L
let private regexBytecodeCacheBuf =
    Js.Asm.Memory.StableAlloc.allocFixed
        0x500102100000L
        (regexBytecodeCacheCapacity * int regexBytecodeCacheEntrySizeValue)
let regexBytecodeCacheAddr = int64 regexBytecodeCacheBuf

let resetRegexBytecodeCache () =
    for i in 0 .. regexBytecodeCacheCapacity - 1 do
        Marshal.WriteInt64(regexBytecodeCacheBuf + nativeint (int64 i * regexBytecodeCacheEntrySizeValue), 0L)

do resetRegexBytecodeCache()

let setRegexCompileTraceEnabled (enabled: bool) =
    Marshal.WriteInt64(nativeint regexCompileTraceEnabledAddr, if enabled then 1L else 0L)

let resetRegexCompileTraceCounters () =
    for i in 1 .. regexCompileTraceCounterSlotCount - 1 do
        Marshal.WriteInt64(regexCompileTraceCounterBuf + nativeint (i * 8), 0L)
    for i in 0 .. regexCompileTraceCapacity - 1 do
        let entry = regexCompileTraceBuf + nativeint (i * regexCompileTraceEntrySize)
        Marshal.WriteInt64(entry, 0L)
        Marshal.WriteInt64(entry + 8n, 0L)
        Marshal.WriteInt64(entry + 16n, 0L)
        Marshal.WriteInt64(entry + 24n, 0L)
        Marshal.WriteInt64(entry + 32n, 0L)

do resetRegexCompileTraceCounters()

let readRegexCompileTraceCounters () : RegexCompileTraceCounters =
    {
        Count = Marshal.ReadInt64(nativeint regexCompileTraceCountAddr)
        TotalPatternLen = Marshal.ReadInt64(nativeint regexCompileTraceTotalPatternLenAddr)
        MaxPatternLen = Marshal.ReadInt64(nativeint regexCompileTraceMaxPatternLenAddr)
        MaxPatternHash = Marshal.ReadInt64(nativeint regexCompileTraceMaxPatternHashAddr)
        MaxPatternFlags = Marshal.ReadInt64(nativeint regexCompileTraceMaxPatternFlagsAddr)
        MaxPatternPipes = Marshal.ReadInt64(nativeint regexCompileTraceMaxPatternPipesAddr)
        RepeatCount = Marshal.ReadInt64(nativeint regexCompileTraceRepeatCountAddr)
        UniqueCount = Marshal.ReadInt64(nativeint regexCompileTraceUniqueCountAddr)
        ProbeCount = Marshal.ReadInt64(nativeint regexCompileTraceProbeCountAddr)
        MaxBytecodeLen = Marshal.ReadInt64(nativeint regexCompileTraceMaxBytecodeLenAddr)
        FailedCount = Marshal.ReadInt64(nativeint regexCompileTraceFailedCountAddr)
    }

let formatRegexCompileTraceTop (limit: int) =
    let entries =
        [|
            for i in 0 .. regexCompileTraceCapacity - 1 do
                let entry = regexCompileTraceBuf + nativeint (i * regexCompileTraceEntrySize)
                let count = Marshal.ReadInt64(entry + 24n)
                if count > 0L then
                    let hash = Marshal.ReadInt64(entry)
                    let flags = Marshal.ReadInt64(entry + 8n)
                    let length = Marshal.ReadInt64(entry + 16n)
                    let pipeCount = Marshal.ReadInt64(entry + 32n)
                    yield count, hash, flags, length, pipeCount
        |]
    if entries.Length = 0 then
        "<none>"
    else
        entries
        |> Array.sortByDescending (fun (count, _, _, _, _) -> count)
        |> Array.truncate (max 0 limit)
        |> Array.map (fun (count, hash, flags, length, pipeCount) ->
            sprintf "count=%d len=%d flags=%d pipes=%d hash=0x%X" count length flags pipeCount (uint64 hash))
        |> String.concat " | "

/// Mark the builtin registry as initialized.  Called by the snapshot load
/// path so `getAddress` doesn't throw "Builtin not registered yet".
let markInitializedForSnapshot () =
    initialized <- true

// ============================================================================
// MethodInfo Extraction
// ============================================================================

/// Extract MethodInfo from a quotation containing a method call
let getMethodInfo (expr: Expr) : MethodInfo =
    let rec extract e =
        match e with
        | Call(_, mi, _) -> mi
        | Lambda(_, body) -> extract body
        | Let(_, _, body) -> extract body
        | _ -> failwithf "Expected method call in quotation, got: %A" e
    extract expr

// ============================================================================
// Compilation Pipeline
// ============================================================================

/// Pending builtin definitions to be batch-compiled
/// Pending builtins: name, (its identifier, carrying what calls return; its parameters), body, ...
let private pendingBuiltins = ResizeArray<string * (Js.IR.Ident.Ident * Js.IR.Ident.Ident list) * HL.Expr * MethodInfo option * QLang.BuiltinMode option>()

let resetForTesting () =
    builtinsByMethod.Clear()
    builtinsByName <- Map.empty
    jit <- None
    backend <- None
    initialized <- false
    pendingBuiltins.Clear()
    resetRegexBytecodeCache()

/// Rewrite explicit runtime semantic builtin calls to explicit runtime calls for intra-module references.
let rewriteBuiltinCallsPublic (names: Set<string>) (expr: HL.Expr) : HL.Expr =
    let rec rw e =
        match e with
        | HL.SemanticBuiltin(builtin, args) when builtin.Domain = RuntimeSemantics && Set.contains builtin.Name names ->
            HL.RuntimeCall(HL.Var (Js.IR.Ident.gen builtin.Name), List.map rw args)
        | HL.SemanticBuiltin(builtin, args) -> HL.SemanticBuiltin(builtin, List.map rw args)
        | HL.Lit _ | HL.Var _ | HL.Continue _ -> e
        | HL.Let(ns, v, b) -> HL.Let(ns, rw v, rw b)
        | HL.Set(n, v) -> HL.Set(n, rw v)
        | HL.LetRec(bs, b) -> HL.LetRec(bs |> List.map (fun (n, ps, rest, b) -> (n, ps, rest, rw b)), rw b)
        | HL.Lambda(ps, rest, b) -> HL.Lambda(ps, rest, rw b)
        | HL.Seq(a, b) -> HL.Seq(rw a, rw b)
        | HL.IfTaggedBool(c, t, el) -> HL.IfTaggedBool(rw c, rw t, rw el)
        | HL.IfRawBool(c, t, el) -> HL.IfRawBool(rw c, rw t, rw el)
        | HL.Block b -> HL.Block(rw b)
        | HL.Loop b -> HL.Loop(rw b)
        | HL.Break(d, vs) -> HL.Break(d, List.map rw vs)
        | HL.Return vs -> HL.Return(List.map rw vs)
        | HL.Op(op, args) -> HL.Op(op, List.map rw args)
        | HL.Load(w, lk, p) -> HL.Load(w, lk, rw p)
        | HL.Store(w, p, v) -> HL.Store(w, rw p, rw v)
        | HL.JsOp(op, args) -> HL.JsOp(op, List.map rw args)
        | HL.JsPropGet(o, p) -> HL.JsPropGet(rw o, p)
        | HL.JsPropSet(o, p, v) -> HL.JsPropSet(rw o, p, rw v)
        | HL.JsPropGetDyn(o, k) -> HL.JsPropGetDyn(rw o, rw k)
        | HL.JsPropSetDyn(o, k, v) -> HL.JsPropSetDyn(rw o, rw k, rw v)
        | HL.JsNewArray es -> HL.JsNewArray(List.map rw es)
        | HL.RuntimeCall(f, args) -> HL.RuntimeCall(rw f, List.map rw args)
        | HL.JsCall(f, args) -> HL.JsCall(rw f, List.map rw args)
        | HL.PlainClosureCall(f, args) -> HL.PlainClosureCall(rw f, List.map rw args)
        | HL.WasmCall(f, args) -> HL.WasmCall(rw f, List.map rw args)
        | HL.Intrinsic(i, args) -> HL.Intrinsic(i, List.map rw args)
        | HL.Throw(t, ps) -> HL.Throw(t, List.map rw ps)
        | HL.Try(b, cs, ca) -> HL.Try(rw b, cs |> List.map (fun (t, bs, h) -> (t, bs, rw h)), ca |> Option.map rw)
        | HL.ICGet(o, h, a) -> HL.ICGet(rw o, h, a)
    rw expr

/// Rewrite builtin references to sibling functions while compiling a builtin batch.
/// A pending builtin name is a local definition in this module; linking it as a
/// RuntimeCall is name resolution for the builtin batch, not source-language
/// semantic lowering.
let rewriteBatchBuiltinReferencesPublic (names: Set<string>) (expr: HL.Expr) : HL.Expr =
    let rec rw e =
        match e with
        | HL.SemanticBuiltin(builtin, args) when Set.contains builtin.Name names ->
            HL.RuntimeCall(HL.Var (Js.IR.Ident.gen builtin.Name), List.map rw args)
        | HL.SemanticBuiltin(builtin, args) -> HL.SemanticBuiltin(builtin, List.map rw args)
        | HL.Lit _ | HL.Var _ | HL.Continue _ -> e
        | HL.Let(ns, v, b) -> HL.Let(ns, rw v, rw b)
        | HL.Set(n, v) -> HL.Set(n, rw v)
        | HL.LetRec(bs, b) -> HL.LetRec(bs |> List.map (fun (n, ps, rest, b) -> (n, ps, rest, rw b)), rw b)
        | HL.Lambda(ps, rest, b) -> HL.Lambda(ps, rest, rw b)
        | HL.Seq(a, b) -> HL.Seq(rw a, rw b)
        | HL.IfTaggedBool(c, t, el) -> HL.IfTaggedBool(rw c, rw t, rw el)
        | HL.IfRawBool(c, t, el) -> HL.IfRawBool(rw c, rw t, rw el)
        | HL.Block b -> HL.Block(rw b)
        | HL.Loop b -> HL.Loop(rw b)
        | HL.Break(d, vs) -> HL.Break(d, List.map rw vs)
        | HL.Return vs -> HL.Return(List.map rw vs)
        | HL.Op(op, args) -> HL.Op(op, List.map rw args)
        | HL.Load(w, lk, p) -> HL.Load(w, lk, rw p)
        | HL.Store(w, p, v) -> HL.Store(w, rw p, rw v)
        | HL.JsOp(op, args) -> HL.JsOp(op, List.map rw args)
        | HL.JsPropGet(o, p) -> HL.JsPropGet(rw o, p)
        | HL.JsPropSet(o, p, v) -> HL.JsPropSet(rw o, p, rw v)
        | HL.JsPropGetDyn(o, k) -> HL.JsPropGetDyn(rw o, rw k)
        | HL.JsPropSetDyn(o, k, v) -> HL.JsPropSetDyn(rw o, rw k, rw v)
        | HL.JsNewArray es -> HL.JsNewArray(List.map rw es)
        | HL.RuntimeCall(f, args) -> HL.RuntimeCall(rw f, List.map rw args)
        | HL.JsCall(f, args) -> HL.JsCall(rw f, List.map rw args)
        | HL.PlainClosureCall(f, args) -> HL.PlainClosureCall(rw f, List.map rw args)
        | HL.WasmCall(f, args) -> HL.WasmCall(rw f, List.map rw args)
        | HL.Intrinsic(i, args) -> HL.Intrinsic(i, List.map rw args)
        | HL.Throw(t, ps) -> HL.Throw(t, List.map rw ps)
        | HL.Try(b, cs, ca) -> HL.Try(rw b, cs |> List.map (fun (t, bs, h) -> (t, bs, rw h)), ca |> Option.map rw)
        | HL.ICGet(o, h, a) -> HL.ICGet(rw o, h, a)
    rw expr

let private rewriteBatchBuiltinReferences (names: Set<string>) (expr: HL.Expr) : HL.Expr =
    rewriteBatchBuiltinReferencesPublic names expr

let private allocInternedStringLiteral (value: string) =
    let symbol = Js.Runtime.NameSymbols.internName value
    int64 (Js.Runtime.NameSymbols.stringBits symbol)

let private allocPermanentNumberLiteral (value: float) =
    int64 (Js.Runtime.Heap.get().AllocPermanentNumberValue(value).Bits)

/// Compile all pending builtins as a single HL.Module
let private compileAllPending (jitCompiler: JitCompiler) (be: IBackend) =
    if pendingBuiltins.Count = 0 then ()
    else
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let profile = System.Environment.GetEnvironmentVariable("JS_BUILTIN_COMPILE_PROFILE") = "1"
    // Deduplicate: later registration overrides earlier (same name)
    let deduped =
        let seen = System.Collections.Generic.Dictionary<string, int>()
        for i = 0 to pendingBuiltins.Count - 1 do
            let (name, _, _, _, _) = pendingBuiltins.[i]
            seen.[name] <- i
        [| for i = 0 to pendingBuiltins.Count - 1 do
               let (name, _, _, _, _) = pendingBuiltins.[i]
               if seen.[name] = i then yield pendingBuiltins.[i] |]
    let nameSet = deduped |> Array.map (fun (name, _, _, _, _) -> name) |> Set.ofArray
    let letrecBindings = deduped |> Array.map (fun (_, (genName, pars), body, _, _) ->
        // A registered builtin is entered with the internal direct convention:
        // every parameter, a receiver included, is an ordinary positional one.
        let genPars = HL.Params.plain pars
        (genName, genPars, None, rewriteBatchBuiltinReferences nameSet body)) |> Array.toList
    let hlModule: HL.Module = {
        Main = HL.LetRec(letrecBindings, HL.Return [HL.Const 0L])
    }
    LowerToLowIR.allocPermanentString <- allocInternedStringLiteral
    Js.IR.CpsEmit.allocPermanentString <- allocInternedStringLiteral
    Js.IR.CpsEmit.allocPermanentNumber <- allocPermanentNumberLiteral
    let tPrep = sw.ElapsedMilliseconds
    let cpsModule = Pipeline.compile hlModule
    let tCps = sw.ElapsedMilliseconds
    let linearModule = Linearity.linearizeProgram cpsModule
    let tLinear = sw.ElapsedMilliseconds
    let lowModule = LowerToLowIR.lowerProgram linearModule false false
    let tLower = sw.ElapsedMilliseconds
    let registry =
        builtinsByName
        |> Map.map (fun _ b ->
            ({ Address = b.Address; Effect = callEffectOfMode b.Mode } : Js.IR.Types.BuiltinInfo))
        |> Js.IR.Types.BuiltinRegistry.fromInfoMap
    let (code, sites, labelOffsets) = Js.IR.LowCodeGen.compileProgramToBytesWithSites be registry lowModule false
    let tCodegen = sw.ElapsedMilliseconds
    let codeBase = jitCompiler.WriteCodeWithSites(code, sites)
    let tWrite = sw.ElapsedMilliseconds
    // JS_PERFMAP: retain the full per-label offset table of the CPS-compiled
    // builtin batch.  getAllNames() exposes only top-level builtins; the bulk of
    // hot runtime code lives in internal helper labels captured only here (and
    // only on a cold compile — under a hot snapshot the batch is loaded, not
    // recompiled, so profile cold for full builtin symbolization).
    builtinBatchPerfSymbols <-
        [ for KeyValue(label, off) in labelOffsets -> (label, int64 codeBase + int64 off) ]
    if profile then
        eprintfn
            "[builtin-compile] pending funcs=%d prep=%dms cps=%dms linearity=%dms lower=%dms codegen=%dms write=%dms total=%dms code=%d labels=%d pack=%s codeHash=%s"
            deduped.Length
            tPrep
            (tCps - tPrep)
            (tLinear - tCps)
            (tLower - tLinear)
            (tCodegen - tLower)
            (tWrite - tCodegen)
            tWrite
            code.Length
            labelOffsets.Count
            (Js.IR.Backend.current()).Name
            (System.Convert.ToHexString(System.Security.Cryptography.SHA256.HashData(code)).Substring(0, 16))
    for (name, (_, pars), _, mi, mode) in deduped do
        let labelName = Js.IR.Ident.toLabel (Js.IR.Ident.gen name)
        let offset =
            match Map.tryFind labelName labelOffsets with
            | Some offset -> offset
            | None ->
                failwithf "pending builtin label missing for %s (%s)" name labelName
        let addr = int64 codeBase + int64 offset
        let builtin = { Name = name; Address = addr; ParamCount = pars.Length; MethodInfo = mi; IsManaged = false; Mode = mode }
        builtinsByName <- Map.add name builtin builtinsByName
        mi |> Option.iter (fun m -> builtinsByMethod.[m] <- builtin)
    eprintfn "[builtins] compiled %d builtins in %dms" deduped.Length sw.ElapsedMilliseconds
    pendingBuiltins.Clear()

/// Extract parameters and body from a quotation: each parameter's identifier carries the kind its
/// F# type states (QLang.parameterIdent).
let private extractParams (expr: Expr) : Js.IR.Ident.Ident list * Expr =
    let rec go acc e =
        match e with
        | Lambda(v, body) -> go (QLang.parameterIdent v :: acc) body
        | _ -> (List.rev acc, e)
    go [] expr

/// Extract sibling let-bound function definitions from a quotation group.
/// The terminal expression is ignored; all collected functions are registered.
let private extractBuiltinGroupDefs (expr: Expr) : (string * Expr) list =
    let rec go acc e =
        match e with
        | Let(v, (Lambda(_, _) as lambdaExpr), body) ->
            go ((v.Name, lambdaExpr) :: acc) body
        | _ ->
            List.rev acc
    go [] expr

/// Register a quotation group containing sibling let-bound non-capturing functions.
/// Functions in the group can call each other directly by name.
/// `compileMode` is how the group is compiled, `mode` what is recorded for its callers.
let private registerBuiltinGroupCompiledAs (compileMode: QLang.BuiltinMode option) (mode: QLang.BuiltinMode option) (quotation: Expr) =
    let defs = extractBuiltinGroupDefs quotation
    if List.isEmpty defs then
        failwithf "Expected let-bound function definitions in builtin group, got: %A" quotation
    let localFuncNames = defs |> List.map fst |> Set.ofList
    let funcFreeVars = defs |> List.map (fun (name, _) -> name, []) |> Map.ofList
    let profile = System.Environment.GetEnvironmentVariable("JS_BUILTIN_COMPILE_PROFILE") = "1"
    for (name, lambdaExpr) in defs do
        let sw = System.Diagnostics.Stopwatch.StartNew()
        let (parameters, body) = extractParams lambdaExpr
        let paramIds = parameters |> List.map (fun p -> Js.IR.Ident.name p, p)
        let paramEnv : QLang.TypeEnv =
            { Types = parameters |> List.map (fun p -> Js.IR.Ident.name p, QLang.TInt64) |> Map.ofList
              VarIds = Map.empty
              NameIds = paramIds |> Map.ofList
              Functions = Set.empty }
        let ctx: QLang.CompileCtx =
            { TypeEnv = paramEnv
              LocalFuncs = localFuncNames
              FuncFreeVars = funcFreeVars }
        let (stmt, _) =
            match compileMode with
            | Some mode -> QLang.compileStmtWithCtxOnCompilerStackWithMode mode name ctx body
            | None -> QLang.compileStmtWithCtxOnCompilerStack name ctx body
        if profile then
            let kind =
                match mode with
                | Some QLang.RuntimeGc -> "group-runtime-gc"
                | Some QLang.LowLevelNoGc -> "group-low-no-gc"
                | None -> "group"
            eprintfn
                "[builtin-quote] source=BuiltinRegistry kind=%s name=%s params=%d total=%dms"
                kind
                name
                parameters.Length
                sw.ElapsedMilliseconds
        pendingBuiltins.Add((name, (QLang.builtinNameIdent name body.Type, parameters), stmt, None, mode))

let private registerBuiltinGroupWithMode (mode: QLang.BuiltinMode option) (quotation: Expr) =
    registerBuiltinGroupCompiledAs mode mode quotation

let private registerBuiltinGroup (quotation: Expr) =
    registerBuiltinGroupWithMode None quotation

/// Define a group of sibling QuoteLang builtin functions compiled as one unit.
/// Functions in the group can reference each other directly by name.
let defineBuiltins (quotation: Expr) =
    registerBuiltinGroup quotation

/// `defineBuiltins` for functions over raw memory that never allocate or collect: a call has no
/// safepoint.
let defineBuiltinsNoGc (quotation: Expr) =
    registerBuiltinGroupCompiledAs None (Some QLang.LowLevelNoGc) quotation

// ============================================================================
// Public API - MethodInfo-based Registration
// ============================================================================

/// Register a builtin by its marker function quotation and implementation quotation
/// The marker is the function signature, the impl is the actual code
let registerBuiltinWithMode (mode: QLang.BuiltinMode option) (marker: Expr) (impl: Expr) =
    let profile = System.Environment.GetEnvironmentVariable("JS_BUILTIN_COMPILE_PROFILE") = "1"
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let mi = getMethodInfo marker
    let name = mi.Name
    let (parameters, body) = extractParams impl
    let hlBody =
        match mode with
        | Some m -> QLang.compileBuiltinQuotationOnCompilerStack m name body
        | None -> QLang.compileTypedQuotationOnCompilerStack name body
    if profile then
        let kind =
            match mode with
            | Some QLang.RuntimeGc -> "runtime-gc"
            | Some QLang.LowLevelNoGc -> "low-no-gc"
            | None -> "raw"
        eprintfn
            "[builtin-quote] source=BuiltinRegistry kind=%s name=%s params=%d total=%dms"
            kind
            name
            parameters.Length
            sw.ElapsedMilliseconds
    pendingBuiltins.Add((name, (QLang.builtinNameIdent name body.Type, parameters), hlBody, Some mi, mode))
    // Register with QuoteLang compiler for builtin call recognition
    QLang.registerBuiltinMethod mi

let registerBuiltin (marker: Expr) (impl: Expr) =
    registerBuiltinWithMode None marker impl

// ============================================================================
// Name-based compatibility API
// ============================================================================

/// Define a builtin by name.
let private defineWithMode (mode: QLang.BuiltinMode option) (name: string) (quotation: Expr<_>) =
    let profile = System.Environment.GetEnvironmentVariable("JS_BUILTIN_COMPILE_PROFILE") = "1"
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let (parameters, body) = extractParams quotation.Raw
    let hlBody =
        match mode with
        | Some mode -> QLang.compileBuiltinQuotationOnCompilerStack mode name body
        | None -> QLang.compileTypedQuotationOnCompilerStack name body
    if profile then
        let kind =
            match mode with
            | Some QLang.RuntimeGc -> "define-runtime-gc"
            | Some QLang.LowLevelNoGc -> "define-low-no-gc"
            | None -> "define"
        eprintfn
            "[builtin-quote] source=BuiltinRegistry kind=%s name=%s params=%d total=%dms"
            kind
            name
            parameters.Length
            sw.ElapsedMilliseconds
    pendingBuiltins.Add((name, (QLang.builtinNameIdent name body.Type, parameters), hlBody, None, mode))

let define (name: string) (quotation: Expr<_>) =
    defineWithMode None name quotation

let private defineLowLevel (name: string) (quotation: Expr<_>) =
    defineWithMode (Some QLang.LowLevelNoGc) name quotation

/// Extra runtime builtins supplied by a front-end other than the JS engine.
/// `Define` queues its definitions into the same batch as the JS runtime
/// builtins (so they are compiled together and can call each other);
/// `RegisterAliases` runs once that batch is compiled. The JS engine installs
/// none: its runtime contains only JS/runtime builtins.
type RuntimeBuiltinPack = {
    Name: string
    Define: unit -> unit
    RegisterAliases: unit -> unit
}

let mutable private runtimeBuiltinPacks : RuntimeBuiltinPack list = []

/// Install a runtime builtin pack. Call before the runtime is initialised.
let installRuntimeBuiltinPack (pack: RuntimeBuiltinPack) =
    if not (runtimeBuiltinPacks |> List.exists (fun existing -> existing.Name = pack.Name)) then
        runtimeBuiltinPacks <- runtimeBuiltinPacks @ [ pack ]

let registerAlias aliasName targetName =
    match Map.tryFind targetName builtinsByName with
    | Some target ->
        builtinsByName <- Map.add aliasName { target with Name = aliasName } builtinsByName
    | None ->
        failwithf "Cannot alias builtin '%s' to unknown target '%s'" aliasName targetName


let internal arrCompanionCapExpr : Expr<int64 -> int64> =
    let companionCapacityOffset = Js.QuoteLang.TypedPtr.Offsets.ArrayCompanionCapacity
    <@ fun (capOrCompanion: int64) ->
        let raw32 = int32 capOrCompanion
        if (raw32 &&& 7) = int32 Js.QuoteLang.TypedPtr.HeapHeader.SmiTag then
            int64 (decodeSmi (Val raw32))
        elif (raw32 &&& 7) = 0 && raw32 <> 0 then
            let mutable compAbs = toAbsolute (Val raw32)
            while load8i compAbs = Js.QuoteLang.TypedPtr.HeapTags.Forwarded do
                compAbs <- toAbsolute (load32i (compAbs + Js.QuoteLang.TypedPtr.Offsets.CapOrCompanionOffset))
            if load8i compAbs = Js.QuoteLang.TypedPtr.HeapTags.Object then
                let raw = int64 (load32int (compAbs + companionCapacityOffset))
                if raw > 0L then raw else 0L
            else 0L
        else 0L
    @>

let internal arrLiveCompanionExpr : Expr<int64 -> int64> = <@
    fun (companion: int64) ->
        let raw32 = int32 companion
        if (raw32 &&& 7) = 0 && raw32 <> 0 then
            let mutable compOff = int64 raw32
            let mutable compAbs = compOff + heapBase()
            while load8i compAbs = Js.QuoteLang.TypedPtr.HeapTags.Forwarded do
                compOff <- int64 (load32i (compAbs + Js.QuoteLang.TypedPtr.Offsets.CapOrCompanionOffset))
                compAbs <- compOff + heapBase()
            compOff
        else 0L
@>

/// Write a tag-Forwarded header with explicit capacity/slotCount and forwarding pointer.
/// Requires `slotCount` explicitly so GC sizing never loses allocated array capacity.
let internal arrWriteForwardHeaderExpr : Expr<int64 -> int64 -> int64 -> int64> = <@
    fun (oldArr: int64) (newArr: int64) (slotCount: int64) ->
        let oldHeader = int64 (load32i oldArr)
        let fwdHeader =
            Js.QuoteLang.TypedPtr.HeapTags.Forwarded
            ||| (oldHeader &&& Js.QuoteLang.TypedPtr.HeapHeader.MagicFieldMask)
            ||| ((slotCount &&& Js.QuoteLang.TypedPtr.HeapHeader.SlotCountMask) <<< Js.QuoteLang.TypedPtr.HeapHeader.SlotCountShift)
        store32i oldArr (int32 fwdHeader) |> ignore
        let newOffset = int32 (heapRef newArr)
        store32i (oldArr + Js.QuoteLang.TypedPtr.Offsets.CapOrCompanionOffset) newOffset |> ignore
        int64 newOffset
@>

/// Preserve true allocated capacity (not visible length) in tag-7 headers so
/// gcObjectSizeAt / old-space linear verification stays aligned after shrink+relocate.
let internal arrForwardOldExpr : Expr<int64 -> int64 -> int64> = <@
    fun (oldArr: int64) (newArr: int64) ->
        let oldHeader = int64 (load32i oldArr)
        let oldLenBits = (oldHeader >>> Js.QuoteLang.TypedPtr.HeapHeader.SlotCountShift) &&& Js.QuoteLang.TypedPtr.HeapHeader.SlotCountMask
        let oldCapBits =
            if oldLenBits = Js.QuoteLang.TypedPtr.HeapHeader.LargeArrayLengthSentinel then oldLenBits
            else
                let capFromComp = (%arrCompanionCapExpr) (int64 (load32i (oldArr + Js.QuoteLang.TypedPtr.Offsets.CapOrCompanionOffset)))
                if capFromComp > oldLenBits then capFromComp else oldLenBits
        (%arrWriteForwardHeaderExpr) oldArr newArr oldCapBits
@>

/// Keep recorded small-array capacity >= length when growing in place at the nursery frontier.
let internal arrUpdateInPlaceCapExpr : Expr<int64 -> int64 -> int64 -> unit> =
    let companionCapacityOffset = Js.QuoteLang.TypedPtr.Offsets.ArrayCompanionCapacity
    <@ fun (arrAbs: int64) (storedCap: int64) (newCap: int64) ->
        if newCap > storedCap then
            let compOrCap = int32 (load32i (arrAbs + Js.QuoteLang.TypedPtr.Offsets.CapOrCompanionOffset))
            if (compOrCap &&& 7) = 0 && compOrCap <> 0 then
                let mutable compAbs = toAbsolute (Val compOrCap)
                while load8i compAbs = Js.QuoteLang.TypedPtr.HeapTags.Forwarded do
                    compAbs <- toAbsolute (load32i (compAbs + Js.QuoteLang.TypedPtr.Offsets.CapOrCompanionOffset))
                if load8i compAbs = Js.QuoteLang.TypedPtr.HeapTags.Object then
                    store32i (compAbs + companionCapacityOffset) (int32 newCap) |> ignore
            else
                store32i (arrAbs + Js.QuoteLang.TypedPtr.Offsets.CapOrCompanionOffset) (int32 (mkSmi (int32 newCap))) |> ignore
    @>

let internal arrUpdateCompCapAfterForwardExpr : Expr<int64 -> int64 -> unit> =
    let companionCapacityOffset = Js.QuoteLang.TypedPtr.Offsets.ArrayCompanionCapacity
    <@ fun (newArr: int64) (newCap: int64) ->
        let compOrCap = int32 (load32i (newArr + Js.QuoteLang.TypedPtr.Offsets.CapOrCompanionOffset))
        if (compOrCap &&& 7) = 0 && compOrCap <> 0 then
            let mutable compAbs = toAbsolute (Val compOrCap)
            while load8i compAbs = Js.QuoteLang.TypedPtr.HeapTags.Forwarded do
                compAbs <- toAbsolute (load32i (compAbs + Js.QuoteLang.TypedPtr.Offsets.CapOrCompanionOffset))
            if load8i compAbs = Js.QuoteLang.TypedPtr.HeapTags.Object then
                store32i (compAbs + companionCapacityOffset) (int32 newCap) |> ignore
    @>

/// Initialize the builtin registry
/// Must be called before any builtin lookup.
/// registerExtra is called to register additional builtins (e.g. SpecBuiltins)
/// before the single batch compilation.
let initialize (jitCompiler: JitCompiler) (registerExtra: unit -> unit) =
    if initialized then ()
    else
        jit <- Some jitCompiler
        backend <- Some (Js.Asm.Backend.current ())

        // Auto-discover [<QuoteBuiltin>] stubs BEFORE any define calls
        Js.QuoteLang.QuoteLang.registerBuiltinAssembly (typeof<Js.QuoteLang.ArrayRuntime.ArrayPrototypeBrand>.Assembly)
        discoverQuoteBuiltins ()
        |> Seq.iter (fun mi -> QLang.registerBuiltinMethod mi)

        printfn "Compiling builtins..."

        // The checked allocators of the backend's storage primitives (docs/HEAP-LAYOUTS.md;
        // the layouts are Js.QuoteLang.TypedPtr.Offsets). The one way to allocate a block of
        // unbounded size: allocBytes collects when the nursery is full, puts a block the
        // nursery cannot take in old space (with its object maps) and zero-fills it, so every
        // slot reads as 0 ("not a reference") until it is written. A size no block can have
        // (negative, or past MaxBlockPayloadBytes, which also keeps the byte count far from
        // overflowing) throws the RangeError; one the heap has no room for throws it from
        // allocBytes.
        let slotsBlockHeader = int32 Js.QuoteLang.TypedPtr.Offsets.SlotsBlockHeader
        let blockLengthOff = Js.QuoteLang.TypedPtr.Offsets.BlockLength
        let blockDataOff = Js.QuoteLang.TypedPtr.Offsets.BlockData
        let maxBlockPayload = Js.QuoteLang.TypedPtr.Offsets.MaxBlockPayloadBytes
        let bytesBlockTag = Js.QuoteLang.TypedPtr.Offsets.BytesBlockTag
        define "heap_slots_alloc" <@ fun (count: int64) ->
            if count < 0L || count > maxBlockPayload / 4L then
                js_throw_range_error () |> ignore
                0
            else
                let a = allocBytes ((blockDataOff + count * 4L + 7L) &&& ~~~7L)
                store32i a slotsBlockHeader |> ignore
                store32i (a + blockLengthOff) (int32 count) |> ignore
                int32 (heapRef a)
        @>

        define "heap_bytes_alloc" <@ fun (count: int64) (width: int64) ->
            if (width <> 1L && width <> 2L && width <> 4L && width <> 8L)
               || count < 0L || count > maxBlockPayload / width then
                js_throw_range_error () |> ignore
                0
            else
                let a = allocBytes ((blockDataOff + count * width + 7L) &&& ~~~7L)
                store32i a (int32 (bytesBlockTag ||| (width <<< 8))) |> ignore
                store32i (a + blockLengthOff) (int32 count) |> ignore
                int32 (heapRef a)
        @>
        registerBuiltinGroup Js.Runtime.BigInt.operations.Raw

        // Bridge-private fetch response factory slot. The function value is
        // installed by QuoteLang bootstrap and read by the temporary fetch
        // compatibility surface without publishing an internal global name.
        define "browser_fetch_response_factory_get" <@ fun () ->
            load64i (contextBase() + ContextOffsets.FetchResponseFactory)
        @>

        define "browser_fetch_response_factory_set" <@ fun (factory: Val) ->
            store64i (contextBase() + ContextOffsets.FetchResponseFactory) (int64 factory) |> ignore
            3
        @>

        define "browser_fetch_complete_get" <@ fun () ->
            load64i (contextBase() + ContextOffsets.FetchCompleteHandler)
        @>

        define "browser_fetch_complete_set" <@ fun (handler: Val) ->
            store64i (contextBase() + ContextOffsets.FetchCompleteHandler) (int64 handler) |> ignore
            3
        @>

        define "browser_ws_dispatch_get" <@ fun () ->
            load64i (contextBase() + ContextOffsets.WsDispatchHandler)
        @>

        define "browser_ws_dispatch_set" <@ fun (handler: Val) ->
            store64i (contextBase() + ContextOffsets.WsDispatchHandler) (int64 handler) |> ignore
            3
        @>

        define "browser_rtc_dispatch_get" <@ fun () ->
            load64i (contextBase() + ContextOffsets.WebRtcDispatchHandler)
        @>

        define "browser_rtc_dispatch_set" <@ fun (handler: Val) ->
            store64i (contextBase() + ContextOffsets.WebRtcDispatchHandler) (int64 handler) |> ignore
            3
        @>

        define "browser_timer_run_for_get" <@ fun () ->
            load64i (contextBase() + ContextOffsets.TimerRunForFunction)
        @>

        define "browser_timer_run_for_set" <@ fun (handler: Val) ->
            store64i (contextBase() + ContextOffsets.TimerRunForFunction) (int64 handler) |> ignore
            3
        @>

        define "browser_dom_node_for_handle_get" <@ fun () ->
            load64i (contextBase() + ContextOffsets.DomNodeForHandleFunction)
        @>

        define "browser_dom_node_for_handle_set" <@ fun (handler: Val) ->
            store64i (contextBase() + ContextOffsets.DomNodeForHandleFunction) (int64 handler) |> ignore
            3
        @>

        define "browser_dom_host_handle_of_get" <@ fun () ->
            load64i (contextBase() + ContextOffsets.DomHostHandleOfFunction)
        @>

        define "browser_dom_host_handle_of_set" <@ fun (handler: Val) ->
            store64i (contextBase() + ContextOffsets.DomHostHandleOfFunction) (int64 handler) |> ignore
            3
        @>

        define "browser_dom_script_did_load_get" <@ fun () ->
            load64i (contextBase() + ContextOffsets.DomScriptDidLoadHandler)
        @>

        define "browser_dom_script_did_load_set" <@ fun (handler: Val) ->
            store64i (contextBase() + ContextOffsets.DomScriptDidLoadHandler) (int64 handler) |> ignore
            3
        @>

        define "js_has_exception" <@ fun () ->
            if load64i (contextBase() + ContextOffsets.ExceptionValue) <> 0L then 1L else 0L
        @>

        define "js_take_exception" <@ fun () ->
            let ctx = contextBase()
            let exnValue = load64i (ctx + ContextOffsets.ExceptionValue)
            if exnValue <> 0L then
                store64i (ctx + ContextOffsets.ExceptionValue) 0L |> ignore
                int32 exnValue
            else
                3
        @>

        // =========================================================================
        // Microtask queue enqueue
        // =========================================================================

        // Enqueue a closure onto the native microtask queue (context offsets 120/128).
        // Nodes are normal arrays: [callback, argsOrZero, nextNodeOrZero].
        define "microtask_enqueue" <@ fun (closure: Val) ->
            let nodeAbs = Arr.create NodeSlots.Count
            Arr.set nodeAbs NodeSlots.Callback closure
            Arr.set nodeAbs NodeSlots.Args (Val 0)
            Arr.set nodeAbs NodeSlots.Next (Val 0)
            let node = Arr.finish nodeAbs
            let ctx = contextBase()
            let tailNode = load64i (ctx + QueueOffsets.Tail)
            if tailNode = 0L then
                store64i (ctx + QueueOffsets.Head) (int64 node) |> ignore
                store64i (ctx + QueueOffsets.Tail) (int64 node) |> ignore
            else
                Arr.set (Arr.open_ (Val (int32 tailNode))) NodeSlots.Next node
                store64i (ctx + QueueOffsets.Tail) (int64 node) |> ignore
            3  // undefined
        @>

        // =========================================================================
        // Strict equality builtin (reference equality only for now)
        // =========================================================================

        // Strict equality (===) reference check only; used by older IR paths.
        define "strict_eq" <@ fun (a: Val) (b: Val) ->
            if a = b then 1 else 0
        @>

        // Strict equality same-value check: returns 5 (true) unless value is NaN.
        // NaN === NaN must return false per JS spec.
        define "strict_eq_same" <@ fun (v: Val) ->
            let tag = int32 v &&& 7
            if tag = 0 && int32 v <> 0 then
                let abs = toAbsolute v
                let ht = int64 (JsString.tag (JsString.header abs))  // heap tag byte
                if ht = 0L then  // HeapTag.Number
                    // Heap number - check for NaN
                    let bits = JsNumber.bits (JsNumber.header abs)
                    let exp = (bits >>> 52) &&& 0x7FFL
                    let man = bits &&& 0x000FFFFFFFFFFFFFL
                    if exp = 0x7FFL && man <> 0L then 4  // NaN: not equal to itself
                    else 5
                else 5  // same non-number heap object
            else 5  // same non-heap value
        @>

        // Grouped equality helpers/builtins.
        // This exercises shared direct helper references inside one quotation group.
        registerBuiltinGroup <@
            /// A Smi or a heap number (the bits of a negative number, -0 among them, are a
            /// negative int64, so "bits or -1" cannot tell a number from anything else).
            let isNumericValue (v: Val) =
                let tag = int32 v &&& 7
                if tag = 1 then 1L
                elif tag = 0 && int32 v <> 0 then
                    if int64 (JsString.tag (JsString.header (toAbsolute v))) = 0L then 1L else 0L
                else 0L

            let numericBits (v: Val) =
                if (int32 v &&& 7) = 1 then FloatI.fromInt (int64 (decodeSmi v))
                else JsNumber.bits (JsNumber.header (toAbsolute v))

            let strict_eq_slow (a: Val) (b: Val) =
                if int32 a = int32 b then
                    let tagA = int32 a &&& 7
                    if tagA = 0 && int32 a <> 0 then
                        let mutable absA = toAbsolute a
                        let mutable objTag0 = int64 (JsString.tag (JsString.header absA))
                        while objTag0 = 7L do
                            absA <- toAbsolute (load32i (absA + 4L))
                            objTag0 <- int64 (JsString.tag (JsString.header absA))
                        let objTag = int64 (JsString.tag (JsString.header absA))
                        if objTag = 0L then
                            let bits = JsNumber.bits (JsNumber.header absA)
                            let exp = (bits >>> 52) &&& 0x7FFL
                            let man = bits &&& 0x000FFFFFFFFFFFFFL
                            if exp = 0x7FFL && man <> 0L then 4
                            else 5
                        else 5
                    else 5
                else
                    let tagA = int32 a &&& 7
                    let tagB = int32 b &&& 7
                    if tagA <> tagB then
                        if (tagA &&& 0b110) = 0b100 && (tagB &&& 0b110) = 0b100 then 4
                        else 4
                    elif tagA = 1 then
                        4
                    elif tagA = 0 then
                        let mutable absA = toAbsolute a
                        let mutable absB = toAbsolute b
                        let mutable objTagA0 = int64 (JsString.tag (JsString.header absA))
                        while objTagA0 = 7L do
                            absA <- toAbsolute (load32i (absA + 4L))
                            objTagA0 <- int64 (JsString.tag (JsString.header absA))
                        let mutable objTagB0 = int64 (JsString.tag (JsString.header absB))
                        while objTagB0 = 7L do
                            absB <- toAbsolute (load32i (absB + 4L))
                            objTagB0 <- int64 (JsString.tag (JsString.header absB))
                        let hdrA = JsString.header absA
                        let hdrB = JsString.header absB
                        let objTagA = int64 (JsString.tag hdrA)
                        let objTagB = int64 (JsString.tag hdrB)
                        if objTagA <> objTagB then
                            4
                        elif load32int absA = Js.Runtime.BigInt.Header && load32int absB = Js.Runtime.BigInt.Header then
                            if bi_compare a b = 0L then 5 else 4
                        elif objTagA = 1L then
                            let lenA = int64 (JsString.length hdrA)
                            let lenB = int64 (JsString.length hdrB)
                            if lenA <> lenB then 4
                            else
                                let mutable eq = 1L
                                let mutable i = 0L
                                while i < lenA do
                                    if Str.get absA i <> Str.get absB i then eq <- 0L
                                    i <- i + 1L
                                if eq = 1L then 5 else 4
                        elif objTagA = 0L then
                            let bitsA = JsNumber.bits (JsNumber.header absA)
                            let bitsB = JsNumber.bits (JsNumber.header absB)
                            let expA = (bitsA >>> 52) &&& 0x7FFL
                            let manA = bitsA &&& 0x000FFFFFFFFFFFFFL
                            let expB = (bitsB >>> 52) &&& 0x7FFL
                            let manB = bitsB &&& 0x000FFFFFFFFFFFFFL
                            let isNaNA = expA = 0x7FFL && manA <> 0L
                            let isNaNB = expB = 0x7FFL && manB <> 0L
                            if isNaNA || isNaNB then 4
                            elif (bitsA &&& 0x7FFFFFFFFFFFFFFFL) = (bitsB &&& 0x7FFFFFFFFFFFFFFFL) then
                                if (bitsA &&& 0x7FFFFFFFFFFFFFFFL) = 0L then 5
                                elif bitsA = bitsB then 5
                                else 4
                            else 4
                        else
                            4
                    else
                        4

            let js_same_value (a: Val) (b: Val) =
                if int32 a = int32 b then
                    5
                else
                    let mutable liveA = a
                    let mutable absA = 0L
                    if int32 liveA <> 0 && (int32 liveA &&& 7) = 0 then
                        absA <- toAbsolute liveA
                        let mutable tagA = int64 (JsString.tag (JsString.header absA))
                        while tagA = 7L do
                            liveA <- load32i (absA + 4L)
                            absA <- toAbsolute liveA
                            tagA <- int64 (JsString.tag (JsString.header absA))
                    let mutable liveB = b
                    let mutable absB = 0L
                    if int32 liveB <> 0 && (int32 liveB &&& 7) = 0 then
                        absB <- toAbsolute liveB
                        let mutable tagB = int64 (JsString.tag (JsString.header absB))
                        while tagB = 7L do
                            liveB <- load32i (absB + 4L)
                            absB <- toAbsolute liveB
                            tagB <- int64 (JsString.tag (JsString.header absB))
                    if int32 liveA = int32 liveB then
                        5
                    elif isNumericValue liveA = 1L && isNumericValue liveB = 1L then
                        let bitsA = numericBits liveA
                        let bitsB = numericBits liveB
                        let expA = (bitsA >>> 52) &&& 0x7FFL
                        let manA = bitsA &&& 0x000FFFFFFFFFFFFFL
                        let expB = (bitsB >>> 52) &&& 0x7FFL
                        let manB = bitsB &&& 0x000FFFFFFFFFFFFFL
                        let isNaNA = expA = 0x7FFL && manA <> 0L
                        let isNaNB = expB = 0x7FFL && manB <> 0L
                        if isNaNA && isNaNB then 5
                        else
                            let absBitsA = bitsA &&& 0x7FFFFFFFFFFFFFFFL
                            let absBitsB = bitsB &&& 0x7FFFFFFFFFFFFFFFL
                            if absBitsA = 0L && absBitsB = 0L then
                                if bitsA = bitsB then 5 else 4
                            elif bitsA = bitsB then 5
                            else 4
                    elif int32 liveA <> 0 && int32 liveB <> 0 && ((int32 liveA ||| int32 liveB) &&& 7) = 0 then
                        let hdrA = JsString.header absA
                        let hdrB = JsString.header absB
                        let objTagA = int64 (JsString.tag hdrA)
                        let objTagB = int64 (JsString.tag hdrB)
                        if objTagA = 1L && objTagB = 1L then
                            let lenA = int64 (JsString.length hdrA)
                            let lenB = int64 (JsString.length hdrB)
                            if lenA <> lenB then 4
                            else
                                let mutable eq = 1L
                                let mutable i = 0L
                                while eq = 1L && i < lenA do
                                    if Str.get absA i <> Str.get absB i then eq <- 0L
                                    i <- i + 1L
                                if eq = 1L then 5 else 4
                        elif load32int absA = Js.Runtime.BigInt.Header && load32int absB = Js.Runtime.BigInt.Header then
                            if bi_compare liveA liveB = 0L then 5 else 4
                        else
                            4
                    else
                        4

            js_same_value
        @>

        // Loose equality (==): handles type coercion per JS spec
        // null == undefined → true
        // NaN == anything → false
        // HeapNumber vs Smi → numeric compare
        // Boolean → convert to Smi, retry
        // Returns tagged boolean: 4=false, 5=true
        define "loose_eq" <@ fun (a: Val) (b: Val) ->
            if int32 a = int32 b then
                // Same bit pattern: true unless NaN
                let tag = int32 a &&& 7
                if tag = 0 && int32 a <> 0 then
                    let abs = toAbsolute a
                    let ht = int64 (JsString.tag (JsString.header abs))  // heap tag byte
                    if ht = 0L then  // HeapTag.Number
                        let bits = JsNumber.bits (JsNumber.header abs)
                        let exp = (bits >>> 52) &&& 0x7FFL
                        let man = bits &&& 0x000FFFFFFFFFFFFFL
                        if exp = 0x7FFL && man <> 0L then 4  // NaN !== NaN
                        else 5
                    else 5
                else 5
            else
                let tagA = int32 a &&& 7
                let tagB = int32 b &&& 7
                // null == undefined (and vice versa)
                // null=2, undefined=3, so (tag & ~1) = 2 for both
                let aIsNullish = (tagA ||| 1) = 3  // tag is 2 or 3
                let bIsNullish = (tagB ||| 1) = 3
                if aIsNullish && bIsNullish then 5
                elif aIsNullish || bIsNullish then 4  // null/undefined != anything else
                else
                    // Convert booleans to Smi: false(4)→Smi(0)=1, true(5)→Smi(1)=9
                    let a2 = if tagA = 4 then Val 1 elif tagA = 5 then Val 9 else a
                    let b2 = if tagB = 4 then Val 1 elif tagB = 5 then Val 9 else b
                    if int32 a2 = int32 b2 then 5
                    else
                        let tagA2 = int32 a2 &&& 7
                        let tagB2 = int32 b2 &&& 7
                        // Both Smi → already compared above, must be different
                        if tagA2 = 1 && tagB2 = 1 then 4
                        else
                            // Determine heap types for each side (if heap pointer)
                            let htA = if tagA2 = 0 && int32 a2 <> 0 then int64 (JsString.tag (JsString.header (toAbsolute a2))) else -1L
                            let htB = if tagB2 = 0 && int32 b2 <> 0 then int64 (JsString.tag (JsString.header (toAbsolute b2))) else -1L
                            // HeapNum(0) vs HeapNum(0)
                            if htA = 0L && htB = 0L then
                                let bitsA = JsNumber.bits (JsNumber.header (toAbsolute a2))
                                let bitsB = JsNumber.bits (JsNumber.header (toAbsolute b2))
                                if bitsA = bitsB then
                                    let exp = (bitsA >>> 52) &&& 0x7FFL
                                    let man = bitsA &&& 0x000FFFFFFFFFFFFFL
                                    if exp = 0x7FFL && man <> 0L then 4 else 5
                                elif (bitsA ||| bitsB) &&& 0x7FFFFFFFFFFFFFFFL = 0L then 5
                                else 4
                            // HeapNum vs Smi
                            elif htA = 0L && tagB2 = 1 then
                                let bitsA = JsNumber.bits (JsNumber.header (toAbsolute a2))
                                let bitsB = FloatI.fromInt (int32 b2 >>> 3)
                                if bitsA = bitsB then 5
                                elif (bitsA ||| bitsB) &&& 0x7FFFFFFFFFFFFFFFL = 0L then 5
                                else 4
                            // Smi vs HeapNum
                            elif tagA2 = 1 && htB = 0L then
                                let bitsA = FloatI.fromInt (int32 a2 >>> 3)
                                let bitsB = JsNumber.bits (JsNumber.header (toAbsolute b2))
                                if bitsA = bitsB then 5
                                elif (bitsA ||| bitsB) &&& 0x7FFFFFFFFFFFFFFFL = 0L then 5
                                else 4
                            // String vs Smi: parse string to number
                            elif htA = 1L && tagB2 = 1 then
                                let s = toAbsolute a2
                                let len = Str.length s
                                let mutable result = 0L
                                let mutable i = 0L
                                let mutable neg = 0L
                                while i < len do
                                    let ws = Str.get s i
                                    if ws = 32L || ws = 9L || ws = 10L || ws = 13L then i <- i + 1L
                                    else i <- i + len + 1L
                                if i > len then i <- i - len - 1L
                                if i >= len then
                                    if Val 1 = b2 then 5 else 4  // "" → 0, compare Smi(0)=1 with b2
                                else
                                    if Str.get s i = 45L then neg <- 1L; i <- i + 1L
                                    elif Str.get s i = 43L then i <- i + 1L
                                    let mutable valid = 0L
                                    while i < len do
                                        let c = Str.get s i
                                        if c >= 48L && c <= 57L then
                                            result <- result * 10L + (c - 48L)
                                            valid <- 1L
                                        else i <- i + len + 1L
                                        i <- i + 1L
                                    let mutable trailOk = 1L
                                    if i > len then
                                        let actualEnd = i - len - 1L
                                        let mutable ti = actualEnd
                                        while ti < len do
                                            let tc = Str.get s ti
                                            if tc = 32L || tc = 9L || tc = 10L || tc = 13L then ti <- ti + 1L
                                            else trailOk <- 0L; ti <- len
                                    if valid = 1L && trailOk = 1L then
                                        let numA = mkSmi (int32 (if neg = 1L then -result else result))
                                        if numA = b2 then 5 else 4
                                    else 4
                            // Smi vs String: parse string to number
                            elif tagA2 = 1 && htB = 1L then
                                let s = toAbsolute b2
                                let len = Str.length s
                                let mutable result = 0L
                                let mutable i = 0L
                                let mutable neg = 0L
                                while i < len do
                                    let ws = Str.get s i
                                    if ws = 32L || ws = 9L || ws = 10L || ws = 13L then i <- i + 1L
                                    else i <- i + len + 1L
                                if i > len then i <- i - len - 1L
                                if i >= len then
                                    if a2 = Val 1 then 5 else 4  // "" → 0
                                else
                                    if Str.get s i = 45L then neg <- 1L; i <- i + 1L
                                    elif Str.get s i = 43L then i <- i + 1L
                                    let mutable valid = 0L
                                    while i < len do
                                        let c = Str.get s i
                                        if c >= 48L && c <= 57L then
                                            result <- result * 10L + (c - 48L)
                                            valid <- 1L
                                        else i <- i + len + 1L
                                        i <- i + 1L
                                    let mutable trailOk = 1L
                                    if i > len then
                                        let actualEnd = i - len - 1L
                                        let mutable ti = actualEnd
                                        while ti < len do
                                            let tc = Str.get s ti
                                            if tc = 32L || tc = 9L || tc = 10L || tc = 13L then ti <- ti + 1L
                                            else trailOk <- 0L; ti <- len
                                    if valid = 1L && trailOk = 1L then
                                        let numB = mkSmi (int32 (if neg = 1L then -result else result))
                                        if a2 = numB then 5 else 4
                                    else 4
                            // String vs HeapNum: parse string, compare as float
                            elif htA = 1L && htB = 0L then
                                let s = toAbsolute a2
                                let len = Str.length s
                                let mutable result = 0L
                                let mutable i = 0L
                                let mutable neg = 0L
                                while i < len do
                                    let ws = Str.get s i
                                    if ws = 32L || ws = 9L || ws = 10L || ws = 13L then i <- i + 1L
                                    else i <- i + len + 1L
                                if i > len then i <- i - len - 1L
                                if i >= len then
                                    let bitsB = Num.bits (toAbsolute b2)
                                    if bitsB &&& 0x7FFFFFFFFFFFFFFFL = 0L then 5 else 4
                                else
                                    if Str.get s i = 45L then neg <- 1L; i <- i + 1L
                                    elif Str.get s i = 43L then i <- i + 1L
                                    let mutable valid = 0L
                                    while i < len do
                                        let c = Str.get s i
                                        if c >= 48L && c <= 57L then
                                            result <- result * 10L + (c - 48L)
                                            valid <- 1L
                                        else i <- i + len + 1L
                                        i <- i + 1L
                                    let mutable trailOk = 1L
                                    if i > len then
                                        let actualEnd = i - len - 1L
                                        let mutable ti = actualEnd
                                        while ti < len do
                                            let tc = Str.get s ti
                                            if tc = 32L || tc = 9L || tc = 10L || tc = 13L then ti <- ti + 1L
                                            else trailOk <- 0L; ti <- len
                                    if valid = 1L && trailOk = 1L then
                                        let bitsA = FloatI.fromInt (if neg = 1L then -result else result)
                                        let bitsB = Num.bits (toAbsolute b2)
                                        if bitsA = bitsB then 5
                                        elif (bitsA ||| bitsB) &&& 0x7FFFFFFFFFFFFFFFL = 0L then 5
                                        else 4
                                    else 4
                            // HeapNum vs String: parse string, compare as float
                            elif htA = 0L && htB = 1L then
                                let s = toAbsolute b2
                                let len = Str.length s
                                let mutable result = 0L
                                let mutable i = 0L
                                let mutable neg = 0L
                                while i < len do
                                    let ws = Str.get s i
                                    if ws = 32L || ws = 9L || ws = 10L || ws = 13L then i <- i + 1L
                                    else i <- i + len + 1L
                                if i > len then i <- i - len - 1L
                                if i >= len then
                                    let bitsA = Num.bits (toAbsolute a2)
                                    if bitsA &&& 0x7FFFFFFFFFFFFFFFL = 0L then 5 else 4
                                else
                                    if Str.get s i = 45L then neg <- 1L; i <- i + 1L
                                    elif Str.get s i = 43L then i <- i + 1L
                                    let mutable valid = 0L
                                    while i < len do
                                        let c = Str.get s i
                                        if c >= 48L && c <= 57L then
                                            result <- result * 10L + (c - 48L)
                                            valid <- 1L
                                        else i <- i + len + 1L
                                        i <- i + 1L
                                    let mutable trailOk = 1L
                                    if i > len then
                                        let actualEnd = i - len - 1L
                                        let mutable ti = actualEnd
                                        while ti < len do
                                            let tc = Str.get s ti
                                            if tc = 32L || tc = 9L || tc = 10L || tc = 13L then ti <- ti + 1L
                                            else trailOk <- 0L; ti <- len
                                    if valid = 1L && trailOk = 1L then
                                        let bitsB = FloatI.fromInt (if neg = 1L then -result else result)
                                        let bitsA = Num.bits (toAbsolute a2)
                                        if bitsA = bitsB then 5
                                        elif (bitsA ||| bitsB) &&& 0x7FFFFFFFFFFFFFFFL = 0L then 5
                                        else 4
                                    else 4
                            // String vs String: compare content
                            elif htA = 1L && htB = 1L then
                                let sA = toAbsolute a2
                                let sB = toAbsolute b2
                                let lenA = Str.length sA
                                let lenB = Str.length sB
                                if lenA <> lenB then 4
                                else
                                    let mutable si = 0L
                                    let mutable eq = 1L
                                    while si < lenA && eq = 1L do
                                        if Str.get sA si <> Str.get sB si then eq <- 0L
                                        si <- si + 1L
                                    if eq = 1L then 5 else 4
                            else 4  // incompatible types (obj vs obj, etc.)
        @>

        // =========================================================================
        // Array builtins
        // =========================================================================

        // Allocate small array with Smi-encoded length
        define "small_arr_alloc" <@ fun (len: Val) ->
            let rawLen = int64 (decodeSmi len)
            // Arr.create writes the length and the capacity (do NOT re-write +4: for a large array it is
            // the raw Length field, see arr_alloc).
            let a = Arr.create rawLen
            // Initialize element slots to the array-hole sentinel. Reads map it to
            // undefined, while iteration helpers can still distinguish holes from
            // explicit undefined elements.
            let mutable i = 0L
            while i < rawLen do
                Arr.set a i (Val 7)
                i <- i + 1L
            Arr.finish a
        @>

        // Get array shape: 0 = small (inline), 1 = large (trie)
        define "arr_shape" <@ fun (arr: Val) ->
            let a = Arr.open_ arr
            let tag = int64 (JsArray.tag (JsArray.header a))
            tag - 4L  // 4 -> 0 (small), 5 -> 1 (large)
        @>

        // Get array length
        define "arr_len" <@ fun (arr: Val) ->
            Arr.length (Arr.open_ arr)
        @>

        // Allocate array (same as small for now)
        let arrSmallDataOff = Js.QuoteLang.TypedPtr.Offsets.ArrayData
        let arrLargeDataOff = Js.QuoteLang.TypedPtr.Offsets.LargeArrayData
        let arrLargeSentinel = Js.QuoteLang.TypedPtr.Offsets.LargeArrayLengthSentinel
        define "arr_alloc" <@ fun (len: Val) ->
            let rawLen = int64 (decodeSmi len)
            // Arr.create writes the full header (companion for small arrays;
            // length + capacity for large). Do NOT re-write +4 here: for a large
            // array +4 is the raw Length field, so a smi write would corrupt it.
            let a = Arr.create rawLen
            // Initialize element slots to the array-hole sentinel. Reads map it to
            // undefined, while iteration helpers can still distinguish holes from
            // explicit undefined elements.
            let aOff =
                if ((int64 (load32i a) >>> 16) &&& 0xFFFFL) = arrLargeSentinel then arrLargeDataOff
                else arrSmallDataOff
            let aBase = a + aOff
            let mutable i = 0L
            while i < rawLen do
                store32i (aBase + i * 4L) 7 |> ignore
                i <- i + 1L
            Arr.finish a
        @>

        define "arr_copy_dense_range" <@ fun (dst: Val) (dstStart: int64) (src: Val) ->
            let s = Arr.open_ src
            let d = Arr.open_ dst
            let len = Arr.length s
            let dLen = Arr.length d
            if dstStart < 0L || dstStart + len > dLen then
                0L
            else
                let sOff =
                    if ((int64 (load32i s) >>> 16) &&& 0xFFFFL) = arrLargeSentinel then arrLargeDataOff
                    else arrSmallDataOff
                let dOff =
                    if ((int64 (load32i d) >>> 16) &&& 0xFFFFL) = arrLargeSentinel then arrLargeDataOff
                    else arrSmallDataOff
                let sBase = s + sOff
                let dBase = d + dOff + dstStart * 4L
                let mutable i = 0L
                let mutable hitHole = false
                while i < len && not hitHole do
                    let mutable v = load32i (sBase + i * 4L)
                    if v = Val 7 then
                        hitHole <- true
                    else
                        if (int32 v &&& 7) = 0 && int32 v <> 0 then
                            let mutable absV = toAbsolute v
                            let mutable ht = load8i absV
                            while ht = 7L do
                                v <- JsForwarding.forwarded (JsForwarding.header absV)
                                absV <- toAbsolute v
                                ht <- load8i absV
                        store32i (dBase + i * 4L) (int32 v) |> ignore
                        i <- i + 1L
                i
        @>

        // Allocate an empty array with reserved inline capacity. Arr.create
        // records the capacity in the small +4 Smi or large +8 raw field;
        // reset only the visible length after initializing the reserved slots.
        define "arr_alloc_empty_capacity" <@ fun (cap: Val) ->
            let rawCap = int64 (decodeSmi cap)
            let a = Arr.create rawCap
            let mutable i = 0L
            while i < rawCap do
                Arr.set a i (Val 7)
                i <- i + 1L
            let result = Arr.finish a
            Arr.setLength a 0L
            result
        @>

        // Get element from array (idx is Smi-encoded)
        define "arr_get" <@ fun (arr: Val) (idx: Val) ->
            let index =
                let tag = int32 idx &&& 7
                if tag = 1 then int64 (decodeSmi idx)
                elif tag = 0 && int32 idx <> 0 then
                    let absIdx = toAbsolute idx
                    if load8i absIdx = 0L then
                        let bits = Num.bits absIdx
                        let sign = (bits >>> 63) &&& 1L
                        let exp = (bits >>> 52) &&& 0x7FFL
                        let man = bits &&& 0x000FFFFFFFFFFFFFL
                        let intPart =
                            if exp = 0x7FFL then 0L
                            elif exp = 0L then 0L
                            else
                                let e = exp - 1023L
                                if e < 0L || e > 62L then 0L
                                else
                                    let mant = (1L <<< 52) ||| man
                                    if e >= 52L then mant <<< int (e - 52L)
                                    else mant >>> int (52L - e)
                        if sign = 1L then -intPart else intPart
                    else 0L
                else 0L
            if index < 0L then Val 3
            else
                let a = Arr.open_ arr
                let len = Arr.length a
                if index < len then
                    // Arr.get discriminates small ArrayData vs large LargeArrayData.
                    let mutable value = Arr.get a index
                    if value = Val 7 then
                        value <- Val 3
                    elif int32 value &&& 7 = 0 && int32 value <> 0 then
                        let mutable absValue = toAbsolute value
                        let mutable heapTag = load8i absValue
                        while heapTag = 7L do
                            value <- (JsForwarding.forwarded (JsForwarding.header absValue))
                            absValue <- toAbsolute value
                            heapTag <- load8i absValue
                    value
                else
                    Val 3
        @>

        // Get element from array when the caller already has a decoded integer index.
        define "arr_get_index" <@ fun (arr: Val) (index: int64) ->
            if index < 0L then Val 3
            else
                let a = Arr.open_ arr
                let len = Arr.length a
                if index < len then
                    let mutable value = Arr.get a index
                    if value = Val 7 then
                        value <- Val 3
                    elif int32 value &&& 7 = 0 && int32 value <> 0 then
                        let mutable absValue = toAbsolute value
                        let mutable heapTag = load8i absValue
                        while heapTag = 7L do
                            value <- (JsForwarding.forwarded (JsForwarding.header absValue))
                            absValue <- toAbsolute value
                            heapTag <- load8i absValue
                    value
                else
                    Val 3
        @>

        // Own-index presence for sparse arrays. Holes/deleted elements use slot
        // value 7; explicit JS undefined is slot value 3 and is present.
        define "arr_has_index" <@ fun (arr: Val) (idx: Val) ->
            let index =
                let tag = int32 idx &&& 7
                if tag = 1 then int64 (decodeSmi idx)
                else -1L
            if index < 0L then
                0L
            else
                let a = Arr.open_ arr
                let len = Arr.length a
                if index < len then
                    // Arr.get discriminates small ArrayData vs large LargeArrayData.
                    let value = int64 (Arr.get a index)
                    if value <> 7L then 1L else 0L
                else
                    0L
        @>

        let allocEndOffset = Js.Runtime.Context.ContextOffsets.AllocEnd
        let companionCapacityOffset = Js.QuoteLang.TypedPtr.Offsets.ArrayCompanionCapacity
        let plainCtxValueOff = Js.Runtime.Context.ContextOffsets.AccessorSetterValue
        let closureRoot0Off = Js.Runtime.Context.ContextOffsets.AccessorGetterFn
        let closureRoot1Off = Js.Runtime.Context.ContextOffsets.AccessorThisObj
        let closureRoot2Off = Js.Runtime.Context.ContextOffsets.AccessorSetterValue
        let closureRoot3Off = Js.Runtime.Context.ContextOffsets.AccessorSetterFn
        let closureRoot4Off = Js.Runtime.Context.ContextOffsets.AccessorSetterThisObj

        // Set element in array (idx is Smi-encoded)
        // If idx extends past current length, update length to idx+1.
        let largeArrayMapRefForSet = Js.QuoteLang.TypedPtr.Offsets.LargeArrayMapRef
        define "arr_set" <@ fun (arr: Val) (idx: Val) (value: Val) ->
            let a = Arr.open_ arr
            let i =
                let tag = int32 idx &&& 7
                if tag = 1 then int64 (decodeSmi idx)
                elif tag = 0 && int32 idx <> 0 then
                    let absIdx = toAbsolute idx
                    if load8i absIdx = 0L then
                        let bits = Num.bits absIdx
                        let sign = (bits >>> 63) &&& 1L
                        let exp = (bits >>> 52) &&& 0x7FFL
                        let man = bits &&& 0x000FFFFFFFFFFFFFL
                        let intPart =
                            if exp = 0x7FFL then 0L
                            elif exp = 0L then 0L
                            else
                                let e = exp - 1023L
                                if e < 0L || e > 62L then 0L
                                else
                                    let mant = (1L <<< 52) ||| man
                                    if e >= 52L then mant <<< int (e - 52L)
                                    else mant >>> int (52L - e)
                        if sign = 1L then -intPart else intPart
                    else 0L
                else 0L
            // An array with a companion may be non-extensible (no new element), or have
            // sealed (no new element) or frozen elements (no write): Object.preventExtensions
            // / seal / freeze. The write is ignored, as a failed [[Set]] in sloppy code.
            let companionBits =
                if ((int64 (load32int a) >>> 16) &&& 0xFFFFL) = 0xFFFFL then int64 (load32i (a + largeArrayMapRefForSet))
                else int64 (load32i (a + 4L))
            let integrity =
                if companionBits <> 0L && (companionBits &&& 7L) = 0L then obj_integrity_level arr else 0L
            let writable =
                if integrity = 0L then true
                elif integrity >= 3L then false
                else i >= 0L && i < Arr.length a && int32 (Arr.get a i) <> 7
            if i >= 0L && writable then
                let len = Arr.length a
                if i < len then
                    // In-bounds write: safe, slot is already allocated
                    Arr.set a i value
                elif ((int64 (load32int a) >>> 16) &&& 0xFFFFL) = 0xFFFFL || (i + 1L) >= 0xFFFFL then
                    // Large layout (already large, or extending past the 16-bit small
                    // cap). Mirrors the push large path with hole-fill up to i.
                    let aLarge = ((int64 (load32int a) >>> 16) &&& 0xFFFFL) = 0xFFFFL
                    let newLen = i + 1L
                    let curCap = if aLarge then int64 (load32int (a + 8L)) else 0L
                    if aLarge && newLen <= curCap then
                        let mutable zi = len
                        while zi < i do
                            Arr.set a zi (Val 7)
                            zi <- zi + 1L
                        Arr.set a i value
                        Arr.setLength a newLen
                    else
                        store64i (contextBase() + plainCtxValueOff) (int64 value) |> ignore
                        let dbl = len * 2L
                        let c0 = if dbl > newLen then dbl else newLen
                        let newCap = if c0 < 16L then 16L else c0
                        let newArr = Arr.create newCap
                        let oldArr = Arr.open_ arr
                        let valueNow = Val (int32 (load64i (contextBase() + plainCtxValueOff)))
                        let compOff = (%arrLiveCompanionExpr) (int64 (load32i (oldArr + (if aLarge then 12L else 4L))))
                        if compOff <> 0L then
                            store32i (newArr + 12L) (int32 compOff) |> ignore
                        let mutable ci = 0L
                        while ci < len do
                            Arr.set newArr ci (Arr.get oldArr ci)
                            ci <- ci + 1L
                        while ci < i do
                            Arr.set newArr ci (Val 7)
                            ci <- ci + 1L
                        Arr.set newArr i valueNow
                        Arr.setLength newArr newLen
                        let newEnd = newArr + 16L + newCap * 4L
                        let newAligned = (newEnd + 7L) &&& -8L
                        allocPtrSet newAligned |> ignore
                        (%arrForwardOldExpr) oldArr newArr |> ignore
                else
                    // Extension write: check for collision like method_arr_push
                    let cur = allocPtr()
                    let newLen = i + 1L
                    let pastEnd = a + 8L + newLen * 4L
                    let aligned = (pastEnd + 7L) &&& -8L
                    let allocEnd = load64i(contextBase() + allocEndOffset)
                    let storedCap = (%arrCompanionCapExpr) (int64 (load32i (a + 4L)))
                    let cap = if storedCap > len then storedCap else len
                    let reservedEnd = (a + 8L + cap * 4L + 7L) &&& -8L
                    let withinReservedCapacity = newLen <= cap
                    if (a < load64i (contextBase() + ContextOffsets.OldGenBase) && ((reservedEnd < cur && not withinReservedCapacity) || aligned > allocEnd)) || (a >= load64i (contextBase() + ContextOffsets.OldGenBase) && not withinReservedCapacity) then
                // (An array in old space grows in place within its capacity and is relocated
                // only past it.)
                        // Collision or nursery-end growth: relocate array through Arr.create.
                        store64i (contextBase() + plainCtxValueOff) (int64 value) |> ignore
                        let newLen = i + 1L
                        // This branch fills the new array through small-layout offsets, so
                        // its capacity must stay below the large-layout sentinel: Arr.create
                        // builds the large layout from 65,535 slots up, and doubling did ask
                        // for that from 32,768 elements on (the first element then overwrote
                        // the capacity field - the collector sized the array by a string
                        // reference). newLen itself is below the sentinel here.
                        let newCap = if newLen < 4L then 8L elif newLen * 2L >= 0xFFFFL then 0xFFFEL else newLen * 2L
                        let newArr = Arr.create newCap
                        // Arr.create can trigger GC, so reopen the old array from its tagged
                        // root before reading or forwarding old contents.
                        let oldArr = Arr.open_ arr
                        let valueNow = Val (int32 (load64i (contextBase() + plainCtxValueOff)))
                        let compOff = (%arrLiveCompanionExpr) (int64 (load32i (oldArr + 4L)))
                        if compOff <> 0L then
                            store32i (newArr + 4L) (int32 compOff) |> ignore
                        else
                            store32i (newArr + 4L) (int32 (mkSmi (int32 newCap))) |> ignore
                        let mutable ci = 0L
                        while ci < len do
                            store32i (newArr + 8L + ci * 4L) (int32 (load32i (oldArr + 8L + ci * 4L))) |> ignore
                            ci <- ci + 1L
                        // Zero gap between old length and new index with holes.
                        while ci < i do
                            store32i (newArr + 8L + ci * 4L) 7 |> ignore
                            ci <- ci + 1L
                        store32i (newArr + 8L + i * 4L) (int32 valueNow) |> ignore
                        Arr.setLength newArr newLen
                        let newEnd = newArr + 8L + newCap * 4L
                        let newAligned = (newEnd + 7L) &&& -8L
                        allocPtrSet newAligned |> ignore
                        (%arrForwardOldExpr) oldArr newArr |> ignore
                        (%arrUpdateCompCapAfterForwardExpr) newArr newCap
                    else
                        // No collision: write in place
                        // Zero gap between old length and new index with holes.
                        let mutable zi = len
                        while zi < i do
                            store32i (a + 8L + zi * 4L) 7 |> ignore
                            zi <- zi + 1L
                        Arr.set a i value
                        Arr.setLength a (i + 1L)
                        (%arrUpdateInPlaceCapExpr) a storedCap (i + 1L)
                        Arr.finish a |> ignore
            value
        @>

        let ctxArrOff = Js.Runtime.Context.ContextOffsets.AccessorGetterFn
        let ctxIdxOff = Js.Runtime.Context.ContextOffsets.AccessorThisObj
        let ctxValueOff = Js.Runtime.Context.ContextOffsets.AccessorSetterValue
        define "arr_set_ctx" <@ fun () ->
            let ctx = contextBase()
            let arr = Val (int32 (load64i (ctx + ctxArrOff)))
            let idx = Val (int32 (load64i (ctx + ctxIdxOff)))
            let value = Val (int32 (load64i (ctx + ctxValueOff)))
            let a = Arr.open_ arr
            let i =
                let tag = int32 idx &&& 7
                if tag = 1 then int64 (decodeSmi idx)
                elif tag = 0 && int32 idx <> 0 then
                    let absIdx = toAbsolute idx
                    if load8i absIdx = 0L then
                        let bits = Num.bits absIdx
                        let sign = (bits >>> 63) &&& 1L
                        let exp = (bits >>> 52) &&& 0x7FFL
                        let man = bits &&& 0x000FFFFFFFFFFFFFL
                        let intPart =
                            if exp = 0x7FFL then 0L
                            elif exp = 0L then 0L
                            else
                                let e = exp - 1023L
                                if e < 0L || e > 62L then 0L
                                else
                                    let mant = (1L <<< 52) ||| man
                                    if e >= 52L then mant <<< int (e - 52L)
                                    else mant >>> int (52L - e)
                        if sign = 1L then -intPart else intPart
                    else 0L
                else 0L
            if i >= 0L then
                let len = Arr.length a
                if i < len then
                    Arr.set a i value
                elif (((int64 (load32int a)) >>> 16) &&& 0xFFFFL) = 0xFFFFL || i + 1L >= 0xFFFFL then
                    let oldLarge = (((int64 (load32int a)) >>> 16) &&& 0xFFFFL) = 0xFFFFL
                    let newLen = i + 1L
                    let curCap = if oldLarge then int64 (load32int (a + 8L)) else 0L
                    if oldLarge && newLen <= curCap then
                        let mutable zi = len
                        while zi < i do
                            Arr.set a zi (Val 7)
                            zi <- zi + 1L
                        Arr.set a i value
                        Arr.setLength a newLen
                    else
                        let doubled = len * 2L
                        let needed = if doubled > newLen then doubled else newLen
                        let newCap = if needed < 0xFFFFL then 0xFFFFL else needed
                        let newArr = Arr.create newCap
                        let oldArr = Arr.open_ arr
                        let compOff = (%arrLiveCompanionExpr) (int64 (load32i (oldArr + (if oldLarge then 12L else 4L))))
                        if compOff <> 0L then
                            store32i (newArr + 12L) (int32 compOff) |> ignore
                        let mutable ci = 0L
                        while ci < len do
                            Arr.set newArr ci (Arr.get oldArr ci)
                            ci <- ci + 1L
                        while ci < i do
                            Arr.set newArr ci (Val 7)
                            ci <- ci + 1L
                        Arr.set newArr i (Val (int32 (load64i (ctx + ctxValueOff))))
                        Arr.setLength newArr newLen
                        let newEnd = newArr + 16L + newCap * 4L
                        allocPtrSet ((newEnd + 7L) &&& -8L) |> ignore
                        let newOffset = (%arrForwardOldExpr) oldArr newArr
                        store64i (ctx + ctxArrOff) newOffset |> ignore
                else
                    let cur = allocPtr()
                    let newLen = i + 1L
                    let pastEnd = a + 8L + newLen * 4L
                    let aligned = (pastEnd + 7L) &&& -8L
                    let allocEnd = load64i(contextBase() + allocEndOffset)
                    let storedCap = (%arrCompanionCapExpr) (int64 (load32i (a + 4L)))
                    let cap = if storedCap > len then storedCap else len
                    let reservedEnd = (a + 8L + cap * 4L + 7L) &&& -8L
                    let withinReservedCapacity = newLen <= cap
                    if (a < load64i (contextBase() + ContextOffsets.OldGenBase) && ((reservedEnd < cur && not withinReservedCapacity) || aligned > allocEnd)) || (a >= load64i (contextBase() + ContextOffsets.OldGenBase) && not withinReservedCapacity) then
                // (An array in old space grows in place within its capacity and is relocated
                // only past it.)
                        // Small-layout offsets below, as in arr_set: stay under the sentinel.
                        let newCap = if newLen < 4L then 8L elif newLen * 2L >= 0xFFFFL && newLen < 0xFFFFL then 0xFFFEL else newLen * 2L
                        let newArr = Arr.create newCap
                        let oldArr = Arr.open_ arr
                        let valueNow = Val (int32 (load64i (ctx + ctxValueOff)))
                        let compOff = (%arrLiveCompanionExpr) (int64 (load32i (oldArr + 4L)))
                        if compOff <> 0L then
                            store32i (newArr + 4L) (int32 compOff) |> ignore
                        else
                            store32i (newArr + 4L) (int32 (mkSmi (int32 newCap))) |> ignore
                        let mutable ci = 0L
                        while ci < len do
                            store32i (newArr + 8L + ci * 4L) (int32 (load32i (oldArr + 8L + ci * 4L))) |> ignore
                            ci <- ci + 1L
                        while ci < i do
                            store32i (newArr + 8L + ci * 4L) 7 |> ignore
                            ci <- ci + 1L
                        store32i (newArr + 8L + i * 4L) (int32 valueNow) |> ignore
                        Arr.setLength newArr newLen
                        let newEnd = newArr + 8L + newCap * 4L
                        let newAligned = (newEnd + 7L) &&& -8L
                        allocPtrSet newAligned |> ignore
                        let newOffset = (%arrForwardOldExpr) oldArr newArr
                        (%arrUpdateCompCapAfterForwardExpr) newArr newCap
                        store64i (ctx + ctxArrOff) newOffset |> ignore
                    else
                        let mutable zi = len
                        while zi < i do
                            store32i (a + 8L + zi * 4L) 7 |> ignore
                            zi <- zi + 1L
                        let valueNow = Val (int32 (load64i (ctx + ctxValueOff)))
                        Arr.set a i valueNow
                        Arr.setLength a (i + 1L)
                        (%arrUpdateInPlaceCapExpr) a storedCap (i + 1L)
                        Arr.finish a |> ignore
            int64 value
        @>

        // Set array length
        define "small_arr_set_len" <@ fun (arr: Val) (len: Val) ->
            let rawLen =
                if (int32 len &&& 7) = 1 then int64 (decodeSmi len)
                elif (int32 len &&& 7) = 0 && int32 len <> 0 then
                    let absLen = toAbsolute len
                    if load8i absLen = 0L then
                        let bits = Num.bits absLen
                        let sign = (bits >>> 63) &&& 1L
                        let exp = (bits >>> 52) &&& 0x7FFL
                        let man = bits &&& 0x000FFFFFFFFFFFFFL
                        let intPart =
                            if exp = 0x7FFL then 0L
                            elif exp = 0L then 0L
                            else
                                let e = exp - 1023L
                                if e < 0L || e > 62L then 0L
                                else
                                    let mant = (1L <<< 52) ||| man
                                    if e >= 52L then mant <<< int (e - 52L)
                                    else mant >>> int (52L - e)
                        if sign = 1L then -intPart else intPart
                    else int64 len
                else int64 len
            Arr.setLength (Arr.open_ arr) rawLen
            len
        @>

        // Push element to array (with collision detection)
        define "arr_push" <@ fun (arr: Val) (value: Val) ->
            let mutable arrLive = arr
            if (int32 arrLive &&& 7) = 0 && int32 arrLive <> 0 then
                let mutable arrAbs = int64 arrLive + heapBase()
                let mutable arrTag = load8i arrAbs
                while arrTag = 7L do
                    arrLive <- load32i (arrAbs + 4L)
                    arrAbs <- int64 arrLive + heapBase()
                    arrTag <- load8i arrAbs
            let mutable valueLive = value
            if (int32 valueLive &&& 7) = 0 && int32 valueLive <> 0 then
                let mutable valueAbs = int64 valueLive + heapBase()
                let mutable valueTag = load8i valueAbs
                while valueTag = 7L do
                    valueLive <- load32i (valueAbs + 4L)
                    valueAbs <- int64 valueLive + heapBase()
                    valueTag <- load8i valueAbs
            let a = Arr.open_ arrLive
            let oldLen = Arr.length a
            let newLen = oldLen + 1L
            // Large layout: already large (length-field sentinel set) OR pushing past
            // the 16-bit small cap (>= 65535; small holds 0..65534, 0xFFFF is the sentinel).
            let aLarge = ((int64 (load32int a) >>> 16) &&& 0xFFFFL) = 0xFFFFL
            if aLarge || newLen >= 0xFFFFL then
                let curCap = if aLarge then int64 (load32i (a + 8L)) else 0L
                if aLarge && newLen <= curCap then
                    Arr.set a oldLen valueLive
                    Arr.setLength a newLen
                    mkSmi (int32 newLen)
                else
                    store64i (contextBase() + plainCtxValueOff) (int64 valueLive) |> ignore
                    let dbl = oldLen * 2L
                    let need = newLen
                    let c0 = if dbl > need then dbl else need
                    let newCap = if c0 < 16L then 16L else c0
                    let newArr = Arr.create newCap
                    let oldArr = Arr.open_ arrLive
                    let valueNow = Val (int32 (load64i (contextBase() + plainCtxValueOff)))
                    let compOff = (%arrLiveCompanionExpr) (int64 (load32i (oldArr + (if aLarge then 12L else 4L))))
                    if compOff <> 0L then
                        store32i (newArr + 12L) (int32 compOff) |> ignore
                    let mutable ci = 0L
                    while ci < oldLen do
                        Arr.set newArr ci (Arr.get oldArr ci)
                        ci <- ci + 1L
                    Arr.set newArr oldLen valueNow
                    Arr.setLength newArr newLen
                    let newEnd = newArr + 16L + newCap * 4L
                    let newAligned = (newEnd + 7L) &&& -8L
                    allocPtrSet newAligned |> ignore
                    (%arrForwardOldExpr) oldArr newArr |> ignore
                    mkSmi (int32 newLen)
            else
            let cur = allocPtr()
            let pastEnd = a + 8L + newLen * 4L
            let aligned = (pastEnd + 7L) &&& -8L
            let allocEnd = load64i(contextBase() + allocEndOffset)
            let storedCap = (%arrCompanionCapExpr) (int64 (load32i (a + 4L)))
            let cap = if storedCap > oldLen then storedCap else oldLen
            let reservedEnd = (a + 8L + cap * 4L + 7L) &&& -8L
            let withinReservedCapacity = newLen <= cap
            if (a < load64i (contextBase() + ContextOffsets.OldGenBase) && ((reservedEnd < cur && not withinReservedCapacity) || aligned > allocEnd)) || (a >= load64i (contextBase() + ContextOffsets.OldGenBase) && not withinReservedCapacity) then
                // (An array in old space grows in place within its capacity and is relocated
                // only past it.)
                // Collision or nursery-end growth: relocate array.
                store64i (contextBase() + plainCtxValueOff) (int64 valueLive) |> ignore
                let newCap = if oldLen < 4L then 8L elif oldLen * 2L >= 0xFFFFL then 0xFFFEL else oldLen * 2L
                let newArr = Arr.create newCap
                // Arr.create can trigger GC, so reopen the old array from its tagged
                // root before reading/copying any old contents.
                let oldArr = Arr.open_ arrLive
                let valueNow = Val (int32 (load64i (contextBase() + plainCtxValueOff)))
                let compOff = (%arrLiveCompanionExpr) (int64 (load32i (oldArr + 4L)))
                if compOff <> 0L then
                    store32i (newArr + 4L) (int32 compOff) |> ignore
                else
                    store32i (newArr + 4L) (int32 (mkSmi (int32 newCap))) |> ignore
                let mutable ci = 0L
                while ci < oldLen do
                    Arr.set newArr ci (Arr.get oldArr ci)
                    ci <- ci + 1L
                Arr.set newArr oldLen valueNow
                Arr.setLength newArr newLen
                Arr.finish newArr |> ignore
                let newEnd = newArr + 8L + newCap * 4L
                let newAligned = (newEnd + 7L) &&& -8L
                allocPtrSet newAligned |> ignore
                (%arrForwardOldExpr) oldArr newArr |> ignore
                (%arrUpdateCompCapAfterForwardExpr) newArr newCap
            else
                // No collision: write in place
                Arr.set a oldLen valueLive
                Arr.setLength a newLen
                (%arrUpdateInPlaceCapExpr) a storedCap newLen
                Arr.finish a |> ignore
                if aligned > cur then
                    allocPtrSet aligned |> ignore
            valueLive
        @>

        // Fix up alloc pointer after spread-style pushes.
        // Spread arrays are allocated with size 0 then pushed past the header.
        // This re-reads the array's length from the header and bumps the alloc
        // pointer to account for the actual number of elements.
        define "arr_fixup_alloc" <@ fun (arr: Val) ->
            let a = Arr.open_ arr
            Arr.finish a |> ignore
            arr
        @>

        // Pop element from array
        define "arr_pop" <@ fun (arr: Val) ->
            let a = Arr.open_ arr
            let oldLen = Arr.length a
            if oldLen > 0L then
                let newLen = oldLen - 1L
                let value = Arr.get a newLen
                Arr.setLength a newLen
                if int32 value = 7 then Val 3 else value
            else
                Val 3  // undefined
        @>

        // Get array length as Smi
        define "arr_len_smi" <@ fun (arr: Val) ->
            mkSmi (int32 (Arr.length (Arr.open_ arr)))
        @>

        // Debug: get raw array header (for debugging heap corruption)
        // Returns the raw 32-bit header value as Smi (contains tag + length)
        define "debug_arr_raw_len" <@ fun (arr: Val) ->
            let a = Arr.open_ arr
            let rawHeader = load32int a
            mkSmi rawHeader
        @>

        // Debug: return heap offset of array after following forwarding pointers
        // This gives the "identity" of the array — if it changes, the forwarding chain changed
        define "debug_arr_addr" <@ fun (arr: Val) ->
            let a = Arr.open_ arr
            let offset = int32 (heapRef a)
            mkSmi offset
        @>

        // Runtime-safe length: check heap tag, return array/string length as Smi
        // HeapTag: Number=0, String=1, Object=2, Function=3, Array=4
        define "runtime_length" <@ fun (v: Val) ->
            let tag = int32 v &&& 7
            if tag = 0 && int32 v <> 0 then
                let abs = Arr.open_ v  // same as v + heapBase
                let ht = int32 (load8i abs)
                if ht = 4 then
                    // Array (tag=4): length from header
                    mkSmi (int32 (Arr.length abs))
                elif ht = 1 then
                    // String (tag=1): length from header
                    mkSmi (int32 (Str.length abs))
                else Val 3  // undefined
            else Val 3  // undefined
        @>

        // =========================================================================
        // Array method builtins (for Level 14 tests)
        // =========================================================================

        // push: append element, return new length as Smi
        // Detects when pushing would overwrite other heap objects and relocates
        // the array to the allocation frontier with doubled capacity.
        // The old array header is replaced with a forwarding pointer (tag=7).
        define "method_arr_push" <@ fun (arr: Val) (value: Val) ->
            let mutable arrLive = arr
            if (int32 arrLive &&& 7) = 0 && int32 arrLive <> 0 then
                let mutable arrAbs = int64 arrLive + heapBase()
                let mutable arrTag = load8i arrAbs
                while arrTag = 7L do
                    arrLive <- load32i (arrAbs + 4L)
                    arrAbs <- int64 arrLive + heapBase()
                    arrTag <- load8i arrAbs
            let mutable valueLive = value
            if (int32 valueLive &&& 7) = 0 && int32 valueLive <> 0 then
                let mutable valueAbs = int64 valueLive + heapBase()
                let mutable valueTag = load8i valueAbs
                while valueTag = 7L do
                    valueLive <- load32i (valueAbs + 4L)
                    valueAbs <- int64 valueLive + heapBase()
                    valueTag <- load8i valueAbs
            let a = Arr.open_ arrLive
            let oldLen = Arr.length a
            let newLen = oldLen + 1L
            // Large layout: already large (length-field sentinel set) OR pushing past
            // the 16-bit small cap (>= 65535; small holds 0..65534, 0xFFFF is the sentinel).
            let aLarge = ((int64 (load32int a) >>> 16) &&& 0xFFFFL) = 0xFFFFL
            if aLarge || newLen >= 0xFFFFL then
                let curCap = if aLarge then int64 (load32i (a + 8L)) else 0L
                if aLarge && newLen <= curCap then
                    Arr.set a oldLen valueLive
                    Arr.setLength a newLen
                    mkSmi (int32 newLen)
                else
                    store64i (contextBase() + plainCtxValueOff) (int64 valueLive) |> ignore
                    let dbl = oldLen * 2L
                    let need = newLen
                    let c0 = if dbl > need then dbl else need
                    let newCap = if c0 < 16L then 16L else c0
                    let newArr = Arr.create newCap
                    let oldArr = Arr.open_ arrLive
                    let valueNow = Val (int32 (load64i (contextBase() + plainCtxValueOff)))
                    let compOff = (%arrLiveCompanionExpr) (int64 (load32i (oldArr + (if aLarge then 12L else 4L))))
                    if compOff <> 0L then
                        store32i (newArr + 12L) (int32 compOff) |> ignore
                    let mutable ci = 0L
                    while ci < oldLen do
                        Arr.set newArr ci (Arr.get oldArr ci)
                        ci <- ci + 1L
                    Arr.set newArr oldLen valueNow
                    Arr.setLength newArr newLen
                    let newEnd = newArr + 16L + newCap * 4L
                    let newAligned = (newEnd + 7L) &&& -8L
                    allocPtrSet newAligned |> ignore
                    (%arrForwardOldExpr) oldArr newArr |> ignore
                    mkSmi (int32 newLen)
            else
            let cur = allocPtr()
            let pastEnd = a + 8L + newLen * 4L
            let aligned = (pastEnd + 7L) &&& -8L
            let allocEnd = load64i(contextBase() + allocEndOffset)
            let storedCap = (%arrCompanionCapExpr) (int64 (load32i (a + 4L)))
            let cap = if storedCap > oldLen then storedCap else oldLen
            let reservedEnd = (a + 8L + cap * 4L + 7L) &&& -8L
            let withinReservedCapacity = newLen <= cap
            if (a < load64i (contextBase() + ContextOffsets.OldGenBase) && ((reservedEnd < cur && not withinReservedCapacity) || aligned > allocEnd)) || (a >= load64i (contextBase() + ContextOffsets.OldGenBase) && not withinReservedCapacity) then
                // (An array in old space grows in place within its capacity and is relocated
                // only past it.)
                // Collision or nursery-end growth: relocate to a fresh array.
                store64i (contextBase() + plainCtxValueOff) (int64 valueLive) |> ignore
                let newCap = if oldLen < 4L then 8L elif oldLen * 2L >= 0xFFFFL then 0xFFFEL else oldLen * 2L
                let newArr = Arr.create newCap
                // Arr.create can trigger GC, so reopen the old array from its tagged
                // root before reading/copying any old contents.
                let oldArr = Arr.open_ arrLive
                let valueNow = Val (int32 (load64i (contextBase() + plainCtxValueOff)))
                let compOff = (%arrLiveCompanionExpr) (int64 (load32i (oldArr + 4L)))
                if compOff <> 0L then
                    store32i (newArr + 4L) (int32 compOff) |> ignore
                else
                    store32i (newArr + 4L) (int32 (mkSmi (int32 newCap))) |> ignore
                // Copy existing elements
                let mutable ci = 0L
                while ci < oldLen do
                    Arr.set newArr ci (Arr.get oldArr ci)
                    ci <- ci + 1L
                // Write new element
                Arr.set newArr oldLen valueNow
                Arr.setLength newArr newLen
                Arr.finish newArr |> ignore
                // Bump alloc pointer past the new array's full capacity
                let newEnd = newArr + 8L + newCap * 4L
                let newAligned = (newEnd + 7L) &&& -8L
                allocPtrSet newAligned |> ignore
                // Write forwarding marker at old location: tag=7 at byte 0, new heap offset at +4
                (%arrForwardOldExpr) oldArr newArr |> ignore
                (%arrUpdateCompCapAfterForwardExpr) newArr newCap
                mkSmi (int32 newLen)
            else
                // No collision: write in place (array is at allocation frontier)
                Arr.set a oldLen valueLive
                Arr.setLength a newLen
                (%arrUpdateInPlaceCapExpr) a storedCap newLen
                Arr.finish a |> ignore
                if aligned > cur then
                    allocPtrSet aligned |> ignore
                mkSmi (int32 newLen)
        @>

        define "method_arr_push_ctx" <@ fun () ->
            let ctx = contextBase()
            let mutable arrLive = Val (int32 (load64i (ctx + ctxArrOff)))
            if (int32 arrLive &&& 7) = 0 && int32 arrLive <> 0 then
                let mutable arrAbs = int64 arrLive + heapBase()
                let mutable arrTag = load8i arrAbs
                while arrTag = 7L do
                    arrLive <- load32i (arrAbs + 4L)
                    arrAbs <- int64 arrLive + heapBase()
                    arrTag <- load8i arrAbs
                store64i (ctx + ctxArrOff) (int64 arrLive) |> ignore
            let mutable valueLive = Val (int32 (load64i (ctx + ctxValueOff)))
            if (int32 valueLive &&& 7) = 0 && int32 valueLive <> 0 then
                let mutable valueAbs = int64 valueLive + heapBase()
                let mutable valueTag = load8i valueAbs
                while valueTag = 7L do
                    valueLive <- load32i (valueAbs + 4L)
                    valueAbs <- int64 valueLive + heapBase()
                    valueTag <- load8i valueAbs
                store64i (ctx + ctxValueOff) (int64 valueLive) |> ignore
            let a = Arr.open_ arrLive
            let oldLen = Arr.length a
            let newLen = oldLen + 1L
            let aLarge = ((int64 (load32int a) >>> 16) &&& 0xFFFFL) = 0xFFFFL
            if aLarge || newLen >= 0xFFFFL then
                let curCap = if aLarge then int64 (load32i (a + 8L)) else 0L
                if aLarge && newLen <= curCap then
                    Arr.set a oldLen valueLive
                    Arr.setLength a newLen
                    mkSmi (int32 newLen)
                else
                    store64i (contextBase() + plainCtxValueOff) (int64 valueLive) |> ignore
                    let dbl = oldLen * 2L
                    let c0 = if dbl > newLen then dbl else newLen
                    let newCap = if c0 < 16L then 16L else c0
                    let newArr = Arr.create newCap
                    let oldArr = Arr.open_ arrLive
                    let valueNow = Val (int32 (load64i (contextBase() + plainCtxValueOff)))
                    let compOff = (%arrLiveCompanionExpr) (int64 (load32i (oldArr + (if aLarge then 12L else 4L))))
                    if compOff <> 0L then
                        store32i (newArr + 12L) (int32 compOff) |> ignore
                    let mutable ci = 0L
                    while ci < oldLen do
                        Arr.set newArr ci (Arr.get oldArr ci)
                        ci <- ci + 1L
                    Arr.set newArr oldLen valueNow
                    Arr.setLength newArr newLen
                    let newEnd = newArr + 16L + newCap * 4L
                    let newAligned = (newEnd + 7L) &&& -8L
                    allocPtrSet newAligned |> ignore
                    let newOffset = (%arrForwardOldExpr) oldArr newArr
                    store64i (ctx + ctxArrOff) newOffset |> ignore
                    mkSmi (int32 newLen)
            else
            let cur = allocPtr()
            let pastEnd = a + 8L + newLen * 4L
            let aligned = (pastEnd + 7L) &&& -8L
            let allocEnd = load64i(contextBase() + allocEndOffset)
            let storedCap = (%arrCompanionCapExpr) (int64 (load32i (a + 4L)))
            let cap = if storedCap > oldLen then storedCap else oldLen
            let reservedEnd = (a + 8L + cap * 4L + 7L) &&& -8L
            let withinReservedCapacity = newLen <= cap
            if (a < load64i (contextBase() + ContextOffsets.OldGenBase) && ((reservedEnd < cur && not withinReservedCapacity) || aligned > allocEnd)) || (a >= load64i (contextBase() + ContextOffsets.OldGenBase) && not withinReservedCapacity) then
                // (An array in old space grows in place within its capacity and is relocated
                // only past it.)
                let newCap = if oldLen < 4L then 8L elif oldLen * 2L >= 0xFFFFL then 0xFFFEL else oldLen * 2L
                let newArr = Arr.create newCap
                let oldArr = Arr.open_ arrLive
                let valueNow = Val (int32 (load64i (ctx + ctxValueOff)))
                let compOff = (%arrLiveCompanionExpr) (int64 (load32i (oldArr + 4L)))
                if compOff <> 0L then
                    store32i (newArr + 4L) (int32 compOff) |> ignore
                else
                    store32i (newArr + 4L) (int32 (mkSmi (int32 newCap))) |> ignore
                let mutable ci = 0L
                while ci < oldLen do
                    Arr.set newArr ci (Arr.get oldArr ci)
                    ci <- ci + 1L
                Arr.set newArr oldLen valueNow
                Arr.setLength newArr newLen
                Arr.finish newArr |> ignore
                let newEnd = newArr + 8L + newCap * 4L
                let newAligned = (newEnd + 7L) &&& -8L
                allocPtrSet newAligned |> ignore
                let newOffset = (%arrForwardOldExpr) oldArr newArr
                (%arrUpdateCompCapAfterForwardExpr) newArr newCap
                store64i (ctx + ctxArrOff) newOffset |> ignore
                mkSmi (int32 newLen)
            else
                Arr.set a oldLen valueLive
                Arr.setLength a newLen
                (%arrUpdateInPlaceCapExpr) a storedCap newLen
                Arr.finish a |> ignore
                if aligned > cur then
                    allocPtrSet aligned |> ignore
                mkSmi (int32 newLen)
        @>

        // pop: remove last element, return it
        define "method_arr_pop" <@ fun (arr: Val) ->
            let a = Arr.open_ arr
            let oldLen = Arr.length a
            if oldLen > 0L then
                let newLen = oldLen - 1L
                let value = Arr.get a newLen
                // Arr.setLength discriminates small (packed bits 16-31) vs large
                // (32-bit field); the manual packed write wrapped large lengths.
                Arr.setLength a newLen
                if int32 value = 7 then Val 3 else value
            else
                Val 3  // undefined
        @>

        // shift: remove first element, shift remaining left, return removed
        define "method_arr_shift" <@ fun (arr: Val) ->
            let a = Arr.open_ arr
            let oldLen = Arr.length a
            if oldLen > 0L then
                let first = Arr.get a 0L
                for i = 0 to int oldLen - 2 do
                    Arr.set a (int64 i) (Arr.get a (int64 i + 1L))
                Arr.setLength a (oldLen - 1L)
                if int32 first = 7 then Val 3 else first
            else
                Val 3  // undefined
        @>

        // unshift: insert at position 0, return new length as Smi
        define "method_arr_unshift" <@ fun (arr: Val) (value: Val) ->
            let mutable arrLive = arr
            if (int32 arrLive &&& 7) = 0 && int32 arrLive <> 0 then
                let mutable arrAbs = int64 arrLive + heapBase()
                let mutable arrTag = load8i arrAbs
                while arrTag = 7L do
                    arrLive <- load32i (arrAbs + 4L)
                    arrAbs <- int64 arrLive + heapBase()
                    arrTag <- load8i arrAbs
            let mutable valueLive = value
            if (int32 valueLive &&& 7) = 0 && int32 valueLive <> 0 then
                let mutable valueAbs = int64 valueLive + heapBase()
                let mutable valueTag = load8i valueAbs
                while valueTag = 7L do
                    valueLive <- load32i (valueAbs + 4L)
                    valueAbs <- int64 valueLive + heapBase()
                    valueTag <- load8i valueAbs
            let a = Arr.open_ arrLive
            let oldLen = Arr.length a
            let newLen = oldLen + 1L
            let oldLarge = ((int64 (load32int a) >>> 16) &&& 0xFFFFL) = 0xFFFFL
            let cur = allocPtr()
            let pastEnd = a + 8L + newLen * 4L
            let aligned = (pastEnd + 7L) &&& -8L
            let allocEnd = load64i(contextBase() + allocEndOffset)
            let storedCap =
                if oldLarge then int64 (load32int (a + 8L))
                else (%arrCompanionCapExpr) (int64 (load32i (a + 4L)))
            let cap = if storedCap > oldLen then storedCap else oldLen
            let reservedEnd = (a + 8L + cap * 4L + 7L) &&& -8L
            let withinReservedCapacity = newLen <= cap
            if oldLarge || newLen >= 0xFFFFL then
                if oldLarge && newLen <= cap then
                    let mutable j = oldLen
                    while j > 0L do
                        Arr.set a j (Arr.get a (j - 1L))
                        j <- j - 1L
                    Arr.set a 0L valueLive
                    Arr.setLength a newLen
                    mkSmi (int32 newLen)
                else
                    store64i (contextBase() + closureRoot0Off) (int64 arrLive) |> ignore
                    store64i (contextBase() + plainCtxValueOff) (int64 valueLive) |> ignore
                    let doubled = oldLen * 2L
                    let c0 = if doubled > newLen then doubled else newLen
                    let newCap = if c0 < 0xFFFFL then 0xFFFFL else c0
                    let newArr = Arr.create newCap
                    let oldArr = Arr.open_ (Val (int32 (load64i (contextBase() + closureRoot0Off))))
                    let compOff = (%arrLiveCompanionExpr) (int64 (load32i (oldArr + (if oldLarge then 12L else 4L))))
                    if compOff <> 0L then
                        store32i (newArr + 12L) (int32 compOff) |> ignore
                    let mutable j = 0L
                    while j < oldLen do
                        Arr.set newArr (j + 1L) (Arr.get oldArr j)
                        j <- j + 1L
                    Arr.set newArr 0L (Val (int32 (load64i (contextBase() + plainCtxValueOff))))
                    Arr.setLength newArr newLen
                    allocPtrSet ((newArr + 16L + newCap * 4L + 7L) &&& -8L) |> ignore
                    (%arrForwardOldExpr) oldArr newArr |> ignore
                    mkSmi (int32 newLen)
            elif (a < load64i (contextBase() + ContextOffsets.OldGenBase) && ((reservedEnd < cur && not withinReservedCapacity) || aligned > allocEnd)) || (a >= load64i (contextBase() + ContextOffsets.OldGenBase) && not withinReservedCapacity) then
                // (An array in old space grows in place within its capacity and is relocated
                // only past it.)
                // Collision: relocate to a new array at the allocation frontier
                store64i (contextBase() + closureRoot0Off) (int64 arrLive) |> ignore
                store64i (contextBase() + plainCtxValueOff) (int64 valueLive) |> ignore
                let newCap = if newLen < 4L then 8L elif newLen * 2L >= 0xFFFFL then 0xFFFEL else newLen * 2L
                let newArr = Arr.create newCap
                let arrNow = Val (int32 (load64i (contextBase() + closureRoot0Off)))
                let oldArr = Arr.open_ arrNow
                let valueNow = Val (int32 (load64i (contextBase() + plainCtxValueOff)))
                let compOff = (%arrLiveCompanionExpr) (int64 (load32i (oldArr + 4L)))
                if compOff <> 0L then
                    store32i (newArr + 4L) (int32 compOff) |> ignore
                else
                    store32i (newArr + 4L) (int32 (mkSmi (int32 newCap))) |> ignore
                // Copy existing elements shifted by 1
                let mutable ci = 0L
                while ci < oldLen do
                    Arr.set newArr (ci + 1L) (Arr.get oldArr ci)
                    ci <- ci + 1L
                // Write new element at index 0
                Arr.set newArr 0L valueNow
                Arr.setLength newArr newLen
                Arr.finish newArr |> ignore
                // Bump alloc pointer past the new array's full capacity
                let newEnd = newArr + 8L + newCap * 4L
                let newAligned = (newEnd + 7L) &&& -8L
                allocPtrSet newAligned |> ignore
                // Write forwarding marker at old location
                (%arrForwardOldExpr) oldArr newArr |> ignore
                (%arrUpdateCompCapAfterForwardExpr) newArr newCap
                mkSmi (int32 newLen)
            else
                // No collision: shift in place
                let rec shiftUp (i: int64) : int64 =
                    if i > 0L then
                        Arr.set a i (Arr.get a (i - 1L)) |> ignore
                        shiftUp (i - 1L)
                    else 0L
                shiftUp oldLen |> ignore
                Arr.set a 0L valueLive |> ignore
                Arr.setLength a newLen
                (%arrUpdateInPlaceCapExpr) a storedCap newLen
                Arr.finish a |> ignore
                if aligned > cur then
                    allocPtrSet aligned |> ignore
                mkSmi (int32 newLen)
        @>

        // indexOf: find element, return Smi index or Smi(-1)
        define "method_arr_indexOf" <@ fun (arr: Val) (elem: Val) ->
            let a = Arr.open_ arr
            let len = Arr.length a
            let elemTag = int32 elem &&& 7
            let mutable result = -1L
            let mutable i = 0L
            while i < len do
                let v = Arr.get a i
                if v = elem then
                    result <- i; i <- len  // found, break
                elif elemTag = 0 && int32 elem <> 0 && (int32 v &&& 7) = 0 && int32 v <> 0 then
                    // Both heap: check if both strings
                    let htE = load8i (toAbsolute elem)
                    let htV = load8i (toAbsolute v)
                    if htE = 1L && htV = 1L then
                        let sE = toAbsolute elem
                        let sV = toAbsolute v
                        let lenE = Str.length sE
                        let lenV = Str.length sV
                        if lenE = lenV then
                            let mutable eq = 1L
                            let mutable j = 0L
                            while j < lenE do
                                if Str.get sE j <> Str.get sV j then
                                    eq <- 0L; j <- lenE
                                j <- j + 1L
                            if eq = 1L then result <- i; i <- len
                i <- i + 1L
            mkSmi (int32 result)
        @>

        // indexOf with fromIndex: find element starting at fromIndex
        define "method_arr_indexOf_from" <@ fun (arr: Val) (elem: Val) (fromSmi: Val) ->
            let a = Arr.open_ arr
            let len = Arr.length a
            let mutable start = int64 (decodeSmi fromSmi)
            if start < 0L then start <- len + start
            if start < 0L then start <- 0L
            let elemTag = int32 elem &&& 7
            let mutable result = -1L
            let mutable i = start
            while i < len do
                let v = Arr.get a i
                if v = elem then
                    result <- i; i <- len
                elif elemTag = 0 && int32 elem <> 0 && (int32 v &&& 7) = 0 && int32 v <> 0 then
                    let htE = load8i (toAbsolute elem)
                    let htV = load8i (toAbsolute v)
                    if htE = 1L && htV = 1L then
                        let sE = toAbsolute elem
                        let sV = toAbsolute v
                        let lenE = Str.length sE
                        let lenV = Str.length sV
                        if lenE = lenV then
                            let mutable eq = 1L
                            let mutable j = 0L
                            while j < lenE do
                                if Str.get sE j <> Str.get sV j then
                                    eq <- 0L; j <- lenE
                                j <- j + 1L
                            if eq = 1L then result <- i; i <- len
                i <- i + 1L
            mkSmi (int32 result)
        @>

        // includes: check if element exists, return true(5)/false(4)
        define "method_arr_includes" <@ fun (arr: Val) (elem: Val) ->
            let a = Arr.open_ arr
            let len = Arr.length a
            let elemTag = int32 elem &&& 7
            let mutable found = 0L
            let mutable i = 0L
            while i < len do
                let v = Arr.get a i
                if v = elem then found <- 1L; i <- len
                elif elemTag = 0 && int32 elem <> 0 && (int32 v &&& 7) = 0 && int32 v <> 0 then
                    let htE = load8i (toAbsolute elem)
                    let htV = load8i (toAbsolute v)
                    if htE = 1L && htV = 1L then
                        let sE = toAbsolute elem
                        let sV = toAbsolute v
                        let lenE = Str.length sE
                        let lenV = Str.length sV
                        if lenE = lenV then
                            let mutable eq = 1L
                            let mutable j = 0L
                            while j < lenE do
                                if Str.get sE j <> Str.get sV j then
                                    eq <- 0L; j <- lenE
                                j <- j + 1L
                            if eq = 1L then found <- 1L; i <- len
                i <- i + 1L
            if found = 1L then 5 else 4
        @>

        // reverse: in-place reverse, return arr
        define "method_arr_reverse" <@ fun (arr: Val) ->
            let a = Arr.open_ arr
            let len = Arr.length a
            let rec reverseLoop (lo: int64) (hi: int64) : int64 =
                if lo < hi then
                    let loVal = Arr.get a lo
                    let hiVal = Arr.get a hi
                    Arr.set a lo hiVal |> ignore
                    Arr.set a hi loVal |> ignore
                    reverseLoop (lo + 1L) (hi - 1L)
                else 0L
            reverseLoop 0L (len - 1L) |> ignore
            arr
        @>

        // slice: create new array from range [start, end), Smi-encoded
        define "method_arr_slice" <@ fun (arr: Val) (startSmi: Val) (endSmi: Val) ->
            let a = Arr.open_ arr
            let len = Arr.length a
            let mutable startIdx = int64 (decodeSmi startSmi)
            let mutable endIdx = int64 (decodeSmi endSmi)
            // Handle negative indices (relative to end)
            if startIdx < 0L then startIdx <- len + startIdx
            if startIdx < 0L then startIdx <- 0L
            if endIdx < 0L then endIdx <- len + endIdx
            if endIdx < 0L then endIdx <- 0L
            if endIdx > len then endIdx <- len
            let newLen = endIdx - startIdx
            if newLen <= 0L then
                let emptyArr = Arr.create 0L
                Arr.finish emptyArr
            else
                let newArr = Arr.create newLen
                let aLive = Arr.open_ arr
                Arr.copy newArr 0L aLive startIdx newLen
                Arr.finish newArr
        @>

        // Array.concat: concatenate array with another array or scalar value
        define "method_arr_concat" <@ fun (arr: Val) (other: Val) ->
            let a1 = Arr.open_ arr
            let len1 = Arr.length a1
            let otherTag = int64 other &&& 7L
            // Check if other is a heap pointer to an array (heapTag 4, 5, or 7=forwarding)
            let isArr =
                if otherTag = 0L && int32 other <> 0 then
                    // Follow forwarding pointers (tag 7) to find the real heap tag
                    let mutable absPtr = toAbsolute other
                    let mutable ht = load8i absPtr
                    while ht = 7L do
                        absPtr <- int64 (load32i (absPtr + 4L)) + heapBase()
                        ht <- load8i absPtr
                    if ht = 4L || ht = 5L then 1L else 0L
                else 0L
            if isArr = 1L then
                // Array concat
                let a2 = Arr.open_ other
                let len2 = Arr.length a2
                let newArr = Arr.create (len1 + len2)
                let a1Live = Arr.open_ arr
                let a2Live = Arr.open_ other
                Arr.copy newArr 0L a1Live 0L len1
                Arr.copy newArr len1 a2Live 0L len2
                Arr.finish newArr
            else
                // Scalar: append single element
                let newArr = Arr.create (len1 + 1L)
                let a1Live = Arr.open_ arr
                Arr.copy newArr 0L a1Live 0L len1
                Arr.set newArr len1 other
                Arr.finish newArr
        @>

        // Array.fill: fill array elements with a value (mutates, returns array)
        define "method_arr_fill" <@ fun (arr: Val) (value: Val) ->
            let a = Arr.open_ arr
            let len = Arr.length a
            for i = 0 to int len - 1 do
                Arr.set a (int64 i) value
            arr
        @>

        // Array.splice: remove deleteCount elements at start, return removed as new array
        define "method_arr_splice" <@ fun (arr: Val) (startSmi: Val) (deleteCountSmi: Val) ->
            let a = Arr.open_ arr
            let len = Arr.length a
            let start = int64 (decodeSmi startSmi)
            let deleteCount = int64 (decodeSmi deleteCountSmi)
            let mutable s = start
            if s < 0L then s <- len + s
            if s < 0L then s <- 0L
            if s > len then s <- len
            let mutable dc = deleteCount
            if dc < 0L then dc <- 0L
            if dc > len - s then dc <- len - s
            // Copy removed elements to result
            let newArr = Arr.create dc
            let aLive = Arr.open_ arr
            Arr.copy newArr 0L aLive s dc
            // Shift remaining elements left
            let mutable j = s
            while j < len - dc do
                Arr.set aLive j (Arr.get aLive (j + dc))
                j <- j + 1L
            Arr.setLength aLive (len - dc)
            Arr.finish newArr
        @>

        // Array.sort: in-place bubble sort, returns original array
        define "method_arr_sort_numeric" <@ fun (arr: Val) ->
            let a = Arr.open_ arr
            let len = Arr.length a
            let mutable swapped = 1L
            while swapped = 1L do
                swapped <- 0L
                let mutable i = 0L
                while i < len - 1L do
                    let aVal = Arr.get a i
                    let bVal = Arr.get a (i + 1L)
                    if int32 aVal > int32 bVal then
                        Arr.set a i bVal
                        Arr.set a (i + 1L) aVal
                        swapped <- 1L
                    i <- i + 1L
            arr
        @>

        // =========================================================================
        // Array.isArray builtin
        // =========================================================================

        // Check if a value is a JsArray (heap pointer with tag byte = 4)
        define "arr_is_array" <@ fun (value: Val) ->
            let tag = int32 value &&& 7
            if tag = 0 then
                if int32 value <> 0 then
                    let a = Arr.open_ value
                    let heapTag = load8i a
                    if heapTag = 4L then 5 else 4  // true/false
                else 4
            else 4
        @>

        define "normalize_heap_value" <@ fun (value: Val) ->
            if (int32 value &&& 7) = 0 && int32 value <> 0 then
                let mutable bits = value
                let mutable abs = toAbsolute bits
                let mutable heapTag = load8i abs
                while heapTag = 7L do
                    bits <- load32i (abs + 4L)
                    abs <- toAbsolute bits
                    heapTag <- load8i abs
                bits
            else
                value
        @>

        // Check if a value is a RegExp object (heap tag 6)
        define "is_regex" <@ fun (value: Val) ->
            let tag = int32 value &&& 7
            if tag = 0 then
                if int32 value <> 0 then
                    let heapTag = load8i (toAbsolute value)
                    if heapTag = 6L then 5 else 4  // true/false
                else 4
            else 4
        @>

        // Check if a value is an object type (Object/Function/Array) — used by `new` to decide
        // whether to return constructor result or the created object.
        // Must follow forwarding pointers (tag=7) from array push reallocation.
        define "is_ctor_result" <@ fun (value: Val) ->
            let tag = int32 value &&& 7
            if tag = 0 then
                if int32 value <> 0 then
                    let mutable addr = toAbsolute value
                    let mutable heapTag = load8i addr
                    // Follow forwarding pointers (HeapTag 7 = forwarded)
                    while heapTag = 7L do
                        addr <- toAbsolute (load32i (addr + 4L))
                        heapTag <- load8i addr
                    // HeapTag 2=Object, 3=Function, 4=Array, 5=Symbol, 6=RegExp are "object" types
                    if heapTag >= 2L && heapTag <= 6L then 5 else 4  // true/false
                else 4
            else 4
        @>

        // Check if a RegExp has the global flag (flag bit 0)
        define "regex_is_global" <@ fun (value: Val) ->
            let tag = int32 value &&& 7
            if tag = 0 then
                if int32 value <> 0 then
                    let addr = toAbsolute value
                    let heapTag = load8i addr
                    if heapTag = 6L then
                        let flags = load8i (addr + 1L)
                        if flags &&& 1L <> 0L then 5 else 4
                    else 4
                else 4
            else 4
        @>

        // Get regex lastIndex as SMI
        define "regex_get_last_index" <@ fun (value: Val) ->
            let tag = int32 value &&& 7
            if tag = 0 then
                if int32 value <> 0 then
                    let addr = toAbsolute value
                    let heapTag = load8i addr
                    if heapTag = 6L then
                        let li = int64 (load32i (addr + 4L))
                        mkSmi (int32 li)
                    else mkSmi 0
                else mkSmi 0
            else mkSmi 0
        @>

        // Set regex lastIndex from SMI
        define "regex_set_last_index" <@ fun (reVal: Val) (idxVal: Val) ->
            let tag = int32 reVal &&& 7
            if tag = 0 then
                if int32 reVal <> 0 then
                    let addr = toAbsolute reVal
                    let heapTag = load8i addr
                    if heapTag = 6L then
                        let idx = int32 idxVal >>> 3  // untag SMI
                        store32i (addr + 4L) (int32 idx) |> ignore
            3  // return undefined
        @>

        // Get regex source string (returns the stored source pattern)
        define "regex_get_source" <@ fun (value: Val) ->
            let tag = int32 value &&& 7
            if tag = 0 && int32 value <> 0 then
                let addr = toAbsolute value
                let heapTag = load8i addr
                if heapTag = 6L then
                    load32i (addr + 12L)  // sourceOffset (compressed ptr)
                else Val 3  // undefined
            else Val 3
        @>

        // Get regex flags byte as SMI (bit 0=g, 1=i, 2=m, 3=s, 4=y)
        define "regex_get_flags_bits" <@ fun (value: Val) ->
            let tag = int32 value &&& 7
            if tag = 0 && int32 value <> 0 then
                let addr = toAbsolute value
                let heapTag = load8i addr
                if heapTag = 6L then
                    mkSmi (int32 (load8i (addr + 1L)))
                else mkSmi 0
            else mkSmi 0
        @>

        // =========================================================================
        // Array.join builtin
        // =========================================================================

        // Join dense array elements with an exact-size output string.
        define "method_arr_join" <@ fun (arr: Val) (sep: Val) ->
            let resolveAbs (value: Val) =
                let mutable abs = toAbsolute value
                let mutable heapTag = int64 (JsString.tag (JsString.header abs))
                while heapTag = 7L do
                    let fwd = (JsForwarding.forwarded (JsForwarding.header abs))
                    abs <- toAbsolute fwd
                    heapTag <- int64 (JsString.tag (JsString.header abs))
                abs

            let smiStringLength (value: Val) =
                let raw = int64 (decodeSmi value)
                let mutable n = if raw < 0L then 0L - raw else raw
                let mutable digits = 0L
                if n = 0L then
                    digits <- 1L
                else
                    while n > 0L do
                        digits <- digits + 1L
                        n <- n / 10L
                if raw < 0L then digits + 1L else digits

            let smiToStringAbs (value: Val) =
                let raw = int64 (decodeSmi value)
                let isNeg = raw < 0L
                let mutable n = if isNeg then 0L - raw else raw
                let len = smiStringLength value
                let out = Str.create len
                let mutable pos = len - 1L
                if n = 0L then
                    Str.set out 0L 48L
                else
                    while n > 0L do
                        Str.set out pos (n % 10L + 48L)
                        pos <- pos - 1L
                        n <- n / 10L
                if isNeg then
                    Str.set out 0L 45L
                Str.open_ (Str.finish out)

            let writeString (dst: int64) (pos0: int64) (src: int64) =
                let len = Str.length src
                Str.copy dst pos0 src 0L len
                pos0 + len

            let rec arrayToStringAbs (arrayValue: Val) =
                let arrayAbs0 = resolveAbs arrayValue
                let len = Arr.length arrayAbs0
                if len = 0L then
                    Str.open_ (Str.literal "")
                else
                    let parts = Arr.create len
                    let partsVal = Arr.finish parts
                    let mutable totalLen = len - 1L
                    let mutable i = 0L
                    while i < len do
                        let arrayNow = resolveAbs arrayValue
                        let elemText = valueToStringAbs (Arr.get arrayNow i) true
                        Arr.set (resolveAbs partsVal) i (toOffset elemText)
                        totalLen <- totalLen + Str.length elemText
                        i <- i + 1L
                    let result = Str.create totalLen
                    let partsNow = resolveAbs partsVal
                    let mutable pos = 0L
                    let mutable j = 0L
                    while j < len do
                        if j > 0L then
                            Str.set result pos 44L
                            pos <- pos + 1L
                        let elemText = resolveAbs (Arr.get partsNow j)
                        pos <- writeString result pos elemText
                        j <- j + 1L
                    Str.open_ (Str.finish result)

            and valueToStringAbs (value: Val) (emptyNullish: bool) =
                let tag = int32 value &&& 7
                if tag = 1 then
                    smiToStringAbs value
                elif int32 value = 3 || int32 value = 2 then
                    if emptyNullish then
                        Str.open_ (Str.literal "")
                    elif int32 value = 2 then
                        Str.open_ (Str.literal "null")
                    else
                        Str.open_ (Str.literal "undefined")
                elif int32 value = 5 then
                    Str.open_ (Str.literal "true")
                elif int32 value = 4 then
                    Str.open_ (Str.literal "false")
                elif tag = 0 && int32 value <> 0 then
                    let absValue = resolveAbs value
                    let heapTag = int64 (JsString.tag (JsString.header absValue))
                    if heapTag = 1L then
                        absValue
                    elif heapTag = 0L then
                        numToStr absValue
                    elif heapTag = 4L then
                        arrayToStringAbs value
                    elif heapTag = 3L then
                        Str.open_ (Str.literal "function() { [native code] }")
                    else
                        Str.open_ (Str.literal "[object Object]")
                else
                    Str.open_ (Str.literal "")

            let arrAbs0 = resolveAbs arr
            let arrHeapTag = int64 (JsString.tag (JsString.header arrAbs0))
            if arrHeapTag <> 4L then
                Str.literal ""
            else
                let len = Arr.length arrAbs0
                let sepText0 =
                    if int32 sep = 3 then
                        Str.open_ (Str.literal ",")
                    else
                        valueToStringAbs sep false
                if len = 0L then
                    Str.literal ""
                else
                    let sepVal = toOffset sepText0
                    let sepLen = Str.length sepText0
                    let parts = Arr.create len
                    let partsVal = Arr.finish parts
                    let mutable totalLen = (len - 1L) * sepLen
                    let mutable i = 0L
                    while i < len do
                        let arrNow = resolveAbs arr
                        let elemText = valueToStringAbs (Arr.get arrNow i) true
                        Arr.set (resolveAbs partsVal) i (toOffset elemText)
                        totalLen <- totalLen + Str.length elemText
                        i <- i + 1L
                    let result = Str.create totalLen
                    let partsNow = resolveAbs partsVal
                    let sepNow = resolveAbs sepVal
                    let mutable pos = 0L
                    let mutable j = 0L
                    while j < len do
                        if j > 0L then
                            pos <- writeString result pos sepNow
                        let elemText = resolveAbs (Arr.get partsNow j)
                        pos <- writeString result pos elemText
                        j <- j + 1L
                    Str.finish result
        @>

        // =========================================================================
        // String method builtins (for Level 16 tests)
        // String layout: [tag:4=1][length:4][utf8-bytes...]
        // =========================================================================

        // String bracket indexing: str[idx] where idx is a tagged Smi
        // Returns single-char string or undefined
        define "str_get_index" <@ fun (str: Val) (idx: Val) ->
            let s = Str.open_ str
            let len = Str.length s
            let tag = int32 idx &&& 7
            let i = if tag = 1 then int64 (decodeSmi idx) else -1L
            if i >= 0L && i < len then
                Str.char (Str.get s i)
            else
                Val 3  // undefined
        @>

        // at: return single-char string at signed index, or undefined
        define "method_str_at" <@ fun (str: Val) (idx: Val) ->
            let s = Str.open_ str
            let len = Str.length s
            let tag = int32 idx &&& 7
            let mutable i = if tag = 1 then int64 (decodeSmi idx) else 0L
            if i < 0L then i <- len + i
            if i >= 0L && i < len then
                Str.char (Str.get s i)
            else
                Val 3
        @>

        // charAt: return single-char string at index
        define "method_str_charAt" <@ fun (str: Val) (idx: Val) ->
            let s = Str.open_ str
            let len = Str.length s
            let i = int64 (decodeSmi idx)
            if i >= 0L && i < len then
                Str.char (Str.get s i)
            else
                Str.sub s 0L 0L
        @>

        // charCodeAt: return char code as Smi, or NaN
        define "method_str_charCodeAt" <@ fun (str: Val) (idx: Val) ->
            let s = Str.open_ str
            let len = Str.length s
            let i = int64 (decodeSmi idx)
            if i >= 0L && i < len then
                mkSmi (int32 (Str.get s i))
            else
                Num.create 0x7FF8000000000000L  // NaN
        @>

        define "method_str_toString" <@ fun (str: Val) ->
            let len = Str.length (Str.open_ str)
            if len = 0L then
                Str.literal ""
            else
                let newStr = Str.create len
                // Str.create can trigger GC, so reopen from the tagged root before reading.
                let s = Str.open_ str
                Str.copy newStr 0L s 0L len
                Str.finish newStr
        @>

        // Both operations skip complete pairs. Repair allocates only at the first
        // lone surrogate, then copies unchanged runs directly from the source.
        define "str_well_formed" <@ fun (source: Val) (repair: Val) ->
            let len = Str.length (Str.open_ source)
            let mutable result = source
            let mutable start = 0L
            let mutable i = 0L
            while i < len do
                let s = Str.open_ source
                let c = Str.get s i
                if c < 55296L || c > 57343L then
                    i <- i + 1L
                else
                    let next = if c < 56320L && i + 1L < len then Str.get s (i + 1L) else 0L
                    if next >= 56320L && next <= 57343L then
                        i <- i + 2L
                    elif int32 repair = 4 then
                        i <- len + 1L
                    else
                        if start = 0L then
                            result <- Str.finish (Str.create len)
                        // Allocation may move source; reopen both tagged references.
                        let dest = Str.open_ result
                        Str.copy dest start (Str.open_ source) start (i - start)
                        Str.set dest i 65533L
                        i <- i + 1L
                        start <- i
            if int32 repair = 4 then
                if i = len then Val 5 else Val 4
            else
                if start > 0L && start < len then
                    Str.copy (Str.open_ result) start (Str.open_ source) start (len - start)
                result
        @>
        define "method_str_codePointAt" <@ fun (str: Val) (idx: Val) ->
            let s = Str.open_ str
            let len = Str.length s
            let i = int64 (decodeSmi idx)
            if i >= 0L && i < len then
                let hi = Str.get s i
                let lo = if hi >= 55296L && hi < 56320L && i + 1L < len then Str.get s (i + 1L) else 0L
                if lo >= 56320L && lo <= 57343L then
                    mkSmi (int32 (65536L + (hi - 55296L) * 1024L + lo - 56320L))
                else mkSmi (int32 hi)
            else
                Val 3  // undefined
        @>

        // substring(start, end): extract substring with clamping and swap
        define "method_str_substring" <@ fun (str: Val) (startIdx: Val) (endIdx: Val) ->
            let len = Str.length (Str.open_ str)
            let mutable s' = if (int32 startIdx &&& 7) = 1 then int64 (decodeSmi startIdx) else 0L
            let mutable e' = if (int32 endIdx &&& 7) = 1 then int64 (decodeSmi endIdx) else len
            if s' < 0L then s' <- 0L
            if s' > len then s' <- len
            if e' < 0L then e' <- 0L
            if e' > len then e' <- len
            if s' > e' then
                let tmp = s'
                s' <- e'
                e' <- tmp
            let subLen = e' - s'
            if subLen = 0L then
                Str.literal ""
            else
                let newStr = Str.create subLen
                let s = Str.open_ str
                Str.copy newStr 0L s s' subLen
                Str.finish newStr
        @>

        // substr(start, length): extract substring by start + length
        define "method_str_substr" <@ fun (str: Val) (startIdx: Val) (lengthArg: Val) ->
            let len = Str.length (Str.open_ str)
            let mutable start = if (int32 startIdx &&& 7) = 1 then int64 (decodeSmi startIdx) else 0L
            let reqLen = if (int32 lengthArg &&& 7) = 1 then int64 (decodeSmi lengthArg) else len
            if start < 0L then start <- len + start
            if start < 0L then start <- 0L
            if start >= len || reqLen <= 0L then
                Str.literal ""
            else
                let mutable actualLen = reqLen
                if actualLen > len - start then actualLen <- len - start
                let newStr = Str.create actualLen
                let s = Str.open_ str
                Str.copy newStr 0L s start actualLen
                Str.finish newStr
        @>

        // slice(start, end): extract with negative index support
        define "method_str_slice" <@ fun (str: Val) (startIdx: Val) (endIdx: Val) ->
            let len = Str.length (Str.open_ str)
            let mutable start = if (int32 startIdx &&& 7) = 1 then int64 (decodeSmi startIdx) else 0L
            let mutable end_ = if (int32 endIdx &&& 7) = 1 then int64 (decodeSmi endIdx) else len
            if start < 0L then start <- len + start
            if start < 0L then start <- 0L
            if start > len then start <- len
            if end_ < 0L then end_ <- len + end_
            if end_ < 0L then end_ <- 0L
            if end_ > len then end_ <- len
            if start >= end_ then
                Str.literal ""
            else
                let sliceLen = end_ - start
                let newStr = Str.create sliceLen
                let s = Str.open_ str
                Str.copy newStr 0L s start sliceLen
                Str.finish newStr
        @>

        defineLowLevel "method_str_indexOf" <@ fun (str: Val) (search: Val) (fromIdx: Val) ->
            let s = Str.open_ str
            let sr = Str.open_ search
            let mutable from' =
                if (int32 fromIdx &&& 7) = 1 then
                    int64 (decodeSmi fromIdx)
                else
                    0L
            if from' < 0L then from' <- 0L
            let searchLen = Str.length sr
            if searchLen = 0L then
                let len = Str.length s
                mkSmi (int32 (if from' > len then len else from'))
            else mkSmi (int32 (Str.find s sr from'))
        @>

        define "method_indexOf_one" <@ fun (receiver: Val) (search: Val) ->
            let mutable result = -1L
            if (int32 receiver &&& 7) = 0 && int32 receiver <> 0 then
                let mutable liveReceiver = receiver
                let mutable addr = toAbsolute liveReceiver
                let mutable heapTag = load8i addr
                while heapTag = 7L do
                    liveReceiver <- load32i(addr + 4L)
                    addr <- toAbsolute liveReceiver
                    heapTag <- load8i addr
                if heapTag = 1L then
                    let s = Str.open_ liveReceiver
                    let sr = Str.open_ search
                    result <- Str.find s sr 0L
                elif heapTag = 4L then
                    let a = Arr.open_ liveReceiver
                    let len = Arr.length a
                    let searchTag = int32 search &&& 7
                    let mutable i = 0L
                    while i < len && result < 0L do
                        let v = Arr.get a i
                        if v = search then
                            result <- i
                        elif searchTag = 0 && int32 search <> 0 && (int32 v &&& 7) = 0 && int32 v <> 0 then
                            let htSearch = load8i (toAbsolute search)
                            let htV = load8i (toAbsolute v)
                            if htSearch = 1L && htV = 1L then
                                let sSearch = toAbsolute search
                                let sV = toAbsolute v
                                let lenSearch = Str.length sSearch
                                let lenV = Str.length sV
                                if lenSearch = lenV then
                                    let mutable eq = 1L
                                    let mutable j = 0L
                                    while j < lenSearch do
                                        if Str.get sSearch j <> Str.get sV j then
                                            eq <- 0L
                                            j <- lenSearch
                                        j <- j + 1L
                                    if eq = 1L then result <- i
                        i <- i + 1L
            mkSmi (int32 result)
        @>

        defineLowLevel "method_str_lastIndexOf" <@ fun (str: Val) (search: Val) ->
            let s = Str.open_ str
            let sr = Str.open_ search
            // Find all occurrences forward, keep the last one
            let mutable found = -1L
            let mutable pos = 0L
            let mutable searching = 1L
            while searching = 1L do
                let idx = Str.find s sr pos
                if idx = -1L then searching <- 0L
                else
                    found <- idx
                    pos <- idx + 1L
            mkSmi (int32 found)
        @>

        define "method_str_toUpperCase" <@ fun (str: Val) ->
            let s0 = Str.open_ str
            let len = Str.length s0
            let newStr = Str.create len
            // Str.create can trigger GC, so reopen from the tagged root before reading.
            let s = Str.open_ str
            for i = 0 to int len - 1 do
                let ch = Str.get s (int64 i)
                Str.set newStr (int64 i) (if ch >= 97L && ch <= 122L then ch - 32L else ch)
            Str.finish newStr
        @>

        define "method_str_toLowerCase" <@ fun (str: Val) ->
            let s0 = Str.open_ str
            let len = Str.length s0
            let newStr = Str.create len
            // Str.create can trigger GC, so reopen from the tagged root before reading.
            let s = Str.open_ str
            for i = 0 to int len - 1 do
                let ch = Str.get s (int64 i)
                Str.set newStr (int64 i) (if ch >= 65L && ch <= 90L then ch + 32L else ch)
            Str.finish newStr
        @>

        define "str_alloc_uninitialized" <@ fun (len: Val) ->
            let allocated = Str.create (int64 (decodeSmi len))
            Str.finish allocated
        @>

        define "method_str_trim" <@ fun (str: Val) ->
            let s0 = Str.open_ str
            let len = Str.length s0
            let mutable start = 0L
            while start < len && Str.get s0 start <= 32L do
                start <- start + 1L
            let mutable end' = len
            while end' > start && Str.get s0 (end' - 1L) <= 32L do
                end' <- end' - 1L
            let outLen = end' - start
            if outLen <= 0L then
                Str.literal ""
            else
                let newStr = Str.create outLen
                let s = Str.open_ str
                Str.copy newStr 0L s start outLen
                Str.finish newStr
        @>

        define "method_str_trimStart" <@ fun (str: Val) ->
            let s0 = Str.open_ str
            let len = Str.length s0
            let mutable start = 0L
            while start < len && Str.get s0 start <= 32L do
                start <- start + 1L
            let outLen = len - start
            if outLen <= 0L then
                Str.literal ""
            else
                let newStr = Str.create outLen
                let s = Str.open_ str
                Str.copy newStr 0L s start outLen
                Str.finish newStr
        @>

        define "method_str_trimEnd" <@ fun (str: Val) ->
            let s0 = Str.open_ str
            let len = Str.length s0
            let mutable end' = len
            while end' > 0L && Str.get s0 (end' - 1L) <= 32L do
                end' <- end' - 1L
            if end' <= 0L then
                Str.literal ""
            else
                let newStr = Str.create end'
                let s = Str.open_ str
                Str.copy newStr 0L s 0L end'
                Str.finish newStr
        @>

        defineLowLevel "method_str_startsWith" <@ fun (str: Val) (prefix: Val) ->
            let s = Str.open_ str
            let p = Str.open_ prefix
            let len = Str.length s
            let prefixLen = Str.length p
            let mutable ok = if prefixLen <= len then 1L else 0L
            let mutable i = 0L
            while ok <> 0L && i < prefixLen do
                if Str.get s i <> Str.get p i then
                    ok <- 0L
                i <- i + 1L
            if ok <> 0L then 5 else 4
        @>

        defineLowLevel "method_str_endsWith" <@ fun (str: Val) (suffix: Val) ->
            let s = Str.open_ str
            let sf = Str.open_ suffix
            let len = Str.length s
            let suffixLen = Str.length sf
            let start = len - suffixLen
            let mutable ok = if suffixLen <= len then 1L else 0L
            let mutable i = 0L
            while ok <> 0L && i < suffixLen do
                if Str.get s (start + i) <> Str.get sf i then
                    ok <- 0L
                i <- i + 1L
            if ok <> 0L then 5 else 4
        @>

        defineLowLevel "method_str_includes" <@ fun (str: Val) (search: Val) ->
            let s = Str.open_ str
            let sr = Str.open_ search
            if Str.find s sr 0L >= 0L then 5 else 4
        @>

        define "method_str_repeat" <@ fun (str: Val) (count: Val) ->
            let len = Str.length (Str.open_ str)
            let n = int64 (decodeSmi count)
            let newLen = len * n
            let newStr = Str.create newLen
            // Str.create can trigger GC, so reopen from the tagged root before copying.
            let s = Str.open_ str
            for rep = 0 to int n - 1 do
                Str.copy newStr (int64 rep * len) s 0L len
            Str.finish newStr
        @>

        // str_repeat_fill fill count: `count` code units of `fill` repeated (and cut off), in one
        // allocation: the first copy of `fill`, then the filled prefix doubled. Backs repeat,
        // padStart and padEnd (StringRuntime), which appended one piece at a time: quadratic in
        // the result, and in a small heap a collection per append once it outgrew the nursery.
        // The caller checks the length (a Smi, at most the longest string) and a non-empty fill.
        define "str_repeat_fill" <@ fun (fill: Val) (count: Val) ->
            let n = int64 (decodeSmi count)
            let out = Str.create n
            // Str.create can collect: open the fill after it.
            let f = Str.open_ fill
            let fillLen = Str.length f
            let first = if fillLen < n then fillLen else n
            Str.copy out 0L f 0L first
            let mutable filled = first
            while filled > 0L && filled < n do
                let chunk = if filled < n - filled then filled else n - filled
                Str.copy out filled out 0L chunk
                filled <- filled + chunk
            Str.finish out
        @>

        define "method_str_padStart" <@ fun (str: Val) (targetLen: Val) (fillStr: Val) ->
            let len = Str.length (Str.open_ str)
            let target = int64 (decodeSmi targetLen)
            if target <= len then str
            else
                let fillLen = Str.length (Str.open_ fillStr)
                let padLen = target - len
                let newStr = Str.create target
                // Str.create can trigger GC, so reopen from the tagged roots before reading.
                let s = Str.open_ str
                let f = Str.open_ fillStr
                let mutable i = 0L
                let mutable fi = 0L
                while i < padLen do
                    Str.set newStr i (Str.get f fi)
                    fi <- fi + 1L
                    if fi >= fillLen then fi <- 0L
                    i <- i + 1L
                Str.copy newStr padLen s 0L len
                Str.finish newStr
        @>

        define "method_str_padEnd" <@ fun (str: Val) (targetLen: Val) (fillStr: Val) ->
            let len = Str.length (Str.open_ str)
            let target = int64 (decodeSmi targetLen)
            if target <= len then str
            else
                let fillLen = Str.length (Str.open_ fillStr)
                let padLen = target - len
                let newStr = Str.create target
                // Str.create can trigger GC, so reopen from the tagged roots before reading.
                let s = Str.open_ str
                let f = Str.open_ fillStr
                Str.copy newStr 0L s 0L len
                let mutable j = 0L
                let mutable fi = 0L
                while j < padLen do
                    Str.set newStr (len + j) (Str.get f fi)
                    fi <- fi + 1L
                    if fi >= fillLen then fi <- 0L
                    j <- j + 1L
                Str.finish newStr
        @>

        define "method_str_replace" <@ fun (str: Val) (search: Val) (replacement: Val) ->
            let s0 = Str.open_ str
            let sr0 = Str.open_ search
            let len = Str.length s0
            let searchLen = Str.length sr0
            let replLen = Str.length (Str.open_ replacement)
            let foundAt = Str.find s0 sr0 0L
            if foundAt = -1L then
                if len = 0L then
                    Str.literal ""
                else
                    let newStr = Str.create len
                    let s = Str.open_ str
                    Str.copy newStr 0L s 0L len
                    Str.finish newStr
            else
                let newLen = len - searchLen + replLen
                let newStr = Str.create newLen
                // Str.create can trigger GC, so reopen from the tagged roots before copying.
                let s = Str.open_ str
                let r = Str.open_ replacement
                Str.copy newStr 0L s 0L foundAt
                Str.copy newStr foundAt r 0L replLen
                let afterStart = foundAt + searchLen
                Str.copy newStr (foundAt + replLen) s afterStart (len - afterStart)
                Str.finish newStr
        @>

        define "method_str_split" <@ fun (str: Val) (sep: Val) ->
            let s = Str.open_ str
            let sepTag = int32 sep &&& 7
            let isRegex =
                if sepTag = 0 && int32 sep <> 0 then
                    let absP = toAbsolute sep
                    load8i absP = 6L
                else false
            if isRegex then
                let sLen = Str.length s
                let reOff = sep
                let reAbs = toAbsolute reOff
                let flags = load8i (reAbs + 1L)
                let numGroups = load8i (reAbs + 2L) + load8i (reAbs + 3L) * 256L
                let isGlobal = flags &&& 1L <> 0L
                let maxMatches = if isGlobal then -1L else 1L
                let mutable pos = 0L
                let mutable totalElems = 1L
                let mutable matchesDone = 0L
                let mutable searching1 = 1L
                while searching1 = 1L && (maxMatches < 0L || matchesDone < maxMatches) do
                    let result = regex_exec_with_mode reOff (Val (int32 str)) (int32 (pos <<< 3)) 0L
                    if int32 result = 2 then searching1 <- 0L
                    else
                        totalElems <- totalElems + 1L + int64 numGroups
                        let matchArr = Arr.open_ result
                        let matchedStr = Arr.get matchArr 0L
                        if int32 matchedStr <> 3 then
                            let mLen = Str.length (Str.open_ (Val (int32 matchedStr)))
                            pos <- pos + mLen
                            if mLen = 0L then pos <- pos + 1L
                        else pos <- pos + 1L
                        matchesDone <- matchesDone + 1L
                let newArr = Arr.create totalElems
                let newArrOff = toOffset newArr
                let totalBytes = 8L + totalElems * 4L
                let aligned = (totalBytes + 7L) &&& -8L
                allocPtrSet (newArr + aligned) |> ignore
                pos <- 0L
                let mutable arrIdx = 0L
                matchesDone <- 0L
                let mutable searching2 = 1L
                while searching2 = 1L && (maxMatches < 0L || matchesDone < maxMatches) do
                    let result = regex_exec_with_mode reOff (Val (int32 str)) (int32 (pos <<< 3)) 0L
                    if int32 result = 2 then searching2 <- 0L
                    else
                        let matchArr = Arr.open_ result
                        let matchedStr = Arr.get matchArr 0L
                        let matchText = if int32 matchedStr <> 3 then Str.open_ (Val (int32 matchedStr)) else 0L
                        let mLen = if matchText <> 0L then Str.length matchText else 0L
                        let matchPos = if mLen > 0L then Str.find s matchText pos else pos
                        let prefixLen = if matchPos >= 0L then matchPos - pos else 0L
                        let prefix =
                            if prefixLen <= 0L then Str.literal ""
                            else
                                let subBuf = Str.create prefixLen
                                Str.copy subBuf 0L (Str.open_ str) pos prefixLen
                                Str.finish subBuf
                        let curArr = Arr.open_ newArrOff
                        Arr.set curArr arrIdx prefix
                        arrIdx <- arrIdx + 1L
                        let mutable gi = 0L
                        while gi <= int64 numGroups do
                            let gv = Arr.get (Arr.open_ result) gi
                            let curArr = Arr.open_ newArrOff
                            Arr.set curArr arrIdx gv
                            arrIdx <- arrIdx + 1L
                            gi <- gi + 1L
                        pos <- if matchPos >= 0L then matchPos + mLen else pos + 1L
                        if mLen = 0L then pos <- pos + 1L
                        matchesDone <- matchesDone + 1L
                let suffixLen = sLen - pos
                let suffix =
                    if suffixLen <= 0L then Str.literal ""
                    else
                        let subBuf = Str.create suffixLen
                        Str.copy subBuf 0L (Str.open_ str) pos suffixLen
                        Str.finish subBuf
                let curArr = Arr.open_ newArrOff
                Arr.set curArr arrIdx suffix
                Arr.finish (Arr.open_ newArrOff)
            else
                let len = Str.length (Str.open_ str)
                let sepLen = Str.length (Str.open_ sep)
                if sepLen = 0L then
                    let newArr = Arr.create len
                    let newArrOff = toOffset newArr
                    let totalBytes = 8L + len * 4L
                    let aligned = (totalBytes + 7L) &&& -8L
                    allocPtrSet (newArr + aligned) |> ignore
                    for i = 0 to int len - 1 do
                        let ch = Str.get (Str.open_ str) (int64 i)
                        let curArr = Arr.open_ newArrOff
                        Arr.set curArr (int64 i) (Str.char ch)
                    Arr.finish (Arr.open_ newArrOff)
                else
                    let mutable count = 1L
                    let mutable p = 0L
                    let mutable counting = 1L
                    while counting = 1L do
                        let idx = Str.find (Str.open_ str) (Str.open_ sep) p
                        if idx = -1L then counting <- 0L
                        else
                            count <- count + 1L
                            p <- idx + sepLen
                    let newArr = Arr.create count
                    let newArrOff = toOffset newArr
                    let totalBytes = 8L + count * 4L
                    let aligned = (totalBytes + 7L) &&& -8L
                    allocPtrSet (newArr + aligned) |> ignore
                    let mutable segStart = 0L
                    let mutable arrIdx = 0L
                    let mutable splitting = 1L
                    while splitting = 1L do
                        let idx = Str.find (Str.open_ str) (Str.open_ sep) segStart
                        if idx = -1L then splitting <- 0L
                        else
                            let pieceLen = idx - segStart
                            let piece =
                                if pieceLen <= 0L then Str.literal ""
                                else
                                    let subBuf = Str.create pieceLen
                                    Str.copy subBuf 0L (Str.open_ str) segStart pieceLen
                                    Str.finish subBuf
                            let curArr = Arr.open_ newArrOff
                            Arr.set curArr arrIdx piece
                            arrIdx <- arrIdx + 1L
                            segStart <- idx + sepLen
                    let lastLen = len - segStart
                    let lastPiece =
                        if lastLen <= 0L then Str.literal ""
                        else
                            let subBuf = Str.create lastLen
                            Str.copy subBuf 0L (Str.open_ str) segStart lastLen
                            Str.finish subBuf
                    let curArr = Arr.open_ newArrOff
                    Arr.set curArr arrIdx lastPiece
                    Arr.finish (Arr.open_ newArrOff)
        @>

        define "method_str_split_remove_empty" <@ fun (str: Val) (sep: Val) ->
            let len = Str.length (Str.open_ str)
            let sepLen = Str.length (Str.open_ sep)
            if sepLen = 0L then
                let newArr = Arr.create len
                let newArrOff = toOffset newArr
                let totalBytes = 8L + len * 4L
                let aligned = (totalBytes + 7L) &&& -8L
                allocPtrSet (newArr + aligned) |> ignore
                for i = 0 to int len - 1 do
                    let ch = Str.get (Str.open_ str) (int64 i)
                    let curArr = Arr.open_ newArrOff
                    Arr.set curArr (int64 i) (Str.char ch)
                Arr.finish (Arr.open_ newArrOff)
            elif len <= 128L then
                let newArr = Arr.create len
                let newArrOff = toOffset newArr
                let totalBytes = 8L + len * 4L
                let aligned = (totalBytes + 7L) &&& -8L
                allocPtrSet (newArr + aligned) |> ignore
                let mutable segStart = 0L
                let mutable arrIdx = 0L
                let mutable splitting = 1L
                while splitting = 1L do
                    let idx = Str.find (Str.open_ str) (Str.open_ sep) segStart
                    if idx = -1L then
                        splitting <- 0L
                    else
                        if idx > segStart then
                            let pieceLen = idx - segStart
                            let piece =
                                let subBuf = Str.create pieceLen
                                Str.copy subBuf 0L (Str.open_ str) segStart pieceLen
                                Str.finish subBuf
                            let curArr = Arr.open_ newArrOff
                            Arr.set curArr arrIdx piece
                            arrIdx <- arrIdx + 1L
                        segStart <- idx + sepLen
                if len > segStart then
                    let lastLen = len - segStart
                    let lastPiece =
                        let subBuf = Str.create lastLen
                        Str.copy subBuf 0L (Str.open_ str) segStart lastLen
                        Str.finish subBuf
                    let curArr = Arr.open_ newArrOff
                    Arr.set curArr arrIdx lastPiece
                    arrIdx <- arrIdx + 1L
                let curArr = Arr.open_ newArrOff
                let mutable fill = arrIdx
                while fill < len do
                    Arr.set curArr fill (Val 7)
                    fill <- fill + 1L
                Arr.setLength curArr arrIdx
                Arr.finish curArr
            else
                let mutable count = 0L
                let mutable p = 0L
                let mutable counting = 1L
                while counting = 1L do
                    let idx = Str.find (Str.open_ str) (Str.open_ sep) p
                    if idx = -1L then
                        counting <- 0L
                    else
                        if idx > p then count <- count + 1L
                        p <- idx + sepLen
                if len > p then count <- count + 1L
                let newArr = Arr.create count
                let newArrOff = toOffset newArr
                let totalBytes = 8L + count * 4L
                let aligned = (totalBytes + 7L) &&& -8L
                allocPtrSet (newArr + aligned) |> ignore
                let mutable segStart = 0L
                let mutable arrIdx = 0L
                let mutable splitting = 1L
                while splitting = 1L do
                    let idx = Str.find (Str.open_ str) (Str.open_ sep) segStart
                    if idx = -1L then
                        splitting <- 0L
                    else
                        if idx > segStart then
                            let pieceLen = idx - segStart
                            let piece =
                                let subBuf = Str.create pieceLen
                                Str.copy subBuf 0L (Str.open_ str) segStart pieceLen
                                Str.finish subBuf
                            let curArr = Arr.open_ newArrOff
                            Arr.set curArr arrIdx piece
                            arrIdx <- arrIdx + 1L
                        segStart <- idx + sepLen
                if len > segStart then
                    let lastLen = len - segStart
                    let lastPiece =
                        let subBuf = Str.create lastLen
                        Str.copy subBuf 0L (Str.open_ str) segStart lastLen
                        Str.finish subBuf
                    let curArr = Arr.open_ newArrOff
                    Arr.set curArr arrIdx lastPiece
                Arr.finish (Arr.open_ newArrOff)
        @>

        // String equality: O(1) pointer fast path, 64-bit word compare with early exit, 16-bit tail, return tagged bool
        define "str_eq" <@ fun (a: Val) (b: Val) ->
            if int32 a = int32 b then 5
            else
                let sa = Str.open_ a
                let sb = Str.open_ b
                let lenA = Str.length sa
                let lenB = Str.length sb
                if lenA <> lenB then 4
                else
                    let mutable equal = 1L
                    let mutable i = 0L
                    while i + 4L <= lenA && equal = 1L do
                        if load64i (sa + 4L + i * 2L) <> load64i (sb + 4L + i * 2L) then equal <- 0L
                        else i <- i + 4L
                    while i < lenA && equal = 1L do
                        if Str.get sa i <> Str.get sb i then equal <- 0L
                        else i <- i + 1L
                    if equal = 1L then 5 else 4
        @>

        // String concatenation
        define "str_concat" <@ fun (a: Val) (b: Val) ->
            let lenA = Str.length (Str.open_ a)
            let lenB = Str.length (Str.open_ b)
            let newStr = Str.create (lenA + lenB)
            // Str.create can trigger GC, so reopen from the tagged roots before copying.
            let sa = Str.open_ a
            let sb = Str.open_ b
            Str.copy newStr 0L sa 0L lenA
            Str.copy newStr lenA sb 0L lenB
            Str.finish newStr
        @>

        // JS + operator slow path: keep the hot numeric slow path separate from
        // the bulky string/array conversion helpers.
        defineBuiltins <@
            let js_add_smi_to_string (value: Val) =
                let num = int64 (decodeSmi value)
                let isNeg = num < 0L
                let mutable n = if isNeg then -num else num
                let mutable dc = 0L
                let mutable tmp = n
                if tmp = 0L then dc <- 1L
                else while tmp > 0L do dc <- dc + 1L; tmp <- tmp / 10L
                let sl = if isNeg then dc + 1L else dc
                let ns = Str.create sl
                let mutable pos = sl - 1L
                if n = 0L then Str.set ns 0L 48L
                else while n > 0L do Str.set ns pos (n % 10L + 48L); n <- n / 10L; pos <- pos - 1L
                if isNeg then Str.set ns 0L 45L
                Str.finish ns

            let js_add_array_elem_to_string (elem: Val) =
                let elemTag = int32 elem &&& 7
                if elemTag = 1 then
                    js_add_smi_to_string elem
                elif int32 elem = 3 || int32 elem = 2 then
                    Str.literal ""
                elif int32 elem = 5 then
                    Str.literal "true"
                elif int32 elem = 4 then
                    Str.literal "false"
                elif elemTag = 0 && int32 elem <> 0 then
                    let mutable absElem = toAbsolute elem
                    let mutable elemHeapTag = int64 (JsString.tag (JsString.header absElem))
                    while elemHeapTag = 7L do
                        let fwd = (JsForwarding.forwarded (JsForwarding.header absElem))
                        absElem <- toAbsolute fwd
                        elemHeapTag <- int64 (JsString.tag (JsString.header absElem))
                    if elemHeapTag = 0L then
                        toOffset (numToStr absElem)
                    elif elemHeapTag = 1L then
                        toOffset absElem
                    else
                        Str.literal "[object Object]"
                else
                    Str.literal ""

            let js_add_array_to_string (arrayValue: Val) =
                let mutable absArr = toAbsolute arrayValue
                let mutable arrHeapTag = int64 (JsString.tag (JsString.header absArr))
                while arrHeapTag = 7L do
                    let fwd = (JsForwarding.forwarded (JsForwarding.header absArr))
                    absArr <- toAbsolute fwd
                    arrHeapTag <- int64 (JsString.tag (JsString.header absArr))
                let arrLen = Arr.length absArr
                if arrLen = 0L then
                    Str.literal ""
                else
                    let parts = Arr.create arrLen
                    let partsVal = Arr.finish parts
                    let mutable totalLen = arrLen - 1L
                    let mutable ei = 0L
                    while ei < arrLen do
                        let mutable absArrNow = toAbsolute arrayValue
                        let mutable arrHtNow = int64 (JsString.tag (JsString.header absArrNow))
                        while arrHtNow = 7L do
                            let fwd = (JsForwarding.forwarded (JsForwarding.header absArrNow))
                            absArrNow <- toAbsolute fwd
                            arrHtNow <- int64 (JsString.tag (JsString.header absArrNow))
                        let elemStr = js_add_array_elem_to_string (Arr.get absArrNow ei)
                        let mutable absParts = toAbsolute partsVal
                        let mutable partsHt = int64 (JsString.tag (JsString.header absParts))
                        while partsHt = 7L do
                            let fwd = (JsForwarding.forwarded (JsForwarding.header absParts))
                            absParts <- toAbsolute fwd
                            partsHt <- int64 (JsString.tag (JsString.header absParts))
                        Arr.set absParts ei elemStr
                        totalLen <- totalLen + Str.length (Str.open_ elemStr)
                        ei <- ei + 1L
                    let result = Str.create totalLen
                    let mutable partsNow = toAbsolute partsVal
                    let mutable partsHtNow = int64 (JsString.tag (JsString.header partsNow))
                    while partsHtNow = 7L do
                        let fwd = (JsForwarding.forwarded (JsForwarding.header partsNow))
                        partsNow <- toAbsolute fwd
                        partsHtNow <- int64 (JsString.tag (JsString.header partsNow))
                    let mutable pos = 0L
                    let mutable ei2 = 0L
                    while ei2 < arrLen do
                        if ei2 > 0L then
                            Str.set result pos 44L
                            pos <- pos + 1L
                        let elemStr = Str.open_ (Arr.get partsNow ei2)
                        let elemLen = Str.length elemStr
                        Str.copy result pos elemStr 0L elemLen
                        pos <- pos + elemLen
                        ei2 <- ei2 + 1L
                    Str.finish result

            let js_add_value_to_string (value: Val) =
                let tag = int32 value &&& 7
                if tag = 0 && int32 value <> 0 then
                    let mutable absValue = toAbsolute value
                    let mutable heapTag = int64 (JsString.tag (JsString.header absValue))
                    while heapTag = 7L do
                        let fwd = (JsForwarding.forwarded (JsForwarding.header absValue))
                        absValue <- toAbsolute fwd
                        heapTag <- int64 (JsString.tag (JsString.header absValue))
                    if heapTag = 1L then
                        toOffset absValue
                    elif heapTag = 0L then
                        toOffset (numToStr absValue)
                    elif heapTag = 4L then
                        js_add_array_to_string value
                    elif heapTag = 3L then
                        Str.literal "function() { [native code] }"
                    else
                        Str.literal "[object Object]"
                elif tag = 1 then
                    js_add_smi_to_string value
                elif int32 value = 5 then
                    Str.literal "true"
                elif int32 value = 4 then
                    Str.literal "false"
                elif int32 value = 2 then
                    Str.literal "null"
                elif int32 value = 3 then
                    Str.literal "undefined"
                else
                    Str.literal "undefined"

            let js_add_slow (a: Val) (b: Val) =
                let tagA = int32 a &&& 7
                let tagB = int32 b &&& 7
                let mutable absA = 0L
                let mutable htA = -1L
                let mutable absB = 0L
                let mutable htB = -1L
                let mutable isStrA = 0L
                let mutable isStrB = 0L
                if tagA = 0 && int32 a <> 0 then
                    absA <- toAbsolute a
                    htA <- int64 (JsString.tag (JsString.header absA))
                    while htA = 7L do
                        let fwdA = (JsForwarding.forwarded (JsForwarding.header absA))
                        absA <- toAbsolute fwdA
                        htA <- int64 (JsString.tag (JsString.header absA))
                    if htA <> 0L then isStrA <- 1L
                if tagB = 0 && int32 b <> 0 then
                    absB <- toAbsolute b
                    htB <- int64 (JsString.tag (JsString.header absB))
                    while htB = 7L do
                        let fwdB = (JsForwarding.forwarded (JsForwarding.header absB))
                        absB <- toAbsolute fwdB
                        htB <- int64 (JsString.tag (JsString.header absB))
                    if htB <> 0L then isStrB <- 1L
                if isStrA = 1L || isStrB = 1L then
                    let strValA =
                        if tagA = 0 && int32 a <> 0 && htA = 1L then toOffset absA
                        else js_add_value_to_string a
                    let strValB =
                        if htA = 1L && tagB = 0 && int32 b <> 0 && htB = 1L then toOffset absB
                        else js_add_value_to_string b
                    let mutable absA0 = toAbsolute strValA
                    while int64 (JsString.tag (JsString.header absA0)) = 7L do
                        absA0 <- toAbsolute (JsForwarding.forwarded (JsForwarding.header absA0))
                    let lenA = Str.length absA0
                    let mutable absB0 = toAbsolute strValB
                    while int64 (JsString.tag (JsString.header absB0)) = 7L do
                        absB0 <- toAbsolute (JsForwarding.forwarded (JsForwarding.header absB0))
                    let lenB = Str.length absB0
                    let newStr = Str.create (lenA + lenB)
                    // Str.create can trigger GC, so chase forwarding on the tagged roots and reopen before copying.
                    let mutable liveA = toAbsolute strValA
                    while int64 (JsString.tag (JsString.header liveA)) = 7L do
                        liveA <- toAbsolute (JsForwarding.forwarded (JsForwarding.header liveA))
                    let mutable liveB = toAbsolute strValB
                    while int64 (JsString.tag (JsString.header liveB)) = 7L do
                        liveB <- toAbsolute (JsForwarding.forwarded (JsForwarding.header liveB))
                    let strA = Str.open_ (toOffset liveA)
                    let strB = Str.open_ (toOffset liveB)
                    Str.copy newStr 0L strA 0L lenA
                    Str.copy newStr lenA strB 0L lenB
                    Str.finish newStr
                else
                    let mutable fa = 0L
                    let mutable fb = 0L
                    if tagA = 1 then
                        fa <- FloatI.fromInt (int64 (decodeSmi a))
                    elif tagA = 0 && int32 a <> 0 then
                        fa <- JsNumber.bits (JsNumber.header absA)
                    elif int32 a = 5 then
                        fa <- FloatI.fromInt 1L
                    elif int32 a = 4 || int32 a = 2 then
                        fa <- FloatI.fromInt 0L
                    else
                        fa <- 0x7FF8000000000000L
                    if tagB = 1 then
                        fb <- FloatI.fromInt (int64 (decodeSmi b))
                    elif tagB = 0 && int32 b <> 0 then
                        fb <- JsNumber.bits (JsNumber.header absB)
                    elif int32 b = 5 then
                        fb <- FloatI.fromInt 1L
                    elif int32 b = 4 || int32 b = 2 then
                        fb <- FloatI.fromInt 0L
                    else
                        fb <- 0x7FF8000000000000L
                    let resultBits = FloatI.add fa fb
                    let ri = FloatI.toInt resultBits
                    if FloatI.fromInt ri = resultBits && ri >= -268435456L && ri <= 268435455L then
                        mkSmi (int32 ri)
                    else
                        Num.create resultBits

            js_add_slow
        @>

        // Arithmetic slow paths for sub/mul/div/mod — handle string-to-number coercion
        // Helper pattern: convert tagged value to float64 bits
        // Smi → fromInt, heap float → read bits, heap string → parse, bool/null → 0/1, undefined → NaN

        define "js_sub_slow" <@ fun (a: Val) (b: Val) ->
            let tagA = int32 a &&& 7
            let tagB = int32 b &&& 7
            let mutable fa = 0L
            let mutable fb = 0L
            if tagA = 1 then fa <- FloatI.fromInt (int64 (decodeSmi a))
            elif tagA = 0 && int32 a <> 0 then
                let absA = toAbsolute a
                let htA = load8i absA
                if htA = 0L then fa <- Num.bits absA
                elif htA = 1L then
                    // String: parse integer
                    let s = absA
                    let len = Str.length s
                    let mutable r = 0L
                    let mutable i = 0L
                    let mutable neg = 0L
                    while i < len && (Str.get s i = 32L || Str.get s i = 9L) do i <- i + 1L
                    if i >= len then fa <- FloatI.fromInt 0L  // empty/whitespace → 0
                    else
                        if i < len && Str.get s i = 45L then neg <- 1L; i <- i + 1L
                        elif i < len && Str.get s i = 43L then i <- i + 1L
                        let mutable valid = 0L
                        while i < len do
                            let c = Str.get s i
                            if c >= 48L && c <= 57L then r <- r * 10L + (c - 48L); valid <- 1L; i <- i + 1L
                            else i <- len + 1L
                        if valid = 1L then fa <- FloatI.fromInt (if neg = 1L then -r else r)
                        else fa <- 0x7FF8000000000000L  // NaN
                else fa <- 0x7FF8000000000000L  // object/array → NaN
            elif int32 a = 5 then fa <- FloatI.fromInt 1L
            elif int32 a = 4 || int32 a = 2 then fa <- FloatI.fromInt 0L
            else fa <- 0x7FF8000000000000L  // undefined → NaN
            if tagB = 1 then fb <- FloatI.fromInt (int64 (decodeSmi b))
            elif tagB = 0 && int32 b <> 0 then
                let absB = toAbsolute b
                let htB = load8i absB
                if htB = 0L then fb <- Num.bits absB
                elif htB = 1L then
                    let s = absB
                    let len = Str.length s
                    let mutable r = 0L
                    let mutable i = 0L
                    let mutable neg = 0L
                    while i < len && (Str.get s i = 32L || Str.get s i = 9L) do i <- i + 1L
                    if i >= len then fb <- FloatI.fromInt 0L  // empty/whitespace → 0
                    else
                        if i < len && Str.get s i = 45L then neg <- 1L; i <- i + 1L
                        elif i < len && Str.get s i = 43L then i <- i + 1L
                        let mutable valid = 0L
                        while i < len do
                            let c = Str.get s i
                            if c >= 48L && c <= 57L then r <- r * 10L + (c - 48L); valid <- 1L; i <- i + 1L
                            else i <- len + 1L
                        if valid = 1L then fb <- FloatI.fromInt (if neg = 1L then -r else r)
                        else fb <- 0x7FF8000000000000L
                else fb <- 0x7FF8000000000000L
            elif int32 b = 5 then fb <- FloatI.fromInt 1L
            elif int32 b = 4 || int32 b = 2 then fb <- FloatI.fromInt 0L
            else fb <- 0x7FF8000000000000L
            // Try Smi result first
            let resultBits = FloatI.sub fa fb
            let ri = FloatI.toInt resultBits
            if FloatI.fromInt ri = resultBits && ri >= -268435456L && ri <= 268435455L then
                mkSmi (int32 ri)
            else
                Num.create resultBits
        @>

        define "js_mul_slow" <@ fun (a: Val) (b: Val) ->
            let tagA = int32 a &&& 7
            let tagB = int32 b &&& 7
            let mutable fa = 0L
            let mutable fb = 0L
            if tagA = 1 then fa <- FloatI.fromInt (int64 (decodeSmi a))
            elif tagA = 0 && int32 a <> 0 then
                let absA = toAbsolute a
                let htA = load8i absA
                if htA = 0L then fa <- Num.bits absA
                elif htA = 1L then
                    let s = absA
                    let len = Str.length s
                    let mutable r = 0L
                    let mutable i = 0L
                    let mutable neg = 0L
                    while i < len && (Str.get s i = 32L || Str.get s i = 9L) do i <- i + 1L
                    if i >= len then fa <- FloatI.fromInt 0L  // empty/whitespace → 0
                    else
                        if i < len && Str.get s i = 45L then neg <- 1L; i <- i + 1L
                        elif i < len && Str.get s i = 43L then i <- i + 1L
                        let mutable valid = 0L
                        while i < len do
                            let c = Str.get s i
                            if c >= 48L && c <= 57L then r <- r * 10L + (c - 48L); valid <- 1L; i <- i + 1L
                            else i <- len + 1L
                        if valid = 1L then fa <- FloatI.fromInt (if neg = 1L then -r else r)
                        else fa <- 0x7FF8000000000000L
                else fa <- 0x7FF8000000000000L
            elif int32 a = 5 then fa <- FloatI.fromInt 1L
            elif int32 a = 4 || int32 a = 2 then fa <- FloatI.fromInt 0L
            else fa <- 0x7FF8000000000000L
            if tagB = 1 then fb <- FloatI.fromInt (int64 (decodeSmi b))
            elif tagB = 0 && int32 b <> 0 then
                let absB = toAbsolute b
                let htB = load8i absB
                if htB = 0L then fb <- Num.bits absB
                elif htB = 1L then
                    let s = absB
                    let len = Str.length s
                    let mutable r = 0L
                    let mutable i = 0L
                    let mutable neg = 0L
                    while i < len && (Str.get s i = 32L || Str.get s i = 9L) do i <- i + 1L
                    if i >= len then fb <- FloatI.fromInt 0L  // empty/whitespace → 0
                    else
                        if i < len && Str.get s i = 45L then neg <- 1L; i <- i + 1L
                        elif i < len && Str.get s i = 43L then i <- i + 1L
                        let mutable valid = 0L
                        while i < len do
                            let c = Str.get s i
                            if c >= 48L && c <= 57L then r <- r * 10L + (c - 48L); valid <- 1L; i <- i + 1L
                            else i <- len + 1L
                        if valid = 1L then fb <- FloatI.fromInt (if neg = 1L then -r else r)
                        else fb <- 0x7FF8000000000000L
                else fb <- 0x7FF8000000000000L
            elif int32 b = 5 then fb <- FloatI.fromInt 1L
            elif int32 b = 4 || int32 b = 2 then fb <- FloatI.fromInt 0L
            else fb <- 0x7FF8000000000000L
            let resultBits = FloatI.mul fa fb
            let ri = FloatI.toInt resultBits
            if FloatI.fromInt ri = resultBits && ri >= -268435456L && ri <= 268435455L then
                mkSmi (int32 ri)
            else
                Num.create resultBits
        @>

        define "js_div_slow" <@ fun (a: Val) (b: Val) ->
            let tagA = int32 a &&& 7
            let tagB = int32 b &&& 7
            let mutable fast = 0L
            let mutable fastResult = Val 3
            if tagA = 1 && tagB = 1 then
                let ai = int64 (decodeSmi a)
                let bi = int64 (decodeSmi b)
                // 0 / negative is -0, which no Smi holds: the double path below.
                if bi <> 0L && ai % bi = 0L && not (ai = 0L && bi < 0L) then
                    let q = ai / bi
                    if q >= -268435456L && q <= 268435455L then
                        fast <- 1L
                        fastResult <- mkSmi (int32 q)
            if fast = 1L then
                fastResult
            else
                let mutable fa = 0L
                let mutable fb = 0L
                if tagA = 1 then fa <- FloatI.fromInt (int64 (decodeSmi a))
                elif tagA = 0 && int32 a <> 0 then
                    let absA = toAbsolute a
                    let htA = load8i absA
                    if htA = 0L then fa <- Num.bits absA
                    elif htA = 1L then
                        let s = absA
                        let len = Str.length s
                        let mutable r = 0L
                        let mutable i = 0L
                        let mutable neg = 0L
                        while i < len && (Str.get s i = 32L || Str.get s i = 9L) do i <- i + 1L
                        if i >= len then fa <- FloatI.fromInt 0L  // empty/whitespace → 0
                        else
                            if i < len && Str.get s i = 45L then neg <- 1L; i <- i + 1L
                            elif i < len && Str.get s i = 43L then i <- i + 1L
                            let mutable valid = 0L
                            while i < len do
                                let c = Str.get s i
                                if c >= 48L && c <= 57L then r <- r * 10L + (c - 48L); valid <- 1L; i <- i + 1L
                                else i <- len + 1L
                            if valid = 1L then fa <- FloatI.fromInt (if neg = 1L then -r else r)
                            else fa <- 0x7FF8000000000000L
                    else fa <- 0x7FF8000000000000L
                elif int32 a = 5 then fa <- FloatI.fromInt 1L
                elif int32 a = 4 || int32 a = 2 then fa <- FloatI.fromInt 0L
                else fa <- 0x7FF8000000000000L
                if tagB = 1 then fb <- FloatI.fromInt (int64 (decodeSmi b))
                elif tagB = 0 && int32 b <> 0 then
                    let absB = toAbsolute b
                    let htB = load8i absB
                    if htB = 0L then fb <- Num.bits absB
                    elif htB = 1L then
                        let s = absB
                        let len = Str.length s
                        let mutable r = 0L
                        let mutable i = 0L
                        let mutable neg = 0L
                        while i < len && (Str.get s i = 32L || Str.get s i = 9L) do i <- i + 1L
                        if i >= len then fb <- FloatI.fromInt 0L  // empty/whitespace → 0
                        else
                            if i < len && Str.get s i = 45L then neg <- 1L; i <- i + 1L
                            elif i < len && Str.get s i = 43L then i <- i + 1L
                            let mutable valid = 0L
                            while i < len do
                                let c = Str.get s i
                                if c >= 48L && c <= 57L then r <- r * 10L + (c - 48L); valid <- 1L; i <- i + 1L
                                else i <- len + 1L
                            if valid = 1L then fb <- FloatI.fromInt (if neg = 1L then -r else r)
                            else fb <- 0x7FF8000000000000L
                    else fb <- 0x7FF8000000000000L
                elif int32 b = 5 then fb <- FloatI.fromInt 1L
                elif int32 b = 4 || int32 b = 2 then fb <- FloatI.fromInt 0L
                else fb <- 0x7FF8000000000000L
                Num.create (FloatI.div fa fb)
        @>

        define "js_mod_slow" <@ fun (a: Val) (b: Val) ->
            let tagA = int32 a &&& 7
            let tagB = int32 b &&& 7
            let mutable fa = 0L
            let mutable fb = 0L
            if tagA = 1 then fa <- FloatI.fromInt (int64 (decodeSmi a))
            elif tagA = 0 && int32 a <> 0 then
                let absA = toAbsolute a
                let htA = load8i absA
                if htA = 0L then fa <- Num.bits absA
                elif htA = 1L then
                    let s = absA
                    let len = Str.length s
                    let mutable r = 0L
                    let mutable i = 0L
                    let mutable neg = 0L
                    while i < len && (Str.get s i = 32L || Str.get s i = 9L) do i <- i + 1L
                    if i >= len then fa <- FloatI.fromInt 0L  // empty/whitespace → 0
                    else
                        if i < len && Str.get s i = 45L then neg <- 1L; i <- i + 1L
                        elif i < len && Str.get s i = 43L then i <- i + 1L
                        let mutable valid = 0L
                        while i < len do
                            let c = Str.get s i
                            if c >= 48L && c <= 57L then r <- r * 10L + (c - 48L); valid <- 1L; i <- i + 1L
                            else i <- len + 1L
                        if valid = 1L then fa <- FloatI.fromInt (if neg = 1L then -r else r)
                        else fa <- 0x7FF8000000000000L
                else fa <- 0x7FF8000000000000L
            elif int32 a = 5 then fa <- FloatI.fromInt 1L
            elif int32 a = 4 || int32 a = 2 then fa <- FloatI.fromInt 0L
            else fa <- 0x7FF8000000000000L
            if tagB = 1 then fb <- FloatI.fromInt (int64 (decodeSmi b))
            elif tagB = 0 && int32 b <> 0 then
                let absB = toAbsolute b
                let htB = load8i absB
                if htB = 0L then fb <- Num.bits absB
                elif htB = 1L then
                    let s = absB
                    let len = Str.length s
                    let mutable r = 0L
                    let mutable i = 0L
                    let mutable neg = 0L
                    while i < len && (Str.get s i = 32L || Str.get s i = 9L) do i <- i + 1L
                    if i >= len then fb <- FloatI.fromInt 0L  // empty/whitespace → 0
                    else
                        if i < len && Str.get s i = 45L then neg <- 1L; i <- i + 1L
                        elif i < len && Str.get s i = 43L then i <- i + 1L
                        let mutable valid = 0L
                        while i < len do
                            let c = Str.get s i
                            if c >= 48L && c <= 57L then r <- r * 10L + (c - 48L); valid <- 1L; i <- i + 1L
                            else i <- len + 1L
                        if valid = 1L then fb <- FloatI.fromInt (if neg = 1L then -r else r)
                        else fb <- 0x7FF8000000000000L
                else fb <- 0x7FF8000000000000L
            elif int32 b = 5 then fb <- FloatI.fromInt 1L
            elif int32 b = 4 || int32 b = 2 then fb <- FloatI.fromInt 0L
            else fb <- 0x7FF8000000000000L
            // IEEE-754 Number::remainder (ECMA-262 §6.1.6.1.6) via exact bit-level fmod:
            // avoids cvttsd2si overflow for x % 0, ±Infinity % y, huge quotients, and
            // rounding error in a - trunc(a/b) * b while preserving the dividend's sign.
            let signMask = -9223372036854775807L - 1L
            let absMask = 0x7FFFFFFFFFFFFFFFL
            let infBits = 0x7FF0000000000000L
            let nanBits = 0x7FF8000000000000L
            let implicitBit = 0x0010000000000000L
            let mantMask = 0x000FFFFFFFFFFFFFL
            let signA = fa &&& signMask
            let absA = fa &&& absMask
            let absB = fb &&& absMask
            let mutable resultBits = 0L
            if absA >= infBits || absB > infBits || absB = 0L then
                resultBits <- nanBits
            elif absB = infBits || absA = 0L || absA < absB then
                resultBits <- fa
            elif absA = absB then
                resultBits <- signA
            else
                let mutable ex = (absA >>> 52) &&& 0x7FFL
                let mutable ey = (absB >>> 52) &&& 0x7FFL
                let mutable mx = absA &&& mantMask
                let mutable my = absB &&& mantMask
                if ex = 0L then
                    ex <- 1L
                    while (mx &&& implicitBit) = 0L do
                        mx <- mx <<< 1
                        ex <- ex - 1L
                else
                    mx <- mx ||| implicitBit
                if ey = 0L then
                    ey <- 1L
                    while (my &&& implicitBit) = 0L do
                        my <- my <<< 1
                        ey <- ey - 1L
                else
                    my <- my ||| implicitBit
                while ex > ey do
                    let d = mx - my
                    if d >= 0L then
                        mx <- d
                        if mx = 0L then
                            ex <- ey - 1L
                    if ex > ey then
                        mx <- mx <<< 1
                        ex <- ex - 1L
                if mx >= my then
                    mx <- mx - my
                if mx = 0L then
                    resultBits <- signA
                else
                    while (mx &&& implicitBit) = 0L do
                        mx <- mx <<< 1
                        ey <- ey - 1L
                    if ey > 0L then
                        resultBits <- signA ||| (ey <<< 52) ||| (mx &&& mantMask)
                    else
                        let shift = 1L - ey
                        if shift >= 53L then
                            resultBits <- signA
                        else
                            resultBits <- signA ||| (mx >>> int shift)
            let ri = FloatI.toInt resultBits
            if FloatI.fromInt ri = resultBits && ri >= -268435456L && ri <= 268435455L then
                mkSmi (int32 ri)
            else
                Num.create resultBits
        @>

        define "num_from_f64_bits" <@ fun (bits: int64) ->
            let n = FloatI.toInt bits
            if FloatI.fromInt n = bits && n >= -268435456L && n <= 268435455L then
                mkSmi (int32 n)
            else
                Num.create bits
        @>

        // Relational comparison slow path: converts both to Number, returns difference as heap float
        // Caller uses sign to determine <, >, <=, >= result
        define "js_relcmp" <@ fun (a: Val) (b: Val) ->
            let tagA = int32 a &&& 7
            let tagB = int32 b &&& 7
            let mutable fa = 0L
            let mutable fb = 0L
            if tagA = 1 then fa <- FloatI.fromInt (int64 (decodeSmi a))
            elif tagA = 0 && int32 a <> 0 then
                let absA = toAbsolute a
                let htA = load8i absA
                if htA = 0L then fa <- Num.bits absA
                elif htA = 1L then
                    let s = absA
                    let len = Str.length s
                    let mutable r = 0L
                    let mutable i = 0L
                    let mutable neg = 0L
                    let mutable hasDot = 0L
                    let mutable fracScale = 1L
                    while i < len && (Str.get s i = 32L || Str.get s i = 9L) do i <- i + 1L
                    if i < len && Str.get s i = 45L then neg <- 1L; i <- i + 1L
                    elif i < len && Str.get s i = 43L then i <- i + 1L
                    let mutable valid = 0L
                    while i < len do
                        let c = Str.get s i
                        if c >= 48L && c <= 57L then
                            if hasDot = 0L then r <- r * 10L + (c - 48L)
                            else r <- r * 10L + (c - 48L); fracScale <- fracScale * 10L
                            valid <- 1L; i <- i + 1L
                        elif c = 46L && hasDot = 0L then hasDot <- 1L; i <- i + 1L
                        else i <- len + 1L
                    if valid = 1L then
                        let intVal = if neg = 1L then -r else r
                        if hasDot = 1L then
                            fa <- FloatI.div (FloatI.fromInt intVal) (FloatI.fromInt fracScale)
                        else
                            fa <- FloatI.fromInt intVal
                    else
                        if i = len && len = 0L then fa <- FloatI.fromInt 0L
                        else fa <- 0x7FF8000000000000L
                else fa <- 0x7FF8000000000000L
            elif int32 a = 5 then fa <- FloatI.fromInt 1L
            elif int32 a = 4 || int32 a = 2 then fa <- FloatI.fromInt 0L
            else fa <- 0x7FF8000000000000L
            if tagB = 1 then fb <- FloatI.fromInt (int64 (decodeSmi b))
            elif tagB = 0 && int32 b <> 0 then
                let absB = toAbsolute b
                let htB = load8i absB
                if htB = 0L then fb <- Num.bits absB
                elif htB = 1L then
                    let s = absB
                    let len = Str.length s
                    let mutable r = 0L
                    let mutable i = 0L
                    let mutable neg = 0L
                    let mutable hasDot = 0L
                    let mutable fracScale = 1L
                    while i < len && (Str.get s i = 32L || Str.get s i = 9L) do i <- i + 1L
                    if i < len && Str.get s i = 45L then neg <- 1L; i <- i + 1L
                    elif i < len && Str.get s i = 43L then i <- i + 1L
                    let mutable valid = 0L
                    while i < len do
                        let c = Str.get s i
                        if c >= 48L && c <= 57L then
                            if hasDot = 0L then r <- r * 10L + (c - 48L)
                            else r <- r * 10L + (c - 48L); fracScale <- fracScale * 10L
                            valid <- 1L; i <- i + 1L
                        elif c = 46L && hasDot = 0L then hasDot <- 1L; i <- i + 1L
                        else i <- len + 1L
                    if valid = 1L then
                        let intVal = if neg = 1L then -r else r
                        if hasDot = 1L then
                            fb <- FloatI.div (FloatI.fromInt intVal) (FloatI.fromInt fracScale)
                        else
                            fb <- FloatI.fromInt intVal
                    else
                        if i = len && len = 0L then fb <- FloatI.fromInt 0L
                        else fb <- 0x7FF8000000000000L
                else fb <- 0x7FF8000000000000L
            elif int32 b = 5 then fb <- FloatI.fromInt 1L
            elif int32 b = 4 || int32 b = 2 then fb <- FloatI.fromInt 0L
            else fb <- 0x7FF8000000000000L
            Num.create (FloatI.sub fa fb)
        @>

        // =========================================================================
        // toString: Smi integer to string conversion
        // =========================================================================

        define "smi_to_string" <@ fun (value: Val) ->
            let num = int64 (decodeSmi value)
            let isNeg = num < 0L
            let mutable n = if isNeg then -num else num
            let mutable digitCount = 0L
            let mutable tmp = n
            if tmp = 0L then digitCount <- 1L
            else
                while tmp > 0L do
                    digitCount <- digitCount + 1L
                    tmp <- tmp / 10L
            let strLen = if isNeg then digitCount + 1L else digitCount
            let newStr = Str.create strLen
            let mutable pos = strLen - 1L
            if n = 0L then
                Str.set newStr 0L 48L  // '0'
            else
                while n > 0L do
                    Str.set newStr pos (n % 10L + 48L)
                    n <- n / 10L
                    pos <- pos - 1L
            if isNeg then Str.set newStr 0L 45L  // '-'
            Str.finish newStr
        @>

        // Number::toString of a heap number; returns the ABSOLUTE address of the new string.
        // Integers below 2^53 and values below 2^31 with an exact fraction in eighths are
        // formatted here (their exact decimal expansion is the shortest round-trip one);
        // everything else, NaN and the infinities included, goes to the managed core
        // (Js.Runtime.NumberFormat) through its cell. That call does not touch the JS
        // heap; the string is allocated after it returned.
        define "num_to_str" <@ fun (absPtr: int64) ->
            let bits = Num.bits absPtr
            let sign = (bits >>> 63) &&& 1L
            let absBits = bits &&& 0x7FFFFFFFFFFFFFFFL
            if absBits = 0L then
                Str.open_ (Str.literal "0")
            else
                let mutable intPart = -1L
                let mutable fracTrim = 0L
                let mutable fracLen = 0L
                if absBits < 0x4340000000000000L then
                    let whole = FloatI.toInt absBits
                    if FloatI.fromInt whole = absBits then
                        intPart <- whole
                    elif absBits < 0x41E0000000000000L then
                        let scaled100 = FloatI.toInt (FloatI.add (FloatI.mul absBits 0x4059000000000000L) 0x3FE0000000000000L)
                        if FloatI.div (FloatI.fromInt scaled100) 0x4059000000000000L = absBits then
                            intPart <- scaled100 / 100L
                            let rem = scaled100 % 100L
                            if rem % 10L = 0L then
                                fracTrim <- rem / 10L
                                fracLen <- 1L
                            else
                                fracTrim <- rem
                                fracLen <- 2L
                        else
                            let scaledBits = FloatI.mul absBits 0x4020000000000000L
                            let scaled = FloatI.toInt scaledBits
                            if FloatI.fromInt scaled = scaledBits then
                                intPart <- scaled >>> 3
                                let eighths = scaled &&& 7L
                                if eighths = 4L then
                                    fracTrim <- 5L
                                    fracLen <- 1L
                                elif (eighths &&& 1L) = 0L then
                                    fracTrim <- (eighths >>> 1) * 25L
                                    fracLen <- 2L
                                else
                                    fracTrim <- eighths * 125L
                                    fracLen <- 3L
                if intPart >= 0L then
                    let mutable intDigits = 0L
                    let mutable intTmp = intPart
                    if intTmp = 0L then intDigits <- 1L
                    else
                        while intTmp > 0L do
                            intDigits <- intDigits + 1L
                            intTmp <- intTmp / 10L
                    let strLen =
                        if fracLen = 0L then sign + intDigits
                        else sign + intDigits + 1L + fracLen
                    let out = Str.create strLen
                    if sign = 1L then Str.set out 0L 45L
                    let mutable n = intPart
                    let mutable intPos = sign + intDigits - 1L
                    if n = 0L then
                        Str.set out sign 48L
                    else
                        while n > 0L do
                            Str.set out intPos (n % 10L + 48L)
                            n <- n / 10L
                            intPos <- intPos - 1L
                    if fracLen <> 0L then
                        let dotPos = sign + intDigits
                        Str.set out dotPos 46L
                        let mutable f = fracTrim
                        let mutable fracPos = fracLen - 1L
                        while fracPos <> -1L do
                            Str.set out (dotPos + 1L + fracPos) (f % 10L + 48L)
                            f <- f / 10L
                            fracPos <- fracPos - 1L
                    let total = 4L + strLen * 2L
                    let aligned = (total + 7L) &&& -8L
                    allocPtrSet (out + aligned) |> ignore
                    out
                else
                    let strLen = callIndirect3 (load64i Js.QuoteLang.JsHeap.numFormatCellAddress) bits 0L 0L
                    let out = Str.create strLen
                    let mutable i = 0L
                    while i < strLen do
                        Str.set out i (load16i (Js.QuoteLang.JsHeap.numFormatTextAddress + i * 2L))
                        i <- i + 1L
                    let total = 4L + strLen * 2L
                    let aligned = (total + 7L) &&& -8L
                    allocPtrSet (out + aligned) |> ignore
                    out
        @>

        // Number formatting in every mode (JsHeap.NumFormatMode; `mode` and `arg` are
        // Smis): the managed core writes the text into its fixed native buffer and the
        // string is allocated afterwards, so no heap address is live across the call.
        // Reached through the cell at JsHeap.numFormatCellAddress + 8.
        define "num_format" <@ fun (num: Val) (mode: Val) (arg: Val) ->
            let modeI = int64 (decodeSmi mode)
            let tag = int32 num &&& 7
            if modeI = 0L && tag = 1 then
                let v = int64 (decodeSmi num)
                if v >= 0L && v <= 9L then
                    Str.char (48L + v)
                else
                    let isNeg = v < 0L
                    let mutable n = if isNeg then -v else v
                    let mutable digitCount = 0L
                    let mutable tmp = n
                    while tmp > 0L do
                        digitCount <- digitCount + 1L
                        tmp <- tmp / 10L
                    let strLen = if isNeg then digitCount + 1L else digitCount
                    let newStr = Str.create strLen
                    let mutable pos = strLen - 1L
                    while n > 0L do
                        Str.set newStr pos (n % 10L + 48L)
                        n <- n / 10L
                        pos <- pos - 1L
                    if isNeg then Str.set newStr 0L 45L
                    Str.finish newStr
            else
                let mutable resolvedTag = -1L
                let mutable absVal = 0L
                if tag = 0 && int32 num <> 0 then
                    absVal <- toAbsolute num
                    let mutable heapTag = load8i absVal
                    while heapTag = 7L do
                        let fwdOfs = load32i (absVal + 4L)
                        absVal <- toAbsolute (Val (int32 fwdOfs))
                        heapTag <- load8i absVal
                    resolvedTag <- heapTag
                if modeI = 0L && resolvedTag = 0L then
                    toOffset (numToStr absVal)
                else
                    let bits =
                        if tag = 1 then FloatI.fromInt (int64 (decodeSmi num))
                        elif resolvedTag = 0L then Num.bits absVal
                        else 0x7FF8000000000000L
                    let strLen =
                        callIndirect3
                            (load64i Js.QuoteLang.JsHeap.numFormatCellAddress)
                            bits
                            modeI
                            (int64 (decodeSmi arg))
                    let out = Str.create strLen
                    let mutable i = 0L
                    while i < strLen do
                        Str.set out i (load16i (Js.QuoteLang.JsHeap.numFormatTextAddress + i * 2L))
                        i <- i + 1L
                    Str.finish out
        @>

        // String.fromCharCode: create 1-char string from Smi char code
        define "str_fromCharCode" <@ fun (code: Val) ->
            Str.char (int64 (decodeSmi code))
        @>

        define "js_base64_encode_latin1" <@ fun (input: Val) ->
            let len = Str.length (Str.open_ input)
            if len <= 0L then
                Str.literal ""
            else
                let outLen = ((len + 2L) / 3L) * 4L
                let out = Str.create outLen
                // Str.create can trigger GC, so reopen from the tagged root before reading.
                let s = Str.open_ input
                let mutable i = 0L
                let mutable wi = 0L
                while i < len do
                    let b0 = Str.get s i &&& 255L
                    let has1 = i + 1L < len
                    let has2 = i + 2L < len
                    let b1 = if has1 then Str.get s (i + 1L) &&& 255L else 0L
                    let b2 = if has2 then Str.get s (i + 2L) &&& 255L else 0L

                    let c0v = b0 >>> 2
                    let mutable c0 = 47L
                    if c0v < 26L then c0 <- 65L + c0v
                    elif c0v < 52L then c0 <- 97L + c0v - 26L
                    elif c0v < 62L then c0 <- 48L + c0v - 52L
                    elif c0v = 62L then c0 <- 43L
                    Str.set out wi c0
                    wi <- wi + 1L

                    let c1v = ((b0 &&& 3L) <<< 4) ||| (b1 >>> 4)
                    let mutable c1 = 47L
                    if c1v < 26L then c1 <- 65L + c1v
                    elif c1v < 52L then c1 <- 97L + c1v - 26L
                    elif c1v < 62L then c1 <- 48L + c1v - 52L
                    elif c1v = 62L then c1 <- 43L
                    Str.set out wi c1
                    wi <- wi + 1L

                    if has1 then
                        let c2v = ((b1 &&& 15L) <<< 2) ||| (b2 >>> 6)
                        let mutable c2 = 47L
                        if c2v < 26L then c2 <- 65L + c2v
                        elif c2v < 52L then c2 <- 97L + c2v - 26L
                        elif c2v < 62L then c2 <- 48L + c2v - 52L
                        elif c2v = 62L then c2 <- 43L
                        Str.set out wi c2
                    else
                        Str.set out wi 61L
                    wi <- wi + 1L

                    if has2 then
                        let c3v = b2 &&& 63L
                        let mutable c3 = 47L
                        if c3v < 26L then c3 <- 65L + c3v
                        elif c3v < 52L then c3 <- 97L + c3v - 26L
                        elif c3v < 62L then c3 <- 48L + c3v - 52L
                        elif c3v = 62L then c3 <- 43L
                        Str.set out wi c3
                    else
                        Str.set out wi 61L
                    wi <- wi + 1L
                    i <- i + 3L
                Str.finish out
        @>

        define "js_base64_decode_latin1" <@ fun (input: Val) ->
            let s = Str.open_ input
            let len = Str.length s
            let mutable outLen = 0L
            let mutable i = 0L
            let mutable donePadding = false
            while i < len && not donePadding do
                let mutable group = 0L
                let mutable valid = 0L
                let mutable padding = 0L
                while i < len && valid < 4L && not donePadding do
                    let code = Str.get s i
                    if code = 61L then
                        group <- group <<< 6
                        valid <- valid + 1L
                        padding <- padding + 1L
                    else
                        let mutable v = -1L
                        if code >= 65L && code <= 90L then v <- code - 65L
                        elif code >= 97L && code <= 122L then v <- code - 97L + 26L
                        elif code >= 48L && code <= 57L then v <- code - 48L + 52L
                        elif code = 43L then v <- 62L
                        elif code = 47L then v <- 63L
                        if v >= 0L then
                            group <- (group <<< 6) ||| v
                            valid <- valid + 1L
                    i <- i + 1L
                if valid >= 2L then outLen <- outLen + 1L
                if valid >= 3L && padding < 2L then outLen <- outLen + 1L
                if valid >= 4L && padding < 1L then outLen <- outLen + 1L
                if padding > 0L then donePadding <- true
            if outLen <= 0L then
                Str.literal ""
            else
                let out = Str.create outLen
                // Str.create can trigger GC, so reopen from the tagged root before reading.
                let s = Str.open_ input
                let mutable wi = 0L
                i <- 0L
                donePadding <- false
                while i < len && not donePadding do
                    let mutable group = 0L
                    let mutable valid = 0L
                    let mutable padding = 0L
                    while i < len && valid < 4L && not donePadding do
                        let code = Str.get s i
                        if code = 61L then
                            group <- group <<< 6
                            valid <- valid + 1L
                            padding <- padding + 1L
                        else
                            let mutable v = -1L
                            if code >= 65L && code <= 90L then v <- code - 65L
                            elif code >= 97L && code <= 122L then v <- code - 97L + 26L
                            elif code >= 48L && code <= 57L then v <- code - 48L + 52L
                            elif code = 43L then v <- 62L
                            elif code = 47L then v <- 63L
                            if v >= 0L then
                                group <- (group <<< 6) ||| v
                                valid <- valid + 1L
                        i <- i + 1L
                    if valid >= 2L && valid < 4L then
                        group <- group <<< int32 ((4L - valid) * 6L)
                    if valid >= 2L then
                        Str.set out wi ((group >>> 16) &&& 255L)
                        wi <- wi + 1L
                    if valid >= 3L && padding < 2L then
                        Str.set out wi ((group >>> 8) &&& 255L)
                        wi <- wi + 1L
                    if valid >= 4L && padding < 1L then
                        Str.set out wi (group &&& 255L)
                        wi <- wi + 1L
                    if padding > 0L then donePadding <- true
                Str.finish out
        @>

        // Convert any value to string representation. Numbers that are not small
        // integers reach the managed formatting core through `num_to_str` (which touches
        // no heap value); nothing else here calls managed code.
        define "to_string" <@ fun (value: Val) ->
            if int32 value = 5 then Str.literal "true"
            elif int32 value = 4 then Str.literal "false"
            elif int32 value = 2 then Str.literal "null"
            elif int32 value = 3 then Str.literal "undefined"
            elif int32 value &&& 7 = 1 then
                // Smi integer - convert to decimal string
                let num = int64 (decodeSmi value)
                let isNeg = num < 0L
                let mutable n = if isNeg then -num else num
                let mutable digitCount = 0L
                let mutable tmp = n
                if tmp = 0L then digitCount <- 1L
                else
                    while tmp > 0L do
                        digitCount <- digitCount + 1L
                        tmp <- tmp / 10L
                let strLen = if isNeg then digitCount + 1L else digitCount
                let newStr = Str.create strLen
                let mutable pos = strLen - 1L
                if n = 0L then
                    Str.set newStr 0L 48L  // '0'
                else
                    while n > 0L do
                        Str.set newStr pos (n % 10L + 48L)
                        n <- n / 10L
                        pos <- pos - 1L
                if isNeg then Str.set newStr 0L 45L  // '-'
                Str.finish newStr
            elif int32 value &&& 7 = 6 then
                // Symbol → internal key string "@@N"
                let id = int32 value >>> 3
                if id = 1 then Str.literal "@@1"
                elif id = 2 then Str.literal "@@2"
                elif id = 3 then Str.literal "@@3"
                elif id = 4 then Str.literal "@@4"
                else Str.literal "@@0"
            elif int32 value &&& 7 = 0 && int32 value <> 0 then
                // Follow forwarding pointers (tag=7 means relocated object)
                let mutable absVal = toAbsolute value
                let mutable heapTag = load8i absVal
                while heapTag = 7L do
                    let fwdOfs = load32i(absVal + 4L)
                    absVal <- toAbsolute (Val (int32 fwdOfs))
                    heapTag <- load8i absVal
                let value = toOffset absVal
                if heapTag = 1L then
                    // Heap string pass-through
                    value
                elif heapTag = 5L then
                    // Heap-allocated symbol: the internal key "@@s<id>". The id is assigned by
                    // symbol_alloc and kept in the last slot of the symbol's property array
                    // (the address is not an identity: every collection moves the symbol).
                    let mutable n = (int64 (load32i (toAbsolute (load32i (absVal + 8L)) + 64L))) >>> 3
                    let mutable digitCount = 0L
                    let mutable tmp = n
                    if tmp = 0L then digitCount <- 1L
                    else
                        while tmp > 0L do
                            digitCount <- digitCount + 1L
                            tmp <- tmp / 10L
                    let newStr = Str.create (3L + digitCount)
                    Str.set newStr 0L 64L  // '@'
                    Str.set newStr 1L 64L  // '@'
                    Str.set newStr 2L 115L // 's'
                    let mutable pos = 3L + digitCount - 1L
                    if n = 0L then
                        Str.set newStr 3L 48L  // '0'
                    else
                        while n > 0L do
                            Str.set newStr pos (n % 10L + 48L)
                            n <- n / 10L
                            pos <- pos - 1L
                    Str.finish newStr
                elif heapTag = 4L then
                    // Array default stringification follows Array#join(",")
                    // Its length first: the string is allocated with its size
                    // (Str.create checks a long one against the heap and collects),
                    // not written at the allocation pointer as it grows.
                    let a0 = Arr.open_ value
                    let len = Arr.length a0
                    let mutable total = 0L
                    let mutable li = 0L
                    while li < len do
                        if li > 0L then total <- total + 1L
                        let elem = Arr.get a0 li
                        let elemTag = int32 elem &&& 7
                        if elemTag = 1 then
                            let mutable n = int64 (decodeSmi elem)
                            if n = 0L then total <- total + 1L
                            else
                                if n < 0L then
                                    total <- total + 1L
                                    n <- 0L - n
                                while n > 0L do
                                    total <- total + 1L
                                    n <- n / 10L
                        elif elemTag = 5 then total <- total + 4L
                        elif elemTag = 4 then total <- total + 5L
                        elif elemTag = 0 && int32 elem <> 0 then
                            let absElem = toAbsolute elem
                            let elemHeapTag = load8i absElem
                            if elemHeapTag = 1L then total <- total + Str.length absElem
                            elif elemHeapTag = 0L then
                                total <- total + callIndirect3 (load64i Js.QuoteLang.JsHeap.numFormatCellAddress) (Num.bits absElem) 0L 0L
                        li <- li + 1L
                    let strAddr = Str.create total
                    let a = Arr.open_ value
                    let mutable writePos = 0L
                    let mutable i = 0L
                    while i < len do
                        if i > 0L then
                            Str.set strAddr writePos 44L  // ','
                            writePos <- writePos + 1L
                        let elem = Arr.get a i
                        let elemTag = int32 elem &&& 7
                        if elemTag = 1 then
                            let raw = int64 (decodeSmi elem)
                            if raw = 0L then
                                Str.set strAddr writePos 48L
                                writePos <- writePos + 1L
                            else
                                let mutable n = raw
                                if n < 0L then
                                    Str.set strAddr writePos 45L
                                    writePos <- writePos + 1L
                                    n <- 0L - n
                                let mutable digitCount = 0L
                                let mutable temp = n
                                while temp > 0L do
                                    digitCount <- digitCount + 1L
                                    temp <- temp / 10L
                                let mutable pos = writePos + digitCount - 1L
                                temp <- n
                                while temp > 0L do
                                    Str.set strAddr pos (temp % 10L + 48L)
                                    pos <- pos - 1L
                                    temp <- temp / 10L
                                writePos <- writePos + digitCount
                        elif elemTag = 5 then
                            Str.set strAddr writePos 116L; writePos <- writePos + 1L
                            Str.set strAddr writePos 114L; writePos <- writePos + 1L
                            Str.set strAddr writePos 117L; writePos <- writePos + 1L
                            Str.set strAddr writePos 101L; writePos <- writePos + 1L
                        elif elemTag = 4 then
                            Str.set strAddr writePos 102L; writePos <- writePos + 1L
                            Str.set strAddr writePos 97L; writePos <- writePos + 1L
                            Str.set strAddr writePos 108L; writePos <- writePos + 1L
                            Str.set strAddr writePos 115L; writePos <- writePos + 1L
                            Str.set strAddr writePos 101L; writePos <- writePos + 1L
                        elif elemTag = 0 && int32 elem <> 0 then
                            let absElem = toAbsolute elem
                            let elemHeapTag = load8i absElem
                            if elemHeapTag = 1L then
                                let elemLen = Str.length absElem
                                let mutable k = 0L
                                while k < elemLen do
                                    Str.set strAddr writePos (Str.get absElem k)
                                    writePos <- writePos + 1L
                                    k <- k + 1L
                            elif elemHeapTag = 0L then
                                // Number: formatted by the managed core into its fixed
                                // buffer (it does not touch the JS heap).
                                let elemLen = callIndirect3 (load64i Js.QuoteLang.JsHeap.numFormatCellAddress) (Num.bits absElem) 0L 0L
                                let mutable k = 0L
                                while k < elemLen do
                                    Str.set strAddr writePos (load16i (Js.QuoteLang.JsHeap.numFormatTextAddress + k * 2L))
                                    writePos <- writePos + 1L
                                    k <- k + 1L
                        // null/undefined and unsupported element kinds stringify as empty
                        i <- i + 1L
                    store32i strAddr (int32 (1L ||| (writePos <<< 8))) |> ignore
                    Str.finish strAddr
                elif heapTag = 0L then
                    toOffset (numToStr absVal)
                elif heapTag = 3L then
                    Str.literal "function() { [native code] }"
                else
                    Str.literal "[object Object]"
            else
                Str.literal "[object Object]"
        @>

        // Get 3-bit tag: 0=heap, 1=Smi, 2=null, 3=undefined, 4=false, 5=true, 6=symbol
        define "value_tag" <@ fun (value: Val) -> mkSmi (int32 value &&& 7) @>

        // Get heap tag byte: 0=HeapNumber, 1=String, 2=Object, 3=Function, 4=Array, 5=Symbol
        define "heap_tag" <@ fun (value: Val) ->
            if int32 value &&& 7 = 0 && int32 value <> 0 then
                mkSmi (int32 (load8i (toAbsolute value)))
            else mkSmi 0
        @>

        // JS logical NOT with proper falsy semantics
        // Falsy: false(4), null(2), undefined(3), Smi 0(1), empty string, NaN
        define "js_not" <@ fun (value: Val) ->
            if int32 value = 0 || int32 value = 1 || int32 value = 2 || int32 value = 3 || int32 value = 4 then 5  // true: immediate falsy (raw 0, Smi 0, null, undefined, false)
            elif int32 value &&& 7 = 0 && int32 value <> 0 then
                let absVal = toAbsolute value
                let heapTag = load8i absVal
                if heapTag = 1L then
                    // String: empty string is falsy
                    if Str.length absVal = 0L then 5 else 4
                elif heapTag = 0L then
                    // HeapNumber: +0, -0, and NaN are falsy
                    let bits = Num.bits absVal
                    let exp = (bits >>> 52) &&& 0x7FFL
                    let man = bits &&& 0x000FFFFFFFFFFFFFL
                    if (exp = 0L && man = 0L) || (exp = 0x7FFL && man <> 0L) then 5 else 4
                elif load32int absVal = Js.Runtime.BigInt.Header then
                    if load32int (absVal + 8L) = 0 then 5 else 4
                else 4  // other heap objects are truthy
            else 4  // truthy (true, non-zero Smi, symbol)
        @>

        // typeof: returns type name string for a value
        define "typeof_to_str" <@ fun (value: Val) ->
            let tag = int32 value &&& 7
            if tag = 1 then Str.literal "number"          // Smi
            elif tag = 2 then Str.literal "object"         // null (JS quirk)
            elif tag = 3 then Str.literal "undefined"      // undefined
            elif tag = 4 then Str.literal "boolean"        // false
            elif tag = 5 then Str.literal "boolean"        // true
            elif tag = 6 then Str.literal "symbol"         // symbol
            elif tag = 0 && int32 value <> 0 then
                let mutable absV = toAbsolute value
                let mutable heapTag = load8i absV
                while heapTag = 7L do
                    absV <- toAbsolute (load32i (absV + 4L))
                    heapTag <- load8i absV
                if heapTag = 0L then Str.literal "number"      // HeapNumber
                elif heapTag = 1L then Str.literal "string"    // String
                elif heapTag = 3L then Str.literal "function"  // Function
                elif heapTag = 5L then Str.literal "symbol"    // Symbol
                elif load32int absV = Js.Runtime.BigInt.Header then Str.literal "bigint"
                else Str.literal "object"                      // Object, Array, etc.
            else Str.literal "undefined"
        @>

        // Array.flat: flatten one level of nested arrays
        define "method_arr_flat" <@ fun (arr: Val) ->
            let a = Arr.open_ arr
            let len = Arr.length a
            // First pass: count total elements
            let mutable totalLen = 0L
            let mutable i = 0L
            while i < len do
                let elem = Arr.get a i
                let elemTag = int32 elem &&& 7
                if elemTag = 0 && int32 elem <> 0 then
                    let heapTag = load8i (toAbsolute elem)
                    if heapTag = 4L then
                        totalLen <- totalLen + Arr.length (Arr.open_ elem)
                    else
                        totalLen <- totalLen + 1L
                else
                    totalLen <- totalLen + 1L
                i <- i + 1L
            // Allocate result and copy
            let newArr = Arr.create totalLen
            let aLive = Arr.open_ arr
            let mutable writeIdx = 0L
            let mutable j = 0L
            while j < len do
                let elem = Arr.get aLive j
                let elemTag = int32 elem &&& 7
                if elemTag = 0 && int32 elem <> 0 then
                    let heapTag = load8i (toAbsolute elem)
                    if heapTag = 4L then
                        let inner = Arr.open_ elem
                        let innerLen = Arr.length inner
                        let mutable k = 0L
                        while k < innerLen do
                            Arr.set newArr writeIdx (Arr.get inner k)
                            writeIdx <- writeIdx + 1L
                            k <- k + 1L
                    else
                        Arr.set newArr writeIdx elem
                        writeIdx <- writeIdx + 1L
                else
                    Arr.set newArr writeIdx elem
                    writeIdx <- writeIdx + 1L
                j <- j + 1L
            Arr.finish newArr
        @>

        // =========================================================================
        // Number check builtins (Round 4)
        // =========================================================================

        define "number_isNaN" <@ fun (x: Val) ->
            let tag = int32 x &&& 7
            if tag = 1 then 4  // Smi is never NaN -> false
            elif tag = 0 && int32 x <> 0 then
                let absX = toAbsolute x
                let heapTag = load8i absX
                if heapTag = 0L then  // HeapNumber
                    let bits = Num.bits absX
                    let exp = (bits >>> 52) &&& 0x7FFL
                    let man = bits &&& 0x000FFFFFFFFFFFFFL
                    if exp = 0x7FFL && man <> 0L then 5 else 4  // true/false
                else 4
            else 4
        @>

        define "number_isFinite" <@ fun (x: Val) ->
            let tag = int32 x &&& 7
            if tag = 1 then 5  // Smi is always finite -> true
            elif tag = 0 && int32 x <> 0 then
                let absX = toAbsolute x
                let heapTag = load8i absX
                if heapTag = 0L then  // HeapNumber
                    let bits = Num.bits absX
                    let exp = (bits >>> 52) &&& 0x7FFL
                    if exp = 0x7FFL then 4 else 5  // infinity/NaN -> false, else true
                else 4
            else 4
        @>

        define "number_isInteger" <@ fun (x: Val) ->
            let tag = int32 x &&& 7
            if tag = 1 then 5  // Smi is always integer -> true
            elif tag = 0 && int32 x <> 0 then
                let absX = toAbsolute x
                let heapTag = load8i absX
                if heapTag = 0L then  // HeapNumber
                    let bits = Num.bits absX
                    let exp = (bits >>> 52) &&& 0x7FFL
                    let man = bits &&& 0x000FFFFFFFFFFFFFL
                    if exp = 0x7FFL then 4  // NaN/Infinity -> false
                    else
                        // Check if float has no fractional bits using pure integer ops
                        // Biased exponent: exp - 1023. If >= 52, all mantissa bits are integer part
                        // If < 0, the number is < 1 (except 0) -> not integer (but ±0 handled by exponent check)
                        let unbiased = exp - 1023L
                        if unbiased >= 52L then 5  // large enough that no fractional bits exist
                        elif unbiased < 0L then
                            // |value| < 1, only integer if ±0 (which has exp=0, man=0)
                            if exp = 0L && man = 0L then 5 else 4
                        else
                            // Check if fractional mantissa bits are zero
                            let fracBits = 52L - unbiased
                            let fracMask = (1L <<< int fracBits) - 1L
                            if (man &&& fracMask) = 0L then 5 else 4
                else 4
            else 4
        @>

        define "number_to_int_raw" <@ fun (x: Val) ->
            let tag = int32 x &&& 7
            if tag = 1 then
                int64 (decodeSmi x)
            elif tag = 0 && int32 x <> 0 then
                let absX = toAbsolute x
                let heapTag = load8i absX
                if heapTag = 0L then FloatI.toInt (Num.bits absX)
                else 0L
            elif int32 x = 5 then 1L
            else 0L
        @>

        define "number_isSafeInteger" <@ fun (x: Val) ->
            let tag = int32 x &&& 7
            if tag = 1 then 5  // Smi range is inside Number.MAX_SAFE_INTEGER.
            elif tag = 0 && int32 x <> 0 then
                let absX = toAbsolute x
                let heapTag = load8i absX
                if heapTag = 0L then
                    let bits = Num.bits absX
                    let exp = (bits >>> 52) &&& 0x7FFL
                    let man = bits &&& 0x000FFFFFFFFFFFFFL
                    if exp = 0x7FFL then 4
                    else
                        let unbiased = exp - 1023L
                        if unbiased > 52L then 4
                        elif unbiased < 0L then
                            if exp = 0L && man = 0L then 5 else 4
                        else
                            let fracBits = 52L - unbiased
                            let fracMask = if fracBits = 0L then 0L else (1L <<< int fracBits) - 1L
                            if (man &&& fracMask) = 0L then 5 else 4
                else 4
            else 4
        @>

        // parseInt: parse string to integer, return as Smi
        define "parseInt" <@ fun (str: Val) ->
            let tag = int32 str &&& 7
            if tag = 1 then str  // already Smi
            elif tag = 0 && int32 str <> 0 then
                let s = Str.open_ str
                let len = Str.length s
                let mutable result = 0L
                let mutable i = 0L
                let mutable neg = 0L
                // Skip leading whitespace (space=32, tab=9, LF=10, CR=13, FF=12, VT=11)
                while i < len do
                    let ws = Str.get s i
                    if ws = 32L || ws = 9L || ws = 10L || ws = 13L || ws = 12L || ws = 11L then
                        i <- i + 1L
                    else
                        i <- i + len + 1L  // sentinel break: encodes position as i+len+1
                if i > len then
                    i <- i - len - 1L  // recover actual position of first non-ws char
                // else i = len (all whitespace)
                if i < len then
                    if Str.get s i = 45L then  // '-'
                        neg <- 1L
                        i <- i + 1L
                    elif Str.get s i = 43L then  // '+'
                        i <- i + 1L
                // Check for hex prefix 0x or 0X
                let mutable isHex = 0L
                if i + 1L < len then
                    if Str.get s i = 48L then  // '0'
                        let nx = Str.get s (i + 1L)
                        if nx = 120L || nx = 88L then  // 'x' or 'X'
                            isHex <- 1L
                            i <- i + 2L
                let mutable valid = 0L
                if isHex = 1L then
                    // Parse hex digits
                    while i < len do
                        let c = Str.get s i
                        if c >= 48L && c <= 57L then
                            result <- result * 16L + (c - 48L)
                            valid <- 1L
                        elif c >= 97L && c <= 102L then  // a-f
                            result <- result * 16L + (c - 87L)
                            valid <- 1L
                        elif c >= 65L && c <= 70L then  // A-F
                            result <- result * 16L + (c - 55L)
                            valid <- 1L
                        else
                            i <- len
                        i <- i + 1L
                else
                    // Parse decimal digits
                    while i < len do
                        let c = Str.get s i
                        if c >= 48L && c <= 57L then
                            result <- result * 10L + (c - 48L)
                            valid <- 1L
                        else
                            i <- len
                        i <- i + 1L
                if valid = 1L then
                    let v = if neg = 1L then -result else result
                    if v >= -268435456L && v <= 268435455L then
                        mkSmi (int32 v)
                    else
                        Num.create (FloatI.fromInt v)
                else Num.create 0x7FF8000000000000L  // NaN
            else Num.create 0x7FF8000000000000L  // NaN
        @>

        // parseInt with explicit radix (2-36)
        define "parseInt_radix" <@ fun (str: Val) (radix: Val) ->
            let tag = int32 str &&& 7
            if tag = 1 then str  // already Smi
            elif tag = 0 && int32 str <> 0 then
                let s = Str.open_ str
                let len = Str.length s
                let mutable result = 0L
                let mutable i = 0L
                let mutable neg = 0L
                // Skip leading whitespace
                while i < len do
                    let ws = Str.get s i
                    if ws = 32L || ws = 9L || ws = 10L || ws = 13L then
                        i <- i + 1L
                    else
                        i <- i + len + 1L
                if i > len then i <- i - len - 1L
                if i < len then
                    if Str.get s i = 45L then neg <- 1L; i <- i + 1L
                    elif Str.get s i = 43L then i <- i + 1L
                // Determine radix
                let radixTag = int32 radix &&& 7
                let r = if radixTag = 1 then int64 (decodeSmi radix) else 10L
                // Skip 0x prefix for radix 16
                if r = 16L && i + 1L < len then
                    if Str.get s i = 48L then
                        let nx = Str.get s (i + 1L)
                        if nx = 120L || nx = 88L then i <- i + 2L
                let mutable valid = 0L
                while i < len do
                    let c = Str.get s i
                    let mutable digit = -1L
                    if c >= 48L && c <= 57L then digit <- c - 48L
                    elif c >= 97L && c <= 122L then digit <- c - 87L  // a-z → 10-35
                    elif c >= 65L && c <= 90L then digit <- c - 55L   // A-Z → 10-35
                    if digit >= 0L && digit < r then
                        result <- result * r + digit
                        valid <- 1L
                        i <- i + 1L
                    else
                        i <- len + 1L  // break
                if valid = 1L then
                    let v = if neg = 1L then -result else result
                    if v >= -268435456L && v <= 268435455L then
                        mkSmi (int32 v)
                    else
                        Num.create (FloatI.fromInt v)
                else Num.create 0x7FF8000000000000L  // NaN
            else Num.create 0x7FF8000000000000L  // NaN
        @>

        // Number: convert value to number as Smi (identity for Smi, parse strings)
        define "to_number" <@ fun (value: Val) ->
            let tag = int32 value &&& 7
            if tag = 1 then value  // Already Smi
            elif tag = 0 && int32 value <> 0 then
                let abs = toAbsolute value
                let ht = int64 (JsString.tag (JsString.header abs))  // heap tag byte
                if ht = 1L then  // HeapTag.String
                    // String: parse as number (with whitespace trimming)
                    let s = abs
                    let len = Str.length s
                    let mutable result = 0L
                    let mutable i = 0L
                    let mutable neg = 0L
                    // Skip leading whitespace
                    while i < len do
                        let ws = Str.get s i
                        if ws = 32L || ws = 9L || ws = 10L || ws = 13L || ws = 12L || ws = 11L then
                            i <- i + 1L
                        else
                            i <- i + len + 1L
                    if i > len then i <- i - len - 1L
                    // Check for empty string (or all whitespace)
                    if i >= len then Val 1  // Smi(0)
                    else
                        if Str.get s i = 45L then  // '-'
                            neg <- 1L
                            i <- i + 1L
                        elif Str.get s i = 43L then  // '+'
                            i <- i + 1L
                        // Check for "Infinity"
                        let mutable isInf = 0L
                        if i + 7L < len && Str.get s i = 73L && Str.get s (i+1L) = 110L && Str.get s (i+2L) = 102L
                            && Str.get s (i+3L) = 105L && Str.get s (i+4L) = 110L && Str.get s (i+5L) = 105L
                            && Str.get s (i+6L) = 116L && Str.get s (i+7L) = 121L then
                            // Check remaining is only whitespace
                            let mutable infOk = 1L
                            let mutable ti = i + 8L
                            while ti < len do
                                let tc = Str.get s ti
                                if tc = 32L || tc = 9L || tc = 10L || tc = 13L then ti <- ti + 1L
                                else infOk <- 0L; ti <- len
                            if infOk = 1L then isInf <- 1L
                        if isInf = 1L then
                            if neg = 1L then Num.create 0xFFF0000000000000L  // -Infinity
                            else Num.create 0x7FF0000000000000L  // +Infinity
                        else
                        // Check for hex (0x/0X), binary (0b/0B), octal (0o/0O)
                        let mutable radixMode = 0L  // 0=decimal, 16=hex, 2=binary, 8=octal
                        // (a signed radix literal such as "+0x1" is not a StringNumericLiteral)
                        if i + 1L < len && Str.get s i = 48L
                           && (i = 0L || (Str.get s (i - 1L) <> 43L && Str.get s (i - 1L) <> 45L)) then  // '0'
                            let nx = Str.get s (i + 1L)
                            if nx = 120L || nx = 88L then radixMode <- 16L; i <- i + 2L       // 'x'/'X'
                            elif nx = 98L || nx = 66L then radixMode <- 2L; i <- i + 2L       // 'b'/'B'
                            elif nx = 111L || nx = 79L then radixMode <- 8L; i <- i + 2L      // 'o'/'O'
                        let mutable valid = 0L
                        let mutable hasDot = 0L
                        let mutable fracDiv = 1L
                        let mutable fracPart = 0L
                        let mutable hasE = 0L
                        let mutable eSign = 1L
                        let mutable eVal = 0L
                        if radixMode = 16L then
                            while i < len do
                                let c = Str.get s i
                                if c >= 48L && c <= 57L then result <- result * 16L + (c - 48L); valid <- 1L
                                elif c >= 97L && c <= 102L then result <- result * 16L + (c - 87L); valid <- 1L
                                elif c >= 65L && c <= 70L then result <- result * 16L + (c - 55L); valid <- 1L
                                else i <- i + len + 1L
                                i <- i + 1L
                        elif radixMode = 2L then
                            while i < len do
                                let c = Str.get s i
                                if c = 48L || c = 49L then result <- result * 2L + (c - 48L); valid <- 1L
                                else i <- i + len + 1L
                                i <- i + 1L
                        elif radixMode = 8L then
                            while i < len do
                                let c = Str.get s i
                                if c >= 48L && c <= 55L then result <- result * 8L + (c - 48L); valid <- 1L
                                else i <- i + len + 1L
                                i <- i + 1L
                        else
                            while i < len do
                                let c = Str.get s i
                                if hasE = 1L then
                                    if c >= 48L && c <= 57L then
                                        eVal <- eVal * 10L + (c - 48L)
                                    elif c = 43L then eSign <- 1L  // '+'
                                    elif c = 45L then eSign <- -1L // '-'
                                    else i <- i + len + 1L  // break
                                elif c >= 48L && c <= 57L then
                                    if hasDot = 1L then
                                        fracPart <- fracPart * 10L + (c - 48L)
                                        fracDiv <- fracDiv * 10L
                                    else
                                        result <- result * 10L + (c - 48L)
                                    valid <- 1L
                                elif c = 46L && hasDot = 0L then  // '.'
                                    hasDot <- 1L
                                elif (c = 101L || c = 69L) && valid = 1L then // 'e' or 'E'
                                    hasE <- 1L
                                else
                                    i <- i + len + 1L  // sentinel break
                                i <- i + 1L
                        // Check trailing chars are only whitespace
                        let mutable trailOk = 1L
                        if i > len then
                            let actualEnd = i - len - 1L
                            let mutable ti = actualEnd
                            while ti < len do
                                let tc = Str.get s ti
                                if tc = 32L || tc = 9L || tc = 10L || tc = 13L then
                                    ti <- ti + 1L
                                else
                                    trailOk <- 0L
                                    ti <- len
                        if valid = 1L && trailOk = 1L then
                            if hasDot = 1L || hasE = 1L then
                                // Float result: use float arithmetic
                                let mutable fval = FloatI.fromInt result
                                if hasDot = 1L then
                                    let frac = FloatI.div (FloatI.fromInt fracPart) (FloatI.fromInt fracDiv)
                                    fval <- FloatI.add fval frac
                                if neg = 1L then
                                    fval <- fval ^^^ 0x8000000000000000L  // flip the sign bit (keeps -0)
                                if hasE = 1L then
                                    let mutable ep = eVal * eSign
                                    let mutable mul = FloatI.fromInt 1L
                                    let ten = FloatI.fromInt 10L
                                    if ep > 0L then
                                        while ep > 0L do
                                            mul <- FloatI.mul mul ten
                                            ep <- ep - 1L
                                        fval <- FloatI.mul fval mul
                                    elif ep < 0L then
                                        while ep < 0L do
                                            mul <- FloatI.mul mul ten
                                            ep <- ep + 1L
                                        fval <- FloatI.div fval mul
                                Num.create fval
                            else
                                let v = if neg = 1L then -result else result
                                if neg = 1L && result = 0L then
                                    Num.create 0x8000000000000000L  // "-0" is negative zero
                                elif v >= -268435456L && v <= 268435455L then
                                    mkSmi (int32 v)
                                else
                                    Num.create (FloatI.fromInt v)
                        else Num.create 0x7FF8000000000000L  // NaN
                elif ht = 0L then
                    // Heap number: pass through
                    value
                elif ht = 4L then
                    // Array: convert to primitive first
                    // [] → "" → 0; [1] → "1" → 1; [1,2] → "1,2" → NaN
                    let arrLen = (int64 (load32i abs)) >>> 16
                    if arrLen = 0L then Val 1  // [] → 0 (Smi)
                    elif arrLen = 1L then
                        // Single element: convert that element to number
                        let elem = int64 (load32i(abs + 8L))
                        let elemTag = elem &&& 7L
                        if elemTag = 1L then Val (int32 elem)  // already SMI
                        elif elemTag = 0L && elem <> 0L then
                            let elemHt = load8i (toAbsolute (Val (int32 elem)))
                            if elemHt = 0L then Val (int32 elem)  // heap number passthrough
                            elif elemHt = 1L then
                                // String element: recurse by calling self pattern
                                // For simplicity, just return NaN for non-trivial cases
                                Num.create 0x7FF8000000000000L
                            else Num.create 0x7FF8000000000000L
                        elif elem = 2L then Val 1  // [null] → 0
                        elif elem = 3L then Num.create 0x7FF8000000000000L  // [undefined] → NaN
                        else Num.create 0x7FF8000000000000L
                    else Num.create 0x7FF8000000000000L  // multi-element → NaN
                else Num.create 0x7FF8000000000000L  // object/function → NaN
            elif tag = 4 then Val 1  // false → 0
            elif tag = 5 then mkSmi 1  // true → 1
            elif int32 value = 2 then Val 1  // null → 0
            else Num.create 0x7FF8000000000000L  // undefined → NaN
        @>

        // =========================================================================
        // RegExp builtins
        // =========================================================================

        // Shared UCD property name -> packed ((propType <<< 32) ||| propParam) expression (-1L if unknown)
        // and runtime code-point UCD property matcher spliced into both standalone \p{...} and BRACKET16.
        let ucdPropSpecQ =
            <@ fun (nLen: int64) (c0: int64) (c1: int64) (c2: int64) ->
                let mutable propType = -1L
                let mutable propParam = 0L
                if nLen = 1L then
                    if c0 = 76L then propType <- 0L; propParam <- 0L ||| (4L <<< 8)     // L: GC 0-4
                    elif c0 = 78L then propType <- 0L; propParam <- 8L ||| (10L <<< 8)  // N: GC 8-10
                    elif c0 = 80L then propType <- 0L; propParam <- 11L ||| (17L <<< 8) // P: GC 11-17
                    elif c0 = 83L then propType <- 0L; propParam <- 18L ||| (21L <<< 8) // S: GC 18-21
                    elif c0 = 90L then propType <- 0L; propParam <- 22L ||| (24L <<< 8) // Z: GC 22-24
                    elif c0 = 67L then propType <- 0L; propParam <- 25L ||| (29L <<< 8) // C: GC 25-29
                    elif c0 = 77L then propType <- 0L; propParam <- 5L ||| (7L <<< 8)   // M: GC 5-7
                elif nLen = 2L then
                    if c0 = 76L then  // L?
                        if c1 = 117L then propType <- 0L; propParam <- 0L ||| (0L <<< 8)   // Lu
                        elif c1 = 108L then propType <- 0L; propParam <- 1L ||| (1L <<< 8) // Ll
                        elif c1 = 116L then propType <- 0L; propParam <- 2L ||| (2L <<< 8) // Lt
                        elif c1 = 109L then propType <- 0L; propParam <- 3L ||| (3L <<< 8) // Lm
                        elif c1 = 111L then propType <- 0L; propParam <- 4L ||| (4L <<< 8) // Lo
                    elif c0 = 77L then  // M?
                        if c1 = 110L then propType <- 0L; propParam <- 5L ||| (5L <<< 8)   // Mn
                        elif c1 = 99L then propType <- 0L; propParam <- 6L ||| (6L <<< 8)  // Mc
                        elif c1 = 101L then propType <- 0L; propParam <- 7L ||| (7L <<< 8) // Me
                    elif c0 = 78L then  // N?
                        if c1 = 100L then propType <- 0L; propParam <- 8L ||| (8L <<< 8)   // Nd
                        elif c1 = 108L then propType <- 0L; propParam <- 9L ||| (9L <<< 8) // Nl
                        elif c1 = 111L then propType <- 0L; propParam <- 10L ||| (10L <<< 8) // No
                    elif c0 = 80L then  // P?
                        if c1 = 99L then propType <- 0L; propParam <- 11L ||| (11L <<< 8)   // Pc
                        elif c1 = 100L then propType <- 0L; propParam <- 12L ||| (12L <<< 8) // Pd
                        elif c1 = 115L then propType <- 0L; propParam <- 13L ||| (13L <<< 8) // Ps
                        elif c1 = 101L then propType <- 0L; propParam <- 14L ||| (14L <<< 8) // Pe
                        elif c1 = 105L then propType <- 0L; propParam <- 15L ||| (15L <<< 8) // Pi
                        elif c1 = 102L then propType <- 0L; propParam <- 16L ||| (16L <<< 8) // Pf
                        elif c1 = 111L then propType <- 0L; propParam <- 17L ||| (17L <<< 8) // Po
                    elif c0 = 83L then  // S?
                        if c1 = 109L then propType <- 0L; propParam <- 18L ||| (18L <<< 8)   // Sm
                        elif c1 = 99L then propType <- 0L; propParam <- 19L ||| (19L <<< 8)  // Sc
                        elif c1 = 107L then propType <- 0L; propParam <- 20L ||| (20L <<< 8) // Sk
                        elif c1 = 111L then propType <- 0L; propParam <- 21L ||| (21L <<< 8) // So
                    elif c0 = 90L then  // Z?
                        if c1 = 115L then propType <- 0L; propParam <- 22L ||| (22L <<< 8)   // Zs
                        elif c1 = 108L then propType <- 0L; propParam <- 23L ||| (23L <<< 8) // Zl
                        elif c1 = 112L then propType <- 0L; propParam <- 24L ||| (24L <<< 8) // Zp
                    elif c0 = 67L then  // C?
                        if c1 = 99L then propType <- 0L; propParam <- 25L ||| (25L <<< 8)    // Cc
                        elif c1 = 102L then propType <- 0L; propParam <- 26L ||| (26L <<< 8) // Cf
                        elif c1 = 115L then propType <- 0L; propParam <- 27L ||| (27L <<< 8) // Cs
                        elif c1 = 111L then propType <- 0L; propParam <- 28L ||| (28L <<< 8) // Co
                        elif c1 = 110L then propType <- 0L; propParam <- 29L ||| (29L <<< 8) // Cn
                elif nLen >= 4L then
                    if c0 = 76L && c1 = 101L && c2 = 116L then propType <- 0L; propParam <- 0L ||| (4L <<< 8)    // Letter
                    elif c0 = 78L && c1 = 117L && c2 = 109L then propType <- 0L; propParam <- 8L ||| (10L <<< 8) // Number
                    elif c0 = 65L && c1 = 108L && c2 = 112L then propType <- 1L; propParam <- 1L                 // Alphabetic
                    elif c0 = 87L && c1 = 104L && c2 = 105L then propType <- 1L; propParam <- 2L                 // White_Space
                    elif c0 = 85L && c1 = 112L && c2 = 112L then propType <- 1L; propParam <- 4096L              // Uppercase
                    elif c0 = 76L && c1 = 111L && c2 = 119L then propType <- 1L; propParam <- 8192L              // Lowercase
                    elif c0 = 77L && c1 = 97L && c2 = 114L then propType <- 0L; propParam <- 5L ||| (7L <<< 8)   // Mark
                    elif c0 = 80L && c1 = 117L && c2 = 110L then propType <- 0L; propParam <- 11L ||| (17L <<< 8)// Punctuation
                    elif c0 = 83L && c1 = 121L && c2 = 109L then propType <- 0L; propParam <- 18L ||| (21L <<< 8)// Symbol
                    elif c0 = 83L && c1 = 101L && c2 = 112L then propType <- 0L; propParam <- 22L ||| (24L <<< 8)// Separator
                    elif c0 = 68L && c1 = 101L && c2 = 99L then propType <- 0L; propParam <- 8L ||| (8L <<< 8)   // Decimal_Number
                    elif (nLen = 14L || nLen = 7L) && c0 = 80L && c1 = 97L && c2 = 116L then
                        propType <- 2L; propParam <- 0L  // Pattern_Syntax / Pat_Syn
                if propType >= 0L then (propType <<< 32) ||| propParam else -1L
            @>

        let ucdPropMatchesQ =
            <@ fun (cpVal: int64) (propTypeVal: int64) (pLo: int64) (pHi: int64) ->
                let ucdBase = load64i (contextBase() + 328L)  // UcdBaseAddr
                let mutable propMatch = 0L
                if propTypeVal = 0L then
                    let tableOff = load64i (contextBase() + 344L)  // UcdCoreOff
                    let blockShift = load8i (ucdBase + tableOff)
                    let stage1Len = load16i (ucdBase + tableOff + 1L)
                    let defaultBlk = load16i (ucdBase + tableOff + 8L)
                    let stage1Off = tableOff + 10L
                    let stage2Off = stage1Off + stage1Len * 2L
                    let s1idx = cpVal >>> (int32 blockShift)
                    let blockIdx = if s1idx < stage1Len then load16i (ucdBase + stage1Off + s1idx * 2L) else defaultBlk
                    let idx = blockIdx + (cpVal &&& ((1L <<< (int32 blockShift)) - 1L))
                    let coreVal = signExtend32 (int64 (load32i (ucdBase + stage2Off + idx * 4L)))
                    let gc = coreVal &&& 0x1FL
                    if gc >= pLo && gc <= pHi then propMatch <- 1L
                elif propTypeVal = 2L then
                    if (cpVal >= 0x21L && cpVal <= 0x2FL) || (cpVal >= 0x3AL && cpVal <= 0x40L)
                       || (cpVal >= 0x5BL && cpVal <= 0x5EL) || cpVal = 0x60L || (cpVal >= 0x7BL && cpVal <= 0x7EL)
                       || (cpVal >= 0xA1L && cpVal <= 0xA7L) || cpVal = 0xA9L || (cpVal >= 0xABL && cpVal <= 0xACL)
                       || cpVal = 0xAEL || (cpVal >= 0xB0L && cpVal <= 0xB1L) || cpVal = 0xB6L || cpVal = 0xBBL || cpVal = 0xBFL
                       || cpVal = 0xD7L || cpVal = 0xF7L || (cpVal >= 0x2010L && cpVal <= 0x2027L) || (cpVal >= 0x2030L && cpVal <= 0x203EL)
                       || (cpVal >= 0x2041L && cpVal <= 0x2053L) || (cpVal >= 0x2055L && cpVal <= 0x205EL) || (cpVal >= 0x2190L && cpVal <= 0x245FL)
                       || (cpVal >= 0x2500L && cpVal <= 0x2775L) || (cpVal >= 0x2794L && cpVal <= 0x2BFFL) || (cpVal >= 0x2E00L && cpVal <= 0x2E7FL)
                       || (cpVal >= 0x3001L && cpVal <= 0x3003L) || (cpVal >= 0x3008L && cpVal <= 0x3020L) || cpVal = 0x3030L
                       || (cpVal >= 0xFD3EL && cpVal <= 0xFD3FL) || (cpVal >= 0xFE45L && cpVal <= 0xFE46L) then
                        propMatch <- 1L
                else
                    let bitmask = pLo + pHi * 256L
                    let tableOff = load64i (contextBase() + 352L)  // UcdBprpOff
                    let blockShift = load8i (ucdBase + tableOff)
                    let stage1Len = load16i (ucdBase + tableOff + 1L)
                    let defaultBlk = load16i (ucdBase + tableOff + 8L)
                    let stage1Off = tableOff + 10L
                    let stage2Off = stage1Off + stage1Len * 2L
                    let s1idx = cpVal >>> (int32 blockShift)
                    let blockIdx = if s1idx < stage1Len then load16i (ucdBase + stage1Off + s1idx * 2L) else defaultBlk
                    let idx = blockIdx + (cpVal &&& ((1L <<< (int32 blockShift)) - 1L))
                    let bprpVal = load16i (ucdBase + stage2Off + idx * 2L)
                    if bprpVal &&& bitmask <> 0L then propMatch <- 1L
                propMatch
            @>

        // __regex_compile: pattern (JsVal offset) -> flags (JsVal offset) -> RegExp (JsVal offset)
        // Parses pattern string into bytecode, builds RegExp heap object.
        // RegExp layout: [tag=6:1][flags:1][numGroups:2][lastIndex:4][bytecodeLen:4][sourceOff:4] = 16 bytes header,
        // the bytecode, padding to 8, then the expando slot (a reference, 4 bytes) and 4 bytes of padding
        // Bytecode follows immediately after header.
        //
        // Bytecode format (byte-oriented):
        //   Opcode byte encodes instruction in upper 6 bits, flags in lower 2 bits.
        //   Inst 0 (CHR): followed by 1-4 UTF-8 bytes of the character
        //   Branch displacements are native u16 relative to the opcode, modulo 65536.
        //   A complete atom can therefore move (or repeat) without relocating its branches.
        //   Consuming instructions use flag bit 1 to read backwards in lookbehind.
        //   Inst 1 (GOTO): [target: u16]
        //   Inst 2 (SPLIT): [target1: u16][target2: u16]
        //   Inst 3 (SAVE): [slot: u16]
        //   Inst 4 (ANY): matches any code point (s flag: also \n)
        //   Inst 5 (END/$):
        //   Inst 6 (START/^):
        //   Inst 7 (MATCH): end of program
        //   Inst 8 (BRACKET): [count: u16][ranges...] flags bit0=invert
        //   Inst 9 (BACKREF): [group: u16]
        //   Inst 10 (WBOUND): flags bit0=inverted (\B)
        //   Inst 11 (ASSERT_START): [after: u16], flags bit0=negative
        //   Inst 12 (ASSERT_END)
        //   Inst 13 (UCD_PROP): [type: u8][param: u16], flags bit0=inverted
        //   Inst 14 (CLEAR): [first group: u16][count: u16] at repeat entry
        //   Inst 15/16 (BEGIN/END_ITERATION): reject empty optional iterations
        //   Inst 17 (BRACKET16): [count: u16][16-bit big-endian lo/hi ranges...] flags bit0=invert
        let regexCompileScratchBaseOffset = Js.Runtime.Context.ContextOffsets.RegexScratchBase
        let regexCompileScratchSizeOffset = Js.Runtime.Context.ContextOffsets.RegexScratchSize
        let regexTracePerfEnabledAddr = regexCompileTraceEnabledAddr
        let regexTraceTableAddr = regexCompileTraceTableAddr
        let regexTraceTableMask = regexCompileTraceTableMaskValue
        let regexTraceCountAddr = regexCompileTraceCountAddr
        let regexTraceTotalPatternLenAddr = regexCompileTraceTotalPatternLenAddr
        let regexTraceMaxPatternLenAddr = regexCompileTraceMaxPatternLenAddr
        let regexTraceMaxPatternHashAddr = regexCompileTraceMaxPatternHashAddr
        let regexTraceMaxPatternFlagsAddr = regexCompileTraceMaxPatternFlagsAddr
        let regexTraceMaxPatternPipesAddr = regexCompileTraceMaxPatternPipesAddr
        let regexTraceRepeatCountAddr = regexCompileTraceRepeatCountAddr
        let regexTraceUniqueCountAddr = regexCompileTraceUniqueCountAddr
        let regexTraceProbeCountAddr = regexCompileTraceProbeCountAddr
        let regexTraceMaxBytecodeLenAddr = regexCompileTraceMaxBytecodeLenAddr
        let regexTraceFailedCountAddr = regexCompileTraceFailedCountAddr
        let regexBcCacheAddr = regexBytecodeCacheAddr
        let regexBcCacheMask = regexBytecodeCacheMaskValue
        let regexBcCacheMaxPatLen = regexBytecodeCacheMaxPatLenValue
        let regexBcCacheMaxBcLen = regexBytecodeCacheMaxBcLenValue
        let regexBcCachePatOffset = regexBytecodeCachePatOffsetValue
        let regexBcCacheBcOffset = regexBytecodeCacheBcOffsetValue
        let regexBcCacheEntrySize = regexBytecodeCacheEntrySizeValue
        define "regex_compile" <@ fun (patternOff: Val) (flagsOff: Val) ->
            let patStr = Str.open_ patternOff
            let patLen = Str.length patStr
            let flagStr = Str.open_ flagsOff
            let flagLen = Str.length flagStr
            let ctx = contextBase()
            let scratchBase = load64i (ctx + regexCompileScratchBaseOffset)
            let scratchSize = load64i (ctx + regexCompileScratchSizeOffset)
            let regexTraceEnabled = load64i regexTracePerfEnabledAddr <> 0L

            // Parse flags
            let mutable flagBits = 0L
            let mutable fi = 0L
            while fi < flagLen do
                let fc = Str.get flagStr fi
                if fc = 100L then flagBits <- flagBits ||| 128L     // 'd' = 0x80
                elif fc = 103L then flagBits <- flagBits ||| 1L    // 'g' = 0x01
                elif fc = 105L then flagBits <- flagBits ||| 2L  // 'i' = 0x02
                elif fc = 109L then flagBits <- flagBits ||| 4L  // 'm' = 0x04
                elif fc = 115L then flagBits <- flagBits ||| 8L  // 's' = 0x08
                elif fc = 117L then flagBits <- flagBits ||| 32L // 'u' = 0x20
                elif fc = 118L then flagBits <- flagBits ||| 64L // 'v' = 0x40
                elif fc = 121L then flagBits <- flagBits ||| 16L // 'y' = 0x10
                fi <- fi + 1L
            let mutable regexTraceHash = 1125899906842597L
            let mutable regexTracePipeCount = 0L
            let mutable hi = 0L
            while hi < patLen do
                let hc = Str.get patStr hi
                regexTraceHash <- (regexTraceHash * 131L) ^^^ hc
                if hc = 124L then regexTracePipeCount <- regexTracePipeCount + 1L
                hi <- hi + 1L
            regexTraceHash <- regexTraceHash ^^^ (patLen <<< 17) ^^^ (flagBits <<< 41)
            if regexTraceHash = 0L then regexTraceHash <- 1L
            if regexTraceEnabled then
                let countPtr = ptr<int64> regexTraceCountAddr
                countPtr *<- ((countPtr |> deref) + 1L)
                let totalLenPtr = ptr<int64> regexTraceTotalPatternLenAddr
                totalLenPtr *<- ((totalLenPtr |> deref) + patLen)
                let maxLenPtr = ptr<int64> regexTraceMaxPatternLenAddr
                if patLen > (maxLenPtr |> deref) then
                    maxLenPtr *<- patLen
                    (ptr<int64> regexTraceMaxPatternHashAddr) *<- regexTraceHash
                    (ptr<int64> regexTraceMaxPatternFlagsAddr) *<- flagBits
                    (ptr<int64> regexTraceMaxPatternPipesAddr) *<- regexTracePipeCount
                let entries = arr<RegexCompileTraceEntry> regexTraceTableAddr (regexTraceTableMask + 1L)
                let mutable probe = 0L
                let mutable tableDone = 0L
                let startIndex = regexTraceHash &&& regexTraceTableMask
                while tableDone = 0L && probe <= regexTraceTableMask do
                    let entryIndex = (startIndex + probe) &&& regexTraceTableMask
                    let entry = entries .@. entryIndex
                    let hashPtr = entry .*-> fun e -> e.Hash
                    let entryHash = hashPtr |> deref
                    if entryHash = 0L then
                        hashPtr *<- regexTraceHash
                        (entry .*-> fun e -> e.Flags) *<- flagBits
                        (entry .*-> fun e -> e.Length) *<- patLen
                        (entry .*-> fun e -> e.Count) *<- 1L
                        (entry .*-> fun e -> e.PipeCount) *<- regexTracePipeCount
                        let uniquePtr = ptr<int64> regexTraceUniqueCountAddr
                        uniquePtr *<- ((uniquePtr |> deref) + 1L)
                        tableDone <- 1L
                    elif entryHash = regexTraceHash
                        && ((entry .*-> fun e -> e.Flags) |> deref) = flagBits
                        && ((entry .*-> fun e -> e.Length) |> deref) = patLen then
                        let entryCountPtr = entry .*-> fun e -> e.Count
                        entryCountPtr *<- ((entryCountPtr |> deref) + 1L)
                        let repeatPtr = ptr<int64> regexTraceRepeatCountAddr
                        repeatPtr *<- ((repeatPtr |> deref) + 1L)
                        tableDone <- 1L
                    else
                        probe <- probe + 1L
                let probePtr = ptr<int64> regexTraceProbeCountAddr
                probePtr *<- ((probePtr |> deref) + probe + 1L)

            let mutable cacheHitAddr = 0L
            if patLen <= regexBcCacheMaxPatLen then
                let startSlot = regexTraceHash &&& regexBcCacheMask
                let mutable probe = 0L
                let mutable probing = 1L
                while probing = 1L && probe < 4L do
                    let slot = (startSlot + probe) &&& regexBcCacheMask
                    let entryAddr = regexBcCacheAddr + slot * regexBcCacheEntrySize
                    let entryHash = load64i entryAddr
                    if entryHash = 0L then
                        probing <- 0L
                    elif entryHash = regexTraceHash
                         && load64i (entryAddr + 8L) = flagBits
                         && load64i (entryAddr + 16L) = patLen then
                        let mutable ci = 0L
                        let mutable eq = 1L
                        while ci < patLen && eq = 1L do
                            if Str.get patStr ci <> load16i (entryAddr + regexBcCachePatOffset + ci * 2L) then
                                eq <- 0L
                            ci <- ci + 1L
                        if eq = 1L then
                            cacheHitAddr <- entryAddr
                            probing <- 0L
                        else
                            probe <- probe + 1L
                    else
                        probe <- probe + 1L

            if cacheHitAddr <> 0L then
                let cachedBcLen = load64i (cacheHitAddr + 24L)
                let cachedGroupCount = load64i (cacheHitAddr + 32L)
                if regexTraceEnabled then
                    let maxLenNow = (ptr<int64> regexTraceMaxPatternLenAddr) |> deref
                    let maxHashNow = (ptr<int64> regexTraceMaxPatternHashAddr) |> deref
                    if patLen = maxLenNow && regexTraceHash = maxHashNow then
                        (ptr<int64> regexTraceMaxBytecodeLenAddr) *<- cachedBcLen
                let expandoSlot = (16L + cachedBcLen + 7L) &&& ~~~7L
                let totalSize = expandoSlot + 8L
                let regexpAddr = allocBytes totalSize
                let bcSrc = cacheHitAddr + regexBcCacheBcOffset
                let mutable bi = 0L
                while bi + 8L <= cachedBcLen do
                    store64i (regexpAddr + 16L + bi) (load64i (bcSrc + bi)) |> ignore
                    bi <- bi + 8L
                while bi < cachedBcLen do
                    store8i (regexpAddr + 16L + bi) (load8i (bcSrc + bi)) |> ignore
                    bi <- bi + 1L
                store8i regexpAddr 6L |> ignore
                store8i (regexpAddr + 1L) flagBits |> ignore
                store8i (regexpAddr + 2L) (cachedGroupCount &&& 0xFFL) |> ignore
                store8i (regexpAddr + 3L) (cachedGroupCount >>> 8) |> ignore
                store32i (regexpAddr + 4L) 0 |> ignore
                store32i (regexpAddr + 8L) (int32 cachedBcLen) |> ignore
                let livePatStr = Str.open_ patternOff
                store32i (regexpAddr + 12L) (int32 (toOffset livePatStr)) |> ignore
                store64i (regexpAddr + expandoSlot) 0L |> ignore
                toOffset regexpAddr
            else

                // Reserve 16 bytes for header, emit bytecode starting at offset 16
                let regexpAddr = allocPtr()
                let mutable bpos = 16L   // write cursor (skip header)
                let mutable ppos = 0L    // parse cursor in pattern
                let mutable groupCount = 0L
                let mutable compileFailed = 0L  // 1: resource limit; 2: invalid group syntax
                let bytecodeLimit = 65000L

                let mutable backwards = 0L

                // Parse the pattern string and emit bytecode
                // We implement a simplified recursive-descent parser using a manual stack
                // to avoid needing mutual recursion in QuoteLang.
                //
                // Approach: single-pass, handle alternation/concat/quantifiers/atoms inline.
                // Use a fixup stack for alternation patches.

                // Use the dedicated native regex scratch as segmented stacks.
                // Older tiny fixed regions could overlap on large XRegExp/Unicode
                // patterns and corrupt the bytecode write cursor.
                let fixupCapacity = 65536L
                let groupCapacity = 16384L
                let altCapacity = 16384L
                let fixupBaseIdxCapacity = 16384L
                let scratchNeeded = (fixupCapacity + groupCapacity + groupCapacity + altCapacity + fixupBaseIdxCapacity) * 4L
                if scratchBase = 0L || scratchSize < scratchNeeded then
                    compileFailed <- 1L
                let fixupBase = scratchBase
                let mutable fixupTop = 0L

                // Group entry: bytecode position, enclosing direction, preceding capture count.
                // Each capture takes six bytes, so the count fits in the high 15 bits.
                let groupStartBase = fixupBase + fixupCapacity * 4L
                let mutable groupStartTop = 0L
                // Group type stack: tracks which group number each '(' has (0 = non-capturing)
                let groupTypeBase = groupStartBase + groupCapacity * 4L
                let mutable groupTypeTop = 0L
                // Alternation start stack: tracks where current alternative began
                // Push when entering group, pop when leaving
                let altStartBase = groupTypeBase + groupCapacity * 4L
                let mutable altStartTop = 0L
                // Push initial alternation start (beginning of pattern bytecode)
                if compileFailed = 0L then
                    store32i (altStartBase + altStartTop * 4L) 16 |> ignore
                    altStartTop <- altStartTop + 1L
                // Fixup base index stack: tracks fixupTop at group entry (for scoped patching)
                let fixupBaseIdxBase = altStartBase + altCapacity * 4L
                let mutable fixupBaseIdxTop = 0L
                // Push initial fixup base index (0)
                if compileFailed = 0L then
                    store32i (fixupBaseIdxBase + fixupBaseIdxTop * 4L) 0 |> ignore
                    fixupBaseIdxTop <- fixupBaseIdxTop + 1L

                // Phase 1: Emit bytecode for the pattern
                let mutable parsing = if compileFailed = 0L then 1L else 0L
                let mutable atomStart = 16L  // tracks bytecode pos before current atom
                while parsing = 1L do
                    if compileFailed <> 0L then
                        parsing <- 0L
                    elif bpos < 16L || bpos >= bytecodeLimit then
                        compileFailed <- 1L
                        parsing <- 0L
                    elif fixupTop >= fixupCapacity
                        || groupStartTop >= groupCapacity
                        || groupTypeTop >= groupCapacity
                        || groupCount >= groupCapacity
                        || altStartTop >= altCapacity
                        || fixupBaseIdxTop >= fixupBaseIdxCapacity then
                        compileFailed <- 1L
                        parsing <- 0L
                    elif ppos >= patLen then
                        if groupStartTop <> 0L then compileFailed <- 2L
                        parsing <- 0L
                    elif Str.get patStr ppos = 41L && groupStartTop = 0L then
                        compileFailed <- 2L
                    else
                        atomStart <- bpos
                        let mutable capturesBefore = groupCount
                        let mutable closedLookbehind = false
                        let mutable allowQuantifier = 1L
                        let c = Str.get patStr ppos
                        // In a backward alternative we reverse each completed atom's bytes,
                        // then reverse the entire concatenation here. This reverses atom order
                        // without reversing alternatives, quantifiers or nested assertions.
                        if backwards <> 0L && (c = 124L || c = 41L) then
                            let mutable lo = int64 (load32int (altStartBase + (altStartTop - 1L) * 4L))
                            let mutable hi = bpos - 1L
                            while lo < hi do
                                let tmp = load8i (regexpAddr + lo)
                                store8i (regexpAddr + lo) (load8i (regexpAddr + hi)) |> ignore
                                store8i (regexpAddr + hi) tmp |> ignore
                                lo <- lo + 1L
                                hi <- hi - 1L
                        if c = 46L then  // '.'
                            store8i (regexpAddr + bpos) (4L * 4L) |> ignore  // ANY = inst 4, shifted <<2
                            bpos <- bpos + 1L
                            ppos <- ppos + 1L
                        elif c = 94L then  // '^'
                            store8i (regexpAddr + bpos) (6L * 4L) |> ignore  // START = inst 6
                            bpos <- bpos + 1L
                            ppos <- ppos + 1L
                        elif c = 36L then  // '$'
                            store8i (regexpAddr + bpos) (5L * 4L) |> ignore  // END = inst 5
                            bpos <- bpos + 1L
                            ppos <- ppos + 1L
                        elif c = 124L then  // '|' alternation
                            allowQuantifier <- 0L
                            ppos <- ppos + 1L
                            // Get alternation start (where this alternative's bytecode began)
                            let altStart = int64 (load32i (altStartBase + (altStartTop - 1L) * 4L))
                            let altLen = bpos - altStart
                            // Emit GOTO placeholder after the current alternative (will be patched to end)
                            // First, shift alt bytecode forward 5 bytes to insert SPLIT before it
                            let mutable si = altLen - 1L
                            while si >= 0L do
                                store8i (regexpAddr + altStart + 5L + si) (load8i (regexpAddr + altStart + si)) |> ignore
                                si <- si - 1L
                            bpos <- bpos + 5L
                            store8i (regexpAddr + altStart) (2L * 4L) |> ignore  // SPLIT
                            store16i (regexpAddr + altStart + 1L) 5L |> ignore
                            store16i (regexpAddr + altStart + 3L) (altLen + 8L) |> ignore
                            // Emit GOTO placeholder (patched to end later)
                            let gotoPos = bpos
                            store8i (regexpAddr + bpos) (1L * 4L) |> ignore  // GOTO
                            bpos <- bpos + 3L
                            // Push gotoPos onto fixup stack
                            store32i (fixupBase + fixupTop * 4L) (int32 gotoPos) |> ignore
                            fixupTop <- fixupTop + 1L
                            // Update alternation start to current position (start of second alternative)
                            store32i (altStartBase + (altStartTop - 1L) * 4L) (int32 bpos) |> ignore
                        elif c = 40L then  // '(' group
                            allowQuantifier <- 0L
                            ppos <- ppos + 1L
                            let entry = bpos ||| (backwards <<< 16) ||| (groupCount <<< 17)
                            store32i (groupStartBase + groupStartTop * 4L) (int32 entry) |> ignore
                            groupStartTop <- groupStartTop + 1L
                            let mutable capturing = 1L
                            let mutable groupType = 0L
                            if ppos < patLen && Str.get patStr ppos = 63L then  // '?'
                                ppos <- ppos + 1L
                                capturing <- 0L
                                let prefix = if ppos < patLen then Str.get patStr ppos else 0L
                                let behind =
                                    prefix = 60L && ppos + 1L < patLen
                                    && (Str.get patStr (ppos + 1L) = 61L || Str.get patStr (ppos + 1L) = 33L)
                                if prefix = 58L then  // (?:...)
                                    ppos <- ppos + 1L
                                elif behind || prefix = 61L || prefix = 33L then
                                    // Lookarounds set their own direction, even inside another assertion.
                                    backwards <- if behind then 1L else 0L
                                    ppos <- ppos + backwards
                                    let negative = if Str.get patStr ppos = 33L then 1L else 0L
                                    ppos <- ppos + 1L
                                    groupType <- 0x7F01L
                                    store8i (regexpAddr + bpos) (44L + negative) |> ignore
                                    bpos <- bpos + 3L
                                elif prefix = 60L then
                                    // (?<name>...): names are recovered by JsHeap.regexGroupsQuotation.
                                    while ppos < patLen && Str.get patStr ppos <> 62L do
                                        ppos <- ppos + 1L
                                    ppos <- ppos + 1L
                                    capturing <- 1L
                            if capturing <> 0L then
                                groupCount <- groupCount + 1L
                                groupType <- groupCount
                                // Captures are numbered in source order, but save the end first
                                // when matching backwards. The result always has start <= end.
                                let slot = groupCount * 2L + backwards
                                store8i (regexpAddr + bpos) (3L * 4L) |> ignore
                                store8i (regexpAddr + bpos + 1L) (slot >>> 8) |> ignore
                                store8i (regexpAddr + bpos + 2L) (slot &&& 0xFFL) |> ignore
                                bpos <- bpos + 3L
                            store32i (groupTypeBase + groupTypeTop * 4L) (int32 groupType) |> ignore
                            groupTypeTop <- groupTypeTop + 1L
                            // Push new alternation start for inside the group
                            store32i (altStartBase + altStartTop * 4L) (int32 bpos) |> ignore
                            altStartTop <- altStartTop + 1L
                            // Push fixup base index so we can patch group-local alternation GOTOs
                            store32i (fixupBaseIdxBase + fixupBaseIdxTop * 4L) (int32 fixupTop) |> ignore
                            fixupBaseIdxTop <- fixupBaseIdxTop + 1L
                        elif c = 41L then  // ')' end group
                            ppos <- ppos + 1L
                            altStartTop <- altStartTop - 1L
                            groupTypeTop <- groupTypeTop - 1L
                            groupStartTop <- groupStartTop - 1L
                            let grpNum = int64 (load32int (groupTypeBase + groupTypeTop * 4L))
                            let entry = int64 (load32int (groupStartBase + groupStartTop * 4L))
                            atomStart <- entry &&& 0xFFFFL
                            capturesBefore <- entry >>> 17
                            // All alternatives converge before the closing SAVE / ASSERT_END.
                            fixupBaseIdxTop <- fixupBaseIdxTop - 1L
                            let grpFixupBase = int64 (load32int (fixupBaseIdxBase + fixupBaseIdxTop * 4L))
                            while fixupTop > grpFixupBase do
                                fixupTop <- fixupTop - 1L
                                let gotoAddr = int64 (load32int (fixupBase + fixupTop * 4L))
                                store16i (regexpAddr + gotoAddr + 1L) (bpos - gotoAddr) |> ignore
                            if grpNum = 0x7F01L then
                                closedLookbehind <- backwards <> 0L
                                store8i (regexpAddr + bpos) 48L |> ignore
                                bpos <- bpos + 1L
                                store16i (regexpAddr + atomStart + 1L) (bpos - atomStart) |> ignore
                            elif grpNum > 0L then
                                let slot = grpNum * 2L + 1L - backwards
                                store8i (regexpAddr + bpos) (3L * 4L) |> ignore
                                store8i (regexpAddr + bpos + 1L) (slot >>> 8) |> ignore
                                store8i (regexpAddr + bpos + 2L) (slot &&& 0xFFL) |> ignore
                                bpos <- bpos + 3L
                            backwards <- (entry >>> 16) &&& 1L
                        elif c = 91L then  // '[' character class
                            ppos <- ppos + 1L
                            let mutable inverted = 0L
                            if ppos < patLen && Str.get patStr ppos = 94L then  // '^'
                                inverted <- 1L
                                ppos <- ppos + 1L
                            // Collect 16-bit ranges as [loHi, loLo, hiHi, hiLo] pairs
                            let rangeBase = bpos + 3L  // after opcode + count u16
                            let mutable rangeCount = 0L
                            let mutable classOpen = 1L
                            while classOpen = 1L && ppos < patLen && rangeBase + rangeCount * 4L + 28L < bytecodeLimit do
                                let cc = Str.get patStr ppos
                                if cc = 93L then  // ']'
                                    classOpen <- 0L
                                    ppos <- ppos + 1L
                                else
                                    // Parse one atom inline (no nested functions allowed in QuoteLang)
                                    let mutable atomVal = -2L  // sentinel: -2=not set, -1=multi-range already emitted
                                    if cc = 92L && ppos + 1L < patLen then  // '\' escape
                                        ppos <- ppos + 1L
                                        let ec = Str.get patStr ppos
                                        if ec = 120L && ppos + 2L < patLen then  // \xNN
                                            let c1 = Str.get patStr (ppos + 1L)
                                            let c2 = Str.get patStr (ppos + 2L)
                                            let mutable h1 = -1L
                                            if c1 >= 48L && c1 <= 57L then h1 <- c1 - 48L
                                            elif c1 >= 65L && c1 <= 70L then h1 <- c1 - 55L
                                            elif c1 >= 97L && c1 <= 102L then h1 <- c1 - 87L
                                            let mutable h2 = -1L
                                            if c2 >= 48L && c2 <= 57L then h2 <- c2 - 48L
                                            elif c2 >= 65L && c2 <= 70L then h2 <- c2 - 55L
                                            elif c2 >= 97L && c2 <= 102L then h2 <- c2 - 87L
                                            if h1 >= 0L && h2 >= 0L then
                                                ppos <- ppos + 3L
                                                atomVal <- h1 * 16L + h2
                                            else
                                                ppos <- ppos + 1L
                                                atomVal <- ec
                                        elif ec = 117L && ppos + 4L < patLen then  // \uNNNN
                                            let c1 = Str.get patStr (ppos + 1L)
                                            let c2 = Str.get patStr (ppos + 2L)
                                            let c3 = Str.get patStr (ppos + 3L)
                                            let c4 = Str.get patStr (ppos + 4L)
                                            let mutable h1 = -1L
                                            if c1 >= 48L && c1 <= 57L then h1 <- c1 - 48L
                                            elif c1 >= 65L && c1 <= 70L then h1 <- c1 - 55L
                                            elif c1 >= 97L && c1 <= 102L then h1 <- c1 - 87L
                                            let mutable h2 = -1L
                                            if c2 >= 48L && c2 <= 57L then h2 <- c2 - 48L
                                            elif c2 >= 65L && c2 <= 70L then h2 <- c2 - 55L
                                            elif c2 >= 97L && c2 <= 102L then h2 <- c2 - 87L
                                            let mutable h3 = -1L
                                            if c3 >= 48L && c3 <= 57L then h3 <- c3 - 48L
                                            elif c3 >= 65L && c3 <= 70L then h3 <- c3 - 55L
                                            elif c3 >= 97L && c3 <= 102L then h3 <- c3 - 87L
                                            let mutable h4 = -1L
                                            if c4 >= 48L && c4 <= 57L then h4 <- c4 - 48L
                                            elif c4 >= 65L && c4 <= 70L then h4 <- c4 - 55L
                                            elif c4 >= 97L && c4 <= 102L then h4 <- c4 - 87L
                                            if h1 >= 0L && h2 >= 0L && h3 >= 0L && h4 >= 0L then
                                                ppos <- ppos + 5L
                                                atomVal <- h1 * 4096L + h2 * 256L + h3 * 16L + h4
                                            else
                                                ppos <- ppos + 1L
                                                atomVal <- ec
                                        elif (flagBits &&& 96L) = 0L && ec >= 48L && ec <= 55L then  // Annex B octal escape \0..\377
                                            let mutable octVal = ec - 48L
                                            ppos <- ppos + 1L
                                            if ppos < patLen then
                                                let d2 = Str.get patStr ppos
                                                if d2 >= 48L && d2 <= 55L then
                                                    octVal <- octVal * 8L + (d2 - 48L)
                                                    ppos <- ppos + 1L
                                                    if ec <= 51L && ppos < patLen then
                                                        let d3 = Str.get patStr ppos
                                                        if d3 >= 48L && d3 <= 55L then
                                                            octVal <- octVal * 8L + (d3 - 48L)
                                                            ppos <- ppos + 1L
                                            atomVal <- octVal
                                        elif ec = 48L then ppos <- ppos + 1L; atomVal <- 0L    // \0
                                        elif ec = 99L && ppos + 1L < patLen then  // \cX control escape
                                            let ccCtrl = Str.get patStr (ppos + 1L)
                                            if (ccCtrl >= 65L && ccCtrl <= 90L) || (ccCtrl >= 97L && ccCtrl <= 122L) then
                                                ppos <- ppos + 2L
                                                atomVal <- ccCtrl &&& 31L
                                            else
                                                ppos <- ppos + 1L
                                                atomVal <- ec
                                        elif ec = 98L then ppos <- ppos + 1L; atomVal <- 8L    // \b
                                        elif ec = 102L then ppos <- ppos + 1L; atomVal <- 12L  // \f
                                        elif ec = 110L then ppos <- ppos + 1L; atomVal <- 10L  // \n
                                        elif ec = 114L then ppos <- ppos + 1L; atomVal <- 13L  // \r
                                        elif ec = 116L then ppos <- ppos + 1L; atomVal <- 9L   // \t
                                        elif ec = 118L then ppos <- ppos + 1L; atomVal <- 11L  // \v
                                        elif ec = 100L then  // \d → emit [0-9] directly
                                            ppos <- ppos + 1L
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 1L) 48L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 2L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 3L) 57L |> ignore
                                            rangeCount <- rangeCount + 1L
                                            atomVal <- -1L
                                        elif ec = 68L then  // \D → non-digit = [0-47],[58-65535]
                                            ppos <- ppos + 1L
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 1L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 2L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 3L) 47L |> ignore
                                            rangeCount <- rangeCount + 1L
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 1L) 58L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 2L) 255L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 3L) 255L |> ignore
                                            rangeCount <- rangeCount + 1L
                                            atomVal <- -1L
                                        elif ec = 119L then  // \w → emit 4 ranges
                                            ppos <- ppos + 1L
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 1L) 48L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 2L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 3L) 57L |> ignore
                                            rangeCount <- rangeCount + 1L
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 1L) 65L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 2L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 3L) 90L |> ignore
                                            rangeCount <- rangeCount + 1L
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 1L) 97L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 2L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 3L) 122L |> ignore
                                            rangeCount <- rangeCount + 1L
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 1L) 95L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 2L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 3L) 95L |> ignore
                                            rangeCount <- rangeCount + 1L
                                            atomVal <- -1L
                                        elif ec = 87L then  // \W → non-word = [0-47],[58-64],[91-94],[96],[123-65535]
                                            ppos <- ppos + 1L
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 1L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 2L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 3L) 47L |> ignore
                                            rangeCount <- rangeCount + 1L
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 1L) 58L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 2L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 3L) 64L |> ignore
                                            rangeCount <- rangeCount + 1L
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 1L) 91L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 2L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 3L) 94L |> ignore
                                            rangeCount <- rangeCount + 1L
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 1L) 96L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 2L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 3L) 96L |> ignore
                                            rangeCount <- rangeCount + 1L
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 1L) 123L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 2L) 255L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 3L) 255L |> ignore
                                            rangeCount <- rangeCount + 1L
                                            atomVal <- -1L
                                        elif ec = 115L then  // \s → emit space/tab/nl/cr
                                            ppos <- ppos + 1L
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 1L) 9L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 2L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 3L) 13L |> ignore
                                            rangeCount <- rangeCount + 1L
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 1L) 32L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 2L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 3L) 32L |> ignore
                                            rangeCount <- rangeCount + 1L
                                            atomVal <- -1L
                                        elif ec = 83L then  // \S → non-whitespace = [0-8],[14-31],[33-65535]
                                            ppos <- ppos + 1L
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 1L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 2L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 3L) 8L |> ignore
                                            rangeCount <- rangeCount + 1L
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 1L) 14L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 2L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 3L) 31L |> ignore
                                            rangeCount <- rangeCount + 1L
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L) 0L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 1L) 33L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 2L) 255L |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 3L) 255L |> ignore
                                            rangeCount <- rangeCount + 1L
                                            atomVal <- -1L
                                        elif (ec = 112L || ec = 80L) && ppos + 1L < patLen && Str.get patStr (ppos + 1L) = 123L then
                                            // \p{Name} or \P{Name} inside character class: 2-slot BRACKET16 sentinel
                                            let invertProp = if ec = 80L then 1L else 0L
                                            ppos <- ppos + 2L  // skip 'p'/'P' and '{'
                                            let nameStart = ppos
                                            while ppos < patLen && Str.get patStr ppos <> 125L do
                                                ppos <- ppos + 1L
                                            let nameLen = ppos - nameStart
                                            if ppos < patLen then ppos <- ppos + 1L  // skip '}'
                                            let nc0 = if nameLen >= 1L then Str.get patStr nameStart else 0L
                                            let nc1 = if nameLen >= 2L then Str.get patStr (nameStart + 1L) else 0L
                                            let nc2 = if nameLen >= 3L then Str.get patStr (nameStart + 2L) else 0L
                                            let spec = (%ucdPropSpecQ) nameLen nc0 nc1 nc2
                                            if spec >= 0L then
                                                let propType = spec >>> 32
                                                let propParam = spec &&& 0xFFFFL
                                                store8i (regexpAddr + rangeBase + rangeCount * 4L) 255L |> ignore
                                                store8i (regexpAddr + rangeBase + rangeCount * 4L + 1L) 255L |> ignore
                                                store8i (regexpAddr + rangeBase + rangeCount * 4L + 2L) 0L |> ignore
                                                store8i (regexpAddr + rangeBase + rangeCount * 4L + 3L) ((invertProp <<< 1) ||| propType) |> ignore
                                                rangeCount <- rangeCount + 1L
                                                store8i (regexpAddr + rangeBase + rangeCount * 4L) 0L |> ignore
                                                store8i (regexpAddr + rangeBase + rangeCount * 4L + 1L) 0L |> ignore
                                                store8i (regexpAddr + rangeBase + rangeCount * 4L + 2L) (propParam &&& 0xFFL) |> ignore
                                                store8i (regexpAddr + rangeBase + rangeCount * 4L + 3L) ((propParam >>> 8) &&& 0xFFL) |> ignore
                                                rangeCount <- rangeCount + 1L
                                            atomVal <- -1L
                                        else ppos <- ppos + 1L; atomVal <- ec  // literal escape
                                    else
                                        ppos <- ppos + 1L
                                        atomVal <- cc
                                    if atomVal >= 0L then
                                        // Check for range: atom-atom
                                        if ppos < patLen && Str.get patStr ppos = 45L && ppos + 1L < patLen && Str.get patStr (ppos + 1L) <> 93L then
                                            ppos <- ppos + 1L  // skip '-'
                                            // Parse second atom inline
                                            let mutable hiVal = atomVal  // default if parse fails
                                            let cc2 = Str.get patStr ppos
                                            if cc2 = 92L && ppos + 1L < patLen then
                                                ppos <- ppos + 1L
                                                let ec2 = Str.get patStr ppos
                                                if ec2 = 120L && ppos + 2L < patLen then  // \xNN
                                                    let c1 = Str.get patStr (ppos + 1L)
                                                    let c2 = Str.get patStr (ppos + 2L)
                                                    let mutable h1 = -1L
                                                    if c1 >= 48L && c1 <= 57L then h1 <- c1 - 48L
                                                    elif c1 >= 65L && c1 <= 70L then h1 <- c1 - 55L
                                                    elif c1 >= 97L && c1 <= 102L then h1 <- c1 - 87L
                                                    let mutable h2 = -1L
                                                    if c2 >= 48L && c2 <= 57L then h2 <- c2 - 48L
                                                    elif c2 >= 65L && c2 <= 70L then h2 <- c2 - 55L
                                                    elif c2 >= 97L && c2 <= 102L then h2 <- c2 - 87L
                                                    if h1 >= 0L && h2 >= 0L then
                                                        ppos <- ppos + 3L
                                                        hiVal <- h1 * 16L + h2
                                                    else
                                                        ppos <- ppos + 1L
                                                        hiVal <- ec2
                                                elif ec2 = 117L && ppos + 4L < patLen then  // \uNNNN
                                                    let c1 = Str.get patStr (ppos + 1L)
                                                    let c2 = Str.get patStr (ppos + 2L)
                                                    let c3 = Str.get patStr (ppos + 3L)
                                                    let c4 = Str.get patStr (ppos + 4L)
                                                    let mutable h1 = -1L
                                                    if c1 >= 48L && c1 <= 57L then h1 <- c1 - 48L
                                                    elif c1 >= 65L && c1 <= 70L then h1 <- c1 - 55L
                                                    elif c1 >= 97L && c1 <= 102L then h1 <- c1 - 87L
                                                    let mutable h2 = -1L
                                                    if c2 >= 48L && c2 <= 57L then h2 <- c2 - 48L
                                                    elif c2 >= 65L && c2 <= 70L then h2 <- c2 - 55L
                                                    elif c2 >= 97L && c2 <= 102L then h2 <- c2 - 87L
                                                    let mutable h3 = -1L
                                                    if c3 >= 48L && c3 <= 57L then h3 <- c3 - 48L
                                                    elif c3 >= 65L && c3 <= 70L then h3 <- c3 - 55L
                                                    elif c3 >= 97L && c3 <= 102L then h3 <- c3 - 87L
                                                    let mutable h4 = -1L
                                                    if c4 >= 48L && c4 <= 57L then h4 <- c4 - 48L
                                                    elif c4 >= 65L && c4 <= 70L then h4 <- c4 - 55L
                                                    elif c4 >= 97L && c4 <= 102L then h4 <- c4 - 87L
                                                    if h1 >= 0L && h2 >= 0L && h3 >= 0L && h4 >= 0L then
                                                        ppos <- ppos + 5L
                                                        hiVal <- h1 * 4096L + h2 * 256L + h3 * 16L + h4
                                                    else
                                                        ppos <- ppos + 1L
                                                        hiVal <- ec2
                                                elif (flagBits &&& 96L) = 0L && ec2 >= 48L && ec2 <= 55L then
                                                    let mutable octVal = ec2 - 48L
                                                    ppos <- ppos + 1L
                                                    if ppos < patLen then
                                                        let d2 = Str.get patStr ppos
                                                        if d2 >= 48L && d2 <= 55L then
                                                            octVal <- octVal * 8L + (d2 - 48L)
                                                            ppos <- ppos + 1L
                                                            if ec2 <= 51L && ppos < patLen then
                                                                let d3 = Str.get patStr ppos
                                                                if d3 >= 48L && d3 <= 55L then
                                                                    octVal <- octVal * 8L + (d3 - 48L)
                                                                    ppos <- ppos + 1L
                                                    hiVal <- octVal
                                                elif ec2 = 48L then ppos <- ppos + 1L; hiVal <- 0L
                                                elif ec2 = 99L && ppos + 1L < patLen then
                                                    let ccCtrl = Str.get patStr (ppos + 1L)
                                                    if (ccCtrl >= 65L && ccCtrl <= 90L) || (ccCtrl >= 97L && ccCtrl <= 122L) then
                                                        ppos <- ppos + 2L
                                                        hiVal <- ccCtrl &&& 31L
                                                    else
                                                        ppos <- ppos + 1L
                                                        hiVal <- ec2
                                                elif ec2 = 98L then ppos <- ppos + 1L; hiVal <- 8L
                                                elif ec2 = 102L then ppos <- ppos + 1L; hiVal <- 12L
                                                elif ec2 = 110L then ppos <- ppos + 1L; hiVal <- 10L
                                                elif ec2 = 114L then ppos <- ppos + 1L; hiVal <- 13L
                                                elif ec2 = 116L then ppos <- ppos + 1L; hiVal <- 9L
                                                elif ec2 = 118L then ppos <- ppos + 1L; hiVal <- 11L
                                                else ppos <- ppos + 1L; hiVal <- ec2
                                            else
                                                ppos <- ppos + 1L
                                                hiVal <- cc2
                                            if atomVal <= hiVal then
                                                store8i (regexpAddr + rangeBase + rangeCount * 4L) (atomVal >>> 8) |> ignore
                                                store8i (regexpAddr + rangeBase + rangeCount * 4L + 1L) (atomVal &&& 0xFFL) |> ignore
                                                store8i (regexpAddr + rangeBase + rangeCount * 4L + 2L) (hiVal >>> 8) |> ignore
                                                store8i (regexpAddr + rangeBase + rangeCount * 4L + 3L) (hiVal &&& 0xFFL) |> ignore
                                                rangeCount <- rangeCount + 1L
                                        else
                                            // Single char
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L) (atomVal >>> 8) |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 1L) (atomVal &&& 0xFFL) |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 2L) (atomVal >>> 8) |> ignore
                                            store8i (regexpAddr + rangeBase + rangeCount * 4L + 3L) (atomVal &&& 0xFFL) |> ignore
                                            rangeCount <- rangeCount + 1L
                            if classOpen = 1L && rangeBase + rangeCount * 4L + 28L >= bytecodeLimit then
                                compileFailed <- 1L
                            // Write BRACKET16 header
                            store8i (regexpAddr + bpos) (17L * 4L + inverted) |> ignore  // BRACKET16 + invert flag
                            store8i (regexpAddr + bpos + 1L) (rangeCount >>> 8) |> ignore
                            store8i (regexpAddr + bpos + 2L) (rangeCount &&& 0xFFL) |> ignore
                            bpos <- rangeBase + rangeCount * 4L
                        elif c = 92L then  // '\' escape
                            ppos <- ppos + 1L
                            if ppos < patLen then
                                let ec = Str.get patStr ppos
                                if ec = 100L then  // \d → BRACKET [0-9]
                                    store8i (regexpAddr + bpos) (8L * 4L) |> ignore  // BRACKET
                                    store8i (regexpAddr + bpos + 1L) 0L |> ignore    // count hi
                                    store8i (regexpAddr + bpos + 2L) 1L |> ignore    // count = 1
                                    store8i (regexpAddr + bpos + 3L) 48L |> ignore   // '0'
                                    store8i (regexpAddr + bpos + 4L) 57L |> ignore   // '9'
                                    bpos <- bpos + 5L
                                    ppos <- ppos + 1L
                                elif ec = 68L then  // \D → BRACKET inverted [0-9]
                                    store8i (regexpAddr + bpos) (8L * 4L + 1L) |> ignore  // BRACKET + invert
                                    store8i (regexpAddr + bpos + 1L) 0L |> ignore
                                    store8i (regexpAddr + bpos + 2L) 1L |> ignore
                                    store8i (regexpAddr + bpos + 3L) 48L |> ignore
                                    store8i (regexpAddr + bpos + 4L) 57L |> ignore
                                    bpos <- bpos + 5L
                                    ppos <- ppos + 1L
                                elif ec = 119L then  // \w → BRACKET [0-9A-Za-z_]
                                    store8i (regexpAddr + bpos) (8L * 4L) |> ignore
                                    store8i (regexpAddr + bpos + 1L) 0L |> ignore
                                    store8i (regexpAddr + bpos + 2L) 4L |> ignore    // 4 ranges
                                    store8i (regexpAddr + bpos + 3L) 48L |> ignore   // 0-9
                                    store8i (regexpAddr + bpos + 4L) 57L |> ignore
                                    store8i (regexpAddr + bpos + 5L) 65L |> ignore   // A-Z
                                    store8i (regexpAddr + bpos + 6L) 90L |> ignore
                                    store8i (regexpAddr + bpos + 7L) 97L |> ignore   // a-z
                                    store8i (regexpAddr + bpos + 8L) 122L |> ignore
                                    store8i (regexpAddr + bpos + 9L) 95L |> ignore   // _
                                    store8i (regexpAddr + bpos + 10L) 95L |> ignore
                                    bpos <- bpos + 11L
                                    ppos <- ppos + 1L
                                elif ec = 87L then  // \W → inverted \w
                                    store8i (regexpAddr + bpos) (8L * 4L + 1L) |> ignore
                                    store8i (regexpAddr + bpos + 1L) 0L |> ignore
                                    store8i (regexpAddr + bpos + 2L) 4L |> ignore
                                    store8i (regexpAddr + bpos + 3L) 48L |> ignore
                                    store8i (regexpAddr + bpos + 4L) 57L |> ignore
                                    store8i (regexpAddr + bpos + 5L) 65L |> ignore
                                    store8i (regexpAddr + bpos + 6L) 90L |> ignore
                                    store8i (regexpAddr + bpos + 7L) 97L |> ignore
                                    store8i (regexpAddr + bpos + 8L) 122L |> ignore
                                    store8i (regexpAddr + bpos + 9L) 95L |> ignore
                                    store8i (regexpAddr + bpos + 10L) 95L |> ignore
                                    bpos <- bpos + 11L
                                    ppos <- ppos + 1L
                                elif ec = 115L then  // \s → BRACKET [space/tab/nl/cr]
                                    store8i (regexpAddr + bpos) (8L * 4L) |> ignore
                                    store8i (regexpAddr + bpos + 1L) 0L |> ignore
                                    store8i (regexpAddr + bpos + 2L) 4L |> ignore
                                    store8i (regexpAddr + bpos + 3L) 32L |> ignore   // space
                                    store8i (regexpAddr + bpos + 4L) 32L |> ignore
                                    store8i (regexpAddr + bpos + 5L) 9L |> ignore    // tab
                                    store8i (regexpAddr + bpos + 6L) 9L |> ignore
                                    store8i (regexpAddr + bpos + 7L) 10L |> ignore   // \n
                                    store8i (regexpAddr + bpos + 8L) 10L |> ignore
                                    store8i (regexpAddr + bpos + 9L) 13L |> ignore   // \r
                                    store8i (regexpAddr + bpos + 10L) 13L |> ignore
                                    bpos <- bpos + 11L
                                    ppos <- ppos + 1L
                                elif ec = 83L then  // \S → inverted \s
                                    store8i (regexpAddr + bpos) (8L * 4L + 1L) |> ignore
                                    store8i (regexpAddr + bpos + 1L) 0L |> ignore
                                    store8i (regexpAddr + bpos + 2L) 4L |> ignore
                                    store8i (regexpAddr + bpos + 3L) 32L |> ignore
                                    store8i (regexpAddr + bpos + 4L) 32L |> ignore
                                    store8i (regexpAddr + bpos + 5L) 9L |> ignore
                                    store8i (regexpAddr + bpos + 6L) 9L |> ignore
                                    store8i (regexpAddr + bpos + 7L) 10L |> ignore
                                    store8i (regexpAddr + bpos + 8L) 10L |> ignore
                                    store8i (regexpAddr + bpos + 9L) 13L |> ignore
                                    store8i (regexpAddr + bpos + 10L) 13L |> ignore
                                    bpos <- bpos + 11L
                                    ppos <- ppos + 1L
                                elif ec = 98L then  // \b word boundary
                                    store8i (regexpAddr + bpos) (10L * 4L) |> ignore  // WBOUND
                                    bpos <- bpos + 1L
                                    ppos <- ppos + 1L
                                elif ec = 66L then  // \B non-word boundary
                                    store8i (regexpAddr + bpos) (10L * 4L + 1L) |> ignore  // WBOUND inverted
                                    bpos <- bpos + 1L
                                    ppos <- ppos + 1L
                                elif ec = 107L && ppos + 1L < patLen && Str.get patStr (ppos + 1L) = 60L then  // \k<name>
                                    // The number of the group named so: count the capturing groups of the
                                    // pattern up to the "(?<name>" with this name (0, no match, if none).
                                    let nameStart = ppos + 2L
                                    let mutable nameEnd = nameStart
                                    while nameEnd < patLen && Str.get patStr nameEnd <> 62L do
                                        nameEnd <- nameEnd + 1L
                                    let nameLen = nameEnd - nameStart
                                    let mutable grp = 0L
                                    let mutable count = 0L
                                    let mutable hasNamed = false
                                    let mutable si = 0L
                                    let mutable inCls = false
                                    while grp = 0L && si < patLen do
                                        let sc = Str.get patStr si
                                        if sc = 92L then si <- si + 2L
                                        elif inCls then
                                            if sc = 93L then inCls <- false
                                            si <- si + 1L
                                        elif sc = 91L then
                                            inCls <- true
                                            si <- si + 1L
                                        elif sc = 40L then
                                            if si + 1L < patLen && Str.get patStr (si + 1L) = 63L then
                                                if si + 3L < patLen && Str.get patStr (si + 2L) = 60L
                                                   && Str.get patStr (si + 3L) <> 61L && Str.get patStr (si + 3L) <> 33L then
                                                    count <- count + 1L
                                                    hasNamed <- true
                                                    let mutable same = si + 3L + nameLen < patLen && Str.get patStr (si + 3L + nameLen) = 62L
                                                    let mutable k = 0L
                                                    while same && k < nameLen do
                                                        if Str.get patStr (si + 3L + k) <> Str.get patStr (nameStart + k) then same <- false
                                                        k <- k + 1L
                                                    if same then grp <- count
                                                si <- si + 2L
                                            else
                                                count <- count + 1L
                                                si <- si + 1L
                                        else si <- si + 1L
                                    if hasNamed then
                                        store8i (regexpAddr + bpos) (9L * 4L) |> ignore  // BACKREF
                                        store8i (regexpAddr + bpos + 1L) (grp >>> 8) |> ignore
                                        store8i (regexpAddr + bpos + 2L) (grp &&& 0xFFL) |> ignore
                                        bpos <- bpos + 3L
                                        ppos <- nameEnd + 1L
                                    else
                                        // In legacy mode \k is an identity escape without named
                                        // groups. A lookbehind's (?< does not introduce a name.
                                        store8i (regexpAddr + bpos) 0L |> ignore
                                        store8i (regexpAddr + bpos + 1L) ec |> ignore
                                        bpos <- bpos + 2L
                                        ppos <- ppos + 1L
                                elif ec >= 49L && ec <= 57L then  // \1-\9 backreference
                                    let grp = ec - 48L
                                    store8i (regexpAddr + bpos) (9L * 4L) |> ignore  // BACKREF
                                    store8i (regexpAddr + bpos + 1L) (grp >>> 8) |> ignore
                                    store8i (regexpAddr + bpos + 2L) (grp &&& 0xFFL) |> ignore
                                    bpos <- bpos + 3L
                                    ppos <- ppos + 1L
                                elif ec = 120L && ppos + 2L < patLen then  // \xNN hex escape
                                    let c1 = Str.get patStr (ppos + 1L)
                                    let c2 = Str.get patStr (ppos + 2L)
                                    let mutable h1 = 0L
                                    if c1 >= 48L && c1 <= 57L then h1 <- c1 - 48L
                                    elif c1 >= 65L && c1 <= 70L then h1 <- c1 - 55L
                                    elif c1 >= 97L && c1 <= 102L then h1 <- c1 - 87L
                                    let mutable h2 = 0L
                                    if c2 >= 48L && c2 <= 57L then h2 <- c2 - 48L
                                    elif c2 >= 65L && c2 <= 70L then h2 <- c2 - 55L
                                    elif c2 >= 97L && c2 <= 102L then h2 <- c2 - 87L
                                    let hexCp = h1 * 16L + h2
                                    store8i (regexpAddr + bpos) (0L * 4L) |> ignore  // CHR
                                    let hexW = Utf8.encode (regexpAddr + bpos + 1L) 0L hexCp
                                    bpos <- bpos + 1L + hexW
                                    ppos <- ppos + 3L
                                elif ec = 117L && ppos + 4L < patLen then  // \uNNNN unicode escape
                                    let c1 = Str.get patStr (ppos + 1L)
                                    let c2 = Str.get patStr (ppos + 2L)
                                    let c3 = Str.get patStr (ppos + 3L)
                                    let c4 = Str.get patStr (ppos + 4L)
                                    let mutable h1 = 0L
                                    if c1 >= 48L && c1 <= 57L then h1 <- c1 - 48L
                                    elif c1 >= 65L && c1 <= 70L then h1 <- c1 - 55L
                                    elif c1 >= 97L && c1 <= 102L then h1 <- c1 - 87L
                                    let mutable h2 = 0L
                                    if c2 >= 48L && c2 <= 57L then h2 <- c2 - 48L
                                    elif c2 >= 65L && c2 <= 70L then h2 <- c2 - 55L
                                    elif c2 >= 97L && c2 <= 102L then h2 <- c2 - 87L
                                    let mutable h3 = 0L
                                    if c3 >= 48L && c3 <= 57L then h3 <- c3 - 48L
                                    elif c3 >= 65L && c3 <= 70L then h3 <- c3 - 55L
                                    elif c3 >= 97L && c3 <= 102L then h3 <- c3 - 87L
                                    let mutable h4 = 0L
                                    if c4 >= 48L && c4 <= 57L then h4 <- c4 - 48L
                                    elif c4 >= 65L && c4 <= 70L then h4 <- c4 - 55L
                                    elif c4 >= 97L && c4 <= 102L then h4 <- c4 - 87L
                                    let uniCp = h1 * 4096L + h2 * 256L + h3 * 16L + h4
                                    store8i (regexpAddr + bpos) (0L * 4L) |> ignore  // CHR
                                    let uniW = Utf8.encode (regexpAddr + bpos + 1L) 0L uniCp
                                    bpos <- bpos + 1L + uniW
                                    ppos <- ppos + 5L
                                elif (ec = 112L || ec = 80L) && ppos + 1L < patLen && Str.get patStr (ppos + 1L) = 123L then
                                    // \p{Name} or \P{Name} — Unicode property escape
                                    // ec=112 is 'p' (positive), ec=80 is 'P' (negated)
                                    let invertProp = if ec = 80L then 1L else 0L
                                    ppos <- ppos + 2L  // skip 'p' and '{'
                                    // Read property name until '}'
                                    let nameStart = ppos
                                    while ppos < patLen && Str.get patStr ppos <> 125L do  // '}'
                                        ppos <- ppos + 1L
                                    let nameLen = ppos - nameStart
                                    if ppos < patLen then ppos <- ppos + 1L  // skip '}'
                                    let nc0 = if nameLen >= 1L then Str.get patStr nameStart else 0L
                                    let nc1 = if nameLen >= 2L then Str.get patStr (nameStart + 1L) else 0L
                                    let nc2 = if nameLen >= 3L then Str.get patStr (nameStart + 2L) else 0L
                                    let spec = (%ucdPropSpecQ) nameLen nc0 nc1 nc2
                                    // Emit UCD_PROP opcode if we matched
                                    if spec >= 0L then
                                        let propType = spec >>> 32
                                        let propParam = spec &&& 0xFFFFL
                                        store8i (regexpAddr + bpos) (13L * 4L + invertProp) |> ignore
                                        store8i (regexpAddr + bpos + 1L) propType |> ignore
                                        store8i (regexpAddr + bpos + 2L) (propParam &&& 0xFFL) |> ignore
                                        store8i (regexpAddr + bpos + 3L) ((propParam >>> 8) &&& 0xFFL) |> ignore
                                        bpos <- bpos + 4L
                                    // else: unknown property, emit nothing (pattern silently ignored)
                                else
                                    // Escaped literal: \n, \r, \t, \\, \/, \.
                                    let mutable litChar = ec
                                    if ec = 110L then litChar <- 10L   // \n
                                    elif ec = 114L then litChar <- 13L // \r
                                    elif ec = 116L then litChar <- 9L  // \t
                                    // else: literal char (\\, \/, \., etc.)
                                    store8i (regexpAddr + bpos) (0L * 4L) |> ignore  // CHR
                                    let litW = Utf8.encode (regexpAddr + bpos + 1L) 0L litChar
                                    bpos <- bpos + 1L + litW
                                    ppos <- ppos + 1L
                        else  // literal character
                            store8i (regexpAddr + bpos) (0L * 4L) |> ignore  // CHR
                            let cu = Str.get patStr ppos
                            let cuW = Utf8.encode (regexpAddr + bpos + 1L) 0L cu
                            bpos <- bpos + 1L + cuW
                            ppos <- ppos + 1L

                        if backwards <> 0L && allowQuantifier <> 0L && c <> 41L && bpos > atomStart then
                            let op = load8i (regexpAddr + atomStart)
                            store8i (regexpAddr + atomStart) (op ||| 2L) |> ignore

                        // Quantifiers wrap an atom before the concatenation changes order.
                        if allowQuantifier = 1L && ppos < patLen then
                            let q = Str.get patStr ppos
                            let mutable minCount = 0L
                            let mutable maxCount = 0L
                            let mutable unbounded = 0L
                            let mutable quantifier = 0L
                            if q = 42L || q = 43L || q = 63L then  // * + ?
                                ppos <- ppos + 1L
                                quantifier <- 1L
                                if q = 43L then minCount <- 1L
                                if q = 63L then maxCount <- 1L else unbounded <- 1L
                            elif q = 123L && ppos + 1L < patLen && Str.get patStr (ppos + 1L) >= 48L && Str.get patStr (ppos + 1L) <= 57L then
                                let mutable pos = ppos + 1L
                                while pos < patLen && Str.get patStr pos >= 48L && Str.get patStr pos <= 57L do
                                    if minCount < bytecodeLimit then minCount <- minCount * 10L + Str.get patStr pos - 48L
                                    pos <- pos + 1L
                                maxCount <- minCount
                                if pos < patLen && Str.get patStr pos = 44L then
                                    pos <- pos + 1L
                                    maxCount <- 0L
                                    unbounded <- 1L
                                    while pos < patLen && Str.get patStr pos >= 48L && Str.get patStr pos <= 57L do
                                        unbounded <- 0L
                                        if maxCount < bytecodeLimit then maxCount <- maxCount * 10L + Str.get patStr pos - 48L
                                        pos <- pos + 1L
                                if pos < patLen && Str.get patStr pos = 125L then
                                    ppos <- pos + 1L
                                    quantifier <- 1L
                            if quantifier <> 0L && closedLookbehind then
                                compileFailed <- 2L
                            elif quantifier <> 0L && bpos = atomStart then
                                // An empty non-capturing group has no bytecode to repeat.
                                if ppos < patLen && Str.get patStr ppos = 63L then ppos <- ppos + 1L
                            elif quantifier <> 0L then
                                let lazyRepeat = ppos < patLen && Str.get patStr ppos = 63L
                                if lazyRepeat then ppos <- ppos + 1L
                                let atomLen = bpos - atomStart
                                let clear = groupCount > capturesBefore && (unbounded <> 0L || maxCount > 1L)
                                let clearLen = if clear then 5L else 0L
                                let bodyLen = atomLen + clearLen
                                // A group or backreference may consume nothing. Only optional
                                // iterations must make progress; a required one may be empty.
                                let guard = c = 41L || load8i (regexpAddr + atomStart) / 4L = 9L
                                let guardLen = if guard then 1L else 0L
                                let compactLoop = unbounded <> 0L && minCount > 0L && not guard
                                let optional = if compactLoop then 0L elif unbounded <> 0L then 1L else maxCount - minCount
                                // Share the final required body with an unbounded loop. Jump
                                // directly into it on first entry, bypassing the exit choice.
                                let shared = unbounded <> 0L && minCount > 0L && guard
                                let required = if shared then minCount - 1L else minCount
                                let entryLen = if shared then 4L else 0L
                                let loopLen = if compactLoop then 5L elif unbounded <> 0L then 3L else 0L
                                let endPos = atomStart + required * bodyLen + entryLen
                                             + optional * (5L + bodyLen + guardLen * 2L) + loopLen
                                if optional < 0L || endPos >= bytecodeLimit then
                                    compileFailed <- 1L
                                elif endPos = atomStart then
                                    bpos <- atomStart
                                else
                                    // Make room for the first copy's prefix, then use that
                                    // copy as the template for any further iterations.
                                    let prefixLen = if required > 0L then 0L else entryLen + 5L + guardLen
                                    let template = atomStart + prefixLen + clearLen
                                    if template <> atomStart then
                                        let mutable j = atomLen
                                        while j > 0L do
                                            j <- j - 1L
                                            store8i (regexpAddr + template + j) (load8i (regexpAddr + atomStart + j)) |> ignore
                                    bpos <- atomStart
                                    let mutable i = 0L
                                    while i < required + optional do
                                        if i >= required then
                                            if shared then
                                                store8i (regexpAddr + bpos) 61L |> ignore  // required BEGIN_ITERATION
                                                store8i (regexpAddr + bpos + 1L) 4L |> ignore
                                                store16i (regexpAddr + bpos + 2L) 9L |> ignore
                                                bpos <- bpos + 4L
                                            // Skipping this copy skips the remaining optional
                                            // copies too, rather than retrying the same lengths.
                                            store8i (regexpAddr + bpos) 8L |> ignore
                                            store16i (regexpAddr + bpos + 1L) (if lazyRepeat then endPos - bpos else 5L) |> ignore
                                            store16i (regexpAddr + bpos + 3L) (if lazyRepeat then 5L else endPos - bpos) |> ignore
                                            bpos <- bpos + 5L
                                            if guard then
                                                store8i (regexpAddr + bpos) 60L |> ignore  // optional BEGIN_ITERATION
                                                bpos <- bpos + 1L
                                        if clear then
                                            store8i (regexpAddr + bpos) 56L |> ignore
                                            store16i (regexpAddr + bpos + 1L) (capturesBefore + 1L) |> ignore
                                            store16i (regexpAddr + bpos + 3L) (groupCount - capturesBefore) |> ignore
                                            bpos <- bpos + 5L
                                        if i <> 0L then
                                            let mutable j = 0L
                                            while j < atomLen do
                                                store8i (regexpAddr + bpos + j) (load8i (regexpAddr + template + j)) |> ignore
                                                j <- j + 1L
                                        bpos <- bpos + atomLen
                                        if i >= required && guard then
                                            store8i (regexpAddr + bpos) 64L |> ignore  // END_ITERATION
                                            bpos <- bpos + 1L
                                        i <- i + 1L
                                    if compactLoop then
                                        // A consuming atom needs only a trailing SPLIT for +.
                                        store8i (regexpAddr + bpos) 8L |> ignore
                                        store16i (regexpAddr + bpos + 1L) (if lazyRepeat then 5L else -bodyLen) |> ignore
                                        store16i (regexpAddr + bpos + 3L) (if lazyRepeat then -bodyLen else 5L) |> ignore
                                        bpos <- bpos + 5L
                                    elif unbounded <> 0L then
                                        store8i (regexpAddr + bpos) 4L |> ignore
                                        store16i (regexpAddr + bpos + 1L) (atomStart + required * bodyLen + entryLen - bpos) |> ignore
                                        bpos <- bpos + 3L

                        if backwards <> 0L && allowQuantifier <> 0L then
                            let mutable lo = atomStart
                            let mutable hi = bpos - 1L
                            while lo < hi do
                                let tmp = load8i (regexpAddr + lo)
                                store8i (regexpAddr + lo) (load8i (regexpAddr + hi)) |> ignore
                                store8i (regexpAddr + hi) tmp |> ignore
                                lo <- lo + 1L
                                hi <- hi - 1L

                if compileFailed <> 0L || bpos < 16L || bpos >= bytecodeLimit then
                    // Fail closed with a valid regex object. CHR U+10FFFF cannot
                    // match this UTF-16-code-unit VM, but keeps callers safe.
                    bpos <- 16L
                    groupCount <- 0L
                    store8i (regexpAddr + bpos) (0L * 4L) |> ignore  // CHR
                    store8i (regexpAddr + bpos + 1L) 0xF4L |> ignore
                    store8i (regexpAddr + bpos + 2L) 0x8FL |> ignore
                    store8i (regexpAddr + bpos + 3L) 0xBFL |> ignore
                    store8i (regexpAddr + bpos + 4L) 0xBFL |> ignore
                    bpos <- bpos + 5L
                    store8i (regexpAddr + bpos) (7L * 4L) |> ignore  // MATCH
                    bpos <- bpos + 1L
                else
                    // Emit MATCH instruction
                    store8i (regexpAddr + bpos) (7L * 4L) |> ignore  // MATCH

                    // Patch alternation GOTOs to point to MATCH (before incrementing bpos past it)
                    let mutable pi = 0L
                    while pi < fixupTop do
                        let gotoAddr = int64 (load32int (fixupBase + pi * 4L))
                        store16i (regexpAddr + gotoAddr + 1L) (bpos - gotoAddr) |> ignore
                        pi <- pi + 1L

                    bpos <- bpos + 1L

                // Fill in header
                let bcLen = bpos - 16L
                if regexTraceEnabled then
                    if compileFailed <> 0L then
                        let failedPtr = ptr<int64> regexTraceFailedCountAddr
                        failedPtr *<- ((failedPtr |> deref) + 1L)
                    let maxLenNow = (ptr<int64> regexTraceMaxPatternLenAddr) |> deref
                    let maxHashNow = (ptr<int64> regexTraceMaxPatternHashAddr) |> deref
                    if patLen = maxLenNow && regexTraceHash = maxHashNow then
                        (ptr<int64> regexTraceMaxBytecodeLenAddr) *<- bcLen
                store8i regexpAddr 6L |> ignore            // tag = 6 (RegExp)
                let storedFlags = flagBits
                store8i (regexpAddr + 1L) storedFlags |> ignore // flags (+ regular-subset bit)
                store8i (regexpAddr + 2L) (groupCount &&& 0xFFL) |> ignore  // numGroups lo
                store8i (regexpAddr + 3L) (groupCount >>> 8) |> ignore      // numGroups hi
                store32i (regexpAddr + 4L) 0 |> ignore     // lastIndex = 0
                store32i (regexpAddr + 8L) (int32 bcLen) |> ignore   // bytecodeLen
                store32i (regexpAddr + 12L) (int32 (toOffset patStr)) |> ignore  // sourceOffset (as compressed ptr)
                // The expando slot after the bytecode: the RegExp's own properties
                // (internal_prop_set), 0 until the first one is written.
                let expandoSlot = (bpos + 7L) &&& ~~~7L
                store64i (regexpAddr + expandoSlot) 0L |> ignore

                if compileFailed = 2L then
                    // Null signals invalid syntax to the runtime. Do not publish the
                    // incomplete bytecode or invoke JS while building the object.
                    Val 2
                else
                    allocPtrSet (regexpAddr + expandoSlot + 8L) |> ignore
                    if compileFailed = 0L && patLen <= regexBcCacheMaxPatLen && bcLen <= regexBcCacheMaxBcLen then
                        let startSlot = regexTraceHash &&& regexBcCacheMask
                        let mutable writeAddr = 0L
                        let mutable probe = 0L
                        while probe < 4L && writeAddr = 0L do
                            let slot = (startSlot + probe) &&& regexBcCacheMask
                            let candidate = regexBcCacheAddr + slot * regexBcCacheEntrySize
                            if load64i candidate = 0L then
                                writeAddr <- candidate
                            probe <- probe + 1L
                        if writeAddr = 0L then
                            writeAddr <- regexBcCacheAddr + startSlot * regexBcCacheEntrySize
                        store64i writeAddr 0L |> ignore
                        let livePatStr = Str.open_ patternOff
                        let mutable ci = 0L
                        while ci < patLen do
                            store16i (writeAddr + regexBcCachePatOffset + ci * 2L) (Str.get livePatStr ci) |> ignore
                            ci <- ci + 1L
                        let bcDst = writeAddr + regexBcCacheBcOffset
                        let mutable bi = 0L
                        while bi + 8L <= bcLen do
                            store64i (bcDst + bi) (load64i (regexpAddr + 16L + bi)) |> ignore
                            bi <- bi + 8L
                        while bi < bcLen do
                            store8i (bcDst + bi) (load8i (regexpAddr + 16L + bi)) |> ignore
                            bi <- bi + 1L
                        store64i (writeAddr + 8L) flagBits |> ignore
                        store64i (writeAddr + 16L) patLen |> ignore
                        store64i (writeAddr + 24L) bcLen |> ignore
                        store64i (writeAddr + 32L) groupCount |> ignore
                        store64i writeAddr regexTraceHash |> ignore
                    toOffset regexpAddr
        @>
        let regexStepLimit =
            match System.Environment.GetEnvironmentVariable("JS_REGEX_STEP_LIMIT") with
            | null
            | "" -> 500000L
            | raw ->
                match Int64.TryParse(raw) with
                | true, n when n >= 0L -> n
                | _ -> 500000L
        let regexMaxDepth =
            match System.Environment.GetEnvironmentVariable("JS_REGEX_MAX_DEPTH") with
            | null
            | "" -> 65536L
            | raw ->
                match Int64.TryParse(raw) with
                | true, n when n > 0L -> n
                | _ -> 65536L
        let regexFitDepthQ =
            <@ fun (availBytes: int64) (entrySize: int64) ->
                let cap = if availBytes > 0L then availBytes / entrySize else 0L
                if cap < regexMaxDepth then cap else regexMaxDepth @>
        let regexScratchBaseOffset = Js.Runtime.Context.ContextOffsets.RegexScratchBase
        let regexScratchSizeOffset = Js.Runtime.Context.ContextOffsets.RegexScratchSize
        let regexLegacyInput = Js.Runtime.Context.ContextOffsets.RegexLegacyInput
        let regexLegacyCaptures = Js.IR.RuntimeContextLayout.RegexLegacyCaptures

        // Shared regex VM: runs bytecode, returns 1L on match, 0L on no-match.
        // On match, capsBase[0] = group 0 start, capsBase[4] = group 0 end, etc.
        define "regexVmRun" <@ fun (bcBase: int64) (bcLen: int64) (strOff: Val) (flags: int64) (startSp: int64) (numSlots: int64) (capsBase: int64) (stackBase: int64) ->
            let s = Str.open_ strOff
            let sLen = Str.length s
            let entrySize = 8L + numSlots * 4L
            let maxDepth = (capsBase - stackBase) / entrySize
            let scratchBase = load64i (contextBase() + regexScratchBaseOffset)
            let scratchSize = load64i (contextBase() + regexScratchSizeOffset)
            let scratchEnd = scratchBase + scratchSize
            let stackEnd = stackBase + maxDepth * entrySize
            let capsEnd = capsBase + numSlots * 4L

            let mutable pc = 0L
            let mutable sp = startSp
            let mutable matched = 0L
            let mutable running =
                if scratchBase = 0L
                    || scratchSize = 0L
                    || stackBase < scratchBase
                    || capsBase < scratchBase
                    || stackEnd > scratchEnd
                    || capsEnd > scratchEnd
                    || capsBase < stackEnd then 0L
                else 1L
            let mutable stackTop = 0L
            let mutable steps = 0L

            while running = 1L do
                let mutable needBacktrack = 0L
                if regexStepLimit > 0L then
                    steps <- steps + 1L
                    if steps > regexStepLimit then
                        running <- 0L
                if pc >= bcLen then
                    if pc &&& 0x7FFE0000L = 0x7FFE0000L then
                        let assertIsNeg = (pc >>> 16) &&& 1L
                        let assertAfterPC = pc &&& 0xFFFFL
                        if assertIsNeg = 1L then
                            pc <- assertAfterPC
                        else
                            needBacktrack <- 1L
                    else
                        needBacktrack <- 1L
                else
                    let op = load8i (bcBase + pc)
                    let inst = op / 4L
                    let opFlags = op &&& 3L

                    let charAt = sp - (opFlags >>> 1)
                    let step = 1L - (opFlags &&& 2L)

                    if inst = 11L then  // ASSERT_START (lookahead or lookbehind)
                        let afterPC = pc + load16i (bcBase + pc + 1L)
                        let isNeg = opFlags &&& 1L
                        let markerValue = 0x7FFE0000L ||| (isNeg <<< 16) ||| afterPC
                        if stackTop < maxDepth then
                            let entry = stackBase + stackTop * entrySize
                            store32i entry (int32 markerValue) |> ignore
                            store32i (entry + 4L) (int32 sp) |> ignore
                            let mutable j = 0L
                            while j < numSlots do
                                store32i (entry + 8L + j * 4L) (int32 (load32i (capsBase + j * 4L))) |> ignore
                                j <- j + 1L
                            stackTop <- stackTop + 1L
                            pc <- pc + 3L
                        else
                            running <- 0L
                    elif inst = 12L then  // ASSERT_END (assertion body matched)
                        let mutable fi = stackTop - 1L
                        let mutable foundAssert = 0L
                        let mutable assertEntry = 0L
                        while fi >= 0L && foundAssert = 0L do
                            let entryPc = int64 (load32i (stackBase + fi * entrySize))
                            if entryPc &&& 0x7FFE0000L = 0x7FFE0000L then
                                foundAssert <- 1L
                                assertEntry <- fi
                            else
                                fi <- fi - 1L
                        if foundAssert = 1L then
                            let markerVal = int64 (load32i (stackBase + assertEntry * entrySize))
                            let assertAfterPC = markerVal &&& 0xFFFFL
                            let assertIsNeg = (markerVal >>> 16) &&& 1L
                            let assertSavedSp = int64 (load32i (stackBase + assertEntry * entrySize + 4L))
                            stackTop <- assertEntry
                            if assertIsNeg = 0L then
                                // A positive assertion retains captures, but is zero-width
                                // and atomic. Inner backtrack points cannot be revisited.
                                sp <- assertSavedSp
                                pc <- assertAfterPC
                            else
                                needBacktrack <- 1L
                        else
                            pc <- pc + 1L

                    elif inst = 0L then  // CHR
                        if charAt >= 0L && charAt < sLen then
                            let bcDecoded = Utf8.decode bcBase (pc + 1L)
                            let bcCp = bcDecoded / 8L
                            let bcWidth = bcDecoded &&& 7L
                            let mutable sCp = Str.get s charAt
                            let mutable bCp = bcCp
                            if flags &&& 2L <> 0L then
                                if sCp >= 65L && sCp <= 90L then sCp <- sCp + 32L
                                if bCp >= 65L && bCp <= 90L then bCp <- bCp + 32L
                            if sCp = bCp then
                                pc <- pc + 1L + bcWidth
                                sp <- sp + step
                            else
                                needBacktrack <- 1L
                        else
                            needBacktrack <- 1L

                    elif inst = 1L then  // GOTO
                        pc <- (pc + load16i (bcBase + pc + 1L)) &&& 0xFFFFL

                    elif inst = 2L then  // SPLIT
                        let t1 = (pc + load16i (bcBase + pc + 1L)) &&& 0xFFFFL
                        let t2 = (pc + load16i (bcBase + pc + 3L)) &&& 0xFFFFL
                        if stackTop < maxDepth then
                            let entry = stackBase + stackTop * entrySize
                            store32i entry (int32 t2) |> ignore
                            store32i (entry + 4L) (int32 sp) |> ignore
                            let mutable j = 0L
                            while j < numSlots do
                                store32i (entry + 8L + j * 4L) (int32 (load32i (capsBase + j * 4L))) |> ignore
                                j <- j + 1L
                            stackTop <- stackTop + 1L
                        pc <- t1

                    elif inst = 3L then  // SAVE
                        let slot = load8i (bcBase + pc + 1L) * 256L + load8i (bcBase + pc + 2L)
                        store32i (capsBase + slot * 4L) (int32 sp) |> ignore
                        pc <- pc + 3L

                    elif inst = 4L then  // ANY
                        if charAt >= 0L && charAt < sLen then
                            let cp = Str.get s charAt
                            if flags &&& 8L <> 0L || (cp <> 10L && cp <> 13L && cp <> 0x2028L && cp <> 0x2029L) then
                                sp <- sp + step; pc <- pc + 1L
                            else
                                needBacktrack <- 1L
                        else
                            needBacktrack <- 1L

                    elif inst = 5L || inst = 6L then  // END ($) / START (^) are direction-independent
                        let atEdge = if inst = 5L then sp = sLen else sp = 0L
                        if atEdge then pc <- pc + 1L
                        elif flags &&& 4L <> 0L then
                            let cp = Str.get s (if inst = 5L then sp else sp - 1L)
                            if cp = 10L || cp = 13L || cp = 0x2028L || cp = 0x2029L then pc <- pc + 1L
                            else needBacktrack <- 1L
                        else needBacktrack <- 1L

                    elif inst = 7L then  // MATCH
                        store32i (capsBase + 4L) (int32 sp) |> ignore
                        matched <- 1L
                        running <- 0L

                    elif inst = 8L then  // BRACKET
                        if charAt >= 0L && charAt < sLen then
                            let count = load8i (bcBase + pc + 1L) * 256L + load8i (bcBase + pc + 2L)
                            let cp = Str.get s charAt
                            let rangeStart = pc + 3L
                            let mutable found = 0L
                            let mutable ri = 0L
                            while ri < count do
                                let lo = load8i (bcBase + rangeStart + ri * 2L)
                                let hi = load8i (bcBase + rangeStart + ri * 2L + 1L)
                                let mutable cmpCp = cp
                                let mutable cmpLo = lo
                                let mutable cmpHi = hi
                                if flags &&& 2L <> 0L then
                                    if cmpCp >= 65L && cmpCp <= 90L then cmpCp <- cmpCp + 32L
                                    if cmpLo >= 65L && cmpLo <= 90L then cmpLo <- cmpLo + 32L
                                    if cmpHi >= 65L && cmpHi <= 90L then cmpHi <- cmpHi + 32L
                                if cmpCp >= cmpLo && cmpCp <= cmpHi then found <- 1L
                                ri <- ri + 1L
                            let inverted = opFlags &&& 1L
                            let matched' = if inverted = 1L then (if found = 0L then 1L else 0L) else found
                            if matched' = 1L then
                                sp <- sp + step
                                pc <- rangeStart + count * 2L
                            else
                                needBacktrack <- 1L
                        else
                            needBacktrack <- 1L

                    elif inst = 17L then  // BRACKET16
                        if charAt >= 0L && charAt < sLen then
                            let count = load8i (bcBase + pc + 1L) * 256L + load8i (bcBase + pc + 2L)
                            let cp = Str.get s charAt
                            let rangeStart = pc + 3L
                            let mutable found = 0L
                            let mutable ri = 0L
                            while ri < count do
                                let baseOff = bcBase + rangeStart + ri * 4L
                                let lo = load8i baseOff * 256L + load8i (baseOff + 1L)
                                let hi = load8i (baseOff + 2L) * 256L + load8i (baseOff + 3L)
                                if lo = 65535L && hi <= 3L && ri + 1L < count then
                                    let pBase = bcBase + rangeStart + (ri + 1L) * 4L
                                    let invertProp = (hi >>> 1) &&& 1L
                                    let propTypeB = hi &&& 1L
                                    let paramLo = load8i (pBase + 2L)
                                    let paramHi = load8i (pBase + 3L)
                                    let propMatch = (%ucdPropMatchesQ) cp propTypeB paramLo paramHi
                                    let finalProp = if invertProp = 1L then (if propMatch = 0L then 1L else 0L) else propMatch
                                    if finalProp = 1L then found <- 1L
                                    ri <- ri + 2L
                                else
                                    let mutable cmpCp = cp
                                    let mutable cmpLo = lo
                                    let mutable cmpHi = hi
                                    if flags &&& 2L <> 0L then
                                        if cmpCp >= 65L && cmpCp <= 90L then cmpCp <- cmpCp + 32L
                                        if cmpLo >= 65L && cmpLo <= 90L then cmpLo <- cmpLo + 32L
                                        if cmpHi >= 65L && cmpHi <= 90L then cmpHi <- cmpHi + 32L
                                    if cmpCp >= cmpLo && cmpCp <= cmpHi then found <- 1L
                                    ri <- ri + 1L
                            let inverted = opFlags &&& 1L
                            let matched' = if inverted = 1L then (if found = 0L then 1L else 0L) else found
                            if matched' = 1L then
                                sp <- sp + step
                                pc <- rangeStart + count * 4L
                            else
                                needBacktrack <- 1L
                        else
                            needBacktrack <- 1L

                    elif inst = 9L then  // BACKREF
                        let grp = load8i (bcBase + pc + 1L) * 256L + load8i (bcBase + pc + 2L)
                        if grp = 0L || grp * 2L >= numSlots then
                            needBacktrack <- 1L
                        else
                            let refStart = signExtend32 (int64 (load32int (capsBase + grp * 8L)))
                            let refEnd = signExtend32 (int64 (load32int (capsBase + grp * 8L + 4L)))
                            if refStart < 0L || refEnd < 0L then
                                // A group not yet matched (including a self-reference)
                                // contributes the empty string, in either direction.
                                pc <- pc + 3L
                            else
                                let refLen = refEnd - refStart
                                let pos = if step < 0L then sp - refLen else sp
                                let mutable ok = pos >= 0L && pos + refLen <= sLen
                                let mutable k = 0L
                                while ok && k < refLen do
                                    let mutable a = Str.get s (pos + k)
                                    let mutable b = Str.get s (refStart + k)
                                    if flags &&& 2L <> 0L then
                                        if a >= 65L && a <= 90L then a <- a + 32L
                                        if b >= 65L && b <= 90L then b <- b + 32L
                                    if a <> b then ok <- false
                                    k <- k + 1L
                                if ok then
                                    sp <- sp + step * refLen
                                    pc <- pc + 3L
                                else
                                    needBacktrack <- 1L

                    elif inst = 10L then  // WBOUND
                        let mutable leftWord = 0L
                        let mutable rightWord = 0L
                        if sp > 0L then
                            let lc = Str.get s (sp - 1L)
                            if (lc >= 48L && lc <= 57L) || (lc >= 65L && lc <= 90L) || (lc >= 97L && lc <= 122L) || lc = 95L then
                                leftWord <- 1L
                        if sp < sLen then
                            let rc = Str.get s sp
                            if (rc >= 48L && rc <= 57L) || (rc >= 65L && rc <= 90L) || (rc >= 97L && rc <= 122L) || rc = 95L then
                                rightWord <- 1L
                        let isBound = if leftWord <> rightWord then 1L else 0L
                        let wanted = if opFlags &&& 1L = 0L then 1L else 0L
                        if isBound = wanted then
                            pc <- pc + 1L
                        else
                            needBacktrack <- 1L

                    elif inst = 13L then  // UCD_PROP
                        if charAt >= 0L && charAt < sLen then
                            let cp = Str.get s charAt
                            let invertFlag = opFlags &&& 1L
                            let propTypeB = load8i (bcBase + pc + 1L)
                            let paramLo = load8i (bcBase + pc + 2L)
                            let paramHi = load8i (bcBase + pc + 3L)

                            let propMatch = (%ucdPropMatchesQ) cp propTypeB paramLo paramHi

                            let finalMatch = if invertFlag = 1L then (if propMatch = 0L then 1L else 0L) else propMatch
                            if finalMatch = 1L then
                                sp <- sp + step
                                pc <- pc + 4L
                            else
                                needBacktrack <- 1L
                        else
                            needBacktrack <- 1L

                    elif inst = 14L then  // CLEAR captures owned by a repeated atom
                        let first = load16i (bcBase + pc + 1L)
                        let count = load16i (bcBase + pc + 3L)
                        let mutable j = first
                        while j < first + count do
                            store64i (capsBase + j * 8L) -1L |> ignore
                            j <- j + 1L
                        pc <- pc + 5L

                    elif inst = 15L then  // BEGIN_ITERATION
                        // Group zero's end is unused until MATCH. Thread the nested
                        // progress checks through it, so SPLIT restores them too.
                        if stackTop < maxDepth then
                            let entry = stackBase + stackTop * entrySize
                            store32i entry 0x7FFD0000 |> ignore
                            store32i (entry + 4L) (if opFlags = 0L then int32 sp else -1) |> ignore
                            store32i (entry + 8L) (load32int (capsBase + 4L)) |> ignore
                            store32i (capsBase + 4L) (int32 stackTop) |> ignore
                            stackTop <- stackTop + 1L
                            pc <- pc + 1L
                        else
                            running <- 0L

                    elif inst = 16L then  // END_ITERATION
                        let index = int64 (load32int (capsBase + 4L))
                        let entry = stackBase + index * entrySize
                        store32i (capsBase + 4L) (load32int (entry + 8L)) |> ignore
                        if index + 1L = stackTop then stackTop <- index
                        if load32int (entry + 4L) = int32 sp then needBacktrack <- 1L
                        else pc <- pc + 1L

                    else  // Unknown
                        pc <- pc + 1L

                if running = 1L && needBacktrack = 1L then
                    while stackTop > 0L && load32int (stackBase + (stackTop - 1L) * entrySize) = 0x7FFD0000 do
                        stackTop <- stackTop - 1L
                    if stackTop > 0L then
                        stackTop <- stackTop - 1L
                        let entry = stackBase + stackTop * entrySize
                        pc <- int64 (load32i entry)
                        sp <- int64 (load32i (entry + 4L))
                        let mutable ri = 0L
                        while ri < numSlots do
                            store32i (capsBase + ri * 4L) (int32 (load32i (entry + 8L + ri * 4L))) |> ignore
                            ri <- ri + 1L
                    else
                        running <- 0L

            if matched = 1L then
                let ctx = contextBase()
                let legacy = ctx + regexLegacyCaptures
                let count = (numSlots >>> 1) - 1L
                let groups = if count > 9L then 9L else count
                store64i legacy groups |> ignore
                store64i (ctx + regexLegacyInput) (if groups = 0L then 0L else int64 strOff) |> ignore
                let mutable i = 1L
                while i <= groups do
                    store64i (legacy + i * 8L) (load64i (capsBase + i * 8L)) |> ignore
                    i <- i + 1L
            matched
        @>

        define "regex_legacy_capture" <@ fun (group: int64) ->
            let ctx = contextBase()
            let legacy = ctx + regexLegacyCaptures
            if group > load64i legacy then Val 3
            else
                let capture = ptr<RegexCapture> (legacy + group * 8L)
                let first = int64 ((capture .*-> fun c -> c.Start) |> deref)
                let last = int64 ((capture .*-> fun c -> c.End) |> deref)
                if first < 0L || last < first then Val 3
                else
                    let input = Val (int32 (load64i (ctx + regexLegacyInput)))
                    Str.sub (Str.open_ input) first (last - first)
        @>

        // Match at the supplied UTF-16 position. A sticky regexp does not search past it,
        // except for the split scanner, which needs the next separator anywhere in the suffix.
        // Capture positions (-1 = unset) are read from the scratch area through its layout
        // (RegexCapture): integers, never roots.
        define "regex_exec_with_mode" <@ fun (reOff: Val) (strOff: Val) (fromPos: int32) (statefulMatch: int64) ->
            let s = Str.open_ strOff
            let sLen = Str.length s
            let re = toAbsolute reOff
            let flags = load8i (re + 1L)
            let sticky = statefulMatch <> 0L && flags &&& 16L <> 0L
            let numGroups = load8i (re + 2L) + load8i (re + 3L) * 256L
            let bcLen = int64 (load32int (re + 8L))
            let bcBase = re + 16L
            let numSlots = (numGroups + 1L) * 2L
            let entrySize = 8L + numSlots * 4L

            let mutable resultVal = Val 2  // null
            let mutable tryPos = if fromPos < 0 then 0L else int64 (fromPos >>> 3)
            let mutable searching = 1L
            let scratchBase = load64i (contextBase() + regexScratchBaseOffset)
            let scratchSize = load64i (contextBase() + regexScratchSizeOffset)
            let maxDepth = (%regexFitDepthQ) (scratchSize - numSlots * 4L) entrySize
            let neededScratch = maxDepth * entrySize + numSlots * 4L

            while searching = 1L && tryPos <= sLen && neededScratch <= scratchSize do
                let scratch = scratchBase
                let stackBase = scratch
                let capsBase = stackBase + maxDepth * entrySize
                let mutable ci = 0L
                while ci < numSlots do
                    store32i (capsBase + ci * 4L) (-1) |> ignore
                    ci <- ci + 1L
                store32i capsBase (int32 tryPos) |> ignore

                let matched = regexVmRun bcBase bcLen strOff flags tryPos numSlots capsBase stackBase

                if matched = 1L then
                    let resultArr = Arr.create (numGroups + 1L)
                    let arrSlots = numGroups + 1L
                    allocPtrSet (resultArr + ((8L + arrSlots * 4L + 7L) &&& (~~~7L))) |> ignore
                    let resultVal0 = toOffset resultArr
                    let mutable gi = 0L
                    while gi <= numGroups do
                        let gs = int64 ((ptr<RegexCapture> (capsBase + gi * 8L) .*-> fun c -> c.Start) |> deref)
                        let ge = int64 ((ptr<RegexCapture> (capsBase + gi * 8L) .*-> fun c -> c.End) |> deref)
                        if gs >= 0L && ge >= 0L && ge >= gs then
                            let subLen = ge - gs
                            let subStr =
                                if subLen = 0L then Str.literal ""
                                else
                                    let subBuf = Str.create subLen
                                    Str.copy subBuf 0L (Str.open_ strOff) gs subLen
                                    Str.finish subBuf
                            Arr.set (Arr.open_ resultVal0) gi subStr
                        else
                            Arr.set (Arr.open_ resultVal0) gi (Val 3)  // undefined
                        gi <- gi + 1L
                    if statefulMatch <> 0L && flags &&& 17L <> 0L then
                        let endPos = load32int (capsBase + 4L)
                        store32i (toAbsolute reOff + 4L) endPos |> ignore
                    // The backtracking stack is dead. Publish the start (and indices array
                    // in RuntimeScratchRoot0 when hasIndices is set) without re-running.
                    store32i scratchBase (int32 tryPos) |> ignore
                    if flags &&& 128L <> 0L then
                        let ctx = contextBase()
                        store64i (ctx + ContextOffsets.RuntimeScratchRoot1) (int64 resultVal0) |> ignore
                        let indicesArr = Arr.create (numGroups + 1L)
                        let mutable ii = 0L
                        while ii <= numGroups do
                            Arr.set indicesArr ii (Val 3)
                            ii <- ii + 1L
                        store64i (ctx + ContextOffsets.RuntimeScratchRoot0) (int64 (toOffset indicesArr)) |> ignore
                        let mutable ci = 0L
                        while ci <= numGroups do
                            let gs = int64 ((ptr<RegexCapture> (capsBase + ci * 8L) .*-> fun c -> c.Start) |> deref)
                            let ge = int64 ((ptr<RegexCapture> (capsBase + ci * 8L) .*-> fun c -> c.End) |> deref)
                            if gs >= 0L && ge >= 0L && ge >= gs then
                                let pair = Arr.create 2L
                                Arr.set pair 0L (mkSmi (int32 gs))
                                Arr.set pair 1L (mkSmi (int32 ge))
                                let pairOff = toOffset pair
                                let liveIndices = toAbsolute (Val (int32 (load64i (ctx + ContextOffsets.RuntimeScratchRoot0))))
                                Arr.set liveIndices ci pairOff
                            ci <- ci + 1L
                        resultVal <- Val (int32 (load64i (ctx + ContextOffsets.RuntimeScratchRoot1)))
                        store64i (ctx + ContextOffsets.RuntimeScratchRoot1) 0L |> ignore
                    else
                        resultVal <- resultVal0
                    searching <- 0L
                elif sticky then
                    searching <- 0L
                else
                    tryPos <- tryPos + 1L

            if neededScratch > scratchSize then Val 2 else resultVal
        @>

        define "regex_exec_from" <@ fun (reOff: Val) (strOff: Val) (fromPos: int32) ->
            regex_exec_with_mode reOff strOff fromPos 1L
        @>

        // Read immediately after a successful regex_exec_from, before any other regexp.
        define "regex_exec_index" <@ fun () ->
            let scratchBase = (ptr<RuntimeContext> (contextBase()) .*-> fun ctx -> ctx.RegexScratchBase) |> deref
            int64 ((ptr<RegexCapture> scratchBase .*-> fun capture -> capture.Start) |> deref)
        @>

        // __regex_test: RegExp offset -> string offset -> tagged bool (5=true, 4=false)
        define "regex_test" <@ fun (reOff: Val) (strOff: Val) ->
            let sLen = Str.length (Str.open_ strOff)
            let re = toAbsolute reOff
            let flags = load8i (re + 1L)
            let sticky = flags &&& 16L <> 0L
            let stateful = flags &&& 17L <> 0L
            let bcLen = int64 (load32int (re + 8L))
            let bcBase = re + 16L
            let numGroups = load8i (re + 2L) + load8i (re + 3L) * 256L
            let numSlots = (numGroups + 1L) * 2L
            let entrySize = 8L + numSlots * 4L

            let mutable startPos = 0L
            if stateful then
                let index = int64 (load32int (re + 4L))
                if index > 0L then startPos <- index

            let mutable found = 0L
            let mutable tryPos = startPos
            let scratchBase = load64i (contextBase() + regexScratchBaseOffset)
            let scratchSize = load64i (contextBase() + regexScratchSizeOffset)
            let maxDepth = (%regexFitDepthQ) (scratchSize - numSlots * 4L) entrySize
            let neededScratch = maxDepth * entrySize + numSlots * 4L

            while found = 0L && tryPos <= sLen && neededScratch <= scratchSize do
                let scratch = scratchBase
                let stackBase = scratch
                let capsBase = stackBase + maxDepth * entrySize
                let mutable ci = 0L
                while ci < numSlots do
                    store32i (capsBase + ci * 4L) (-1) |> ignore
                    ci <- ci + 1L
                store32i capsBase (int32 tryPos) |> ignore

                let matched = regexVmRun bcBase bcLen strOff flags tryPos numSlots capsBase stackBase

                if matched = 1L then
                    found <- 1L
                    if stateful then
                        let endPos = load32int (capsBase + 4L)
                        store32i (re + 4L) endPos |> ignore
                elif sticky then tryPos <- sLen + 1L
                else tryPos <- tryPos + 1L

            if found = 0L && stateful then
                store32i (re + 4L) 0 |> ignore
            if found = 1L then 5 else 4
        @>

        // __str_search_re: string offset -> RegExp offset -> Smi index of match or Smi(-1)
        define "str_search_re" <@ fun (strOff: Val) (reOff: Val) ->
            let sLen = Str.length (Str.open_ strOff)
            let re = toAbsolute reOff
            let flags = load8i (re + 1L)
            let bcLen = int64 (load32int (re + 8L))
            let bcBase = re + 16L
            let numGroups = load8i (re + 2L) + load8i (re + 3L) * 256L
            let numSlots = (numGroups + 1L) * 2L
            let entrySize = 8L + numSlots * 4L
            let scratchBase = load64i (contextBase() + regexScratchBaseOffset)
            let scratchSize = load64i (contextBase() + regexScratchSizeOffset)
            let maxDepth = (%regexFitDepthQ) (scratchSize - numSlots * 4L) entrySize
            let neededScratch = maxDepth * entrySize + numSlots * 4L

            let mutable foundAt = -1L
            let mutable tryPos = 0L

            while foundAt = -1L && tryPos <= sLen && neededScratch <= scratchSize do
                let scratch = scratchBase
                let stackBase = scratch
                let capsBase = stackBase + maxDepth * entrySize
                let mutable ci = 0L
                while ci < numSlots do
                    store32i (capsBase + ci * 4L) (-1) |> ignore
                    ci <- ci + 1L
                store32i capsBase (int32 tryPos) |> ignore

                let matched = regexVmRun bcBase bcLen strOff flags tryPos numSlots capsBase stackBase

                if matched = 1L then foundAt <- tryPos
                elif flags &&& 16L <> 0L then tryPos <- sLen + 1L
                else tryPos <- tryPos + 1L

            mkSmi (int32 foundAt)
        @>

        // __str_match_re: string offset -> RegExp offset -> result array or null
        // Non-global: returns first match array (like exec). Global: returns array of all match strings.
        define "str_match_re" <@ fun (strOff: Val) (reOff: Val) ->
            let s = Str.open_ strOff
            let sLen = Str.length s
            let re = toAbsolute reOff
            let flags = load8i (re + 1L)
            let bcLen = int64 (load32int (re + 8L))
            let bcBase = re + 16L
            let numGroups = load8i (re + 2L) + load8i (re + 3L) * 256L
            let numSlots = (numGroups + 1L) * 2L
            let entrySize = 8L + numSlots * 4L
            let isGlobal = flags &&& 1L
            let maxMatches = 1024L
            let scratchBase = load64i (contextBase() + regexScratchBaseOffset)
            let scratchSize = load64i (contextBase() + regexScratchSizeOffset)
            let maxDepth = (%regexFitDepthQ) (scratchSize - maxMatches * 8L - numSlots * 4L) entrySize
            let neededScratch = maxDepth * entrySize + numSlots * 4L

            if isGlobal = 0L then
                let sticky = flags &&& 16L <> 0L
                let start = if sticky then int32 (load32int (re + 4L) <<< 3) else 0
                let result = regex_exec_from reOff strOff start
                if sticky && int32 result = 2 then store32i (re + 4L) 0 |> ignore
                result
            else
                // Global: collect all group-0 match strings into result array
                let mutable matchCount = 0L
                let mutable tryPos = 0L
                let posBase = scratchBase
                let scratch = posBase + maxMatches * 8L
                let neededGlobalScratch = maxMatches * 8L + neededScratch

                while tryPos <= sLen && matchCount < maxMatches && neededGlobalScratch <= scratchSize do
                    let stackBase = scratch
                    let capsBase = stackBase + maxDepth * entrySize
                    let mutable ci = 0L
                    while ci < numSlots do
                        store32i (capsBase + ci * 4L) (-1) |> ignore
                        ci <- ci + 1L
                    store32i capsBase (int32 tryPos) |> ignore
                    let matched = regexVmRun bcBase bcLen strOff flags tryPos numSlots capsBase stackBase
                    if matched = 1L then
                        let ms = int64 (load32i capsBase)
                        let me = int64 ((ptr<RegexCapture> capsBase .*-> fun c -> c.End) |> deref)
                        store32i (posBase + matchCount * 8L) (int32 ms) |> ignore
                        store32i (posBase + matchCount * 8L + 4L) (int32 me) |> ignore
                        matchCount <- matchCount + 1L
                        // Advance past match; if zero-length, advance by 1 byte
                        if me > ms then tryPos <- me
                        else tryPos <- me + 1L
                    elif flags &&& 16L <> 0L then tryPos <- sLen + 1L
                    else tryPos <- tryPos + 1L

                if flags &&& 16L <> 0L then store32i (re + 4L) 0 |> ignore

                if matchCount = 0L then Val 2  // null
                else
                    let resultArr = Arr.create matchCount
                    allocPtrSet (resultArr + ((8L + matchCount * 4L + 7L) &&& (~~~7L))) |> ignore
                    let resultVal = toOffset resultArr
                    let mutable mi = 0L
                    while mi < matchCount do
                        let ms = int64 ((ptr<RegexCapture> (posBase + mi * 8L) .*-> fun c -> c.Start) |> deref)
                        let me = int64 ((ptr<RegexCapture> (posBase + mi * 8L) .*-> fun c -> c.End) |> deref)
                        let subLen = me - ms
                        let subStr =
                            if subLen <= 0L then Str.literal ""
                            else
                                let subBuf = Str.create subLen
                                Str.copy subBuf 0L (Str.open_ strOff) ms subLen
                                Str.finish subBuf
                        Arr.set (Arr.open_ resultVal) mi subStr
                        mi <- mi + 1L
                    resultVal
        @>

        // __regex_match_all: string offset -> RegExp offset -> array of match arrays.
        // Each match array contains group 0 followed by capture groups.
        define "regex_match_all" <@ fun (strOff: Val) (reOff: Val) ->
            let s = Str.open_ strOff
            let sLen = Str.length s
            let re = toAbsolute reOff
            let flags = load8i (re + 1L)
            let bcLen = int64 (load32int (re + 8L))
            let bcBase = re + 16L
            let numGroups = load8i (re + 2L) + load8i (re + 3L) * 256L
            let numSlots = (numGroups + 1L) * 2L
            let entrySize = 8L + numSlots * 4L
            let scratchBase = load64i (contextBase() + regexScratchBaseOffset)
            let scratchSize = load64i (contextBase() + regexScratchSizeOffset)
            let maxMatches = 1024L
            let capsStoreBase = scratchBase
            let capsStoreBytes = maxMatches * numSlots * 4L
            let maxDepth = (%regexFitDepthQ) (scratchSize - capsStoreBytes - numSlots * 4L) entrySize
            let scratch = capsStoreBase + capsStoreBytes
            let neededScratch = capsStoreBytes + maxDepth * entrySize + numSlots * 4L
            let mutable matchCount = 0L
            let mutable tryPos = 0L

            while tryPos <= sLen && matchCount < maxMatches && neededScratch <= scratchSize do
                let stackBase = scratch
                let capsBase = stackBase + maxDepth * entrySize
                let mutable ci = 0L
                while ci < numSlots do
                    store32i (capsBase + ci * 4L) (-1) |> ignore
                    ci <- ci + 1L
                store32i capsBase (int32 tryPos) |> ignore
                let matched = regexVmRun bcBase bcLen strOff flags tryPos numSlots capsBase stackBase
                if matched = 1L then
                    let dst = capsStoreBase + matchCount * numSlots * 4L
                    let mutable si = 0L
                    while si < numSlots do
                        store32i (dst + si * 4L) (int32 (load32i (capsBase + si * 4L))) |> ignore
                        si <- si + 1L
                    let ms = int64 (load32i capsBase)
                    let me = int64 ((ptr<RegexCapture> capsBase .*-> fun c -> c.End) |> deref)
                    matchCount <- matchCount + 1L
                    if me > ms then tryPos <- me
                    else tryPos <- me + 1L
                else
                    tryPos <- tryPos + 1L

            let resultLen =
                if neededScratch <= scratchSize then matchCount else 0L
            let resultArr = Arr.create resultLen
            allocPtrSet (resultArr + ((8L + resultLen * 4L + 7L) &&& (~~~7L))) |> ignore
            let resultVal = toOffset resultArr
            let mutable mi = 0L
            while mi < resultLen do
                let matchArr = Arr.create (numGroups + 1L)
                let arrSlots = numGroups + 1L
                allocPtrSet (matchArr + ((8L + arrSlots * 4L + 7L) &&& (~~~7L))) |> ignore
                let matchVal = toOffset matchArr
                let src = capsStoreBase + mi * numSlots * 4L
                let mutable gi = 0L
                while gi <= numGroups do
                    let gs = int64 ((ptr<RegexCapture> (src + gi * 8L) .*-> fun c -> c.Start) |> deref)
                    let ge = int64 ((ptr<RegexCapture> (src + gi * 8L) .*-> fun c -> c.End) |> deref)
                    if gs >= 0L && ge >= 0L && ge >= gs then
                        let subLen = ge - gs
                        let subStr =
                            if subLen = 0L then Str.literal ""
                            else
                                let subBuf = Str.create subLen
                                Str.copy subBuf 0L (Str.open_ strOff) gs subLen
                                Str.finish subBuf
                        Arr.set (Arr.open_ matchVal) gi subStr
                    else
                        Arr.set (Arr.open_ matchVal) gi (Val 3)
                    gi <- gi + 1L
                Arr.set (Arr.open_ resultVal) mi matchVal
                mi <- mi + 1L
            resultVal
        @>

        // __str_replace_re: string offset -> RegExp offset -> replacement string offset -> result string offset
        define "str_replace_re" <@ fun (strOff: Val) (reOff: Val) (replOff: Val) ->
            let s = Str.open_ strOff
            let sLen = Str.length s
            let re = toAbsolute reOff
            let flags = load8i (re + 1L)
            let bcLen = int64 (load32int (re + 8L))
            let bcBase = re + 16L

            let numGroups = load8i (re + 2L) + load8i (re + 3L) * 256L
            let numSlots = (numGroups + 1L) * 2L
            let entrySize = 8L + numSlots * 4L
            let isGlobal = flags &&& 1L
            let maxMatches = if isGlobal = 1L then 1024L else 1L
            let scratchBase = load64i (contextBase() + regexScratchBaseOffset)
            let scratchSize = load64i (contextBase() + regexScratchSizeOffset)
            let maxDepth = (%regexFitDepthQ) (scratchSize - maxMatches * 8L - numSlots * 4L) entrySize
            let neededScratch = maxDepth * entrySize + numSlots * 4L

            let replStr = Str.open_ replOff
            let replLen = Str.length replStr

            // Collect match positions first (start, end pairs)
            let posBase = scratchBase
            let scratch = posBase + maxMatches * 8L
            let neededReplaceScratch = maxMatches * 8L + neededScratch
            let mutable matchCount = 0L
            let mutable tryPos = 0L

            while tryPos <= sLen && matchCount < maxMatches && neededReplaceScratch <= scratchSize do
                let stackBase = scratch
                let capsBase = stackBase + maxDepth * entrySize
                let mutable ci = 0L
                while ci < numSlots do
                    store32i (capsBase + ci * 4L) (-1) |> ignore
                    ci <- ci + 1L
                store32i capsBase (int32 tryPos) |> ignore
                let matched = regexVmRun bcBase bcLen strOff flags tryPos numSlots capsBase stackBase
                if matched = 1L then
                    let ms = int64 (load32i capsBase)
                    let me = int64 ((ptr<RegexCapture> capsBase .*-> fun c -> c.End) |> deref)
                    store32i (posBase + matchCount * 8L) (int32 ms) |> ignore
                    store32i (posBase + matchCount * 8L + 4L) (int32 me) |> ignore
                    matchCount <- matchCount + 1L
                    if isGlobal = 0L then tryPos <- sLen + 1L  // stop after first match
                    elif me > ms then tryPos <- me
                    else tryPos <- me + 1L
                else tryPos <- tryPos + 1L

            if matchCount = 0L then
                // No matches, return original string
                strOff
            else
                // Build result string: non-matched segments + replacement
                // Calculate total length
                let mutable totalLen = 0L
                let mutable prevEnd = 0L
                let mutable mi = 0L
                while mi < matchCount do
                    let ms = int64 ((ptr<RegexCapture> (posBase + mi * 8L) .*-> fun c -> c.Start) |> deref)
                    totalLen <- totalLen + (ms - prevEnd) + replLen
                    prevEnd <- int64 ((ptr<RegexCapture> (posBase + mi * 8L) .*-> fun c -> c.End) |> deref)
                    mi <- mi + 1L
                totalLen <- totalLen + (sLen - prevEnd)  // trailing non-matched segment

                let result = Str.create totalLen
                // Str.create can trigger GC, so reopen from the tagged roots before copying.
                let s = Str.open_ strOff
                let replStr = Str.open_ replOff
                let mutable wp = 0L
                prevEnd <- 0L
                mi <- 0L
                while mi < matchCount do
                    let ms = int64 ((ptr<RegexCapture> (posBase + mi * 8L) .*-> fun c -> c.Start) |> deref)
                    let me = int64 ((ptr<RegexCapture> (posBase + mi * 8L) .*-> fun c -> c.End) |> deref)
                    // Copy non-matched segment
                    let segLen = ms - prevEnd
                    if segLen > 0L then Str.copy result wp s prevEnd segLen
                    wp <- wp + segLen
                    // Copy replacement
                    if replLen > 0L then Str.copy result wp replStr 0L replLen
                    wp <- wp + replLen
                    prevEnd <- me
                    mi <- mi + 1L
                // Copy trailing non-matched segment
                let tailLen = sLen - prevEnd
                if tailLen > 0L then Str.copy result wp s prevEnd tailLen
                Str.finish result
        @>

        // __regex_find_all_pos: string offset -> RegExp offset -> flat Smi array [start0,end0,start1,end1,...]
        // Returns an array of match positions for use by Prelude replace-with-function.
        define "regex_find_all_pos" <@ fun (strOff: Val) (reOff: Val) ->
            let s = Str.open_ strOff
            let sLen = Str.length s
            let re = toAbsolute reOff
            let flags = load8i (re + 1L)
            let bcLen = int64 (load32int (re + 8L))
            let bcBase = re + 16L

            let numGroups = load8i (re + 2L) + load8i (re + 3L) * 256L
            let numSlots = (numGroups + 1L) * 2L
            let entrySize = 8L + numSlots * 4L
            let isGlobal = flags &&& 1L
            let maxMatches = if isGlobal = 1L then 1024L else 1L
            let scratchBase = load64i (contextBase() + regexScratchBaseOffset)
            let scratchSize = load64i (contextBase() + regexScratchSizeOffset)
            let maxDepth = (%regexFitDepthQ) (scratchSize - maxMatches * 8L - numSlots * 4L) entrySize
            let neededScratch = maxDepth * entrySize + numSlots * 4L

            // Collect match positions
            let posBase = scratchBase
            let scratch = posBase + maxMatches * 8L
            let neededPosScratch = maxMatches * 8L + neededScratch
            let mutable matchCount = 0L
            let mutable tryPos = 0L

            while tryPos <= sLen && matchCount < maxMatches && neededPosScratch <= scratchSize do
                let stackBase = scratch
                let capsBase = stackBase + maxDepth * entrySize
                let mutable ci = 0L
                while ci < numSlots do
                    store32i (capsBase + ci * 4L) (-1) |> ignore
                    ci <- ci + 1L
                store32i capsBase (int32 tryPos) |> ignore
                let matched = regexVmRun bcBase bcLen strOff flags tryPos numSlots capsBase stackBase
                if matched = 1L then
                    let ms = int64 (load32i capsBase)
                    let me = int64 ((ptr<RegexCapture> capsBase .*-> fun c -> c.End) |> deref)
                    store32i (posBase + matchCount * 8L) (int32 ms) |> ignore
                    store32i (posBase + matchCount * 8L + 4L) (int32 me) |> ignore
                    matchCount <- matchCount + 1L
                    if isGlobal = 0L then tryPos <- sLen + 1L
                    elif me > ms then tryPos <- me
                    else tryPos <- me + 1L
                else tryPos <- tryPos + 1L

            // Build result array of Smi pairs: [Smi(start0), Smi(end0), Smi(start1), Smi(end1), ...]
            let arrLen = matchCount * 2L
            let resultArr = Arr.create arrLen
            let totalBytes = 8L + arrLen * 4L
            let aligned = (totalBytes + 7L) &&& -8L
            allocPtrSet (resultArr + aligned) |> ignore
            let mutable mi = 0L
            while mi < matchCount do
                let ms = int64 ((ptr<RegexCapture> (posBase + mi * 8L) .*-> fun c -> c.Start) |> deref)
                let me = int64 ((ptr<RegexCapture> (posBase + mi * 8L) .*-> fun c -> c.End) |> deref)
                Arr.set resultArr (mi * 2L) (Val (int32 (ms * 2L + 1L)))  // Smi encoding
                Arr.set resultArr (mi * 2L + 1L) (Val (int32 (me * 2L + 1L)))  // Smi encoding
                mi <- mi + 1L
            toOffset resultArr
        @>

        // =========================================================================
        // Suspension (docs/SUSPENSION-DESIGN.md): save the frame of a baseline
        // activation. Called from BaselineV4 through the 3-argument builtin-call
        // word, which pushes act, site and operand above the live eval slots,
        // then publishes a B4 descriptor. The caller remains on the stack
        // throughout the save; the save set is precisely its stack roots minus
        // those three arguments. The detached saved array is
        //   [evalCount, eval slots..., env, local roots...]
        // and is stored into the activation together with the suspension site.
        // Returns the operand (the value the activation suspends with).
        //
        // The array is allocated first: an allocation may collect, and the
        // collector rewrites the original frame slots. Read their values only
        // after allocating, never from stale argument registers.
        // =========================================================================
        let coroFrameSlot = Js.QuoteLang.CoroutineLayout.frame
        let coroStateSlot = Js.QuoteLang.CoroutineLayout.state
        let coroKindSlot = Js.QuoteLang.CoroutineLayout.suspendKind
        let coroKindStart = int32 Js.QuoteLang.CoroutineLayout.kindStart
        let coroKindYield = int32 Js.QuoteLang.CoroutineLayout.kindYield
        define "coro_save_frame" <@ fun (_act: Val) (_site: Val) (_operand: Val) ->
            let rootBase = load64i (contextBase() + ContextOffsets.GcRootSpillBase)
            let fp = load64i (rootBase + BaselineFrame.FramePointerOffset)
            let slots = load64i (fp + int64 BaselineFrame.EvalBaseDisp)
            let evalCount = (load64i (rootBase + BaselineFrame.EvalEndOffset) - slots) / 8L - 3L
            let rootCount = load64i (fp + int64 BaselineFrame.LocalCountDisp)
            let total = evalCount + 1L + rootCount
            let a = Arr.create (total + 1L)
            Arr.set a 0L (mkSmi (int32 evalCount))
            let mutable i = 0L
            while i < evalCount do
                Arr.set a (1L + i) (load32i (slots + i * 8L))
                i <- i + 1L
            Arr.set a (1L + evalCount) (load32i (fp + int64 BaselineFrame.EnvDisp))
            let table = load64i (fp + int64 BaselineFrame.LocalTableDisp)
            let mutable j = 0L
            while j < rootCount do
                let disp = signExtend32 (int64 (load32int (table + 4L * j)))
                Arr.set a (2L + evalCount + j) (load32i (fp + disp))
                j <- j + 1L
            let frame = Arr.finish a
            let act = Arr.open_ (load32i (slots + evalCount * 8L))
            Arr.set act coroFrameSlot frame
            let site = load32i (slots + (evalCount + 1L) * 8L)
            Arr.set act coroStateSlot site
            Arr.set act coroKindSlot (if site = mkSmi 0 then mkSmi coroKindStart else mkSmi coroKindYield)
            load32i (slots + (evalCount + 2L) * 8L)
        @>

        // =========================================================================
        // Math builtins (IEEE 754 bit manipulation in QuoteLang)
        // =========================================================================

        // Math.abs: clear sign bit for HeapNumber, negate-if-negative for Smi
        define "math_abs" <@ fun (x: Val) ->
            let tag = int32 x &&& 7
            if tag = 1 then
                // Smi: decode, abs, re-encode
                let n = decodeSmi x
                if n < 0 then mkSmi (0 - n) else x
            elif tag = 0 && int32 x <> 0 then
                let absX = toAbsolute x
                let heapTag = load8i absX
                if heapTag = 0L then  // HeapNumber
                    let bits = Num.bits absX
                    // Avoid reallocating already-positive heap numbers; callers may
                    // immediately compare the result and should keep the stable value.
                    if (bits &&& 0x8000000000000000L) = 0L then x
                    else Num.create (bits &&& 0x7FFFFFFFFFFFFFFFL)
                else x
            else x
        @>

        // Math.floor: round towards negative infinity
        // Smi → identity (already integer)
        // HeapNumber → IEEE 754 bit manipulation
        define "math_floor" <@ fun (x: Val) ->
            let tag = int32 x &&& 7
            if tag = 1 then x  // Smi is already integer
            elif tag = 0 && int32 x <> 0 then
                let absX = toAbsolute x
                let heapTag = load8i absX
                if heapTag = 0L then  // HeapNumber
                    let bits = Num.bits absX
                    let exp = (bits >>> 52) &&& 0x7FFL
                    let sign = (bits >>> 63) &&& 1L
                    let unbiased = exp - 1023L
                    let fullMan = (1L <<< 52) ||| (bits &&& 0x000FFFFFFFFFFFFFL)
                    if exp = 0x7FFL then x  // NaN/Inf: return as-is
                    elif unbiased >= 52L then
                        // Large integer: already exact, return as-is (heap number)
                        x
                    elif unbiased < 0L then
                        // |value| < 1
                        if sign = 0L then mkSmi 0  // positive: floor → 0
                        else mkSmi (0 - 1)  // negative: floor → -1
                    else
                        // Has integer part: extract it
                        let fracBits = 52L - unbiased
                        let fracMask = (1L <<< int fracBits) - 1L
                        let hasFrac = (bits &&& fracMask) <> 0L
                        let intPart = fullMan >>> int fracBits
                        let intVal = if sign = 1L then
                                        if hasFrac then 0L - intPart - 1L
                                        else 0L - intPart
                                     else intPart
                        // Check if result fits in SMI range (29-bit signed)
                        if intVal > 268435455L || intVal < -268435456L then
                            // Too large for SMI: strip fractional bits and return heap float
                            if sign = 1L && hasFrac then
                                Num.create (FloatI.fromInt intVal)
                            else
                                Num.create (bits &&& ~~~fracMask)
                        else
                            mkSmi (int32 intVal)
                else x
            else x
        @>

        // Math.ceil: round towards positive infinity
        define "math_ceil" <@ fun (x: Val) ->
            let tag = int32 x &&& 7
            if tag = 1 then x  // Smi is already integer
            elif tag = 0 && int32 x <> 0 then
                let absX = toAbsolute x
                let heapTag = load8i absX
                if heapTag = 0L then  // HeapNumber
                    let bits = Num.bits absX
                    let exp = (bits >>> 52) &&& 0x7FFL
                    let sign = (bits >>> 63) &&& 1L
                    let unbiased = exp - 1023L
                    let fullMan = (1L <<< 52) ||| (bits &&& 0x000FFFFFFFFFFFFFL)
                    if exp = 0x7FFL then x  // NaN/Inf
                    elif unbiased >= 52L then
                        // Large integer: already exact, return as-is
                        x
                    elif unbiased < 0L then
                        if sign <> 0L then mkSmi 0  // negative: ceil → 0
                        else mkSmi 1  // positive: ceil → 1
                    else
                        let fracBits = 52L - unbiased
                        let fracMask = (1L <<< int fracBits) - 1L
                        let hasFrac = (bits &&& fracMask) <> 0L
                        let intPart = fullMan >>> int fracBits
                        let intVal = if sign = 1L then 0L - intPart
                                     else if hasFrac then intPart + 1L
                                     else intPart
                        if intVal > 268435455L || intVal < -268435456L then
                            Num.create (FloatI.fromInt intVal)
                        else
                            mkSmi (int32 intVal)
                else x
            else x
        @>

        // Math.round: round to nearest integer (ties to +Infinity)
        define "math_round" <@ fun (x: Val) ->
            let tag = int32 x &&& 7
            if tag = 1 then x  // Smi is already integer
            elif tag = 0 && int32 x <> 0 then
                let absX = toAbsolute x
                let heapTag = load8i absX
                if heapTag = 0L then  // HeapNumber
                    let bits = Num.bits absX
                    let exp = (bits >>> 52) &&& 0x7FFL
                    let sign = (bits >>> 63) &&& 1L
                    let unbiased = exp - 1023L
                    let fullMan = (1L <<< 52) ||| (bits &&& 0x000FFFFFFFFFFFFFL)
                    if exp = 0x7FFL then x  // NaN/Inf
                    elif unbiased >= 52L then
                        // Large integer: already exact, return as-is
                        x
                    elif unbiased < -1L then
                        // |value| < 0.5 → 0, and -0 for a negative value (or -0 itself).
                        if sign = 0L then mkSmi 0 else Num.create 0x8000000000000000L
                    elif unbiased = -1L then
                        if sign = 0L then mkSmi 1  // positive 0.5-1 → 1
                        // -0.5 → -0; (-1, -0.5) → -1
                        elif (bits &&& 0x000FFFFFFFFFFFFFL) = 0L then Num.create 0x8000000000000000L
                        else mkSmi -1
                    else
                        let fracBits = 52L - unbiased
                        let fracMask = (1L <<< int fracBits) - 1L
                        let halfBit = 1L <<< (int fracBits - 1)
                        let frac = bits &&& fracMask
                        let intPart = fullMan >>> int fracBits
                        let intVal = if sign = 0L then
                                        if frac >= halfBit then intPart + 1L
                                        else intPart
                                     else
                                        if frac > halfBit then 0L - intPart - 1L
                                        else 0L - intPart
                        if intVal > 268435455L || intVal < -268435456L then
                            Num.create (FloatI.fromInt intVal)
                        else
                            mkSmi (int32 intVal)
                else x
            else x
        @>

        // =========================================================================
        // Math builtins using Float intrinsics (SSE/libm)
        // =========================================================================

        // Math.sqrt: square root via SSE sqrtsd
        define "math_sqrt" <@ fun (x: Val) ->
            let tag = int32 x &&& 7
            if tag = 1 then
                let n = decodeSmi x
                Num.create (FloatI.sqrt (FloatI.fromInt n))
            elif tag = 0 && int32 x <> 0 then
                let absX = toAbsolute x
                if load8i absX = 0L then
                    Num.create (FloatI.sqrt (Num.bits absX))
                else x
            else x
        @>

        // Math.sin
        define "math_sin" <@ fun (x: Val) ->
            let tag = int32 x &&& 7
            if tag = 1 then
                let n = decodeSmi x
                Num.create (FloatI.sin (FloatI.fromInt n))
            elif tag = 0 && int32 x <> 0 then
                let absX = toAbsolute x
                if load8i absX = 0L then
                    Num.create (FloatI.sin (Num.bits absX))
                else x
            else x
        @>

        // Math.cos
        define "math_cos" <@ fun (x: Val) ->
            let tag = int32 x &&& 7
            if tag = 1 then
                let n = decodeSmi x
                Num.create (FloatI.cos (FloatI.fromInt n))
            elif tag = 0 && int32 x <> 0 then
                let absX = toAbsolute x
                if load8i absX = 0L then
                    Num.create (FloatI.cos (Num.bits absX))
                else x
            else x
        @>

        // Math.tan
        define "math_tan" <@ fun (x: Val) ->
            let tag = int32 x &&& 7
            if tag = 1 then
                let n = decodeSmi x
                Num.create (FloatI.tan (FloatI.fromInt n))
            elif tag = 0 && int32 x <> 0 then
                let absX = toAbsolute x
                if load8i absX = 0L then
                    Num.create (FloatI.tan (Num.bits absX))
                else x
            else x
        @>

        // Math.log (natural)
        define "math_log" <@ fun (x: Val) ->
            let tag = int32 x &&& 7
            if tag = 1 then
                let n = decodeSmi x
                Num.create (FloatI.log (FloatI.fromInt n))
            elif tag = 0 && int32 x <> 0 then
                let absX = toAbsolute x
                if load8i absX = 0L then
                    Num.create (FloatI.log (Num.bits absX))
                else x
            else x
        @>

        // Math.log2
        define "math_log2" <@ fun (x: Val) ->
            let tag = int32 x &&& 7
            if tag = 1 then
                let n = decodeSmi x
                Num.create (FloatI.log2 (FloatI.fromInt n))
            elif tag = 0 && int32 x <> 0 then
                let absX = toAbsolute x
                if load8i absX = 0L then
                    Num.create (FloatI.log2 (Num.bits absX))
                else x
            else x
        @>

        // Math.log10
        define "math_log10" <@ fun (x: Val) ->
            let tag = int32 x &&& 7
            if tag = 1 then
                let n = decodeSmi x
                Num.create (FloatI.log10 (FloatI.fromInt n))
            elif tag = 0 && int32 x <> 0 then
                let absX = toAbsolute x
                if load8i absX = 0L then
                    Num.create (FloatI.log10 (Num.bits absX))
                else x
            else x
        @>

        // Math.exp
        define "math_exp" <@ fun (x: Val) ->
            let tag = int32 x &&& 7
            if tag = 1 then
                let n = decodeSmi x
                Num.create (FloatI.exp (FloatI.fromInt n))
            elif tag = 0 && int32 x <> 0 then
                let absX = toAbsolute x
                if load8i absX = 0L then
                    Num.create (FloatI.exp (Num.bits absX))
                else x
            else x
        @>

        // Math.cbrt
        define "math_cbrt" <@ fun (x: Val) ->
            let tag = int32 x &&& 7
            if tag = 1 then
                let n = decodeSmi x
                Num.create (FloatI.cbrt (FloatI.fromInt n))
            elif tag = 0 && int32 x <> 0 then
                let absX = toAbsolute x
                if load8i absX = 0L then
                    Num.create (FloatI.cbrt (Num.bits absX))
                else x
            else x
        @>

        // Math.pow (binary)
        define "math_pow" <@ fun (x: Val) (y: Val) ->
            let xTag = int32 x &&& 7
            let yTag = int32 y &&& 7
            let xBits =
                if xTag = 1 then FloatI.fromInt (decodeSmi x)
                elif xTag = 0 && int32 x <> 0 then
                    let absX = toAbsolute x
                    if load8i absX = 0L then Num.bits absX else 0L
                else 0L
            let yBits =
                if yTag = 1 then FloatI.fromInt (decodeSmi y)
                elif yTag = 0 && int32 y <> 0 then
                    let absY = toAbsolute y
                    if load8i absY = 0L then Num.bits absY else 0L
                else 0L
            Num.create (FloatI.pow xBits yBits)
        @>

        // Math.atan2 (binary)
        define "math_atan2" <@ fun (y: Val) (x: Val) ->
            let yTag = int32 y &&& 7
            let xTag = int32 x &&& 7
            let yBits =
                if yTag = 1 then FloatI.fromInt (decodeSmi y)
                elif yTag = 0 && int32 y <> 0 then
                    let absY = toAbsolute y
                    if load8i absY = 0L then Num.bits absY else 0L
                else 0L
            let xBits =
                if xTag = 1 then FloatI.fromInt (decodeSmi x)
                elif xTag = 0 && int32 x <> 0 then
                    let absX = toAbsolute x
                    if load8i absX = 0L then Num.bits absX else 0L
                else 0L
            Num.create (FloatI.atan2 yBits xBits)
        @>

        // Math.hypot (binary)
        define "math_hypot" <@ fun (a: Val) (b: Val) ->
            let aTag = int32 a &&& 7
            let bTag = int32 b &&& 7
            let aBits =
                if aTag = 1 then FloatI.fromInt (decodeSmi a)
                elif aTag = 0 && int32 a <> 0 then
                    let absA = toAbsolute a
                    if load8i absA = 0L then Num.bits absA else 0L
                else 0L
            let bBits =
                if bTag = 1 then FloatI.fromInt (decodeSmi b)
                elif bTag = 0 && int32 b <> 0 then
                    let absB = toAbsolute b
                    if load8i absB = 0L then Num.bits absB else 0L
                else 0L
            Num.create (FloatI.hypot aBits bBits)
        @>

        // Math.asin (unary)
        define "math_asin" <@ fun (x: Val) ->
            let tag = int32 x &&& 7
            if tag = 1 then
                let n = decodeSmi x
                Num.create (FloatI.asin (FloatI.fromInt n))
            elif tag = 0 && int32 x <> 0 then
                let absX = toAbsolute x
                if load8i absX = 0L then
                    Num.create (FloatI.asin (Num.bits absX))
                else x
            else x
        @>

        // Math.acos (unary)
        define "math_acos" <@ fun (x: Val) ->
            let tag = int32 x &&& 7
            if tag = 1 then
                let n = decodeSmi x
                Num.create (FloatI.acos (FloatI.fromInt n))
            elif tag = 0 && int32 x <> 0 then
                let absX = toAbsolute x
                if load8i absX = 0L then
                    Num.create (FloatI.acos (Num.bits absX))
                else x
            else x
        @>

        // Math.atan (unary)
        define "math_atan" <@ fun (x: Val) ->
            let tag = int32 x &&& 7
            if tag = 1 then
                let n = decodeSmi x
                Num.create (FloatI.atan (FloatI.fromInt n))
            elif tag = 0 && int32 x <> 0 then
                let absX = toAbsolute x
                if load8i absX = 0L then
                    Num.create (FloatI.atan (Num.bits absX))
                else x
            else x
        @>

        // Math.sinh (unary)
        define "math_sinh" <@ fun (x: Val) ->
            let tag = int32 x &&& 7
            if tag = 1 then
                let n = decodeSmi x
                Num.create (FloatI.sinh (FloatI.fromInt n))
            elif tag = 0 && int32 x <> 0 then
                let absX = toAbsolute x
                if load8i absX = 0L then
                    Num.create (FloatI.sinh (Num.bits absX))
                else x
            else x
        @>

        // Math.cosh (unary)
        define "math_cosh" <@ fun (x: Val) ->
            let tag = int32 x &&& 7
            if tag = 1 then
                let n = decodeSmi x
                Num.create (FloatI.cosh (FloatI.fromInt n))
            elif tag = 0 && int32 x <> 0 then
                let absX = toAbsolute x
                if load8i absX = 0L then
                    Num.create (FloatI.cosh (Num.bits absX))
                else x
            else x
        @>

        // Math.tanh (unary)
        define "math_tanh" <@ fun (x: Val) ->
            let tag = int32 x &&& 7
            if tag = 1 then
                let n = decodeSmi x
                Num.create (FloatI.tanh (FloatI.fromInt n))
            elif tag = 0 && int32 x <> 0 then
                let absX = toAbsolute x
                if load8i absX = 0L then
                    Num.create (FloatI.tanh (Num.bits absX))
                else x
            else x
        @>

        // Math.log1p (unary)
        define "math_log1p" <@ fun (x: Val) ->
            let tag = int32 x &&& 7
            if tag = 1 then
                let n = decodeSmi x
                Num.create (FloatI.log1p (FloatI.fromInt n))
            elif tag = 0 && int32 x <> 0 then
                let absX = toAbsolute x
                if load8i absX = 0L then
                    Num.create (FloatI.log1p (Num.bits absX))
                else x
            else x
        @>

        // Math.expm1 (unary)
        define "math_expm1" <@ fun (x: Val) ->
            let tag = int32 x &&& 7
            if tag = 1 then
                let n = decodeSmi x
                Num.create (FloatI.expm1 (FloatI.fromInt n))
            elif tag = 0 && int32 x <> 0 then
                let absX = toAbsolute x
                if load8i absX = 0L then
                    Num.create (FloatI.expm1 (Num.bits absX))
                else x
            else x
        @>

        // Math.asinh (unary)
        define "math_asinh" <@ fun (x: Val) ->
            let tag = int32 x &&& 7
            if tag = 1 then
                let n = decodeSmi x
                Num.create (FloatI.asinh (FloatI.fromInt n))
            elif tag = 0 && int32 x <> 0 then
                let absX = toAbsolute x
                if load8i absX = 0L then
                    Num.create (FloatI.asinh (Num.bits absX))
                else x
            else x
        @>

        // Math.acosh (unary)
        define "math_acosh" <@ fun (x: Val) ->
            let tag = int32 x &&& 7
            if tag = 1 then
                let n = decodeSmi x
                Num.create (FloatI.acosh (FloatI.fromInt n))
            elif tag = 0 && int32 x <> 0 then
                let absX = toAbsolute x
                if load8i absX = 0L then
                    Num.create (FloatI.acosh (Num.bits absX))
                else x
            else x
        @>

        // Math.atanh (unary)
        define "math_atanh" <@ fun (x: Val) ->
            let tag = int32 x &&& 7
            if tag = 1 then
                let n = decodeSmi x
                Num.create (FloatI.atanh (FloatI.fromInt n))
            elif tag = 0 && int32 x <> 0 then
                let absX = toAbsolute x
                if load8i absX = 0L then
                    Num.create (FloatI.atanh (Num.bits absX))
                else x
            else x
        @>

        // Math.clz32 — count leading zeros of 32-bit integer
        define "math_clz32" <@ fun (x: Val) ->
            let tag = int32 x &&& 7
            let n =
                if tag = 1 then decodeSmi x
                elif tag = 0 && int32 x <> 0 then
                    let absX = toAbsolute x
                    if load8i absX = 0L then int32 (FloatI.toInt (Num.bits absX)) else 0
                else 0
            // Count leading zeros of lower 32 bits
            if n = 0 then mkSmi 32
            elif n < 0 then mkSmi 0  // bit 31 is set
            else
                let mutable count = 1  // bit 31 is 0
                let mutable v = n
                if v >= 0 && v < 0x10000 then count <- count + 16; v <- v <<< 16
                if v >= 0 && v < 0x1000000 then count <- count + 8; v <- v <<< 8
                if v >= 0 && v < 0x10000000 then count <- count + 4; v <- v <<< 4
                if v >= 0 && v < 0x40000000 then count <- count + 2; v <- v <<< 2
                if v < 0 then count <- count - 1
                mkSmi count
        @>

        // Math.imul — 32-bit integer multiply
        define "math_imul" <@ fun (a: Val) (b: Val) ->
            let aTag = int32 a &&& 7
            let bTag = int32 b &&& 7
            let aVal =
                if aTag = 1 then decodeSmi a
                elif aTag = 0 && int32 a <> 0 then
                    let absA = toAbsolute a
                    if load8i absA = 0L then int32 (FloatI.toInt (Num.bits absA)) else 0
                else 0
            let bVal =
                if bTag = 1 then decodeSmi b
                elif bTag = 0 && int32 b <> 0 then
                    let absB = toAbsolute b
                    if load8i absB = 0L then int32 (FloatI.toInt (Num.bits absB)) else 0
                else 0
            // Sign-extend the low 32 bits before choosing the JS number representation.
            let result = ((int64 aVal * int64 bVal) <<< 32) >>> 32
            if result >= -268435456L && result <= 268435455L then
                mkSmi (int32 result)
            else
                Num.create (FloatI.fromInt result)
        @>

        // =========================================================================
        // Object method builtins
        // =========================================================================

        // Boundary cleanup stub for JS-visible placeholders that intentionally
        // have no implementation in the JIT runtime. The function is JIT-native,
        // avoiding managed callbacks that can inspect JIT heap values.
        define "jit_noop_stub" <@ fun () ->
            3
        @>

        let arrayBufferDataHiddenSlot = Js.QuoteLang.JsHeap.HiddenSlot.arrayBufferData
        let arrayBufferHostChainHiddenSlot = Js.QuoteLang.JsHeap.HiddenSlot.arrayBufferHostChain
        let arrayBufferHostOffsetHiddenSlot = Js.QuoteLang.JsHeap.HiddenSlot.arrayBufferHostOffset
        let arrayBufferHostLengthHiddenSlot = Js.QuoteLang.JsHeap.HiddenSlot.arrayBufferHostLength
        let typedArrayBytesPerElementHiddenSlot = Js.QuoteLang.JsHeap.HiddenSlot.typedArrayBytesPerElement
        let typedArrayToStringTagHiddenSlot = Js.QuoteLang.JsHeap.HiddenSlot.typedArrayToStringTag
        let proxyShapeIdToString = int64 Js.Object.Shape.registry.ProxyShape.Id

        // Object.prototype.toString: return "[object Type]" string literal
        define "method_obj_toString" <@ fun (obj: Val) ->
            let normalizeHeapBitsLocal (bits: Val) =
                if (int32 bits &&& 7) <> 0 || int32 bits = 0 then
                    bits
                else
                    let mutable abs = toAbsolute bits
                    let mutable heapTag = load8i abs
                    while heapTag = 7L do
                        let fwd = load32i (abs + 4L)
                        abs <- toAbsolute fwd
                        heapTag <- load8i abs
                    Val (int32 (heapRef abs))
            let heapTagOf (bits: Val) =
                if (int32 bits &&& 7) <> 0 || int32 bits = 0 then
                    -1L
                else
                    let mutable abs = toAbsolute bits
                    let mutable heapTag = load8i abs
                    while heapTag = 7L do
                        let fwd = load32i (abs + 4L)
                        abs <- toAbsolute fwd
                    heapTag <- load8i abs
                    heapTag
            let hiddenShapeSlotIndex (shapeId: int64) (targetSlotId: int64) =
                let shapeCount = hiddenShapeCountPtr() |> deref
                let mutable cur = shapeId
                let mutable found = -1L
                while found < 0L && cur <> 0L && cur <> HiddenShapeLayout.EmptyShapeId && ((cur >>> 8) < shapeCount) do
                    let entry = hiddenShapeEntry cur
                    let entrySlot = (entry .*-> fun e -> e.SlotId) |> deref
                    if entrySlot = targetSlotId then
                        found <- (entry .*-> fun e -> e.DenseIndex) |> deref
                    else
                        cur <- (entry .*-> fun e -> e.ParentShapeId) |> deref
                found
            let hiddenSlotValue (abs: int64) (slotId: int64) =
                let objHdr = JsObject.header abs
                if int64 (JsObject.shapeId objHdr) = proxyShapeIdToString then
                    Val 3
                else
                    let hiddenRefSlot = JsObject.hiddenStorageSlot objHdr
                    let hiddenRef0 = (hiddenRefSlot .*-> fun slot -> slot.Value) |> deref
                    let hiddenRef = normalizeHeapBitsLocal (Val hiddenRef0)
                    if int32 hiddenRef <> hiddenRef0 then
                        (hiddenRefSlot .*-> fun slot -> slot.Value) *<- int32 hiddenRef
                    if slotId <= 0L || int32 hiddenRef = 0 || (int32 hiddenRef &&& 7) <> 0 then
                        Val 3
                    else
                        let hiddenAbs = toAbsolute hiddenRef
                        let storageHdr = JsObject.header hiddenAbs
                        let storageTag = int64 (JsObject.packed storageHdr &&& 0xFF)
                        if storageTag <> 2L then
                            Val 3
                        else
                            let denseIndex = hiddenShapeSlotIndex (int64 (JsObject.shapeId storageHdr)) slotId
                            if denseIndex < 0L || denseIndex >= JsObject.publicSlotCapacity storageHdr then
                                Val 3
                            else
                                let valueSlot = JsObject.slotPtr storageHdr denseIndex
                                let value0 = (valueSlot .*-> fun slot -> slot.Value) |> deref
                                let value = normalizeHeapBitsLocal (Val value0)
                                if int32 value <> value0 then
                                    (valueSlot .*-> fun slot -> slot.Value) *<- int32 value
                                value
            let typedArrayTag (abs: int64) =
                let elemBytesBits = hiddenSlotValue abs typedArrayBytesPerElementHiddenSlot
                if (int32 elemBytesBits &&& 7) <> 1 then
                    Val 0
                else
                    let elemBytes = int32 elemBytesBits >>> 3
                    if elemBytes <> 1 && elemBytes <> 2 && elemBytes <> 4 && elemBytes <> 8 then
                        Val 0
                    else
                        let tagBits = hiddenSlotValue abs typedArrayToStringTagHiddenSlot
                        if heapTagOf tagBits = 1L then tagBits else Val 0
            let arrayBufferTag (abs: int64) =
                let dataBits = hiddenSlotValue abs arrayBufferDataHiddenSlot
                let dataTag = heapTagOf dataBits
                if int32 dataBits = Js.Value.Tagged.jsNull || dataTag = 4L || dataTag = 13L then
                    Str.literal "[object ArrayBuffer]"
                else
                    let hostChainBits = hiddenSlotValue abs arrayBufferHostChainHiddenSlot
                    let hostOffsetBits = hiddenSlotValue abs arrayBufferHostOffsetHiddenSlot
                    let hostLengthBits = hiddenSlotValue abs arrayBufferHostLengthHiddenSlot
                    if (int32 hostChainBits &&& 7) = 1 && (int32 hostChainBits >>> 3) > 0
                       && (int32 hostOffsetBits &&& 7) = 1
                       && (int32 hostLengthBits &&& 7) = 1 then
                        Str.literal "[object ArrayBuffer]"
                    else
                        let descBits = hiddenSlotValue abs Js.QuoteLang.JsHeap.HiddenSlot.sharedBufferDesc
                        if heapTagOf descBits = 13L then
                            Str.literal "[object SharedArrayBuffer]"
                        else
                            Val 0
            let objectTag (abs: int64) =
                let typedTag = typedArrayTag abs
                if int32 typedTag <> 0 then
                    typedTag
                else
                    let arrayBufferTagBits = arrayBufferTag abs
                    if int32 arrayBufferTagBits <> 0 then
                        arrayBufferTagBits
                    elif hiddenSlotValue abs Js.QuoteLang.JsHeap.HiddenSlot.dataViewBrand = mkSmi 1 then
                        Str.literal "[object DataView]"
                    elif hiddenSlotValue abs Js.QuoteLang.JsHeap.HiddenSlot.errorData = mkSmi 1 then
                        Str.literal "[object Error]"
                    else Str.literal "[object Object]"
            let tag = int32 obj &&& 7
            if tag = 1 then Str.literal "[object Number]"
            elif tag = 2 then Str.literal "[object Null]"
            elif tag = 3 then Str.literal "[object Undefined]"
            elif tag = 4 then Str.literal "[object Boolean]"
            elif tag = 5 then Str.literal "[object Boolean]"
            elif tag = 6 then Str.literal "[object Symbol]"
            elif tag = 0 && int32 obj <> 0 then
                let mutable abs = toAbsolute obj
                let mutable heapTag = load8i abs
                while heapTag = 7L do
                    let fwd = load32i (abs + 4L)
                    abs <- toAbsolute fwd
                    heapTag <- load8i abs
                if heapTag = 0L then Str.literal "[object Number]"
                elif heapTag = 1L then Str.literal "[object String]"
                elif heapTag = 2L then objectTag abs
                elif heapTag = 3L then Str.literal "[object Function]"
                elif heapTag = 4L then Str.literal "[object Array]"
                elif heapTag = 6L then Str.literal "[object RegExp]"
                else Str.literal "[object Object]"
            else Str.literal "[object Undefined]"
        @>

        // =========================================================================
        // Symbol builtins
        // =========================================================================

        let symbolCtorAddrOffset = Js.Runtime.Context.ContextOffsets.SymbolCtorAddr
        let symbolProtoAddrOffset = Js.Runtime.Context.ContextOffsets.SymbolProtoAddr
        let symbolIteratorValueOffset = Js.Runtime.Context.ContextOffsets.SymbolIteratorValue
        let symbolToPrimitiveValueOffset = Js.Runtime.Context.ContextOffsets.SymbolToPrimitiveValue
        let symbolToStringTagValueOffset = Js.Runtime.Context.ContextOffsets.SymbolToStringTagValue
        let symbolHasInstanceValueOffset = Js.Runtime.Context.ContextOffsets.SymbolHasInstanceValue
        let typeErrorNullValueOffset = Js.Runtime.Context.ContextOffsets.TypeErrorNullValue
        let typeErrorUndefinedValueOffset = Js.Runtime.Context.ContextOffsets.TypeErrorUndefinedValue
        let rangeErrorValueOffset = Js.Runtime.Context.ContextOffsets.RangeErrorValue

        // Create a well-known symbol immediate: (id << 3) | 6
        define "symbol_wellknown" <@ fun (id: Val) ->
            let rawId = int32 id >>> 3  // decode Smi
            (int32 rawId <<< 3) ||| 6
        @>

        define "symbol_publish_context" <@ fun (ctor: Val) (proto: Val) (iterator: Val) (toPrimitive: Val) (toStringTag: Val) (hasInstance: Val) ->
            let ctx = contextBase()
            store64i (ctx + symbolCtorAddrOffset) (int64 ctor) |> ignore
            store64i (ctx + symbolProtoAddrOffset) (int64 proto) |> ignore
            store64i (ctx + symbolIteratorValueOffset) (int64 iterator) |> ignore
            store64i (ctx + symbolToPrimitiveValueOffset) (int64 toPrimitive) |> ignore
            store64i (ctx + symbolToStringTagValueOffset) (int64 toStringTag) |> ignore
            store64i (ctx + symbolHasInstanceValueOffset) (int64 hasInstance) |> ignore
            int64 ctor
        @>

        define "error_publish_context" <@ fun (typeErrorNullObj: Val) (typeErrorUndefinedObj: Val) (rangeErrorObj: Val) ->
            let ctx = contextBase()
            store64i (ctx + typeErrorNullValueOffset) (int64 typeErrorNullObj) |> ignore
            store64i (ctx + typeErrorUndefinedValueOffset) (int64 typeErrorUndefinedObj) |> ignore
            store64i (ctx + rangeErrorValueOffset) (int64 rangeErrorObj) |> ignore
            int64 typeErrorUndefinedObj
        @>

        define "runtime_scratch_root0" <@ fun () ->
            load64i (contextBase() + ContextOffsets.RuntimeScratchRoot0)
        @>

        define "runtime_scratch_root1" <@ fun () ->
            load64i (contextBase() + ContextOffsets.RuntimeScratchRoot1)
        @>

        define "runtime_scratch_root2" <@ fun () ->
            load64i (contextBase() + ContextOffsets.RuntimeScratchRoot2)
        @>

        define "runtime_scratch_root3" <@ fun () ->
            load64i (contextBase() + ContextOffsets.RuntimeScratchRoot3)
        @>

        // Convert a symbol to an internal property key string
        // Well-known symbols (tag 6) map to "@@N" where N is the symbol ID
        define "symbol_to_key" <@ fun (sym: Val) ->
            let tag = int32 sym &&& 7
            if tag = 6 then
                // Well-known symbol immediate: id = sym >>> 3
                let id = int32 sym >>> 3
                // Build "@@N" string: '@', '@', then digit(s)
                if id = 1 then Str.literal "@@1"
                elif id = 2 then Str.literal "@@2"
                elif id = 3 then Str.literal "@@3"
                elif id = 4 then Str.literal "@@4"
                else Str.literal "@@0"
            elif tag = 0 && int32 sym <> 0 then
                // Heap-allocated symbol: "@@s<id>", the id assigned by symbol_alloc (last
                // slot of the symbol's property array). Anything else that is not a symbol
                // (a string key) is passed through unchanged.
                let mutable symAbs = toAbsolute sym
                while load8i symAbs = 7L do
                    symAbs <- toAbsolute (load32i (symAbs + 4L))
                if load8i symAbs <> 5L then toOffset symAbs
                else
                let mutable n = (int64 (load32i (toAbsolute (load32i (symAbs + 8L)) + 64L))) >>> 3
                let mutable digitCount = 0L
                let mutable tmp = n
                if tmp = 0L then digitCount <- 1L
                else
                    while tmp > 0L do
                        digitCount <- digitCount + 1L
                        tmp <- tmp / 10L
                let newStr = Str.create (3L + digitCount)
                Str.set newStr 0L 64L  // '@'
                Str.set newStr 1L 64L  // '@'
                Str.set newStr 2L 115L // 's'
                let mutable pos = 3L + digitCount - 1L
                if n = 0L then
                    Str.set newStr 3L 48L  // '0'
                else
                    while n > 0L do
                        Str.set newStr pos (n % 10L + 48L)
                        n <- n / 10L
                        pos <- pos - 1L
                Str.finish newStr
            else
                Str.literal "@@0"
        @>


        // __ptr_to_string: convert any tagged value to a unique string key
        // Used for WeakMap/WeakSet where object identity is the key
        define "ptr_to_string" <@ fun (value: Val) ->
            // Treat raw bits as positive integer, convert to decimal string
            let mutable n = int64 value
            if n < 0L then n <- -n
            let mutable digitCount = 0L
            let mutable tmp = n
            if tmp = 0L then digitCount <- 1L
            else
                while tmp > 0L do
                    digitCount <- digitCount + 1L
                    tmp <- tmp / 10L
            let newStr = Str.create digitCount
            let mutable pos = digitCount - 1L
            if n = 0L then
                Str.set newStr 0L 48L  // '0'
            else
                while n > 0L do
                    Str.set newStr pos (n % 10L + 48L)
                    n <- n / 10L
                    pos <- pos - 1L
            Str.finish newStr
        @>

        // JSON parse/stringify are compiled in Builtins.fs so managed code does
        // not parse JSON text or materialize JS heap values.

        // __obj_tostring_tag: returns "[object Type]" based on runtime type
        // Used by Object.prototype.toString.call(x) pattern
        define "obj_tostring_tag" <@ fun (value: Val) ->
            let arrayBufferDataHiddenSlot = Js.QuoteLang.JsHeap.HiddenSlot.arrayBufferData
            let arrayBufferHostChainHiddenSlot = Js.QuoteLang.JsHeap.HiddenSlot.arrayBufferHostChain
            let arrayBufferHostOffsetHiddenSlot = Js.QuoteLang.JsHeap.HiddenSlot.arrayBufferHostOffset
            let arrayBufferHostLengthHiddenSlot = Js.QuoteLang.JsHeap.HiddenSlot.arrayBufferHostLength
            let typedArrayBytesPerElementHiddenSlot = Js.QuoteLang.JsHeap.HiddenSlot.typedArrayBytesPerElement
            let typedArrayToStringTagHiddenSlot = Js.QuoteLang.JsHeap.HiddenSlot.typedArrayToStringTag
            let normalizeHeapBitsLocal (bits: Val) =
                if (int32 bits &&& 7) <> 0 || int32 bits = 0 then
                    bits
                else
                    let mutable abs = toAbsolute bits
                    let mutable heapTag = load8i abs
                    while heapTag = 7L do
                        let fwd = load32i (abs + 4L)
                        abs <- toAbsolute fwd
                        heapTag <- load8i abs
                    Val (int32 (heapRef abs))
            let heapTagOf (bits: Val) =
                if (int32 bits &&& 7) <> 0 || int32 bits = 0 then
                    -1L
                else
                    let mutable abs = toAbsolute bits
                    let mutable heapTag = load8i abs
                    while heapTag = 7L do
                        let fwd = load32i (abs + 4L)
                        abs <- toAbsolute fwd
                        heapTag <- load8i abs
                    heapTag
            let hiddenShapeSlotIndex (shapeId: int64) (targetSlotId: int64) =
                let shapeCount = hiddenShapeCountPtr() |> deref
                let mutable cur = shapeId
                let mutable found = -1L
                while found < 0L && cur <> 0L && cur <> HiddenShapeLayout.EmptyShapeId && ((cur >>> 8) < shapeCount) do
                    let entry = hiddenShapeEntry cur
                    let entrySlot = (entry .*-> fun e -> e.SlotId) |> deref
                    if entrySlot = targetSlotId then
                        found <- (entry .*-> fun e -> e.DenseIndex) |> deref
                    else
                        cur <- (entry .*-> fun e -> e.ParentShapeId) |> deref
                found
            let hiddenSlotValue (abs: int64) (slotId: int64) =
                let objHdr = JsObject.header abs
                if int64 (JsObject.shapeId objHdr) = proxyShapeIdToString then
                    Val 3
                else
                    let hiddenRefSlot = JsObject.hiddenStorageSlot objHdr
                    let hiddenRef0 = (hiddenRefSlot .*-> fun slot -> slot.Value) |> deref
                    let hiddenRef = normalizeHeapBitsLocal (Val hiddenRef0)
                    if int32 hiddenRef <> hiddenRef0 then
                        (hiddenRefSlot .*-> fun slot -> slot.Value) *<- int32 hiddenRef
                    if slotId <= 0L || int32 hiddenRef = 0 || (int32 hiddenRef &&& 7) <> 0 then
                        Val 3
                    else
                        let hiddenAbs = toAbsolute hiddenRef
                        let storageHdr = JsObject.header hiddenAbs
                        let storageTag = int64 (JsObject.packed storageHdr &&& 0xFF)
                        if storageTag <> 2L then
                            Val 3
                        else
                            let denseIndex = hiddenShapeSlotIndex (int64 (JsObject.shapeId storageHdr)) slotId
                            if denseIndex < 0L || denseIndex >= JsObject.publicSlotCapacity storageHdr then
                                Val 3
                            else
                                let valueSlot = JsObject.slotPtr storageHdr denseIndex
                                let value0 = (valueSlot .*-> fun slot -> slot.Value) |> deref
                                let value = normalizeHeapBitsLocal (Val value0)
                                if int32 value <> value0 then
                                    (valueSlot .*-> fun slot -> slot.Value) *<- int32 value
                                value
            let typedArrayTag (abs: int64) =
                let elemBytesBits = hiddenSlotValue abs typedArrayBytesPerElementHiddenSlot
                if (int32 elemBytesBits &&& 7) <> 1 then
                    Val 0
                else
                    let elemBytes = int32 elemBytesBits >>> 3
                    if elemBytes <> 1 && elemBytes <> 2 && elemBytes <> 4 && elemBytes <> 8 then
                        Val 0
                    else
                        let tagBits = hiddenSlotValue abs typedArrayToStringTagHiddenSlot
                        if heapTagOf tagBits = 1L then tagBits else Val 0
            let arrayBufferTag (abs: int64) =
                let dataBits = hiddenSlotValue abs arrayBufferDataHiddenSlot
                let dataTag = heapTagOf dataBits
                if int32 dataBits = Js.Value.Tagged.jsNull || dataTag = 4L || dataTag = 13L then
                    Str.literal "[object ArrayBuffer]"
                else
                    let hostChainBits = hiddenSlotValue abs arrayBufferHostChainHiddenSlot
                    let hostOffsetBits = hiddenSlotValue abs arrayBufferHostOffsetHiddenSlot
                    let hostLengthBits = hiddenSlotValue abs arrayBufferHostLengthHiddenSlot
                    if (int32 hostChainBits &&& 7) = 1 && (int32 hostChainBits >>> 3) > 0
                       && (int32 hostOffsetBits &&& 7) = 1
                       && (int32 hostLengthBits &&& 7) = 1 then
                        Str.literal "[object ArrayBuffer]"
                    else
                        let descBits = hiddenSlotValue abs Js.QuoteLang.JsHeap.HiddenSlot.sharedBufferDesc
                        if heapTagOf descBits = 13L then
                            Str.literal "[object SharedArrayBuffer]"
                        else
                            Val 0
            let tag = int32 value &&& 7
            if tag = 1 then Str.literal "[object Number]"      // Smi
            elif tag = 2 then Str.literal "[object Null]"       // null
            elif tag = 3 then Str.literal "[object Undefined]"  // undefined
            elif tag = 4 then Str.literal "[object Boolean]"    // false
            elif tag = 5 then Str.literal "[object Boolean]"    // true
            elif tag = 6 then Str.literal "[object Symbol]"     // Symbol immediate
            elif tag = 0 && int32 value <> 0 then
                // A relocated object (an array that grew) leaves a forwarding header.
                let mutable abs = toAbsolute value
                while load8i abs = 7L do
                    abs <- toAbsolute (load32i (abs + 4L))
                let heapTag = load8i abs
                if heapTag = 0L then Str.literal "[object Number]"    // HeapNumber
                elif heapTag = 1L then Str.literal "[object String]"  // String
                elif heapTag = 2L then
                    let typedTag = typedArrayTag abs
                    if int32 typedTag <> 0 then
                        typedTag
                    else
                        let bufferTag = arrayBufferTag abs
                        if int32 bufferTag <> 0 then
                            bufferTag
                        elif hiddenSlotValue abs Js.QuoteLang.JsHeap.HiddenSlot.dataViewBrand = mkSmi 1 then
                            Str.literal "[object DataView]"
                        elif hiddenSlotValue abs Js.QuoteLang.JsHeap.HiddenSlot.errorData = mkSmi 1 then
                            Str.literal "[object Error]"
                        elif int32 (hiddenSlotValue abs Js.QuoteLang.JsHeap.HiddenSlot.dateMs) <> Js.Value.Tagged.jsUndefined then
                            Str.literal "[object Date]"
                        else Str.literal "[object Object]"
                elif heapTag = 3L then Str.literal "[object Function]" // Function
                elif heapTag = 4L then Str.literal "[object Array]"   // Array
                elif heapTag = 6L then Str.literal "[object RegExp]"  // RegExp
                else Str.literal "[object Object]"
            else Str.literal "[object Undefined]"  // null pointer
        @>

        // =========================================================================
        // Console output builtin
        // Writes a string to the console output ring buffer (flushed by host)
        // =========================================================================

        // console_log: takes a string Val, copies bytes to output buffer + newline
        define "console_log" <@ fun (str: Val) ->
            let ctx = contextBase()
            let bufBase = load64i (ctx + 176L)    // ConsoleOutputBase
            let mutable pos = load64i (ctx + 184L)  // ConsoleOutputPos
            let bufSize = 65536L
            let tag = int32 str &&& 7
            if tag = 0 && int32 str <> 0 then
                let s = Str.open_ str
                let len = Str.length s
                let mutable i = 0L
                while i < len && pos < bufSize - 2L do
                    store8i (bufBase + pos) (Str.get s i) |> ignore
                    pos <- pos + 1L
                    i <- i + 1L
            // Write newline
            if pos < bufSize - 1L then
                store8i (bufBase + pos) 10L |> ignore
                pos <- pos + 1L
            store64i (ctx + 184L) pos |> ignore  // Update ConsoleOutputPos
            3  // return undefined
        @>

        // console_log_val: takes any Val, converts to string, writes to output buffer
        // Used for values that aren't already strings (numbers, bools, etc.)
        define "console_log_val" <@ fun (value: Val) ->
            let ctx = contextBase()
            let bufBase = load64i (ctx + 176L)
            let mutable pos = load64i (ctx + 184L)
            let bufSize = 65536L
            let tag = int32 value &&& 7
            if tag = 1 then
                // Smi: write decimal number
                let raw = int64 (decodeSmi value)
                if raw = 0L then
                    if pos < bufSize - 1L then
                        store8i (bufBase + pos) 48L |> ignore  // '0'
                        pos <- pos + 1L
                else
                    let mutable n = raw
                    if n < 0L then
                        if pos < bufSize - 1L then
                            store8i (bufBase + pos) 45L |> ignore  // '-'
                            pos <- pos + 1L
                        n <- 0L - n
                    let mutable digitCount = 0L
                    let mutable tmp = n
                    while tmp > 0L do
                        digitCount <- digitCount + 1L
                        tmp <- tmp / 10L
                    let mutable dPos = pos + digitCount - 1L
                    tmp <- n
                    while tmp > 0L do
                        store8i (bufBase + dPos) (tmp % 10L + 48L) |> ignore
                        dPos <- dPos - 1L
                        tmp <- tmp / 10L
                    pos <- pos + digitCount
            elif tag = 5 then
                // true
                let mutable j = 0L
                while j < 4L && pos < bufSize - 1L do
                    let c = if j = 0L then 116L elif j = 1L then 114L elif j = 2L then 117L else 101L
                    store8i (bufBase + pos) c |> ignore
                    pos <- pos + 1L
                    j <- j + 1L
            elif tag = 4 then
                // false
                let mutable j = 0L
                while j < 5L && pos < bufSize - 1L do
                    let c = if j = 0L then 102L elif j = 1L then 97L elif j = 2L then 108L elif j = 3L then 115L else 101L
                    store8i (bufBase + pos) c |> ignore
                    pos <- pos + 1L
                    j <- j + 1L
            elif tag = 2 then
                // null
                let mutable j = 0L
                while j < 4L && pos < bufSize - 1L do
                    let c = if j = 0L then 110L elif j = 1L then 117L elif j = 2L then 108L else 108L
                    store8i (bufBase + pos) c |> ignore
                    pos <- pos + 1L
                    j <- j + 1L
            elif tag = 3 then
                // undefined
                let mutable j = 0L
                while j < 9L && pos < bufSize - 1L do
                    let c = if j = 0L then 117L elif j = 1L then 110L elif j = 2L then 100L elif j = 3L then 101L elif j = 4L then 102L elif j = 5L then 105L elif j = 6L then 110L elif j = 7L then 101L else 100L
                    store8i (bufBase + pos) c |> ignore
                    pos <- pos + 1L
                    j <- j + 1L
            elif tag = 0 && int32 value <> 0 then
                // Heap object: chase forwarding pointers before checking string/number tag.
                let mutable absV = toAbsolute value
                let mutable heapTag = load8i absV
                while heapTag = 7L do
                    absV <- toAbsolute (load32i (absV + 4L))
                    heapTag <- load8i absV
                if heapTag = 1L then
                    // String: encode UTF-16 code units as UTF-8
                    let len = Str.length absV
                    let mutable i = 0L
                    while i < len && pos < bufSize - 1L do
                        let cu = Str.get absV i
                        if cu < 0x80L then
                            store8i (bufBase + pos) cu |> ignore
                            pos <- pos + 1L
                        elif cu < 0x800L then
                            if pos + 1L < bufSize - 1L then
                                store8i (bufBase + pos) (0xC0L ||| (cu >>> 6)) |> ignore
                                store8i (bufBase + pos + 1L) (0x80L ||| (cu &&& 0x3FL)) |> ignore
                                pos <- pos + 2L
                            else
                                i <- len
                        elif cu >= 0xD800L && cu <= 0xDBFFL && i + 1L < len then
                            let cu2 = Str.get absV (i + 1L)
                            if cu2 >= 0xDC00L && cu2 <= 0xDFFFL then
                                if pos + 3L < bufSize - 1L then
                                    let cp = 0x10000L + (((cu - 0xD800L) <<< 10) ||| (cu2 - 0xDC00L))
                                    store8i (bufBase + pos) (0xF0L ||| (cp >>> 18)) |> ignore
                                    store8i (bufBase + pos + 1L) (0x80L ||| ((cp >>> 12) &&& 0x3FL)) |> ignore
                                    store8i (bufBase + pos + 2L) (0x80L ||| ((cp >>> 6) &&& 0x3FL)) |> ignore
                                    store8i (bufBase + pos + 3L) (0x80L ||| (cp &&& 0x3FL)) |> ignore
                                    pos <- pos + 4L
                                    i <- i + 1L
                                else
                                    i <- len
                            elif pos + 2L < bufSize - 1L then
                                store8i (bufBase + pos) 0xEFL |> ignore
                                store8i (bufBase + pos + 1L) 0xBFL |> ignore
                                store8i (bufBase + pos + 2L) 0xBDL |> ignore
                                pos <- pos + 3L
                            else
                                i <- len
                        elif cu >= 0xDC00L && cu <= 0xDFFFL then
                            if pos + 2L < bufSize - 1L then
                                store8i (bufBase + pos) 0xEFL |> ignore
                                store8i (bufBase + pos + 1L) 0xBFL |> ignore
                                store8i (bufBase + pos + 2L) 0xBDL |> ignore
                                pos <- pos + 3L
                            else
                                i <- len
                        else
                            if pos + 2L < bufSize - 1L then
                                store8i (bufBase + pos) (0xE0L ||| (cu >>> 12)) |> ignore
                                store8i (bufBase + pos + 1L) (0x80L ||| ((cu >>> 6) &&& 0x3FL)) |> ignore
                                store8i (bufBase + pos + 2L) (0x80L ||| (cu &&& 0x3FL)) |> ignore
                                pos <- pos + 3L
                            else
                                i <- len
                        i <- i + 1L
                elif heapTag = 0L then
                    // Number: the managed core formats it into its fixed buffer.
                    let len = callIndirect3 (load64i Js.QuoteLang.JsHeap.numFormatCellAddress) (Num.bits absV) 0L 0L
                    let mutable i = 0L
                    while i < len && pos < bufSize - 1L do
                        store8i (bufBase + pos) (load16i (Js.QuoteLang.JsHeap.numFormatTextAddress + i * 2L)) |> ignore
                        pos <- pos + 1L
                        i <- i + 1L
                else
                    // Object/Array/Function: write "[object]"
                    let mutable j = 0L
                    while j < 8L && pos < bufSize - 1L do
                        let c = if j = 0L then 91L elif j = 1L then 111L elif j = 2L then 98L elif j = 3L then 106L elif j = 4L then 101L elif j = 5L then 99L elif j = 6L then 116L else 93L
                        store8i (bufBase + pos) c |> ignore
                        pos <- pos + 1L
                        j <- j + 1L
            store64i (ctx + 184L) pos |> ignore
            3  // return undefined
        @>

        // console_log_space: write a single space to the output buffer
        define "console_log_space" <@ fun (dummy: Val) ->
            let ctx = contextBase()
            let bufBase = load64i (ctx + 176L)
            let pos = load64i (ctx + 184L)
            if pos < 65535L then
                store8i (bufBase + pos) 32L |> ignore  // ' '
                store64i (ctx + 184L) (pos + 1L) |> ignore
            3  // undefined
        @>

        // console_log_newline: write a newline to the output buffer
        define "console_log_newline" <@ fun (dummy: Val) ->
            let ctx = contextBase()
            let bufBase = load64i (ctx + 176L)
            let pos = load64i (ctx + 184L)
            if pos < 65535L then
                store8i (bufBase + pos) 10L |> ignore  // '\n'
                store64i (ctx + 184L) (pos + 1L) |> ignore
            3  // undefined
        @>

        // =========================================================================
        // Object.create / Object.getPrototypeOf builtins
        // =========================================================================

        let allocEndOffset = Js.Runtime.Context.ContextOffsets.AllocEnd

        // obj_create: create a new object with prototype set
        // proto is a Val (heap offset to prototype object, or null/undefined)
        let protoBaseShapeId = int32 (Js.Object.Shape.registry.ProtoBaseShape.Id)
        define "obj_create" <@ fun (proto: Val) ->
            // New layout: fixed 24-byte (8-aligned) object [packed][shapeId][props][dynMap][hidden]
            // + out-of-line props array. proto = props[0]. cap=16 initial.
            let cap = 16L
            let propsBytes = (4L + cap * 4L + 7L) &&& ~~~7L
            let totalBytes = 24L + propsBytes
            let objAddr0 = allocPtr()
            let objEnd0 = objAddr0 + totalBytes
            let allocEnd0 = load64i(contextBase() + allocEndOffset)
            let objAddr =
                if objEnd0 > allocEnd0 then
                    allocPtrSet objEnd0 |> ignore
                    allocPtr()
                else
                    objAddr0
            let objEnd = objAddr + totalBytes
            let propsAddr = objAddr + 24L
            store32i objAddr (int32 (Js.QuoteLang.TypedPtr.HeapTags.Object ||| (Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic <<< Js.QuoteLang.TypedPtr.HeapHeader.MagicShift) ||| (4L <<< Js.QuoteLang.TypedPtr.HeapHeader.SlotCountShift))) |> ignore   // gcSlotCount=4
            store32i (objAddr + 4L) protoBaseShapeId |> ignore                          // shape (HAS_PROTO)
            store32i (objAddr + 8L) (int32 (toOffset propsAddr)) |> ignore              // Props
            store32i (objAddr + 12L) 0 |> ignore                                        // DynMap
            store32i (objAddr + 16L) 0 |> ignore                                        // Hidden
            store32i (objAddr + Js.QuoteLang.TypedPtr.Offsets.ArrayCompanionCapacity) 0 |> ignore // private array-companion capacity
            store32i propsAddr (int32 (Js.QuoteLang.TypedPtr.HeapTags.Props ||| (Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic <<< Js.QuoteLang.TypedPtr.HeapHeader.MagicShift) ||| (cap <<< Js.QuoteLang.TypedPtr.HeapHeader.SlotCountShift))) |> ignore // props array header
            let mutable zi = 4L
            while zi < 4L + cap * 4L do
                store32i (propsAddr + zi) 0 |> ignore
                zi <- zi + 4L
            // props[0] = [[Prototype]]
            let protoTag = int32 proto &&& 7
            if protoTag = 0 && int32 proto <> 0 then
                store32i (propsAddr + 4L) (int32 proto) |> ignore
            else
                store32i (propsAddr + 4L) 2 |> ignore  // null
            allocPtrSet objEnd |> ignore
            toOffset objAddr
        @>

        // obj_create_default: create a new object with Object.prototype as __proto__
        // Used for {} literals where no explicit prototype is specified
        let objectProtoOffset = Js.Runtime.Context.ContextOffsets.ObjectProtoAddr
        define "obj_create_default" <@ fun (dummy: Val) ->
            let cap = 16L
            let propsBytes = (4L + cap * 4L + 7L) &&& ~~~7L
            let totalBytes = 24L + propsBytes
            let objAddr0 = allocPtr()
            let objEnd0 = objAddr0 + totalBytes
            let allocEnd0 = load64i(contextBase() + allocEndOffset)
            let objAddr =
                if objEnd0 > allocEnd0 then
                    allocPtrSet objEnd0 |> ignore
                    allocPtr()
                else
                    objAddr0
            let objEnd = objAddr + totalBytes
            let propsAddr = objAddr + 24L
            store32i objAddr (int32 (Js.QuoteLang.TypedPtr.HeapTags.Object ||| (Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic <<< Js.QuoteLang.TypedPtr.HeapHeader.MagicShift) ||| (4L <<< Js.QuoteLang.TypedPtr.HeapHeader.SlotCountShift))) |> ignore
            store32i (objAddr + 4L) protoBaseShapeId |> ignore
            store32i (objAddr + 8L) (int32 (toOffset propsAddr)) |> ignore
            store32i (objAddr + 12L) 0 |> ignore
            store32i (objAddr + 16L) 0 |> ignore
            store32i propsAddr (int32 (Js.QuoteLang.TypedPtr.HeapTags.Props ||| (Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic <<< Js.QuoteLang.TypedPtr.HeapHeader.MagicShift) ||| (cap <<< Js.QuoteLang.TypedPtr.HeapHeader.SlotCountShift))) |> ignore
            let mutable zi2 = 4L
            while zi2 < 4L + cap * 4L do
                store32i (propsAddr + zi2) 0 |> ignore
                zi2 <- zi2 + 4L
            // props[0] = Object.prototype from runtime context
            let objProto = load64i(contextBase() + objectProtoOffset)
            if objProto <> 0L then
                store32i (propsAddr + 4L) (int32 objProto) |> ignore
            else
                store32i (propsAddr + 4L) 2 |> ignore  // null until prelude sets it up
            allocPtrSet objEnd |> ignore
            toOffset objAddr
        @>

        // closure_create_nocaptures: allocate a function closure with no captures.
        // Layout matches BaselineV4 inline closure allocation:
        // [header:4][funcIdxSmi:4][companionSmi:4][nameVal:4]
        define "closure_create_nocaptures" <@ fun (funcIdxSmi: Val) (companionSmi: Val) (nameVal: Val) ->
            let objAddr0 = allocPtr()
            let objEnd0 = objAddr0 + 16L
            let allocEnd0 = load64i(contextBase() + allocEndOffset)
            let objAddr =
                if objEnd0 > allocEnd0 then
                    allocPtrSet objEnd0 |> ignore
                    allocPtr()
                else
                    objAddr0
            let objEnd = objAddr + 16L
            store32i objAddr (int32 (Js.QuoteLang.TypedPtr.HeapTags.Function ||| (Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic <<< Js.QuoteLang.TypedPtr.HeapHeader.MagicShift) ||| (3L <<< Js.QuoteLang.TypedPtr.HeapHeader.SlotCountShift))) |> ignore
            store32i (objAddr + 4L) (int32 funcIdxSmi) |> ignore
            store32i (objAddr + 8L) (int32 companionSmi) |> ignore
            store32i (objAddr + 12L) (int32 nameVal) |> ignore
            allocPtrSet objEnd |> ignore
            toOffset objAddr
        @>

        // closure_create3: allocate a function closure with three captured values.
        // Layout: [header:4][funcIdxSmi:4][companionSmi:4][nameVal:4][cap0:4][cap1:4][cap2:4]
        define "closure_create3" <@ fun (funcIdxSmi: Val) (companionSmi: Val) (nameVal: Val) (cap0: Val) (cap1: Val) (cap2: Val) ->
            store64i (contextBase() + closureRoot0Off) (int64 cap0) |> ignore
            store64i (contextBase() + closureRoot1Off) (int64 cap1) |> ignore
            store64i (contextBase() + closureRoot2Off) (int64 cap2) |> ignore
            let objAddr0 = allocPtr()
            let objEnd0 = objAddr0 + 32L
            let allocEnd0 = load64i(contextBase() + allocEndOffset)
            let objAddr =
                if objEnd0 > allocEnd0 then
                    allocPtrSet objEnd0 |> ignore
                    allocPtr()
                else
                    objAddr0
            let objEnd = objAddr + 32L
            store32i objAddr (int32 (Js.QuoteLang.TypedPtr.HeapTags.Function ||| (Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic <<< Js.QuoteLang.TypedPtr.HeapHeader.MagicShift) ||| (6L <<< Js.QuoteLang.TypedPtr.HeapHeader.SlotCountShift))) |> ignore
            store32i (objAddr + 4L) (int32 funcIdxSmi) |> ignore
            store32i (objAddr + 8L) (int32 companionSmi) |> ignore
            store32i (objAddr + 12L) (int32 nameVal) |> ignore
            store32i (objAddr + 16L) (int32 (load64i (contextBase() + closureRoot0Off))) |> ignore
            store32i (objAddr + 20L) (int32 (load64i (contextBase() + closureRoot1Off))) |> ignore
            store32i (objAddr + 24L) (int32 (load64i (contextBase() + closureRoot2Off))) |> ignore
            store32i (objAddr + 28L) 0 |> ignore
            allocPtrSet objEnd |> ignore
            toOffset objAddr
        @>

        define "closure_create1_val" <@ fun (funcIdxSmi: Val) (companionSmi: Val) (nameVal: Val) (cap0: Val) ->
            store64i (contextBase() + plainCtxValueOff) (int64 cap0) |> ignore
            let objAddr0 = allocPtr()
            let objEnd0 = objAddr0 + 24L
            let allocEnd0 = load64i(contextBase() + allocEndOffset)
            let objAddr =
                if objEnd0 > allocEnd0 then
                    allocPtrSet objEnd0 |> ignore
                    allocPtr()
                else
                    objAddr0
            let objEnd = objAddr + 24L
            store32i objAddr (int32 (Js.QuoteLang.TypedPtr.HeapTags.Function ||| (Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic <<< Js.QuoteLang.TypedPtr.HeapHeader.MagicShift) ||| (4L <<< Js.QuoteLang.TypedPtr.HeapHeader.SlotCountShift))) |> ignore
            store32i (objAddr + 4L) (int32 funcIdxSmi) |> ignore
            store32i (objAddr + 8L) (int32 companionSmi) |> ignore
            store32i (objAddr + 12L) (int32 nameVal) |> ignore
            store32i (objAddr + 16L) (int32 (load64i (contextBase() + plainCtxValueOff))) |> ignore
            store32i (objAddr + 20L) 0 |> ignore
            allocPtrSet objEnd |> ignore
            toOffset objAddr
        @>

        // closure_create6: allocate a function closure with six captured values.
        // Layout:
        // [header:4][funcIdxSmi:4][companionSmi:4][nameVal:4]
        // [cap0:4][cap1:4][cap2:4][cap3:4][cap4:4][cap5:4]
        define "closure_create6" <@ fun (funcIdxSmi: Val) (companionSmi: Val) (nameVal: Val) (cap0: Val) (cap1: Val) (cap2: Val) (cap3: Val) (cap4: Val) (cap5: Val) ->
            store64i (contextBase() + closureRoot0Off) (int64 cap0) |> ignore
            store64i (contextBase() + closureRoot1Off) (int64 cap1) |> ignore
            store64i (contextBase() + closureRoot2Off) (int64 cap2) |> ignore
            store64i (contextBase() + closureRoot3Off) (int64 cap3) |> ignore
            store64i (contextBase() + closureRoot4Off) (int64 cap4) |> ignore
            let objAddr0 = allocPtr()
            let objEnd0 = objAddr0 + 40L
            let allocEnd0 = load64i(contextBase() + allocEndOffset)
            let objAddr =
                if objEnd0 > allocEnd0 then
                    allocPtrSet objEnd0 |> ignore
                    allocPtr()
                else
                    objAddr0
            let objEnd = objAddr + 40L
            store32i objAddr (int32 (Js.QuoteLang.TypedPtr.HeapTags.Function ||| (Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic <<< Js.QuoteLang.TypedPtr.HeapHeader.MagicShift) ||| (9L <<< Js.QuoteLang.TypedPtr.HeapHeader.SlotCountShift))) |> ignore
            store32i (objAddr + 4L) (int32 funcIdxSmi) |> ignore
            store32i (objAddr + 8L) (int32 companionSmi) |> ignore
            store32i (objAddr + 12L) (int32 nameVal) |> ignore
            store32i (objAddr + 16L) (int32 (load64i (contextBase() + closureRoot0Off))) |> ignore
            store32i (objAddr + 20L) (int32 (load64i (contextBase() + closureRoot1Off))) |> ignore
            store32i (objAddr + 24L) (int32 (load64i (contextBase() + closureRoot2Off))) |> ignore
            store32i (objAddr + 28L) (int32 (load64i (contextBase() + closureRoot3Off))) |> ignore
            store32i (objAddr + 32L) (int32 (load64i (contextBase() + closureRoot4Off))) |> ignore
            store32i (objAddr + 36L) (int32 cap5) |> ignore
            allocPtrSet objEnd |> ignore
            toOffset objAddr
        @>

        // closure_create_env: allocate a function closure with an arbitrary flat env payload.
        // Layout:
        // [header:4][funcIdxSmi:4][companionSmi:4][nameVal:4][cap0:4]...[capN:4]
        define "closure_create_empty_env" <@ fun (funcIdxSmi: Val) (companionSmi: Val) (nameVal: Val) (capCountSmi: Val) ->
            let capCount = int64 (decodeSmi capCountSmi)
            let slotCount = 3L + capCount
            let objAddr0 = allocPtr()
            let rawEnd0 = objAddr0 + 16L + capCount * 4L
            let objEnd0 = (rawEnd0 + 7L) &&& -8L
            let allocEnd0 = load64i(contextBase() + allocEndOffset)
            let objAddr =
                if objEnd0 > allocEnd0 then
                    allocPtrSet objEnd0 |> ignore
                    allocPtr()
                else
                    objAddr0
            let rawEnd = objAddr + 16L + capCount * 4L
            let objEnd = (rawEnd + 7L) &&& -8L
            store32i objAddr (int32 (Js.QuoteLang.TypedPtr.HeapTags.Function ||| (Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic <<< Js.QuoteLang.TypedPtr.HeapHeader.MagicShift) ||| (slotCount <<< Js.QuoteLang.TypedPtr.HeapHeader.SlotCountShift))) |> ignore
            store32i (objAddr + 4L) (int32 funcIdxSmi) |> ignore
            store32i (objAddr + 8L) (int32 companionSmi) |> ignore
            store32i (objAddr + 12L) (int32 nameVal) |> ignore
            let mutable i = 0L
            while i < capCount do
                store32i (objAddr + 16L + i * 4L) 3 |> ignore
                i <- i + 1L
            allocPtrSet objEnd |> ignore
            toOffset objAddr
        @>

        define "closure_create_env" <@ fun (funcIdxSmi: Val) (companionSmi: Val) (nameVal: Val) (capsArr: Val) ->
            store64i (contextBase() + plainCtxValueOff) (int64 capsArr) |> ignore
            let caps = Arr.open_ (Val (int32 (load64i (contextBase() + plainCtxValueOff))))
            let capCount = Arr.length caps
            let slotCount = 3L + capCount
            let objAddr0 = allocPtr()
            let rawEnd0 = objAddr0 + 16L + capCount * 4L
            let objEnd0 = (rawEnd0 + 7L) &&& -8L
            let allocEnd0 = load64i(contextBase() + allocEndOffset)
            let objAddr =
                if objEnd0 > allocEnd0 then
                    allocPtrSet objEnd0 |> ignore
                    allocPtr()
                else
                    objAddr0
            let rawEnd = objAddr + 16L + capCount * 4L
            let objEnd = (rawEnd + 7L) &&& -8L
            store32i objAddr (int32 (Js.QuoteLang.TypedPtr.HeapTags.Function ||| (Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic <<< Js.QuoteLang.TypedPtr.HeapHeader.MagicShift) ||| (slotCount <<< Js.QuoteLang.TypedPtr.HeapHeader.SlotCountShift))) |> ignore
            store32i (objAddr + 4L) (int32 funcIdxSmi) |> ignore
            store32i (objAddr + 8L) (int32 companionSmi) |> ignore
            store32i (objAddr + 12L) (int32 nameVal) |> ignore
            let liveCaps = Arr.open_ (Val (int32 (load64i (contextBase() + plainCtxValueOff))))
            let mutable i = 0L
            while i < capCount do
                store32i (objAddr + 16L + i * 4L) (int32 (load32i (liveCaps + 8L + i * 4L))) |> ignore
                i <- i + 1L
            allocPtrSet objEnd |> ignore
            toOffset objAddr
        @>

        // box_create: allocate a tiny engine-private box object holding one value.
        // Layout: [header:4][pad:4][value:4][pad:4]
        define "box_create" <@ fun (value: Val) ->
            store64i (contextBase() + plainCtxValueOff) (int64 value) |> ignore
            let objAddr0 = allocPtr()
            let objEnd0 = objAddr0 + 16L
            let allocEnd0 = load64i(contextBase() + allocEndOffset)
            let objAddr =
                if objEnd0 > allocEnd0 then
                    allocPtrSet objEnd0 |> ignore
                    allocPtr()
                else
                    objAddr0
            let objEnd = objAddr + 16L
            store32i objAddr (int32 (Js.QuoteLang.TypedPtr.HeapTags.Object ||| (Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic <<< Js.QuoteLang.TypedPtr.HeapHeader.MagicShift) ||| (2L <<< Js.QuoteLang.TypedPtr.HeapHeader.SlotCountShift))) |> ignore
            store32i (objAddr + 4L) 0 |> ignore
            store32i (objAddr + 8L) (int32 (load64i (contextBase() + plainCtxValueOff))) |> ignore
            store32i (objAddr + 12L) 0 |> ignore
            allocPtrSet objEnd |> ignore
            toOffset objAddr
        @>

        // debug_slot0_raw: read raw slot 0 of a heap object
        define "debug_slot0_raw" <@ fun (obj: Val) ->
            let tag = int32 obj &&& 7
            if tag = 0 && int32 obj <> 0 then
                load32i (toAbsolute obj + 8L)
            else
                Val 0
        @>

        // symbol_alloc: allocate a Symbol object (heapTag=5, same shape system as objects)
        let symbolIdCounterOffset =
            Js.IR.RuntimeContextLayout.RuntimeContextHeapSlotsBase + Js.QuoteLang.JsHeap.RuntimeContextSlot.symbolIdCounter * 8L
        define "symbol_alloc" <@ fun (dummy: Val) ->
            let cap = 16L
            let objectBytes = 24L
            let propsBytes = (4L + cap * 4L + 7L) &&& ~~~7L
            let totalBytes = objectBytes + propsBytes
            let objAddr0 = allocPtr()
            let objEnd0 = objAddr0 + totalBytes
            let allocEnd0 = load64i(contextBase() + allocEndOffset)
            let objAddr =
                if objEnd0 > allocEnd0 then
                    allocPtrSet objEnd0 |> ignore
                    allocPtr()
                else
                    objAddr0
            let objEnd = objAddr + totalBytes
            let propsAddr = objAddr + objectBytes
            let objHdr = JsObject.header objAddr
            (objHdr .*-> fun h -> h.Packed) *<- int32 (Js.QuoteLang.TypedPtr.HeapTags.Symbol ||| (Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic <<< Js.QuoteLang.TypedPtr.HeapHeader.MagicShift) ||| (4L <<< Js.QuoteLang.TypedPtr.HeapHeader.SlotCountShift))
            (objHdr .*-> fun h -> h.ShapeId) *<- protoBaseShapeId
            JsObject.propsRefPtr objHdr *<- int32 (toOffset propsAddr)
            (objHdr .*-> fun h -> h.DynMap) *<- 0
            (objHdr .*-> fun h -> h.Hidden) *<- 0

            let propsHdr = JsPropsArray.header propsAddr
            (propsHdr .*-> fun h -> h.Packed) *<- uint32 (Js.QuoteLang.TypedPtr.HeapTags.Props ||| (Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic <<< Js.QuoteLang.TypedPtr.HeapHeader.MagicShift) ||| (cap <<< Js.QuoteLang.TypedPtr.HeapHeader.SlotCountShift))
            let slots = JsPropsArray.slots propsHdr cap
            let mutable zi = 0L
            while zi < cap do
                let slot = slots .@. zi
                (slot .*-> fun s -> s.Value) *<- 0
                zi <- zi + 1L

            // Identity for property keys: a monotonically increasing id (Smi) in the last
            // slot of the property array; the counter is a Smi in a runtime context heap
            // slot. Keys are "@@s<id>" (symbol_to_key, to_string, obj_get_by_val, js_in).
            let idCell = contextBase() + symbolIdCounterOffset
            let prevId = load64i idCell
            let nextId = (if (prevId &&& 7L) = 1L then prevId >>> 3 else 0L) + 1L
            store64i idCell ((nextId <<< 3) ||| 1L) |> ignore
            ((slots .@. 15L) .*-> fun s -> s.Value) *<- int32 ((nextId <<< 3) ||| 1L)

            // Slot 0 = active Symbol.prototype when installed; null during
            // early bootstrap before the QuoteLang Symbol surface is published.
            let proto = load64i (contextBase() + symbolProtoAddrOffset)
            let protoSlot = slots .@. 0L
            if proto <> 0L then
                (protoSlot .*-> fun s -> s.Value) *<- int32 proto
            else
                (protoSlot .*-> fun s -> s.Value) *<- 2
            allocPtrSet objEnd |> ignore
            toOffset objAddr
        @>

        // Private inline Proxy layout; ordinary object fields must not be read
        // from it. Nine traced words cover the hidden-storage slot at +36.
        // Slots: [0]=null, [1]=target, [2]=handler, [3..6]=legacy traps, [7]=hiddenStorage.
        let proxyShapeId = int32 (Js.Object.Shape.registry.ProxyShape.Id)

        define "proxy_create" <@ fun (target: Val) (handler: Val) ->
            let objAddr0 = allocPtr()
            let objEnd0 = objAddr0 + 40L
            let allocEnd0 = load64i(contextBase() + allocEndOffset)
            let objAddr =
                if objEnd0 > allocEnd0 then
                    allocPtrSet objEnd0 |> ignore
                    allocPtr()
                else
                    objAddr0
            let objEnd = objAddr + 40L
            store32i objAddr (int32 (Js.QuoteLang.TypedPtr.HeapTags.Object ||| (Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic <<< Js.QuoteLang.TypedPtr.HeapHeader.MagicShift) ||| (9L <<< Js.QuoteLang.TypedPtr.HeapHeader.SlotCountShift))) |> ignore
            store32i (objAddr + 4L) proxyShapeId |> ignore
            store32i (objAddr + 8L) 2 |> ignore
            store32i (objAddr + 12L) (int32 target) |> ignore
            store32i (objAddr + 16L) (int32 handler) |> ignore
            store32i (objAddr + 20L) 3 |> ignore
            store32i (objAddr + 24L) 3 |> ignore
            store32i (objAddr + 28L) 3 |> ignore
            store32i (objAddr + 32L) 3 |> ignore
            store32i (objAddr + 36L) 0 |> ignore
            allocPtrSet objEnd |> ignore
            toOffset objAddr
        @>


        // proxy_check_in: check if obj is a Proxy and set up hasTrap for invoke_accessor_getter
        // Returns 0x7 (accessor sentinel) if Proxy with hasTrap, else 3 (undefined)
        let proxyShapeId2 = int32 (Js.Object.Shape.registry.ProxyShape.Id)
        let pciGetterFnOff = Js.Runtime.Context.ContextOffsets.AccessorGetterFn
        let pciThisObjOff = Js.Runtime.Context.ContextOffsets.AccessorThisObj
        let pciTargetOff = Js.Runtime.Context.ContextOffsets.ProxyTarget
        let pciPropKeyOff = Js.Runtime.Context.ContextOffsets.ProxyPropKey
        let pciReceiverOff = Js.Runtime.Context.ContextOffsets.ProxyReceiver
        define "proxy_check_in" <@ fun (obj: Val) (propKey: Val) ->
            let tag = int32 obj &&& 7
            if tag = 0 && int32 obj <> 0 then
                let absObj = toAbsolute obj
                let heapTag = load8i absObj
                if heapTag = 2 then
                    let shapeId = load32int (absObj + 4L)
                    if shapeId = proxyShapeId2 then
                        // It's a Proxy — get hasTrap (slot 5)
                        let hasTrap = load32i(absObj + 28L)
                        if int32 hasTrap <> 3 && (int32 hasTrap &&& 7) = 0 && int32 hasTrap <> 0 then
                            // Set up trampoline context
                            let ctxP = contextBase()
                            let target = load32i(absObj + 12L)
                            let handler = load32i(absObj + 16L)
                            store64i(ctxP + pciGetterFnOff) (int64 hasTrap) |> ignore
                            store64i(ctxP + pciThisObjOff) (int64 handler) |> ignore
                            store64i(ctxP + pciTargetOff) (int64 target) |> ignore
                            store64i(ctxP + pciPropKeyOff) (int64 propKey) |> ignore
                            store64i(ctxP + pciReceiverOff) (int64 obj) |> ignore
                            Val 0x7  // accessor sentinel
                        else Val 3  // no hasTrap
                    else Val 3  // not proxy shape
                else Val 3  // not object
            else Val 3  // not heap pointer
        @>

        let pcgGetterFnOff = Js.Runtime.Context.ContextOffsets.AccessorGetterFn
        let pcgThisObjOff = Js.Runtime.Context.ContextOffsets.AccessorThisObj
        let pcgTargetOff = Js.Runtime.Context.ContextOffsets.ProxyTarget
        let pcgPropKeyOff = Js.Runtime.Context.ContextOffsets.ProxyPropKey
        let pcgReceiverOff = Js.Runtime.Context.ContextOffsets.ProxyReceiver
        define "proxy_check_get" <@ fun (obj: Val) (propKey: Val) ->
            let tag = int32 obj &&& 7
            if tag = 0 && int32 obj <> 0 then
                let absObj = toAbsolute obj
                let heapTag = load8i absObj
                if heapTag = 2 then
                    let shapeId = load32int (absObj + 4L)
                    if shapeId = proxyShapeId2 then
                        let getTrap = load32i(absObj + 20L)
                        if int32 getTrap <> 3 && (int32 getTrap &&& 7) = 0 && int32 getTrap <> 0 then
                            let ctxP = contextBase()
                            let target = load32i(absObj + 12L)
                            let handler = load32i(absObj + 16L)
                            store64i(ctxP + pcgGetterFnOff) (int64 getTrap) |> ignore
                            store64i(ctxP + pcgThisObjOff) (int64 handler) |> ignore
                            store64i(ctxP + pcgTargetOff) (int64 target) |> ignore
                            store64i(ctxP + pcgPropKeyOff) (int64 propKey) |> ignore
                            store64i(ctxP + pcgReceiverOff) (int64 obj) |> ignore
                            Val 0x7
                        else Val 3
                    else Val 3
                else Val 3
            else Val 3
        @>

        define "proxy_prepare_get_call" <@ fun (obj: Val) (propKey: Val) ->
            let tag = int32 obj &&& 7
            if tag = 0 && int32 obj <> 0 then
                let absObj = toAbsolute obj
                let heapTag = load8i absObj
                if heapTag = 2 then
                    let shapeId = load32int (absObj + 4L)
                    if shapeId = proxyShapeId2 then
                        let getTrap = load32i(absObj + 20L)
                        if int32 getTrap <> 3 && (int32 getTrap &&& 7) = 0 && int32 getTrap <> 0 then
                            let ctxP = contextBase()
                            let target = load32i(absObj + 12L)
                            let handler = load32i(absObj + 16L)
                            let args0 = allocPtr()
                            let package0 = args0 + 24L
                            let end0 = package0 + 24L
                            let allocEnd0 = load64i(ctxP + allocEndOffset)
                            let args =
                                if end0 > allocEnd0 then
                                    allocPtrSet end0 |> ignore
                                    allocPtr()
                                else
                                    args0
                            let package = args + 24L
                            let endAddr = package + 24L
                            store32i args (int32 (Js.QuoteLang.TypedPtr.HeapTags.Array ||| (Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic <<< Js.QuoteLang.TypedPtr.HeapHeader.MagicShift) ||| (3L <<< Js.QuoteLang.TypedPtr.HeapHeader.SlotCountShift))) |> ignore
                            store32i (args + Js.QuoteLang.TypedPtr.Offsets.CapOrCompanionOffset) 0 |> ignore
                            store32i (args + Js.QuoteLang.TypedPtr.Offsets.ElementsOffset) (int32 target) |> ignore
                            store32i (args + 12L) (int32 propKey) |> ignore
                            store32i (args + 16L) (int32 obj) |> ignore
                            store32i package (int32 (Js.QuoteLang.TypedPtr.HeapTags.Array ||| (Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic <<< Js.QuoteLang.TypedPtr.HeapHeader.MagicShift) ||| (3L <<< Js.QuoteLang.TypedPtr.HeapHeader.SlotCountShift))) |> ignore
                            store32i (package + Js.QuoteLang.TypedPtr.Offsets.CapOrCompanionOffset) 0 |> ignore
                            store32i (package + Js.QuoteLang.TypedPtr.Offsets.ElementsOffset) (int32 getTrap) |> ignore
                            store32i (package + 12L) (int32 handler) |> ignore
                            store32i (package + 16L) (int32 (toOffset args)) |> ignore
                            allocPtrSet endAddr |> ignore
                            toOffset package
                        else Val 3
                    else Val 3
                else Val 3
            else Val 3
        @>

        define "proxy_prepare_set_call" <@ fun (obj: Val) (propKey: Val) (value: Val) ->
            let tag = int32 obj &&& 7
            if tag = 0 && int32 obj <> 0 then
                let absObj = toAbsolute obj
                let heapTag = load8i absObj
                if heapTag = 2 then
                    let shapeId = load32int (absObj + 4L)
                    if shapeId = proxyShapeId2 then
                        let setTrap = load32i(absObj + 24L)
                        if int32 setTrap <> 3 && (int32 setTrap &&& 7) = 0 && int32 setTrap <> 0 then
                            let ctxP = contextBase()
                            let target = load32i(absObj + 12L)
                            let handler = load32i(absObj + 16L)
                            let args0 = allocPtr()
                            let package0 = args0 + 24L
                            let end0 = package0 + 24L
                            let allocEnd0 = load64i(ctxP + allocEndOffset)
                            let args =
                                if end0 > allocEnd0 then
                                    allocPtrSet end0 |> ignore
                                    allocPtr()
                                else
                                    args0
                            let package = args + 24L
                            let endAddr = package + 24L
                            store32i args (int32 (Js.QuoteLang.TypedPtr.HeapTags.Array ||| (Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic <<< Js.QuoteLang.TypedPtr.HeapHeader.MagicShift) ||| (4L <<< Js.QuoteLang.TypedPtr.HeapHeader.SlotCountShift))) |> ignore
                            store32i (args + Js.QuoteLang.TypedPtr.Offsets.CapOrCompanionOffset) 0 |> ignore
                            store32i (args + Js.QuoteLang.TypedPtr.Offsets.ElementsOffset) (int32 target) |> ignore
                            store32i (args + 12L) (int32 propKey) |> ignore
                            store32i (args + 16L) (int32 value) |> ignore
                            store32i (args + 20L) (int32 obj) |> ignore
                            store32i package (int32 (Js.QuoteLang.TypedPtr.HeapTags.Array ||| (Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic <<< Js.QuoteLang.TypedPtr.HeapHeader.MagicShift) ||| (3L <<< Js.QuoteLang.TypedPtr.HeapHeader.SlotCountShift))) |> ignore
                            store32i (package + Js.QuoteLang.TypedPtr.Offsets.CapOrCompanionOffset) 0 |> ignore
                            store32i (package + Js.QuoteLang.TypedPtr.Offsets.ElementsOffset) (int32 setTrap) |> ignore
                            store32i (package + 12L) (int32 handler) |> ignore
                            store32i (package + 16L) (int32 (toOffset args)) |> ignore
                            allocPtrSet endAddr |> ignore
                            toOffset package
                        else Val 3
                    else Val 3
                else Val 3
            else Val 3
        @>

        define "proxy_prepare_has_call" <@ fun (obj: Val) (propKey: Val) ->
            let tag = int32 obj &&& 7
            if tag = 0 && int32 obj <> 0 then
                let absObj = toAbsolute obj
                let heapTag = load8i absObj
                if heapTag = 2 then
                    let shapeId = load32int (absObj + 4L)
                    if shapeId = proxyShapeId2 then
                        let hasTrap = load32i(absObj + 28L)
                        if int32 hasTrap <> 3 && (int32 hasTrap &&& 7) = 0 && int32 hasTrap <> 0 then
                            let ctxP = contextBase()
                            let target = load32i(absObj + 12L)
                            let handler = load32i(absObj + 16L)
                            let args0 = allocPtr()
                            let package0 = args0 + 16L
                            let end0 = package0 + 24L
                            let allocEnd0 = load64i(ctxP + allocEndOffset)
                            let args =
                                if end0 > allocEnd0 then
                                    allocPtrSet end0 |> ignore
                                    allocPtr()
                                else
                                    args0
                            let package = args + 16L
                            let endAddr = package + 24L
                            store32i args (int32 (Js.QuoteLang.TypedPtr.HeapTags.Array ||| (Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic <<< Js.QuoteLang.TypedPtr.HeapHeader.MagicShift) ||| (2L <<< Js.QuoteLang.TypedPtr.HeapHeader.SlotCountShift))) |> ignore
                            store32i (args + Js.QuoteLang.TypedPtr.Offsets.CapOrCompanionOffset) 0 |> ignore
                            store32i (args + Js.QuoteLang.TypedPtr.Offsets.ElementsOffset) (int32 target) |> ignore
                            store32i (args + 12L) (int32 propKey) |> ignore
                            store32i package (int32 (Js.QuoteLang.TypedPtr.HeapTags.Array ||| (Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic <<< Js.QuoteLang.TypedPtr.HeapHeader.MagicShift) ||| (3L <<< Js.QuoteLang.TypedPtr.HeapHeader.SlotCountShift))) |> ignore
                            store32i (package + Js.QuoteLang.TypedPtr.Offsets.CapOrCompanionOffset) 0 |> ignore
                            store32i (package + Js.QuoteLang.TypedPtr.Offsets.ElementsOffset) (int32 hasTrap) |> ignore
                            store32i (package + 12L) (int32 handler) |> ignore
                            store32i (package + 16L) (int32 (toOffset args)) |> ignore
                            allocPtrSet endAddr |> ignore
                            toOffset package
                        else Val 3
                    else Val 3
                else Val 3
            else Val 3
        @>

        let pcsSetterFnOff = Js.Runtime.Context.ContextOffsets.AccessorSetterFn
        let pcsThisObjOff = Js.Runtime.Context.ContextOffsets.AccessorSetterThisObj
        let pcsValueOff = Js.Runtime.Context.ContextOffsets.AccessorSetterValue
        let pcsTargetOff = Js.Runtime.Context.ContextOffsets.ProxyTarget
        let pcsPropKeyOff = Js.Runtime.Context.ContextOffsets.ProxyPropKey
        let pcsReceiverOff = Js.Runtime.Context.ContextOffsets.ProxyReceiver
        define "proxy_check_set" <@ fun (obj: Val) (propKey: Val) (value: Val) ->
            let tag = int32 obj &&& 7
            if tag = 0 && int32 obj <> 0 then
                let absObj = toAbsolute obj
                let heapTag = load8i absObj
                if heapTag = 2 then
                    let shapeId = load32int (absObj + 4L)
                    if shapeId = proxyShapeId2 then
                        let setTrap = load32i(absObj + 24L)
                        if int32 setTrap <> 3 && (int32 setTrap &&& 7) = 0 && int32 setTrap <> 0 then
                            let ctxP = contextBase()
                            let target = load32i(absObj + 12L)
                            let handler = load32i(absObj + 16L)
                            store64i(ctxP + pcsSetterFnOff) (int64 setTrap) |> ignore
                            store64i(ctxP + pcsThisObjOff) (int64 handler) |> ignore
                            store64i(ctxP + pcsValueOff) (int64 value) |> ignore
                            store64i(ctxP + pcsTargetOff) (int64 target) |> ignore
                            store64i(ctxP + pcsPropKeyOff) (int64 propKey) |> ignore
                            store64i(ctxP + pcsReceiverOff) (int64 obj) |> ignore
                            Val 0x7
                        else Val 3
                    else Val 3
                else Val 3
            else Val 3
        @>

        // proxy_set_delete_trap: set slot 6 (deleteProperty trap) on a proxy object
        define "proxy_set_delete_trap" <@ fun (proxy: Val) (deleteTrap: Val) ->
            let tag = int32 proxy &&& 7
            if tag = 0 && int32 proxy <> 0 then
                let absObj = toAbsolute proxy
                store32i (absObj + 32L) (int32 deleteTrap) |> ignore  // slot 6
            else ()
            3 // return undefined
        @>

        // proxy_get_delete_trap: check if obj is a Proxy, return delete trap or undefined
        let proxyShapeId3 = int32 (Js.Object.Shape.registry.ProxyShape.Id)
        define "proxy_get_delete_trap" <@ fun (obj: Val) ->
            let tag = int32 obj &&& 7
            if tag = 0 && int32 obj <> 0 then
                let absObj = toAbsolute obj
                let heapTag = load8i absObj
                if heapTag = 2 then
                    let shapeId = load32int (absObj + 4L)
                    if shapeId = proxyShapeId3 then
                        let deleteTrap = load32i(absObj + 32L) // slot 6
                        deleteTrap
                    else Val 3
                else Val 3
            else Val 3
        @>

        // proxy_get_target: get the target (slot 1) from a proxy object
        let proxyShapeId4 = int32 (Js.Object.Shape.registry.ProxyShape.Id)
        define "proxy_get_target" <@ fun (obj: Val) ->
            let tag = int32 obj &&& 7
            if tag = 0 && int32 obj <> 0 then
                let mutable absObj = toAbsolute obj
                let mutable heapTag = load8i absObj
                while heapTag = 7 do
                    absObj <- toAbsolute (load32i(absObj + 4L))
                    heapTag <- load8i absObj
                if heapTag = 2 then
                    let shapeId = load32int (absObj + 4L)
                    if shapeId = proxyShapeId4 then
                        load32i(absObj + 12L) // slot 1: target
                    else Val 3
                else Val 3
            else Val 3
        @>

        // proxy_get_handler: get the handler (slot 2) from a proxy object, or undefined
        let proxyShapeId5 = int32 (Js.Object.Shape.registry.ProxyShape.Id)
        define "proxy_get_handler" <@ fun (obj: Val) ->
            let tag = int32 obj &&& 7
            if tag = 0 && int32 obj <> 0 then
                let mutable absObj = toAbsolute obj
                let mutable heapTag = load8i absObj
                while heapTag = 7 do
                    absObj <- toAbsolute (load32i(absObj + 4L))
                    heapTag <- load8i absObj
                if heapTag = 2 then
                    let shapeId = load32int (absObj + 4L)
                    if shapeId = proxyShapeId5 then
                        load32i(absObj + 16L) // slot 2: handler
                    else Val 3
                else Val 3
            else Val 3
        @>

        // obj_get_prototype: read __proto__ from slot 0
        // For objects created with Object.create(proto), slot 0 holds the prototype
        let objectProtoOffset2 = Js.Runtime.Context.ContextOffsets.ObjectProtoAddr
        let functionProtoOffset2 = Js.Runtime.Context.ContextOffsets.FunctionProtoAddr
        let arrayProtoOffset2 = Js.Runtime.Context.ContextOffsets.ArrayProtoAddr
        let stringProtoOffset2 = Js.Runtime.Context.ContextOffsets.StringProtoAddr
        let numberProtoOffset2 = Js.Runtime.Context.ContextOffsets.NumberProtoAddr
        let booleanProtoOffset2 = Js.Runtime.Context.ContextOffsets.BooleanProtoAddr
        let shapeTableOffset2 = Js.Runtime.Context.ContextOffsets.ShapeTableBase
        let shapeCountOffset2 = Js.Runtime.Context.ContextOffsets.ShapeCount
        let validityCellBaseOffset2 = Js.Runtime.Context.ContextOffsets.ValidityCellBase
        let globalThisOffset2 = Js.Runtime.Context.ContextOffsets.GlobalThis
        let emptyShapeId2 = int32 (Js.Object.Shape.registry.EmptyShape.Id)
        let propCountFieldOffset2 = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
        let objectSizeFieldOffset2 = int64 (Marshal.OffsetOf<ShapeHeader>("ObjectSize"))
        let flagsFieldOffset2 = int64 (Marshal.OffsetOf<ShapeHeader>("Flags"))
        let validityCellIdxFieldOffset2 = int64 (Marshal.OffsetOf<ShapeHeader>("ValidityCellIdx"))
        let shapeDescSize2 = int64 ShapeDescriptorSize
        let shapeHeaderSize2 = int64 (Marshal.SizeOf<ShapeHeader>())
        let propDescSize2 = int64 (Marshal.SizeOf<PropDescriptor>())
        let descNameHashOffset2 = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
        let descSlotIndexOffset2 = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
        let descNameStrOffset2 = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
        let descNameSymbolOffset2 = int64 (Marshal.OffsetOf<PropDescriptor>("NameSymbol"))
        let maxPB2 = int64 MaxPropsPerBlock
        let protoHash2 = hashPropertyName "__proto__"
        let companionPropsCap2 = 16L
        let companionObjectBytes2 = int64 (Js.Object.JsObject.alignedObjectSize 0)
        let companionPropsBytes2 = int64 (Js.Object.JsObject.alignedPropsArrayBytes (int companionPropsCap2))
        // array_iter_pristine: 1 when iterating `value` cannot be told from indexing it.
        // (a) a tag-4 array with no expando companion (so no own @@iterator and the
        // intrinsic Array.prototype), (b) Array.prototype has an own shape DATA property
        // @@iterator whose slot holds the engine's function, (c) %ArrayIteratorPrototype%
        // has an own shape data property `next` holding the engine's `next`. Anything
        // else answers 0 = "do not know" and the caller runs the generic check.
        // (b) and (c) are inline caches keyed by the object's shape id: shapes are
        // immutable, so a define / delete / attribute change is a different shape id (or
        // leaves the slot holding something else), and a plain write changes the slot
        // value, which is compared on every call. No write hooks.
        let pristineCacheAddr = arrayIterPristineCacheAddr
        let pristineIteratorHash = hashPropertyName "@@1"
        let pristineNextHash = hashPropertyName "next"
        let pristineHeapSlot (slot: int64) = Js.IR.RuntimeContextLayout.RuntimeContextHeapSlotsBase + slot * 8L
        let pristineIteratorFnOffset = pristineHeapSlot Js.QuoteLang.JsHeap.RuntimeContextSlot.arrayIteratorFunction
        let pristineIteratorProtoOffset = pristineHeapSlot Js.QuoteLang.JsHeap.RuntimeContextSlot.arrayIteratorPrototype
        let pristineIteratorNextOffset = pristineHeapSlot Js.QuoteLang.JsHeap.RuntimeContextSlot.arrayIteratorNext
        let largeArrayMapRefOffset = Js.QuoteLang.TypedPtr.Offsets.LargeArrayMapRef
        define "array_iter_pristine" <@ fun (value: Val) ->
            let mutable result = 0L
            if (int32 value &&& 7) = 0 && int32 value <> 0 then
                let mutable absArr = toAbsolute value
                let mutable arrTag = load8i absArr
                while arrTag = 7L do
                    absArr <- toAbsolute (load32i(absArr + 4L))
                    arrTag <- load8i absArr
                if arrTag = 4L then
                    let packed = int64 (load32i absArr)
                    let companion =
                        if ((packed >>> 16) &&& 0xFFFFL) = 0xFFFFL then int64 (load32i(absArr + largeArrayMapRefOffset))
                        else int64 (load32i(absArr + 4L))
                    if companion = 0L || (companion &&& 7L) <> 0L then
                        let ctx = contextBase()
                        let mutable ok = 1L
                        let mutable which = 0L
                        while which < 2L && ok = 1L do
                            ok <- 0L
                            let holder =
                                if which = 0L then Val (int32 (load64i(ctx + arrayProtoOffset2)))
                                else Val (int32 (load64i(ctx + pristineIteratorProtoOffset)))
                            let expected =
                                if which = 0L then int32 (load64i(ctx + pristineIteratorFnOffset))
                                else int32 (load64i(ctx + pristineIteratorNextOffset))
                            if (int32 holder &&& 7) = 0 && int32 holder <> 0 && expected <> 0 then
                                let mutable absHolder = toAbsolute holder
                                while load8i absHolder = 7L do
                                    absHolder <- toAbsolute (load32i(absHolder + 4L))
                                if load8i absHolder = 2L then
                                    let cell = pristineCacheAddr + which * 16L
                                    let shapeId = int64 (load32i(absHolder + 4L))
                                    let mutable slot = -1L
                                    if load64i cell = shapeId then
                                        slot <- load64i(cell + 8L)
                                    else
                                        let nameHash = if which = 0L then pristineIteratorHash else pristineNextHash
                                        let shapeTableBase = load64i(ctx + shapeTableOffset2)
                                        let descAddr = shapeTableBase + (shapeId >>> 8) * shapeDescSize2
                                        let propCount = int64 (Shape.propCountPtr (Shape.header descAddr) |> deref)
                                        let mutable blk = descAddr
                                        let mutable bj = 0L
                                        let mutable pi = 0L
                                        while pi < propCount do
                                            if bj >= maxPB2 then
                                                blk <- load64i(blk + shapeHeaderSize2 + maxPB2 * propDescSize2)
                                                bj <- 0L
                                            let pd = blk + shapeHeaderSize2 + bj * propDescSize2
                                            if load64i(pd + descNameHashOffset2) = nameHash then
                                                let rawSlot = int64 (load32i(pd + descSlotIndexOffset2))
                                                // Accessor properties (flag bits 0x18) are never pristine.
                                                if ((rawSlot >>> 16) &&& 0x18L) = 0L then
                                                    slot <- rawSlot &&& 0xFFFFL
                                                pi <- propCount
                                            else
                                                bj <- bj + 1L
                                                pi <- pi + 1L
                                        store64i cell shapeId |> ignore
                                        store64i (cell + 8L) slot |> ignore
                                    if slot >= 0L then
                                        let holderHdr = JsObject.header absHolder
                                        let propsRef = int64 (JsObject.propsRef holderHdr)
                                        if propsRef <> 0L && (propsRef &&& 7L) = 0L then
                                            let slotPtr = JsObject.slotPtr holderHdr slot
                                            let current = (slotPtr .*-> fun s -> s.Value) |> deref
                                            if current = expected then ok <- 1L
                            which <- which + 1L
                        result <- ok
            result
        @>

        // array_concat_pristine: 1 when Array.prototype.concat can treat `value` as a plain
        // array without looking anything up: (a) a tag-4 array with no expando companion
        // (no own `constructor`, no own @@isConcatSpreadable; an array's prototype is
        // always Array.prototype), (b) Array.prototype has an own shape DATA property
        // `constructor` holding the engine's Array and no property keyed by
        // Symbol.isConcatSpreadable, (c) nor has Object.prototype, which is still what
        // Array.prototype inherits from. A property keyed by a heap symbol is either a
        // shape property named "@@s<id>" or an entry of the object's dynamic map: a
        // prototype with a dynamic map answers 0, and the shape properties are scanned
        // once per shape id (inline cache; a define / delete / attribute change gives
        // another shape id). 0 = "do not know": the caller takes the generic path.
        let concatCacheAddr = arrayConcatPristineCacheAddr
        let concatConstructorHash = hashPropertyName "constructor"
        let concatIntrinsicsOffset = pristineHeapSlot Js.QuoteLang.JsHeap.RuntimeContextSlot.iteratorIntrinsics
        let concatSpreadableIndex = Js.QuoteLang.JsHeap.IteratorIntrinsic.isConcatSpreadableSymbol
        let concatArrayCtorIndex = Js.QuoteLang.JsHeap.IteratorIntrinsic.arrayConstructor
        define "array_concat_pristine" <@ fun (value: Val) ->
            // The raw SlotIndex word of the own shape property with this name hash, or -1.
            let shapeProperty (shapeId: int64) (nameHash: int64) =
                let shapeTableBase = load64i(contextBase() + shapeTableOffset2)
                let descAddr = shapeTableBase + (shapeId >>> 8) * shapeDescSize2
                let propCount = int64 (Shape.propCountPtr (Shape.header descAddr) |> deref)
                let mutable blk = descAddr
                let mutable bj = 0L
                let mutable pi = 0L
                let mutable found = -1L
                while pi < propCount do
                    if bj >= maxPB2 then
                        blk <- load64i(blk + shapeHeaderSize2 + maxPB2 * propDescSize2)
                        bj <- 0L
                    let pd = blk + shapeHeaderSize2 + bj * propDescSize2
                    if load64i(pd + descNameHashOffset2) = nameHash then
                        found <- (int64 (load32i(pd + descSlotIndexOffset2))) &&& 0xFFFFFFFFL
                        pi <- propCount
                    else
                        bj <- bj + 1L
                        pi <- pi + 1L
                found
            let mutable result = 0L
            if (int32 value &&& 7) = 0 && int32 value <> 0 then
                let mutable absArr = toAbsolute value
                let mutable arrTag = load8i absArr
                while arrTag = 7L do
                    absArr <- toAbsolute (load32i(absArr + 4L))
                    arrTag <- load8i absArr
                if arrTag = 4L then
                    let packed = int64 (load32i absArr)
                    let companion =
                        if ((packed >>> 16) &&& 0xFFFFL) = 0xFFFFL then int64 (load32i(absArr + largeArrayMapRefOffset))
                        else int64 (load32i(absArr + 4L))
                    if companion = 0L || (companion &&& 7L) <> 0L then
                        let ctx = contextBase()
                        let arrayProto = Val (int32 (load64i(ctx + arrayProtoOffset2)))
                        let objectProto = Val (int32 (load64i(ctx + objectProtoOffset2)))
                        let intrinsics = Val (int32 (load64i(ctx + concatIntrinsicsOffset)))
                        if (int32 arrayProto &&& 7) = 0 && int32 arrayProto <> 0 && (int32 objectProto &&& 7) = 0 && int32 objectProto <> 0
                           && (int32 intrinsics &&& 7) = 0 && int32 intrinsics <> 0 then
                            let absAP = toAbsolute arrayProto
                            let absOP = toAbsolute objectProto
                            let absIntr = toAbsolute intrinsics
                            if load8i absAP = 2L && load8i absOP = 2L && load8i absIntr = 4L
                               && Arr.length absIntr > concatArrayCtorIndex then
                                let apHdr = JsObject.header absAP
                                let opHdr = JsObject.header absOP
                                let apMap = int64 ((JsObject.dynMapSlot apHdr .*-> fun s -> s.Value) |> deref)
                                let opMap = int64 ((JsObject.dynMapSlot opHdr .*-> fun s -> s.Value) |> deref)
                                if apMap = 0L && opMap = 0L then
                                    let apShape = int64 (load32i(absAP + 4L))
                                    let opShape = int64 (load32i(absOP + 4L))
                                    if load64i concatCacheAddr <> apShape || load64i (concatCacheAddr + 16L) <> opShape then
                                        // The name hash of "@@s<id>" for Symbol.isConcatSpreadable
                                        // (no such symbol yet: nothing can be keyed by it).
                                        let symbol = Arr.get absIntr concatSpreadableIndex
                                        let mutable keyHash = 0L
                                        let mutable haveKey = 0L
                                        if (int32 symbol &&& 7) = 0 && int32 symbol <> 0 && load8i (toAbsolute symbol) = 5L then
                                            let id = (int64 (load32i (toAbsolute (load32i (toAbsolute symbol + 8L)) + 64L))) >>> 3
                                            let mutable h = ~~~0x340d631b7bdddcdaL
                                            h <- (h ^^^ 0x40L) * 0x100000001b3L
                                            h <- (h ^^^ 0x40L) * 0x100000001b3L
                                            h <- (h ^^^ 0x73L) * 0x100000001b3L
                                            let mutable div = 1L
                                            while id / div >= 10L do
                                                div <- div * 10L
                                            while div > 0L do
                                                h <- (h ^^^ ((id / div) % 10L + 48L)) * 0x100000001b3L
                                                div <- div / 10L
                                            keyHash <- h
                                            haveKey <- 1L
                                        let apSpread = if haveKey <> 0L then shapeProperty apShape keyHash else -1L
                                        let opSpread = if haveKey <> 0L then shapeProperty opShape keyHash else -1L
                                        let ctorRaw = shapeProperty apShape concatConstructorHash
                                        // Accessor properties (flag bits 0x18) are never pristine.
                                        let ctorSlot =
                                            if apSpread < 0L && ctorRaw >= 0L && ((ctorRaw >>> 16) &&& 0x18L) = 0L then ctorRaw &&& 0xFFFFL
                                            else -1L
                                        store64i concatCacheAddr apShape |> ignore
                                        store64i (concatCacheAddr + 8L) ctorSlot |> ignore
                                        store64i (concatCacheAddr + 16L) opShape |> ignore
                                        store64i (concatCacheAddr + 24L) (if opSpread < 0L then 1L else 0L) |> ignore
                                    let ctorSlot = load64i (concatCacheAddr + 8L)
                                    if ctorSlot >= 0L && load64i (concatCacheAddr + 24L) = 1L then
                                        let expected = Arr.get absIntr concatArrayCtorIndex
                                        let apProps = int64 (JsObject.propsRef apHdr)
                                        if int32 expected <> 0 && (int32 expected &&& 7) = 0 && apProps <> 0L && (apProps &&& 7L) = 0L then
                                            let current = ((JsObject.slotPtr apHdr ctorSlot) .*-> fun s -> s.Value) |> deref
                                            // Array.prototype still inherits from Object.prototype
                                            // (slot 0 when the shape has a prototype slot).
                                            let shapeTableBase = load64i(ctx + shapeTableOffset2)
                                            let apFlags = int64 (Shape.flagsPtr (Shape.header (shapeTableBase + (apShape >>> 8) * shapeDescSize2)) |> deref)
                                            let apProto =
                                                if (apFlags &&& 1L) <> 0L then ((JsObject.slotPtr apHdr 0L) .*-> fun s -> s.Value) |> deref
                                                else 0
                                            if current = int32 expected && (apProto = 0 || apProto = int32 objectProto) then result <- 1L
            result
        @>

        // obj_assign_target_plain(target) and obj_assign_source_plain(source): both 1 when
        // copying the source's own enumerable string-keyed properties with plain stores
        // (`js_object_assign`) is exactly Object.assign for the pair. The source: an
        // ordinary object without a dynamic map (computed keys, among them heap-symbol
        // keys, live there) whose shape has no accessor and no symbol-named ("@@...")
        // property - so reading it runs no page code and there is no symbol key to copy.
        // The target: an ordinary object without an accessor in its shape or a flagged
        // entry in its dynamic map, whose prototype is Object.prototype (or none), and
        // Object.prototype has no accessor but `__proto__` and no dynamic map - so
        // storing into it runs no page code, and nothing can change the source while it
        // is being copied. Each shape is scanned once (three one-entry caches keyed by
        // shape id). 0 = "do not know". (Two one-argument builtins: runtime quotations
        // reach them through fixed cells.)
        let assignCacheAddr = objectAssignPlainCacheAddr
        let assignProtoNameHash = hashPropertyName "__proto__"
        let dynMapFlagsOffset = Js.QuoteLang.TypedPtr.Offsets.DynMapFlags
        let dynMapTagAssign = Js.QuoteLang.TypedPtr.Offsets.DynMapTag
        let dataDescriptorShapeId2 = int64 Js.Object.Shape.registry.DataDescriptorShape.Id
        let accessorDescriptorShapeId2 = int64 Js.Object.Shape.registry.AccessorDescriptorShape.Id
        define "obj_assign_target_plain" <@ fun (target: Val) ->
            // mode 0: extensible, no accessor, no non-writable; 2: Object.prototype (no accessor/non-writable except __proto__).
            let shapeIsPlain (shapeId: int64) (mode: int64) =
                let shapeTableBase = load64i(contextBase() + shapeTableOffset2)
                let descAddr = shapeTableBase + (shapeId >>> 8) * shapeDescSize2
                let sFlags = int64 (Shape.flagsPtr (Shape.header descAddr) |> deref)
                let flagsOk =
                    if mode = 0L then (sFlags &&& 0x306L) = 0L
                    else (sFlags &&& 2L) = 0L
                if flagsOk then
                    let propCount = int64 (Shape.propCountPtr (Shape.header descAddr) |> deref)
                    let mutable blk = descAddr
                    let mutable bj = 0L
                    let mutable pi = 0L
                    let mutable ok = 1L
                    while pi < propCount && ok = 1L do
                        if bj >= maxPB2 then
                            blk <- load64i(blk + shapeHeaderSize2 + maxPB2 * propDescSize2)
                            bj <- 0L
                        let pd = blk + shapeHeaderSize2 + bj * propDescSize2
                        let rawFlags = (int64 (load32i(pd + descSlotIndexOffset2)) >>> 16) &&& 0xFFL
                        let isAccessor = (rawFlags &&& 0x18L) <> 0L
                        let isReadOnly = (rawFlags &&& 0x80L) <> 0L && (rawFlags &&& 1L) = 0L
                        if isAccessor || isReadOnly then
                            if mode <> 2L || load64i(pd + descNameHashOffset2) <> assignProtoNameHash then ok <- 0L
                        bj <- bj + 1L
                        pi <- pi + 1L
                    ok
                else 0L
            let mutable result = 0L
            if (int32 target &&& 7) = 0 && int32 target <> 0 then
                let mutable absT = toAbsolute target
                while load8i absT = 7L do
                    absT <- toAbsolute (load32i(absT + 4L))
                let ctx = contextBase()
                let objectProto = Val (int32 (load64i(ctx + objectProtoOffset2)))
                if ((int64 (load32i absT)) &&& Js.QuoteLang.TypedPtr.HeapHeader.TagMagicMask) = (Js.QuoteLang.TypedPtr.HeapTags.Object ||| (Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic <<< Js.QuoteLang.TypedPtr.HeapHeader.MagicShift))
                   && load32int (absT + 16L) = 0
                   && (int32 objectProto &&& 7) = 0 && int32 objectProto <> 0 then
                    let mutable absOP = toAbsolute objectProto
                    while load8i absOP = 7L do
                        absOP <- toAbsolute (load32i(absOP + 4L))
                    if load8i absOP = 2L then
                        let tHdr = JsObject.header absT
                        let opHdr = JsObject.header absOP
                        let opMap = int64 ((JsObject.dynMapSlot opHdr .*-> fun s -> s.Value) |> deref)
                        let tMap = int64 ((JsObject.dynMapSlot tHdr .*-> fun s -> s.Value) |> deref)
                        let tMapPlain =
                            if tMap = 0L then 1L
                            elif (tMap &&& 7L) <> 0L then 0L
                            elif load8i (tMap + heapBase()) = dynMapTagAssign
                                 && load32i (tMap + heapBase() + dynMapFlagsOffset) = Val 0 then 1L
                            else 0L
                        if opMap = 0L && tMapPlain = 1L then
                            let tShape = int64 (load32i(absT + 4L))
                            let opShape = int64 (load32i(absOP + 4L))
                            let mutable ok = 1L
                            if load64i assignCacheAddr <> tShape then
                                if shapeIsPlain tShape 0L = 1L then store64i assignCacheAddr tShape |> ignore
                                else ok <- 0L
                            if ok = 1L && load64i (assignCacheAddr + 16L) <> opShape then
                                if shapeIsPlain opShape 2L = 1L then store64i (assignCacheAddr + 16L) opShape |> ignore
                                else ok <- 0L
                            if ok = 1L then
                                // The target's prototype: slot 0 when its shape has a prototype slot.
                                let shapeTableBase = load64i(ctx + shapeTableOffset2)
                                let tFlags = int64 (Shape.flagsPtr (Shape.header (shapeTableBase + (tShape >>> 8) * shapeDescSize2)) |> deref)
                                let tProps = int64 (JsObject.propsRef tHdr)
                                let tProto =
                                    if (tFlags &&& 1L) <> 0L && tProps <> 0L && (tProps &&& 7L) = 0L then
                                        ((JsObject.slotPtr tHdr 0L) .*-> fun s -> s.Value) |> deref
                                    else 0
                                if tProto = 0 || tProto = int32 objectProto then result <- 1L
            result
        @>

        define "obj_assign_source_plain" <@ fun (source: Val) ->
            let mutable result = 0L
            if (int32 source &&& 7) = 0 && int32 source <> 0 then
                let mutable absS = toAbsolute source
                while load8i absS = 7L do
                    absS <- toAbsolute (load32i(absS + 4L))
                if ((int64 (load32i absS)) &&& Js.QuoteLang.TypedPtr.HeapHeader.TagMagicMask) = (Js.QuoteLang.TypedPtr.HeapTags.Object ||| (Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic <<< Js.QuoteLang.TypedPtr.HeapHeader.MagicShift)) && load32int (absS + 16L) = 0 then
                    let sHdr = JsObject.header absS
                    let sMap = int64 ((JsObject.dynMapSlot sHdr .*-> fun s -> s.Value) |> deref)
                    if sMap = 0L then
                        let sShape = int64 (load32i(absS + 4L))
                        if load64i (assignCacheAddr + 8L) = sShape then result <- 1L
                        elif sShape <> dataDescriptorShapeId2 && sShape <> accessorDescriptorShapeId2 then
                            // Not a Proxy, no accessor, no "__proto__", and no "@@" name among the shape's properties.
                            let shapeTableBase = load64i(contextBase() + shapeTableOffset2)
                            let descAddr = shapeTableBase + (sShape >>> 8) * shapeDescSize2
                            let sFlags = int64 (Shape.flagsPtr (Shape.header descAddr) |> deref)
                            if (sFlags &&& 2L) = 0L then
                                let propCount = int64 (Shape.propCountPtr (Shape.header descAddr) |> deref)
                                let mutable blk = descAddr
                                let mutable bj = 0L
                                let mutable pi = 0L
                                let mutable ok = 1L
                                while pi < propCount && ok = 1L do
                                    if bj >= maxPB2 then
                                        blk <- load64i(blk + shapeHeaderSize2 + maxPB2 * propDescSize2)
                                        bj <- 0L
                                    let pd = blk + shapeHeaderSize2 + bj * propDescSize2
                                    let rawSlot = int64 (load32i(pd + descSlotIndexOffset2))
                                    if ((rawSlot >>> 16) &&& 0x18L) <> 0L || load64i(pd + descNameHashOffset2) = assignProtoNameHash then ok <- 0L
                                    else
                                        let nameStr = load32i(pd + descNameStrOffset2)
                                        if int32 nameStr = 0 || (int32 nameStr &&& 7) <> 0 then ok <- 0L
                                        else
                                            let mutable name = toAbsolute nameStr
                                            while load8i name = 7L do
                                                name <- toAbsolute (load32i(name + 4L))
                                            if load8i name <> 1L then ok <- 0L
                                            elif Str.length name >= 2L && Str.get name 0L = 0x40L && Str.get name 1L = 0x40L then ok <- 0L
                                    bj <- bj + 1L
                                    pi <- pi + 1L
                                if ok = 1L then
                                    store64i (assignCacheAddr + 8L) sShape |> ignore
                                    result <- 1L
            result
        @>

        // fn_meta(fn, which, key): the intrinsic `name` / `length` / source text of a
        // function object, i.e. what the function has before page code redefines the
        // property on its companion (callers look at the companion first).
        //   which 0: name (a string; "" when the function has none; "bound <target>")
        //   which 1: length (Smi)
        //   which 2: Function.prototype.toString text
        //   which 3: Smi 4 (non-writable, non-enumerable, configurable) when `fn` is a
        //            function and `key` is the string "name" or "length", else Smi -1
        //   which 4: the value of that own property for `key`, or 7 when there is none
        // Layouts (see TypedPtr / BaselineV4.compileFunctionObjectWord): magic 0x42 with
        // 4 slots is a page function (length and source in FuncTable's metadata table,
        // by FuncIdx); 0x42 with >= 6 slots, companion Smi 0 and no name is a bound
        // function [@16 target, @24 bound args]; 0x43 is a runtime function whose
        // call-metadata word @16 carries the length.
        let fnMetaTableBase = Js.Runtime.FuncTable.metaBaseAddress
        let fnMetaPresent = int64 Js.Runtime.FuncTable.metaPresent
        define "fn_meta" <@ fun (fn: Val) (which: int32) (key: Val) ->
            let fnAbsOf (bits: Val) =
                if (int32 bits &&& 7) <> 0 || int32 bits = 0 then 0L
                else
                    let mutable a = toAbsolute bits
                    let mutable t = load8i a
                    while t = 7L do
                        a <- toAbsolute (load32i(a + 4L))
                        t <- load8i a
                    if t = 3L then a else 0L
            // The FuncTable slot of a page function (a baseline function object, or an
            // HL-tier closure whose slot holds page metadata: FuncTable.metaPresent), or -1.
            let pageMetaIdxOf (a: int64) =
                let packed = int64 (load32i a)
                let magic = (packed >>> 8) &&& 0xFFL
                let idx = (int64 (load32i(a + 4L))) >>> 3
                if idx < 0L then -1L
                elif magic = Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic then idx
                elif magic = Js.QuoteLang.TypedPtr.HeapHeader.RuntimeMagic && (int64 (load32i(fnMetaTableBase + idx * 16L)) &&& fnMetaPresent) <> 0L then idx
                else -1L
            let isBoundAbs (a: int64) =
                let packed = int64 (load32i a)
                ((packed >>> Js.QuoteLang.TypedPtr.HeapHeader.MagicShift) &&& Js.QuoteLang.TypedPtr.HeapHeader.MagicMask) = Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic
                && ((packed >>> Js.QuoteLang.TypedPtr.HeapHeader.SlotCountShift) &&& Js.QuoteLang.TypedPtr.HeapHeader.SlotCountMask) >= 6L
                && load32i(a + 8L) = Val 1
                && load32i(a + 12L) = Val 3
                && fnAbsOf (load32i(a + 16L)) <> 0L
            // The function a (possibly nested) bound function finally calls.
            let baseAbsOf (bits: Val) =
                let mutable a = fnAbsOf bits
                let mutable guard = 0L
                while a <> 0L && guard < 64L && isBoundAbs a do
                    a <- fnAbsOf (load32i(a + 16L))
                    guard <- guard + 1L
                a
            let boundDepthOf (bits: Val) =
                let mutable a = fnAbsOf bits
                let mutable depth = 0L
                while a <> 0L && depth < 64L && isBoundAbs a do
                    a <- fnAbsOf (load32i(a + 16L))
                    depth <- depth + 1L
                depth
            // Heap ref of the name string in the header, or 0.
            let headerNameOf (a: int64) =
                if a = 0L then Val 0
                else
                    let n = load32i(a + 12L)
                    if (int32 n &&& 7) = 0 && int32 n <> 0 then
                        let mutable na = toAbsolute n
                        let mutable nt = load8i na
                        while nt = 7L do
                            na <- toAbsolute (load32i(na + 4L))
                            nt <- load8i na
                        if nt = 1L then toOffset na else Val 0
                    else Val 0
            let lengthOf (bits: Val) =
                let mutable a = fnAbsOf bits
                let mutable boundArgs = 0L
                let mutable guard = 0L
                while a <> 0L && guard < 64L && isBoundAbs a do
                    let args = load32i(a + 24L)
                    if (int32 args &&& 7) = 0 && int32 args <> 0 && load8i (toAbsolute args) = 4L then
                        boundArgs <- boundArgs + Arr.length (Arr.open_ args)
                    a <- fnAbsOf (load32i(a + 16L))
                    guard <- guard + 1L
                let mutable len = 0L
                if a <> 0L then
                    let packed = int64 (load32i a)
                    let pageIdx = pageMetaIdxOf a
                    if pageIdx >= 0L then
                        len <- int64 (load32i(fnMetaTableBase + pageIdx * 16L)) &&& 0xFFFFL
                    elif ((packed >>> Js.QuoteLang.TypedPtr.HeapHeader.MagicShift) &&& Js.QuoteLang.TypedPtr.HeapHeader.MagicMask) = Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic then
                        ()
                    else
                        // A negative Smi (int32): -(8 * (payload + 1)) + 1; length = payload >> 1.
                        let meta = (int64 (load32i(a + 16L))) &&& 0xFFFFFFFFL
                        if (meta &&& 7L) = 1L && (meta &&& 0x80000000L) <> 0L then
                            len <- (((0x100000000L - meta + 1L) >>> 3) - 1L) >>> 1
                let r = len - boundArgs
                if r < 0L then 0L else r
            let nameOf (bits: Val) =
                let depth = boundDepthOf bits
                let baseName0 = headerNameOf (baseAbsOf bits)
                if depth = 0L && int32 baseName0 <> 0 then baseName0
                else
                    let baseLen = if int32 baseName0 = 0 then 0L else Str.length (Str.open_ baseName0)
                    let out = Str.create (depth * 6L + baseLen)
                    let mutable w = 0L
                    let mutable d = 0L
                    while d < depth do
                        Str.set out w 0x62L
                        Str.set out (w + 1L) 0x6FL
                        Str.set out (w + 2L) 0x75L
                        Str.set out (w + 3L) 0x6EL
                        Str.set out (w + 4L) 0x64L
                        Str.set out (w + 5L) 0x20L
                        w <- w + 6L
                        d <- d + 1L
                    // Re-derive the name after the allocation.
                    let baseName = headerNameOf (baseAbsOf bits)
                    if int32 baseName <> 0 then
                        let src = Str.open_ baseName
                        let mutable i = 0L
                        while i < baseLen do
                            Str.set out (w + i) (Str.get src i)
                            i <- i + 1L
                    Str.finish out
            // "function <name>() { [native code] }"
            let nativeTextOf (bits: Val) (withName: int64) =
                let tailRef = Str.literal "() { [native code] }"
                let name0 = if withName <> 0L then headerNameOf (fnAbsOf bits) else Val 0
                let nameLen = if int32 name0 = 0 then 0L else Str.length (Str.open_ name0)
                let out = Str.create (9L + nameLen + 20L)
                Str.set out 0L 0x66L
                Str.set out 1L 0x75L
                Str.set out 2L 0x6EL
                Str.set out 3L 0x63L
                Str.set out 4L 0x74L
                Str.set out 5L 0x69L
                Str.set out 6L 0x6FL
                Str.set out 7L 0x6EL
                Str.set out 8L 0x20L
                let name = if withName <> 0L then headerNameOf (fnAbsOf bits) else Val 0
                if int32 name <> 0 then
                    let src = Str.open_ name
                    let mutable i = 0L
                    while i < nameLen do
                        Str.set out (9L + i) (Str.get src i)
                        i <- i + 1L
                let tail = Str.open_ tailRef
                let mutable j = 0L
                while j < 20L do
                    Str.set out (9L + nameLen + j) (Str.get tail j)
                    j <- j + 1L
                Str.finish out
            let textOf (bits: Val) =
                let a = fnAbsOf bits
                if a = 0L then Val 3
                elif isBoundAbs a then nativeTextOf bits 0L
                else
                    let mutable srcLen = 0L
                    let mutable srcPtr = 0L
                    let idx = pageMetaIdxOf a
                    if idx >= 0L then
                        srcLen <- int64 (load32i(fnMetaTableBase + idx * 16L + 4L))
                        srcPtr <- load64i(fnMetaTableBase + idx * 16L + 8L)
                    if srcLen > 0L && srcPtr <> 0L then
                        let out = Str.create srcLen
                        let mutable i = 0L
                        while i < srcLen do
                            Str.set out i (load16i (srcPtr + i * 2L))
                            i <- i + 1L
                        Str.finish out
                    else
                        nativeTextOf bits 1L
            // 1 = "name", 2 = "length", 0 = anything else.
            let keyKind (k: Val) =
                if (int32 k &&& 7) <> 0 || int32 k = 0 then 0L
                else
                    let mutable ka = toAbsolute k
                    let mutable kt = load8i ka
                    while kt = 7L do
                        ka <- toAbsolute (load32i(ka + 4L))
                        kt <- load8i ka
                    if kt <> 1L then 0L
                    else
                        let n = Str.length ka
                        if n = 4L && Str.get ka 0L = 0x6EL && Str.get ka 1L = 0x61L && Str.get ka 2L = 0x6DL && Str.get ka 3L = 0x65L then 1L
                        elif n = 6L && Str.get ka 0L = 0x6CL && Str.get ka 1L = 0x65L && Str.get ka 2L = 0x6EL && Str.get ka 3L = 0x67L && Str.get ka 4L = 0x74L && Str.get ka 5L = 0x68L then 2L
                        else 0L
            if fnAbsOf fn = 0L then
                (if which = 3 then mkSmi (-1) elif which = 4 then Val 7 else Val 3)
            elif which = 0 then nameOf fn
            elif which = 1 then mkSmi (int32 (lengthOf fn))
            elif which = 2 then textOf fn
            else
                let kind = keyKind key
                if kind = 0L then (if which = 3 then mkSmi (-1) else Val 7)
                elif which = 3 then mkSmi 4
                elif kind = 1L then nameOf fn
                else mkSmi (int32 (lengthOf fn))
        @>

        // fn_is_page_function(fn): true when `fn` is a function compiled from page source (magic
        // 0x42 with fewer than 6 slots: not a bound function, not a runtime function 0x43),
        // else false. `super(...)` (js/Lang/Parser.fs derivedSuperCall) gives an object a
        // parent constructor returns the derived prototype only when the parent is not one:
        // a built-in called as a function makes its object from its own prototype, a page
        // function's returned object is returned as it is.
        let fnMetaPresentBase = Js.Runtime.FuncTable.metaBaseAddress
        let fnMetaPresentBit = int64 Js.Runtime.FuncTable.metaPresent
        define "fn_is_page_function" <@ fun (fn: Val) ->
            if (int32 fn &&& 7) <> 0 || int32 fn = 0 then Val 4
            else
                let mutable a = toAbsolute fn
                let mutable t = load8i a
                while t = 7L do
                    a <- toAbsolute (load32i(a + 4L))
                    t <- load8i a
                if t <> 3L then Val 4
                else
                    let packed = int64 (load32i a)
                    let magic = (packed >>> 8) &&& 0xFFL
                    let idx = (int64 (load32i(a + 4L))) >>> 3
                    if magic = Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic && ((packed >>> Js.QuoteLang.TypedPtr.HeapHeader.SlotCountShift) &&& Js.QuoteLang.TypedPtr.HeapHeader.SlotCountMask) < 6L then Val 5
                    elif magic = Js.QuoteLang.TypedPtr.HeapHeader.RuntimeMagic && idx >= 0L && (int64 (load32i(fnMetaPresentBase + idx * 16L)) &&& fnMetaPresentBit) <> 0L then Val 5
                    else Val 4
        @>

        // fn_meta_set([fn, name, length]): give a runtime function its intrinsic name
        // (header @12; not on a bound function, whose header name stays undefined - that
        // is how it is recognised) and length (the length bits of the call-metadata
        // word @16 of a 0x43 function: nothing else reads them; bit 0, has-env, is
        // kept). Used once, when the runtime is installed (FunctionMetaRuntime).
        define "fn_meta_set" <@ fun (triple: Val) ->
            if (int32 triple &&& 7) = 0 && int32 triple <> 0 && load8i (toAbsolute triple) = 4L then
                let arr = Arr.open_ triple
                if Arr.length arr >= 3L then
                    let fn = Arr.get arr 0L
                    let name = Arr.get arr 1L
                    let len = Arr.get arr 2L
                    if (int32 fn &&& 7) = 0 && int32 fn <> 0 then
                        let mutable a = toAbsolute fn
                        let mutable t = load8i a
                        while t = 7L do
                            a <- toAbsolute (load32i(a + 4L))
                            t <- load8i a
                        if t = 3L then
                            let packed = int64 (load32i a)
                            let magic = (packed >>> 8) &&& 0xFFL
                            let isBound = magic = Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic && ((packed >>> Js.QuoteLang.TypedPtr.HeapHeader.SlotCountShift) &&& Js.QuoteLang.TypedPtr.HeapHeader.SlotCountMask) >= 6L && load32i(a + 8L) = Val 1
                            if not isBound && (int32 name &&& 7) = 0 && int32 name <> 0 then
                                store32i (a + 12L) (int32 name) |> ignore
                            let meta = (int64 (load32i(a + 16L))) &&& 0xFFFFFFFFL
                            if magic = Js.QuoteLang.TypedPtr.HeapHeader.RuntimeMagic && (meta &&& 7L) = 1L && (meta &&& 0x80000000L) <> 0L && (int32 len &&& 7) = 1 then
                                let payload = ((0x100000000L - meta + 1L) >>> 3) - 1L
                                let newPayload = ((int64 len >>> 3) <<< 1) ||| (payload &&& 1L)
                                store32i (a + 16L) (int32 (((-(newPayload + 1L)) <<< 3) ||| 1L)) |> ignore
            3
        @>

        define "obj_get_prototype" <@ fun (obj: Val) ->
            let tag = int32 obj &&& 7
            if tag = 0 && int32 obj <> 0 then
                let absObj = toAbsolute obj
                let heapTag = load8i absObj
                if heapTag = 2L then
                    let shapeTableBase = load64i(contextBase() + shapeTableOffset2)
                    let shapeId = int64 (load32i(absObj + 4L))
                    let descAddr = shapeTableBase + (shapeId >>> 8) * shapeDescSize2
                    let flags = int64 (Shape.flagsPtr (Shape.header descAddr) |> deref)
                    if (flags &&& 1L) <> 0L then
                        let objHdr = JsObject.header absObj
                        let propsRef = int64 (JsObject.propsRef objHdr)
                        let proto =
                            if propsRef <> 0L && (propsRef &&& 7L) = 0L then
                                let protoSlot = JsObject.slotPtr objHdr 0L
                                (protoSlot .*-> fun s -> s.Value) |> deref
                            else
                                0
                        if proto <> 0 then proto else int32 (load64i(contextBase() + objectProtoOffset2))
                    else
                        int32 (load64i(contextBase() + objectProtoOffset2))
                elif heapTag = 3L then
                    let companionRaw = load32i(absObj + 8L)
                    let mutable storedProto = 0
                    if int32 companionRaw <> 0 && (int32 companionRaw &&& 7) = 0 then
                        let mutable compAbs = toAbsolute companionRaw
                        let mutable compTag = load8i compAbs
                        while compTag = 7L do
                            let fwd = load32i(compAbs + 4L)
                            compAbs <- toAbsolute fwd
                            compTag <- load8i compAbs
                        if compTag = 2L then
                            let shapeTableBase = load64i(contextBase() + shapeTableOffset2)
                            let shapeId = int64 (load32i(compAbs + 4L))
                            let descAddr = shapeTableBase + (shapeId >>> 8) * shapeDescSize2
                            let propCount = int64 (Shape.propCountPtr (Shape.header descAddr) |> deref)
                            let mutable blk = descAddr
                            let mutable bj = 0L
                            let mutable pi = 0L
                            while pi < propCount && storedProto = 0 do
                                if bj >= maxPB2 then
                                    blk <- load64i(blk + shapeHeaderSize2 + maxPB2 * propDescSize2)
                                    bj <- 0L
                                let pd = blk + shapeHeaderSize2 + bj * propDescSize2
                                if load64i(pd + descNameHashOffset2) = protoHash2 then
                                    let si = (int64 (load32i(pd + descSlotIndexOffset2))) &&& 0xFFFFL
                                    let compHdr = JsObject.header compAbs
                                    let protoSlot = JsObject.slotPtr compHdr si
                                    storedProto <- (protoSlot .*-> fun s -> s.Value) |> deref
                                else
                                    bj <- bj + 1L
                                    pi <- pi + 1L
                    if storedProto <> 0 then storedProto else int32 (load64i(contextBase() + functionProtoOffset2))
                elif heapTag = 4L then
                    // Arrays store length/companion inline, not slot 0: arr_get_proto.
                    let arrProtoFn = load64i Js.QuoteLang.JsHeap.arrayPrototypeCellAddress
                    if arrProtoFn = 0L then int32 (load64i(contextBase() + arrayProtoOffset2))
                    else int32 (callIndirect1 arrProtoFn (heapRef absObj))
                elif heapTag = 1L then
                    int32 (load64i(contextBase() + stringProtoOffset2))
                elif heapTag = 0L then
                    int32 (load64i(contextBase() + numberProtoOffset2))
                elif heapTag = 5L then
                    // Symbols currently expose no dedicated prototype slot here.
                    3
                else
                    3  // undefined for non-objects
            elif tag = 1 then
                int32 (load64i(contextBase() + numberProtoOffset2))
            elif tag = 4 || tag = 5 then
                int32 (load64i(contextBase() + booleanProtoOffset2))
            else
                3  // undefined
        @>

        // obj_set_prototype: write [[Prototype]] for ordinary objects and function constructors.
        // Function constructors store their constructor [[Prototype]] in the function companion
        // side table so it does not collide with the public `.prototype` instance object.
        define "obj_set_prototype" <@ fun (obj: Val) (proto: Val) ->
            let tag = int32 obj &&& 7
            if tag = 0 && int32 obj <> 0 then
                let mutable absObj = toAbsolute obj
                let heapTag = load8i absObj
                if heapTag = 2L then
                    let shapeTableBase = load64i(contextBase() + shapeTableOffset2)
                    let curShapeId = int64 (load32i(absObj + 4L))
                    let curDescAddr = shapeTableBase + (curShapeId >>> 8) * shapeDescSize2
                    let curFlags = int64 (Shape.flagsPtr (Shape.header curDescAddr) |> deref)
                    if (curFlags &&& 1L) <> 0L then
                        store32i (absObj + 8L) (int32 proto) |> ignore
                    else
                        let curPropCount = int64 (Shape.propCountPtr (Shape.header curDescAddr) |> deref)
                        let curGcSlotCount = int64 (load32int absObj) >>> 16
                        let curValueCap = if curGcSlotCount > 1L then curGcSlotCount - 2L else 0L
                        if curPropCount >= curValueCap then
                            let newValueCap = if curValueCap * 2L > curPropCount + 1L then curValueCap * 2L else curPropCount + 17L
                            let newObjSize = (8L + (newValueCap + 1L) * 4L + 7L) &&& ~~~7L
                            let newGcSlotCount = (newObjSize - 4L) / 4L
                            let oldObjSize = 4L + curGcSlotCount * 4L
                            let newAbs = allocBytes newObjSize
                            let mutable copyI = 0L
                            while copyI < oldObjSize do
                                store32i(newAbs + copyI) (int32 (load32i(absObj + copyI))) |> ignore
                                copyI <- copyI + 4L
                            while copyI < newObjSize do
                                store32i(newAbs + copyI) 0 |> ignore
                                copyI <- copyI + 4L
                            let oldHeader = int64 (load32i absObj)
                            store32i newAbs (int32 ((oldHeader &&& 0xFFFFL) ||| (newGcSlotCount <<< 16))) |> ignore
                            let oldOff = toOffset absObj
                            let newOff = toOffset newAbs
                            let alignedOldSize = (oldObjSize + 7L) &&& ~~~7L
                            let fwdSlots = (alignedOldSize - 8L) / 4L
                            store32i absObj (int32 ((fwdSlots <<< 16) ||| (oldHeader &&& 0xFF00L) ||| 7L)) |> ignore
                            store32i(absObj + 4L) (int32 newOff) |> ignore
                            if load32i(contextBase() + globalThisOffset2) = oldOff then
                                store32i(contextBase() + globalThisOffset2) (int32 newOff) |> ignore
                            absObj <- newAbs
                        let mutable shiftI = curPropCount
                        while shiftI > 0L do
                            store32i(absObj + 8L + shiftI * 4L) (int32 (load32i(absObj + 8L + (shiftI - 1L) * 4L))) |> ignore
                            shiftI <- shiftI - 1L
                        store32i (absObj + 8L) (int32 proto) |> ignore
                        let newShapeCounter = load64i(contextBase() + shapeCountOffset2)
                        store64i(contextBase() + shapeCountOffset2) (newShapeCounter + 1L) |> ignore
                        let newShapeId = (newShapeCounter <<< 8) ||| 2L
                        let newDescAddr = shapeTableBase + newShapeCounter * shapeDescSize2
                        store32i(newDescAddr + propCountFieldOffset2) (int32 curPropCount) |> ignore
                        let rawSize = 8L + (curPropCount + 1L) * 4L
                        store32i(newDescAddr + objectSizeFieldOffset2) (int32 ((rawSize + 7L) &&& ~~~7L)) |> ignore
                        store32i(newDescAddr + flagsFieldOffset2) (int32 ((curFlags ||| 1L) &&& ~~~8L)) |> ignore
                        store32i(newDescAddr + validityCellIdxFieldOffset2) 0 |> ignore
                        let oldCellIdx = int64 (load32i(curDescAddr + validityCellIdxFieldOffset2))
                        if oldCellIdx > 0L then
                            store32i(load64i(contextBase() + validityCellBaseOffset2) + oldCellIdx) 0 |> ignore
                        let mutable srcBlk = curDescAddr
                        let mutable srcJ = 0L
                        let mutable dstBlk = newDescAddr
                        let mutable dstJ = 0L
                        let mutable copyDescI = 0L
                        while copyDescI < curPropCount do
                            if srcJ >= maxPB2 then
                                srcBlk <- load64i(srcBlk + shapeHeaderSize2 + maxPB2 * propDescSize2)
                                srcJ <- 0L
                            if dstJ >= maxPB2 then
                                let ovIdx = load64i(contextBase() + shapeCountOffset2)
                                store64i(contextBase() + shapeCountOffset2) (ovIdx + 1L) |> ignore
                                let ovAddr = shapeTableBase + ovIdx * shapeDescSize2
                                store64i(dstBlk + shapeHeaderSize2 + maxPB2 * propDescSize2) ovAddr |> ignore
                                store32i ovAddr 0 |> ignore
                                store32i(ovAddr + 4L) 0 |> ignore
                                store32i(ovAddr + 8L) 0 |> ignore
                                store32i(ovAddr + 12L) 0 |> ignore
                                dstBlk <- ovAddr
                                dstJ <- 0L
                            let srcD = srcBlk + shapeHeaderSize2 + srcJ * propDescSize2
                            let dstD = dstBlk + shapeHeaderSize2 + dstJ * propDescSize2
                            store64i(dstD + descNameHashOffset2) (load64i(srcD + descNameHashOffset2)) |> ignore
                            let rawSlot = int64 (load32i(srcD + descSlotIndexOffset2))
                            let shiftedSlot = (rawSlot &&& 0xFFFF0000L) ||| ((rawSlot &&& 0xFFFFL) + 1L)
                            store32i(dstD + descSlotIndexOffset2) (int32 shiftedSlot) |> ignore
                            store32i(dstD + descNameStrOffset2) (int32 (load32i(srcD + descNameStrOffset2))) |> ignore
                            store32i(dstD + descNameSymbolOffset2) (int32 (load32i(srcD + descNameSymbolOffset2))) |> ignore
                            srcJ <- srcJ + 1L
                            dstJ <- dstJ + 1L
                            copyDescI <- copyDescI + 1L
                        store32i(absObj + 4L) (int32 newShapeId) |> ignore
                    obj
                elif heapTag = 4L then
                    // An array's [[Prototype]] lives in its companion's hidden storage
                    // (arr_get_proto); Array.prototype is recorded as "none".
                    if int64 proto = 2L || ((int64 proto &&& 7L) = 0L && int64 proto <> 0L) then
                        let setFn = load64i Js.QuoteLang.JsHeap.hiddenSlotSetCellAddress
                        if setFn <> 0L then
                            let stored = if int64 proto = load64i(contextBase() + arrayProtoOffset2) then 3L else int64 proto
                            callIndirect3 setFn (int64 obj) Js.QuoteLang.JsHeap.HiddenSlot.arrayPrototype stored |> ignore
                    obj
                else
                    obj
            else
                obj
        @>

        // Wrappers for Object static methods. Native method adapters pass the
        // receiver as the first argument, so these explicitly ignore `_this`.
        define "js_object_get_prototype" <@ fun (_this: Val) (obj: Val) ->
            let tag = int32 obj &&& 7
            if tag = 0 && int32 obj <> 0 then
                let mutable absObj = toAbsolute obj
                let mutable heapTag0 = load8i absObj
                while heapTag0 = 7L do
                    let fwd = load32i (absObj + 4L)
                    absObj <- toAbsolute fwd
                    heapTag0 <- load8i absObj
                let heapTag = load8i absObj
                if heapTag = 2L then
                    let shapeTableBase = load64i(contextBase() + shapeTableOffset2)
                    let shapeId = int64 (load32i(absObj + 4L))
                    let descAddr = shapeTableBase + (shapeId >>> 8) * shapeDescSize2
                    let flags = int64 (Shape.flagsPtr (Shape.header descAddr) |> deref)
                    if (flags &&& 1L) <> 0L then
                        let objHdr = JsObject.header absObj
                        let propsRef = int64 (JsObject.propsRef objHdr)
                        let proto =
                            if propsRef <> 0L && (propsRef &&& 7L) = 0L then
                                let protoSlot = JsObject.slotPtr objHdr 0L
                                (protoSlot .*-> fun s -> s.Value) |> deref
                            else
                                0
                        if proto <> 0 then proto else int32 (load64i(contextBase() + objectProtoOffset2))
                    else
                        int32 (load64i(contextBase() + objectProtoOffset2))
                elif heapTag = 3L then
                    let companionRaw = load32i(absObj + 8L)
                    let mutable storedProto = 0
                    if int32 companionRaw <> 0 && (int32 companionRaw &&& 7) = 0 then
                        let mutable compAbs = toAbsolute companionRaw
                        let mutable compTag = load8i compAbs
                        while compTag = 7L do
                            let fwd = load32i(compAbs + 4L)
                            compAbs <- toAbsolute fwd
                            compTag <- load8i compAbs
                        if compTag = 2L then
                            let shapeTableBase = load64i(contextBase() + shapeTableOffset2)
                            let shapeId = int64 (load32i(compAbs + 4L))
                            let descAddr = shapeTableBase + (shapeId >>> 8) * shapeDescSize2
                            let propCount = int64 (Shape.propCountPtr (Shape.header descAddr) |> deref)
                            let mutable blk = descAddr
                            let mutable bj = 0L
                            let mutable pi = 0L
                            while pi < propCount && storedProto = 0 do
                                if bj >= maxPB2 then
                                    blk <- load64i(blk + shapeHeaderSize2 + maxPB2 * propDescSize2)
                                    bj <- 0L
                                let pd = blk + shapeHeaderSize2 + bj * propDescSize2
                                if load64i(pd + descNameHashOffset2) = protoHash2 then
                                    let si = (int64 (load32i(pd + descSlotIndexOffset2))) &&& 0xFFFFL
                                    let compHdr = JsObject.header compAbs
                                    let protoSlot = JsObject.slotPtr compHdr si
                                    storedProto <- (protoSlot .*-> fun s -> s.Value) |> deref
                                else
                                    bj <- bj + 1L
                                    pi <- pi + 1L
                    if storedProto <> 0 then storedProto else int32 (load64i(contextBase() + functionProtoOffset2))
                elif heapTag = 4L then
                    let arrProtoFn = load64i Js.QuoteLang.JsHeap.arrayPrototypeCellAddress
                    if arrProtoFn = 0L then int32 (load64i(contextBase() + arrayProtoOffset2))
                    else int32 (callIndirect1 arrProtoFn (heapRef absObj))
                elif heapTag = 1L then
                    int32 (load64i(contextBase() + stringProtoOffset2))
                elif heapTag = 0L then
                    int32 (load64i(contextBase() + numberProtoOffset2))
                elif heapTag = 5L then
                    3
                else
                    3
            elif tag = 1 then
                int32 (load64i(contextBase() + numberProtoOffset2))
            elif tag = 4 || tag = 5 then
                int32 (load64i(contextBase() + booleanProtoOffset2))
            else
                3
        @>

        define "js_object_set_prototype" <@ fun (_this: Val) (obj: Val) (proto: Val) ->
            let tag = int32 obj &&& 7
            if tag = 0 && int32 obj <> 0 then
                let mutable absObj = toAbsolute obj
                let mutable heapTag0 = load8i absObj
                while heapTag0 = 7L do
                    let fwd = load32i (absObj + 4L)
                    absObj <- toAbsolute fwd
                    heapTag0 <- load8i absObj
                let heapTag = load8i absObj
                if heapTag = 2L then
                    let shapeTableBase = load64i(contextBase() + shapeTableOffset2)
                    let curShapeId = int64 (load32i(absObj + 4L))
                    let curDescAddr = shapeTableBase + (curShapeId >>> 8) * shapeDescSize2
                    let curFlags = int64 (Shape.flagsPtr (Shape.header curDescAddr) |> deref)
                    if (curFlags &&& 1L) <> 0L then
                        store32i (absObj + 8L) (int32 proto) |> ignore
                    else
                        let curPropCount = int64 (Shape.propCountPtr (Shape.header curDescAddr) |> deref)
                        let curGcSlotCount = int64 (load32int absObj) >>> 16
                        let curValueCap = if curGcSlotCount > 1L then curGcSlotCount - 2L else 0L
                        if curPropCount >= curValueCap then
                            let newValueCap = if curValueCap * 2L > curPropCount + 1L then curValueCap * 2L else curPropCount + 17L
                            let newObjSize = (8L + (newValueCap + 1L) * 4L + 7L) &&& ~~~7L
                            let newGcSlotCount = (newObjSize - 4L) / 4L
                            let oldObjSize = 4L + curGcSlotCount * 4L
                            let newAbs = allocBytes newObjSize
                            let mutable copyI = 0L
                            while copyI < oldObjSize do
                                store32i(newAbs + copyI) (int32 (load32i(absObj + copyI))) |> ignore
                                copyI <- copyI + 4L
                            while copyI < newObjSize do
                                store32i(newAbs + copyI) 0 |> ignore
                                copyI <- copyI + 4L
                            let oldHeader = int64 (load32i absObj)
                            store32i newAbs (int32 ((oldHeader &&& 0xFFFFL) ||| (newGcSlotCount <<< 16))) |> ignore
                            let oldOff = toOffset absObj
                            let newOff = toOffset newAbs
                            let alignedOldSize = (oldObjSize + 7L) &&& ~~~7L
                            let fwdSlots = (alignedOldSize - 8L) / 4L
                            store32i absObj (int32 ((fwdSlots <<< 16) ||| (oldHeader &&& 0xFF00L) ||| 7L)) |> ignore
                            store32i(absObj + 4L) (int32 newOff) |> ignore
                            if load32i(contextBase() + globalThisOffset2) = oldOff then
                                store32i(contextBase() + globalThisOffset2) (int32 newOff) |> ignore
                            absObj <- newAbs
                        let mutable shiftI = curPropCount
                        while shiftI > 0L do
                            store32i(absObj + 8L + shiftI * 4L) (int32 (load32i(absObj + 8L + (shiftI - 1L) * 4L))) |> ignore
                            shiftI <- shiftI - 1L
                        store32i (absObj + 8L) (int32 proto) |> ignore
                        let newShapeCounter = load64i(contextBase() + shapeCountOffset2)
                        store64i(contextBase() + shapeCountOffset2) (newShapeCounter + 1L) |> ignore
                        let newShapeId = (newShapeCounter <<< 8) ||| 2L
                        let newDescAddr = shapeTableBase + newShapeCounter * shapeDescSize2
                        store32i(newDescAddr + propCountFieldOffset2) (int32 curPropCount) |> ignore
                        let rawSize = 8L + (curPropCount + 1L) * 4L
                        store32i(newDescAddr + objectSizeFieldOffset2) (int32 ((rawSize + 7L) &&& ~~~7L)) |> ignore
                        store32i(newDescAddr + flagsFieldOffset2) (int32 ((curFlags ||| 1L) &&& ~~~8L)) |> ignore
                        store32i(newDescAddr + validityCellIdxFieldOffset2) 0 |> ignore
                        let oldCellIdx = int64 (load32i(curDescAddr + validityCellIdxFieldOffset2))
                        if oldCellIdx > 0L then
                            store32i(load64i(contextBase() + validityCellBaseOffset2) + oldCellIdx) 0 |> ignore
                        let mutable srcBlk = curDescAddr
                        let mutable srcJ = 0L
                        let mutable dstBlk = newDescAddr
                        let mutable dstJ = 0L
                        let mutable copyDescI = 0L
                        while copyDescI < curPropCount do
                            if srcJ >= maxPB2 then
                                srcBlk <- load64i(srcBlk + shapeHeaderSize2 + maxPB2 * propDescSize2)
                                srcJ <- 0L
                            if dstJ >= maxPB2 then
                                let ovIdx = load64i(contextBase() + shapeCountOffset2)
                                store64i(contextBase() + shapeCountOffset2) (ovIdx + 1L) |> ignore
                                let ovAddr = shapeTableBase + ovIdx * shapeDescSize2
                                store64i(dstBlk + shapeHeaderSize2 + maxPB2 * propDescSize2) ovAddr |> ignore
                                store32i ovAddr 0 |> ignore
                                store32i(ovAddr + 4L) 0 |> ignore
                                store32i(ovAddr + 8L) 0 |> ignore
                                store32i(ovAddr + 12L) 0 |> ignore
                                dstBlk <- ovAddr
                                dstJ <- 0L
                            let srcD = srcBlk + shapeHeaderSize2 + srcJ * propDescSize2
                            let dstD = dstBlk + shapeHeaderSize2 + dstJ * propDescSize2
                            store64i(dstD + descNameHashOffset2) (load64i(srcD + descNameHashOffset2)) |> ignore
                            let rawSlot = int64 (load32i(srcD + descSlotIndexOffset2))
                            let shiftedSlot = (rawSlot &&& 0xFFFF0000L) ||| ((rawSlot &&& 0xFFFFL) + 1L)
                            store32i(dstD + descSlotIndexOffset2) (int32 shiftedSlot) |> ignore
                            store32i(dstD + descNameStrOffset2) (int32 (load32i(srcD + descNameStrOffset2))) |> ignore
                            store32i(dstD + descNameSymbolOffset2) (int32 (load32i(srcD + descNameSymbolOffset2))) |> ignore
                            srcJ <- srcJ + 1L
                            dstJ <- dstJ + 1L
                            copyDescI <- copyDescI + 1L
                        store32i(absObj + 4L) (int32 newShapeId) |> ignore
                    obj
                elif heapTag = 4L then
                    // An array's [[Prototype]] lives in its companion's hidden storage
                    // (arr_get_proto); Array.prototype is recorded as "none".
                    if int64 proto = 2L || ((int64 proto &&& 7L) = 0L && int64 proto <> 0L) then
                        let setFn = load64i Js.QuoteLang.JsHeap.hiddenSlotSetCellAddress
                        if setFn <> 0L then
                            let stored = if int64 proto = load64i(contextBase() + arrayProtoOffset2) then 3L else int64 proto
                            callIndirect3 setFn (int64 obj) Js.QuoteLang.JsHeap.HiddenSlot.arrayPrototype stored |> ignore
                    obj
                elif heapTag = 3L then
                    let mutable companionRaw = load32i(absObj + 8L)
                    let mutable companionAbs = 0L
                    let mutable companionOk = 0L
                    if int32 companionRaw <> 0 && (int32 companionRaw &&& 7) = 0 then
                        companionAbs <- toAbsolute companionRaw
                        let mutable companionTag = load8i companionAbs
                        while companionTag = 7L do
                            companionRaw <- load32i(companionAbs + 4L)
                            store32i(absObj + 8L) (int32 companionRaw) |> ignore
                            companionAbs <- toAbsolute companionRaw
                            companionTag <- load8i companionAbs
                        if companionTag = 2L then companionOk <- 1L
                    if companionOk = 0L then
                        companionAbs <- allocPtr()
                        let companionEnd = companionAbs + 512L
                        store32i companionAbs (int32 (Js.QuoteLang.TypedPtr.HeapTags.Object ||| (Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic <<< Js.QuoteLang.TypedPtr.HeapHeader.MagicShift) ||| (126L <<< Js.QuoteLang.TypedPtr.HeapHeader.SlotCountShift))) |> ignore
                        store32i(companionAbs + 4L) emptyShapeId2 |> ignore
                        let mutable zi = 8L
                        while zi < 512L do
                            store64i(companionAbs + zi) 0L |> ignore
                            zi <- zi + 8L
                        companionRaw <- toOffset companionAbs
                        store32i(absObj + 8L) (int32 companionRaw) |> ignore
                        allocPtrSet companionEnd |> ignore
                    let shapeTableBase = load64i(contextBase() + shapeTableOffset2)
                    let curShapeId = int64 (load32i(companionAbs + 4L))
                    let curDescAddr = shapeTableBase + (curShapeId >>> 8) * shapeDescSize2
                    let curPropCount = int64 (Shape.propCountPtr (Shape.header curDescAddr) |> deref)
                    let mutable foundSlot = -1L
                    let mutable blk = curDescAddr
                    let mutable bj = 0L
                    let mutable pi = 0L
                    while pi < curPropCount && foundSlot < 0L do
                        if bj >= maxPB2 then
                            blk <- load64i(blk + shapeHeaderSize2 + maxPB2 * propDescSize2)
                            bj <- 0L
                        let pd = blk + shapeHeaderSize2 + bj * propDescSize2
                        if load64i(pd + descNameHashOffset2) = protoHash2 then
                            foundSlot <- (int64 (load32i(pd + descSlotIndexOffset2))) &&& 0xFFFFL
                        else
                            bj <- bj + 1L
                            pi <- pi + 1L
                    if foundSlot >= 0L then
                        store32i(companionAbs + 8L + foundSlot * 4L) (int32 proto) |> ignore
                    else
                        let curFlags = int64 (Shape.flagsPtr (Shape.header curDescAddr) |> deref)
                        let hasProtoSlot = curFlags &&& 1L
                        let newSlotIdx = curPropCount + hasProtoSlot
                        // The name is allocated before the block is taken: an allocation can
                        // collect, and a name is written only into a block taken since the
                        // last collection (the collector's shape scan mark, slot 184).
                        let protoNameStr = Str.literal "__proto__"
                        let newShapeCounter = load64i(contextBase() + shapeCountOffset2)
                        store64i(contextBase() + shapeCountOffset2) (newShapeCounter + 1L) |> ignore
                        let newShapeId = (newShapeCounter <<< 8) ||| 2L
                        let newDescAddr = shapeTableBase + newShapeCounter * shapeDescSize2
                        let newPropCount = curPropCount + 1L
                        store32i(newDescAddr + propCountFieldOffset2) (int32 newPropCount) |> ignore
                        let rawSize = 8L + (newPropCount + hasProtoSlot) * 4L
                        store32i(newDescAddr + objectSizeFieldOffset2) (int32 ((rawSize + 7L) &&& ~~~7L)) |> ignore
                        store32i(newDescAddr + flagsFieldOffset2) (int32 (curFlags ||| 0x800L)) |> ignore
                        store32i(newDescAddr + validityCellIdxFieldOffset2) 0 |> ignore
                        let oldCellIdx = int64 (load32i(curDescAddr + validityCellIdxFieldOffset2))
                        if oldCellIdx > 0L then
                            store32i(load64i(contextBase() + validityCellBaseOffset2) + oldCellIdx) 0 |> ignore
                        let mutable ci = 0L
                        while ci < curPropCount do
                            let srcD = curDescAddr + shapeHeaderSize2 + ci * propDescSize2
                            let dstD = newDescAddr + shapeHeaderSize2 + ci * propDescSize2
                            store64i(dstD + descNameHashOffset2) (load64i(srcD + descNameHashOffset2)) |> ignore
                            store32i(dstD + descSlotIndexOffset2) (int32 (load32i(srcD + descSlotIndexOffset2))) |> ignore
                            store32i(dstD + descNameStrOffset2) (int32 (load32i(srcD + descNameStrOffset2))) |> ignore
                            store32i(dstD + descNameSymbolOffset2) (int32 (load32i(srcD + descNameSymbolOffset2))) |> ignore
                            ci <- ci + 1L
                        let newPropDesc = newDescAddr + shapeHeaderSize2 + curPropCount * propDescSize2
                        store64i(newPropDesc + descNameHashOffset2) protoHash2 |> ignore
                        store32i(newPropDesc + descSlotIndexOffset2) (int32 newSlotIdx) |> ignore
                        store32i(newPropDesc + descNameStrOffset2) (int32 protoNameStr) |> ignore
                        store32i(newPropDesc + descNameSymbolOffset2) 0 |> ignore
                        store32i(companionAbs + 4L) (int32 newShapeId) |> ignore
                        store32i(companionAbs + 8L + newSlotIdx * 4L) (int32 proto) |> ignore
                    obj
                else
                    obj
            else
                obj
        @>

        define "js_object_get_prototype_static" <@ fun (obj: Val) ->
            let tag = int32 obj &&& 7
            if tag = 0 && int32 obj <> 0 then
                let mutable absObj = toAbsolute obj
                let mutable heapTag0 = load8i absObj
                while heapTag0 = 7L do
                    let fwd = load32i (absObj + 4L)
                    absObj <- toAbsolute fwd
                    heapTag0 <- load8i absObj
                let heapTag = load8i absObj
                if heapTag = 2L then
                    let shapeTableBase = load64i(contextBase() + shapeTableOffset2)
                    let shapeId = int64 (load32i(absObj + 4L))
                    let descAddr = shapeTableBase + (shapeId >>> 8) * shapeDescSize2
                    let flags = int64 (Shape.flagsPtr (Shape.header descAddr) |> deref)
                    if (flags &&& 1L) <> 0L then
                        let objHdr = JsObject.header absObj
                        let propsRef = int64 (JsObject.propsRef objHdr)
                        let proto =
                            if propsRef <> 0L && (propsRef &&& 7L) = 0L then
                                let protoSlot = JsObject.slotPtr objHdr 0L
                                (protoSlot .*-> fun s -> s.Value) |> deref
                            else
                                0
                        if proto <> 0 then proto else int32 (load64i(contextBase() + objectProtoOffset2))
                    else
                        int32 (load64i(contextBase() + objectProtoOffset2))
                elif heapTag = 3L then
                    let companionRaw = load32i(absObj + 8L)
                    let mutable storedProto = 0
                    if int32 companionRaw <> 0 && (int32 companionRaw &&& 7) = 0 then
                        let mutable compAbs = toAbsolute companionRaw
                        let mutable compTag = load8i compAbs
                        while compTag = 7L do
                            let fwd = load32i(compAbs + 4L)
                            compAbs <- toAbsolute fwd
                            compTag <- load8i compAbs
                        if compTag = 2L then
                            let shapeTableBase = load64i(contextBase() + shapeTableOffset2)
                            let shapeId = int64 (load32i(compAbs + 4L))
                            let descAddr = shapeTableBase + (shapeId >>> 8) * shapeDescSize2
                            let propCount = int64 (Shape.propCountPtr (Shape.header descAddr) |> deref)
                            let mutable blk = descAddr
                            let mutable bj = 0L
                            let mutable pi = 0L
                            while pi < propCount && storedProto = 0 do
                                if bj >= maxPB2 then
                                    blk <- load64i(blk + shapeHeaderSize2 + maxPB2 * propDescSize2)
                                    bj <- 0L
                                let pd = blk + shapeHeaderSize2 + bj * propDescSize2
                                if load64i(pd + descNameHashOffset2) = protoHash2 then
                                    let si = (int64 (load32i(pd + descSlotIndexOffset2))) &&& 0xFFFFL
                                    let compHdr = JsObject.header compAbs
                                    let protoSlot = JsObject.slotPtr compHdr si
                                    storedProto <- (protoSlot .*-> fun s -> s.Value) |> deref
                                else
                                    bj <- bj + 1L
                                    pi <- pi + 1L
                    if storedProto <> 0 then storedProto else int32 (load64i(contextBase() + functionProtoOffset2))
                elif heapTag = 4L then
                    let arrProtoFn = load64i Js.QuoteLang.JsHeap.arrayPrototypeCellAddress
                    if arrProtoFn = 0L then int32 (load64i(contextBase() + arrayProtoOffset2))
                    else int32 (callIndirect1 arrProtoFn (heapRef absObj))
                elif heapTag = 1L then
                    int32 (load64i(contextBase() + stringProtoOffset2))
                elif heapTag = 0L then
                    int32 (load64i(contextBase() + numberProtoOffset2))
                elif heapTag = 5L then
                    3
                else
                    3
            elif tag = 1 then
                int32 (load64i(contextBase() + numberProtoOffset2))
            elif tag = 4 || tag = 5 then
                int32 (load64i(contextBase() + booleanProtoOffset2))
            else
                3
        @>

        define "js_object_set_prototype_static" <@ fun (obj: Val) (proto: Val) ->
            let tag = int32 obj &&& 7
            if tag = 0 && int32 obj <> 0 then
                let mutable absObj = toAbsolute obj
                let mutable heapTag0 = load8i absObj
                while heapTag0 = 7L do
                    let fwd = load32i (absObj + 4L)
                    absObj <- toAbsolute fwd
                    heapTag0 <- load8i absObj
                let heapTag = load8i absObj
                if heapTag = 2L then
                    let shapeTableBase = load64i(contextBase() + shapeTableOffset2)
                    let objHdr = JsObject.header absObj
                    let curShapeId = int64 (JsObject.shapeId objHdr)
                    let curDescHdr = Shape.header (shapeTableBase + (curShapeId >>> 8) * shapeDescSize2)
                    let curFlags = int64 (Shape.flagsPtr curDescHdr |> deref)
                    if (curFlags &&& 1L) <> 0L then
                        let propsRef = int64 (JsObject.propsRef objHdr)
                        if propsRef <> 0L && (propsRef &&& 7L) = 0L then
                            let propsHdr = JsObject.propsArray objHdr
                            let protoSlot = JsObject.slotPtr objHdr 0L
                            (protoSlot .*-> fun s -> s.Value) *<- int32 proto
                        // Same shape, new [[Prototype]]: inline caches of reads that went
                        // through this object to a prototype must miss (as for __proto__ =).
                        let cellIdx = int64 (Shape.validityCellIdxPtr curDescHdr |> deref)
                        if cellIdx > 0L then
                            store32i(load64i(contextBase() + validityCellBaseOffset2) + cellIdx) 0 |> ignore
                    else
                        let curPropCount = int64 (Shape.propCountPtr curDescHdr |> deref)
                        let newCap = curPropCount + 17L
                        let newPropsBytes = (4L + newCap * 4L + 7L) &&& ~~~7L
                        let newPropsAbs = allocBytes newPropsBytes
                        let mutable liveAbsObj = toAbsolute obj
                        let mutable liveTag0 = load8i liveAbsObj
                        while liveTag0 = 7L do
                            liveAbsObj <- toAbsolute (load32i (liveAbsObj + 4L))
                            liveTag0 <- load8i liveAbsObj
                        let objHdr = JsObject.header liveAbsObj
                        let oldPropsRef = int64 (JsObject.propsRef objHdr)
                        let oldPropsOk = oldPropsRef <> 0L && (oldPropsRef &&& 7L) = 0L
                        let oldPropsHdr = JsObject.propsArray objHdr
                        let newPropsHdr = JsPropsArray.header newPropsAbs
                        (newPropsHdr .*-> fun h -> h.Packed) *<- uint32 (Js.QuoteLang.TypedPtr.HeapTags.Props ||| (Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic <<< Js.QuoteLang.TypedPtr.HeapHeader.MagicShift) ||| (newCap <<< Js.QuoteLang.TypedPtr.HeapHeader.SlotCountShift))
                        let mutable slotI = 0L
                        let newSlots = JsPropsArray.slots newPropsHdr newCap
                        while slotI < newCap do
                            let slot = newSlots .@. slotI
                            (slot .*-> fun s -> s.Value) *<- 0
                            slotI <- slotI + 1L
                        if oldPropsOk then
                            slotI <- 0L
                            while slotI < curPropCount do
                                let srcSlot = JsPropsArray.slotPtr oldPropsHdr slotI
                                let dstSlot = newSlots .@. (slotI + 1L)
                                (dstSlot .*-> fun s -> s.Value) *<- ((srcSlot .*-> fun s -> s.Value) |> deref)
                                slotI <- slotI + 1L
                        let protoSlot = newSlots .@. 0L
                        (protoSlot .*-> fun s -> s.Value) *<- int32 proto
                        JsObject.propsRefPtr objHdr *<- int32 (toOffset newPropsAbs)
                        let newShapeCounter = load64i(contextBase() + shapeCountOffset2)
                        store64i(contextBase() + shapeCountOffset2) (newShapeCounter + 1L) |> ignore
                        let newShapeId = (newShapeCounter <<< 8) ||| 2L
                        let newDescHdr = Shape.header (shapeTableBase + newShapeCounter * shapeDescSize2)
                        Shape.propCountPtr newDescHdr *<- int32 curPropCount
                        let rawSize = 8L + (curPropCount + 1L) * 4L
                        Shape.objectSizePtr newDescHdr *<- int32 ((rawSize + 7L) &&& ~~~7L)
                        Shape.flagsPtr newDescHdr *<- int32 ((curFlags ||| 1L) &&& ~~~8L)
                        Shape.validityCellIdxPtr newDescHdr *<- 0
                        let oldCellIdx = int64 (Shape.validityCellIdxPtr curDescHdr |> deref)
                        if oldCellIdx > 0L then
                            store32i(load64i(contextBase() + validityCellBaseOffset2) + oldCellIdx) 0 |> ignore
                        let mutable ci = 0L
                        let mutable srcBlk = curDescHdr
                        let mutable srcJ = 0L
                        let mutable dstBlk = newDescHdr
                        let mutable dstJ = 0L
                        while ci < curPropCount do
                            if srcJ >= maxPB2 then
                                srcBlk <- Shape.nextBlockPtr srcBlk |> deref |> Shape.header
                                srcJ <- 0L
                            if dstJ >= maxPB2 then
                                let ovIdx = load64i(contextBase() + shapeCountOffset2)
                                store64i(contextBase() + shapeCountOffset2) (ovIdx + 1L) |> ignore
                                let ovAddr = shapeTableBase + ovIdx * shapeDescSize2
                                Shape.nextBlockPtr dstBlk *<- ovAddr
                                let ovHdr = Shape.header ovAddr
                                Shape.propCountPtr ovHdr *<- 0
                                Shape.objectSizePtr ovHdr *<- 0
                                Shape.flagsPtr ovHdr *<- 0
                                Shape.validityCellIdxPtr ovHdr *<- 0
                                dstBlk <- ovHdr
                                dstJ <- 0L
                            let srcD = Shape.propPtr srcBlk srcJ
                            let dstD = Shape.propPtr dstBlk dstJ
                            ShapeProp.nameHashPtr dstD *<- (ShapeProp.nameHashPtr srcD |> deref)
                            let rawSlot = int64 (ShapeProp.slotIndexPtr srcD |> deref)
                            ShapeProp.slotIndexPtr dstD *<- int32 ((rawSlot &&& 0xFFFF0000L) ||| ((rawSlot &&& 0xFFFFL) + 1L))
                            ShapeProp.nameStrPtr dstD *<- (ShapeProp.nameStrPtr srcD |> deref)
                            ShapeProp.nameSymbolPtr dstD *<- (ShapeProp.nameSymbolPtr srcD |> deref)
                            srcJ <- srcJ + 1L
                            dstJ <- dstJ + 1L
                            ci <- ci + 1L
                        (objHdr .*-> fun h -> h.ShapeId) *<- int32 newShapeId
                    obj
                elif heapTag = 4L then
                    // An array's [[Prototype]] lives in its companion's hidden storage
                    // (arr_get_proto); Array.prototype is recorded as "none".
                    if int64 proto = 2L || ((int64 proto &&& 7L) = 0L && int64 proto <> 0L) then
                        let setFn = load64i Js.QuoteLang.JsHeap.hiddenSlotSetCellAddress
                        if setFn <> 0L then
                            let stored = if int64 proto = load64i(contextBase() + arrayProtoOffset2) then 3L else int64 proto
                            callIndirect3 setFn (int64 obj) Js.QuoteLang.JsHeap.HiddenSlot.arrayPrototype stored |> ignore
                    obj
                elif heapTag = 3L then
                    let mutable companionRaw = load32i(absObj + 8L)
                    let mutable companionAbs = 0L
                    let mutable companionOk = 0L
                    if int32 companionRaw <> 0 && (int32 companionRaw &&& 7) = 0 then
                        companionAbs <- toAbsolute companionRaw
                        let mutable companionTag = load8i companionAbs
                        while companionTag = 7L do
                            companionRaw <- load32i(companionAbs + 4L)
                            store32i(absObj + 8L) (int32 companionRaw) |> ignore
                            companionAbs <- toAbsolute companionRaw
                            companionTag <- load8i companionAbs
                        if companionTag = 2L then companionOk <- 1L
                    if companionOk = 0L then
                        companionAbs <- allocPtr()
                        let propsAbs = companionAbs + companionObjectBytes2
                        let companionEnd = propsAbs + companionPropsBytes2
                        let compHdr0 = JsObject.header companionAbs
                        (compHdr0 .*-> fun h -> h.Packed) *<- int32 (Js.QuoteLang.TypedPtr.HeapTags.Object ||| (Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic <<< Js.QuoteLang.TypedPtr.HeapHeader.MagicShift) ||| (4L <<< Js.QuoteLang.TypedPtr.HeapHeader.SlotCountShift))
                        (compHdr0 .*-> fun h -> h.ShapeId) *<- emptyShapeId2
                        JsObject.propsRefPtr compHdr0 *<- int32 (toOffset propsAbs)
                        (JsObject.dynMapSlot compHdr0 .*-> fun s -> s.Value) *<- 0
                        (JsObject.hiddenStorageSlot compHdr0 .*-> fun s -> s.Value) *<- 0
                        let propsHdr0 = JsPropsArray.header propsAbs
                        (propsHdr0 .*-> fun h -> h.Packed) *<- uint32 (Js.QuoteLang.TypedPtr.HeapTags.Props ||| (Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic <<< Js.QuoteLang.TypedPtr.HeapHeader.MagicShift) ||| (companionPropsCap2 <<< Js.QuoteLang.TypedPtr.HeapHeader.SlotCountShift))
                        let mutable zi = 0L
                        while zi < companionPropsCap2 do
                            let slot = JsPropsArray.slotPtr propsHdr0 zi
                            (slot .*-> fun s -> s.Value) *<- 0
                            zi <- zi + 1L
                        companionRaw <- toOffset companionAbs
                        store32i(absObj + 8L) (int32 companionRaw) |> ignore
                        allocPtrSet companionEnd |> ignore
                    let shapeTableBase = load64i(contextBase() + shapeTableOffset2)
                    let mutable compHdr = JsObject.header companionAbs
                    let curShapeId = int64 (JsObject.shapeId compHdr)
                    let curDescHdr = Shape.header (shapeTableBase + (curShapeId >>> 8) * shapeDescSize2)
                    let curPropCount = int64 (Shape.propCountPtr curDescHdr |> deref)
                    let mutable foundSlot = -1L
                    let mutable blk = curDescHdr
                    let mutable bj = 0L
                    let mutable pi = 0L
                    while pi < curPropCount && foundSlot < 0L do
                        if bj >= maxPB2 then
                            blk <- Shape.nextBlockPtr blk |> deref |> Shape.header
                            bj <- 0L
                        let pd = Shape.propPtr blk bj
                        if ShapeProp.nameHashPtr pd |> deref = protoHash2 then
                            foundSlot <- (int64 (ShapeProp.slotIndexPtr pd |> deref)) &&& 0xFFFFL
                        else
                            bj <- bj + 1L
                            pi <- pi + 1L
                    if foundSlot >= 0L then
                        let propsHdr = JsObject.propsArray compHdr
                        let protoSlot = JsObject.slotPtr compHdr foundSlot
                        (protoSlot .*-> fun s -> s.Value) *<- int32 proto
                    else
                        let curFlags = int64 (Shape.flagsPtr curDescHdr |> deref)
                        let hasProtoSlot = curFlags &&& 1L
                        let newSlotIdx = curPropCount + hasProtoSlot
                        let propsRef = int64 (JsObject.propsRef compHdr)
                        let curCap =
                            if propsRef <> 0L && (propsRef &&& 7L) = 0L then
                                JsPropsArray.capacity (JsObject.propsArray compHdr)
                            else
                                0L
                        let compVal = Val (int32 companionRaw)
                        if newSlotIdx >= curCap then
                            let newCap = if curCap * 2L > newSlotIdx + 1L then curCap * 2L else newSlotIdx + 17L
                            let newPropsBytes = (4L + newCap * 4L + 7L) &&& ~~~7L
                            let newPropsAbs = allocBytes newPropsBytes
                            let liveCompAbs = toAbsolute compVal
                            let compHdrNow = JsObject.header liveCompAbs
                            let newPropsHdr = JsPropsArray.header newPropsAbs
                            (newPropsHdr .*-> fun h -> h.Packed) *<- uint32 (Js.QuoteLang.TypedPtr.HeapTags.Props ||| (Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic <<< Js.QuoteLang.TypedPtr.HeapHeader.MagicShift) ||| (newCap <<< Js.QuoteLang.TypedPtr.HeapHeader.SlotCountShift))
                            let mutable slotI = 0L
                            if curCap > 0L then
                                let oldPropsHdr = JsObject.propsArray compHdrNow
                                while slotI < curCap do
                                    let srcSlot = JsPropsArray.slotPtr oldPropsHdr slotI
                                    let dstSlot = JsPropsArray.slotPtr newPropsHdr slotI
                                    (dstSlot .*-> fun s -> s.Value) *<- ((srcSlot .*-> fun s -> s.Value) |> deref)
                                    slotI <- slotI + 1L
                            while slotI < newCap do
                                let dstSlot = JsPropsArray.slotPtr newPropsHdr slotI
                                (dstSlot .*-> fun s -> s.Value) *<- 0
                                slotI <- slotI + 1L
                            JsObject.propsRefPtr compHdrNow *<- int32 (toOffset newPropsAbs)
                            compHdr <- compHdrNow
                        // The name is allocated before the block is taken (see the path above).
                        let protoNameStr = Str.literal "__proto__"
                        let newShapeCounter = load64i(contextBase() + shapeCountOffset2)
                        store64i(contextBase() + shapeCountOffset2) (newShapeCounter + 1L) |> ignore
                        let newShapeId = (newShapeCounter <<< 8) ||| 2L
                        let newDescAddr = shapeTableBase + newShapeCounter * shapeDescSize2
                        let newPropCount = curPropCount + 1L
                        let newDescHdr = Shape.header newDescAddr
                        Shape.propCountPtr newDescHdr *<- int32 newPropCount
                        let rawSize = 8L + (newPropCount + hasProtoSlot) * 4L
                        Shape.objectSizePtr newDescHdr *<- int32 ((rawSize + 7L) &&& ~~~7L)
                        Shape.flagsPtr newDescHdr *<- int32 curFlags
                        Shape.validityCellIdxPtr newDescHdr *<- 0
                        let oldCellIdx = int64 (Shape.validityCellIdxPtr curDescHdr |> deref)
                        if oldCellIdx > 0L then
                            store32i(load64i(contextBase() + validityCellBaseOffset2) + oldCellIdx) 0 |> ignore
                        let mutable ci = 0L
                        let mutable srcBlk = curDescHdr
                        let mutable srcJ = 0L
                        let mutable dstBlk = newDescHdr
                        let mutable dstJ = 0L
                        while ci < curPropCount do
                            if srcJ >= maxPB2 then
                                srcBlk <- Shape.nextBlockPtr srcBlk |> deref |> Shape.header
                                srcJ <- 0L
                            if dstJ >= maxPB2 then
                                let ovIdx = load64i(contextBase() + shapeCountOffset2)
                                store64i(contextBase() + shapeCountOffset2) (ovIdx + 1L) |> ignore
                                let ovAddr = shapeTableBase + ovIdx * shapeDescSize2
                                Shape.nextBlockPtr dstBlk *<- ovAddr
                                let ovHdr = Shape.header ovAddr
                                Shape.propCountPtr ovHdr *<- 0
                                Shape.objectSizePtr ovHdr *<- 0
                                Shape.flagsPtr ovHdr *<- 0
                                Shape.validityCellIdxPtr ovHdr *<- 0
                                dstBlk <- ovHdr
                                dstJ <- 0L
                            let srcD = Shape.propPtr srcBlk srcJ
                            let dstD = Shape.propPtr dstBlk dstJ
                            ShapeProp.nameHashPtr dstD *<- (ShapeProp.nameHashPtr srcD |> deref)
                            ShapeProp.slotIndexPtr dstD *<- (ShapeProp.slotIndexPtr srcD |> deref)
                            ShapeProp.nameStrPtr dstD *<- (ShapeProp.nameStrPtr srcD |> deref)
                            ShapeProp.nameSymbolPtr dstD *<- (ShapeProp.nameSymbolPtr srcD |> deref)
                            srcJ <- srcJ + 1L
                            dstJ <- dstJ + 1L
                            ci <- ci + 1L
                        if dstJ >= maxPB2 then
                            let ovIdx = load64i(contextBase() + shapeCountOffset2)
                            store64i(contextBase() + shapeCountOffset2) (ovIdx + 1L) |> ignore
                            let ovAddr = shapeTableBase + ovIdx * shapeDescSize2
                            Shape.nextBlockPtr dstBlk *<- ovAddr
                            let ovHdr = Shape.header ovAddr
                            Shape.propCountPtr ovHdr *<- 0
                            Shape.objectSizePtr ovHdr *<- 0
                            Shape.flagsPtr ovHdr *<- 0
                            Shape.validityCellIdxPtr ovHdr *<- 0
                            dstBlk <- ovHdr
                            dstJ <- 0L
                        let newPropDesc = Shape.propPtr dstBlk dstJ
                        ShapeProp.nameHashPtr newPropDesc *<- protoHash2
                        ShapeProp.slotIndexPtr newPropDesc *<- int32 newSlotIdx
                        ShapeProp.nameStrPtr newPropDesc *<- int32 protoNameStr
                        ShapeProp.nameSymbolPtr newPropDesc *<- 0
                        let compHdrFinal = JsObject.header (toAbsolute compVal)
                        (compHdrFinal .*-> fun h -> h.ShapeId) *<- int32 newShapeId
                        let propsHdr = JsObject.propsArray compHdrFinal
                        let protoSlot = JsObject.slotPtr compHdrFinal newSlotIdx
                        (protoSlot .*-> fun s -> s.Value) *<- int32 proto
                    obj
                else
                    obj
            else
                obj
        @>

        let proxyShapeIdForObjectOps = int32 Js.Object.Shape.registry.ProxyShape.Id
        let largeArrayMapRefOffset2 = Js.QuoteLang.TypedPtr.Offsets.LargeArrayMapRef
        defineBuiltins <@
            /// The object that carries the shape (and with it the extensibility flag) of a
            /// function or an array: its companion, 0 when it has none yet (then it is
            /// extensible and has no own named property); -1 for any other value.
            /// A RegExp keeps its own named properties in its expando object (the word
            /// after its bytecode): that object carries its extensibility and integrity
            /// (lastIndex is not writable when the expando's shape has the frozen bit).
            let regexpExpandoAbs (reAbs: int64) =
                let bcLen = int64 (load32int (reAbs + 8L))
                let expando = load32i (reAbs + ((16L + bcLen + 7L) &&& ~~~7L))
                if int32 expando = 0 || (int32 expando &&& 7) <> 0 then 0L
                else
                    let mutable a = toAbsolute expando
                    while load8i a = 7L do
                        a <- toAbsolute (load32i (a + 4L))
                    if load8i a = 2L then a else 0L
            let isRegExpValue (obj: Val) =
                if (int32 obj &&& 7) <> 0 || int32 obj = 0 then false
                else
                    let mutable a = toAbsolute obj
                    while load8i a = 7L do
                        a <- toAbsolute (load32i (a + 4L))
                    load8i a = 6L
            let extensibilityCarrier (obj: Val) =
                if (int32 obj &&& 7) <> 0 || int32 obj = 0 then -1L
                else
                    let mutable absObj = toAbsolute obj
                    let mutable hdrTag = int64 (load32int absObj) &&& 0xFFL
                    while hdrTag = 7L do
                        absObj <- toAbsolute (load32i(absObj + 4L))
                        hdrTag <- int64 (load32int absObj) &&& 0xFFL
                    // A RegExp: its expando object (0, extensible, while it has none).
                    if hdrTag = 6L then regexpExpandoAbs absObj
                    elif hdrTag <> 3L && hdrTag <> 4L then -1L
                    else
                        let companionOffset =
                            if hdrTag = 3L then 8L
                            elif ((int64 (load32int absObj) >>> 16) &&& 0xFFFFL) = 0xFFFFL then largeArrayMapRefOffset2
                            else 4L
                        let companionRaw = load32i(absObj + companionOffset)
                        if (int32 companionRaw &&& 7) <> 0 || int32 companionRaw = 0 then 0L
                        else
                            let mutable companionAbs = toAbsolute companionRaw
                            let mutable companionTag = int64 (load32int companionAbs) &&& 0xFFL
                            while companionTag = 7L do
                                companionAbs <- toAbsolute (load32i(companionAbs + 4L))
                                companionTag <- int64 (load32int companionAbs) &&& 0xFFL
                            if companionTag = 2L then companionAbs else 0L

            let resolveOrdinaryObject (obj: Val) =
                let tag = int32 obj &&& 7
                if tag = 0 && int32 obj <> 0 then
                    let mutable absObj = toAbsolute obj
                    let mutable hdrTag = int64 (load32int absObj) &&& 0xFFL
                    while hdrTag = 7L do
                        let fwd = load32i(absObj + 4L)
                        absObj <- toAbsolute fwd
                        hdrTag <- int64 (load32int absObj) &&& 0xFFL
                    // A Proxy's +4 is its special shape and its remaining slots are
                    // target/handler payload, not ordinary property storage.
                    while hdrTag = 2L && int32 (load32i(absObj + 4L)) = proxyShapeIdForObjectOps do
                        let target = load32i(absObj + 12L)
                        if int32 target = 0 || (int32 target &&& 7) <> 0 then
                            hdrTag <- -1L
                        else
                            absObj <- toAbsolute target
                            hdrTag <- int64 (load32int absObj) &&& 0xFFL
                            while hdrTag = 7L do
                                absObj <- toAbsolute (load32i(absObj + 4L))
                                hdrTag <- int64 (load32int absObj) &&& 0xFFL
                    if hdrTag = 3L then
                        let companionRaw = load32i(absObj + 8L)
                        if (int32 companionRaw &&& 7) = 0 && int32 companionRaw <> 0 then
                            let mutable companionAbs = toAbsolute companionRaw
                            let mutable companionTag = int64 (load32int companionAbs) &&& 0xFFL
                            while companionTag = 7L do
                                let fwd = load32i(companionAbs + 4L)
                                companionAbs <- toAbsolute fwd
                                companionTag <- int64 (load32int companionAbs) &&& 0xFFL
                            if companionTag = 2L then companionAbs else 0L
                        else
                            0L
                    elif hdrTag = 2L then absObj
                    else 0L
                else
                    0L

            let objectShapeHeaderAddr (absObj: int64) =
                if absObj = 0L then
                    0L
                else
                    let shapeTableBase = load64i(contextBase() + shapeTableOffset2)
                    let curShapeId = int64 (load32i(absObj + 4L))
                    let curTableIdx = curShapeId >>> 8
                    shapeTableBase + curTableIdx * shapeDescSize2

            let hashNameValue (nameStr: Val) =
                let keyTag = int32 nameStr &&& 7
                if keyTag = 0 && int32 nameStr <> 0 then
                    let s = Str.open_ (Val (int32 nameStr))
                    let strLen = Str.length s
                    let mutable hashI = 0L
                    let mutable hash = ~~~0x340d631b7bdddcdaL
                    while hashI < strLen do
                        hash <- (hash ^^^ (Str.get s hashI)) * 0x100000001b3L
                        hashI <- hashI + 1L
                    hash
                else
                    -1L

            let js_object_prevent_extensions (obj: Val) =
                let carrier = extensibilityCarrier obj
                let absPtr = if carrier >= 0L then carrier else resolveOrdinaryObject obj
                if absPtr <> 0L then
                    let shapeTableBase = load64i(contextBase() + shapeTableOffset2)
                    let curHdr = Shape.header (objectShapeHeaderAddr absPtr)
                    let curPropCount = int64 (Shape.propCountPtr curHdr |> deref)
                    let oldFlags = int64 (Shape.flagsPtr curHdr |> deref)
                    if (oldFlags &&& 4L) = 0L then
                        let newShapeCounter = load64i(contextBase() + shapeCountOffset2)
                        store64i(contextBase() + shapeCountOffset2) (newShapeCounter + 1L) |> ignore
                        let newShapeId = (newShapeCounter <<< 8) ||| 2L
                        let newHdr = Shape.header (shapeTableBase + newShapeCounter * shapeDescSize2)
                        Shape.propCountPtr newHdr *<- (Shape.propCountPtr curHdr |> deref)
                        Shape.objectSizePtr newHdr *<- (Shape.objectSizePtr curHdr |> deref)
                        Shape.flagsPtr newHdr *<- int32 (oldFlags ||| 4L)
                        Shape.validityCellIdxPtr newHdr *<- 0
                        let oldCellIdx = int64 (Shape.validityCellIdxPtr curHdr |> deref)
                        if oldCellIdx > 0L then
                            let vcBase = load64i(contextBase() + validityCellBaseOffset2)
                            store32i(vcBase + oldCellIdx) 0 |> ignore
                        let mutable srcBlk = curHdr
                        let mutable dstBlk = newHdr
                        let mutable srcJ = 0L
                        let mutable dstJ = 0L
                        let mutable i = 0L
                        while i < curPropCount do
                            if srcJ >= maxPB2 then
                                srcBlk <- Shape.nextBlockPtr srcBlk |> deref |> Shape.header
                                srcJ <- 0L
                            if dstJ >= maxPB2 then
                                let ovIdx = load64i(contextBase() + shapeCountOffset2)
                                store64i(contextBase() + shapeCountOffset2) (ovIdx + 1L) |> ignore
                                let ovAddr = load64i(contextBase() + shapeTableOffset2) + ovIdx * shapeDescSize2
                                Shape.nextBlockPtr dstBlk *<- ovAddr
                                dstBlk <- Shape.header ovAddr
                                dstJ <- 0L
                            let srcDesc = Shape.propPtr srcBlk srcJ
                            let dstDesc = Shape.propPtr dstBlk dstJ
                            ShapeProp.nameHashPtr dstDesc *<- (ShapeProp.nameHashPtr srcDesc |> deref)
                            ShapeProp.slotIndexPtr dstDesc *<- (ShapeProp.slotIndexPtr srcDesc |> deref)
                            ShapeProp.nameStrPtr dstDesc *<- (ShapeProp.nameStrPtr srcDesc |> deref)
                            srcJ <- srcJ + 1L
                            dstJ <- dstJ + 1L
                            i <- i + 1L
                        store32i(absPtr + 4L) (int32 newShapeId) |> ignore
                    obj
                else
                    obj

            let js_object_is_extensible (obj: Val) =
                let carrier = extensibilityCarrier obj
                let absObj = if carrier >= 0L then carrier else resolveOrdinaryObject obj
                if carrier = 0L then
                    // A function or an array without a companion: nothing made it non-extensible.
                    5
                elif absObj <> 0L then
                    let curHdr = Shape.header (objectShapeHeaderAddr absObj)
                    let flags = int64 (Shape.flagsPtr curHdr |> deref)
                    if (flags &&& 4L) <> 0L then 4 else 5
                else
                    4

            let js_object_has_own (_this: Val) (obj: Val) (nameStr: Val) =
                let absObj = resolveOrdinaryObject obj
                let hash = hashNameValue nameStr
                if absObj <> 0L && (hash >= 0L || ((int32 nameStr &&& 7) = 0 && int32 nameStr <> 0)) then
                    let curBlk0 = objectShapeHeaderAddr absObj
                    let curPropCount = int64 (Shape.propCountPtr (Shape.header curBlk0) |> deref)
                    let mutable found = 4L
                    let mutable blk = curBlk0
                    let mutable bj = 0L
                    let mutable j = 0L
                    while j < curPropCount && found = 4L do
                        if bj >= maxPB2 then
                            blk <- load64i(blk + shapeHeaderSize2 + maxPB2 * propDescSize2)
                            bj <- 0L
                        let desc = blk + shapeHeaderSize2 + bj * propDescSize2
                        let h = load64i(desc + descNameHashOffset2)
                        let descName = load32i(desc + descNameStrOffset2)
                        let mutable nameMatches = false
                        if (int32 descName &&& 7) = 0 && int32 descName <> 0 && (int32 nameStr &&& 7) = 0 && int32 nameStr <> 0 then
                            let left = Str.open_ (Val (int32 descName))
                            let right = Str.open_ (Val (int32 nameStr))
                            let len = Str.length left
                            if len = Str.length right then
                                nameMatches <- true
                                let mutable k = 0L
                                while k < len && nameMatches do
                                    if Str.get left k <> Str.get right k then
                                        nameMatches <- false
                                    k <- k + 1L
                        if h = hash || nameMatches then
                            let rawSI = int64 (load32i(desc + descSlotIndexOffset2))
                            let si = rawSI &&& 0xFFFFL
                            let slotVal = int64 (load32i(absObj + 8L + si * 4L))
                            let rawFlags = (rawSI >>> 16) &&& 0xFFL
                            let effFlags = if (rawFlags &&& 0x80L) <> 0L then rawFlags &&& 0x7FL else 7L
                            let hasAccessor = (effFlags &&& 0x18L) <> 0L
                            if slotVal <> 7L || hasAccessor then
                                found <- 5L
                        bj <- bj + 1L
                        j <- j + 1L
                    // A function's intrinsic `name` / `length` are own properties too.
                    if found = 4L && (int32 obj &&& 7) = 0 && int32 obj <> 0 && (load8i (toAbsolute obj) = 3L || load8i (toAbsolute obj) = 7L)
                       && callIndirect3 (load64i Js.QuoteLang.JsHeap.fnMetaCellAddress) (int64 obj) 3L (int64 nameStr) <> int64 (mkSmi (-1)) then
                        5L
                    else
                        found
                elif (int32 obj &&& 7) = 0 && int32 obj <> 0 && (load8i (toAbsolute obj) = 3L || load8i (toAbsolute obj) = 7L)
                     && callIndirect3 (load64i Js.QuoteLang.JsHeap.fnMetaCellAddress) (int64 obj) 3L (int64 nameStr) <> int64 (mkSmi (-1)) then
                    5
                else
                    4

            js_object_has_own
        @>

        let largeArrayMapRefOffset3 = Js.QuoteLang.TypedPtr.Offsets.LargeArrayMapRef
        defineBuiltins <@
            /// A RegExp keeps its own named properties in its expando object (the word
            /// after its bytecode): that object carries its extensibility and integrity
            /// (lastIndex is not writable when the expando's shape has the frozen bit).
            let regexpExpandoAbs (reAbs: int64) =
                let bcLen = int64 (load32int (reAbs + 8L))
                let expando = load32i (reAbs + ((16L + bcLen + 7L) &&& ~~~7L))
                if int32 expando = 0 || (int32 expando &&& 7) <> 0 then 0L
                else
                    let mutable a = toAbsolute expando
                    while load8i a = 7L do
                        a <- toAbsolute (load32i (a + 4L))
                    if load8i a = 2L then a else 0L
            let isRegExpValue (obj: Val) =
                if (int32 obj &&& 7) <> 0 || int32 obj = 0 then false
                else
                    let mutable a = toAbsolute obj
                    while load8i a = 7L do
                        a <- toAbsolute (load32i (a + 4L))
                    load8i a = 6L
            let resolveFreezeSealTarget (obj: Val) =
                let tag = int32 obj &&& 7
                if tag = 0 && int32 obj <> 0 then
                    let mutable rawAbsPtr = toAbsolute obj
                    let mutable headerTag0 = int64 (load32int rawAbsPtr) &&& 0xFFL
                    while headerTag0 = 7L do
                        let fwd0 = load32i(rawAbsPtr + 4L)
                        rawAbsPtr <- toAbsolute fwd0
                        headerTag0 <- int64 (load32int rawAbsPtr) &&& 0xFFL
                    if headerTag0 = 2L || headerTag0 = 5L then
                        rawAbsPtr
                    elif headerTag0 = 6L then
                        regexpExpandoAbs rawAbsPtr
                    elif headerTag0 = 3L then
                        let companionRaw = load32i(rawAbsPtr + 8L)
                        if (int32 companionRaw &&& 7) = 0 && int32 companionRaw <> 0 then
                            let mutable companionAbs = toAbsolute companionRaw
                            let mutable companionTag = int64 (load32int companionAbs) &&& 0xFFL
                            while companionTag = 7L do
                                let fwd = load32i(companionAbs + 4L)
                                store32i(rawAbsPtr + 8L) (int32 fwd) |> ignore
                                companionAbs <- toAbsolute fwd
                                companionTag <- int64 (load32int companionAbs) &&& 0xFFL
                            if companionTag = 2L then companionAbs else 0L
                        else 0L
                    elif headerTag0 = 4L then
                        let companionOffset =
                            if ((int64 (load32int rawAbsPtr) >>> 16) &&& 0xFFFFL) = 0xFFFFL then largeArrayMapRefOffset3 else 4L
                        let companionRaw = load32i(rawAbsPtr + companionOffset)
                        if (int32 companionRaw &&& 7) = 0 && int32 companionRaw <> 0 then
                            let mutable companionAbs = toAbsolute companionRaw
                            let mutable companionTag = int64 (load32int companionAbs) &&& 0xFFL
                            while companionTag = 7L do
                                let fwd = load32i(companionAbs + 4L)
                                store32i(rawAbsPtr + companionOffset) (int32 fwd) |> ignore
                                companionAbs <- toAbsolute fwd
                                companionTag <- int64 (load32int companionAbs) &&& 0xFFL
                            if companionTag = 2L then companionAbs else 0L
                        else 0L
                    else 0L
                else
                    0L

            let shapeHeaderAddrFor (absPtr: int64) =
                if absPtr = 0L then
                    0L
                else
                    let shapeTableBase = load64i(contextBase() + shapeTableOffset2)
                    let curShapeId = int64 (load32i(absPtr + 4L))
                    let curTableIdx = curShapeId >>> 8
                    shapeTableBase + curTableIdx * shapeDescSize2

            /// A function value (heap tag 3): with no companion it has no own named
            /// property and is extensible.
            let extensibleWithoutCompanion (obj: Val) =
                if (int32 obj &&& 7) <> 0 || int32 obj = 0 then false
                else
                    let mutable abs = toAbsolute obj
                    let mutable tag = int64 (load32int abs) &&& 0xFFL
                    while tag = 7L do
                        abs <- toAbsolute (load32i(abs + 4L))
                        tag <- int64 (load32int abs) &&& 0xFFL
                    tag = 3L || tag = 6L

            /// The dyn-map properties (computed keys) of the object at absPtr: patchMode 1
            /// freezes them, 0 seals them (their attributes in the aux array, see
            /// objDictInsert); checkMode 1 / 0 instead answers whether all are already
            /// frozen / sealed (1) or not (0).
            let dynMapIntegrity (absPtr: int64) (mode: int64) (check: bool) =
                let mutable ok = 1L
                if load8i absPtr = 2L then
                    let mapRef = int64 ((JsObject.dynMapSlot (JsObject.header absPtr) .*-> fun sl -> sl.Value) |> deref)
                    if mapRef <> 0L && (mapRef &&& 7L) = 0L then
                        let mapHdr = heapPtr<JsDynMapHeader> mapRef
                        if int64 (((mapHdr .*-> fun mh -> mh.Packed) |> deref) &&& 0xFFu) = Js.QuoteLang.TypedPtr.Offsets.DynMapTag then
                            let cap = (int64 ((mapHdr .*-> fun mh -> mh.CapacitySmi) |> deref)) >>> 3
                            let auxRef = int64 ((mapHdr .*-> fun mh -> mh.Reserved1) |> deref)
                            let bucketsRef = (mapHdr .*-> fun mh -> mh.Buckets) |> deref
                            if auxRef <> 0L && (auxRef &&& 7L) = 0L && int32 bucketsRef <> 0 then
                                let aux = Arr.open_ (Val (int32 auxRef))
                                let entries = tailArr<JsArrayHeader, JsDynMapEntry> (ptr<JsArrayHeader> (Arr.open_ (Val bucketsRef))) cap
                                if Arr.length aux >= cap then
                                    let mutable i = 0L
                                    while i < cap do
                                        let k = int64 (((entries .@. i) .*-> fun e -> e.Key) |> deref)
                                        let v = int64 (((entries .@. i) .*-> fun e -> e.Value) |> deref)
                                        if k <> 0L && v <> 7L then
                                            let raw = int64 (Arr.get aux i)
                                            let packed = if (raw &&& 7L) = 1L then raw >>> 3 else 7L
                                            let flags = packed &&& 0x7FL
                                            let isAccessor = (flags &&& 0x18L) <> 0L
                                            let cleared = if mode = 1L && not isAccessor then 5L else 4L
                                            if check then
                                                if (flags &&& cleared) <> 0L then ok <- 0L
                                            elif (flags &&& cleared) <> 0L then
                                                let newPacked = (packed &&& ~~~0x7FL) ||| (flags &&& ~~~cleared)
                                                Arr.set aux i (Val (int32 ((newPacked <<< 3) ||| 1L)))
                                        i <- i + 1L
                ok

            let copyWithPatchedProps (absPtr: int64) (curHdrAddr: int64) (patchMode: int64) =
                let shapeTableBase = load64i(contextBase() + shapeTableOffset2)
                let curHdr = Shape.header curHdrAddr
                let curPropCount = int64 (Shape.propCountPtr curHdr |> deref)
                let oldFlags = int64 (Shape.flagsPtr curHdr |> deref)
                let newShapeCounter = load64i(contextBase() + shapeCountOffset2)
                store64i(contextBase() + shapeCountOffset2) (newShapeCounter + 1L) |> ignore
                let newShapeId = (newShapeCounter <<< 8) ||| 2L
                let newHdrAddr = shapeTableBase + newShapeCounter * shapeDescSize2
                let newHdr = Shape.header newHdrAddr
                Shape.propCountPtr newHdr *<- (Shape.propCountPtr curHdr |> deref)
                Shape.objectSizePtr newHdr *<- (Shape.objectSizePtr curHdr |> deref)
                Shape.flagsPtr newHdr *<- int32 (oldFlags ||| 4L)
                Shape.validityCellIdxPtr newHdr *<- 0
                let oldCellIdx = int64 (Shape.validityCellIdxPtr curHdr |> deref)
                if oldCellIdx > 0L then
                    let vcBase = load64i(contextBase() + validityCellBaseOffset2)
                    store32i(vcBase + oldCellIdx) 0 |> ignore
                let mutable srcBlk = curHdr
                let mutable srcJ = 0L
                let mutable dstBlk = newHdr
                let mutable dstJ = 0L
                let mutable i = 0L
                while i < curPropCount do
                    if srcJ >= maxPB2 then
                        srcBlk <- Shape.nextBlockPtr srcBlk |> deref |> Shape.header
                        srcJ <- 0L
                    if dstJ >= maxPB2 then
                        let ovIdx = load64i(contextBase() + shapeCountOffset2)
                        store64i(contextBase() + shapeCountOffset2) (ovIdx + 1L) |> ignore
                        let ovAddr = load64i(contextBase() + shapeTableOffset2) + ovIdx * shapeDescSize2
                        Shape.nextBlockPtr dstBlk *<- ovAddr
                        dstBlk <- Shape.header ovAddr
                        dstJ <- 0L
                    let srcDesc = Shape.propPtr srcBlk srcJ
                    let dstDesc = Shape.propPtr dstBlk dstJ
                    let rawSI = int64 (ShapeProp.slotIndexPtr srcDesc |> deref)
                    let si = rawSI &&& 0xFFFFL
                    let slotVal = int64 (load32i(absPtr + 8L + si * 4L))
                    let nameStrV = ShapeProp.nameStrPtr srcDesc |> deref
                    let nsAbs = toAbsolute (Val nameStrV)
                    let c0 = load16i(nsAbs + 4L)
                    let isSymbol =
                        if c0 = 0x40L then
                            let c1 = load16i(nsAbs + 6L)
                            c1 = 0x40L
                        else false
                    let rawFlags = (rawSI >>> 16) &&& 0xFFL
                    let isEnum =
                        if (rawFlags &&& 0x80L) <> 0L then (rawFlags &&& 0x2L) <> 0L
                        else true
                    let newSI =
                        if slotVal <> 7L && isEnum && not isSymbol then
                            let effFlags = if (rawFlags &&& 0x80L) <> 0L then rawFlags &&& 0x7FL else 7L
                            let patchedFlags =
                                if patchMode = 1L then
                                    let enumBit = effFlags &&& 0x2L
                                    let accessorBits = effFlags &&& 0x18L
                                    (enumBit ||| accessorBits ||| 0x80L) <<< 16
                                else
                                    let writBit = effFlags &&& 0x1L
                                    let enumBit = effFlags &&& 0x2L
                                    let accessorBits = effFlags &&& 0x18L
                                    (writBit ||| enumBit ||| accessorBits ||| 0x80L) <<< 16
                            si ||| patchedFlags
                        else rawSI
                    ShapeProp.nameHashPtr dstDesc *<- (ShapeProp.nameHashPtr srcDesc |> deref)
                    ShapeProp.slotIndexPtr dstDesc *<- int32 newSI
                    ShapeProp.nameStrPtr dstDesc *<- nameStrV
                    srcJ <- srcJ + 1L
                    dstJ <- dstJ + 1L
                    i <- i + 1L
                store32i(absPtr + 4L) (int32 newShapeId) |> ignore
                dynMapIntegrity absPtr patchMode false |> ignore

            let checkFrozenLike (absPtr: int64) (sealMode: int64) =
                let curHdr = Shape.header (shapeHeaderAddrFor absPtr)
                let curPropCount = int64 (Shape.propCountPtr curHdr |> deref)
                let mutable ok = 1L
                let mutable blk = curHdr
                let mutable bj = 0L
                let mutable i = 0L
                while i < curPropCount && ok = 1L do
                    if bj >= maxPB2 then
                        blk <- Shape.nextBlockPtr blk |> deref |> Shape.header
                        bj <- 0L
                    let desc = Shape.propPtr blk bj
                    let rawSI = int64 (ShapeProp.slotIndexPtr desc |> deref)
                    let si = rawSI &&& 0xFFFFL
                    let slotVal = int64 (load32i(absPtr + 8L + si * 4L))
                    let nameStrV = ShapeProp.nameStrPtr desc |> deref
                    let nsAbs = toAbsolute (Val nameStrV)
                    let c0 = load16i(nsAbs + 4L)
                    let isSymbol =
                        if c0 = 0x40L then
                            let c1 = load16i(nsAbs + 6L)
                            c1 = 0x40L
                        else false
                    let rawFlags = (rawSI >>> 16) &&& 0xFFL
                    let isEnum =
                        if (rawFlags &&& 0x80L) <> 0L then (rawFlags &&& 0x2L) <> 0L
                        else true
                    if slotVal <> 7L && isEnum && not isSymbol then
                        let effFlags = if (rawFlags &&& 0x80L) <> 0L then rawFlags &&& 0x7FL else 7L
                        if sealMode = 0L then
                            if effFlags = 7L || (effFlags &&& 0x1L) <> 0L || (effFlags &&& 0x4L) <> 0L then
                                ok <- 0L
                        else
                            if effFlags = 7L || (effFlags &&& 0x4L) <> 0L then
                                ok <- 0L
                    bj <- bj + 1L
                    i <- i + 1L
                if ok = 0L || dynMapIntegrity absPtr (1L - sealMode) true = 0L then
                    4
                else
                    let flags = int64 (Shape.flagsPtr (Shape.header (shapeHeaderAddrFor absPtr)) |> deref)
                    if (flags &&& 4L) <> 0L then 5 else 4

            /// The length of an array (-1 for anything else): its elements are frozen or
            /// sealed through the flags of its companion's shape (0x200 frozen, 0x100
            /// sealed), which the element writes and the array methods read
            /// (obj_integrity_level).
            let arrayLengthForIntegrity (obj: Val) =
                if (int32 obj &&& 7) <> 0 || int32 obj = 0 then -1L
                else
                    let mutable abs = toAbsolute obj
                    let mutable tag = int64 (load32int abs) &&& 0xFFL
                    while tag = 7L do
                        abs <- toAbsolute (load32i(abs + 4L))
                        tag <- int64 (load32int abs) &&& 0xFFL
                    if tag <> 4L then -1L
                    else
                        let small = (int64 (load32int abs) >>> 16) &&& 0xFFFFL
                        if small = 0xFFFFL then int64 (load32int(abs + 4L)) else small

            let markArrayIntegrity (absPtr: int64) (bits: int64) =
                let hdr = Shape.header (shapeHeaderAddrFor absPtr)
                Shape.flagsPtr hdr *<- int32 ((int64 (Shape.flagsPtr hdr |> deref)) ||| bits)

            let arrayIntegrityHolds (obj: Val) (absPtr: int64) (bits: int64) =
                let len = arrayLengthForIntegrity obj
                if isRegExpValue obj then
                    // lastIndex: never configurable; writable until the frozen bit.
                    bits = 0x300L || (int64 (Shape.flagsPtr (Shape.header (shapeHeaderAddrFor absPtr)) |> deref) &&& bits) <> 0L
                elif len <= 0L then true
                else
                    let flags = int64 (Shape.flagsPtr (Shape.header (shapeHeaderAddrFor absPtr)) |> deref)
                    (flags &&& bits) <> 0L

            let js_object_freeze (obj: Val) =
                let absPtr = resolveFreezeSealTarget obj
                if absPtr <> 0L then
                    let curHdrAddr = shapeHeaderAddrFor absPtr
                    if curHdrAddr <> 0L then
                        let isArray = arrayLengthForIntegrity obj >= 0L
                        let alreadyFrozen = checkFrozenLike absPtr 0L = 5 && arrayIntegrityHolds obj absPtr 0x200L
                        if not alreadyFrozen then
                            // The copy is a shape of its own (copyWithPatchedProps), so its
                            // flags can take the array's element bits.
                            copyWithPatchedProps absPtr curHdrAddr 1L
                            if isArray || isRegExpValue obj then markArrayIntegrity absPtr 0x300L
                obj

            let js_object_seal (obj: Val) =
                let absPtr = resolveFreezeSealTarget obj
                if absPtr <> 0L then
                    let curHdrAddr = shapeHeaderAddrFor absPtr
                    if curHdrAddr <> 0L then
                        let isArray = arrayLengthForIntegrity obj >= 0L
                        let alreadySealed = checkFrozenLike absPtr 1L = 5 && arrayIntegrityHolds obj absPtr 0x300L
                        if not alreadySealed then
                            copyWithPatchedProps absPtr curHdrAddr 0L
                            if isArray then markArrayIntegrity absPtr 0x100L
                obj

            let js_object_is_frozen (obj: Val) =
                let absPtr = resolveFreezeSealTarget obj
                if absPtr <> 0L then
                    if checkFrozenLike absPtr 0L = 5 && arrayIntegrityHolds obj absPtr 0x200L then 5 else 4
                elif arrayLengthForIntegrity obj >= 0L || extensibleWithoutCompanion obj then
                    // A function or an array without a companion is extensible.
                    4
                else
                    5

            let js_object_is_sealed (obj: Val) =
                let absPtr = resolveFreezeSealTarget obj
                if absPtr <> 0L then
                    if checkFrozenLike absPtr 1L = 5 && arrayIntegrityHolds obj absPtr 0x300L then 5 else 4
                elif arrayLengthForIntegrity obj >= 0L || extensibleWithoutCompanion obj then
                    4
                else
                    5

            /// 0 = extensible, 1 = not extensible, 2 = an array whose elements are sealed,
            /// 3 = an array whose elements are frozen (Object.freeze / seal of an array).
            /// For a function or an array: its companion's shape; for an object: its own.
            let obj_integrity_level (obj: Val) =
                let absPtr = resolveFreezeSealTarget obj
                if absPtr = 0L then 0L
                else
                    let flags = int64 (Shape.flagsPtr (Shape.header (shapeHeaderAddrFor absPtr)) |> deref)
                    if (flags &&& 0x200L) <> 0L then 3L
                    elif (flags &&& 0x100L) <> 0L then 2L
                    elif (flags &&& 4L) <> 0L then 1L
                    else 0L

            obj_integrity_level
        @>

        // =========================================================================
        // Math.random builtin (LCG pseudo-random, returns HeapNumber in [0, 1))
        // =========================================================================
        define "math_random" <@ fun (dummy: Val) ->
            // LCG using allocPtr as seed source
            let seed = allocPtr()
            let next = seed * 6364136223846793005L + 1442695040888963407L
            // Take 30 bits, construct float in [1.0, 2.0), then subtract 1.0 for [0.0, 1.0)
            let frac = (next >>> 33) &&& 0x3FFFFFFFL
            let bits12 = 0x3FF0000000000000L ||| (frac <<< 22)  // [1.0, 2.0)
            let one = 0x3FF0000000000000L  // 1.0 in IEEE 754
            let bits01 = FloatI.sub bits12 one  // [0.0, 1.0)
            Num.create bits01
        @>

        // =========================================================================
        // Bitwise operations: handle both SMI and float operands, return tagged result
        // JS bitwise ops: convert operands to int32, operate, return Number
        // Result may exceed SMI range [-2^28, 2^28-1], so box as float if needed
        // =========================================================================

        // Helper: convert tagged JS value to int32 (as 64-bit for operations)
        // Returns: plain int64 value (NOT tagged)
        // Used inline in each bitwise builtin below

        // ToInt32: sign-extend from 32 bits (applies to all signed bitwise ops)
        // ToUint32: mask to 32-bit unsigned (for >>>)

        // ToInt32 conversion for bitwise operands:
        // SMI → decode, HeapNum → float→int, String → parse digits, bool/null/undef → 0/1
        // Bitwise operand conversion: ToInt32 per JS spec
        // Handles SMI, heap number, string (integer parsing), true→1, false/null/undefined→0
        // Note: inline helper can't be used in quotations, so conversion is expanded in each builtin

        define "js_bitand" <@ fun (a: Val) (b: Val) ->
            let tagA = int32 a &&& 7
            let mutable ia = 0L
            if tagA = 1 then ia <- int64 (decodeSmi a)
            elif tagA = 0 && int32 a <> 0 then
                let absA = toAbsolute a
                let htA = load8i absA
                if htA = 0L then ia <- FloatI.toInt (Num.bits absA)
                elif htA = 1L then
                    let lenA = Str.length absA
                    let mutable rA = 0L
                    let mutable iA = 0L
                    let mutable negA = 0L
                    while iA < lenA && (Str.get absA iA = 32L || Str.get absA iA = 9L) do iA <- iA + 1L
                    if iA < lenA then
                        if Str.get absA iA = 45L then negA <- 1L; iA <- iA + 1L
                        elif Str.get absA iA = 43L then iA <- iA + 1L
                        let mutable validA = 0L
                        while iA < lenA do
                            let cA = Str.get absA iA
                            if cA >= 48L && cA <= 57L then rA <- rA * 10L + (cA - 48L); validA <- 1L; iA <- iA + 1L
                            else iA <- lenA + 1L
                        if validA = 1L && iA <= lenA then ia <- if negA = 1L then -rA else rA
            elif int32 a = 5 then ia <- 1L
            let tagB = int32 b &&& 7
            let mutable ib = 0L
            if tagB = 1 then ib <- int64 (decodeSmi b)
            elif tagB = 0 && int32 b <> 0 then
                let absB = toAbsolute b
                let htB = load8i absB
                if htB = 0L then ib <- FloatI.toInt (Num.bits absB)
                elif htB = 1L then
                    let lenB = Str.length absB
                    let mutable rB = 0L
                    let mutable iB = 0L
                    let mutable negB = 0L
                    while iB < lenB && (Str.get absB iB = 32L || Str.get absB iB = 9L) do iB <- iB + 1L
                    if iB < lenB then
                        if Str.get absB iB = 45L then negB <- 1L; iB <- iB + 1L
                        elif Str.get absB iB = 43L then iB <- iB + 1L
                        let mutable validB = 0L
                        while iB < lenB do
                            let cB = Str.get absB iB
                            if cB >= 48L && cB <= 57L then rB <- rB * 10L + (cB - 48L); validB <- 1L; iB <- iB + 1L
                            else iB <- lenB + 1L
                        if validB = 1L && iB <= lenB then ib <- if negB = 1L then -rB else rB
            elif int32 b = 5 then ib <- 1L
            let ia32 = (ia <<< 32) >>> 32
            let ib32 = (ib <<< 32) >>> 32
            let result = ia32 &&& ib32
            if result >= -268435456L && result <= 268435455L then
                mkSmi (int32 result)
            else
                Num.create (FloatI.fromInt result)
        @>

        define "js_bitor" <@ fun (a: Val) (b: Val) ->
            let tagA = int32 a &&& 7
            let mutable ia = 0L
            if tagA = 1 then ia <- int64 (decodeSmi a)
            elif tagA = 0 && int32 a <> 0 then
                let absA = toAbsolute a
                let htA = load8i absA
                if htA = 0L then ia <- FloatI.toInt (Num.bits absA)
                elif htA = 1L then
                    let lenA = Str.length absA
                    let mutable rA = 0L
                    let mutable iA = 0L
                    let mutable negA = 0L
                    while iA < lenA && (Str.get absA iA = 32L || Str.get absA iA = 9L) do iA <- iA + 1L
                    if iA < lenA then
                        if Str.get absA iA = 45L then negA <- 1L; iA <- iA + 1L
                        elif Str.get absA iA = 43L then iA <- iA + 1L
                        let mutable validA = 0L
                        while iA < lenA do
                            let cA = Str.get absA iA
                            if cA >= 48L && cA <= 57L then rA <- rA * 10L + (cA - 48L); validA <- 1L; iA <- iA + 1L
                            else iA <- lenA + 1L
                        if validA = 1L && iA <= lenA then ia <- if negA = 1L then -rA else rA
            elif int32 a = 5 then ia <- 1L
            let tagB = int32 b &&& 7
            let mutable ib = 0L
            if tagB = 1 then ib <- int64 (decodeSmi b)
            elif tagB = 0 && int32 b <> 0 then
                let absB = toAbsolute b
                let htB = load8i absB
                if htB = 0L then ib <- FloatI.toInt (Num.bits absB)
                elif htB = 1L then
                    let lenB = Str.length absB
                    let mutable rB = 0L
                    let mutable iB = 0L
                    let mutable negB = 0L
                    while iB < lenB && (Str.get absB iB = 32L || Str.get absB iB = 9L) do iB <- iB + 1L
                    if iB < lenB then
                        if Str.get absB iB = 45L then negB <- 1L; iB <- iB + 1L
                        elif Str.get absB iB = 43L then iB <- iB + 1L
                        let mutable validB = 0L
                        while iB < lenB do
                            let cB = Str.get absB iB
                            if cB >= 48L && cB <= 57L then rB <- rB * 10L + (cB - 48L); validB <- 1L; iB <- iB + 1L
                            else iB <- lenB + 1L
                        if validB = 1L && iB <= lenB then ib <- if negB = 1L then -rB else rB
            elif int32 b = 5 then ib <- 1L
            let ia32 = (ia <<< 32) >>> 32
            let ib32 = (ib <<< 32) >>> 32
            let result = ia32 ||| ib32
            if result >= -268435456L && result <= 268435455L then
                mkSmi (int32 result)
            else
                Num.create (FloatI.fromInt result)
        @>

        define "js_bitxor" <@ fun (a: Val) (b: Val) ->
            let tagA = int32 a &&& 7
            let mutable ia = 0L
            if tagA = 1 then ia <- int64 (decodeSmi a)
            elif tagA = 0 && int32 a <> 0 then
                let absA = toAbsolute a
                let htA = load8i absA
                if htA = 0L then ia <- FloatI.toInt (Num.bits absA)
                elif htA = 1L then
                    let lenA = Str.length absA
                    let mutable rA = 0L
                    let mutable iA = 0L
                    let mutable negA = 0L
                    while iA < lenA && (Str.get absA iA = 32L || Str.get absA iA = 9L) do iA <- iA + 1L
                    if iA < lenA then
                        if Str.get absA iA = 45L then negA <- 1L; iA <- iA + 1L
                        elif Str.get absA iA = 43L then iA <- iA + 1L
                        let mutable validA = 0L
                        while iA < lenA do
                            let cA = Str.get absA iA
                            if cA >= 48L && cA <= 57L then rA <- rA * 10L + (cA - 48L); validA <- 1L; iA <- iA + 1L
                            else iA <- lenA + 1L
                        if validA = 1L && iA <= lenA then ia <- if negA = 1L then -rA else rA
            elif int32 a = 5 then ia <- 1L
            let tagB = int32 b &&& 7
            let mutable ib = 0L
            if tagB = 1 then ib <- int64 (decodeSmi b)
            elif tagB = 0 && int32 b <> 0 then
                let absB = toAbsolute b
                let htB = load8i absB
                if htB = 0L then ib <- FloatI.toInt (Num.bits absB)
                elif htB = 1L then
                    let lenB = Str.length absB
                    let mutable rB = 0L
                    let mutable iB = 0L
                    let mutable negB = 0L
                    while iB < lenB && (Str.get absB iB = 32L || Str.get absB iB = 9L) do iB <- iB + 1L
                    if iB < lenB then
                        if Str.get absB iB = 45L then negB <- 1L; iB <- iB + 1L
                        elif Str.get absB iB = 43L then iB <- iB + 1L
                        let mutable validB = 0L
                        while iB < lenB do
                            let cB = Str.get absB iB
                            if cB >= 48L && cB <= 57L then rB <- rB * 10L + (cB - 48L); validB <- 1L; iB <- iB + 1L
                            else iB <- lenB + 1L
                        if validB = 1L && iB <= lenB then ib <- if negB = 1L then -rB else rB
            elif int32 b = 5 then ib <- 1L
            let ia32 = (ia <<< 32) >>> 32
            let ib32 = (ib <<< 32) >>> 32
            let result = ia32 ^^^ ib32
            if result >= -268435456L && result <= 268435455L then
                mkSmi (int32 result)
            else
                Num.create (FloatI.fromInt result)
        @>

        define "js_bitnot" <@ fun (a: Val) ->
            let tagA = int32 a &&& 7
            let mutable ia = 0L
            if tagA = 1 then ia <- int64 (decodeSmi a)
            elif tagA = 0 && int32 a <> 0 then
                let absA = toAbsolute a
                let htA = load8i absA
                if htA = 0L then ia <- FloatI.toInt (Num.bits absA)
                elif htA = 1L then
                    let lenA = Str.length absA
                    let mutable rA = 0L
                    let mutable iA = 0L
                    let mutable negA = 0L
                    while iA < lenA && (Str.get absA iA = 32L || Str.get absA iA = 9L) do iA <- iA + 1L
                    if iA < lenA then
                        if Str.get absA iA = 45L then negA <- 1L; iA <- iA + 1L
                        elif Str.get absA iA = 43L then iA <- iA + 1L
                        let mutable validA = 0L
                        while iA < lenA do
                            let cA = Str.get absA iA
                            if cA >= 48L && cA <= 57L then rA <- rA * 10L + (cA - 48L); validA <- 1L; iA <- iA + 1L
                            else iA <- lenA + 1L
                        if validA = 1L && iA <= lenA then ia <- if negA = 1L then -rA else rA
            elif int32 a = 5 then ia <- 1L
            let ia32 = (ia <<< 32) >>> 32
            let result = ia32 ^^^ -1L
            // Sign-extend result from 32 bits
            let result32 = (result <<< 32) >>> 32
            if result32 >= -268435456L && result32 <= 268435455L then
                mkSmi (int32 result32)
            else
                Num.create (FloatI.fromInt result32)
        @>

        define "js_shl" <@ fun (a: Val) (b: Val) ->
            let tagA = int32 a &&& 7
            let mutable ia = 0L
            if tagA = 1 then ia <- int64 (decodeSmi a)
            elif tagA = 0 && int32 a <> 0 then
                let absA = toAbsolute a
                let htA = load8i absA
                if htA = 0L then ia <- FloatI.toInt (Num.bits absA)
                elif htA = 1L then
                    let lenA = Str.length absA
                    let mutable rA = 0L
                    let mutable iA = 0L
                    let mutable negA = 0L
                    while iA < lenA && (Str.get absA iA = 32L || Str.get absA iA = 9L) do iA <- iA + 1L
                    if iA < lenA then
                        if Str.get absA iA = 45L then negA <- 1L; iA <- iA + 1L
                        elif Str.get absA iA = 43L then iA <- iA + 1L
                        let mutable validA = 0L
                        while iA < lenA do
                            let cA = Str.get absA iA
                            if cA >= 48L && cA <= 57L then rA <- rA * 10L + (cA - 48L); validA <- 1L; iA <- iA + 1L
                            else iA <- lenA + 1L
                        if validA = 1L && iA <= lenA then ia <- if negA = 1L then -rA else rA
            elif int32 a = 5 then ia <- 1L
            let tagB = int32 b &&& 7
            let mutable ib = 0L
            if tagB = 1 then ib <- int64 (decodeSmi b)
            elif tagB = 0 && int32 b <> 0 then
                let absB = toAbsolute b
                let htB = load8i absB
                if htB = 0L then ib <- FloatI.toInt (Num.bits absB)
                elif htB = 1L then
                    let lenB = Str.length absB
                    let mutable rB = 0L
                    let mutable iB = 0L
                    let mutable negB = 0L
                    while iB < lenB && (Str.get absB iB = 32L || Str.get absB iB = 9L) do iB <- iB + 1L
                    if iB < lenB then
                        if Str.get absB iB = 45L then negB <- 1L; iB <- iB + 1L
                        elif Str.get absB iB = 43L then iB <- iB + 1L
                        let mutable validB = 0L
                        while iB < lenB do
                            let cB = Str.get absB iB
                            if cB >= 48L && cB <= 57L then rB <- rB * 10L + (cB - 48L); validB <- 1L; iB <- iB + 1L
                            else iB <- lenB + 1L
                        if validB = 1L && iB <= lenB then ib <- if negB = 1L then -rB else rB
            elif int32 b = 5 then ib <- 1L
            let ia32 = (ia <<< 32) >>> 32
            let shifted = ia32 <<< int (ib &&& 31L)
            let result = (shifted <<< 32) >>> 32
            if result >= -268435456L && result <= 268435455L then
                mkSmi (int32 result)
            else
                Num.create (FloatI.fromInt result)
        @>

        define "js_shr" <@ fun (a: Val) (b: Val) ->
            let tagA = int32 a &&& 7
            let mutable ia = 0L
            if tagA = 1 then ia <- int64 (decodeSmi a)
            elif tagA = 0 && int32 a <> 0 then
                let absA = toAbsolute a
                let htA = load8i absA
                if htA = 0L then ia <- FloatI.toInt (Num.bits absA)
                elif htA = 1L then
                    let lenA = Str.length absA
                    let mutable rA = 0L
                    let mutable iA = 0L
                    let mutable negA = 0L
                    while iA < lenA && (Str.get absA iA = 32L || Str.get absA iA = 9L) do iA <- iA + 1L
                    if iA < lenA then
                        if Str.get absA iA = 45L then negA <- 1L; iA <- iA + 1L
                        elif Str.get absA iA = 43L then iA <- iA + 1L
                        let mutable validA = 0L
                        while iA < lenA do
                            let cA = Str.get absA iA
                            if cA >= 48L && cA <= 57L then rA <- rA * 10L + (cA - 48L); validA <- 1L; iA <- iA + 1L
                            else iA <- lenA + 1L
                        if validA = 1L && iA <= lenA then ia <- if negA = 1L then -rA else rA
            elif int32 a = 5 then ia <- 1L
            let tagB = int32 b &&& 7
            let mutable ib = 0L
            if tagB = 1 then ib <- int64 (decodeSmi b)
            elif tagB = 0 && int32 b <> 0 then
                let absB = toAbsolute b
                let htB = load8i absB
                if htB = 0L then ib <- FloatI.toInt (Num.bits absB)
                elif htB = 1L then
                    let lenB = Str.length absB
                    let mutable rB = 0L
                    let mutable iB = 0L
                    let mutable negB = 0L
                    while iB < lenB && (Str.get absB iB = 32L || Str.get absB iB = 9L) do iB <- iB + 1L
                    if iB < lenB then
                        if Str.get absB iB = 45L then negB <- 1L; iB <- iB + 1L
                        elif Str.get absB iB = 43L then iB <- iB + 1L
                        let mutable validB = 0L
                        while iB < lenB do
                            let cB = Str.get absB iB
                            if cB >= 48L && cB <= 57L then rB <- rB * 10L + (cB - 48L); validB <- 1L; iB <- iB + 1L
                            else iB <- lenB + 1L
                        if validB = 1L && iB <= lenB then ib <- if negB = 1L then -rB else rB
            elif int32 b = 5 then ib <- 1L
            let ia32 = (ia <<< 32) >>> 32
            let result = ia32 >>> int (ib &&& 31L)
            if result >= -268435456L && result <= 268435455L then
                mkSmi (int32 result)
            else
                Num.create (FloatI.fromInt result)
        @>

        define "js_ushr" <@ fun (a: Val) (b: Val) ->
            let tagA = int32 a &&& 7
            let mutable ia = 0L
            if tagA = 1 then ia <- int64 (decodeSmi a)
            elif tagA = 0 && int32 a <> 0 then
                let absA = toAbsolute a
                let htA = load8i absA
                if htA = 0L then ia <- FloatI.toInt (Num.bits absA)
                elif htA = 1L then
                    let lenA = Str.length absA
                    let mutable rA = 0L
                    let mutable iA = 0L
                    let mutable negA = 0L
                    while iA < lenA && (Str.get absA iA = 32L || Str.get absA iA = 9L) do iA <- iA + 1L
                    if iA < lenA then
                        if Str.get absA iA = 45L then negA <- 1L; iA <- iA + 1L
                        elif Str.get absA iA = 43L then iA <- iA + 1L
                        let mutable validA = 0L
                        while iA < lenA do
                            let cA = Str.get absA iA
                            if cA >= 48L && cA <= 57L then rA <- rA * 10L + (cA - 48L); validA <- 1L; iA <- iA + 1L
                            else iA <- lenA + 1L
                        if validA = 1L && iA <= lenA then ia <- if negA = 1L then -rA else rA
            elif int32 a = 5 then ia <- 1L
            let tagB = int32 b &&& 7
            let mutable ib = 0L
            if tagB = 1 then ib <- int64 (decodeSmi b)
            elif tagB = 0 && int32 b <> 0 then
                let absB = toAbsolute b
                let htB = load8i absB
                if htB = 0L then ib <- FloatI.toInt (Num.bits absB)
                elif htB = 1L then
                    let lenB = Str.length absB
                    let mutable rB = 0L
                    let mutable iB = 0L
                    let mutable negB = 0L
                    while iB < lenB && (Str.get absB iB = 32L || Str.get absB iB = 9L) do iB <- iB + 1L
                    if iB < lenB then
                        if Str.get absB iB = 45L then negB <- 1L; iB <- iB + 1L
                        elif Str.get absB iB = 43L then iB <- iB + 1L
                        let mutable validB = 0L
                        while iB < lenB do
                            let cB = Str.get absB iB
                            if cB >= 48L && cB <= 57L then rB <- rB * 10L + (cB - 48L); validB <- 1L; iB <- iB + 1L
                            else iB <- lenB + 1L
                        if validB = 1L && iB <= lenB then ib <- if negB = 1L then -rB else rB
            elif int32 b = 5 then ib <- 1L
            // ToUint32: mask to unsigned 32-bit
            let ua = ia &&& 0xFFFFFFFFL
            let result = ua >>> int (ib &&& 31L)
            if result >= 0L && result <= 268435455L then
                mkSmi (int32 result)
            else
                Num.create (FloatI.fromInt result)
        @>

        // =========================================================================
        // Date.now builtin (returns 0 as Smi - real time requires host callback)
        // Uses allocPtr as a very rough proxy for "time passing"
        // =========================================================================
        define "date_now" <@ fun (dummy: Val) ->
            // Return a positive Smi as placeholder - real implementation needs host callback
            mkSmi 1000
        @>

        // Boundary-clean fallback for String.prototype.normalize in the full
        // QuoteLang runtime. Unicode normalization data/algorithms still need a
        // JIT-side implementation; returning the already-coerced string keeps
        // the modern browser path free of managed JS value decoding.
        define "unicode_normalize" <@ fun (str: Val) (_form: Val) ->
            str
        @>

        // The two-argument entry of the number formatter (JsHeap.numberFormat lowers to
        // it; the name is historical): a number and the Smi `mode * 256 + argument`
        // (JsHeap.NumFormatMode) -> string. Forwards to `num_format`.
        define "num_toFixed" <@ fun (num: Val) (spec: Val) ->
            let packed = int64 (decodeSmi spec)
            int32 (callIndirect3
                    (load64i (Js.QuoteLang.JsHeap.numFormatCellAddress + 8L))
                    (int64 num)
                    (int64 (mkSmi (int32 (packed >>> 8))))
                    (int64 (mkSmi (int32 (packed &&& 255L)))))
        @>

        // =========================================================================
        // Number.prototype.toString(radix) builtin
        // Takes a number Val and radix (Smi 2-36), returns string in that radix
        // =========================================================================
        define "num_toString_radix" <@ fun (num: Val) (radix: Val) ->
            let r = int64 (decodeSmi radix)
            let tag = int32 num &&& 7
            if tag = 1 then
                // Smi: convert integer to string in given radix
                let raw = int64 (decodeSmi num)
                let isNeg = raw < 0L
                let mutable n = if isNeg then -raw else raw
                // Count digits
                let mutable digitCount = 0L
                let mutable tmp = n
                if tmp = 0L then digitCount <- 1L
                else
                    while tmp > 0L do
                        digitCount <- digitCount + 1L
                        tmp <- tmp / r
                let strLen = if isNeg then digitCount + 1L else digitCount
                let newStr = Str.create strLen
                let mutable pos = strLen - 1L
                if n = 0L then
                    Str.set newStr 0L 48L  // '0'
                else
                    while n > 0L do
                        let d = n % r
                        let ch = if d < 10L then d + 48L else d - 10L + 97L
                        Str.set newStr pos ch
                        n <- n / r
                        pos <- pos - 1L
                if isNeg then Str.set newStr 0L 45L  // '-'
                Str.finish newStr
            else
                // Not a Smi: fractions, large values, NaN and the infinities.
                Val (int32 (callIndirect3
                        (load64i (Js.QuoteLang.JsHeap.numFormatCellAddress + 8L))
                        (int64 num)
                        (int64 (mkSmi 1))  // JsHeap.NumFormatMode.radix
                        (int64 radix)))
        @>

        // Register extra builtins (SpecBuiltins etc.) into same batch
        registerExtra()

        // Compile all builtins in one batch
        for pack in runtimeBuiltinPacks do
            pack.Define ()
        compileAllPending jitCompiler (backend.Value)
        for pack in runtimeBuiltinPacks do
            pack.RegisterAliases ()

        printfn "Compiled %d builtins" builtinsByName.Count
        initialized <- true

/// Register a pre-compiled builtin by address (for builtins compiled outside the registry)
let private registerByAddressWithManagedFlag (isManaged: bool) (mode: QLang.BuiltinMode option) (name: string) (address: int64) (paramCount: int) =
    let builtin = { Name = name; Address = address; ParamCount = paramCount; MethodInfo = None; IsManaged = isManaged; Mode = mode }
    builtinsByName <- Map.add name builtin builtinsByName

let registerByAddressWithMode (mode: QLang.BuiltinMode option) (name: string) (address: int64) (paramCount: int) =
    registerByAddressWithManagedFlag false mode name address paramCount

let registerManagedCallbackByAddressWithMode (mode: QLang.BuiltinMode option) (name: string) (address: int64) (paramCount: int) =
    registerByAddressWithManagedFlag true mode name address paramCount

let registerByAddress (name: string) (address: int64) (paramCount: int) =
    registerByAddressWithMode None name address paramCount

let registerManagedCallbackByAddress (name: string) (address: int64) (paramCount: int) =
    registerManagedCallbackByAddressWithMode None name address paramCount

/// Get address of a builtin by name.
let getAddress (name: string) : int64 =
    match Map.tryFind name builtinsByName with
    | Some b -> b.Address
    | None when not initialized -> failwithf "Builtin not registered yet: %s" name
    | None -> failwithf "Unknown builtin: %s" name

/// Publish the code address of `array_iter_pristine` into its fixed cell and drop the
/// inline cache. Needed on every startup path (cold init and snapshot load alike): the
/// buffer is process-local and runtime quotations call the builtin through the cell.
let publishArrayIterPristine () =
    Marshal.WriteInt64(arrayIterPristineBuf, getAddress "array_iter_pristine")
    Marshal.WriteInt64(arrayIterPristineBuf + 40n, getAddress "array_concat_pristine")
    Marshal.WriteInt64(arrayIterPristineBuf + 80n, getAddress "obj_assign_target_plain")
    Marshal.WriteInt64(arrayIterPristineBuf + 112n, getAddress "obj_assign_source_plain")
    resetArrayIterPristineCache ()
    Marshal.WriteInt64(fnMetaCellBuf, getAddress "fn_meta_live")
    Marshal.WriteInt64(fnMetaCellBuf + 8n, getAddress "fn_meta_set")
    Marshal.WriteInt64(fnMetaCellBuf + 16n, getAddress "symbol_to_key")
    Marshal.WriteInt64(fnMetaCellBuf + 24n, getAddress "arr_get_proto")
    Marshal.WriteInt64(fnMetaCellBuf + 32n, getAddress "hidden_slot_set")
    Marshal.WriteInt64(fnMetaCellBuf + 40n, getAddress "obj_set_inherited")
    Marshal.WriteInt64(fnMetaCellBuf + 48n, getAddress "obj_get_by_val")
    Marshal.WriteInt64(fnMetaCellBuf + 56n, getAddress "obj_set_by_val")
    Marshal.WriteInt64(fnMetaCellBuf + 64n, getAddress "to_number")
    Marshal.WriteInt64(fnMetaCellBuf + 72n, getAddress "str_eq")
    Marshal.WriteInt64(fnMetaCellBuf + 80n, getAddress "js_to_bigint")
    Marshal.WriteInt64(fnMetaCellBuf + 88n, getAddress "objGetArrayByName")
    Marshal.WriteInt64(fnMetaCellBuf + 96n, getAddress "obj_get_by_name")
    // Number formatting: the managed core's JIT entry and `num_format`.
    Marshal.WriteInt64(Js.Runtime.NumberFormat.cellAddress, getAddress "num_format_host")
    Marshal.WriteInt64(Js.Runtime.NumberFormat.cellAddress + 8n, getAddress "num_format")

/// True iff the builtin's `Address` is a managed P/Invoke stub (vs CPS-compiled
/// native).  Callers should emit a SysV stack-alignment prelude before issuing
/// the CALL — the .NET stub does MOVDQA-based XMM saves on entry.
let isManaged (name: string) : bool =
    match Map.tryFind name builtinsByName with
    | Some b -> b.IsManaged
    | None -> false

/// Try to get a builtin by name.
let tryGet (name: string) : CompiledBuiltin option =
    Map.tryFind name builtinsByName

/// Check if a name is a builtin.
let isBuiltin (name: string) : bool =
    Map.containsKey name builtinsByName

/// Registered builtins are shared runtime ABI entries. Whole-program optimizer
/// passes may use explicit metadata such as effect mode, but must not treat a
/// registered builtin body/name/arity as private F# code.
let isPinnedRuntimeContract (name: string) : bool =
    isBuiltin name

/// Get all builtin names
let getAllNames () : string list =
    builtinsByName |> Map.toList |> List.map fst

/// Env-gated (`JS_PERFMAP=1`): write per-builtin symbol ranges to the
/// `/tmp/perf-<pid>.map` file that `perf` consults for JIT symbol resolution
/// (the same file `DOTNET_PerfMapEnabled` writes managed methods into).
/// Builtins are CPS-compiled into the shared JIT region, so without this every
/// `ic_slow_get`/shape/property-helper sample shows up as a raw `memfd:jit`
/// address indistinguishable from generated JS code. Sizes for builtin labels
/// are reconstructed from neighboring entries; generated JS code carries exact
/// sizes from the compiler's code-block registry.
/// Extra JS-function (name, address, size) symbols contributed by the compiler at
/// runtime; wired up by `Js.Compile.BaselineV4` to avoid a layer dependency.
let mutable extraPerfMapSymbols : unit -> (string * int64 * int64) list = fun () -> []

let private perfMapDumpLock = obj()
let mutable private perfMapLastFingerprint : (int * uint64) option = None

let private perfMapFingerprint (entries: (string * int64 * int64) array) =
    let mutable hash = 1469598103934665603UL
    for (name, addr, size) in entries do
        hash <- (hash ^^^ uint64 addr) * 1099511628211UL
        hash <- (hash ^^^ uint64 size) * 1099511628211UL
        hash <- (hash ^^^ uint64 name.Length) * 1099511628211UL
    (entries.Length, hash)

let private isOwnPerfMapLine (line: string) =
    let parts = line.Split([| ' ' |], 3, System.StringSplitOptions.RemoveEmptyEntries)
    if parts.Length < 3 then
        false
    else
        let symbol = parts.[2]
        symbol.StartsWith("B_", System.StringComparison.Ordinal)
        || symbol.StartsWith("BR_", System.StringComparison.Ordinal)
        || symbol.StartsWith("JS_", System.StringComparison.Ordinal)

let dumpPerfMap () =
    try
        let builtinEntries =
            builtinsByName
            |> Map.toList
            |> List.choose (fun (n, b) -> if b.Address > 0L then Some ("B_" + n, b.Address, 0L) else None)
        // Full internal-helper labels of the CPS-compiled builtin batch (cold only).
        let batchEntries =
            builtinBatchPerfSymbols
            |> List.choose (fun (n, a) -> if a > 0L then Some ("BR_" + n, a, 0L) else None)
        let jsEntries =
            extraPerfMapSymbols ()
            |> List.filter (fun (_, a, s) -> a > 0L && s > 0L)
        let entries =
            builtinEntries @ batchEntries @ jsEntries
            |> List.distinctBy (fun (_, addr, _) -> addr)
            |> List.sortBy (fun (_, addr, _) -> addr)
            |> List.toArray
        let pid = System.Diagnostics.Process.GetCurrentProcess().Id
        let path = sprintf "/tmp/perf-%d.map" pid
        let fingerprint = perfMapFingerprint entries
        lock perfMapDumpLock (fun () ->
            if perfMapLastFingerprint <> Some fingerprint then
                let tmpPath = path + ".tmp"
                let preservedLines =
                    if System.IO.File.Exists(path) then
                        System.IO.File.ReadLines(path)
                        |> Seq.filter (fun line -> not (isOwnPerfMapLine line))
                        |> Seq.toArray
                    else
                        [||]
                use w = new System.IO.StreamWriter(tmpPath, false)
                for line in preservedLines do
                    w.WriteLine(line)
                for i in 0 .. entries.Length - 1 do
                    let (name, addr, explicitSize) = entries.[i]
                    let size =
                        if explicitSize > 0L then
                            explicitSize
                        elif i + 1 < entries.Length then
                            let (_, next, _) = entries.[i + 1]
                            let d = next - addr
                            if d > 0L && d < 1_000_000L then d else 4096L
                        else 4096L
                    w.WriteLine(sprintf "%x %x %s" addr size name)
                w.Flush()
                System.IO.File.Move(tmpPath, path, true)
                perfMapLastFingerprint <- Some fingerprint
                eprintfn "[perfmap] wrote %d symbols (%d builtin, %d batch, %d js) to %s"
                    entries.Length builtinEntries.Length batchEntries.Length jsEntries.Length path)
    with ex ->
        eprintfn "[perfmap] failed: %s" ex.Message
