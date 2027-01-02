/// AOT front door: typed F# sources -> one relocatable `AotModule`, without the JS runtime.
///
/// The program is the front end's entry program (`TypedLower.buildEntryMain`): module
/// initialisers in file order, then the entry call. Its entry-convention wrapper is the
/// exported symbol `<main>` (argument 0 = the runtime context).
///
/// Closure calls address the function table through the link-time symbol
/// `FunctionTableSymbol` (`LowerToLowIR.funcTableSymbol`). This module emits that table into
/// the module's `.data`: slot i is an absolute relocation to the function lowering assigned
/// index i, and every such function is kept even when only the table reaches it.
module Js.Native.AotFrontDoor

open Js.IR
open Js.IR.Types
open Js.IR.CompileTarget
open Js.Asm
open Js.Asm.AotObject

module HL = Js.IR.HighLang
module TL = Rbt.Compiler.FSharpFrontend.TypedLower

/// Data symbol of the static scalar area (module-level integer scalars) in modules this front
/// door emits: 8 bytes per scalar, initialised in `.data`, never moved, never traced or copied.
[<Literal>]
let StaticsSymbol = "__rbt_statics"

/// Symbol of heap-entry root `i`'s slot set in .rodata: `u64 wordCount; u64 bits[wordCount]`,
/// bit j (word j/64, bit j%64) set = module-record field j is copied into the new heap.
let SlotSetSymbol (i: int) = sprintf "__rbt_slots$%d" i

/// Data symbol of the function table in modules this front door emits.
[<Literal>]
let FunctionTableSymbol = "__rbt_functable"

/// Entry-convention wrapper exported by every module this front door emits.
[<Literal>]
let EntrySymbol = "<main>"

/// Conditional-compilation symbol every compilation through this front door defines (`#if RBT`), so a
/// source can tell an rbt build from another compiler's, whatever else it defines.
[<Literal>]
let CompilerDefine = "RBT"

/// `.rodata` symbol of the heap-literal blob: the program's string literals as heap objects, which the
/// runtime copies to `LiteralAreaOffset` in each heap before the program runs.
[<Literal>]
let HeapLiteralsSymbol = "__rbt_heap_literals"

/// `.rodata` symbol of the blob's size in bytes (int64 LE).
[<Literal>]
let HeapLiteralsSizeSymbol = "__rbt_heap_literals_size"

/// `.rodata` 8-byte slot patched by the dynamic loader to `int64 baseSlot <<< 3`.
[<Literal>]
let DynFuncBaseSymbol = "__rbt_dyn_func_base"

/// `.rodata` 8-byte slot patched by the dynamic loader to `PermanentAreaOffset + int64 litSlabOffset`.
[<Literal>]
let DynLitBaseSymbol = "__rbt_dyn_lit_base"

/// `.rodata` 8-byte slot patched by the dynamic loader to `&RootBase[modRootIdx]` for stateful
/// dynamic `.rbo` libraries (`--dynamic-rbo --emit-fsharp-meta`). Zero falls back to `EmbedderModuleRoot`.
[<Literal>]
let DynModRootAddrSymbol = "__rbt_dyn_mod_root_addr"

/// String literals pooled relative to offset 0 (for dynamic `.rbo` loading).
type RelativeLiteralPool(encode: string -> byte[]) =
    let index = System.Collections.Generic.Dictionary<string, int64>()
    let blob = ResizeArray<byte>()
    member _.Intern(s: string) : int64 =
        match index.TryGetValue s with
        | true, v -> v
        | _ ->
            let pos = blob.Count
            blob.AddRange(encode s)
            while blob.Count % 8 <> 0 do blob.Add 0uy
            let v = int64 pos
            index[s] <- v
            v
    member _.Count = index.Count
    member _.Bytes = blob.ToArray()

/// Rewrite every `HL.Lit(HL.LString s)` in a HighLang expression into a dynamic load from
/// `*(int64*)(SymbolAddress "__rbt_dyn_lit_base") + relOff`.
let rewriteDynamicStringLiterals (pool: RelativeLiteralPool) (root: HL.Expr) : HL.Expr =
    let mutable nextId = 0
    let freshId prefix kind =
        nextId <- nextId + 1
        Ident.genStated (sprintf "%s_%d" prefix nextId) kind
    let rec go (expr: HL.Expr) : HL.Expr =
        match expr with
        | HL.Lit(HL.LString s) ->
            let relOff = pool.Intern s
            let ptrId = freshId "__dlit_p" ValueKind.RawAddr
            let baseId = freshId "__dlit_b" ValueKind.Int
            let resId = freshId "__dlit_r" ValueKind.Ref
            HL.Let([ ptrId ], HL.Intrinsic(SymbolAddress DynLitBaseSymbol, []),
                HL.Let([ baseId ], HL.Load(W64, LoadKind.stated ValueKind.Int, HL.Var ptrId),
                    HL.Let([ resId ], HL.Op(IAdd W64, [ HL.Var baseId; HL.Lit(HL.LInt relOff) ]),
                        HL.Var resId)))
        | _ -> HL.mapImmediate go expr
    go root

/// Encodes a string literal as the heap object the runtime's string operations read (8-byte multiple,
/// no references inside): the heap string layout (`TypedPtr.StringObject.encode`). None makes a string
/// literal a compile error.
let mutable stringLiteralEncoder: (string -> byte[]) option = Some Js.QuoteLang.TypedPtr.StringObject.encode

/// String literals of one compilation, pooled by content. A literal's value is the heap offset of its
/// object: `areaOffset` + its 8-aligned position in the blob.
type LiteralPool(areaOffset: int64, encode: string -> byte[]) =
    do if areaOffset <= 0L || areaOffset % 8L <> 0L then
        invalidArg "areaOffset" "the literal area offset must be positive and 8-aligned"
    let index = System.Collections.Generic.Dictionary<string, int64>()
    let blob = ResizeArray<byte>()
    member _.Intern(s: string) : int64 =
        match index.TryGetValue s with
        | true, v -> v
        | _ ->
            let pos = blob.Count
            blob.AddRange(encode s)
            while blob.Count % 8 <> 0 do blob.Add 0uy
            let v = areaOffset + int64 pos
            index[s] <- v
            v
    member _.Count = index.Count
    member _.Bytes = blob.ToArray()

type Options =
    { /// F# source files, in compilation order.
      Sources: string list
      /// Unqualified name of the top-level function called after the module initialisers.
      Entry: string
      /// Literal integer arguments for the entry call.
      EntryArgs: int64 list
      /// Conditional-compilation symbols (`#if X`), passed to the front end as `--define:X`.
      Defines: string list
      /// GC trampoline and heap-exhausted symbols the generated code calls (defined by the runtime).
      GcTrampolineSymbol: string
      HeapExhaustedSymbol: string
      /// Heap offset where the runtime places the heap-literal blob (positive, 8-aligned).
      LiteralAreaOffset: int64
      /// Functions whose function-typed parameters are heap-entry parameters, besides parameters
      /// marked `[<HeapEntry>]` (TypedLower HEAP-ENTRY ROOTS).
      HeapEntryFunctions: string list
      /// "error": a heap-entry root reaching a mutable module-level heap value without
      /// `[<PerProc>]`/`[<Immutable>]` fails the compile; "report" (default until the OS marks its
      /// roots, RC.md 9.3 S2): roots and violations are only
      /// returned (`Lowered.Roots`); "off".
      HeapEntryCheck: string
      /// Emit safe-point preemption polls at loop back-edges and non-leaf entries
      /// (checking RuntimeContext.PreemptPending and calling PreemptHandler).
      PreemptPoll: bool
      /// Emit a relocatable dynamic `.rbo` loadable into an already-running heap
      /// (relocatable function-table base, relocatable literal slab base, no statics).
      DynamicRbo: bool
      /// Emit immutable `"FSM1"` zero-codegen F# <-> Dinah shape metadata in `.rodata`
      /// exported as `__rbt_fsharp_meta` (zero generated binding thunks).
      EmitFSharpMeta: bool
      /// Extra top-level function names to export (exact match or `$<digits>` suffix).
      ExtraExports: string list
      /// Run `IrVerify.noAllocUnderSpinLock` even for unattributed conventional kernel lock names
      /// (`--verify-spinlocks`). When false, the pass still runs automatically whenever
      /// `[<SpinLockAcquire>]` or `[<SpinLockRelease>]` attributes are used in the program.
      VerifySpinLocks: bool
      /// Wave 31F: Opt-in closed-world whole-program CPS optimizations (`--whole-program`):
      /// devirtualization, HOF specialization, tuple/DU param & return unboxing, cross-module
      /// inlining/contification/dead-function stripping, and constant-thunk propagation.
      WholeProgram: bool }

let defaultOptions sources entry =
    { Sources = sources
      Entry = entry
      EntryArgs = []
      Defines = []
      GcTrampolineSymbol = "rt_gc"
      HeapExhaustedSymbol = "rt_oom"
      LiteralAreaOffset = 8L
      HeapEntryFunctions = []
      HeapEntryCheck = "report"
      PreemptPoll = false
      DynamicRbo = false
      EmitFSharpMeta = false
      ExtraExports = []
      VerifySpinLocks = false
      WholeProgram = false }

/// A lowered program: LowIR, the function table (function name per index) and the heap-literal blob.
type Lowered =
    { Program: LowIR.Program
      Table: string[]
      Literals: byte[]
      /// The static scalar area (`StaticsSymbol`): module-level integer scalars, shared by every
      /// heap and CPU, outside every GC (TypedLower STATIC SCALAR GLOBALS).
      Statics: TL.StaticsLayout
      /// The heap-entry roots and their module-record slot sets (`SlotSetSymbol i` in .rodata).
      Roots: TL.HeapEntryRoot list
      /// Optional `"FSM1"` metadata descriptor emitted when `Options.EmitFSharpMeta = true`.
      FSharpMeta: Js.FSharpBackend.MetaEmit.MetaModule option
      /// Internal LowIR labels rooted & exported for `FSharpMeta`.
      FSharpMetaLabels: string list }

/// Install the language packs a freestanding F# program needs (idempotent).
let installPacks () =
    Backend.install Js.FSharpBackend.Pack.pack
    Backend.install Js.MachineBackend.Pack.pack
    Backend.install Js.CryptoBackend.Pack.pack
    Backend.install Js.NativeHostBackend.Pack.pack
    Js.FSharpBackend.NativeRuntime.register ()
    Js.Runtime.NativeBuiltins.install Js.NativeHostBackend.Runtime.pack

/// Lower with a link-time function table: indices are handed out by counting, the table base is
/// `FunctionTableSymbol`. Restores LowerToLowIR's hooks afterwards. Returns the lowered program and
/// the table (function name per index).
let private lowerWithSymbolicTable (lower: unit -> LowIR.Program) : LowIR.Program * string[] =
    let savedBase = LowerToLowIR.funcTableBaseAddr
    let savedRegister = LowerToLowIR.funcTableRegister
    let savedPatch = LowerToLowIR.funcTablePatch
    let savedSymbol = LowerToLowIR.funcTableSymbol
    let mutable next = 0
    LowerToLowIR.funcTableBaseAddr <- 0L
    LowerToLowIR.funcTableRegister <- fun _ -> (let i = next in next <- next + 1; i)
    LowerToLowIR.funcTablePatch <- fun _ _ -> ()
    LowerToLowIR.funcTableSymbol <- Some FunctionTableSymbol
    try
        let low = lower ()
        let table = Array.create next ""
        for KeyValue(name, idx) in LowerToLowIR.getLinearityFuncTableIndices () do
            if idx >= 0 && idx < next then table.[idx] <- name
        low, table
    finally
        LowerToLowIR.funcTableBaseAddr <- savedBase
        LowerToLowIR.funcTableRegister <- savedRegister
        LowerToLowIR.funcTablePatch <- savedPatch
        LowerToLowIR.funcTableSymbol <- savedSymbol

/// Append the function table to `m` as `.data` symbol `FunctionTableSymbol` (exported, 8 bytes per
/// slot, each an absolute relocation to its function; an unassigned slot stays 0).
let appendFunctionTable (m: AotModule) (table: string[]) : AotModule =
    let defined = m.Symbols |> Array.map (fun s -> s.Name) |> Set.ofArray
    for name in table do
        if name <> "" && not (defined.Contains name) then
            failwithf "AotFrontDoor: function table entry '%s' has no code in the module" name
    let baseOff = (m.Data.Length + 7) &&& ~~~7
    let data = Array.append (Array.append m.Data (Array.zeroCreate (baseOff - m.Data.Length))) (Array.zeroCreate (8 * table.Length))
    let sym =
        { Name = FunctionTableSymbol
          Section = ".data"
          Offset = baseOff
          Size = 8 * table.Length
          IsExported = true
          IsNoAllocSysV = false
          IsNoAllocSysVHelper = false
          Align = 0 }
    let relocs =
        table
        |> Array.mapi (fun i name ->
            if name = "" then None
            else Some { Section = ".data"; Offset = baseOff + 8 * i; Symbol = name; Addend = 0L })
        |> Array.choose id
    { m with
        Data = data
        Symbols = Array.append m.Symbols [| sym |]
        DataRelocations = Array.append m.DataRelocations relocs }

/// Lower with string literals pooled into `pool` (both lowering hooks); restores the hooks afterwards.
/// A float literal is an error: freestanding programs have no permanent number area.
let private lowerWithLiteralPool (pool: Lazy<LiteralPool>) (lower: unit -> 'a) : 'a =
    let savedLow = LowerToLowIR.allocPermanentString
    let savedCps = CpsEmit.allocPermanentString
    let savedNum = CpsEmit.allocPermanentNumber
    let intern (s: string) = pool.Force().Intern s
    LowerToLowIR.allocPermanentString <- intern
    CpsEmit.allocPermanentString <- intern
    CpsEmit.allocPermanentNumber <- fun f ->
        failwithf "AOT front door: float literal %g needs a permanent number, which freestanding programs do not have" f
    try lower ()
    finally
        LowerToLowIR.allocPermanentString <- savedLow
        CpsEmit.allocPermanentString <- savedCps
        CpsEmit.allocPermanentNumber <- savedNum

/// The safepoint effects the AOT program's builtins have. A runtime builtin (an installed
/// NativeBuiltins pack's; what a call links to) has the effect of its definition (`define` may
/// safepoint, `defineNoGc` does not). Otherwise an installed language pack's inline builtin: it
/// allocates (Allocates) or it does not reach a safepoint, since code generation calls out only to
/// the runtime builtin of the same name, covered by the first rule. Unknown names have none.
let builtinEffects () : BuiltinRegistry =
    let packEffects = Js.Runtime.NativeBuiltins.effectsOf (Js.Runtime.NativeBuiltins.installedPacks ())
    { TryGetAddress = fun _ -> None
      TryGetEffect = fun name ->
        match Map.tryFind name packEffects with
        | Some effect -> Some effect
        | None ->
            match LowCodeGen.tryPackInlineBuiltin name with
            | Some entry when entry.Allocates -> Some BuiltinCallEffect.MaySafepoint
            | Some _ -> Some BuiltinCallEffect.NoSafepoint
            | None -> None }

/// `[<NoAlloc>]` (TypedLower.isNoAllocLabel): every marked function, and everything it calls, must
/// not allocate, reach a safepoint or call what the check cannot see (an indirect or unknown call).
/// Fails with the call chain of each violation.
let verifyNoAlloc (low: LowIR.Program) : unit =
    if not (TL.noAllocFunctions ()).IsEmpty then
        let pass = IrVerify.noAllocationPass "no-alloc" (builtinEffects ()) TL.isNoAllocLabel false
        match IrVerify.verifyProgram [ pass ] low with
        | [] -> ()
        | diags ->
            let lines =
                diags |> List.map (fun d -> sprintf "  %s: %s (via %s)" d.Function d.Message (String.concat " -> " d.CallChain))
            failwithf "[<NoAlloc>] violated:\n%s" (String.concat "\n" lines)

/// The LowIR name of front-end function `label`: itself, or `label` with a `$<digits>` suffix.
let tryResolveLabel (names: Set<string>) (label: string) : string option =
    if names.Contains label then Some label
    else
        names
        |> Seq.tryFind (fun name ->
            let i = name.LastIndexOf '$'
            i > 0
            && name.Substring(0, i) = label
            && name.Substring(i + 1) |> Seq.forall System.Char.IsDigit)

/// Resolve `[<NoAllocSysV>]` internal labels against `low.Functions` (exact or `$<digits>` suffix).
/// Fails hard if any `[<NoAllocSysV>]` export was dropped before LowIR verification.
let private resolveSysVSpecs (low: LowIR.Program) : Js.Asm.AotObject.NoAllocSysVSpec list =
    let specs = TL.noAllocSysVExports ()
    if specs.IsEmpty then []
    else
        let names = low.Functions |> List.map (fun f -> f.Name) |> Set.ofList
        specs |> List.map (fun spec ->
            match tryResolveLabel names spec.InternalLabel with
            | Some actual -> { spec with InternalLabel = actual }
            | None ->
                failwithf "[<NoAllocSysV>] export '%s' (internal label '%s') is missing from LowIR" spec.ExportName spec.InternalLabel)

/// `[<NoAllocSysV>]` (TypedLower.noAllocSysVExports): stronger check guaranteeing each
/// exported function and its entire transitive call graph are allocation-free and completely
/// independent of the managed heap, runtime context, static globals, and external symbols.
let verifyNoAllocSysV (low: LowIR.Program) : unit =
    let resolved = resolveSysVSpecs low
    if not resolved.IsEmpty then
        let roots = resolved |> List.map (fun s -> s.InternalLabel) |> Set.ofList
        let isRoot label = roots.Contains label
        let pass = IrVerify.noAllocHeapIndependentPass "no-alloc-sysv" isRoot
        match IrVerify.verifyProgram [ pass ] low with
        | [] -> ()
        | diags ->
            let lines =
                diags |> List.map (fun d -> sprintf "  %s: %s (via %s)" d.Function d.Message (String.concat " -> " d.CallChain))
            failwithf "[<NoAllocSysV>] violated:\n%s" (String.concat "\n" lines)

/// Region-aware spinlock verification (`IrVerify.noAllocUnderSpinLockPass`): runs automatically
/// whenever `[<SpinLockAcquire>]` / `[<SpinLockRelease>]` markers (or `--verify-spinlocks`
/// known kernel lock names) are present in the lowered program.
let verifySpinLocks (low: LowIR.Program) : unit =
    if not (TL.spinLockAcquireFunctions ()).IsEmpty || not (TL.spinLockReleaseFunctions ()).IsEmpty then
        let policy : IrVerify.SpinLockPolicy =
            { IsAcquire = TL.isSpinLockAcquireLabel
              IsRelease = TL.isSpinLockReleaseLabel
              IsForbid = TL.isSpinLockForbidLabel }
        let pass = IrVerify.noAllocUnderSpinLockPass "no-alloc-under-spinlock" (builtinEffects ()) policy
        match IrVerify.verifyProgram [ pass ] low with
        | [] -> ()
        | diags ->
            let lines =
                diags |> List.map (fun d -> sprintf "  %s: %s (via %s)" d.Function d.Message (String.concat " -> " d.CallChain))
            failwithf "[noAllocUnderSpinLock] violated:\n%s" (String.concat "\n" lines)

// TypedLower's non-persistent entry has one outer recursive group, optionally
// wrapped in record allocation and publication. Only the right spine of its
// continuation is a list of independent initializer scopes. Never descend into
// an initializer (even a large one), or into the final entry call. Do this
// before inlining can obscure that boundary.
//
// Use ordinary direct siblings, not closures stored in the record or raw
// pointers to it. Lambda lifting then threads the same kinded module root and
// any required sibling environments through calls, including across GC.
let private partitionInitializers main =
    let split defs body =
        let maxNodes = 1024
        let maxStatements = 64
        let work = System.Collections.Generic.Stack<HL.Expr>()
        let weight statement =
            work.Push statement
            let mutable count = 0
            while count < maxNodes && work.Count <> 0 do
                HL.pushChildrenReverse work.Push (work.Pop())
                count <- count + 1
            work.Clear()
            count
        let mutable helpers = []
        let mutable calls = []
        let mutable index = 0
        let mutable start = body
        let mutable nodes = 0
        let mutable statements = 0
        // Copy only the bounded sequence spine, sharing every statement.
        let rec chunk count expr =
            match expr with
            | HL.Seq(stmt, rest) when count > 0 -> HL.Seq(stmt, chunk (count - 1) rest)
            | _ -> HL.Lit(HL.LInt 0L)
        let flush next =
            let name = Ident.genStated (sprintf "__rbt_module_init_%d" index) ValueKind.Int
            index <- index + 1
            helpers <- (name, HL.Params.plain [], None, chunk statements start) :: helpers
            calls <- HL.PlainClosureCall(HL.Var name, []) :: calls
            start <- next
            nodes <- 0
            statements <- 0
        let rec collect expr =
            match expr with
            | HL.Seq(statement, rest) ->
                let cost = weight statement
                if statements = maxStatements || (statements > 0 && nodes + cost > maxNodes) then
                    flush expr
                statements <- statements + 1
                nodes <- nodes + cost
                collect rest
            | entry ->
                if statements > 0 && (not calls.IsEmpty || nodes >= maxNodes) then flush entry
                if calls.IsEmpty then HL.LetRec(defs, body)
                else
                    let run = List.fold (fun rest call -> HL.Seq(call, rest)) entry calls
                    HL.LetRec(List.fold (fun acc helper -> helper :: acc) defs helpers, run)
        collect body
    match main with
    | HL.LetRec(defs, body) -> split defs body
    | HL.Let(ids, record, HL.LetRec(defs, body)) ->
        HL.Let(ids, record, split defs body)
    | HL.Let(ids, record, HL.Seq(publish, HL.LetRec(defs, body))) ->
        HL.Let(ids, record, HL.Seq(publish, split defs body))
    | _ -> main

/// Front end -> HighLang -> CPS -> LowIR, with the symbolic function table and the literal pool.
/// `buildMain` builds the entry program from the entry name and arguments (`TL.buildEntryMain`, or
/// `TL.buildSharedEntryMain` for a shared library).
let private withWholeProgramMode (enabled: bool) (f: unit -> 'T) : 'T =
    if not enabled then f ()
    else
        let savedCps = CpsOptimize.wholeProgramActive
        let savedDevirt = TL.wholeProgramDevirt
        CpsOptimize.wholeProgramActive <- true
        TL.wholeProgramDevirt <- true
        try f ()
        finally
            CpsOptimize.wholeProgramActive <- savedCps
            TL.wholeProgramDevirt <- savedDevirt

let lowerSourcesWith (buildMain: string -> HL.Expr list -> HL.Expr) (opts: Options) : Lowered =
    withWholeProgramMode opts.WholeProgram (fun () ->
    installPacks ()
    TL.setSourcePaths opts.Sources
    let savedDefines = Rbt.Compiler.FSharpFrontend.TypedFrontend.defines
    let savedStatics, savedStaticsSymbol = TL.staticScalarGlobals, TL.staticsSymbol
    Rbt.Compiler.FSharpFrontend.TypedFrontend.defines <- CompilerDefine :: opts.Defines
    TL.staticScalarGlobals <- not opts.DynamicRbo
    TL.staticsSymbol <- StaticsSymbol
    let savedEntryFns, savedEntryCheck = TL.heapEntryFunctions, TL.heapEntryCheck
    TL.heapEntryFunctions <- Set.ofList opts.HeapEntryFunctions
    TL.heapEntryCheck <- opts.HeapEntryCheck
    let savedPublish = TL.publishModuleRecord
    let savedEmitMeta, savedMetaExports, savedDynModRoot = TL.emitFSharpMeta, TL.fsharpMetaExports, TL.dynamicModuleRootSymbol
    TL.publishModuleRecord <- not opts.DynamicRbo
    let savedVerifySpinLocks = TL.verifyKnownSpinLockNames
    TL.verifyKnownSpinLockNames <- opts.VerifySpinLocks
    TL.emitFSharpMeta <- opts.EmitFSharpMeta
    TL.fsharpMetaExports <- opts.ExtraExports
    TL.dynamicModuleRootSymbol <- if opts.DynamicRbo && opts.EmitFSharpMeta then Some DynModRootAddrSymbol else None
    let main =
        try buildMain opts.Entry (opts.EntryArgs |> List.map (fun n -> HL.Lit(HL.LInt n))) |> partitionInitializers
        finally
            Rbt.Compiler.FSharpFrontend.TypedFrontend.defines <- savedDefines
            TL.staticScalarGlobals <- savedStatics
            TL.staticsSymbol <- savedStaticsSymbol
            TL.heapEntryFunctions <- savedEntryFns
            TL.heapEntryCheck <- savedEntryCheck
            TL.publishModuleRecord <- savedPublish
            TL.verifyKnownSpinLockNames <- savedVerifySpinLocks
            TL.emitFSharpMeta <- savedEmitMeta
            TL.fsharpMetaExports <- savedMetaExports
            TL.dynamicModuleRootSymbol <- savedDynModRoot
    let statics = TL.lastStaticsLayout ()
    let roots = TL.lastHeapEntryRoots ()
    let fsharpMeta = TL.lastFSharpMeta ()
    let fsharpMetaLabels = TL.lastFSharpMetaLabels ()
    let low, table, litBytes =
        if opts.DynamicRbo then
            let encode =
                match stringLiteralEncoder with
                | Some e -> e
                | None -> failwith "AOT front door: a string literal needs the F# runtime's string encoder (AotFrontDoor.stringLiteralEncoder is not set)"
            let relPool = RelativeLiteralPool(encode)
            let rewritten = rewriteDynamicStringLiterals relPool main
            let savedDyn = LowerToLowIR.dynamicFuncBaseSymbol
            let savedLowStr = LowerToLowIR.allocPermanentString
            let savedCpsStr = CpsEmit.allocPermanentString
            let savedNum = CpsEmit.allocPermanentNumber
            LowerToLowIR.dynamicFuncBaseSymbol <- Some DynFuncBaseSymbol
            // Avoid baking permanent offsets from closure FuncJsNames (leave undefined = 3L).
            LowerToLowIR.allocPermanentString <- fun _ -> 3L
            CpsEmit.allocPermanentString <- fun s -> failwithf "DynamicRbo: unexpected late string literal '%s'" s
            CpsEmit.allocPermanentNumber <- fun f -> failwithf "DynamicRbo: float literal %g unsupported" f
            let l, t =
                try
                    lowerWithSymbolicTable (fun () ->
                        let m : HL.Module = HighLangOptimize.optimizeModule { Main = rewritten }
                        let cps = Pipeline.compile m
                        LowerToLowIR.lowerProgram (Linearity.linearizeProgram cps) false false)
                finally
                    LowerToLowIR.dynamicFuncBaseSymbol <- savedDyn
                    LowerToLowIR.allocPermanentString <- savedLowStr
                    CpsEmit.allocPermanentString <- savedCpsStr
                    CpsEmit.allocPermanentNumber <- savedNum
            l, t, relPool.Bytes
        else
            let pool =
                lazy
                    (match stringLiteralEncoder with
                     | Some encode -> LiteralPool(opts.LiteralAreaOffset, encode)
                     | None -> failwith "AOT front door: a string literal needs the F# runtime's string encoder (AotFrontDoor.stringLiteralEncoder is not set)")
            let l, t =
                lowerWithLiteralPool pool (fun () ->
                    lowerWithSymbolicTable (fun () ->
                        let m : HL.Module = HighLangOptimize.optimizeModule { Main = main }
                        let cps = Pipeline.compile m
                        LowerToLowIR.lowerProgram (Linearity.linearizeProgram cps) false false))
            l, t, (if pool.IsValueCreated then pool.Value.Bytes else [||])
    verifyNoAlloc low
    verifyNoAllocSysV low
    verifySpinLocks low
    { Program = low
      Table = table
      Literals = litBytes
      Statics = statics
      Roots = roots
      FSharpMeta = fsharpMeta
      FSharpMetaLabels = fsharpMetaLabels })

/// `lowerSourcesWith` the ordinary entry program.
let lowerSources (opts: Options) : Lowered =
    lowerSourcesWith TL.buildEntryMain opts

let private writeTargetU64 (arch: Js.Asm.Target.Arch) (buf: byte[]) (offset: int) (v: uint64) =
    if Js.Asm.Target.endiannessFor arch = Js.Asm.Target.BigEndian then
        System.Buffers.Binary.BinaryPrimitives.WriteUInt64BigEndian(System.Span<byte>(buf, offset, 8), v)
    else
        System.Buffers.Binary.BinaryPrimitives.WriteUInt64LittleEndian(System.Span<byte>(buf, offset, 8), v)

let private targetU64Bytes (arch: Js.Asm.Target.Arch) (v: uint64) : byte[] =
    let b = Array.zeroCreate<byte> 8
    writeTargetU64 arch b 0 v
    b

/// Append the heap-literal blob and its size to `.rodata` (both symbols, even when the blob is empty,
/// so the runtime links the same way for every program).
let appendHeapLiterals (m: AotModule) (blob: byte[]) : AotModule =
    let align8 n = (n + 7) &&& ~~~7
    let sizeOff = align8 m.Rodata.Length
    let blobOff = sizeOff + 8
    let rodata = Array.zeroCreate<byte> (blobOff + blob.Length)
    Array.blit m.Rodata 0 rodata 0 m.Rodata.Length
    writeTargetU64 m.Arch rodata sizeOff (uint64 (int64 blob.Length))
    Array.blit blob 0 rodata blobOff blob.Length
    let sym name off size =
        { Name = name; Section = ".rodata"; Offset = off; Size = size; IsExported = true; IsNoAllocSysV = false; IsNoAllocSysVHelper = false; Align = 8 }
    { m with
        Rodata = rodata
        Symbols = Array.append m.Symbols [| sym HeapLiteralsSizeSymbol sizeOff 8; sym HeapLiteralsSymbol blobOff blob.Length |] }

/// Append the static scalar area to `.data` as exported symbol `StaticsSymbol` (8-aligned, its
/// initial values in target endianness; at least 8 bytes so the symbol always exists).
let appendStatics (m: AotModule) (statics: TL.StaticsLayout) : AotModule =
    let baseOff = (m.Data.Length + 7) &&& ~~~7
    let bytes =
        if statics.Size = 0 then Array.zeroCreate 8
        elif Js.Asm.Target.endiannessFor m.Arch = Js.Asm.Target.BigEndian then
            // TypedLower encodes initial 8-byte scalar slots in host little-endian; swap to BE for Big-Endian targets.
            let swapped = Array.copy statics.Bytes
            let mutable o = 0
            while o + 8 <= swapped.Length do
                let v = System.Buffers.Binary.BinaryPrimitives.ReadUInt64LittleEndian(System.ReadOnlySpan<byte>(swapped, o, 8))
                System.Buffers.Binary.BinaryPrimitives.WriteUInt64BigEndian(System.Span<byte>(swapped, o, 8), v)
                o <- o + 8
            swapped
        else statics.Bytes
    let data = Array.zeroCreate<byte> (baseOff + bytes.Length)
    Array.blit m.Data 0 data 0 m.Data.Length
    Array.blit bytes 0 data baseOff bytes.Length
    { m with
        Data = data
        Symbols = Array.append m.Symbols [| { Name = StaticsSymbol; Section = ".data"; Offset = baseOff; Size = bytes.Length; IsExported = true; IsNoAllocSysV = false; IsNoAllocSysVHelper = false; Align = 8 } |] }

/// Append each heap-entry root's slot set to `.rodata` as `SlotSetSymbol i` (8-aligned).
let appendSlotSets (m: AotModule) (roots: TL.HeapEntryRoot list) : AotModule =
    let blob = ResizeArray<byte>(m.Rodata)
    let symbols = ResizeArray<_>()
    roots |> List.iteri (fun i r ->
        while blob.Count % 8 <> 0 do blob.Add 0uy
        let words = if r.Slots.IsEmpty then 0 else List.max r.Slots / 64 + 1
        let bits = Array.zeroCreate<uint64> words
        for s in r.Slots do bits[s / 64] <- bits[s / 64] ||| (1UL <<< (s % 64))
        let off = blob.Count
        blob.AddRange(targetU64Bytes m.Arch (uint64 words))
        for w in bits do blob.AddRange(targetU64Bytes m.Arch w)
        symbols.Add { Name = SlotSetSymbol i; Section = ".rodata"; Offset = off; Size = 8 * (words + 1); IsExported = true; IsNoAllocSysV = false; IsNoAllocSysVHelper = false; Align = 8 })
    { m with Rodata = blob.ToArray(); Symbols = Array.append m.Symbols (symbols.ToArray()) }

/// AOT code generation options for `opts` (symbolic link, runtime symbols, unreachable code dropped).
let aotOptions (opts: Options) : LowCodeGen.AotCompileOptions =
    { Target = { Arch = Target.current; Gc = GcPolicy.semispaceCheney; Link = AotSymbolic }
      ExportedSymbols = Set.empty
      ExternalBuiltinSymbols = Map.empty
      GcTrampolineSymbol = Some opts.GcTrampolineSymbol
      HeapExhaustedSymbol = Some opts.HeapExhaustedSymbol
      OldAllocSymbol = None
      DropUnreachableFunctions = true
      NoAllocSysVExports = [] }

let private verifySysVClosure (m: AotModule) : unit =
    let sysVRoots = m.Symbols |> Array.filter (fun s -> s.IsNoAllocSysV || s.IsNoAllocSysVHelper)
    if sysVRoots.Length > 0 then
        let byName = m.Symbols |> Array.map (fun s -> s.Name, s) |> Map.ofArray
        let textSyms = m.Symbols |> Array.filter (fun s -> s.Section = ".text")
        let ownerOf off =
            textSyms |> Array.tryFind (fun s -> off >= s.Offset && off < s.Offset + s.Size)
        let visited = System.Collections.Generic.HashSet<string>(System.StringComparer.Ordinal)
        let queue = System.Collections.Generic.Queue<string>()
        for r in sysVRoots do
            if visited.Add r.Name then queue.Enqueue r.Name
        while queue.Count > 0 do
            let cur = queue.Dequeue()
            for reloc in m.Relocations do
                match ownerOf reloc.Offset with
                | Some owner when owner.Name = cur ->
                    match Map.tryFind reloc.Symbol byName with
                    | None ->
                        failwithf "[<NoAllocSysV>] post-codegen: '%s' references undefined symbol '%s'" cur reloc.Symbol
                    | Some target ->
                        if target.Section = ".data" then
                            failwithf "[<NoAllocSysV>] post-codegen: '%s' references .data symbol '%s'" cur reloc.Symbol
                        if target.Name = HeapLiteralsSymbol || target.Name = HeapLiteralsSizeSymbol then
                            failwithf "[<NoAllocSysV>] post-codegen: '%s' references heap literals symbol '%s'" cur reloc.Symbol
                        if target.Section = ".text" && visited.Add target.Name then
                            queue.Enqueue target.Name
                | _ -> ()

/// Append 8-byte zero-initialized `.rodata` patch slots (e.g., `DynFuncBaseSymbol`, `DynLitBaseSymbol`).
let appendRodataU64Slots (m: AotModule) (names: string list) : AotModule =
    if names.IsEmpty then m
    else
        let align8 n = (n + 7) &&& ~~~7
        let baseOff = align8 m.Rodata.Length
        let rodata = Array.zeroCreate<byte> (baseOff + names.Length * 8)
        Array.blit m.Rodata 0 rodata 0 m.Rodata.Length
        let syms =
            names
            |> List.mapi (fun i name ->
                { Name = name; Section = ".rodata"; Offset = baseOff + i * 8; Size = 8; IsExported = true; IsNoAllocSysV = false; IsNoAllocSysVHelper = false; Align = 8 })
            |> Array.ofList
        { m with Rodata = rodata; Symbols = Array.append m.Symbols syms }

let private resolveExtraExports (low: LowIR.Program) (requested: string list) : (string * string) list =
    if requested.IsEmpty then []
    else
        let names = low.Functions |> List.map (fun f -> f.Name)
        requested
        |> List.choose (fun req ->
            if List.contains req names then Some (req, req)
            else
                names
                |> List.tryFind (fun label ->
                    let i = label.LastIndexOf '$'
                    let bare = if i > 0 then label.Substring(0, i) else label
                    let okSuffix = i < 0 || (label.Substring(i + 1) |> Seq.forall System.Char.IsDigit)
                    okSuffix && (bare = req || bare.EndsWith("." + req) || bare.EndsWith("_" + req)))
                |> Option.map (fun actual -> req, actual))

let private appendExportAliases (m: AotModule) (extra: (string * string) list) : AotModule =
    if extra.IsEmpty then m
    else
        let existing = System.Collections.Generic.HashSet<string>(m.Symbols |> Array.map (fun s -> s.Name), System.StringComparer.Ordinal)
        let byName = m.Symbols |> Array.map (fun s -> s.Name, s) |> dict
        let aliases = ResizeArray<SymbolDef>()
        for req, actual in extra do
            if req <> actual && not (existing.Contains req) then
                match byName.TryGetValue actual with
                | true, sym ->
                    existing.Add req |> ignore
                    aliases.Add { sym with Name = req; IsExported = true }
                | _ -> ()
        if aliases.Count = 0 then m
        else { m with Symbols = Array.append m.Symbols (aliases.ToArray()) }

/// Append `"FSM1"` zero-codegen F# <-> Dinah metadata blob into `.rodata` as exported symbol `__rbt_fsharp_meta`.
let appendFSharpMeta (m: AotModule) (meta: Js.FSharpBackend.MetaEmit.MetaModule) : AotModule =
    let symIdxByName =
        m.Symbols
        |> Array.mapi (fun idx s -> s.Name, uint32 idx)
        |> dict
    let resolvedFuncs =
        meta.Funcs
        |> Array.map (fun f ->
            let symName = meta.Strings.[int f.SymNameStr]
            let idx =
                match symIdxByName.TryGetValue symName with
                | true, i -> i
                | _ ->
                    // Match `name$<digits>` suffix if LowIR/CPS renamed the internal label.
                    match m.Symbols |> Array.tryFindIndex (fun s -> s.Section = ".text" && (s.Name = symName || s.Name.StartsWith(symName + "$", System.StringComparison.Ordinal))) with
                    | Some i -> uint32 i
                    | None -> Js.FSharpBackend.MetaEmit.NoFuncSymIdx
            { f with SymIdx = idx })
    let resolved = { meta with Funcs = resolvedFuncs }
    let blob = Js.FSharpBackend.MetaEmit.encode resolved
    let baseOff = (m.Rodata.Length + 7) &&& ~~~7
    let rodata = Array.zeroCreate<byte> (baseOff + blob.Length)
    Array.blit m.Rodata 0 rodata 0 m.Rodata.Length
    Array.blit blob 0 rodata baseOff blob.Length
    let sym =
        { Name = Js.FSharpBackend.MetaEmit.MetaSymbol
          Section = ".rodata"
          Offset = baseOff
          Size = blob.Length
          IsExported = true
          IsNoAllocSysV = false
          IsNoAllocSysVHelper = false
          Align = 8 }
    { m with
        Rodata = rodata
        Symbols = Array.append m.Symbols [| sym |] }

/// Compile a lowered program (from `lowerSources`) to an AotModule with the function table in `.data`
/// and the heap literals in `.rodata`.
let compileLowered (opts: Options) (lowered: Lowered) : AotModule =
    let low, table = lowered.Program, lowered.Table
    let extra = resolveExtraExports low opts.ExtraExports
    let metaExtra = resolveExtraExports low lowered.FSharpMetaLabels
    let exported =
        Set.ofArray table
        |> Set.remove ""
        |> Set.add EntrySymbol
        |> Set.union (extra |> List.map snd |> Set.ofList)
        |> Set.union (metaExtra |> List.map snd |> Set.ofList)
    let resolvedSysV = resolveSysVSpecs low
    let aotOpts = { aotOptions opts with ExportedSymbols = exported; NoAllocSysVExports = resolvedSysV }
    let sysVLabels = resolvedSysV |> List.map (fun s -> s.InternalLabel) |> Set.ofList
    let skipPreempt (name: string) =
        TL.isNoAllocLabel name || TL.isNoPreemptLabel name
        || TL.isSpinLockAcquireLabel name || TL.isSpinLockReleaseLabel name
        || sysVLabels.Contains name
    let prevSkip = LowCodeGen.setPreemptPollSkip (if opts.PreemptPoll then Some skipPreempt else None)
    let m =
        try LowCodeGen.compileProgramToAotModule BuiltinRegistry.empty low false aotOpts
        finally LowCodeGen.setPreemptPollSkip prevSkip |> ignore
    verifySysVClosure m
    let m = appendSlotSets (appendStatics (appendHeapLiterals (appendFunctionTable m table) lowered.Literals) lowered.Statics) lowered.Roots
    let m = appendExportAliases m (extra @ metaExtra)
    let m =
        match lowered.FSharpMeta with
        | Some meta -> appendFSharpMeta m meta
        | None -> m
    if opts.DynamicRbo then
        let dynSlots =
            if opts.EmitFSharpMeta then [ DynFuncBaseSymbol; DynLitBaseSymbol; DynModRootAddrSymbol ]
            else [ DynFuncBaseSymbol; DynLitBaseSymbol ]
        if m.Arch = Target.X64 then
            lowerToPurePicGot dynSlots m
        else
            appendRodataU64Slots m dynSlots
    else m

/// Sources -> AotModule.
let compile (opts: Options) : AotModule =
    compileLowered opts (lowerSources opts)

/// Symbols the module references but does not define (what the linker or runtime must supply).
let undefinedSymbols (m: AotModule) : string list =
    let defined = m.Symbols |> Array.map (fun s -> s.Name) |> Set.ofArray
    let gotSyms =
        m.GotEntries
        |> Seq.choose (fun g -> if g.Kind = GotSymbolAddr then Some g.Symbol else None)
    Seq.concat [ m.Relocations |> Seq.map (fun r -> r.Symbol); m.DataRelocations |> Seq.map (fun r -> r.Symbol); gotSyms ]
    |> Seq.filter (fun s -> not (defined.Contains s))
    |> Seq.distinct
    |> Seq.sort
    |> List.ofSeq

/// The crypto routines `m` calls (its undefined `crypto_*` symbols, with their helpers) as a module
/// of their own, to be linked next to `m`; None when `m` calls none.
let cryptoRoutinesFor (m: AotModule) : AotModule option =
    match undefinedSymbols m |> List.filter (fun s -> s.StartsWith "crypto_") with
    | [] -> None
    | roots -> Some (Js.CryptoBackend.Pack.routinesModule roots)

/// The runtime builtins `mods` call (their undefined symbols an installed runtime pack defines:
/// the F# runtime, and the native-host runtime with the collector), with their callees, as one module
/// to be linked next to them, together with the builtins `extraRoots`; None when there are none.
let runtimeBuiltinsForAllWithRoots (opts: Options) (extraRoots: string list) (mods: AotModule list) : AotModule option =
    installPacks ()
    let defined = mods |> Seq.collect (fun m -> m.Symbols) |> Seq.map (fun s -> s.Name) |> Set.ofSeq
    let called =
        mods |> List.collect undefinedSymbols
        |> List.filter (fun s -> not (defined.Contains s) && Js.Runtime.NativeBuiltins.isDefined s)
    match extraRoots @ called with
    | [] -> None
    | roots -> Some (Js.Runtime.NativeBuiltins.compileAotRoots (Set.ofList roots) "fsharp-runtime" (aotOptions opts))

/// `runtimeBuiltinsForAllWithRoots` without extra roots.
let runtimeBuiltinsForAll (opts: Options) (mods: AotModule list) : AotModule option =
    runtimeBuiltinsForAllWithRoots opts [] mods

/// `runtimeBuiltinsForAll` of one module.
let runtimeBuiltinsFor (opts: Options) (m: AotModule) : AotModule option =
    runtimeBuiltinsForAll opts [ m ]

/// The native-host runtime stubs for a kernel image (rt_kernel_start, rt_closure_entry, rt_proc_entry,
/// rt_gc glue calling the collector `rt_gc_collect`, rt_oom), as a module of their own. The collector
/// and the rest of the native-host runtime come from `runtimeBuiltinsForAll` over [program; stubs].
let kernelRuntime () : AotModule =
    Js.NativeHostBackend.Stubs.runtimeModule Js.NativeHostBackend.Stubs.KernelWindow.standard (Some "rt_gc_collect")


/// Compile the sources and run the entry natively in this process (JIT; `rbtc --run`), for tests
/// that execute the same F# source under rbt and another compiler. The entry's arguments are
/// `extraArgs` (e.g. a host buffer address) followed by `opts.EntryArgs`. The native JIT
/// supplies F# runtime builtins and a 1 MiB semispace (override with RBTC_RUN_HEAP_MB),
/// not the kernel runtime.
/// Returns the entry's result.
let runNative (opts: Options) (extraArgs: int64 list) : int64 =
    withWholeProgramMode opts.WholeProgram (fun () ->
    installPacks ()
    TL.setSourcePaths opts.Sources
    let savedDefines = Rbt.Compiler.FSharpFrontend.TypedFrontend.defines
    let savedVerifySpinLocks = TL.verifyKnownSpinLockNames
    Rbt.Compiler.FSharpFrontend.TypedFrontend.defines <- CompilerDefine :: opts.Defines
    TL.verifyKnownSpinLockNames <- opts.VerifySpinLocks
    let main =
        try TL.buildEntryMain opts.Entry ((extraArgs @ opts.EntryArgs) |> List.map (fun n -> HL.Lit(HL.LInt n))) |> partitionInitializers
        finally
            Rbt.Compiler.FSharpFrontend.TypedFrontend.defines <- savedDefines
            TL.verifyKnownSpinLockNames <- savedVerifySpinLocks
    use table = new Js.Runtime.NativeFuncTable.NativeFuncTable(4096)
    let pool = lazy (LiteralPool(8L, Js.QuoteLang.TypedPtr.StringObject.encode))
    let low =
        lowerWithLiteralPool pool (fun () ->
            Js.Runtime.NativeFuncTable.withLoweringHooks table (fun () ->
                let m : HL.Module = HighLangOptimize.optimizeModule { Main = main }
                let cps = Pipeline.compile m
                LowerToLowIR.lowerProgram (Linearity.linearizeProgram cps) false false))
    verifyNoAlloc low
    verifySpinLocks low
    let runtimeBuiltins jit registry = Js.Runtime.NativeBuiltins.compileJit (Js.Asm.Backend.current ()) jit registry
    let literals = pool.Value.Bytes
    let semispace =
        match System.Environment.GetEnvironmentVariable "RBTC_RUN_HEAP_MB" with
        | null | "" -> 1 <<< 20
        | value ->
            match System.Int32.TryParse value with
            | true, mb when mb > 0 && mb <= 1023 && int64 mb * (2L <<< 20) + int64 literals.Length + 8192L <= int64 System.Int32.MaxValue ->
                mb <<< 20
            | _ -> invalidArg "RBTC_RUN_HEAP_MB" "Expected a positive semispace size in MiB fitting the native heap window"
    let result, _, _ =
        Js.Runtime.SemispaceRuntime.compileAndRunNativeWithLiterals semispace true None BuiltinRegistry.empty runtimeBuiltins literals table low
    result)

/// Measured native execution metrics for benchmarks and allocation-collapse verification.
type NativeRunMetrics = {
    Result: int64
    HeapBytesAllocated: int64
    GcCollections: int
    ElapsedMs: float
    CodeBytes: int
}

/// Compile F# sources via the native pipeline, measure exact heap bytes allocated on a single
/// execution inside an isolated `SemispaceRuntime`, and measure average execution time (ms)
/// across `timedRuns` invocations after `warmupRuns` warmups.
let runNativeWithMetrics (opts: Options) (extraArgs: int64 list) (warmupRuns: int) (timedRuns: int) : NativeRunMetrics =
    withWholeProgramMode opts.WholeProgram (fun () ->
    installPacks ()
    TL.setSourcePaths opts.Sources
    let savedDefines = Rbt.Compiler.FSharpFrontend.TypedFrontend.defines
    let savedVerifySpinLocks = TL.verifyKnownSpinLockNames
    Rbt.Compiler.FSharpFrontend.TypedFrontend.defines <- CompilerDefine :: opts.Defines
    TL.verifyKnownSpinLockNames <- opts.VerifySpinLocks
    let main =
        try TL.buildEntryMain opts.Entry ((extraArgs @ opts.EntryArgs) |> List.map (fun n -> HL.Lit(HL.LInt n))) |> partitionInitializers
        finally
            Rbt.Compiler.FSharpFrontend.TypedFrontend.defines <- savedDefines
            TL.verifyKnownSpinLockNames <- savedVerifySpinLocks
    use table = new Js.Runtime.NativeFuncTable.NativeFuncTable(4096)
    let pool = lazy (LiteralPool(8L, Js.QuoteLang.TypedPtr.StringObject.encode))
    let low =
        lowerWithLiteralPool pool (fun () ->
            Js.Runtime.NativeFuncTable.withLoweringHooks table (fun () ->
                let m : HL.Module = HighLangOptimize.optimizeModule { Main = main }
                let cps = Pipeline.compile m
                LowerToLowIR.lowerProgram (Linearity.linearizeProgram cps) false false))
    verifyNoAlloc low
    verifySpinLocks low
    let literals = pool.Value.Bytes
    let semispace = 16 <<< 20
    let target = { CompileTarget.Arch = Js.Asm.Target.current; Gc = GcPolicy.semispaceCheney; Link = JitAbsolute }
    use runtime = new Js.Runtime.SemispaceRuntime.SemispaceRuntime(semispace, true, literals)
    use jit = new Js.Asm.Jit.JitCompiler(2 * 1024 * 1024)
    let savedGc = LowCodeGen.getGcTrampoline ()
    let savedExhausted = LowCodeGen.getHeapExhaustedHandler ()
    CompileTarget.withTarget target (fun () ->
        try
            LowCodeGen.setGcTrampoline runtime.GcTrampolineAddress
            LowCodeGen.setHeapExhaustedHandler runtime.HeapExhaustedAddress
            let builtins = Js.Runtime.NativeBuiltins.compileJit (Js.Asm.Backend.current ()) jit BuiltinRegistry.empty
            LowCodeGen.resetWave3CodegenDiagCounters ()
            LowCodeGen.resetWave4CodegenDiagCounters ()
            let code, sites, labels =
                LowCodeGen.compileProgramToBytesWithSites (Js.Asm.Backend.current ()) builtins low false
            let baseAddr = jit.WriteCodeWithSites(code, sites)
            Js.Runtime.NativeFuncTable.patchFromLabels table (int64 baseAddr) labels |> ignore
            let entryAddr = baseAddr + nativeint (Map.find "<main>" labels)

            // Exact single-run allocation measurement:
            let gcBefore = runtime.CollectionCount
            let allocBefore = runtime.CurrentAllocOffset
            let mutable bytesDuringGcs = 0L
            let mutable lastPostGcOffset = allocBefore
            runtime.SetPostCollectionHook(Some (fun toStart free ->
                bytesDuringGcs <- bytesDuringGcs + int64 semispace
                lastPostGcOffset <- free - runtime.HeapBase
                ignore toStart))
            let result = runtime.RunEntry(entryAddr)
            let gcAfter = runtime.CollectionCount
            let allocAfter = runtime.CurrentAllocOffset
            runtime.SetPostCollectionHook(None)
            let gcs = gcAfter - gcBefore
            let heapBytes =
                if gcs = 0 then max 0L (allocAfter - allocBefore)
                else bytesDuringGcs + max 0L (allocAfter - lastPostGcOffset)

            // Warmup & timed runs:
            for _ = 1 to max 0 warmupRuns do
                ignore (runtime.RunEntry(entryAddr))
            let runs = max 1 timedRuns
            let sw = System.Diagnostics.Stopwatch.StartNew()
            for _ = 1 to runs do
                ignore (runtime.RunEntry(entryAddr))
            sw.Stop()
            let avgMs = sw.Elapsed.TotalMilliseconds / float runs
            { Result = result
              HeapBytesAllocated = heapBytes
              GcCollections = gcs
              ElapsedMs = avgMs
              CodeBytes = code.Length }
        finally
            LowCodeGen.setGcTrampoline savedGc
            LowCodeGen.setHeapExhaustedHandler savedExhausted))
