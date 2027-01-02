/// Shared optimizing compiler for individual BaselineV4 functions and loop tails.
module internal Js.Compile.PageTier

open System
open Js.IR.Types
open Js.IR.LowCodeGen
open Js.Runtime.Context
module HL = Js.IR.HighLang
module Low = Js.IR.LowIR
module Pipeline = Js.IR.Pipeline
module Linearity = Js.IR.Linearity
module LowerToLowIR = Js.IR.LowerToLowIR

#if RJS_COMPILER_WORKER
open Js.CompilerWorker
type JitCompiler = RjsJitCompiler
#else
open Js.Asm.Jit
#endif

/// Runtime operations whose implementations differ between the local JIT
/// and the request-backed worker. All addresses are in the target world.
type Runtime = {
    GetBuiltins: unit -> BuiltinRegistry
    ContextBase: int64 -> int64
    InternString: string -> int64
    AllocNumber: float -> int64
    TryNamedWriteSlot: int64 -> (int64 * int64) option
    WriteCode: JitCompiler -> byte[] -> Js.Asm.Masm.ExternalSite list -> nativeint
    RegisterBlock: int64 -> int -> Map<string, int> -> string -> int -> unit
}

let configureCommonJsLowering (runtime: Runtime) (heapBase: int64) =
    Js.IR.LowCodeGen.setProxyShapeId (int64 Js.Object.Shape.registry.ProxyShape.Id)
    LowerToLowIR.funcTableBaseAddr <- int64 (Js.Runtime.FuncTable.baseAddress())
    LowerToLowIR.funcTableRegister <- Js.Runtime.FuncTable.register
    LowerToLowIR.funcTablePatch <- Js.Runtime.FuncTable.patch
    LowerToLowIR.funcTableSetMeta <- Js.Compile.JsIR.setFunctionMeta
    LowerToLowIR.heapBaseAddr <- heapBase
    // The external worker never runs the managed runtime's initialization.
    LowerToLowIR.typeErrorNullValueOffset <- ContextOffsets.TypeErrorNullValue
    LowerToLowIR.typeErrorUndefinedValueOffset <- ContextOffsets.TypeErrorUndefinedValue
    LowerToLowIR.allocPermanentString <- runtime.InternString
    Js.IR.CpsEmit.allocPermanentString <- runtime.InternString
    Js.IR.CpsEmit.allocPermanentNumber <- runtime.AllocNumber

let private configureJsLoweringForPageTier (runtime: Runtime) (heapBase: int64) =
    Js.IR.LowCodeGen.setFuncTableBase (int64 (Js.Runtime.FuncTable.baseAddress()))
    Js.IR.LowCodeGen.setTypeofStrings {
        Undefined = runtime.InternString "undefined"
        Object = runtime.InternString "object"
        Boolean = runtime.InternString "boolean"
        Number = runtime.InternString "number"
        String = runtime.InternString "string"
        Function = runtime.InternString "function"
        Symbol = runtime.InternString "symbol"
    }
    LowerToLowIR.allocNamedWriteICSlot <- Some Js.Compile.HlIcSeed.allocNamedICSlot
    LowerToLowIR.allocNamedWriteICSlotByOffset <- Some runtime.TryNamedWriteSlot
    configureCommonJsLowering runtime heapBase

let private scanMaxRegAndReturns (f: Low.FunDef) =
    let mutable maxReg =
        if List.isEmpty f.Params then 0
        else (List.maxBy (fun (r: Low.VReg) -> r.Id) f.Params).Id
    let mutable returns = 0
    let work = System.Collections.Generic.Stack<Low.Expr>()
    let note (r: Low.VReg) = maxReg <- max maxReg r.Id
    work.Push f.Body
    while work.Count <> 0 do
        let node = work.Pop()
        Low.nodeRegisters node note
        match node with
        | Low.Return _ -> returns <- returns + 1
        | _ -> for child in snd (Low.exprStep node) do work.Push child
    maxReg, returns

let private wrapReturnAllocPtr (lastReg: int) (allocSlot: Low.Atom) (body: Low.Expr) =
    // Some page callers (Function.prototype.call, B4 threaded words) reload R12
    // from context at return. Other internal JIT callers consume live R12. Keep
    // both current without copying the JS arguments into a wrapper frame.
    let mutable last = lastReg
    Low.rewriteBottomUp (fun changed child node ->
        match node with
        | Low.Return _ ->
            let ptr = Low.VReg.stated last ValueKind.RawAddr
            last <- last - 1
            Low.LetAllocPtr(ptr, Low.Store(Js.IR.Types.W64, allocSlot, Low.Vreg ptr, node))
        | _ when changed -> Low.mapChildren child node
        | _ -> node) body

/// B4 closures always supply themselves at [rbp+32], even when the closed
/// optimized function doesn't capture anything. State the extra slot on the
/// function, not the closure: JS metadata and every existing callee stay intact.
/// The generic JS prologue handles missing and surplus arguments from argc.
let private baselineCallableEntry allocSlot witness (f: Low.FunDef) =
    let maxReg, returns = scanMaxRegAndReturns f
    // Closure conversion can already have inserted an unused env parameter
    // in an escaping, capture-free function. In that case the original B4
    // callee slot is exactly that parameter; inserting another shifts all args.
    let parameters =
        if f.EnvParam then f.Params
        else f.Params.Head :: Low.VReg.stated (maxReg + 1) ValueKind.Value :: f.Params.Tail
    let envParam = parameters.[1]
    let isEnvSlotBuiltin prim =
        match Low.primopBuiltinName prim with
        | Some ("baseline_env_slot_get" | "baseline_env_slot_set") -> true
        | _ -> false
    let isClosureEnvBuiltin prim =
        match Low.primopBuiltinName prim with
        | Some "baseline_closure_env" -> true
        | _ -> false
    let highest = maxReg + (if f.EnvParam then 0 else 1)
    let bodyWithEnv =
        Low.rewriteBottomUp (fun changed child node ->
            match node with
            | Low.LetPrim(dst, prim, _, cont) when isClosureEnvBuiltin prim ->
                Low.LetAtom(dst, Low.Vreg envParam, child cont)
            | Low.LetPrim(dst, prim, Low.Lit 0L :: restArgs, cont) when isEnvSlotBuiltin prim ->
                Low.LetPrim(dst, prim, Low.Vreg envParam :: restArgs, child cont)
            | Low.LetPrim(_, prim, args, _) when isEnvSlotBuiltin prim ->
                failwithf "baselineCallableEntry: expected placeholder 0L first arg for env builtin, got %A" args
            | _ when changed -> Low.mapChildren child node
            | _ -> node) f.Body
    // rewriteBottomUp visits siblings right-to-left. Number its returns
    // backwards so the leftmost still receives the first fresh register.
    let last = highest + returns
    let body = wrapReturnAllocPtr last allocSlot bodyWithEnv
    let witnessed =
        match witness with
        | Some address -> Low.Store(Js.IR.Types.W64, Low.Lit address, Low.Lit -1L, body)
        | None -> body
    { f with EnvParam = true; Params = parameters; Body = witnessed }

/// Escaping pure child closures created inside a tiered function keep their
/// ClosureConvert-derived ABI (matching their CallMeta), but must still sync
/// AllocPtr before returning in case a BaselineV4 word called them directly.
let private wrapEscapingChildEntry allocSlot (f: Low.FunDef) =
    let maxReg, returns = scanMaxRegAndReturns f
    { f with Body = wrapReturnAllocPtr (maxReg + returns) allocSlot f.Body }

// A JIT owns its code for its entire lifetime. Only the serialized page
// compiler populates this table; helpers contain no world-specific JS values.
let private pageRoutines =
    System.Runtime.CompilerServices.ConditionalWeakTable<JitCompiler, Collections.Generic.Dictionary<SharedRoutine,int64>>()

let private internPageRoutine (runtime: Runtime) (jit: JitCompiler) trace =
    let cache = pageRoutines.GetOrCreateValue jit
    fun key build ->
        match cache.TryGetValue key with
        | true, addr -> addr
        | _ ->
            // Only the outer group is a function. Inner labels must fall
            // through to the epilogue, not receive implicit returns.
            let body = Js.Asm.StructuredAsm.LabelBlock ["entry", build ()]
            let cfg = Js.Asm.StructuredAsm.lowerToCfg "page_helper" Map.empty body
            let bytes, sites, _ = Js.Asm.StructuredAsm.emitWithSites (Js.Asm.Backend.current ()) cfg
            let addr = int64 (runtime.WriteCode jit bytes sites)
            cache.Add(key, addr)
            if trace then
                let label = sprintf "%A" key
                Console.Error.WriteLine($"[tier-helper] bytes={bytes.Length} {label} addr={addr:x}")
            addr

/// Compile only the selected FuncDef/continuation, never its containing script.
/// The isolated module returns its single entry as an escaping closure. Its
/// main is not executed; publish the native JS entry, not the module trampoline.
/// Runs off-thread-safe HL/IC/CPS/Linearity/Lower/codegen under `hlCompileLock`
/// (independent of BaselineV4's `compileLock`) and returns a main-thread publisher
/// that writes executable code and registers blocks.
let preparePageTierCode
    (runtime: Runtime)
    (jit: JitCompiler)
    (heapBase: int64)
    (arity: int)
    (witness: int64 option)
    (checkGeneration: unit -> bool)
    (produce: unit -> Result<HL.Module * string, string>)
    : Result<Js.Compile.BaselineV4.PreparedTierPublish, string> =
    lock Js.Compile.BaselineV4.hlCompileLock (fun () ->
        Js.IR.Backend.ensureInstalled ()
        if not (checkGeneration ()) then
            Error "stale tier generation"
        else
            let stamp () = if witness.IsSome then System.Diagnostics.Stopwatch.GetTimestamp() else 0L
            // Attribute only this compiler thread, not concurrent page or worker activity.
            let jitStart = if witness.IsSome then System.Runtime.JitInfo.GetCompilationTime(true) else TimeSpan.Zero
            let allocStart = if witness.IsSome then GC.GetAllocatedBytesForCurrentThread() else 0L
            let start = stamp ()
            match produce () with
            | Error reason -> Error reason
            | Ok (prog, sourceLabel) ->
                if not (checkGeneration ()) then
                    Error "stale tier generation"
                else
                    // Use a local scratch ShapeRegistry so background compilation never mutates
                    // Js.Object.Shape.registry or races with native Context ShapeCount updates.
                    let scratchShapes = Js.Object.Shape.ShapeRegistry()
                    let prog = Js.Compile.HlIcSeed.seedHotModule scratchShapes prog
                    if not (checkGeneration ()) then
                        Error "stale tier generation"
                    else
                        Js.Compile.JsIRToHL.ensureTierEnvBuiltinFacts ()
                        configureJsLoweringForPageTier runtime heapBase
                        let contract = ProgramOptimizationContract.openWorld
                        let prepared = stamp ()
                        let cfg = Pipeline.compileToCfg prog
                        let builtCfg = stamp ()
                        let cps = Pipeline.compileCfg cfg
                        let builtCps = stamp ()
                        let linear = Linearity.linearizeProgramWithOptimizationContract contract cps
                        let linearized = stamp ()
                        let low, slots =
                            LowerToLowIR.isolatedProgramTables (fun () ->
                                // Keep the full set of passes, but don't repeat the
                                // pipeline on a hot entry just because its body changed.
                                let lowered = LowerToLowIR.lowerProgramWithBudget Js.IR.LowIROptimize.SingleSweep contract linear true false
                                lowered, LowerToLowIR.getLinearityFuncTableIndices())
                        let lowered = stamp ()
                        if not (checkGeneration ()) then
                            Error "stale tier generation"
                        else
                            let hasEnvBuiltin (body: Low.Expr) =
                                let mutable found = false
                                let work = System.Collections.Generic.Stack<Low.Expr>()
                                work.Push body
                                while not found && work.Count > 0 do
                                    let node = work.Pop()
                                    match node with
                                    | Low.LetPrim(_, prim, _, _) ->
                                        match Low.primopBuiltinName prim with
                                        | Some ("baseline_env_slot_get" | "baseline_env_slot_set" | "baseline_closure_env") -> found <- true
                                        | _ -> ()
                                    | _ -> ()
                                    if not found then Low.iterExprSteps work.Push node
                                found
                            let entryLabelOpt =
                                if Map.containsKey sourceLabel slots then Some sourceLabel
                                elif slots.Count = 1 then slots |> Map.toSeq |> Seq.tryHead |> Option.map fst
                                else None
                            match entryLabelOpt with
                            | Some entryLabel ->
                                let entry = low.Functions |> List.find (fun f -> f.Name = entryLabel)
                                let flag b = if b then "true" else "false"
                                let frame = $"this={flag entry.ThisParam} env={flag entry.EnvParam} direct={flag entry.DirectCallAbi} params={entry.Params.Length} args={arity}"
                                let expected = arity + 1 + (if entry.EnvParam then 1 else 0)
                                let mutable readsEnv = false
                                if entry.EnvParam && entry.ThisParam && entry.Params.Length = expected then
                                    let env = entry.Params.[1]
                                    Low.iterRegisters (fun r -> if r = env then readsEnv <- true) entry.Body
                                if readsEnv || entry.DirectCallAbi || not entry.ThisParam || entry.Params.Length <> expected then
                                    Error (sprintf "%s: incompatible lowered closure frame (%s readsEnv=%b)" sourceLabel frame readsEnv)
                                elif low.Functions |> List.exists (fun f -> f.Name <> entryLabel && hasEnvBuiltin f.Body) then
                                    Error (sprintf "%s: env slot builtin escaped tier entry" sourceLabel)
                                else
                                    let allocSlot = Low.Lit (runtime.ContextBase heapBase + int64 ContextOffsets.AllocPtr)
                                    let functions =
                                        low.Functions |> List.map (fun f ->
                                            if f.Name = entryLabel then baselineCallableEntry allocSlot witness f
                                            elif Map.containsKey f.Name slots then wrapEscapingChildEntry allocSlot f
                                            else f)
                                    let program = { low with Functions = functions }
                                    let bytes, patches, labels =
                                        withSharedRoutines (internPageRoutine runtime jit witness.IsSome) (fun () ->
                                            compileFunctionsToBytesWithSites (Js.Asm.Backend.current ()) (runtime.GetBuiltins()) program entryLabel)
                                    if not (checkGeneration ()) then
                                        Error "stale tier generation"
                                    else
                                        let offset = Map.find entryLabel labels
                                        if witness.IsSome then
                                            let finished = stamp ()
                                            let us a b = (b - a) * 1000000L / System.Diagnostics.Stopwatch.Frequency
                                            let allocated = GC.GetAllocatedBytesForCurrentThread() - allocStart
                                            let clrUs = (System.Runtime.JitInfo.GetCompilationTime(true) - jitStart).Ticks / 10L
                                            Console.Error.WriteLine(
                                                $"[tier-compile] {sourceLabel} prepare={us start prepared}us cfg={us prepared builtCfg}us cps={us builtCfg builtCps}us"
                                                + $" linear={us builtCps linearized}us lower={us linearized lowered}us codegen={us lowered finished}us"
                                                + $" total={us start finished}us bytes={bytes.Length} clr={clrUs}us alloc={allocated}")
                                        Ok (fun () ->
                                            let addr = int64 (runtime.WriteCode jit bytes patches)
                                            if witness.IsSome then
                                                Console.Error.WriteLine($"[tier-frame] {sourceLabel} {frame} addr={addr:x} offset={offset}")
                                            runtime.RegisterBlock addr bytes.Length labels sourceLabel offset
                                            for KeyValue(lbl, ftIdx) in slots do
                                                match Map.tryFind lbl labels with
                                                | Some lblOffset -> Js.Runtime.FuncTable.patch ftIdx (addr + int64 lblOffset)
                                                | None -> ()
                                            addr + int64 offset)
                            | None -> Error (sprintf "%s: missing escaping tier entry in %d slots" sourceLabel slots.Count))

let private finalizeCpsTierEntry (allocSlot: Low.Atom) (witness: int64 option) (f: Low.FunDef) : Low.FunDef =
    let maxReg, returns = scanMaxRegAndReturns f
    let body = wrapReturnAllocPtr (maxReg + returns) allocSlot f.Body
    let witnessed =
        match witness with
        | Some address -> Low.Store(Js.IR.Types.W64, Low.Lit address, Low.Lit -1L, body)
        | None -> body
    { f with Body = witnessed }

#if !RJS_COMPILER_WORKER
let private installJsTierTransferRuntime (runtime: Runtime) (jit: JitCompiler) (heapBase: int64) : unit =
    Js.Compile.JsCpsSpeculate.installJsRootHook ()
    Js.IR.TierTransferCore.defaultHeapBaseProvider <- Some (fun () -> int64 (Js.Runtime.Heap.get().HeapBase))
    Js.IR.TierTransferCore.defaultFloatBoxer <- Some (fun bits ->
        let ctxBase = runtime.ContextBase heapBase
        let allocPtrAddr = nativeint (ctxBase + int64 ContextOffsets.AllocPtr)
        let allocEndAddr = nativeint (ctxBase + int64 ContextOffsets.AllocEnd)
        let allocPtr = System.Runtime.InteropServices.Marshal.ReadInt64 allocPtrAddr
        let allocEnd = System.Runtime.InteropServices.Marshal.ReadInt64 allocEndAddr
        if allocPtr <> 0L && allocEnd <> 0L && allocPtr + 16L <= allocEnd then
            let ptr = nativeint allocPtr
            System.Runtime.InteropServices.Marshal.WriteInt32(ptr, int32 Js.QuoteLang.TypedPtr.HeapHeader.numberHeader)
            System.Runtime.InteropServices.Marshal.WriteInt64(ptr + nativeint Js.QuoteLang.TypedPtr.Offsets.NumberBits, bits)
            System.Runtime.InteropServices.Marshal.WriteInt64(allocPtrAddr, allocPtr + 16L)
            int64 (Js.Value.Tagged.ofPointer ptr).Bits
        else
            int64 (Js.Runtime.Heap.get().AllocPermanentNumberValueBits(bits).Bits))
    Js.Compile.JsCpsSpeculate.onDeoptInvalidate <- Some (fun funcId allowReTier ->
        let callThresh, _ = Js.Compile.BaselineV4.pageTierThresholds ()
        let thresh = max 4L (int64 callThresh)
        Js.Compile.BaselineV4.invalidateTierSitesForFunc funcId allowReTier thresh)
    Js.IR.TierTransferCore.defaultResidualCompiler <- Some (fun residualFn ->
        lock Js.Compile.BaselineV4.hlCompileLock (fun () ->
            Js.IR.Backend.ensureInstalled ()
            let trace = Js.Compile.JsCpsSpeculate.traceEnabled ()
            if trace then
                eprintfn "[cps-residual] start %s" (Js.IR.Ident.toLabel residualFn.Name)
            let resProg : Js.IR.CpsConvert.CpsProgram =
                { Functions = [ residualFn ]
                  Main = Js.IR.CpsConvert.CpsHalt(Js.IR.CpsConvert.CpsConst Tag.Undefined) }
            let optProg = Js.IR.CpsOptimize.optimizeProgram resProg
            let contract = ProgramOptimizationContract.openWorld
            let linear = Linearity.linearizeProgramWithOptimizationContract contract optProg
            let low =
                LowerToLowIR.isolatedProgramTables (fun () ->
                    LowerToLowIR.lowerProgramWithBudget Js.IR.LowIROptimize.SingleSweep contract linear true false)
            let entryLabel = Js.IR.Ident.toLabel residualFn.Name
            let allocSlot = Low.Lit (runtime.ContextBase heapBase + int64 ContextOffsets.AllocPtr)
            let functions =
                low.Functions |> List.map (fun f ->
                    let maxReg, returns = scanMaxRegAndReturns f
                    { f with Body = wrapReturnAllocPtr (maxReg + returns) allocSlot f.Body })
            let program = { low with Functions = functions }
            let bytes, patches, labels =
                withSharedRoutines (internPageRoutine runtime jit false) (fun () ->
                    compileFunctionsToBytesWithSites (Js.Asm.Backend.current ()) (runtime.GetBuiltins()) program entryLabel)
            let offset = Map.find entryLabel labels
            let addr = int64 (runtime.WriteCode jit bytes patches)
            runtime.RegisterBlock addr bytes.Length labels entryLabel offset
            if trace then
                eprintfn "[cps-residual] compiled %s bytes=%d addr=0x%X" entryLabel bytes.Length (addr + int64 offset)
            addr + int64 offset))
#endif

#if !RJS_COMPILER_WORKER
/// Wave 31C CPS-native optimizing tier entry point:
///   `JsIR -> [CFG -> Dom -> SSA -> CpsEmit] -> JsCpsSpeculate -> CpsOptimize (CpsPasses)`
///   `-> Linearity -> LowerToLowIR -> finalizeCpsTierEntry -> LowCodeGen`.
/// Emits `JS_CPS_TIER_TRACE=1` before/after-spec/after-opt telemetry when enabled.
let prepareCpsTierCode
    (runtime: Runtime)
    (jit: JitCompiler)
    (heapBase: int64)
    (funcId: int)
    (arity: int)
    (witness: int64 option)
    (checkGeneration: unit -> bool)
    (produce: unit -> Result<Js.Compile.JsIrToCps.LoweredJsCps, string>)
    (lowerCallee: Js.Compile.JsIR.FuncDef -> Result<Js.IR.CpsConvert.CpsFunDef, string>)
    : Result<Js.Compile.BaselineV4.PreparedTierPublish, string> =
    lock Js.Compile.BaselineV4.hlCompileLock (fun () ->
        Js.IR.Backend.ensureInstalled ()
        if not (checkGeneration ()) then
            Error "stale tier generation"
        else
            match produce () with
            | Error reason -> Error reason
            | Ok lowered ->
                if not (checkGeneration ()) then
                    Error "stale tier generation"
                else
                    try
                        let stamp () = if witness.IsSome then System.Diagnostics.Stopwatch.GetTimestamp() else 0L
                        let jitStart = if witness.IsSome then System.Runtime.JitInfo.GetCompilationTime(true) else TimeSpan.Zero
                        let allocStart = if witness.IsSome then GC.GetAllocatedBytesForCurrentThread() else 0L
                        let start = stamp ()
                        Js.Compile.JsIRToHL.ensureTierEnvBuiltinFacts ()
                        configureJsLoweringForPageTier runtime heapBase
                        installJsTierTransferRuntime runtime jit heapBase
                        let trace = Js.Compile.JsCpsSpeculate.traceEnabled ()
                        let beforeCounts = if trace then Some (Js.Compile.JsCpsSpeculate.countCpsNodes lowered.Program) else None
                        let specProg, specStats =
                            Js.Compile.JsCpsSpeculate.speculateProgramWithAllFeedback funcId lowered.CallFeedback lowered.TypeFeedback lowered.ArrayFeedback lowered.WriteFeedback lowerCallee lowered.Program
                        let afterSpecCounts = if trace then Some (Js.Compile.JsCpsSpeculate.countCpsNodes specProg) else None
                        let optProg = Js.IR.CpsOptimize.optimizeProgram specProg
                        let afterOptCounts = if trace then Some (Js.Compile.JsCpsSpeculate.countCpsNodes optProg) else None
                        let contract = ProgramOptimizationContract.openWorld
                        let linear = Linearity.linearizeProgramWithOptimizationContract contract optProg
                        let low =
                            LowerToLowIR.isolatedProgramTables (fun () ->
                                LowerToLowIR.lowerProgramWithBudget Js.IR.LowIROptimize.SingleSweep contract linear true false)
                        if not (checkGeneration ()) then
                            Error "stale tier generation"
                        else
                            let entryLabel = Js.IR.Ident.toLabel lowered.EntryName
                            match low.Functions |> List.tryFind (fun f -> f.Name = entryLabel) with
                            | None ->
                                Error (sprintf "prepareCpsTierCode: missing entry '%s' in lowered LowIR" entryLabel)
                            | Some entry ->
                                if not entry.ThisParam || not entry.EnvParam || entry.Params.Length <> arity + 2 then
                                    Error (sprintf "prepareCpsTierCode: incompatible frame for '%s' (this=%b env=%b params=%d expected=%d)"
                                        entryLabel entry.ThisParam entry.EnvParam entry.Params.Length (arity + 2))
                                else
                                    let allocSlot = Low.Lit (runtime.ContextBase heapBase + int64 ContextOffsets.AllocPtr)
                                    let functions =
                                        low.Functions |> List.map (fun f ->
                                            if f.Name = entryLabel then finalizeCpsTierEntry allocSlot witness f
                                            else f)
                                    let program = { low with Functions = functions }
                                    let bytes, patches, labels =
                                        withSharedRoutines (internPageRoutine runtime jit witness.IsSome) (fun () ->
                                            compileFunctionsToBytesWithSites (Js.Asm.Backend.current ()) (runtime.GetBuiltins()) program entryLabel)
                                    if not (checkGeneration ()) then
                                        Error "stale tier generation"
                                    else
                                        let offset = Map.find entryLabel labels
                                        if witness.IsSome then
                                            let finished = stamp ()
                                            let us a b = (b - a) * 1000000L / System.Diagnostics.Stopwatch.Frequency
                                            let allocated = GC.GetAllocatedBytesForCurrentThread() - allocStart
                                            let clrUs = (System.Runtime.JitInfo.GetCompilationTime(true) - jitStart).Ticks / 10L
                                            let tag = if entryLabel.StartsWith("tier_call_", StringComparison.Ordinal) then $"tier_call_{funcId}$1" else entryLabel
                                            Console.Error.WriteLine(
                                                $"[tier-compile] {tag} total={us start finished}us bytes={bytes.Length} clr={clrUs}us alloc={allocated}")
                                        if trace then
                                            match beforeCounts, afterSpecCounts, afterOptCounts with
                                            | Some b, Some s, Some o ->
                                                eprintfn "[cps-tier] funcId=%d %s jsOps=%d->%d->%d ic=%d->%d->%d dyn=%d->%d->%d calls=%d->%d->%d guards=%d->%d->%d loopG=%d->%d->%d loopL=%d->%d->%d rawIf=%d->%d->%d bytes=%d spec(in=%d,p=%d,poly=%d,ps=%d,a=%d,as=%d,str=%d,n=%d,f=%d,phi=%d,skip=%d,sites=%d)"
                                                    funcId entryLabel
                                                    b.JsOps s.JsOps o.JsOps
                                                    b.IcGets s.IcGets o.IcGets
                                                    b.DynPropGets s.DynPropGets o.DynPropGets
                                                    b.JsClosureCalls s.JsClosureCalls o.JsClosureCalls
                                                    b.Guards s.Guards o.Guards
                                                    b.LoopGuards s.LoopGuards o.LoopGuards
                                                    b.LoopLoads s.LoopLoads o.LoopLoads
                                                    b.RawIfs s.RawIfs o.RawIfs
                                                    bytes.Length
                                                    specStats.InlinedCalls specStats.PropsSpecialized specStats.PolyPropsSpecialized specStats.PropStoresSpecialized specStats.ArraysSpecialized specStats.ArrayStoresSpecialized specStats.StringsSpecialized specStats.NumbersSpecialized specStats.FloatsSpecialized specStats.LoopPhisUnboxed specStats.SkippedByFeedback specStats.SitesRegistered
                                            | _ -> ()
                                        Ok (fun () ->
                                            let addr = int64 (runtime.WriteCode jit bytes patches)
                                            runtime.RegisterBlock addr bytes.Length labels entryLabel offset
                                            addr + int64 offset)
                    with ex ->
                        Error (sprintf "prepareCpsTierCode: %s" ex.Message))
#endif

#if RJS_COMPILER_WORKER
// Only remember identities between compilations. Addresses returned by a
// speculative compile are usable only once the VM sends them back installed.
let private workerKeys = ResizeArray<SharedRoutine>()
let resetWorkerRoutines () = workerKeys.Clear()

let private workerRuntime = {
    GetBuiltins = fun () -> Js.Runtime.BuiltinRegistry.backend
    ContextBase = fun heapBase -> heapBase - int64 ContextSize
    InternString = RjsSession.allocInternedStringLiteral
    AllocNumber = RjsSession.allocPermanentNumberLiteral
    TryNamedWriteSlot = fun bits -> RjsSession.tryInternedName bits |> Option.map HlIcSeed.allocNamedICSlot
    WriteCode = fun jit bytes sites -> jit.WriteCodeWithSites(bytes, sites)
    RegisterBlock = fun addr size _ sourceLabel _ ->
        Js.Runtime.FuncTable.registerCodePositions addr size sourceLabel null
}

let prepareWorker jit heapBase arity witness checkGeneration produce =
    RjsSession.configureTier ()
    let cache = pageRoutines.GetOrCreateValue jit
    let installed = RjsSession.installedWords ()
    for word in installed do
        cache.Add(workerKeys.[int word.WordKey], int64 word.WordVa)
    let result = preparePageTierCode workerRuntime jit heapBase arity witness checkGeneration produce
    if cache.Count > installed.Length then
        for KeyValue(key, addr) in cache do
            if uint64 addr >= RjsSession.codeVaCursor then
                let mutable index = workerKeys.IndexOf key
                if index < 0 then
                    index <- workerKeys.Count
                    workerKeys.Add key
                RjsSession.wordCacheOut.Add { WordKey = uint64 index; WordVa = uint64 addr }
    result
#endif
