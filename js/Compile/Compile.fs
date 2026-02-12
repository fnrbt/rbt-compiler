/// Main JS compiler using unified IR pipeline
/// JS → Expr → CPS → Linear → LowIR → x64
module Js.Compile.Compile

open System.Runtime.InteropServices
open Microsoft.FSharp.NativeInterop
open Js.Asm.Backend
open Js.Asm.BackendInterface
open Js.Asm.Jit
open Js.Lang.Parser
open Js.Runtime.Builtins
open Js.Runtime.Context
open Js.Runtime.BuiltinRegistry
open Js.Compile.JsToIR
module HL = Js.IR.HighLang
module CpsConvert = Js.IR.CpsConvert
module Linearity = Js.IR.Linearity
module LowerToLowIR = Js.IR.LowerToLowIR
module Low = Js.IR.LowIR
module Pipeline = Js.IR.Pipeline
open Js.IR.LowCodeGen
open Js.IR.Types
open Js.Asm.Encoding
open Js.Asm.X64Codec

// ============================================================================
// Builtin Registry Bridge
// ============================================================================

/// Get a BuiltinRegistry from the js BuiltinRegistry
let getBuiltinRegistry () : Js.IR.Types.BuiltinRegistry =
    { TryGetAddress = fun name ->
        if Js.Runtime.BuiltinRegistry.isBuiltin name then
            Some (Js.Runtime.BuiltinRegistry.getAddress name)
        else
            None }

// ============================================================================
// Context Buffer Accessors
// ============================================================================

/// Get heap base from context (for diagnostics)
let getHeapStateBase () = readCtx(int ContextOffsets.HeapBase)

/// Get allocation pointer from context (JIT's current allocPtr)
let getHeapStateAllocPtr () = readCtx(int ContextOffsets.AllocPtr)

/// Shape table for IC slow path (native memory, growable)
/// Each shape entry is ShapeBlockSize (512) bytes.
/// Overflow blocks for shapes with >30 properties are allocated from the same table.
let mutable private shapeCapacity = 256
let mutable private shapeTableBase =
    let size = shapeCapacity * ShapeDescriptorSize
    let p = Marshal.AllocHGlobal(size)
    for i in 0..size-1 do Marshal.WriteByte(p + nativeint i, 0uy)
    int64 p

/// Ensure shape table has capacity for at least `needed` entries
let ensureShapeCapacity (needed: int) =
    if needed > shapeCapacity then
        let oldSize = shapeCapacity * ShapeDescriptorSize
        while needed > shapeCapacity do
            shapeCapacity <- shapeCapacity * 2
        let newSize = shapeCapacity * ShapeDescriptorSize
        let newBase = Marshal.AllocHGlobal(newSize)
        for i in 0..newSize-1 do Marshal.WriteByte(newBase + nativeint i, 0uy)
        // Copy old data
        let oldBasePtr = nativeint shapeTableBase
        for i in 0..oldSize-1 do
            Marshal.WriteByte(newBase + nativeint i, Marshal.ReadByte(oldBasePtr + nativeint i))
        Marshal.FreeHGlobal(oldBasePtr)
        shapeTableBase <- int64 newBase
        // Update context pointer so JIT code picks up new base
        writeCtx(int ContextOffsets.ShapeTableBase) (nativeint shapeTableBase)

/// Cache of property name → heap string tagged value (avoids re-allocating)
/// These are allocated early on the heap and treated as permanent (never collected).
let private propNameStringCache = System.Collections.Generic.Dictionary<string, int32>()

/// Sync all registered shapes to the shape table
/// Must be called after compilation (when all shapes are known) and before JIT execution
/// Handles linked blocks for shapes with >30 properties.
let syncShapeTable () =
    let allShapes = Js.Object.Shape.registry.AllShapes()
    let heap = Js.Runtime.Heap.get()
    // First pass: count total entries needed (shapes + overflow blocks)
    let mutable totalEntries = List.length allShapes
    for shape in allShapes do
        let propCount = shape.PropertyMap |> Seq.length
        if propCount > MaxPropsPerBlock then
            // Need (propCount - 1) / MaxPropsPerBlock overflow blocks
            totalEntries <- totalEntries + (propCount - 1) / MaxPropsPerBlock
    ensureShapeCapacity totalEntries
    // Track the next free overflow entry index (starts after all shape entries)
    let mutable overflowIdx = List.length allShapes
    for shape in allShapes do
        let tableIndex = shape.Id >>> 8
        if tableIndex >= 0L then
            let propsWithHash =
                shape.PropertyMap
                |> Seq.map (fun kv ->
                    let nameHash = Js.Runtime.Builtins.hashPropertyName kv.Key
                    let nameStr =
                        match propNameStringCache.TryGetValue(kv.Key) with
                        | true, cached -> cached
                        | false, _ ->
                            let v = heap.AllocPermanentStringValue(kv.Key).Bits
                            propNameStringCache.[kv.Key] <- v
                            v
                    (nameHash, kv.Value, nameStr))
                |> Seq.toList
            let hasProto = shape.PropertyMap |> Seq.exists (fun kv -> kv.Key = "__proto__")
            let flags = if hasProto then 1 else 0
            let propCount = List.length propsWithHash
            if propCount <= MaxPropsPerBlock then
                // Single block: write all descriptors
                Js.Runtime.Builtins.writeShapeDescriptor shapeTableBase shape.Id propsWithHash flags
            else
                // Multi-block: write linked chain
                let mainAddr = nativeint (shapeTableBase + tableIndex * int64 ShapeDescriptorSize)
                // Write header on main block
                Marshal.WriteInt32(mainAddr, propCount)
                let rawSize = 8 + propCount * 4
                let objSize = (rawSize + 7) &&& ~~~7
                Marshal.WriteInt32(mainAddr + 4n, objSize)
                Marshal.WriteInt32(mainAddr + 8n, flags)
                Marshal.WriteInt32(mainAddr + 12n, 0) // ValidityCellIdx
                // Write descriptors across blocks
                let mutable curBlockAddr = mainAddr
                let mutable slotInBlock = 0
                for i in 0 .. propCount - 1 do
                    if slotInBlock >= MaxPropsPerBlock then
                        // Allocate overflow block and write link
                        let ovAddr = nativeint (shapeTableBase + int64 overflowIdx * int64 ShapeDescriptorSize)
                        overflowIdx <- overflowIdx + 1
                        // Write link descriptor in slot 30 of current block
                        let linkDescAddr = curBlockAddr + 16n + nativeint (MaxPropsPerBlock * 16)
                        Marshal.WriteInt64(linkDescAddr, int64 ovAddr)          // NameHash = next block ptr
                        Marshal.WriteInt32(linkDescAddr + 8n, 0xFFFF)           // SlotIndex = link sentinel
                        Marshal.WriteInt32(linkDescAddr + 12n, 0)               // NameStr = unused
                        // Zero overflow block header
                        Marshal.WriteInt32(ovAddr, 0)
                        Marshal.WriteInt32(ovAddr + 4n, 0)
                        Marshal.WriteInt32(ovAddr + 8n, 0)
                        Marshal.WriteInt32(ovAddr + 12n, 0)
                        curBlockAddr <- ovAddr
                        slotInBlock <- 0
                    let (nameHash, slotIndex, nameStr) = propsWithHash.[i]
                    let descAddr = curBlockAddr + 16n + nativeint (slotInBlock * 16)
                    Marshal.WriteInt64(descAddr, nameHash)
                    Marshal.WriteInt32(descAddr + 8n, slotIndex)  // SlotIndex in low 16 bits, flags=0 in upper
                    Marshal.WriteInt32(descAddr + 12n, nameStr)
                    slotInBlock <- slotInBlock + 1
    // Update ShapeTableBase and ShapeCount in context buffer
    // ShapeCount includes overflow blocks so runtime can allocate new entries after them
    writeCtx(int ContextOffsets.ShapeTableBase) (nativeint shapeTableBase)
    writeCtx(int ContextOffsets.ShapeCount) (nativeint totalEntries)

// ============================================================================
// Compiled Function
// ============================================================================

/// Compiled function signature: contextPtr -> result
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type CompiledFuncWithHeap = delegate of nativeint -> int64

/// Legacy signature for compatibility (no heap)
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type CompiledFunc = delegate of unit -> int64

// ============================================================================
// Full Compilation Pipeline
// ============================================================================

/// Reusable large-stack worker thread to avoid creating 64MB threads per compilation.
/// The thread blocks on a semaphore waiting for work, executes it, and signals completion.
let private workerWork = System.Threading.SemaphoreSlim(0, 1)
let private workerDone = System.Threading.SemaphoreSlim(0, 1)
let mutable private workerFunc: (unit -> unit) = fun () -> ()
let private workerThread =
    let t = System.Threading.Thread(
        (fun () ->
            while true do
                workerWork.Wait()
                workerFunc()
                workerDone.Release() |> ignore
        ), 64 * 1024 * 1024)
    t.IsBackground <- true
    t.Start()
    t

/// Run a function on the reusable large-stack thread
let private runWithLargeStack (f: unit -> 'T) : 'T =
    let mutable result = Unchecked.defaultof<'T>
    let mutable exn: System.Exception = null
    workerFunc <- fun () ->
        try result <- f()
        with e -> exn <- e
    workerWork.Release() |> ignore
    workerDone.Wait()
    if exn <> null then
        eprintfn "Inner stack trace: %s" exn.StackTrace
        raise exn
    result

/// Compile HL.Module through pipeline to CpsProgram
let private compileModuleToCps (prog: HL.Module) : CpsConvert.CpsProgram =
    Pipeline.compile prog

/// Accumulated timing stats for compilation phases (milliseconds)
let mutable private timeCps = 0L
let mutable private timeLinearity = 0L
let mutable private timeLower = 0L
let mutable private timeCodegen = 0L
let mutable private timeTotal = 0L
let mutable private compileCount = 0

let dumpTimingStats () =
    if compileCount > 0 then
        eprintfn "[compile-stats] %d compilations: cps=%dms linearity=%dms lower=%dms codegen=%dms total=%dms"
            compileCount timeCps timeLinearity timeLower timeCodegen timeTotal
    if Js.IR.LowCodeGen.gcCheckCount > 0 then
        eprintfn "[gc] %d allocation checks (trampoline=0x%X)" Js.IR.LowCodeGen.gcCheckCount Js.Runtime.Gc.gcEntryPointAddr

/// Accumulated lazy compilation metrics
let mutable private lazyTotalIRFunctions = 0
let mutable private lazyEagerCount = 0
let mutable private lazyDeferrableCount = 0
let mutable private lazyEagerBytes = 0
let mutable private lazyDeferredBytes = 0
let mutable private lazyDeferredModules = 0
let mutable private lazyCompilations = 0
let mutable private lastMainModuleCodeSize = 0

let dumpLazyCompileStats () =
    if lazyCompilations > 0 then
        eprintfn "[lazy-compile] %d compilation(s): %d total IR functions, %d eager, %d deferrable"
            lazyCompilations lazyTotalIRFunctions lazyEagerCount lazyDeferrableCount
        eprintfn "[lazy-compile] eager=%d bytes, deferred=%d bytes (%d mini-modules), total=%d bytes"
            lazyEagerBytes lazyDeferredBytes lazyDeferredModules (lazyEagerBytes + lazyDeferredBytes)

/// Compile HL.Expr through full pipeline to machine code
let compileIRToMachineCode (backend: IBackend) (jit: JitCompiler) (ir: HL.Expr) : nativeint =
    runWithLargeStack (fun () ->
        LowerToLowIR.heapBaseAddr <- readCtx64 (int ContextOffsets.HeapBase)
        let sw = System.Diagnostics.Stopwatch.StartNew()
        let prog: HL.Module = { Functions = []; Main = ir }
        let cpsProg = compileModuleToCps prog
        let t1 = sw.ElapsedMilliseconds
        let linearProg = Linearity.linearizeProgram cpsProg
        let t2 = sw.ElapsedMilliseconds
        let lowProg = LowerToLowIR.lowerProgram linearProg true
        let t3 = sw.ElapsedMilliseconds
        let code = compileProgramToBytes backend (getBuiltinRegistry()) lowProg true
        let t4 = sw.ElapsedMilliseconds
        compileCount <- compileCount + 1
        timeCps <- timeCps + t1; timeLinearity <- timeLinearity + (t2-t1)
        timeLower <- timeLower + (t3-t2); timeCodegen <- timeCodegen + (t4-t3)
        timeTotal <- timeTotal + t4
        jit.WriteCode(code)
    )

/// Debug flag: when true, dump LowIR for the next compilation
let mutable dumpLowIR = false

/// Compile Module (with functions) through full pipeline to machine code
let compileProgramToMachineCode (backend: IBackend) (jit: JitCompiler) (prog: HL.Module) : nativeint =
    runWithLargeStack (fun () ->
        // Set up funcTable callbacks and heap base for Linearity closure format
        LowerToLowIR.funcTableBaseAddr <- int64 (Js.Runtime.FuncTable.baseAddress())
        LowerToLowIR.funcTableRegister <- Js.Runtime.FuncTable.register
        LowerToLowIR.funcTablePatch <- Js.Runtime.FuncTable.patch
        LowerToLowIR.heapBaseAddr <- readCtx64 (int ContextOffsets.HeapBase)
        let sw = System.Diagnostics.Stopwatch.StartNew()
        let cpsProg = compileModuleToCps prog
        let t1 = sw.ElapsedMilliseconds
        eprintfn "    [compile] CPS=%dms (%d funs)" t1 (List.length cpsProg.Functions)
        let linearProg = Linearity.linearizeProgram cpsProg
        let t2 = sw.ElapsedMilliseconds
        eprintfn "    [compile] Linearity=%dms" (t2-t1)
        let lowProg = LowerToLowIR.lowerProgram linearProg true
        let t3 = sw.ElapsedMilliseconds
        eprintfn "    [compile] Lower=%dms (%d funs)" (t3-t2) (List.length lowProg.Functions)
        if dumpLowIR then
            eprintfn "[DUMP] LowIR Main:"
            let s = sprintf "%A" lowProg.Main
            eprintfn "%s" s
            for f in lowProg.Functions do
                eprintfn "[DUMP] LowIR Function '%s':" f.Name
                let s = sprintf "%A" f.Body
                eprintfn "%s" s
            dumpLowIR <- false
        eprintfn "    [compile] Starting codegen..."
        let (code, labelOffsets) = compileProgramToBytesWithLabels backend (getBuiltinRegistry()) lowProg true
        let t4 = sw.ElapsedMilliseconds
        eprintfn "    [compile] Codegen=%dms (%d bytes)" (t4-t3) code.Length
        compileCount <- compileCount + 1
        timeCps <- timeCps + t1; timeLinearity <- timeLinearity + (t2-t1)
        timeLower <- timeLower + (t3-t2); timeCodegen <- timeCodegen + (t4-t3)
        timeTotal <- timeTotal + t4
        let codeBase = jit.WriteCode(code)
        // Patch FuncTable entries with absolute function addresses
        // JsToIR closure funcTable entries
        let funcTableIndices = Js.Compile.JsToIR.getLastFuncTableIndices()
        for KeyValue(funcName, ftIdx) in funcTableIndices do
            match Map.tryFind funcName labelOffsets with
            | Some byteOffset ->
                let absAddr = int64 codeBase + int64 byteOffset
                Js.Runtime.FuncTable.patch ftIdx absAddr
            | None ->
                eprintfn "WARNING: JsToIR funcTable entry '%s' (idx=%d) not found in labels!" funcName ftIdx
                eprintfn "  Available labels: %A" (labelOffsets |> Map.toList |> List.map fst)
        // Linearity continuation funcTable entries
        let linearityFtIndices = LowerToLowIR.getLinearityFuncTableIndices()
        let mutable patchCount = 0
        let mutable missCount = 0
        for KeyValue(funcName, ftIdx) in linearityFtIndices do
            match Map.tryFind funcName labelOffsets with
            | Some byteOffset ->
                let absAddr = int64 codeBase + int64 byteOffset
                Js.Runtime.FuncTable.patch ftIdx absAddr
                patchCount <- patchCount + 1
            | None ->
                eprintfn "WARNING: Linearity funcTable entry '%s' (idx=%d) not found in labels" funcName ftIdx
                missCount <- missCount + 1
        if missCount > 0 then
            eprintfn "  Linearity funcTable: %d patched, %d missing (of %d)" patchCount missCount linearityFtIndices.Count
        codeBase
    )

// ============================================================================
// Separate Compilation for Escaping Functions
// ============================================================================

/// All HL.FunDef definitions indexed by name (for DFS dependency collection)
let private allFunDefs = System.Collections.Generic.Dictionary<string, HL.FunDef>()

/// Maps function name -> FuncTable index (for escaping functions)
let private funcNameToFtIdx = System.Collections.Generic.Dictionary<string, int>()

/// Reverse mapping: FuncTable index -> function name (for lazy compilation callback)
let private ftIdxToName = System.Collections.Generic.Dictionary<int, string>()

/// Tracks which functions have already been compiled via compileMiniModule
let private compiledFunctions = System.Collections.Generic.HashSet<string>()

// ============================================================================
// Lazy Compilation Infrastructure
// ============================================================================

/// Delegate type for the lazy compile callback from JIT stubs
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type LazyCompileDelegate = delegate of int32 -> unit

/// JIT reference for lazy compilation callback
let mutable private lazyJit: JitCompiler option = None

/// Native int64 counter of lazily compiled functions (read by __compiledCount builtin)
let mutable private lazyCompileCounterAddr: nativeint = 0n

/// Prevent GC from collecting the delegate
let mutable private lazyCallbackDelegate: LazyCompileDelegate = null

/// Whether lazy trampoline has been initialized
let mutable private lazyTrampolineInitialized = false

/// Walk an HL.Expr, collecting all functions reachable via HL.Call/HL.JsCall
let private walkCallDeps (visited: System.Collections.Generic.HashSet<string>) (expr: HL.Expr) =
    let rec collect name =
        if visited.Add(name) then
            match allFunDefs.TryGetValue(name) with
            | true, def -> walkExpr def.Body
            | _ -> ()
    and walkExpr (expr: HL.Expr) =
        match expr with
        | HL.Call(n, args) ->
            collect n; args |> List.iter walkExpr
        | HL.JsCall(n, thisArg, args) ->
            collect n; walkExpr thisArg; args |> List.iter walkExpr
        | HL.Seq(a, b) -> walkExpr a; walkExpr b
        | HL.If(c, t, e) -> walkExpr c; walkExpr t; walkExpr e
        | HL.Set(_, e) -> walkExpr e
        | HL.Let(_, v, b) -> walkExpr v; walkExpr b
        | HL.LetRec(bindings, body) ->
            bindings |> List.iter (fun (_, _, e) -> walkExpr e)
            walkExpr body
        | HL.Lambda(_, b) -> walkExpr b
        | HL.Op(_, args) | HL.Builtin(_, args) | HL.Intrinsic(_, args)
        | HL.JsOp(_, args) -> args |> List.iter walkExpr
        | HL.Return(vals) | HL.Break(_, vals) -> vals |> List.iter walkExpr
        | HL.Block(b) | HL.Loop(b) -> walkExpr b
        | HL.JsPropGet(o, _) -> walkExpr o
        | HL.JsPropSet(o, _, v) -> walkExpr o; walkExpr v
        | HL.JsPropGetDyn(o, k) -> walkExpr o; walkExpr k
        | HL.JsPropSetDyn(o, k, v) -> walkExpr o; walkExpr k; walkExpr v
        | HL.JsArrayGet(a, i) -> walkExpr a; walkExpr i
        | HL.JsArraySet(a, i, v) -> walkExpr a; walkExpr i; walkExpr v
        | HL.JsNewArray(elems) -> elems |> List.iter walkExpr
        | HL.JsNewObject(props) -> props |> List.iter (fun (_, e) -> walkExpr e)
        | HL.CallIndirect(addr, args) -> walkExpr addr; args |> List.iter walkExpr
        | HL.JsCallIndirect(addr, thisArg, args) ->
            walkExpr addr; walkExpr thisArg; args |> List.iter walkExpr
        | HL.Throw(_, payload) -> payload |> List.iter walkExpr
        | HL.Try(body, catches, catchAll) ->
            walkExpr body
            catches |> List.iter (fun (_, _, e) -> walkExpr e)
            catchAll |> Option.iter walkExpr
        | HL.Load(_, e) -> walkExpr e
        | HL.Store(_, a, b) -> walkExpr a; walkExpr b
        | HL.ICGet(o, _, _) -> walkExpr o
        | HL.Await(e, _) -> walkExpr e
        | HL.Yield(e, _) -> walkExpr e
        | HL.Lit _ | HL.Var _ | HL.Continue _ | HL.This
        | HL.JsArgCount | HL.JsArgsBase | HL.FuncAddr _ | HL.Rethrow _ -> ()
    walkExpr expr

/// DFS-collect a function and all its HL.Call/HL.JsCall dependencies
let private collectDeps (startName: string) : HL.FunDef list =
    let visited = System.Collections.Generic.HashSet<string>()
    visited.Add(startName) |> ignore
    match allFunDefs.TryGetValue(startName) with
    | true, def -> walkCallDeps visited def.Body
    | _ -> ()
    visited
    |> Seq.choose (fun name -> match allFunDefs.TryGetValue(name) with true, def -> Some def | _ -> None)
    |> Seq.toList

/// Find all functions reachable from Main via direct calls (JsCall/Call)
let private findEagerFunctions (mainBody: HL.Expr) : Set<string> =
    let visited = System.Collections.Generic.HashSet<string>()
    walkCallDeps visited mainBody
    Set.ofSeq visited

/// Compile a mini-module (subset of functions) through the full pipeline
let private compileMiniModule (jit: JitCompiler) (prog: HL.Module) =
    runWithLargeStack (fun () ->
        LowerToLowIR.funcTableBaseAddr <- int64 (Js.Runtime.FuncTable.baseAddress())
        LowerToLowIR.funcTableRegister <- Js.Runtime.FuncTable.register
        LowerToLowIR.funcTablePatch <- Js.Runtime.FuncTable.patch
        LowerToLowIR.heapBaseAddr <- readCtx64 (int ContextOffsets.HeapBase)
        let backend = X64Backend() :> IBackend
        let cpsProg = compileModuleToCps prog
        let linearProg = Linearity.linearizeProgram cpsProg
        let lowProg = LowerToLowIR.lowerProgram linearProg true
        let (code, labelOffsets) = compileProgramToBytesWithLabels backend (getBuiltinRegistry()) lowProg true
        let codeBase = jit.WriteCode(code)
        let linearityFtIndices = LowerToLowIR.getLinearityFuncTableIndices()
        for KeyValue(funcName, ftIdx) in linearityFtIndices do
            match Map.tryFind funcName labelOffsets with
            | Some byteOffset ->
                Js.Runtime.FuncTable.patch ftIdx (int64 codeBase + int64 byteOffset)
            | None -> ()
        (codeBase, labelOffsets, code.Length)
    )

/// Lazy compilation callback — called from JIT stub when a deferred function is first invoked
let mutable private lazyCallCount = 0
let private compileLazyFunction (ftIdx: int32) =
    lazyCallCount <- lazyCallCount + 1
    eprintfn "[lazy] callback #%d enter FT#%d" lazyCallCount ftIdx
    try
        let idx = int ftIdx
        // On first callback, compile ALL deferred functions at once (avoids repeated JIT→managed transitions)
        let toCompile =
            if lazyCallCount = 1 then
                // Compile everything that hasn't been compiled yet
                ftIdxToName
                |> Seq.filter (fun kv -> not (compiledFunctions.Contains(kv.Value)))
                |> Seq.map (fun kv -> (kv.Key, kv.Value))
                |> Seq.toList
            else
                match ftIdxToName.TryGetValue(idx) with
                | true, name when not (compiledFunctions.Contains(name)) -> [(idx, name)]
                | _ -> []
        match lazyJit with
        | None -> eprintfn "[lazy] ERROR: no JIT available"
        | Some jit ->
            for (fIdx, name) in toCompile do
                if not (compiledFunctions.Contains(name)) then
                    let funDefs = collectDeps name
                    let miniModule : HL.Module = { Functions = funDefs; Main = HL.Return [HL.Const 0L] }
                    let (codeBase, labelOffsets, codeSize) = compileMiniModule jit miniModule
                    for def in funDefs do
                        compiledFunctions.Add(def.Name) |> ignore
                        match funcNameToFtIdx.TryGetValue(def.Name) with
                        | true, fI ->
                            match Map.tryFind def.Name labelOffsets with
                            | Some byteOffset ->
                                Js.Runtime.FuncTable.patch fI (int64 codeBase + int64 byteOffset)
                            | None -> ()
                        | _ -> ()
                    if lazyCompileCounterAddr <> 0n then
                        let cur = Marshal.ReadInt64(lazyCompileCounterAddr)
                        Marshal.WriteInt64(lazyCompileCounterAddr, cur + 1L)
                    eprintfn "[lazy] compiled %s (FT#%d) + %d deps, %d bytes" name fIdx (List.length funDefs - 1) codeSize
            eprintfn "[lazy] batch compiled %d functions" (List.length toCompile)
    with ex ->
        eprintfn "[lazy] EXCEPTION in callback: %s\n%s" ex.Message ex.StackTrace

/// Assemble per-function lazy stubs + shared trampoline body
/// Each deferrable function gets a 10-byte stub: mov edi, <ftIdx>; jmp shared_body
/// The shared body calls the .NET callback to compile-on-demand, then tail-calls the real code.
let private compileLazyStubs (jit: JitCompiler) (deferrableIndices: (string * int) list) =
    let buf = CodeBuffer()

    // --- Emit per-function stubs first ---
    // Each stub is exactly 10 bytes: mov edi, imm32 (5B) + jmp rel32 (5B)
    let stubCount = List.length deferrableIndices

    let stubPositions = System.Collections.Generic.Dictionary<int, int>()  // ftIdx -> stub offset

    for (_, ftIdx) in deferrableIndices do
        let stubPos = buf.Position
        stubPositions.[ftIdx] <- stubPos
        // mov edi, <ftIdx> — 5 bytes (B8+7=BF for EDI, + imm32)
        buf.Emit([| 0xBFuy |])
        buf.Emit(System.BitConverter.GetBytes(int32 ftIdx))
        // jmp rel32 — placeholder, patched after shared body is emitted
        buf.Emit(X64.jmpRel32 0)

    // --- Emit shared trampoline body ---
    let sharedBodyPos = buf.Position

    // Patch all stubs to jump to shared body
    for (_, ftIdx) in deferrableIndices do
        let stubJmpPos = stubPositions.[ftIdx] + 5  // offset of the jmp instruction
        let rel = sharedBodyPos - (stubJmpPos + 5)  // rel32 from end of jmp
        buf.PatchInt32(stubJmpPos + 1, int32 rel)

    // Shared body:
    // push rbx; push r15       — save callee-saved
    buf.Emit(X64.push Reg.RBX)
    buf.Emit(X64.push Reg.R15)
    // mov rbx, rsp             — save stack pointer
    buf.Emit(X64.movRegReg Reg.RBX Reg.RSP)
    // mov r15d, edi            — save FT index (callee-saved, 32-bit mov zero-extends)
    // Encoding: MOV r32, r32 (no REX.W, but needs REX.B for R15)
    buf.Emit([| 0x41uy; 0x89uy; modrm 0b11 (Reg.low3 Reg.RDI) (Reg.low3 Reg.R15) |])
    // sub rsp, 8               — align stack to 16 bytes (pushed 2 regs = 16, need +8 for alignment before call)
    buf.Emit(X64.subImm32 Reg.RSP 8)
    // movabs rax, <callback_addr>
    let callbackPtr = Marshal.GetFunctionPointerForDelegate(lazyCallbackDelegate)
    buf.Emit(X64.movImm64 Reg.RAX (uint64 callbackPtr))
    // call rax                 — compileLazyFunction(ftIdx in edi)
    buf.Emit(X64.callReg Reg.RAX)
    // mov rsp, rbx             — restore stack
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBX)
    // Extract ftIdx from R15 BEFORE restoring it
    // mov eax, r15d            — FT index (must read before pop r15 clobbers it)
    buf.Emit([| 0x44uy; 0x89uy; modrm 0b11 (Reg.low3 Reg.R15) (Reg.low3 Reg.RAX) |])
    // pop r15; pop rbx         — restore callee-saved
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.RBX)
    // shl rax, 3               — byte offset (idx * 8)
    buf.Emit(X64.shlImm Reg.RAX 3)
    // movabs rcx, <funcTableBase>
    let funcTableBase = uint64 (Js.Runtime.FuncTable.baseAddress())
    buf.Emit(X64.movImm64 Reg.RCX funcTableBase)
    // add rax, rcx             — entry address
    buf.Emit(X64.addRegReg Reg.RAX Reg.RCX)
    // mov rax, [rax]           — load real code address
    buf.Emit(movRegMem Reg.RAX Reg.RAX)
    // jmp rax                  — tail call to real function
    buf.Emit(jmpReg Reg.RAX)

    let code = buf.ToArray()
    let codeBase = jit.WriteCode(code)

    // Patch FuncTable entries with stub addresses
    for (_, ftIdx) in deferrableIndices do
        let stubOffset = stubPositions.[ftIdx]
        let stubAddr = int64 codeBase + int64 stubOffset
        Js.Runtime.FuncTable.patch ftIdx stubAddr

    eprintfn "[lazy] installed %d stubs + shared trampoline (%d bytes total) at base 0x%X" stubCount code.Length codeBase
    for (name, ftIdx) in deferrableIndices do
        let stubOffset = stubPositions.[ftIdx]
        let stubAddr = int64 codeBase + int64 stubOffset
        let ftEntry = Js.Runtime.FuncTable.lookup ftIdx
        eprintfn "[lazy]   FT#%d (%s): stub=0x%X, FT entry=0x%X, match=%b" ftIdx name stubAddr ftEntry (stubAddr = ftEntry)
    codeBase

/// Initialize lazy compilation infrastructure
/// Creates the callback delegate, allocates native counter, builds __compiledCount builtin
let initLazyCompilation (jit: JitCompiler) =
    if lazyTrampolineInitialized then () else
    lazyTrampolineInitialized <- true

    // Allocate native int64 counter for compiled count
    lazyCompileCounterAddr <- Marshal.AllocHGlobal(8)
    Marshal.WriteInt64(lazyCompileCounterAddr, 0L)

    // Create the callback delegate (prevent GC collection)
    lazyCallbackDelegate <- LazyCompileDelegate(compileLazyFunction)

    // Build __compiledCount builtin: hand-assembled 0-param function
    // Returns the counter value as SMI: (value << 3) | 1
    let buf = CodeBuffer()
    // movabs rax, <counterAddr>   — 10 bytes
    buf.Emit(X64.movImm64 Reg.RAX (uint64 lazyCompileCounterAddr))
    // mov rax, [rax]              — load counter value
    buf.Emit(movRegMem Reg.RAX Reg.RAX)
    // shl rax, 3                  — SMI shift
    buf.Emit(X64.shlImm Reg.RAX 3)
    // or rax, 1                   — SMI tag
    buf.Emit(X64.orImm32 Reg.RAX 1)
    // ret
    buf.Emit(X64.ret ())
    let code = buf.ToArray()
    let addr = jit.WriteCode(code)
    let funcAddr = int64 addr
    Js.Runtime.BuiltinRegistry.registerByAddress "lazy_compiled_count" funcAddr 0
    eprintfn "[lazy] initialized: counter at 0x%X, __compiledCount builtin at 0x%X (%d bytes)"
        lazyCompileCounterAddr funcAddr code.Length

/// Compile Main + direct-call-reachable functions eagerly (deferred functions compiled separately)
let private compileMainOnlyModule (backend: IBackend) (jit: JitCompiler) (prog: HL.Module) : nativeint =
    runWithLargeStack (fun () ->
        LowerToLowIR.funcTableBaseAddr <- int64 (Js.Runtime.FuncTable.baseAddress())
        LowerToLowIR.funcTableRegister <- Js.Runtime.FuncTable.register
        LowerToLowIR.funcTablePatch <- Js.Runtime.FuncTable.patch
        LowerToLowIR.heapBaseAddr <- readCtx64 (int ContextOffsets.HeapBase)
        let sw = System.Diagnostics.Stopwatch.StartNew()
        let cpsProg = compileModuleToCps prog
        let t1 = sw.ElapsedMilliseconds
        let linearProg = Linearity.linearizeProgram cpsProg
        let t2 = sw.ElapsedMilliseconds
        let lowProg = LowerToLowIR.lowerProgram linearProg true
        let t3 = sw.ElapsedMilliseconds
        let (code, labelOffsets) = compileProgramToBytesWithLabels backend (getBuiltinRegistry()) lowProg true
        let t4 = sw.ElapsedMilliseconds
        compileCount <- compileCount + 1
        timeCps <- timeCps + t1; timeLinearity <- timeLinearity + (t2-t1)
        timeLower <- timeLower + (t3-t2); timeCodegen <- timeCodegen + (t4-t3)
        timeTotal <- timeTotal + t4
        lastMainModuleCodeSize <- code.Length
        let codeBase = jit.WriteCode(code)
        // Patch Linearity funcTable entries (escaping function entries handled separately)
        let linearityFtIndices = LowerToLowIR.getLinearityFuncTableIndices()
        for KeyValue(funcName, ftIdx) in linearityFtIndices do
            match Map.tryFind funcName labelOffsets with
            | Some byteOffset ->
                Js.Runtime.FuncTable.patch ftIdx (int64 codeBase + int64 byteOffset)
            | None -> ()
        codeBase
    )

/// Compile JS source to executable function (with heap state)
let compileWithHeap (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    let backend = X64Backend() :> IBackend

    // Parse JS → Js.Lang.Ast.Program (which is Stmt list)
    let ast = parse source

    // JS AST → Expr
    let ir = compileProgram ast

    // Expr → machine code
    let addr = compileIRToMachineCode backend jit ir

    // Create callable delegate
    Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(addr)

/// Compile JS source to executable function (legacy, no heap support)
let compile (jit: JitCompiler) (source: string) : CompiledFunc =
    let backend = X64Backend() :> IBackend
    let ast = parse source
    let ir = compileProgram ast
    let addr = compileIRToMachineCode backend jit ir
    Marshal.GetDelegateForFunctionPointer<CompiledFunc>(addr)

/// Compile JS source with functions to executable (separate compilation for escaping functions)
let compileWithFunctions (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    let backend = X64Backend() :> IBackend
    let ast = parse source
    let prog = compileProgramToIR ast
    syncShapeTable()

    // Store all FunDefs for DFS dependency collection
    allFunDefs.Clear()
    funcNameToFtIdx.Clear()
    ftIdxToName.Clear()
    compiledFunctions.Clear()
    for f in prog.Functions do allFunDefs.[f.Name] <- f

    let ftIndices = Js.Compile.JsToIR.getLastFuncTableIndices()
    for KeyValue(name, idx) in ftIndices do
        funcNameToFtIdx.[name] <- idx
        ftIdxToName.[idx] <- name

    // Find functions reachable from Main via direct calls (JsCall/Call).
    // These MUST be in the main compilation unit (CallLabel resolution).
    let eagerNames = findEagerFunctions prog.Main
    let escapingNames = ftIndices |> Seq.map (fun kv -> kv.Key) |> Set.ofSeq

    // Deferrable = has FuncTable entry AND not reachable via direct calls from Main
    let deferrableNames = Set.difference escapingNames eagerNames
    let eagerFunDefs = prog.Functions |> List.filter (fun f -> not (deferrableNames.Contains f.Name))

    let totalFunctions = List.length prog.Functions
    let eagerCount = List.length eagerFunDefs
    let deferrableCount = Set.count deferrableNames

    if deferrableCount > 0 then
        eprintfn "[lazy-compile] IR functions: %d total, %d eager, %d deferrable" totalFunctions eagerCount deferrableCount

    lazyCompilations <- lazyCompilations + 1
    lazyTotalIRFunctions <- lazyTotalIRFunctions + totalFunctions
    lazyEagerCount <- lazyEagerCount + eagerCount
    lazyDeferrableCount <- lazyDeferrableCount + deferrableCount

    if deferrableNames.IsEmpty || System.Environment.GetEnvironmentVariable("JS_NO_LAZY") <> null then
        // Nothing to defer (or lazy disabled) — compile everything in one unit
        let addr = compileProgramToMachineCode backend jit prog
        Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(addr)
    else

    // Pre-seed Linearity FuncTable indices with JsToIR indices so that
    // MakeClosure in the main module uses the same FuncTable entries that
    // get patched with lazy stubs (avoids duplicate/unpatched entries).
    LowerToLowIR.preseedIndices <- ftIndices |> Seq.map (fun kv -> (kv.Key, kv.Value)) |> Seq.toList

    // Compile Main + all direct-call-reachable functions
    let mainModule : HL.Module = { Functions = eagerFunDefs; Main = prog.Main }
    let addr = compileMainOnlyModule backend jit mainModule
    let eagerBytes = lastMainModuleCodeSize
    lazyEagerBytes <- lazyEagerBytes + eagerBytes
    eprintfn "[lazy-compile] eager module: %d functions, %d bytes" eagerCount eagerBytes

    // Compile deferred functions as a single batch mini-module
    // This avoids the trampoline callback bug while still benefiting from the
    // eager/deferred split (main module compiles fast, deferred compiled separately)
    let deferrableFunDefs =
        deferrableNames
        |> Seq.collect (fun name -> collectDeps name)
        |> Seq.distinctBy (fun f -> f.Name)
        |> Seq.filter (fun f -> not (compiledFunctions.Contains f.Name))
        |> Seq.toList
    if not (List.isEmpty deferrableFunDefs) then
        let batchModule : HL.Module = { Functions = deferrableFunDefs; Main = HL.Return [HL.Const 0L] }
        let (codeBase, labelOffsets, codeSize) = compileMiniModule jit batchModule
        for def in deferrableFunDefs do
            compiledFunctions.Add(def.Name) |> ignore
            match funcNameToFtIdx.TryGetValue(def.Name) with
            | true, fIdx ->
                match Map.tryFind def.Name labelOffsets with
                | Some byteOffset ->
                    Js.Runtime.FuncTable.patch fIdx (int64 codeBase + int64 byteOffset)
                | None -> ()
            | _ -> ()
        lazyDeferredBytes <- lazyDeferredBytes + codeSize
        lazyDeferredModules <- lazyDeferredModules + 1
        if lazyCompileCounterAddr <> 0n then
            Marshal.WriteInt64(lazyCompileCounterAddr, int64 (List.length deferrableFunDefs))
        eprintfn "[lazy-compile] deferred batch: %d functions, %d bytes" (List.length deferrableFunDefs) codeSize

    Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(addr)

/// Compile prelude source: parse → rewrite $builtins → compile
/// Suppresses globalThis var assignments so the F# Shape.registry stays in sync.
let compilePrelude (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    let backend = X64Backend() :> IBackend
    let ast = parse source
    let ast = Js.Lang.Ast.rewriteBuiltins ast
    Js.Compile.JsToIR.suppressGlobalVarAssign <- true
    let prog = compileProgramToIR ast
    Js.Compile.JsToIR.suppressGlobalVarAssign <- false
    syncShapeTable()
    let addr = compileProgramToMachineCode backend jit prog
    Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(addr)

/// Compile JS source (convenience wrapper)
let compileSource (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    compileWithFunctions jit source

/// Compile user code with functions (legacy name, alias for compileWithFunctions)
let compileUserWithFunctions (jit: JitCompiler) (source: string) : CompiledFuncWithHeap =
    compileWithFunctions jit source

/// Compile an ES module file (with import/export) through the module graph
let compileModuleFile (jit: JitCompiler) (entryPath: string) : CompiledFuncWithHeap =
    let backend = X64Backend() :> IBackend
    let modules = Js.Compile.ModuleLoader.resolveModules entryPath
    let prog = Js.Compile.JsToIR.compileModuleGraph modules
    syncShapeTable()
    let addr = compileProgramToMachineCode backend jit prog
    Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(addr)

// ============================================================================
// IC Slow Path Compilation
// ============================================================================

/// Compile the IC slow path intrinsic to native code
/// Must be called before compiling any code that uses ICs
/// The slow path scans shape descriptors to find property by hash
let compileICSlowPath (jit: JitCompiler) (ctxAddr: int64) : int64 =
    let backend = X64Backend() :> IBackend

    // Create the IC slow path intrinsic with baked context address
    let intrinsic = createICSlowPathBuiltin ctxAddr

    // The intrinsic body is Expr - wrap in a function and compile
    // Slow path signature: (obj, propHash, icDataAddr) -> value
    // Create a function definition
    let funDef : HL.FunDef = {
        Name = "ic_slow_get"
        Params = intrinsic.Parameters
        ResultCount = 1
        Body = intrinsic.Body
    }

    // Compile through pipeline: HL → CPS → Linearity → LowIR
    // We create a minimal module with just this function to get LowIR FunDef
    let prog : HL.Module = {
        Functions = [funDef]
        Main = HL.Return [HL.Const 0L]
    }
    let cpsProg = Pipeline.compile prog
    let linearProg = Linearity.linearizeProgram cpsProg
    let lowProg = LowerToLowIR.lowerProgram linearProg false

    // Get the function definition from lowProg and compile it standalone
    match lowProg.Functions with
    | [lowFunc] ->
        let code = compileFunctionToBytes backend (getBuiltinRegistry()) lowFunc
        let addr = jit.WriteCode(code)
        let funcAddr = int64 addr

        // Register the slow path address
        Js.IR.LowCodeGen.setICSlowPath funcAddr

        printfn "IC slow path compiled at 0x%X (standalone function)" funcAddr
        funcAddr
    | _ ->
        failwith "Expected exactly one function in IC slow path program"

/// Compile the obj_set_prop intrinsic (runtime property setting by string name)
let compileObjSetProp (jit: JitCompiler) (ctxAddr: int64) : int64 =
    let backend = X64Backend() :> IBackend
    let intrinsic = createObjSetPropBuiltin ctxAddr
    let funDef : HL.FunDef = {
        Name = "obj_set_prop"
        Params = intrinsic.Parameters
        ResultCount = 1
        Body = intrinsic.Body
    }
    let prog : HL.Module = {
        Functions = [funDef]
        Main = HL.Return [HL.Const 0L]
    }
    let cpsProg = Pipeline.compile prog
    let linearProg = Linearity.linearizeProgram cpsProg
    let lowProg = LowerToLowIR.lowerProgram linearProg false
    match lowProg.Functions with
    | [lowFunc] ->
        let code = compileFunctionToBytes backend (getBuiltinRegistry()) lowFunc
        let addr = jit.WriteCode(code)
        let funcAddr = int64 addr
        // Register as a builtin so HL.Builtin("obj_set_prop", ...) can call it
        Js.Runtime.BuiltinRegistry.registerByAddress "obj_set_prop" funcAddr 3
        printfn "obj_set_prop compiled at 0x%X" funcAddr
        funcAddr
    | _ ->
        failwith "Expected exactly one function in obj_set_prop program"

/// Test LetRec pipeline: compile HL modules with LetRec and check for errors
let testLetRecPipeline () =
    let mutable passed = 0
    let mutable failed = 0
    let testCase (name: string) (prog: HL.Module) =
        try
            let cpsProg = Pipeline.compile prog
            let linearProg = Linearity.linearizeProgram cpsProg
            let _lowProg = LowerToLowIR.lowerProgram linearProg false
            passed <- passed + 1
        with ex ->
            eprintfn "  [letrec-test] %s: FAILED: %s" name ex.Message
            failed <- failed + 1

    // Test 1: Simple recursive factorial
    let factBody =
        HL.If(
            HL.Op(ICmp(W64, Eq), [HL.Var "n"; HL.Lit(HL.LInt 0L)]),
            HL.Lit(HL.LInt 1L),
            HL.Op(IMul W64, [HL.Var "n"; HL.Call("fact", [HL.Op(ISub W64, [HL.Var "n"; HL.Lit(HL.LInt 1L)])])])
        )
    testCase "simple-fact" {
        Functions = [{ Name = "test1"; Params = ["x"]; ResultCount = 1
                       Body = HL.LetRec([("fact", ["n"], factBody)], HL.Call("fact", [HL.Var "x"])) }]
        Main = HL.Return [HL.Const 0L] }

    // Test 2: Two mutually recursive functions (isEven/isOdd)
    let isEvenBody = HL.If(HL.Op(ICmp(W64, Eq), [HL.Var "n"; HL.Lit(HL.LInt 0L)]), HL.Lit(HL.LInt 1L),
                           HL.Call("isOdd", [HL.Op(ISub W64, [HL.Var "n"; HL.Lit(HL.LInt 1L)])]))
    let isOddBody = HL.If(HL.Op(ICmp(W64, Eq), [HL.Var "n"; HL.Lit(HL.LInt 0L)]), HL.Lit(HL.LInt 0L),
                          HL.Call("isEven", [HL.Op(ISub W64, [HL.Var "n"; HL.Lit(HL.LInt 1L)])]))
    testCase "mutual-rec" {
        Functions = [{ Name = "test2"; Params = ["x"]; ResultCount = 1
                       Body = HL.LetRec([("isEven", ["n"], isEvenBody); ("isOdd", ["n"], isOddBody)],
                                        HL.Call("isEven", [HL.Var "x"])) }]
        Main = HL.Return [HL.Const 0L] }

    // Test 3: Recursive function with while loop in body
    let sumBody =
        HL.Let(["acc"], HL.Lit(HL.LInt 0L),
            HL.Let(["i"], HL.Lit(HL.LInt 0L),
                HL.Seq(HL.Loop(HL.If(
                    HL.Op(ICmp(W64, Lt), [HL.Var "i"; HL.Var "n"]),
                    HL.Seq(HL.Set("acc", HL.Op(IAdd W64, [HL.Var "acc"; HL.Var "i"])),
                           HL.Seq(HL.Set("i", HL.Op(IAdd W64, [HL.Var "i"; HL.Lit(HL.LInt 1L)])), HL.Continue 0)),
                    HL.Break(0, []))), HL.Var "acc")))
    testCase "rec-with-loop" {
        Functions = [{ Name = "test3"; Params = ["x"]; ResultCount = 1
                       Body = HL.LetRec([("sum", ["n"], sumBody)], HL.Call("sum", [HL.Var "x"])) }]
        Main = HL.Return [HL.Const 0L] }

    // Test 4: Multiple calls to same letrec function (multiple call sites)
    testCase "multi-callsite" {
        Functions = [{ Name = "test4"; Params = ["x"]; ResultCount = 1
                       Body = HL.LetRec([("fact", ["n"], factBody)],
                                        HL.Op(IAdd W64, [HL.Call("fact", [HL.Var "x"]);
                                                         HL.Call("fact", [HL.Op(IAdd W64, [HL.Var "x"; HL.Lit(HL.LInt 1L)])])])) }]
        Main = HL.Return [HL.Const 0L] }

    // Test 5: Complex mutual recursion with loops + cross-calls (mimics JSON stringify)
    let writeValBody =
        HL.If(HL.Op(ICmp(W64, Eq), [HL.Var "v"; HL.Lit(HL.LInt 0L)]), HL.Lit(HL.LInt 1L),
            HL.If(HL.Op(ICmp(W64, Eq), [HL.Var "v"; HL.Lit(HL.LInt 1L)]), HL.Lit(HL.LInt 2L),
                HL.Call("writeArr", [HL.Var "v"])))
    let writeArrBody =
        HL.Let(["i"], HL.Lit(HL.LInt 0L),
            HL.Seq(HL.Loop(HL.If(
                HL.Op(ICmp(W64, Lt), [HL.Var "i"; HL.Var "arr"]),
                HL.Seq(HL.Call("writeVal", [HL.Var "i"]),
                       HL.Seq(HL.Set("i", HL.Op(IAdd W64, [HL.Var "i"; HL.Lit(HL.LInt 1L)])), HL.Continue 0)),
                HL.Break(0, []))), HL.Var "arr"))
    testCase "complex-mutual" {
        Functions = [{ Name = "test5"; Params = ["x"]; ResultCount = 1
                       Body = HL.LetRec([("writeVal", ["v"], writeValBody); ("writeArr", ["arr"], writeArrBody)],
                                        HL.Call("writeVal", [HL.Var "x"])) }]
        Main = HL.Return [HL.Const 0L] }

    // Test 6: 4 mutually recursive functions
    let mkBody next retVal =
        HL.If(HL.Op(ICmp(W64, Eq), [HL.Var "n"; HL.Lit(HL.LInt 0L)]), HL.Lit(HL.LInt retVal),
              HL.Call(next, [HL.Op(ISub W64, [HL.Var "n"; HL.Lit(HL.LInt 1L)])]))
    testCase "4-way-mutual" {
        Functions = [{ Name = "test6"; Params = ["x"]; ResultCount = 1
                       Body = HL.LetRec([("fA", ["n"], mkBody "fB" 0L); ("fB", ["n"], mkBody "fC" 1L);
                                         ("fC", ["n"], mkBody "fD" 2L); ("fD", ["n"], mkBody "fA" 3L)],
                                        HL.Call("fA", [HL.Var "x"])) }]
        Main = HL.Return [HL.Const 0L] }

    printfn "  [letrec-test] %d/%d passed" passed (passed + failed)

/// Helper: compile a Builtins.Builtin to native code and register it
let private compileSingleBuiltin (jit: JitCompiler) (builtin: Js.Runtime.Builtins.Builtin) (paramCount: int) : int64 =
    let backend = X64Backend() :> IBackend
    let funDef : HL.FunDef = {
        Name = builtin.Name
        Params = builtin.Parameters
        ResultCount = 1
        Body = builtin.Body
    }
    let prog : HL.Module = {
        Functions = [funDef]
        Main = HL.Return [HL.Const 0L]
    }
    let cpsProg = Pipeline.compile prog
    let linearProg = Linearity.linearizeProgram cpsProg
    let lowProg = LowerToLowIR.lowerProgram linearProg false
    match lowProg.Functions with
    | [lowFunc] ->
        let code = compileFunctionToBytes backend (getBuiltinRegistry()) lowFunc
        let addr = jit.WriteCode(code)
        let funcAddr = int64 addr
        Js.Runtime.BuiltinRegistry.registerByAddress builtin.Name funcAddr paramCount
        funcAddr
    | _ ->
        failwithf "Expected exactly one function compiling %s" builtin.Name

/// Helper: compile multiple builtins as a single module (enables cross-calling via HL.Call)
/// Builtins can call each other by emitting HL.Builtin("name", args) which gets
/// rewritten to HL.Call("name", args) for builtins in the same batch.
let private compileBatchBuiltins (jit: JitCompiler) (builtins: (Js.Runtime.Builtins.Builtin * int) list) =
    let backend = X64Backend() :> IBackend
    let nameSet = builtins |> List.map (fun (b, _) -> b.Name) |> Set.ofList
    let funDefs = builtins |> List.map (fun (b, _) ->
        { HL.FunDef.Name = b.Name; HL.FunDef.Params = b.Parameters;
          HL.FunDef.ResultCount = 1;
          HL.FunDef.Body = Js.Runtime.BuiltinRegistry.rewriteBuiltinCallsPublic nameSet b.Body })
    let prog : HL.Module = {
        Functions = funDefs
        Main = HL.Return [HL.Const 0L]
    }
    let cpsProg = Pipeline.compile prog
    let linearProg = Linearity.linearizeProgram cpsProg
    let lowProg = LowerToLowIR.lowerProgram linearProg false
    let registry = getBuiltinRegistry()
    let (code, labelOffsets) = Js.IR.LowCodeGen.compileProgramToBytesWithLabels backend registry lowProg false
    let codeBase = jit.WriteCode(code)
    for (b, paramCount) in builtins do
        let offset = Map.tryFind b.Name labelOffsets |> Option.defaultValue 0
        let addr = int64 codeBase + int64 offset
        Js.Runtime.BuiltinRegistry.registerByAddress b.Name addr paramCount

/// Hand-assembled __fn_apply(fn, thisArg, argsArray) trampoline
/// Calls fn with thisArg as the JsCall 'this' slot and argsArray elements as arguments
/// Supports arbitrary argument count (dynamic JsCall frame setup)
let private compileFnApply (jit: JitCompiler) : int64 =
    let buf = CodeBuffer()
    // On entry (builtin calling convention): [RSP+8]=fn, [RSP+16]=thisArg, [RSP+24]=argsArray
    // R12=allocPtr, R14=heapBase+context (callee-saved, pinned)

    // Prologue
    buf.Emit(X64.push Reg.RBP)
    buf.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    buf.Emit(X64.push Reg.RBX)        // callee-saved, we use it
    buf.Emit(X64.push Reg.R15)        // callee-saved, we use it

    // Load parameters: [RBP+16]=fn, [RBP+24]=thisArg, [RBP+32]=argsArray
    buf.Emit(movRegMemDisp8 Reg.RBX Reg.RBP 16y)    // RBX = fn (closure, heap offset)
    buf.Emit(movRegMemDisp8 Reg.RCX Reg.RBP 24y)    // RCX = thisArg
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.RBP 32y)    // RDX = argsArray

    // Extract function pointer from closure via function table
    // fn is a heap offset with tag=000. absolute = R14 + fn
    // Closure layout: [tag:1=3][flags:1][reserved:2][funcId:4][capturedVars...]
    // funcId is a Smi at offset 4. Code addr is in FuncTable[idx].
    let funcTableBase = uint64 (Js.Runtime.FuncTable.baseAddress())
    buf.Emit(X64.movRegReg Reg.RSI Reg.RBX)          // RSI = fn heap offset
    buf.Emit(X64.addRegReg Reg.RSI Reg.R14)           // RSI = absolute closure address
    // Read 32-bit Smi funcId at offset 4, sign-extend to 64-bit
    // MOVSXD RSI, [RSI+4]: REX.W 63 /r with mod=01 disp8
    buf.Emit([| 0x48uy; 0x63uy; 0x76uy; 0x04uy |])   // movsxd rsi, [rsi+4]
    // Clear low 3 bits to get byte offset: smi & ~7
    buf.Emit(andImm32 Reg.RSI -8)                     // RSI = funcId & ~7 = idx * 8
    // Load code pointer from function table
    buf.Emit(X64.movImm64 Reg.RAX funcTableBase)      // RAX = funcTableBase
    buf.Emit(X64.addRegReg Reg.RSI Reg.RAX)           // RSI = funcTableBase + idx*8
    buf.Emit(movRegMem Reg.RSI Reg.RSI)               // RSI = funcTable[idx] = code pointer

    // Save RSP before dynamic pushes (use R15, callee-saved)
    buf.Emit(X64.movRegReg Reg.R15 Reg.RSP)

    // Check if argsArray is a valid heap pointer (tag=0, non-null)
    buf.Emit(X64.movRegReg Reg.RAX Reg.RDX)
    buf.Emit(andImm32 Reg.RAX 7)                     // tag = argsArray & 7
    buf.Emit(X64.testRegReg Reg.RAX Reg.RAX)
    let jnzNoArgsPos = buf.Position
    buf.Emit(X64.jneRel32 0)                          // JNE .no_args (patch later)

    buf.Emit(X64.testRegReg Reg.RDX Reg.RDX)
    let jzNoArgsPos = buf.Position
    buf.Emit(X64.jeRel32 0)                           // JE .no_args (patch later)

    // argsArray is valid. Get absolute address and length
    buf.Emit(X64.movRegReg Reg.RAX Reg.RDX)
    buf.Emit(X64.addRegReg Reg.RAX Reg.R14)           // RAX = absolute array addr
    // Array header: [tag:8][flags:8][count:16] packed in first 4 bytes
    // Elements start at offset 4: [elem0:4][elem1:4]...
    buf.Emit(movReg32MemDisp8 Reg.RDI Reg.RAX 0y)    // RDI = header word (32-bit, zero-extended)
    buf.Emit(X64.shrImm Reg.RDI 16)                   // RDI = element count (upper 16 bits)

    // Test if length is 0
    buf.Emit(X64.testRegReg Reg.RDI Reg.RDI)
    let jzZeroLenPos = buf.Position
    buf.Emit(X64.jeRel32 0)                           // JE .zero_len (patch later)

    // Push array elements in reverse order: args[len-1]..args[0]
    // Element i is at [RAX + 4 + i*4], 32-bit sign-extended to 64-bit
    // Start from i = len-1, go down to 0
    // R8 = loop counter (starts at len-1)
    // R9 = base of elements (RAX + 4)
    buf.Emit(X64.addImm32 Reg.RAX 4)                 // RAX = base of elements
    buf.Emit(X64.movRegReg Reg.R8 Reg.RDI)
    buf.Emit(X64.subImm32 Reg.R8 1)                  // R8 = len - 1

    // .push_loop:
    let pushLoopPos = buf.Position
    // Compute element address: RAX + R8*4
    // Use R9 = R8 * 4, then R9 = RAX + R9
    buf.Emit(X64.movRegReg Reg.R9 Reg.R8)
    buf.Emit(X64.shlImm Reg.R9 2)                    // R9 = R8 * 4
    buf.Emit(X64.addRegReg Reg.R9 Reg.RAX)           // R9 = base + R8*4
    // MOVSXD R10, [R9] — read 32-bit, sign-extend to 64-bit
    // Encoding: REX.W(48+r) 63 /r  with mod=00 r/m=R9(01)
    buf.Emit([| 0x4Duy; 0x63uy; 0x11uy |])           // movsxd r10, [r9]
    buf.Emit(X64.push Reg.R10)

    // R8--; if R8 >= 0, loop
    buf.Emit(X64.subImm32 Reg.R8 1)
    // JGE .push_loop (0F 8D rel32)
    let jgeOffset = pushLoopPos - (buf.Position + 6)  // rel32 from end of JGE instruction
    buf.Emit([| 0x0Fuy; 0x8Duy |])
    buf.Emit(System.BitConverter.GetBytes(int32 jgeOffset))

    // .push_done: push closure, argCount, thisArg
    let pushDonePos = buf.Position

    // Push closure as first arg
    buf.Emit(X64.push Reg.RBX)

    // Push argCount = array_len + 1 (closure counts as first arg)
    buf.Emit(X64.movRegReg Reg.RAX Reg.RDI)
    buf.Emit(X64.addImm32 Reg.RAX 1)                 // argCount = len + 1
    buf.Emit(X64.push Reg.RAX)

    // Push thisArg
    buf.Emit(X64.push Reg.RCX)

    // Call the function
    buf.Emit(callReg Reg.RSI)

    // Restore RSP (undo all dynamic pushes)
    buf.Emit(X64.movRegReg Reg.RSP Reg.R15)

    // Epilogue
    let epiloguePos = buf.Position
    buf.Emit(X64.pop Reg.R15)
    buf.Emit(X64.pop Reg.RBX)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RBP)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret ())

    // .no_args: call with just the closure (no array args)
    let noArgsPos = buf.Position
    // Patch the two jumps to .no_args
    buf.PatchInt32(jnzNoArgsPos + 2, noArgsPos - (jnzNoArgsPos + 6))
    buf.PatchInt32(jzNoArgsPos + 2, noArgsPos - (jzNoArgsPos + 6))

    // .zero_len: same as no_args
    buf.PatchInt32(jzZeroLenPos + 2, noArgsPos - (jzZeroLenPos + 6))

    // Push closure only, argCount=1, thisArg
    buf.Emit(X64.push Reg.RBX)                       // closure
    buf.Emit(X64.movImm64 Reg.RAX 1UL)               // argCount = 1
    buf.Emit(X64.push Reg.RAX)
    buf.Emit(X64.push Reg.RCX)                       // thisArg
    buf.Emit(callReg Reg.RSI)
    buf.Emit(X64.movRegReg Reg.RSP Reg.R15)
    // Jump to epilogue
    let jmpEpilogueOffset = epiloguePos - (buf.Position + 2)
    buf.Emit(X64.jmpRel8 (int8 jmpEpilogueOffset))

    let code = buf.ToArray()
    let addr = jit.WriteCode(code)
    let funcAddr = int64 addr
    Js.Runtime.BuiltinRegistry.registerByAddress "fn_apply" funcAddr 3
    printfn "  compiled fn_apply (%d bytes) @ 0x%X" code.Length funcAddr
    funcAddr

/// Initialize GC — must be called after heap is initialized, before any compilation
let initializeGC () =
    Js.Runtime.Gc.initGcTrampoline()
    Js.IR.LowCodeGen.setGcTrampoline Js.Runtime.Gc.gcEntryPointAddr

/// Initialize IC slow paths - must be called after heap is initialized and before any IC usage
let initializeIC (jit: JitCompiler) =
    let ctxAddr = int64 contextPtr
    printfn "Initializing IC slow path with context at 0x%X" ctxAddr
    testLetRecPipeline () |> ignore
    compileICSlowPath jit ctxAddr |> ignore
    let objSetPropAddr = compileObjSetProp jit ctxAddr
    // Compile Object.keys/values/entries/assign builtins
    compileSingleBuiltin jit (createObjKeysBuiltin ctxAddr) 1 |> ignore
    compileSingleBuiltin jit (createObjValuesBuiltin ctxAddr) 1 |> ignore
    compileSingleBuiltin jit (createObjEntriesBuiltin ctxAddr) 1 |> ignore
    compileSingleBuiltin jit (createObjAssignBuiltin ctxAddr objSetPropAddr) 2 |> ignore
    compileSingleBuiltin jit (createObjGetByNameBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createObjSetPropFlagsBuiltin ctxAddr) 3 |> ignore
    compileSingleBuiltin jit (createObjGetPropFlagsBuiltin ctxAddr) 2 |> ignore
    compileSingleBuiltin jit (createObjKeysEnumBuiltin ctxAddr) 1 |> ignore
    compileSingleBuiltin jit (createInvalidateValidityCellBuiltin ctxAddr) 1 |> ignore
    // JSON.stringify: register marker functions, then batch-compile all 4 builtins
    registerJsonMarkers()
    compileBatchBuiltins jit [
        (createJsonWriteBuiltin(), 3)
        (createJsonWriteArrBuiltin(), 3)
        (createJsonWriteObjBuiltin ctxAddr, 3)
        (createJsonStringifyBuiltin(), 1)
    ]
    compileFnApply jit |> ignore

// ============================================================================
// Demo
// ============================================================================

/// Initialize heap state with allocation pointer from JS heap
/// Memory layout: [Context 192 bytes][Heap space 0][Heap space 1]
/// R14 points to heap base (= contextPtr + 192). Context at negative offsets from R14.
let initHeapState () =
    // Initialize the JS heap if not already done
    if Js.Runtime.Heap.globalHeap.IsNone then
        Js.Runtime.Heap.initDefault()
    let heap = Js.Runtime.Heap.get()
    // Migrate context to heap's context prefix (immediately before heap memory)
    // After this, contextPtr = heap.ContextBase = heapBase - 192
    migrateContextToHeap heap.ContextBase
    let allocPtr = heap.FreePtr()
    let heapBase = heap.FromSpaceBase()
    printfn "Heap initialized. AllocPtr = 0x%X, HeapBase = 0x%X, ContextBase = 0x%X" allocPtr heapBase heap.ContextBase
    writeCtx(int ContextOffsets.AllocPtr) allocPtr
    writeCtx(int ContextOffsets.AllocEnd) (heap.FromSpaceBase() + nativeint heap.SpaceSize)
    writeCtx(int ContextOffsets.HeapBase) heapBase
    writeCtx64 (int ContextOffsets.ShapeTableBase) shapeTableBase
    writeCtx64 (int ContextOffsets.ShapeCount) 0L
    writeCtx64 (int ContextOffsets.EntryRBP) 0L  // set by main entry prologue
    writeCtx64 (int ContextOffsets.MicrotaskQueueHead) 0L
    writeCtx64 (int ContextOffsets.MicrotaskQueueTail) 0L
    // Initialize validity cells for proto IC caching
    writeCtx64 (int ContextOffsets.ValidityCellBase) (int64 validityCellPtr)
    writeCtx64 (int ContextOffsets.NextValidityCell) 4L  // start at byte offset 4 (offset 0 is sentinel)
    // Initialize GC semispace fields
    Js.Runtime.Gc.initGcFields heapBase heap.SpaceSize
    // Initialize console output buffer
    Js.Runtime.Context.initConsoleOutput()

/// Convert a JIT return value (32-bit offset-based) to absolute address for managed code
/// Convert JIT result to absolute address for heap pointers.
/// With 32-bit values, heap pointers are offsets from heapBase in the low 32 bits.
/// Other values (Smi, null, undefined, true, false) pass through unchanged.
/// NOTE: This is only needed when managed code needs an absolute pointer.
/// For JsValue construction, use int32 truncation instead (offsets fit in 32 bits).
let jitValueToAbsolute (v: int64) : int64 =
    let tag = v &&& 7L
    if tag = 0L && v <> 0L then
        // Heap pointer offset: convert to absolute address
        readCtx64 (int ContextOffsets.HeapBase) + v
    else
        v

/// Run a compiled function with heap state and process microtask queue
let runWithHeap (func: CompiledFuncWithHeap) : int64 =
    // Sync context AllocPtr with F# heap's nextFree before running JIT code
    // This ensures JIT doesn't overwrite F# allocations
    let heap = Js.Runtime.Heap.get()
    writeCtx(int ContextOffsets.AllocPtr) (heap.FreePtr())

    let result = func.Invoke(contextPtr)

    // Sync F# heap's nextFree with JIT's updated AllocPtr
    // This ensures F# allocations don't overwrite JIT allocations
    Js.Runtime.Heap.syncWithJitAllocPtr (readCtx(int ContextOffsets.AllocPtr))

    // Process microtask queue (promise continuations)
    // Queue node layout: [callback:8][arg:8][next:8]
    let mutable iterations = 0
    let maxIterations = 10000  // Prevent infinite loops
    while readCtx(int ContextOffsets.MicrotaskQueueHead) <> 0n && iterations < maxIterations do
        iterations <- iterations + 1
        let nodePtr = readCtx(int ContextOffsets.MicrotaskQueueHead)
        let callback = Marshal.ReadInt64(nodePtr, 0)
        let arg = Marshal.ReadInt64(nodePtr, 8)
        let next = Marshal.ReadInt64(nodePtr, 16)

        // Update queue head
        writeCtx(int ContextOffsets.MicrotaskQueueHead) (nativeint next)
        if next = 0L then
            writeCtx(int ContextOffsets.MicrotaskQueueTail) 0n

        // Call the callback with the argument
        // Callback signature: (contextPtr: nativeint, arg: int64) -> int64
        if callback <> 0L then
            let callbackPtr = nativeint callback
            let callbackDelegate = Marshal.GetDelegateForFunctionPointer<CompiledFuncWithHeap>(callbackPtr)
            callbackDelegate.Invoke(contextPtr) |> ignore

    // Flush console output buffer
    match Js.Runtime.Context.flushConsoleOutput() with
    | Some output -> printf "%s" output
    | None -> ()

    // Return raw JIT result (32-bit tagged value, zero-extended to int64)
    // Callers use int32 truncation for JsValue.FromBits, or jitValueToAbsolute for pointers
    result

let demo () =
    printfn ""
    printfn "=========================================="
    printfn "JS → IR COMPILER WITH INTRINSIC INLINING"
    printfn "=========================================="
    printfn ""

    // Initialize heap state
    initHeapState()
    printfn "Heap initialized. AllocPtr = 0x%X" (readCtx(int ContextOffsets.AllocPtr))

    // Create JIT
    use jit = new JitCompiler(1024 * 1024)
    let backend = X64Backend() :> IBackend

    printfn ""
    printfn "Test 1: Simple Smi arithmetic"
    printfn "  Source: 21 + 21"
    let source1 = "21 + 21"
    let ast1 = parse source1
    printfn "  AST: %A" ast1
    let ir1 = compileProgram ast1
    printfn "  IR: %A" ir1
    let func1 = compileWithFunctions jit source1
    let result1 = runWithHeap func1
    // Result is Smi-encoded with 3-bit tagging: (42<<3)|1 = 337
    printfn "  Result (raw): %d" result1
    printfn "  Result (decoded): %d" (result1 >>> 3)
    printfn "  Expected: 42"
    printfn ""

    printfn "Test 2: Comparison"
    printfn "  Source: 21 < 42"
    let source2 = "21 < 42"
    let ast2 = parse source2
    printfn "  AST: %A" ast2
    let ir2 = compileProgram ast2
    printfn "  IR: %A" ir2
    let func2 = compileWithFunctions jit source2
    let result2 = runWithHeap func2
    // true = 5, false = 4 with 3-bit tagging
    printfn "  Result (raw): %d (5=true, 4=false)" result2
    printfn "  Expected: 5 (true)"
    printfn ""

    printfn "Test 3: Strict equality"
    printfn "  Source: 42 === 42"
    let source3 = "42 === 42"
    let func3 = compileWithFunctions jit source3
    let result3 = runWithHeap func3
    // true = 5 with 3-bit tagging
    printfn "  Result (raw): %d (5=true, 4=false)" result3
    printfn "  Expected: 5 (true)"
    printfn ""

    printfn "Test 4: Multiplication"
    printfn "  Source: 6 * 7"
    let source4 = "6 * 7"
    let func4 = compileWithFunctions jit source4
    let result4 = runWithHeap func4
    printfn "  Result (raw): %d" result4
    printfn "  Result (decoded): %d" (result4 >>> 3)
    printfn "  Expected: 42"
    printfn ""

    printfn "Test 4b: Ternary expression"
    printfn "  Source: 1 < 2 ? 42 : 0"
    let source4b = "1 < 2 ? 42 : 0"
    try
        let func4b = compileWithFunctions jit source4b
        let result4b = runWithHeap func4b
        printfn "  Result (raw): %d" result4b
        printfn "  Result (decoded): %d" (result4b >>> 3)
        printfn "  Expected: 42"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 4c: Function with ternary"
    printfn "  Source: function myAbs(x) { return x < 0 ? -x : x; } myAbs(-21)"
    let source4c = "function myAbs(x) { return x < 0 ? -x : x; } myAbs(-21)"
    try
        let func4c = compileUserWithFunctions jit source4c
        let result4c = runWithHeap func4c
        printfn "  Result (raw): %d" result4c
        printfn "  Result (decoded): %d" (result4c >>> 3)
        printfn "  Expected: 21"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 5: Function definition and call"
    printfn "  Source: function double(x) { return x + x; } double(21)"
    let source5 = "function double(x) { return x + x; } double(21)"
    try
        let func5 = compileUserWithFunctions jit source5
        let result5 = runWithHeap func5
        // 21 as Smi is 42, double(42) = 84, which is Smi for 42
        printfn "  Result (raw): %d" result5
        printfn "  Result (decoded): %d" (result5 >>> 3)
        printfn "  Expected: 42"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 6: Closure (lambda lifting)"
    printfn "  Source: var y = 10; function addY(x) { return x + y; } addY(32)"
    let source6 = "var y = 10; function addY(x) { return x + y; } addY(32)"
    try
        let func6 = compileUserWithFunctions jit source6
        let result6 = runWithHeap func6
        // y=10, addY(32) = 32 + 10 = 42
        printfn "  Result (raw): %d" result6
        printfn "  Result (decoded): %d" (result6 >>> 3)
        printfn "  Expected: 42"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 7: Multiple function calls"
    printfn "  Source: function inc(x) { return x + 1; } inc(inc(40))"
    let source7 = "function inc(x) { return x + 1; } inc(inc(40))"
    try
        let func7 = compileUserWithFunctions jit source7
        let result7 = runWithHeap func7
        // inc(40) = 41, inc(41) = 42
        printfn "  Result (raw): %d" result7
        printfn "  Result (decoded): %d" (result7 >>> 3)
        printfn "  Expected: 42"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 8: Two functions with multiply"
    printfn "  Source: function add(a,b) { return a+b; } function mul(a,b) { return a*b; } add(mul(6,7),0)"
    let source8 = "function add(a,b) { return a+b; } function mul(a,b) { return a*b; } add(mul(6,7),0)"
    try
        let func8 = compileUserWithFunctions jit source8
        let result8 = runWithHeap func8
        // mul(6,7) = 42, add(42,0) = 42
        printfn "  Result (raw): %d" result8
        printfn "  Result (decoded): %d" (result8 >>> 3)
        printfn "  Expected: 42"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 9: Object allocation with R12 heap pointer"
    printfn "  Source: var p = {x: 1, y: 2}; p.x"
    let source9 = "var p = {x: 1, y: 2}; p.x"
    printfn "  AllocPtr before: 0x%X" (readCtx(int ContextOffsets.AllocPtr))
    try
        let func9 = compileUserWithFunctions jit source9
        let result9 = runWithHeap func9
        printfn "  AllocPtr after: 0x%X" (readCtx(int ContextOffsets.AllocPtr))
        printfn "  Result (raw): %d" result9
        printfn "  Result (decoded): %d" (result9 >>> 3)
        printfn "  Expected: 1"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 9b: Array literal and index access"
    printfn "  Source: var arr = [10, 20, 30]; arr[1]"
    let source9b = "var arr = [10, 20, 30]; arr[1]"
    try
        let func9b = compileUserWithFunctions jit source9b
        let result9b = runWithHeap func9b
        printfn "  Result (raw): %d" result9b
        printfn "  Result (decoded): %d" (result9b >>> 3)
        printfn "  Expected: 20"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 9c: If/else statement"
    printfn "  Source: var x = 10; if (x > 5) { x = 42; } x"
    let source9c = "var x = 10; if (x > 5) { x = 42; } x"
    try
        let func9c = compileUserWithFunctions jit source9c
        let result9c = runWithHeap func9c
        printfn "  Result (raw): %d, decoded: %d" result9c (result9c >>> 3)
        printfn "  Expected: 42"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 9d: While loop"
    printfn "  Source: var sum = 0; var i = 1; while (i < 5) { sum = sum + i; i = i + 1; } sum"
    let source9d = "var sum = 0; var i = 1; while (i < 5) { sum = sum + i; i = i + 1; } sum"
    try
        let func9d = compileUserWithFunctions jit source9d
        let result9d = runWithHeap func9d
        printfn "  Result (raw): %d, decoded: %d" result9d (result9d >>> 3)
        printfn "  Expected: 10 (1+2+3+4)"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 9e: For loop"
    printfn "  Source: var sum = 0; for (var i = 1; i <= 5; i = i + 1) { sum = sum + i; } sum"
    let source9e = "var sum = 0; for (var i = 1; i <= 5; i = i + 1) { sum = sum + i; } sum"
    try
        let func9e = compileUserWithFunctions jit source9e
        let result9e = runWithHeap func9e
        printfn "  Result (raw): %d, decoded: %d" result9e (result9e >>> 3)
        printfn "  Expected: 15 (1+2+3+4+5)"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 9f: Logical AND"
    printfn "  Source: 5 > 3 && 10 > 5"
    let source9f = "5 > 3 && 10 > 5"
    try
        let func9f = compileUserWithFunctions jit source9f
        let result9f = runWithHeap func9f
        printfn "  Result (raw): %d (5=true, 4=false)" result9f
        printfn "  Expected: 5 (true)"
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 9g: Logical OR"
    printfn "  Source: 5 < 3 || 10 > 5"
    let source9g = "5 < 3 || 10 > 5"
    try
        let func9g = compileUserWithFunctions jit source9g
        let result9g = runWithHeap func9g
        printfn "  Result (raw): %d (5=true, 4=false)" result9g
        printfn "  Expected: 5 (true)"
    with ex ->
        printfn "  Error: %s" ex.Message
        printfn "  Stack: %s" (ex.StackTrace.Split('\n').[0])
    printfn ""

    printfn "Test 10: Inline cache property access"
    printfn "  Source: function getX(obj) { return obj.x; } var p = {x: 21, y: 2}; getX(p) + getX(p)"
    let source10 = "function getX(obj) { return obj.x; } var p = {x: 21, y: 2}; getX(p) + getX(p)"
    try
        let func10 = compileUserWithFunctions jit source10
        let result10 = runWithHeap func10
        // getX(p) returns 21 (Smi 42), getX(p) + getX(p) = 21 + 21 = 42
        printfn "  Result (raw): %d" result10
        printfn "  Result (decoded): %d" (result10 >>> 3)
        printfn "  Expected: 42"
    with ex ->
        printfn "  Error: %s" ex.Message
        printfn "  Stack: %s" (ex.StackTrace.Split('\n').[0])
    printfn ""

    printfn "Test 11: Function expression (callback)"
    printfn "  Source: var add = function(a, b) { return a + b; }; add(20, 22)"
    let source11 = "var add = function(a, b) { return a + b; }; add(20, 22)"
    try
        // Debug: trace through compilation
        let ast11 = parse source11
        let prog11 = Js.Compile.JsToIR.compileProgramToIR ast11
        printfn "  Functions: %A" (prog11.Functions |> List.map (fun f -> f.Name))
        printfn "  HL Main (first 1000 chars): %s"
            (HL.prettyPrint prog11.Main |> fun s -> if s.Length > 1000 then s.Substring(0, 1000) + "..." else s)
        let func11 = compileUserWithFunctions jit source11
        let result11 = runWithHeap func11
        // add(20, 22) = 42
        printfn "  Result (raw): %d" result11
        printfn "  Result (decoded): %d" (result11 >>> 3)
        printfn "  Expected: 42"
    with ex ->
        printfn "  Error: %s" ex.Message
        printfn "  Stack: %s" (ex.StackTrace.Split('\n').[0])
    printfn ""

    printfn "Test 12: Function in object property"
    printfn "  Source: function f(x) { return x + 1; } var obj = {fn: f}; obj.fn"
    let source12 = "function f(x) { return x + 1; } var obj = {fn: f}; obj.fn"
    try
        let func12 = compileUserWithFunctions jit source12
        let result12 = runWithHeap func12
        printfn "  Result (raw): 0x%X (tag=%d)" result12 (result12 &&& 7L)
        printfn "  Expected: heap pointer to closure"
    with ex ->
        printfn "  Error: %s" ex.Message
        printfn "  Stack: %s" (ex.StackTrace.Split('\n').[0])
    printfn ""

    // Minimal test: assign function closure to variable and return it directly
    printfn "Test 12c: Just return the function variable"
    printfn "  Source: function f(x) { return x; } f"
    let source12c = "function f(x) { return x; } f"
    try
        let func12c = compileUserWithFunctions jit source12c
        let result12c = runWithHeap func12c
        printfn "  Result (raw): 0x%X (tag=%d)" result12c (result12c &&& 7L)
        printfn "  Expected: heap pointer to closure"
    with ex ->
        printfn "  Error: %s" ex.Message
        printfn "  Stack: %s" (ex.StackTrace.Split('\n').[0])
    printfn ""

    printfn "Test 12b: Nested object with function (SKIPPED - HeapBase fix needs more work)"
    // Temporarily skipped while investigating HeapBase compression fix
    (*
    printfn "  Source: function f(x) { return x; } var outer = { inner: { fn: f } }; outer.inner.fn"
    let source12b = "function f(x) { return x; } var outer = { inner: { fn: f } }; outer.inner.fn"
    try
        let ast12b = parse source12b
        let prog12b = Js.Compile.JsToIR.compileProgramToIR ast12b
        printfn "  Functions: %A" (prog12b.Functions |> List.map (fun f -> f.Name))

        // Debug: trace through pipeline
        printfn "  HL Main (first 1500 chars): %s"
            (HL.prettyPrint prog12b.Main |> fun s -> if s.Length > 1500 then s.Substring(0, 1500) + "..." else s)

        // Skip detailed CPS debug for now

        let func12b = compileUserWithFunctions jit source12b
        let result12b = runWithHeap func12b
        printfn "  Result (raw): 0x%X (tag=%d)" result12b (result12b &&& 7L)
        printfn "  Expected: heap pointer to closure"
    with ex ->
        printfn "  Error: %s" ex.Message
        printfn "  Stack: %s" (ex.StackTrace.Split('\n').[0])
    *)
    printfn ""
    // Temporarily skipped to test array intrinsics
    //let source12 = "var x = 10; var addX = function(n) { return n + x; }; addX(32)"
    //try
    //    System.Console.Out.Flush()
    //    printfn "  [DEBUG] Compiling..."
    //    System.Console.Out.Flush()
    //    let func12 = compileUserWithFunctions jit source12
    //    printfn "  [DEBUG] Compiled OK, about to run..."
    //    System.Console.Out.Flush()
    //    let result12 = runWithHeap func12
    //    // addX(32) = 32 + 10 = 42
    //    printfn "  Result (raw): %d" result12
    //    printfn "  Result (decoded): %d" (result12 >>> 3)
    //    printfn "  Expected: 42"
    //with ex ->
    //    printfn "  Error: %s" ex.Message
    //    printfn "  Stack: %s" (ex.StackTrace.Split('\n').[0])
    //printfn ""

    printfn "Test 13a: Low-level small array allocation"
    printfn "  Source: __small_arr_alloc(5)"
    let source13a = "__small_arr_alloc(5)"
    try
        let func13a = compileWithFunctions jit source13a
        let result13a = runWithHeap func13a
        printfn "  Result: 0x%X (isPointer: %b)" result13a ((result13a &&& 1L) = 1L)
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 13b: Array shape on fresh array"
    printfn "  Source: __arr_shape(__small_arr_alloc(5))"
    let source13b = "__arr_shape(__small_arr_alloc(5))"
    try
        let func13b = compileWithFunctions jit source13b
        let result13b = runWithHeap func13b
        printfn "  Result: %d (expected: 0 for small array)" result13b
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 13c: Array length on fresh array"
    printfn "  Source: __arr_len(__small_arr_alloc(5))"
    let source13c = "__arr_len(__small_arr_alloc(5))"
    try
        let func13c = compileWithFunctions jit source13c
        let result13c = runWithHeap func13c
        printfn "  Result: %d (expected: 5)" result13c
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "Test 13: Array allocation and push (intrinsics)"
    printfn "  Source: var arr = __arr_alloc(0); __arr_push(arr, 42); __arr_get(arr, 0)"
    // Simpler test first: just allocation and get
    let source13simple = "__arr_get(__arr_alloc(0), 0)"
    printfn "  Testing simpler: __arr_get(__arr_alloc(0), 0)"
    try
        let func13s = compileWithFunctions jit source13simple
        let result13s = runWithHeap func13s
        printfn "    Result: %d (expected: 0 - uninitialized)" result13s
    with ex ->
        printfn "    Error: %s" ex.Message
    // Test set+get - note: must allocate with capacity for 1 element (length=1 means SMI 2)
    let source13sg = "var arr = __arr_alloc(2); __arr_set(arr, 0, 42); __arr_get(arr, 0)"
    printfn "  Testing set+get: var arr = __arr_alloc(2); __arr_set(arr, 0, 42); __arr_get(arr, 0)"
    try
        let func13sg = compileWithFunctions jit source13sg
        let result13sg = runWithHeap func13sg
        printfn "    Result: %d (raw), %d (decoded), expected: 42" result13sg (result13sg >>> 3)
    with ex ->
        printfn "    Error: %s" ex.Message
    // Test 13: Full push test
    let source13full = "var arr = __arr_alloc(0); __arr_push(arr, 42); __arr_get(arr, 0)"
    printfn "  Testing full push: var arr = __arr_alloc(0); __arr_push(arr, 42); __arr_get(arr, 0)"
    try
        let func13full = compileWithFunctions jit source13full
        let result13full = runWithHeap func13full
        printfn "    Result: %d (raw), %d (decoded), expected: 42" result13full (result13full >>> 3)
    with ex ->
        printfn "    Error: %s" ex.Message
    printfn ""

    printfn "Test 14: Multiple pushes to array"
    printfn "  Source: var arr = __arr_alloc(0); __arr_push(arr, 10); __arr_push(arr, 20); __arr_len(arr)"
    let source14 = "var arr = __arr_alloc(0); __arr_push(arr, 10); __arr_push(arr, 20); __arr_len(arr)"
    try
        let func14 = compileWithFunctions jit source14
        let result14 = runWithHeap func14
        printfn "  Result: %d (expected: 2)" result14
    with ex ->
        printfn "  Error: %s" ex.Message
    printfn ""

    printfn "=========================================="
    printfn "Pipeline: JS → AST → Expr → CPS → LowIR → x64"
    printfn "Intrinsics inlined at Expr level"
    printfn "Objects: Compile-time slot layout, R12 bump allocation"
    printfn "IC: Inline cache for property access on unknown objects"
    printfn "=========================================="

    // Suppress unused variable warning
    ignore backend
