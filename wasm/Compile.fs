/// WASM Compiler - Main compilation pipeline
/// WASM binary -> Parse -> IR -> LinearCPS -> LowIR -> x64
module WasmEngine.Compile

// Bounded per-invocation Wasm argument and trap slots live on the managed stack.
#nowarn "9"

open System.Runtime.InteropServices
open Microsoft.FSharp.NativeInterop
open Js.Asm.Encoding
open Js.Asm.X64Codec
open Js.Asm.Backend
open Js.Asm.BackendInterface
open Js.Asm.Jit
open WasmEngine.Parser
open WasmEngine.ToIR
open WasmEngine.Validation
open Js.IR.Types
module Wasm = WasmEngine.Ast
module HL = Js.IR.HighLang
module LowIR = Js.IR.LowIR
module LowCodeGen = Js.IR.LowCodeGen
module Pipeline = Js.IR.Pipeline
module CpsConvert = Js.IR.CpsConvert
module Linearity = Js.IR.Linearity
module LowerToLowIR = Js.IR.LowerToLowIR

[<RequireQualifiedAccess>]
type Trap = OutOfBounds | FuelExhausted | Unreachable | DivideByZero | IntegerOverflow | TableBounds | NullElement | SignatureMismatch | InvalidConversion | CallDepth

/// Raised only after the native entry has returned to managed code.
exception WasmTrap of Trap

// ============================================================================
// Compiled Function Types
// ============================================================================

/// Compiled WASM function: contextPtr -> result
/// Uses the same calling convention as JS: takes RuntimeContext pointer in RDI
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type CompiledFunc = delegate of nativeint -> int64

// ============================================================================
// WASM Runtime State
// ============================================================================

/// Runtime state for WASM execution
type WasmRuntime = {
    Memory: byte[]
    MemoryHandle: System.Runtime.InteropServices.GCHandle
    MemoryPtr: nativeint
    Globals: int64[]
}

/// Create a WASM runtime with the specified memory size (in pages, 64KB each)
let createRuntime (memoryPages: int) =
    let memSize = memoryPages * 65536
    let memory = Array.zeroCreate<byte> memSize
    let handle = GCHandle.Alloc(memory, GCHandleType.Pinned)
    let ptr = handle.AddrOfPinnedObject()
    {
        Memory = memory
        MemoryHandle = handle
        MemoryPtr = ptr
        Globals = Array.zeroCreate 16  // Up to 16 globals
    }

/// Free runtime resources
let freeRuntime (rt: WasmRuntime) =
    rt.MemoryHandle.Free()

// ============================================================================
// Compilation Pipeline
// ============================================================================

let private compileProgramBytes builtins (backend: IBackend) (prog: HL.Module) =
    let cps = Pipeline.compile prog
    let linear = Linearity.linearizeProgram cps
    let low = LowerToLowIR.lowerProgram linear false false
    LowCodeGen.compileProgramToBytes backend builtins low false

let private profileCheckedCompilation = System.Environment.GetEnvironmentVariable("WASM_COMPILE_PROFILE") = "1"

// Charge emitted bytes before acquiring a module mapping, independently of
// the decoder's byte, instruction, and function quotas.
[<Literal>]
let private MaxEmittedBytes = 64 * 1024 * 1024

// The Wasm depth guard runs *after* the native prologue: 32 bodies plus the
// trapping 33rd can be live. Separately, each linked call pushes at most 64
// Wasm arguments + target/instance/depth, seven register saves and one pad
// (600 bytes). These limits bound a direct Wasm chain including its main
// entry to under 300 KiB; they do not bound the managed stack of host code.
[<Literal>]
let private MaxNativeFrameBytes = 8 * 1024

let inline private timed profile (ticks: int64[]) i ([<InlineIfLambda>] run: unit -> 'a) =
    if profile then
        let start = System.Diagnostics.Stopwatch.GetTimestamp()
        let result = run ()
        ticks.[i] <- ticks.[i] + System.Diagnostics.Stopwatch.GetTimestamp() - start
        result
    else run ()

let inline private checkedUnits profile builtins linkAddr importAddr (types: Wasm.FuncType[]) (typeIds: int[]) (validated: ValidatedModule) =
    let count = validated.CallableSignatures.Length
    if count <> typeIds.Length then invalidOp "Inconsistent Wasm function descriptors"
    let chunks = Array.zeroCreate<struct (byte[] * int * int)> count
    let backend = X64Backend() :> IBackend
    let ticks = if profile then Array.zeroCreate 5 else Array.empty
    use units = timed profile ticks 0 (fun () -> (translateValidatedUnits validated).GetEnumerator())
    let mutable total = 0
    let mutable maxFrameBytes = 0
    let frameObserver = ValueSome (fun bytes ->
        if bytes > MaxNativeFrameBytes then
            invalidOp (sprintf "WebAssembly native frame limit exceeded: %d bytes (limit %d)" bytes MaxNativeFrameBytes)
        if profile then maxFrameBytes <- max maxFrameBytes bytes)
    for i = 0 to count - 1 do
        if not (timed profile ticks 0 (fun () -> units.MoveNext())) then invalidOp "Missing Wasm function unit"
        let cps = timed profile ticks 1 (fun () -> Pipeline.compile units.Current)
        let linear = timed profile ticks 2 (fun () -> Linearity.linearizeProgram cps)
        // The binding is closed; any continuations subsequently lifted by
        // LowIR lowering are local helpers, not callable Wasm entries.
        let root =
            match linear.Functions with
            | [f] -> Js.IR.Ident.toLabel f.Name
            | _ -> invalidOp "Expected one closed Wasm function in compilation unit"
        let contract = { ProgramOptimizationContract.openWorld with IsPinnedFunction = ((=) root) }
        let low = timed profile ticks 3 (fun () -> LowerToLowIR.lowerProgramWithOptimizationContract contract linear false false)
        let mutable found = false
        for f in low.Functions do
            if f.Name = root then
                // Only the checked stack-entry shape can be published. In
                // particular this must not be a register-specialized entry.
                if found || f.ThisParam || f.EnvParam || f.DirectCallAbi then invalidOp "Invalid Wasm link entry"
                match f.Params with
                | target :: instance :: depth :: args
                    when target.Kind = ValueKind.Int && instance.Kind = ValueKind.RawAddr && depth.Kind = ValueKind.Int &&
                         args.Length = types.[typeIds.[i]].Params.Length && List.forall (fun (v: LowIR.VReg) -> v.Kind = ValueKind.Int) args ->
                    found <- true
                | _ -> invalidOp "Wasm link entry parameters do not match its descriptor"
        if not found then invalidOp "Wasm link entry was eliminated"
        let bytes, patches, labels =
            timed profile ticks 4 (fun () -> LowCodeGen.compileProgramToBytesWithLabelsAndFrameSizes backend builtins low false frameObserver)
        if bytes.Length > MaxEmittedBytes - total then invalidOp "WebAssembly native code limit exceeded"
        // Intra-unit branches are already resolved. The only permissible
        // external relocation is a fully encoded far call to a fixed adapter.
        for patch in patches do
            if patch.Kind <> Js.Asm.StructuredAsm.CallRaxSlot ||
               (patch.Target <> linkAddr && patch.Target <> importAddr) ||
               patch.Offset < 0 || patch.Offset > bytes.Length - 12 ||
               bytes.[patch.Offset] <> 0x48uy || bytes.[patch.Offset + 1] <> 0xB8uy ||
               System.BitConverter.ToInt64(bytes, patch.Offset + 2) <> patch.Target ||
               bytes.[patch.Offset + 10] <> 0xFFuy || bytes.[patch.Offset + 11] <> 0xD0uy then
                invalidOp "Unexpected external Wasm relocation"
        let entry label =
            match Map.tryFind label labels with
            | Some offset when uint offset < uint bytes.Length -> offset
            | _ -> invalidOp "Missing native Wasm function entry"
        let body, main = entry root, entry "<main>"
        if body = main then invalidOp "Wasm host and link entries overlap"
        chunks.[i] <- struct (bytes, body, main)
        total <- total + bytes.Length
    if timed profile ticks 0 (fun () -> units.MoveNext()) then invalidOp "Extra Wasm function unit"
    if profile then
        let stages = [| "translateValidatedUnits"; "Pipeline.compile"; "Linearity.linearizeProgram"; "LowerToLowIR.lowerProgramWithOptimizationContract"; "LowCodeGen.compileProgramToBytesWithLabels" |]
        for i = 0 to stages.Length - 1 do
            eprintfn "[wasm-compile] stage=%s ms=%.3f" stages.[i] (System.Diagnostics.Stopwatch.GetElapsedTime(0L, ticks.[i]).TotalMilliseconds)
        eprintfn "[wasm-compile] emitted_bytes=%d max_native_frame_bytes=%d" total maxFrameBytes
    chunks, total

/// Compile HighLang Module to machine code
let compileProgramToMachineCode (backend: IBackend) (jit: JitCompiler) (prog: HL.Module) : nativeint =
    jit.WriteCode(compileProgramBytes BuiltinRegistry.empty backend prog)

/// Compile WASM bytes with test arguments, using a specific memory pointer baked into the IR
let compileWasmWithArgs (jit: JitCompiler) (wasmBytes: byte[]) (testArgs: int64 list) (memPtr: int64) : CompiledFunc =
    let backend = X64Backend() :> IBackend

    // Parse WASM binary
    let wasmModule = parse wasmBytes

    // Translate to IR with test args and baked-in memory pointer
    let irProgram = translateModuleWithArgs wasmModule testArgs memPtr

    // Compile through pipeline
    let addr = compileProgramToMachineCode backend jit irProgram

    // Create callable delegate (takes contextPtr, same as JS compiled functions)
    Marshal.GetDelegateForFunctionPointer<CompiledFunc>(addr)

/// Compile WASM bytes to executable function (no test args)
let compileWasm (jit: JitCompiler) (wasmBytes: byte[]) (memPtr: int64) : CompiledFunc =
    compileWasmWithArgs jit wasmBytes [] memPtr

/// Compile WASM bytes for callable exports.
/// Arguments are read from a pinned int64[] buffer at argsPtr:
///   slot 0 = function index to call, slots 1..N = arguments
let compileWasmCallable (jit: JitCompiler) (wasmBytes: byte[]) (memPtr: int64) (argsPtr: int64) : CompiledFunc =
    let backend = X64Backend() :> IBackend
    let wasmModule = parse wasmBytes
    let irProgram = translateModuleCallable wasmModule memPtr argsPtr
    let addr = compileProgramToMachineCode backend jit irProgram
    Marshal.GetDelegateForFunctionPointer<CompiledFunc>(addr)

/// Process-wide immutable, private builtins. The link adapter tail-jumps to
/// the compiler-loaded descriptor entry without changing its argument area.
let private checkedBuiltins = lazy (
    let arg = if System.OperatingSystem.IsWindows() then Reg.RCX else Reg.RDI
    let bytes = Array.concat [
        X64.push Reg.RBX
        X64.movRegReg Reg.RBX Reg.RSP
        movRegMemDisp8 arg Reg.RBX 16y // caller's sole stack argument: instance
        movRegMemDisp32 Reg.RAX arg InstanceLayout.ImportBridgeOffset
        andImm32 Reg.RSP -16
        if System.OperatingSystem.IsWindows() then X64.subImmBest Reg.RSP 32
        X64.callReg Reg.RAX
        X64.movRegReg Reg.RSP Reg.RBX
        X64.pop Reg.RBX
        X64.ret () ]
    let region = new Js.Asm.Memory.DualMappedRegion(4096)
    try
        let importAddr = int64 (region.Write(bytes))
        let linkAddr = int64 (region.Write(Array.append (movRegMemDisp8 Reg.RAX Reg.RSP 8y) (jmpReg Reg.RAX)))
        let builtins = BuiltinRegistry.fromMap (Map.ofList [InstanceLayout.ImportBuiltin, importAddr; InstanceLayout.LinkBuiltin, linkAddr])
        region, builtins, linkAddr, importAddr
    with _ ->
        (region :> System.IDisposable).Dispose()
        reraise())

/// Set only while calling the synchronous host. A nested entry, even into
/// another instance, spends the interrupted Wasm call chain's allowance.
[<AbstractClass; Sealed>]
type private ImportChain =
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private context: nativeint
    static member Context with get() = ImportChain.context and set value = ImportChain.context <- value

/// Only installed by the host around a synchronous, supervised worker request.
/// A document may enter Wasm on either of its VM entry threads. One root at a
/// time borrows the operation's remaining units; nested imports use ImportChain.
[<Sealed; AllowNullLiteral>]
type private DocumentBudget private () =
    static let gate = obj()
    static let mutable current: DocumentBudget = null
    // Reference job: 68,038,374 entries/iterations and 1,301,609,154 work at
    // depth 26. Allow setup/teardown in the same request, not unbounded calls.
    let mutable fuel = 75_000_000L
    let mutable work = 1_450_000_000L
    let mutable state = 0 // idle, borrowed (1), closed (2)
    // Independent of the VM thread and imports. The parent normally kills a
    // wedged worker first (30 s); even a lost/misconfigured parent cannot
    // leave an elevated request executing without a process deadline.
    let watchdog = new System.Threading.Timer((fun _ ->
        System.Environment.FailFast("Supervised Wasm document operation exceeded its deadline")), null, 35_000, -1)

    static member Current = System.Threading.Volatile.Read(&current)
    static member Begin() =
        lock gate (fun () ->
            if not (isNull current) || ImportChain.Context <> 0n then
                invalidOp "Cannot nest supervised Wasm document operations"
            let budget = new DocumentBudget()
            System.Threading.Volatile.Write(&current, budget)
            budget :> System.IDisposable)

    member _.Borrow() =
        if System.Threading.Interlocked.CompareExchange(&state, 1, 0) <> 0 then
            invalidOp "Supervised Wasm document operation is closed or already executing"
        struct (fuel, work)
    member _.Return(unspentFuel, unspentWork) =
        fuel <- unspentFuel
        work <- unspentWork
        System.Threading.Volatile.Write(&state, 0)

    interface System.IDisposable with
        member _.Dispose() =
            lock gate (fun () ->
                match System.Threading.Interlocked.CompareExchange(&state, 2, 0) with
                | 0 -> System.Threading.Volatile.Write(&current, null); watchdog.Dispose()
                | 1 -> invalidOp "Cannot disarm the watchdog while Wasm is executing"
                | _ -> ())

/// Host-only. The scope has a non-configurable, process-terminating watchdog:
/// never use it in the browser process. Disposing it discards all remaining units.
let beginSupervisedDocumentOperation () = DocumentBudget.Begin()

/// One executable region shared by a module and all of its live instances.
/// The module owns the initial reference; each instance owns another.
type internal CompiledCode(region: Js.Asm.Memory.DualMappedRegion option,
                           descriptors: nativeint,
                           entries: CompiledFunc[],
                           exports: ExportDescriptor[],
                           signatures: CallableSignature[],
                           imports: struct (string * string * int * Wasm.ValType voption)[],
                           initialMemoryBytes: int,
                           memoryCapacityBytes: int,
                           initialGlobals: int64[],
                           initialData: (uint64 * byte[])[],
                           initialTable: int[] option) =
    let sync = obj()
    let mutable references = 1
    let mutable exposedSlots = Array.empty<int>
    let mutable argumentSlots = 1
    let mutable exportedMemoryBytes = ValueNone
    do
        for signature in signatures do
            argumentSlots <- max argumentSlots (signature.Arity + 1)
        for struct (_, _, arity, _) in imports do
            argumentSlots <- max argumentSlots (arity + 1)
        for descriptor in exports do
            match descriptor with
            | ExportDescriptor.Function _ -> ()
            | ExportDescriptor.Table _ -> exposedSlots <- Option.defaultValue Array.empty initialTable
            | ExportDescriptor.Memory _ -> exportedMemoryBytes <- ValueSome initialMemoryBytes
    let ownedMemoryBytes =
        if exportedMemoryBytes.IsSome then initialMemoryBytes * sizeof<int32> else memoryCapacityBytes
    let dataFits =
        initialData
        |> Array.forall (fun (offset, payload) ->
            let length = uint64 payload.Length
            length <= System.UInt64.MaxValue - offset
            && offset + length <= uint64 initialMemoryBytes)
    // The table is immutable, so instances retaining this code may share its native indices.
    let mutable tableHandle =
        match initialTable with
        | Some slots when slots.Length > 0 -> GCHandle.Alloc(slots, GCHandleType.Pinned)
        | _ -> Unchecked.defaultof<GCHandle>

    member _.Entry(index: int) = entries.[index]
    member _.Descriptors = descriptors
    member _.Exports = exports
    member _.ImportCount = imports.Length
    member _.ImportAt(index: int) = imports.[index]
    member _.InitialMemoryBytes = initialMemoryBytes
    member _.MemoryCapacityBytes = memoryCapacityBytes
    member _.OwnedMemoryBytes = ownedMemoryBytes
    member _.InitialGlobals = initialGlobals
    member _.InitialData = initialData
    member _.DataFits = dataFits
    member _.TableFits = initialTable.IsSome
    member _.TablePointer = if tableHandle.IsAllocated then tableHandle.AddrOfPinnedObject() else 0n
    member _.ArgumentSlots = argumentSlots
    member _.CallableSignature index =
        if uint index >= uint signatures.Length then invalidArg (nameof index) "Invalid function index"
        let signature = signatures.[index]
        if signature.Arity < 0 then invalidArg (nameof index) "Function is not exposed"
        signature
    member _.TableLength = exposedSlots.Length
    member _.TableFunction index =
        if uint index >= uint exposedSlots.Length then raise (WasmTrap Trap.TableBounds)
        exposedSlots.[index]
    member _.ExportedMemoryBytes = exportedMemoryBytes

    member _.AddReference() =
        lock sync (fun () ->
            if references = 0 then invalidOp "Compiled WebAssembly code is disposed"
            references <- references + 1)

    member _.Release() =
        lock sync (fun () ->
            references <- references - 1
            if references = 0 then
                if tableHandle.IsAllocated then tableHandle.Free()
                Marshal.FreeHGlobal descriptors
                match region with Some r -> (r :> System.IDisposable).Dispose() | None -> ())

let private checkTrap reason =
    match reason with
    | 0L -> ()
    | TrapReason.OutOfBounds -> raise (WasmTrap Trap.OutOfBounds)
    | TrapReason.FuelExhausted -> raise (WasmTrap Trap.FuelExhausted)
    | TrapReason.Unreachable -> raise (WasmTrap Trap.Unreachable)
    | TrapReason.DivideByZero -> raise (WasmTrap Trap.DivideByZero)
    | TrapReason.IntegerOverflow -> raise (WasmTrap Trap.IntegerOverflow)
    | TrapReason.TableBounds -> raise (WasmTrap Trap.TableBounds)
    | TrapReason.NullElement -> raise (WasmTrap Trap.NullElement)
    | TrapReason.SignatureMismatch -> raise (WasmTrap Trap.SignatureMismatch)
    | TrapReason.InvalidConversion -> raise (WasmTrap Trap.InvalidConversion)
    | TrapReason.CallDepth -> raise (WasmTrap Trap.CallDepth)
    | _ -> invalidOp (sprintf "Unexpected native WebAssembly trap %d" reason)

let private noBacking () : struct (nativeint * int) voption = ValueNone

/// A borrowed backing is supplied only to initialization and to each native
/// invocation. It may move between them; this instance never owns its address.
type ValidatedInstance internal (code: CompiledCode, initialBacking: struct (nativeint * int) voption,
                                 callback: (int -> int32[] -> int64) option) =
    let borrowed = initialBacking.IsSome
    let contextSize = Js.IR.RuntimeContextLayout.ContextSize
    let heapSize = 4096
    let sync = obj()
    let mutable allocation = nativeint 0
    let mutable context = nativeint 0
    let mutable ownedMemory = nativeint 0
    let mutable globals = nativeint 0
    let mutable bridge: CompiledFunc = null
    let mutable currentBacking = noBacking
    let mutable callbackError: exn = null
    let mutable active = 0
    let mutable disposed = false
    let lengthSlot () = context + nativeint WasmEngine.ToIR.InstanceLayout.MemoryLengthOffset
    let currentBytes () = int (Marshal.ReadInt64(lengthSlot ()))
    let checkBorrowedMemory (words: nativeint) length expected =
        if code.ExportedMemoryBytes.IsNone then invalidOp "Only exported memory can use borrowed storage"
        if length <> expected then invalidArg (nameof length) "Incorrect Wasm memory backing length"
        if words = 0n && length <> 0 then nullArg (nameof words)
    let memorySlot () = context + nativeint InstanceLayout.MemoryOffset
    let bindBacking () =
        match currentBacking () with
        | ValueNone when not borrowed -> ()
        | ValueSome(struct (words, length)) when borrowed ->
            checkBorrowedMemory words length (currentBytes ())
            Marshal.WriteInt64(memorySlot (), int64 words)
        | _ -> invalidOp "Wasm instance backing does not match invocation"

    // The stack slots referenced by this context belong to the current entry.
    // No exception may cross the generated code, including a failed refresh.
    let invokeImport (host: int -> int32[] -> int64) (ctx: nativeint) =
        try
            let args = Marshal.ReadIntPtr(ctx, InstanceLayout.ArgsOffset)
            let index = int (Marshal.ReadInt64(args))
            let struct (_, _, arity, _) = code.ImportAt(index)
            let argv = if arity = 0 then Array.empty else Array.zeroCreate<int32> arity
            for i = 0 to arity - 1 do
                argv.[i] <- Marshal.ReadInt32(args, (i + 1) * 8)
            if borrowed then Marshal.WriteInt64(memorySlot (), 0L)
            let parent = ImportChain.Context
            ImportChain.Context <- ctx
            try
                let result = host index argv
                bindBacking ()
                result
            finally
                ImportChain.Context <- parent
        with error ->
            callbackError <- error
            Marshal.WriteInt32(Marshal.ReadIntPtr(ctx, InstanceLayout.TrapOffset), int TrapReason.ImportFailure)
            0L

    let release () =
        bridge <- null
        if ownedMemory <> 0n then Marshal.FreeHGlobal ownedMemory
        if globals <> 0n then Marshal.FreeHGlobal globals
        Marshal.FreeHGlobal allocation
        code.Release()

    do
        if code.ImportCount > 0 then
            match callback with
            | Some host when not (isNull (box host)) -> bridge <- CompiledFunc(invokeImport host)
            | _ -> invalidArg (nameof callback) "WebAssembly function imports require a callback"
        if not code.TableFits then raise (WasmTrap Trap.TableBounds)
        if not code.DataFits then raise (WasmTrap Trap.OutOfBounds)
        match initialBacking with
        | ValueSome(struct (words, length)) -> checkBorrowedMemory words length code.InitialMemoryBytes
        | ValueNone -> ()

    do
        try
            allocation <- Marshal.AllocHGlobal(WasmEngine.ToIR.InstanceLayout.PrefixSize + contextSize + heapSize)
            context <- allocation + nativeint WasmEngine.ToIR.InstanceLayout.PrefixSize
            if not borrowed && code.OwnedMemoryBytes <> 0 then
                // Zero the reserve once: growth only exposes a previously inaccessible suffix.
                ownedMemory <- Marshal.AllocHGlobal(code.OwnedMemoryBytes)
                NativeMemory.Clear(ownedMemory.ToPointer(), unativeint code.OwnedMemoryBytes)
            if code.InitialGlobals.Length <> 0 then
                globals <- Marshal.AllocHGlobal(code.InitialGlobals.Length * 8)
            NativeMemory.Clear(allocation.ToPointer(), unativeint (WasmEngine.ToIR.InstanceLayout.PrefixSize + contextSize + heapSize))
            for i = 0 to code.InitialGlobals.Length - 1 do
                Marshal.WriteInt64(globals + nativeint (i * 8), code.InitialGlobals.[i])
            if code.ExportedMemoryBytes.IsSome then
                let words = match initialBacking with ValueSome(struct (p, _)) -> p | ValueNone -> ownedMemory
                for offset, payload in code.InitialData do
                    let segment = words + nativeint offset * nativeint sizeof<int32>
                    for i = 0 to payload.Length - 1 do
                        Marshal.WriteInt32(segment, i * sizeof<int32>, (int payload.[i] <<< 3) ||| int Tag.Smi)
            else
                for offset, payload in code.InitialData do
                    if payload.Length <> 0 then
                        Marshal.Copy(payload, 0, ownedMemory + nativeint offset, payload.Length)
            let heap = context + nativeint contextSize
            Marshal.WriteInt64(context + nativeint Js.IR.JitConvention.Context.AllocPtr, int64 heap)
            Marshal.WriteInt64(context + nativeint Js.IR.JitConvention.Context.AllocEnd, int64 (heap + nativeint heapSize))
            Marshal.WriteInt64(context + nativeint Js.IR.JitConvention.Context.HeapBase, int64 heap)
            Marshal.WriteInt64(context + nativeint WasmEngine.ToIR.InstanceLayout.MemoryOffset, int64 ownedMemory)
            Marshal.WriteInt64(lengthSlot (), int64 code.InitialMemoryBytes)
            if not (isNull bridge) then
                Marshal.WriteIntPtr(context, InstanceLayout.ImportBridgeOffset, Marshal.GetFunctionPointerForDelegate(bridge))
            Marshal.WriteInt64(context + nativeint WasmEngine.ToIR.InstanceLayout.GlobalsOffset, int64 globals)
            Marshal.WriteInt64(context + nativeint WasmEngine.ToIR.InstanceLayout.TableOffset, int64 code.TablePointer)
            Marshal.WriteIntPtr(context, InstanceLayout.LinkTableOffset, code.Descriptors)
        with _ ->
            if globals <> nativeint 0 then Marshal.FreeHGlobal globals
            if ownedMemory <> nativeint 0 then Marshal.FreeHGlobal ownedMemory
            if allocation <> nativeint 0 then Marshal.FreeHGlobal allocation
            reraise()

    member _.Exports = Array.copy code.Exports
    member _.CallableSignature(index: int) = code.CallableSignature index
    member _.TableLength = code.TableLength
    member _.TableFunction(index: int) = code.TableFunction index

    /// Preflight before allocating a JS replacement. Only the checked logical size
    /// is shared with native code; neither a JS object nor a payload address is retained.
    member _.BorrowedGrowTarget(deltaPages: int) =
        lock sync (fun () ->
            if disposed || not borrowed then -1
            else
                let pages = currentBytes () >>> 16
                if deltaPages < 0 || deltaPages > (code.MemoryCapacityBytes >>> 16) - pages then -1
                else pages + deltaPages)

    /// Both pointers are freshly borrowed raw payloads, one int32 per byte.
    /// A fresh buffer's suffix already reads as zero. Even grow(0) copies to a
    /// different backing; do not replay active data segments over user writes.
    member _.ReplaceBorrowedMemory(oldWords: nativeint, oldLength: int, newWords: nativeint, newLength: int) =
        lock sync (fun () ->
            if disposed || not borrowed || oldLength <> currentBytes () || newLength < oldLength
               || newLength > code.MemoryCapacityBytes || (newLength &&& 65535) <> 0
               || oldWords = newWords || (oldLength <> 0 && oldWords = 0n) || (newLength <> 0 && newWords = 0n) then -1
            else
                if oldLength <> 0 then
                    NativeMemory.Copy(oldWords.ToPointer(), newWords.ToPointer(), unativeint (oldLength * sizeof<int32>))
                Marshal.WriteInt64(lengthSlot (), int64 newLength)
                oldLength >>> 16)

    /// Resolve the current backing on entry and again after every host call.
    /// No address from a suspended native activation is ever restored.
    /// Each slot holds the native bits of the corresponding Wasm parameter.
    member _.Invoke(index: int, values: int64[], refresh: unit -> struct (nativeint * int) voption) : int64 =
        lock sync (fun () ->
            if disposed then raise (System.ObjectDisposedException(nameof ValidatedInstance))
            if isNull values then nullArg (nameof values)
            let signature = code.CallableSignature index
            if values.Length <> signature.Arity then
                invalidArg (nameof values) "Incorrect WebAssembly function arity"
            // Both host dispatch and lowered imports use this invocation's
            // bounded scratch area. A nested entry cannot overwrite its caller.
            let trap = NativePtr.stackalloc<int64> (1 + code.ArgumentSlots) |> NativePtr.toNativeInt
            let args = trap + 8n
            Marshal.WriteInt64(args, int64 index)
            Marshal.Copy(values, 0, args + 8n, values.Length)
            Marshal.WriteInt64(trap, 0L)
            let parent = ImportChain.Context
            let previousArgs = Marshal.ReadIntPtr(context, InstanceLayout.ArgsOffset)
            let previousTrap = Marshal.ReadIntPtr(context, InstanceLayout.TrapOffset)
            let previousDepth = Marshal.ReadInt64(context, InstanceLayout.DepthOffset)
            let previousRefresh = currentBacking
            let previousError = callbackError
            let budget = if parent = 0n then DocumentBudget.Current else null
            if parent = 0n then
                let struct (fuel, work) = if isNull budget then struct (100000L, 100000L) else budget.Borrow()
                Marshal.WriteInt64(context, InstanceLayout.FuelOffset, fuel)
                Marshal.WriteInt64(context, InstanceLayout.WorkOffset, work)
                Marshal.WriteInt64(context, InstanceLayout.DepthOffset, 32L)
            elif context <> parent then
                let inheritSlot offset = Marshal.WriteInt64(context, offset, Marshal.ReadInt64(parent, offset))
                inheritSlot InstanceLayout.FuelOffset
                inheritSlot InstanceLayout.WorkOffset
                inheritSlot InstanceLayout.DepthOffset
            Marshal.WriteIntPtr(context, InstanceLayout.ArgsOffset, args)
            Marshal.WriteIntPtr(context, InstanceLayout.TrapOffset, trap)
            callbackError <- null
            currentBacking <- refresh
            active <- active + 1
            try
                bindBacking ()
                let result = (code.Entry index).Invoke(context)
                System.GC.KeepAlive(bridge)
                if not (isNull callbackError) then
                    System.Runtime.ExceptionServices.ExceptionDispatchInfo.Throw(callbackError)
                checkTrap (Marshal.ReadInt64(trap))
                if signature.ReturnsI32 then int64 (int32 result) else result
            finally
                if parent <> 0n && context <> parent then
                    // Return only the unspent work/fuel, including on trap. The
                    // parent's depth allowance is lexical, not a consumable pool.
                    Marshal.WriteInt64(parent, InstanceLayout.FuelOffset, Marshal.ReadInt64(context, InstanceLayout.FuelOffset))
                    Marshal.WriteInt64(parent, InstanceLayout.WorkOffset, Marshal.ReadInt64(context, InstanceLayout.WorkOffset))
                elif not (isNull budget) then
                    budget.Return(Marshal.ReadInt64(context, InstanceLayout.FuelOffset), Marshal.ReadInt64(context, InstanceLayout.WorkOffset))
                Marshal.WriteInt64(context, InstanceLayout.DepthOffset, previousDepth)
                Marshal.WriteIntPtr(context, InstanceLayout.ArgsOffset, previousArgs)
                Marshal.WriteIntPtr(context, InstanceLayout.TrapOffset, previousTrap)
                if borrowed then Marshal.WriteInt64(memorySlot (), 0L)
                currentBacking <- previousRefresh
                callbackError <- previousError
                active <- active - 1
                if disposed && active = 0 then release ())

    member this.Invoke(index: int, values: int64[]) = this.Invoke(index, values, noBacking)

    /// words points to byteLength consecutive int32 slots, one per logical Wasm byte.
    member this.Invoke(index: int, values: int64[], words: nativeint, byteLength: int) =
        if code.ImportCount <> 0 then invalidOp "Imported calls require a refreshable Wasm memory backing"
        this.Invoke(index, values, fun () -> ValueSome(struct (words, byteLength)))

    interface System.IDisposable with
        member _.Dispose() =
            lock sync (fun () ->
                if not disposed then
                    disposed <- true
                    if active = 0 then release ())

/// Compile a validated module once. Disposing this wrapper prevents new
/// instances, but code remains executable until its last instance is disposed.
type CompiledModule(validated: WasmEngine.Validation.ValidatedModule) =
    let code =
        if isNull (box validated) then nullArg (nameof validated)
        let module' = WasmEngine.Validation.moduleAst validated
        let types = List.toArray module'.Types
        let initialMemoryBytes =
            match module'.Memories with
            | [] -> 0
            | memory :: _ -> memory.Min * 65536
        let exports = WasmEngine.Validation.exports validated
        let imports =
            module'.Imports
            |> List.map (fun import ->
                match import.Desc with
                | Wasm.ImportFunc typeIndex ->
                    let signature = types.[typeIndex]
                    let result = match signature.Results with [] -> ValueNone | t :: _ -> ValueSome t
                    struct (import.Module, import.Name, signature.Params.Length, result)
                | _ -> invalidOp "Validated WebAssembly import is not a function")
            |> List.toArray
        let memoryCapacityBytes =
            if validated.UsesMemoryGrow || Array.exists (function ExportDescriptor.Memory _ -> true | _ -> false) exports
            then memoryMaxPages validated * 65536
            else initialMemoryBytes
        let initialGlobals =
            module'.Globals
            |> List.map (fun global' ->
                match global'.Init with
                | [Wasm.I32Const value] -> int64 value
                | _ -> invalidOp "Validated WebAssembly global has an unsupported initializer")
            |> List.toArray
        let initialData =
            module'.Data
            |> List.map (fun segment ->
                match segment.Offset with
                | [Wasm.I32Const offset] -> uint64 (uint32 offset), segment.Init
                | _ -> invalidOp "Validated WebAssembly data has an unsupported offset")
            |> List.toArray
        let canonical = canonicalTypeIds types
        let typeIds = [| for import in module'.Imports do
                             match import.Desc with
                             | Wasm.ImportFunc t -> yield canonical.[t]
                             | _ -> invalidOp "Expected validated function import"
                         for t in module'.Functions do yield canonical.[t] |]
        let builtins, linkAddr, importAddr =
            if typeIds.Length = 0 then BuiltinRegistry.empty, 0L, 0L
            else
                let _, registry, link, bridge = checkedBuiltins.Value
                registry, link, bridge
        let chunks, size =
            if profileCheckedCompilation then checkedUnits true builtins linkAddr importAddr types typeIds validated
            else checkedUnits false builtins linkAddr importAddr types typeIds validated
        let entries = Array.zeroCreate<CompiledFunc> typeIds.Length
        let region = if size = 0 then None else Some(new Js.Asm.Memory.DualMappedRegion(size))
        let mutable descriptors = 0n
        try
            match region with
            | None -> ()
            | Some mapping ->
                descriptors <- Marshal.AllocHGlobal(typeIds.Length * 16)
                for i = 0 to chunks.Length - 1 do
                    let struct (bytes, body, main) = chunks.[i]
                    let baseAddr = mapping.Write bytes
                    Marshal.WriteIntPtr(descriptors, i * 16, baseAddr + nativeint body)
                    Marshal.WriteInt64(descriptors, i * 16 + 8, int64 typeIds.[i])
                    if validated.CallableSignatures.[i].Arity >= 0 then
                        entries.[i] <- Marshal.GetDelegateForFunctionPointer<CompiledFunc>(baseAddr + nativeint main)
            CompiledCode(region, descriptors, entries, exports, validated.CallableSignatures, imports,
                         initialMemoryBytes, memoryCapacityBytes, initialGlobals, initialData, WasmEngine.Validation.initialTable validated)
        with _ ->
            Marshal.FreeHGlobal descriptors
            match region with Some r -> (r :> System.IDisposable).Dispose() | None -> ()
            reraise()
    let sync = obj()
    let mutable disposed = false

    member _.ExportCount = code.Exports.Length
    member _.ExportAt(index: int) = code.Exports.[index]
    member _.ImportCount = code.ImportCount
    member _.ImportAt(index: int) = code.ImportAt(index)
    member _.ExportedMemoryBytes = code.ExportedMemoryBytes
    member _.OwnedMemoryBytes = code.OwnedMemoryBytes

    member private _.InstantiateCore(backing, callback) : ValidatedInstance =
        lock sync (fun () ->
            if disposed then raise (System.ObjectDisposedException(nameof CompiledModule))
            code.AddReference()
            try new ValidatedInstance(code, backing, callback)
            with _ ->
                code.Release()
                reraise())

    member this.Instantiate() = this.InstantiateCore(ValueNone, None)
    member this.Instantiate(callback: int -> int32[] -> int64) = this.InstantiateCore(ValueNone, Some callback)

    /// Initialize active segments in a fresh, zeroed JS backing store. byteLength
    /// is the number of int32 slots, not the physical size of the allocation.
    member this.Instantiate(words: nativeint, byteLength: int) =
        this.InstantiateCore(ValueSome(struct (words, byteLength)), None)
    member this.Instantiate(words: nativeint, byteLength: int, callback: int -> int32[] -> int64) =
        this.InstantiateCore(ValueSome(struct (words, byteLength)), Some callback)

    interface System.IDisposable with
        member _.Dispose() =
            lock sync (fun () ->
                if not disposed then
                    disposed <- true
                    code.Release())

/// Get exported function names and indices from parsed WASM bytes
let getExports (wasmBytes: byte[]) : (string * int) list =
    let wasmModule = parse wasmBytes
    wasmModule.Exports
    |> List.choose (fun e ->
        match e.Desc with
        | Wasm.ExportFunc i -> Some (e.Name, i)
        | _ -> None)

/// Get function type info: maps funcIdx → FuncType for all defined functions
let getFuncTypes (wasmBytes: byte[]) : Map<int, Wasm.FuncType> =
    let wasmModule = parse wasmBytes
    let numImported = wasmModule.Imports |> List.filter (fun i -> match i.Desc with | Wasm.ImportFunc _ -> true | _ -> false) |> List.length
    wasmModule.Functions
    |> List.mapi (fun i typeIdx ->
        let funcIdx = numImported + i
        let funcType = wasmModule.Types.[typeIdx]
        (funcIdx, funcType))
    |> Map.ofList

/// Get memory requirements from parsed WASM bytes (initial pages)
let getMemoryPages (wasmBytes: byte[]) : int =
    let wasmModule = parse wasmBytes
    match wasmModule.Memories with
    | [] -> 0
    | mem :: _ -> mem.Min

/// Compile WASM file to executable function
let compileWasmFile (jit: JitCompiler) (path: string) (memPtr: int64) : CompiledFunc =
    let bytes = System.IO.File.ReadAllBytes(path)
    compileWasm jit bytes memPtr

// ============================================================================
// Execution
// ============================================================================

/// Run a compiled WASM function with the given context pointer
/// The caller must provide the JS RuntimeContext pointer (e.g. from Js.Runtime.Context.contextPtr)
let run (func: CompiledFunc) (contextPtr: nativeint) : int64 =
    func.Invoke(contextPtr)

// ============================================================================
// Debugging Utilities
// ============================================================================

/// Dump parsed WASM module info
let dumpModule (m: Wasm.Module) =
    printfn "WASM Module:"
    printfn "  Types: %d" m.Types.Length
    printfn "  Imports: %d" m.Imports.Length
    printfn "  Functions: %d" m.Functions.Length
    printfn "  Tables: %d" m.Tables.Length
    printfn "  Memories: %d" m.Memories.Length
    printfn "  Globals: %d" m.Globals.Length
    printfn "  Exports: %d" m.Exports.Length
    printfn "  Code: %d functions" m.Code.Length
    printfn "  Data: %d segments" m.Data.Length
    printfn ""

    printfn "Types:"
    for i, t in List.indexed m.Types do
        let ps = t.Params |> List.map (sprintf "%A") |> String.concat ", "
        let rs = t.Results |> List.map (sprintf "%A") |> String.concat ", "
        printfn "  [%d] (%s) -> (%s)" i ps rs

    printfn ""
    printfn "Exports:"
    for e in m.Exports do
        match e.Desc with
        | Wasm.ExportFunc i -> printfn "  %s -> func[%d]" e.Name i
        | Wasm.ExportTable i -> printfn "  %s -> table[%d]" e.Name i
        | Wasm.ExportMem i -> printfn "  %s -> memory[%d]" e.Name i
        | Wasm.ExportGlobal i -> printfn "  %s -> global[%d]" e.Name i

    printfn ""
    printfn "Functions:"
    for i, code in List.indexed m.Code do
        let numLocals = code.Locals |> List.sumBy (fun l -> l.Count)
        printfn "  [%d] type[%d], %d locals, %d instructions"
            i code.TypeIdx numLocals code.Body.Length

/// Dump IR module
let dumpIR (prog: HL.Module) =
    printfn "IR Module:"
    printfn "Main:"
    printfn "  %s" (HL.prettyPrint prog.Main)
