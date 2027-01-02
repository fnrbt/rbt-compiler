/// Standalone two-semispace Cheney copying runtime with no JavaScript
/// runtime dependency and no write-barrier / card-table requirements.
///
/// Designed for compact heaps and standalone consumers executing `LowIR` or
/// front-end programs directly under `GcPolicy.semispaceCheney`.
module Js.Runtime.SemispaceRuntime

#nowarn "9"

open System
open System.Collections.Generic
open System.Runtime.InteropServices
open Microsoft.FSharp.NativeInterop
open Js.IR.Types
open Js.IR.CompileTarget
open Js.IR.RuntimeContextLayout
open Js.IR.JitConvention

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private EntryDelegate = delegate of nativeint -> int64

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private GcTrampolineDelegate = delegate of int64 * int64 -> int64

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private HeapExhaustedDelegate = delegate of int64 * int64 -> unit

let inline private align8 (n: int) = (n + 7) &&& ~~~7

let inline private readI64 (addr: int64) : int64 =
    Marshal.ReadInt64(nativeint addr)

let inline private writeI64 (addr: int64) (v: int64) =
    Marshal.WriteInt64(nativeint addr, v)

let inline private readU32 (addr: int64) : uint32 =
    uint32 (Marshal.ReadInt32(nativeint addr))

let inline private writeU32 (addr: int64) (v: uint32) =
    Marshal.WriteInt32(nativeint addr, int32 v)

/// Portable, JS-free execution runtime backed by two equal-sized Cheney
/// semispaces and the compiler's exact safepoint stack maps.
///
/// `literals` (optional): a permanent literal area, copied to heap offset 8 (right after the null
/// offset) before the semispaces, the layout an AOT image's `__rbt_heap_literals` blob has (its
/// objects' values are `8 + position`; AotFrontDoor.LiteralPool with area offset 8). The collector
/// copies only objects inside from-space, so literals never move; they must hold no references.
type SemispaceRuntime(semispaceBytes: int, ?poisonOldSpace: bool, ?literals: byte[]) =
    let spaceSize = max 4096 ((semispaceBytes + 4095) &&& ~~~4095)
    let poison = defaultArg poisonOldSpace false
    let literalBytes = defaultArg literals [||]
    let literalAreaBytes = if literalBytes.Length = 0 then 0 else (8 + literalBytes.Length + 4095) &&& ~~~4095
    // The native builtins read the collection epoch from the native host prefix.
    let totalBytes = NativeHostLayout.NativeHost.Size + Context.size + literalAreaBytes + spaceSize * 2
    let rawMem = NativeMemory.AlignedAlloc(unativeint totalBytes, 4096un)
    let mutable disposed = false

    let ctxAddr = int64 (NativePtr.toNativeInt (NativePtr.ofVoidPtr<byte> rawMem)) + int64 NativeHostLayout.NativeHost.Size
    let heapBase = ctxAddr + int64 Context.size
    let space0 = heapBase + int64 literalAreaBytes
    let space1 = space0 + int64 spaceSize

    let rootHandles = ResizeArray<int64>()
    let mutable collectionCount = 0
    let mutable liveBytesAfterLastGc = 0L
    let mutable postCollectionHook : (int64 -> int64 -> unit) option = None

    let readCtx offset = readI64 (ctxAddr + int64 offset)
    let writeCtx offset value = writeI64 (ctxAddr + int64 offset) value

    let initContext () =
        NativeMemory.Clear(rawMem, unativeint totalBytes)
        if literalBytes.Length > 0 then
            Marshal.Copy(literalBytes, 0, nativeint (heapBase + 8L), literalBytes.Length)
        // Reserve offset 0 for null (inside the literal area when there is one).
        let firstAlloc = if space0 = heapBase then space0 + 8L else space0
        writeCtx Context.AllocPtr firstAlloc
        writeCtx Context.AllocEnd (space0 + int64 spaceSize)
        writeCtx Context.HeapBase heapBase
        writeCtx Context.YoungFromBase space0
        writeCtx Context.YoungToBase space1
        writeCtx Context.YoungSize (int64 spaceSize)
        writeCtx Context.YoungLimit (int64 (spaceSize * 2))
        writeCtx Context.OldGenBase 0L
        writeCtx Context.OldAllocPtr 0L
        writeCtx Context.OldGenEnd 0L
        writeCtx Context.GcRootSpillBase 0L
        writeCtx Context.GcRootSpillCount 0L
        writeCtx Context.EntryRBP 0L

    let mutable trampolineDel : GcTrampolineDelegate = Unchecked.defaultof<_>
    let mutable exhaustedDel : HeapExhaustedDelegate = Unchecked.defaultof<_>
    let mutable trampolinePin : GCHandle = Unchecked.defaultof<_>
    let mutable exhaustedPin : GCHandle = Unchecked.defaultof<_>

    let objectSizeAt (objAddr: int64) (hdr: uint32) : int =
        let tag = int64 (hdr &&& 0xFFu)
        if tag = HeapTag.Number then
            HeapNumber.size
        elif tag = HeapTag.String then
            let chars = int (hdr >>> 8)
            align8 (4 + chars * 2)
        elif tag = HeapTag.Function then
            let slots = int (hdr >>> 16)
            align8 (4 + slots * 4)
        elif tag = HeapTag.Array then
            let smallLen = int (hdr >>> 16)
            if smallLen = 0xFFFF then
                let cap = int (readU32 (objAddr + 8L))
                align8 (16 + cap * 4)
            else
                let comp = int64 (readU32 (objAddr + 4L))
                let cap =
                    if (comp &&& 7L) = 1L then int (comp >>> 3)
                    else smallLen
                align8 (8 + (max smallLen cap) * 4)
        elif tag = HeapTag.Symbol then
            let count = int (hdr >>> 16)
            if count <= 1 then 8 else align8 (4 + count * 4)
        elif tag = HeapTag.FSharpAggregate then
            let gcSlots = int (hdr >>> 16)
            align8 (4 + gcSlots * 4)
        elif tag = HeapTag.SlotsBlock then
            let cap = int (readU32 (objAddr + 4L))
            align8 (8 + cap * 4)
        elif tag = HeapTag.BytesBlock then
            let len = int (readU32 (objAddr + 4L))
            let elemWidth = int ((hdr >>> 8) &&& 0xFFu)
            align8 (8 + len * elemWidth)
        else
            failwithf "SemispaceRuntime: unsupported heap tag %d at 0x%X (hdr=0x%X)" tag objAddr hdr

    let runCheneyCollection (_stackTop: int64) (_stackBottom: int64) : int64 =
        let fromBase = readCtx Context.YoungFromBase
        let toBase = readCtx Context.YoungToBase
        let sSize = readCtx Context.YoungSize
        let fromEnd = fromBase + sSize
        let toEnd = toBase + sSize

        if poison then
            // Ensure destination semispace is freshly writable / cleared before evacuation.
            NativeMemory.Clear(nativeint toBase |> NativeInterop.NativePtr.ofNativeInt<byte> |> NativeInterop.NativePtr.toVoidPtr, unativeint sSize)

        let toStart = if toBase = heapBase then toBase + 8L else toBase
        let mutable scan = toStart
        let mutable free = toStart

        let copyOrForward (taggedVal: int64) : int64 =
            if taggedVal = 0L || (taggedVal &&& 7L) <> 0L then
                taggedVal
            else
                let ref32 = int64 (uint32 taggedVal)
                let objAddr = heapBase + ref32
                if objAddr < fromBase || objAddr >= fromEnd then
                    taggedVal
                else
                    let hdr = readU32 objAddr
                    if int64 (hdr &&& 0xFFu) = HeapTag.Forwarded then
                        int64 (readU32 (objAddr + 4L))
                    else
                        let size = objectSizeAt objAddr hdr
                        if free + int64 size > toEnd then
                            failwithf "SemispaceRuntime: out of semispace memory (%d bytes needed, %d free)" size (toEnd - free)
                        Buffer.MemoryCopy(
                            nativeint objAddr |> NativeInterop.NativePtr.ofNativeInt<byte> |> NativeInterop.NativePtr.toVoidPtr,
                            nativeint free |> NativeInterop.NativePtr.ofNativeInt<byte> |> NativeInterop.NativePtr.toVoidPtr,
                            int64 size,
                            int64 size)
                        let newRef = uint32 (free - heapBase)
                        writeU32 objAddr (uint32 HeapTag.Forwarded)
                        writeU32 (objAddr + 4L) newRef
                        free <- free + int64 size
                        int64 newRef

        let rewriteRoot64 (addr: int64) =
            let oldVal = readI64 addr
            let newVal = copyOrForward oldVal
            if newVal <> oldVal then writeI64 addr newVal

        let rewriteSlot32 (addr: int64) =
            let oldVal = int64 (readU32 addr)
            let newVal = copyOrForward oldVal
            if newVal <> oldVal then writeU32 addr (uint32 newVal)

        // 1. Scan host-pinned root slots.
        for i = 0 to rootHandles.Count - 1 do
            rootHandles.[i] <- copyOrForward rootHandles.[i]

        // 2. Scan fixed context roots.
        rewriteRoot64 (ctxAddr + 192L) // ExceptionValue
        rewriteRoot64 (ctxAddr + EmbedderStateRoot)
        rewriteRoot64 (ctxAddr + EmbedderModuleRoot)
        Js.IR.TierTransferCore.visitActiveRoots rewriteRoot64

        // 3. Walk linked JIT safepoint root frames (exact bitmap -1 and args-area -2 frames).
        let mutable node = readCtx Context.GcRootSpillBase
        while node <> 0L do
            let prev = readI64 node
            let kind = readI64 (node + 8L)
            let framePtr = readI64 (node + 16L)
            if kind = -1L then
                let baseOffset = readI64 (node + 24L)
                let slotCount = int (readI64 (node + 32L))
                let wordCount = int (readI64 (node + 40L))
                for wi = 0 to wordCount - 1 do
                    let mutable w = uint64 (readI64 (node + 48L + int64 (wi * 8)))
                    while w <> 0UL do
                        let bit = System.Numerics.BitOperations.TrailingZeroCount(w)
                        let slotIdx = wi * 64 + bit
                        if slotIdx < slotCount then
                            let slotAddr = framePtr + baseOffset - int64 (slotIdx * 8)
                            rewriteRoot64 slotAddr
                        w <- w &&& (w - 1UL)
            elif kind = -2L then
                let argCount = int (readI64 (node + 24L))
                rewriteRoot64 (framePtr + int64 Frame.thisSlot)
                for i = 0 to argCount - 1 do
                    rewriteRoot64 (framePtr + int64 (Frame.argSlot i))
            node <- prev

        // 4. Cheney breadth-first scan loop over copied objects in to-space.
        let mutable weak = 0u
        while scan < free do
            let hdr = readU32 scan
            let size = objectSizeAt scan hdr
            let tag = int64 (hdr &&& 0xFFu)
            if tag = HeapTag.Symbol then
                let count = int (hdr >>> 16)
                if count <= 1 then
                    rewriteSlot32 (scan + 4L)
                else
                    rewriteSlot32 (scan + 8L)
                    rewriteSlot32 (scan + 12L)
                    rewriteSlot32 (scan + 16L)
            elif tag = HeapTag.Function then
                let slots = int (hdr >>> 16)
                for i = 1 to slots - 1 do
                    rewriteSlot32 (scan + 4L + int64 (i * 4))
            elif tag = HeapTag.Array then
                let smallLen = int (hdr >>> 16)
                if smallLen = 0xFFFF then
                    let len = int (readU32 (scan + 4L))
                    rewriteSlot32 (scan + 12L)
                    for i = 0 to len - 1 do
                        rewriteSlot32 (scan + 16L + int64 (i * 4))
                else
                    rewriteSlot32 (scan + 4L)
                    for i = 0 to smallLen - 1 do
                        rewriteSlot32 (scan + 8L + int64 (i * 4))
            elif tag = HeapTag.FSharpAggregate then
                let fieldCount = (int (hdr >>> 16)) - 1
                let mask = readU32 (scan + 4L)
                if (hdr >>> 8) &&& 0xFFu = uint32 Js.QuoteLang.TypedPtr.Offsets.WeakRecordMagic then
                    // The first field (key) and last field (collector link) are
                    // excluded from the strong mask by heapRecordLayout.
                    writeU32 (scan + 4L * int64 (hdr >>> 16)) weak
                    weak <- uint32 (scan - heapBase)
                for i = 0 to fieldCount - 1 do
                    if mask = 0xFFFFFFFFu || ((mask >>> i) &&& 1u) <> 0u then
                        rewriteSlot32 (scan + 8L + int64 (i * 4))
            elif tag = HeapTag.SlotsBlock then
                let cap = int (readU32 (scan + 4L))
                for i = 0 to cap - 1 do
                    rewriteSlot32 (scan + 8L + int64 (i * 4))
            scan <- scan + int64 size

        // Update the identity table after all strong paths have been traced.
        while weak <> 0u do
            let entry = heapBase + int64 weak
            let link = entry + 4L * int64 (readU32 entry >>> 16)
            weak <- readU32 link
            writeU32 link 0u
            let key = readU32 (entry + 8L)
            let a = heapBase + int64 key
            if key <> 0u && key &&& 7u = 0u && a >= fromBase && a < fromEnd then
                let forwarded = int64 (readU32 a &&& 0xFFu) = HeapTag.Forwarded
                writeU32 (entry + 8L) (if forwarded then readU32 (a + 4L) else 0u)

        match postCollectionHook with
        | Some hook -> hook toStart free
        | None -> ()

        if poison then
            let span = Span<byte>(nativeint fromBase |> NativeInterop.NativePtr.ofNativeInt<byte> |> NativeInterop.NativePtr.toVoidPtr, int sSize)
            span.Fill(0xCCuy)

        writeCtx Context.YoungFromBase toBase
        writeCtx Context.YoungToBase fromBase
        writeCtx Context.AllocPtr free
        writeCtx Context.AllocEnd toEnd
        collectionCount <- collectionCount + 1
        writeCtx NativeHostLayout.NativeHost.GcCount (int64 collectionCount)
        liveBytesAfterLastGc <- free - toStart
        0L

    do
        initContext ()
        let tramp = GcTrampolineDelegate(fun top bottom -> runCheneyCollection top bottom)
        let exhausted = HeapExhaustedDelegate(fun reason aux ->
            failwithf "SemispaceRuntime: heap exhausted (reason=%d, aux=0x%X)" reason aux)
        trampolineDel <- tramp
        exhaustedDel <- exhausted
        trampolinePin <- GCHandle.Alloc(tramp)
        exhaustedPin <- GCHandle.Alloc(exhausted)

    member _.ContextAddress = ctxAddr
    member _.HeapBase = heapBase
    member _.SemispaceBytes = spaceSize
    member _.CollectionCount = collectionCount
    member _.LiveBytesAfterLastGc = liveBytesAfterLastGc
    member _.CurrentAllocOffset = readCtx Context.AllocPtr - heapBase

    member _.GcTrampolineAddress =
        int64 (Marshal.GetFunctionPointerForDelegate(trampolineDel))

    member _.HeapExhaustedAddress =
        int64 (Marshal.GetFunctionPointerForDelegate(exhaustedDel))

    member _.AddRoot(value: int64) : int =
        let idx = rootHandles.Count
        rootHandles.Add value
        idx

    member _.GetRoot(handle: int) : int64 = rootHandles.[handle]
    member _.SetRoot(handle: int, value: int64) = rootHandles.[handle] <- value

    member _.SetPostCollectionHook(hook: (int64 -> int64 -> unit) option) =
        postCollectionHook <- hook

    member _.ForEachLiveObject(startAddr: int64, endAddr: int64, visitor: int64 -> uint32 -> unit) =
        let mutable cur = startAddr
        while cur < endAddr do
            let hdr = readU32 cur
            let size = objectSizeAt cur hdr
            visitor cur hdr
            cur <- cur + int64 size

    member _.ForceCollect() =
        ignore (runCheneyCollection 0L 0L)

    /// Reset context entry pointers while preserving current semispace bounds.
    member _.PrepareForEntry() =
        writeCtx Context.GcRootSpillBase 0L
        writeCtx Context.GcRootSpillCount 0L
        writeCtx Context.EntryRBP 0L

    /// Invoke a compiled native entry point at `entryAddr` (taking `ctxAddr`).
    member this.RunEntry(entryAddr: nativeint) : int64 =
        this.PrepareForEntry()
        let del = Marshal.GetDelegateForFunctionPointer<EntryDelegate>(entryAddr)
        del.Invoke(nativeint ctxAddr)

    interface IDisposable with
        member _.Dispose() =
            if not disposed then
                disposed <- true
                if trampolinePin.IsAllocated then trampolinePin.Free()
                if exhaustedPin.IsAllocated then exhaustedPin.Free()
                NativeMemory.Free(rawMem)

let private compileAndRunWith
    (semispaceBytes: int)
    (poisonOldSpace: bool)
    (gcPolicy: GcPolicy option)
    (builtins: BuiltinRegistry)
    (jsCallConvention: bool)
    (funcTable: Js.Runtime.NativeFuncTable.NativeFuncTable option)
    (runtimeBuiltins: (Js.Asm.Jit.JitCompiler -> BuiltinRegistry -> BuiltinRegistry) option)
    (literals: byte[])
    (prog: Js.IR.LowIR.Program)
    : int64 * int * int64 =
    let policy = defaultArg gcPolicy GcPolicy.semispaceCheney
    let target = { Arch = Js.Asm.Target.current; Gc = policy; Link = JitAbsolute }
    use runtime = new SemispaceRuntime(semispaceBytes, poisonOldSpace, literals)
    use jit = new Js.Asm.Jit.JitCompiler(1024 * 1024)
    let savedGc = Js.IR.LowCodeGen.getGcTrampoline ()
    let savedExhausted = Js.IR.LowCodeGen.getHeapExhaustedHandler ()
    CompileTarget.withTarget target (fun () ->
        try
            Js.IR.LowCodeGen.setGcTrampoline runtime.GcTrampolineAddress
            Js.IR.LowCodeGen.setHeapExhaustedHandler runtime.HeapExhaustedAddress
            // Runtime builtins the program calls (e.g. NativeBuiltins.compileJit), compiled into
            // the same region with the same trampoline and handler as the program.
            let builtins =
                match runtimeBuiltins with
                | Some compile -> compile jit builtins
                | None -> builtins
            let code, sites, labels =
                Js.IR.LowCodeGen.compileProgramToBytesWithSites
                    (Js.Asm.Backend.current ())
                    builtins
                    prog
                    jsCallConvention
            let baseAddr = jit.WriteCodeWithSites(code, sites)
            match funcTable with
            | Some table -> Js.Runtime.NativeFuncTable.patchFromLabels table (int64 baseAddr) labels |> ignore
            | None -> ()
            let mainOffset = Map.find "<main>" labels
            let result = runtime.RunEntry(baseAddr + nativeint mainOffset)
            result, runtime.CollectionCount, runtime.LiveBytesAfterLastGc
        finally
            Js.IR.LowCodeGen.setGcTrampoline savedGc
            Js.IR.LowCodeGen.setHeapExhaustedHandler savedExhausted)

/// Compile and execute a `LowIR.Program` inside a fresh isolated `SemispaceRuntime`
/// using `GcPolicy.semispaceCheney` (or an explicit `GcPolicy` override).
let compileAndRun
    (semispaceBytes: int)
    (poisonOldSpace: bool)
    (gcPolicy: GcPolicy option)
    (builtins: BuiltinRegistry)
    (prog: Js.IR.LowIR.Program)
    : int64 * int * int64 =
    compileAndRunWith semispaceBytes poisonOldSpace gcPolicy builtins true None None [||] prog

/// Compile and run a program from a front end (for example the typed F# front end) natively:
/// functions use the direct native call ABI (`jsCallConvention = false`; the JS convention passes
/// arguments through the JS engine's argument area, which this runtime does not have), and
/// closure calls go through `funcTable`, which must have been installed while the program was
/// lowered (`NativeFuncTable.withLoweringHooks`). Its slots are patched once the code is placed.
let compileAndRunNative
    (semispaceBytes: int)
    (poisonOldSpace: bool)
    (gcPolicy: GcPolicy option)
    (builtins: BuiltinRegistry)
    (funcTable: Js.Runtime.NativeFuncTable.NativeFuncTable)
    (prog: Js.IR.LowIR.Program)
    : int64 * int * int64 =
    compileAndRunWith semispaceBytes poisonOldSpace gcPolicy builtins false (Some funcTable) None [||] prog

/// `compileAndRunNative` for a program that calls runtime builtins compiled at run time:
/// `runtimeBuiltins jit builtins` compiles them into the program's JIT region, under the same GC
/// trampoline and heap-exhausted handler, and returns the registry the program is compiled
/// against (for the JS-free runtime builtins: `NativeBuiltins.compileJit backend`).
let compileAndRunNativeWith
    (semispaceBytes: int)
    (poisonOldSpace: bool)
    (gcPolicy: GcPolicy option)
    (builtins: BuiltinRegistry)
    (runtimeBuiltins: Js.Asm.Jit.JitCompiler -> BuiltinRegistry -> BuiltinRegistry)
    (funcTable: Js.Runtime.NativeFuncTable.NativeFuncTable)
    (prog: Js.IR.LowIR.Program)
    : int64 * int * int64 =
    compileAndRunWith semispaceBytes poisonOldSpace gcPolicy builtins false (Some funcTable) (Some runtimeBuiltins) [||] prog

/// `compileAndRunNativeWith` for a program lowered with string literals in a literal area at heap
/// offset 8 (e.g. AotFrontDoor.LiteralPool(8L, ...)): `literals` is that area's bytes.
let compileAndRunNativeWithLiterals
    (semispaceBytes: int)
    (poisonOldSpace: bool)
    (gcPolicy: GcPolicy option)
    (builtins: BuiltinRegistry)
    (runtimeBuiltins: Js.Asm.Jit.JitCompiler -> BuiltinRegistry -> BuiltinRegistry)
    (literals: byte[])
    (funcTable: Js.Runtime.NativeFuncTable.NativeFuncTable)
    (prog: Js.IR.LowIR.Program)
    : int64 * int * int64 =
    compileAndRunWith semispaceBytes poisonOldSpace gcPolicy builtins false (Some funcTable) (Some runtimeBuiltins) literals prog
