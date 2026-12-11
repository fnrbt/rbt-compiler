/// JIT compiler runtime
module Js.Asm.Jit

open System
open System.Runtime.InteropServices
open System.Collections.Generic
open Js.Asm.Encoding
open Js.Asm.Memory

/// A read-only range of code mapped from a snapshot file (PROT_READ|PROT_EXEC,
/// MAP_PRIVATE, never written): the kernel shares its pages between every
/// process that maps the same file. `MappedLength` is page-rounded.
type SharedCodeImage =
    { ExecBase: nativeint
      Length: int
      MappedLength: int }

/// The preferred address of a fresh JIT's first segment. A snapshot records the
/// address its code was compiled at and is mapped there again (no relocation), so
/// every snapshot built by a fresh JIT asks for the same place.
[<Literal>]
let PreferredCodeBase = 0x560000000000L

/// Simple JIT compiler (W^X compliant via dual mapping)
type JitCompiler(regionSize: int, segmentSizes: (int * nativeint) list, sharedImages: SharedCodeImage list) =
    static let execIntervalCapacity = 65536
    // Keep generated-code interval metadata out of the 0x500... heap/stable-data
    // address family. fn_apply and indirect-call guards bake these addresses into
    // JIT code, so they must be stable across snapshot reloads, but they must not
    // sit near heap-relative values that generated code may accidentally treat as
    // ordinary JS object storage.
    static let execIntervalCountPtr = StableAlloc.allocFixed 0x530000000000L 8
    static let execIntervalTable = StableAlloc.allocFixed 0x530000100000L (execIntervalCapacity * 16)
    static let execIntervalSync = obj()
    /// rel32 operands written with a target outside emitted JIT code (inventory).
    static let mutable externalRel32Patches = 0
    static let codePatchTrace = Environment.GetEnvironmentVariable "JS_CODE_PATCH_TRACE" = "1"
    static let mutable execIntervalCount = 0
    static do Marshal.WriteInt64(execIntervalCountPtr, 0L)

    static let registerExecInterval (startAddr: int64) (byteLength: int) =
        if byteLength > 0 then
            lock execIntervalSync (fun () ->
                if execIntervalCount < execIntervalCapacity then
                    let slot = execIntervalTable + nativeint (execIntervalCount * 16)
                    Marshal.WriteInt64(slot, startAddr)
                    Marshal.WriteInt64(slot + nativeint 8, startAddr + int64 byteLength)
                    execIntervalCount <- execIntervalCount + 1
                    Marshal.WriteInt64(execIntervalCountPtr, int64 execIntervalCount))

    static let resetExecIntervals () =
        lock execIntervalSync (fun () ->
            execIntervalCount <- 0
            Marshal.WriteInt64(execIntervalCountPtr, 0L))

    let segments = ResizeArray<DualMappedRegion>()
    let shared = sharedImages |> List.toArray
    let syncRoot = obj()
    let mutable activeSegment = 0

    /// A region at `desired` when that address is free, else wherever the kernel puts it.
    let regionPreferring (size: int) (desired: int64) =
        if desired = 0L || not isLinux then new DualMappedRegion(size)
        else
            try new DualMappedRegion(size, nativeint desired)
            with _ -> new DualMappedRegion(size)

    let sharedContains (addr: int64) (length: int64) =
        shared
        |> Array.exists (fun img ->
            let first = int64 img.ExecBase
            addr >= first && addr + length <= first + int64 img.Length)

    do
        if List.isEmpty segmentSizes then
            segments.Add(regionPreferring regionSize PreferredCodeBase)
        else
            // Snapshot/restore path: a segment with a desired base must be mapped
            // there (DualMappedRegion fails otherwise); zero lets the kernel choose.
            for (sz, desiredBase) in segmentSizes do
                segments.Add(new DualMappedRegion(sz, desiredBase))
        activeSegment <- segments.Count - 1

    let ensureCapacity (neededBytes: int) =
        let cur = segments.[activeSegment]
        if cur.Position + neededBytes > cur.Size then
            let newSize = max regionSize neededBytes
            // Next to the full one, so rel32 calls between them stay in range.
            segments.Add(regionPreferring newSize (int64 cur.ExecPtr + int64 cur.Size))
            activeSegment <- segments.Count - 1

    let mutable printedBase = false
    let writeBlockSlice (code: byte[]) (length: int) : DualMappedRegion * int * nativeint =
        lock syncRoot (fun () ->
            ensureCapacity length
            let seg = segments.[activeSegment]
            if not printedBase then
                eprintfn "[jit-region] exec base = 0x%X" seg.ExecPtr
                printedBase <- true
            let startOffset = seg.Position
            let execAddr = seg.WriteSlice(code, length)
            registerExecInterval (int64 execAddr) length
            (seg, startOffset, execAddr))

    let writeBlock (code: byte[]) : DualMappedRegion * int * nativeint =
        writeBlockSlice code code.Length

    static member ExecIntervalTableAddress : nativeint = execIntervalTable
    static member ExecIntervalCountAddress : nativeint = execIntervalCountPtr
    static member RegisterExecInterval(startAddr: int64, byteLength: int) =
        registerExecInterval startAddr byteLength
    static member ResetExecIntervals() = resetExecIntervals ()
    /// Number of rel32 call/jump operands patched to a target outside JIT code.
    static member ExternalRel32PatchCount = externalRel32Patches

    /// Plain constructor: the first segment goes to PreferredCodeBase when it is free.
    new(regionSize: int) = new JitCompiler(regionSize, [], [])

    new(regionSize: int, segmentSizes: (int * nativeint) list) = new JitCompiler(regionSize, segmentSizes, [])

    /// Indirect-call guard base for codegen.
    /// Segmented code heaps are non-contiguous, so range guarding is disabled.
    member _.ExecBase : nativeint = nativeint 0

    /// Indirect-call guard size for codegen (0 disables range checks).
    member _.RegionSize : int = 0

    /// Enumerate all live segments (for snapshotting).  Each segment exposes
    /// its ExecPtr (load-time base for relocations) and current Position
    /// (size of the live byte range starting at WritePtr).
    member _.Segments : seq<DualMappedRegion> = segments :> seq<_>

    /// The read-only code images mapped from a snapshot file.
    member _.SharedImages : SharedCodeImage[] = shared

    /// Every range of emitted code, (exec address, used length): the shared images
    /// first, then the writable segments. A snapshot captures these.
    member _.CodeRanges : (nativeint * int)[] =
        lock syncRoot (fun () ->
            [| for img in shared do yield img.ExecBase, img.Length
               for seg in segments do yield seg.ExecPtr, seg.Position |])

    /// Return true when `addr` points into emitted executable code.
    member _.ContainsExecAddress(addr: int64) : bool =
        lock syncRoot (fun () ->
            let mutable found = sharedContains addr 1L
            let mutable i = 0
            while (not found) && i < segments.Count do
                let seg = segments.[i]
                let startAddr = int64 seg.ExecPtr
                let endAddr = startAddr + int64 seg.Position
                if addr >= startAddr && addr < endAddr then
                    found <- true
                i <- i + 1
            found)

    /// Write code bytes and return the executable address
    member _.WriteCode(code: byte[]) : nativeint =
        let (_, _, execAddr) = writeBlock code
        execAddr

    /// Patch emitted code by executable address, writing through the segment's RW mapping.
    member _.TryPatchExecAddress(execAddr: int64, bytes: byte[]) : bool =
        if codePatchTrace then
            eprintfn "[code-patch] %d bytes at 0x%X" bytes.Length execAddr
        if sharedContains execAddr 1L then
            // The shared image is never writable (W^X, and shared between processes).
            eprintfn "[jit] REFUSED: a %d-byte code patch at 0x%X lands in the read-only shared code image" bytes.Length execAddr
            false
        else
        lock syncRoot (fun () ->
            let mutable patched = false
            let mutable i = 0
            while (not patched) && i < segments.Count do
                let seg = segments.[i]
                let startAddr = int64 seg.ExecPtr
                let endAddr = startAddr + int64 seg.Position
                let patchEnd = execAddr + int64 bytes.Length
                if execAddr >= startAddr && patchEnd <= endAddr then
                    let offset = int (execAddr - startAddr)
                    seg.Patch(offset, bytes)
                    patched <- true
                i <- i + 1
            patched)

    /// Write a slice of code bytes with address patches (zero-copy patch writes)
    member this.WriteCodeSliceWithPatches(code: byte[], length: int, patches: System.Collections.Generic.IReadOnlyList<Js.Asm.StructuredAsm.AddrPatch>) : nativeint =
        let (seg, baseOffset, execAddr) = writeBlockSlice code length
        for i = 0 to patches.Count - 1 do
            let patch = patches.[i]
            match patch.Kind with
            | Js.Asm.StructuredAsm.Rel32Operand ->
                if not (this.ContainsExecAddress(patch.Target)) then
                    externalRel32Patches <- externalRel32Patches + 1
                let callSiteRip = int64 execAddr + int64 patch.Offset + 4L
                let rel32 = patch.Target - callSiteRip
                if rel32 < int64 System.Int32.MinValue || rel32 > int64 System.Int32.MaxValue then
                    failwithf "Direct call target too far: target=0x%X site=0x%X offset=%d exceeds +/-2GB" patch.Target callSiteRip rel32
                seg.PatchInt32(baseOffset + patch.Offset, int32 rel32)
            | Js.Asm.StructuredAsm.CallRaxSlot ->
                if this.ContainsExecAddress(patch.Target) then
                    let leaRip = int64 execAddr + int64 patch.Offset + 7L
                    let rel32 = patch.Target - leaRip
                    if rel32 >= int64 System.Int32.MinValue && rel32 <= int64 System.Int32.MaxValue then
                        let p = seg.WritePtr + nativeint (baseOffset + patch.Offset)
                        Marshal.WriteByte(p + 0n, 0x48uy)
                        Marshal.WriteByte(p + 1n, 0x8Duy)
                        Marshal.WriteByte(p + 2n, 0x05uy)
                        Marshal.WriteInt32(p + 3n, int32 rel32)
                        Marshal.WriteByte(p + 7n, 0xFFuy)
                        Marshal.WriteByte(p + 8n, 0xD0uy)
                        Marshal.WriteByte(p + 9n, 0x90uy)
                        Marshal.WriteByte(p + 10n, 0x90uy)
                        Marshal.WriteByte(p + 11n, 0x90uy)
            | Js.Asm.StructuredAsm.MovRegSlot reg ->
                if this.ContainsExecAddress(patch.Target) then
                    let leaRip = int64 execAddr + int64 patch.Offset + 7L
                    let rel32 = patch.Target - leaRip
                    if rel32 >= int64 System.Int32.MinValue && rel32 <= int64 System.Int32.MaxValue then
                        let p = seg.WritePtr + nativeint (baseOffset + patch.Offset)
                        Marshal.WriteByte(p + 0n, rex 1 (Reg.rexBit reg) 0 0)
                        Marshal.WriteByte(p + 1n, 0x8Duy)
                        Marshal.WriteByte(p + 2n, modrm 0b00 (Reg.low3 reg) 0b101)
                        Marshal.WriteInt32(p + 3n, int32 rel32)
                        Marshal.WriteByte(p + 7n, 0x90uy)
                        Marshal.WriteByte(p + 8n, 0x90uy)
                        Marshal.WriteByte(p + 9n, 0x90uy)
        execAddr

    /// Write code bytes with address patches (for direct calls)
    /// Patches are applied after loading: rel32 = target - (rip_after_call)
    member this.WriteCodeWithPatches(code: byte[], patches: Js.Asm.StructuredAsm.AddrPatch list) : nativeint =
        let patchArr = ResizeArray<Js.Asm.StructuredAsm.AddrPatch>(patches)
        this.WriteCodeSliceWithPatches(code, code.Length, patchArr)

    /// Compile code bytes and return a callable function
    member _.CompileRaw<'TDelegate when 'TDelegate :> Delegate>(code: byte[]) : 'TDelegate =
        let (_, _, addr) = writeBlock code
        createDelegate<'TDelegate> addr

    /// Compile using a CodeBuffer builder
    member this.Compile<'TDelegate when 'TDelegate :> Delegate>(builder: CodeBuffer -> unit) : 'TDelegate =
        let buf = CodeBuffer()
        builder buf
        this.CompileRaw<'TDelegate>(buf.ToArray())

    interface IDisposable with
        member _.Dispose() =
            lock syncRoot (fun () ->
                for seg in segments do
                    (seg :> IDisposable).Dispose()
                if not isWindows then
                    for img in shared do
                        Unix.munmap(img.ExecBase, unativeint img.MappedLength) |> ignore)
