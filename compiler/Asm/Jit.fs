/// JIT compiler runtime
module Js.Asm.Jit

open System
open System.Runtime.InteropServices
open System.Collections.Generic
open Js.Asm.Encoding
open Js.Asm.Memory

/// Simple JIT compiler (W^X compliant via dual mapping)
type JitCompiler(regionSize: int, segmentSizes: (int * nativeint) list) =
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
    let syncRoot = obj()
    let mutable activeSegment = 0

    do
        if List.isEmpty segmentSizes then
            segments.Add(new DualMappedRegion(regionSize))
        else
            // Snapshot/restore path: callers may pass a desired base for
            // fixed-address segments, but relocatable snapshots pass zero and
            // patch embedded JIT addresses after mapping.
            for (sz, desiredBase) in segmentSizes do
                segments.Add(new DualMappedRegion(sz, desiredBase))
        activeSegment <- segments.Count - 1

    let ensureCapacity (neededBytes: int) =
        let cur = segments.[activeSegment]
        if cur.Position + neededBytes > cur.Size then
            let newSize = max regionSize neededBytes
            segments.Add(new DualMappedRegion(newSize))
            activeSegment <- segments.Count - 1

    let mutable printedBase = false
    let writeBlock (code: byte[]) : DualMappedRegion * int * nativeint =
        lock syncRoot (fun () ->
            ensureCapacity code.Length
            let seg = segments.[activeSegment]
            if not printedBase then
                eprintfn "[jit-region] exec base = 0x%X" seg.ExecPtr
                printedBase <- true
            let startOffset = seg.Position
            let execAddr = seg.Write(code)
            registerExecInterval (int64 execAddr) code.Length
            (seg, startOffset, execAddr))

    static member ExecIntervalTableAddress : nativeint = execIntervalTable
    static member ExecIntervalCountAddress : nativeint = execIntervalCountPtr
    static member RegisterExecInterval(startAddr: int64, byteLength: int) =
        registerExecInterval startAddr byteLength
    static member ResetExecIntervals() = resetExecIntervals ()
    /// Number of rel32 call/jump operands patched to a target outside JIT code.
    static member ExternalRel32PatchCount = externalRel32Patches

    /// Plain constructor: kernel chooses the segment address.
    new(regionSize: int) = new JitCompiler(regionSize, [])

    /// Indirect-call guard base for codegen.
    /// Segmented code heaps are non-contiguous, so range guarding is disabled.
    member _.ExecBase : nativeint = nativeint 0

    /// Indirect-call guard size for codegen (0 disables range checks).
    member _.RegionSize : int = 0

    /// Enumerate all live segments (for snapshotting).  Each segment exposes
    /// its ExecPtr (load-time base for relocations) and current Position
    /// (size of the live byte range starting at WritePtr).
    member _.Segments : seq<DualMappedRegion> = segments :> seq<_>

    /// Return true when `addr` points into emitted executable code.
    member _.ContainsExecAddress(addr: int64) : bool =
        lock syncRoot (fun () ->
            let mutable found = false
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

    /// Write code bytes with address patches (for direct calls)
    /// Patches are applied after loading: rel32 = target - (rip_after_call)
    member this.WriteCodeWithPatches(code: byte[], patches: Js.Asm.StructuredAsm.AddrPatch list) : nativeint =
        let (seg, baseOffset, execAddr) = writeBlock code
        // Apply patches - patch through write view, addresses relative to exec view
        for patch in patches do
            match patch.Kind with
            | Js.Asm.StructuredAsm.Rel32Operand ->
                if not (this.ContainsExecAddress(patch.Target)) then
                    externalRel32Patches <- externalRel32Patches + 1
                let callSiteRip = int64 execAddr + int64 patch.Offset + 4L
                let rel32 = patch.Target - callSiteRip
                if rel32 < int64 System.Int32.MinValue || rel32 > int64 System.Int32.MaxValue then
                    failwithf "Direct call target too far: target=0x%X site=0x%X offset=%d exceeds +/-2GB" patch.Target callSiteRip rel32
                seg.Patch(baseOffset + patch.Offset, BitConverter.GetBytes(int32 rel32))
            | Js.Asm.StructuredAsm.CallRaxSlot ->
                if this.ContainsExecAddress(patch.Target) then
                    let leaRip = int64 execAddr + int64 patch.Offset + 7L
                    let rel32 = patch.Target - leaRip
                    if rel32 >= int64 System.Int32.MinValue && rel32 <= int64 System.Int32.MaxValue then
                        let bytes = Array.zeroCreate<byte> 12
                        bytes.[0] <- 0x48uy
                        bytes.[1] <- 0x8Duy
                        bytes.[2] <- 0x05uy
                        let disp = BitConverter.GetBytes(int32 rel32)
                        System.Array.Copy(disp, 0, bytes, 3, 4)
                        bytes.[7] <- 0xFFuy
                        bytes.[8] <- 0xD0uy
                        bytes.[9] <- 0x90uy
                        bytes.[10] <- 0x90uy
                        bytes.[11] <- 0x90uy
                        seg.Patch(baseOffset + patch.Offset, bytes)
            | Js.Asm.StructuredAsm.MovRegSlot reg ->
                if this.ContainsExecAddress(patch.Target) then
                    let leaRip = int64 execAddr + int64 patch.Offset + 7L
                    let rel32 = patch.Target - leaRip
                    if rel32 >= int64 System.Int32.MinValue && rel32 <= int64 System.Int32.MaxValue then
                        let bytes = Array.zeroCreate<byte> 10
                        bytes.[0] <- rex 1 (Reg.rexBit reg) 0 0
                        bytes.[1] <- 0x8Duy
                        bytes.[2] <- modrm 0b00 (Reg.low3 reg) 0b101
                        let disp = BitConverter.GetBytes(int32 rel32)
                        System.Array.Copy(disp, 0, bytes, 3, 4)
                        bytes.[7] <- 0x90uy
                        bytes.[8] <- 0x90uy
                        bytes.[9] <- 0x90uy
                        seg.Patch(baseOffset + patch.Offset, bytes)
        execAddr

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
                    (seg :> IDisposable).Dispose())
