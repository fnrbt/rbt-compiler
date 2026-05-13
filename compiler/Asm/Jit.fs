/// JIT compiler runtime
module Js.Asm.Jit

open System
open System.Runtime.InteropServices
open System.Collections.Generic
open Js.Asm.Encoding
open Js.Asm.Memory

/// Simple JIT compiler (W^X compliant via dual mapping)
type JitCompiler(regionSize: int, segmentSizes: (int * nativeint) list) =
    let segments = ResizeArray<DualMappedRegion>()
    let syncRoot = obj()
    let mutable activeSegment = 0

    do
        if List.isEmpty segmentSizes then
            segments.Add(new DualMappedRegion(regionSize))
        else
            // Snapshot path: pre-allocate each saved segment at its original
            // exec base so absolute JIT addresses (function-object pointers,
            // call targets baked at compile time) survive reload.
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
            (seg, startOffset, execAddr))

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
            let callSiteRip = int64 execAddr + int64 patch.Offset + 4L  // RIP after the call instruction
            let rel32 = patch.Target - callSiteRip
            if rel32 < int64 System.Int32.MinValue || rel32 > int64 System.Int32.MaxValue then
                failwithf "Direct call target too far: offset %d exceeds ±2GB" rel32
            // Patch through the write pointer
            seg.Patch(baseOffset + patch.Offset, BitConverter.GetBytes(int32 rel32))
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
