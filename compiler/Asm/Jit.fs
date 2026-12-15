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
let PreferredCodeBase = 0x460000000000L

/// Simple JIT compiler (W^X compliant via dual mapping)
///
/// Code size is unbounded on every target: the code heap grows by segments, each
/// at most the backend's `LongReach` in size (A64: just under 128 MiB), placed next
/// to the previous one when possible. An out-of-buffer `LongBranch` site whose
/// target it cannot reach is redirected through a veneer (`IMasm.JumpAbs` to the
/// target) in the site's own segment, deduplicated per (segment, target); every
/// site of a segment reaches every veneer of that segment. `Imm64` sites always
/// reach; `ShortBranch` / `AddressOf` sites are for in-buffer labels only.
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

    static let mutable segmentPlacement : Func<int, int64, int64> = null

    let segments = ResizeArray<DualMappedRegion>()
    let shared = sharedImages |> List.toArray
    let syncRoot = obj()
    let mutable activeSegment = 0

    /// Largest segment: every site of a segment must reach a veneer anywhere in it.
    let maxSegmentSize =
        let reach = (Js.Asm.Masm.current ()).LongReach
        int (min (int64 Int32.MaxValue) reach &&& ~~~0xFFFFL)
    let veneerChunkBytes = 4096
    /// The top of every segment that code blocks never use: veneer chunks (which
    /// otherwise come from the free space after the code) can always be placed,
    /// also for live patches of code in a full segment.
    let veneerReserve (segSize: int) = max 65536 (min (4 * 1024 * 1024) (segSize / 64))

    /// A region at `desired` when that address is free, else wherever the kernel puts it.
    let regionPreferring (size: int) (desired: int64) =
        if desired = 0L || not (isLinux || isMacOS) then new DualMappedRegion(size)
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
            segments.Add(regionPreferring (min regionSize maxSegmentSize) PreferredCodeBase)
        else
            // Snapshot/restore path: a segment with a desired base must be mapped
            // there (DualMappedRegion fails otherwise); zero lets the kernel choose.
            for (sz, desiredBase) in segmentSizes do
                segments.Add(new DualMappedRegion(sz, desiredBase))
        activeSegment <- segments.Count - 1

    let ensureCapacity (neededBytes: int) =
        let cur = segments.[activeSegment]
        if cur.Position + neededBytes + (Memory.codeAlignment () - 1) > cur.Size - veneerReserve cur.Size then
            if neededBytes > maxSegmentSize - veneerReserve maxSegmentSize then
                failwithf "JIT code block of %d bytes exceeds the largest code segment (%d bytes, the backend's long branch reach)" neededBytes maxSegmentSize
            let newSize = min (max regionSize (neededBytes + veneerReserve (neededBytes * 2) + 65536)) maxSegmentSize
            // Next to the full one, so direct calls between them usually reach (veneers otherwise).
            let adjacent = int64 cur.ExecPtr + int64 cur.Size
            let desired =
                match segmentPlacement with
                | null -> adjacent
                | f -> f.Invoke(segments.Count, adjacent)
            segments.Add(regionPreferring newSize desired)
            activeSegment <- segments.Count - 1

    let recordedSites = ResizeArray<int64 * Js.Asm.Masm.ExternalSite[]>()
    let recordedSitesSync = obj()
    let mutable printedBase = false
    let writeBlockSlice (code: byte[]) (length: int) : DualMappedRegion * int * nativeint =
        lock syncRoot (fun () ->
            ensureCapacity length
            let seg = segments.[activeSegment]
            if not printedBase then
                eprintfn "[jit-region] exec base = 0x%X" seg.ExecPtr
                printedBase <- true
            let execAddr = seg.WriteSlice(code, length)
            let startOffset = int (int64 execAddr - int64 seg.ExecPtr)
            registerExecInterval (int64 execAddr) length
            (seg, startOffset, execAddr))

    let writeBlock (code: byte[]) : DualMappedRegion * int * nativeint =
        writeBlockSlice code code.Length

    /// Reserve a code-aligned block (with `headroom` more bytes free in its segment,
    /// for veneers), let `fill` produce its final bytes for the block's segment index
    /// and exec address (sites applied), then write them once.
    let writeBlockPatched (length: int) (headroom: int) (fill: int -> nativeint -> byte[]) : nativeint =
        lock syncRoot (fun () ->
            ensureCapacity (length + headroom)
            let seg = segments.[activeSegment]
            if not printedBase then
                eprintfn "[jit-region] exec base = 0x%X" seg.ExecPtr
                printedBase <- true
            let startOffset = seg.Reserve length
            let execAddr = seg.ExecPtr + nativeint startOffset
            let bytes = fill activeSegment execAddr
            seg.WriteAt(startOffset, bytes, 0, length)
            registerExecInterval (int64 execAddr) length
            execAddr)

    // ---- veneers ----
    let veneers = System.Collections.Generic.Dictionary<struct (int * int64), int64>()
    let veneerChunks = System.Collections.Generic.Dictionary<int, struct (int * int)>()
    let mutable veneerCount = 0

    let segmentIndexOf (addr: int64) =
        let mutable found = -1
        let mutable i = 0
        while found < 0 && i < segments.Count do
            let b = int64 segments.[i].ExecPtr
            if addr >= b && addr < b + int64 segments.[i].Size then found <- i
            i <- i + 1
        found

    /// The veneer (JumpAbs to `target`) of segment `segIdx`, created on first use.
    /// Caller holds syncRoot.
    let veneerFor (segIdx: int) (target: int64) : int64 =
        match veneers.TryGetValue(struct (segIdx, target)) with
        | true, v -> v
        | _ ->
            let masm = Js.Asm.Masm.current ()
            let (bytes, site) = masm.JumpAbs()
            let size = (bytes.Length + 15) &&& ~~~15
            let seg = segments.[segIdx]
            let struct (next0, stop0) =
                match veneerChunks.TryGetValue segIdx with
                | true, c -> c
                | _ -> struct (0, 0)
            let struct (next, stop) =
                if next0 + size <= stop0 then struct (next0, stop0)
                else
                    let chunk = max veneerChunkBytes size
                    let start =
                        try seg.Reserve chunk
                        with _ -> failwithf "JIT code segment %d (0x%X) has no room for a veneer to 0x%X" segIdx seg.ExecPtr target
                    registerExecInterval (int64 seg.ExecPtr + int64 start) chunk
                    struct (start, start + chunk)
            let addr = int64 seg.ExecPtr + int64 next
            masm.PatchSite(bytes, 0, site, addr + int64 site.Pos, target)
            seg.WriteAt(next, bytes, 0, bytes.Length)
            veneerChunks.[segIdx] <- struct (next + size, stop)
            veneers.[struct (segIdx, target)] <- addr
            veneerCount <- veneerCount + 1
            lock recordedSitesSync (fun () ->
                recordedSites.Add((addr, [| ({ Site = site; Target = target } : Js.Asm.Masm.ExternalSite) |])))
            addr

    /// Apply `sites` (Pos relative to `blockAddr`) to `bytes` for a block in segment
    /// `segIdx`, through veneers where needed; returns the sites as patched (target =
    /// the veneer when one is used). Caller holds syncRoot.
    let applySites (bytes: byte[]) (length: int) (segIdx: int) (blockAddr: int64) (sites: System.Collections.Generic.IReadOnlyList<Js.Asm.Masm.ExternalSite>) =
        let masm = Js.Asm.Masm.current ()
        Array.init sites.Count (fun i ->
            let s = sites.[i]
            if s.Site.Pos < 0 || s.Site.Pos >= length then
                failwithf "JitCompiler: external site at %d outside the %d-byte block" s.Site.Pos length
            let siteAddr = blockAddr + int64 s.Site.Pos
            let target =
                match s.Site.Kind with
                | Js.Asm.BackendInterface.SiteKind.Imm64 -> s.Target
                | _ when masm.SiteReaches(s.Site, siteAddr, s.Target) -> s.Target
                | Js.Asm.BackendInterface.SiteKind.LongBranch ->
                    if segIdx < 0 then
                        failwithf "JitCompiler: long branch site at 0x%X cannot reach 0x%X and is not in a JIT segment (no veneer possible)" siteAddr s.Target
                    let v = veneerFor segIdx s.Target
                    if not (masm.SiteReaches(s.Site, siteAddr, v)) then
                        failwithf "JitCompiler: long branch site at 0x%X cannot reach its veneer at 0x%X" siteAddr v
                    v
                | kind ->
                    failwithf "JitCompiler: %A site at 0x%X cannot reach out-of-buffer target 0x%X (ShortBranch/AddressOf sites are for in-buffer labels only)" kind siteAddr s.Target
            masm.PatchSite(bytes, 0, s.Site, siteAddr, target)
            ({ Site = s.Site; Target = target } : Js.Asm.Masm.ExternalSite))


    /// Test hook: desired base of a new segment, given its index and the default
    /// (adjacent) base. Null: the default.
    static member SegmentPlacement
        with get () = segmentPlacement
        and set (f: Func<int, int64, int64>) = segmentPlacement <- f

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
    /// AArch64: the patch must be whole aligned instruction words (build them with
    /// Masm: IMasm.PatchSite / encoders); the I-cache is flushed for the range.
    member _.TryPatchExecAddress(execAddr: int64, bytes: byte[]) : bool =
        if codePatchTrace then
            eprintfn "[code-patch] %d bytes at 0x%X" bytes.Length execAddr
        if Target.isArm64 () && ((execAddr &&& 3L) <> 0L || (bytes.Length &&& 3) <> 0) then
            failwithf "JitCompiler.TryPatchExecAddress: AArch64 code patch of %d bytes at 0x%X is not whole aligned 4-byte words" bytes.Length execAddr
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
        if Target.isArm64 () then
            failwith "JitCompiler.WriteCodeSliceWithPatches: x64 AddrPatch records only; use WriteCodeSliceWithSites (ExternalSite) on AArch64"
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

    /// Write `length` bytes of `code` and fill its out-of-buffer sites: each
    /// `ExternalSite` is applied by the current backend (`IMasm.PatchSite`) with
    /// siteAddr = exec address of the block + site.Pos, on a copy of the code,
    /// which is then written once (I-cache flushed on AArch64). The block starts
    /// at a multiple of the code alignment (AArch64: 16). A target out of the
    /// site's reach fails in PatchSite.
    member _.WriteCodeSliceWithSites(code: byte[], length: int, sites: System.Collections.Generic.IReadOnlyList<Js.Asm.Masm.ExternalSite>) : nativeint =
        writeBlockPatched length 0 (fun segIdx execAddr ->
            let bytes = Array.sub code 0 length
            let applied = applySites bytes length segIdx (int64 execAddr) sites
            if applied.Length > 0 then
                lock recordedSitesSync (fun () -> recordedSites.Add((int64 execAddr, applied)))
            bytes)

    /// Number of veneers created (all segments).
    member _.VeneerCount = lock syncRoot (fun () -> veneerCount)

    /// Every block written with external sites: (block exec address, its sites;
    /// site address = block address + Site.Pos). For snapshot relocation.
    member _.RecordedSites : (int64 * Js.Asm.Masm.ExternalSite[])[] =
        lock recordedSitesSync (fun () -> recordedSites.ToArray())

    /// Write code and fill its external sites (see WriteCodeSliceWithSites).
    member this.WriteCodeWithSites(code: byte[], sites: Js.Asm.Masm.ExternalSite list) : nativeint =
        this.WriteCodeSliceWithSites(code, code.Length, ResizeArray<Js.Asm.Masm.ExternalSite>(sites))

    /// Copy `length` bytes of emitted code at `execAddr` (to build a live patch:
    /// read, apply `IMasm.PatchSite` / re-encode, then `PatchLiveCode`).
    member _.ReadCode(execAddr: int64, length: int) : byte[] =
        let bytes = Array.zeroCreate<byte> length
        Marshal.Copy(nativeint execAddr, bytes, 0, length)
        bytes

    /// Live-code patch: write `bytes` (built with Masm) over emitted code at
    /// `execAddr`, which may be running on other threads. AArch64: whole aligned
    /// 4-byte words, each written with one store, then the I-cache is flushed.
    /// Fails (throws) when the range is not in a writable segment.
    member this.PatchLiveCode(execAddr: int64, bytes: byte[]) =
        if not (this.TryPatchExecAddress(execAddr, bytes)) then
            failwithf "JitCompiler.PatchLiveCode: [0x%X, +%d) is not inside writable JIT code" execAddr bytes.Length

    /// Live-code patch with out-of-buffer sites (Pos relative to `execAddr`):
    /// the sites are applied to a copy of `bytes` like WriteCodeWithSites does
    /// (veneers in the patched code's segment where needed), then written as above.
    member this.PatchLiveCode(execAddr: int64, bytes: byte[], sites: Js.Asm.Masm.ExternalSite list) =
        lock syncRoot (fun () ->
            let copy = Array.copy bytes
            let applied = applySites copy copy.Length (segmentIndexOf execAddr) execAddr (ResizeArray<Js.Asm.Masm.ExternalSite>(sites))
            this.PatchLiveCode(execAddr, copy)
            if applied.Length > 0 then
                lock recordedSitesSync (fun () -> recordedSites.Add((execAddr, applied))))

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
