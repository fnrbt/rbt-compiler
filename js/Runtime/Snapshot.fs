/// Disk snapshot of the expensive post-init compiled runtime code.  This
/// persists compiled builtin/stub JIT bytes plus the builtin registry metadata
/// needed to re-register those addresses, so subsequent runs can skip the slow
/// builtin/IC/GC-stub compile phase.
///
/// This is intentionally orthogonal to Program.runtimeImage.  The disk snapshot
/// does not contain JS heap objects, RuntimeContext bytes, shape-table bytes, or
/// validity cells.  On load, ensureJitInitialized creates a fresh heap/context
/// and reruns the cheap bootstrap/prelude so heap objects and their shape ids are
/// rebuilt together.  The in-memory runtimeImage captured later is the mechanism
/// that clones heap bytes together with matching context, shape-table, and
/// validity-cell bytes for new page worlds.
///
/// File layout (single binary file, little-endian):
///
///   magic         : 8 bytes  = "BLV4SNAP"
///   version       : u32      = 11
///   created_unix  : i64      = unix epoch seconds (for staleness checks)
///   source_hash   : 32 bytes = SHA-256 over the MVIDs of the assemblies in the
///                              application directory and key source files; if the loader
///                              recomputes a different hash, the snapshot is
///                              treated as stale and ignored
///
///   jit_segment_count : u32
///   per segment:
///     exec_base       : u64   = address the segment was originally emitted at
///     used_size       : u64
///     bytes           : used_size bytes
///
///   jit_relocation_count : u32
///   per relocation:
///     source_segment : u32
///     source_offset  : u64   = byte offset of an embedded absolute JIT address
///     target_segment : u32
///     target_offset  : u64   = address target as segment-relative offset
///
///   external_call_target_count : u32
///   per target:
///     key_len     : u32
///     key         : key_len bytes (UTF-8)
///     saved_addr  : i64      = process-local native address embedded in bytes
///
///   compile-time addresses:
///     ic_slow_get     : i64
///     type_error      : i64
///     gc_trampoline   : i64
///     fn_apply        : i64
///     to_prim_string  : i64
///     to_prim_number  : i64
///
///   builtin_count : u32
///   per builtin:
///     name_len    : u32
///     name        : name_len bytes (UTF-8)
///     param_count : u32
///     is_managed  : u8
///     mode        : u8       = 0 Conservative, 1 RuntimeGc, 2 LowLevelNoGc
///     segment_idx : u32      = JIT segment index, or sentinel for managed/outside
///     offset      : u64      = offset within segment
///
///   runtime_extension_present : u8
///   if present:
///     func_table snapshot
///     prepared runtime image
///     QuoteLang thunk label/address table
///
/// If a future disk format snapshots heap bytes, it must snapshot the matching
/// shape table, validity cells, name-symbol tables, permanent-space prefix, and
/// any remaining side tables in the same image.  Heap bytes without matching
/// shape descriptors are invalid because heap object headers contain shape ids
/// whose meaning is relative to the active ShapeTableBase/ShapeCount.
module Js.Runtime.Snapshot

open System
open System.IO
open System.Runtime.InteropServices
open System.Security.Cryptography
open System.Text

[<Literal>]
let private MAGIC = "BLV4SNAP"

[<Literal>]
let private VERSION = 13u

type RuntimeThunkEntry =
    { Label: string
      Address: int64 }

type RuntimeExtension =
    { FuncTable: Js.Runtime.FuncTable.Snapshot
      RuntimeImage: Js.Runtime.RuntimeImageData.Image
      Thunks: RuntimeThunkEntry[] }

type private JitSegmentSnapshot =
    { ExecBase: nativeint
      Bytes: byte[] }

type private JitRelocationSnapshot =
    { SourceSegment: int
      SourceOffset: int
      TargetSegment: int
      TargetOffset: int64 }

type private ExternalCallTargetSnapshot =
    { Key: string
      SavedAddr: int64
      Locations: (int * int)[] }

/// The build identity of the running engine: the module version id of every
/// managed assembly in the application directory (name-sorted). The compiler
/// writes a new MVID whenever an assembly's content changes, so a rebuild of
/// the engine, the compiler, the assembler, the app or a language pack gives a
/// different identity. A file that is not a managed assembly contributes its bytes.
let private binaryIdentity () : byte[] =
    use ms = new MemoryStream()
    let baseDir = AppContext.BaseDirectory
    let files =
        if Directory.Exists baseDir then
            Directory.GetFiles(baseDir, "*.dll", SearchOption.TopDirectoryOnly)
            |> Array.sortWith (fun a b -> String.CompareOrdinal(Path.GetFileName a, Path.GetFileName b))
        else [||]
    for path in files do
        let nameBytes = Encoding.UTF8.GetBytes(Path.GetFileName path)
        ms.Write(nameBytes, 0, nameBytes.Length)
        let id =
            try
                use fs = new FileStream(path, FileMode.Open, FileAccess.Read, FileShare.ReadWrite ||| FileShare.Delete)
                use pe = new System.Reflection.PortableExecutable.PEReader(fs)
                if pe.HasMetadata then
                    let md = System.Reflection.Metadata.PEReaderExtensions.GetMetadataReader(pe)
                    md.GetGuid(md.GetModuleDefinition().Mvid).ToByteArray()
                else
                    fs.Position <- 0L
                    use sha = SHA256.Create()
                    sha.ComputeHash(fs)
            with _ ->
                try
                    use sha = SHA256.Create()
                    sha.ComputeHash(File.ReadAllBytes path)
                with _ -> [| 0uy |]
        ms.Write(id, 0, id.Length)
    ms.ToArray()

/// The snapshot key: SHA-256 over the engine's build identity (above) and the heap
/// geometry. Every source the image depends on is compiled into one of those
/// assemblies (builds are deterministic: an MVID changes when the IL does), so the key
/// does not read source files: it was taken from paths relative to the working
/// directory, and a run from outside the repository found none and reused a stale
/// snapshot. A shipped engine has no source tree at all.
let private computeSnapshotKey () : byte[] =
    use sha = SHA256.Create()
    use ms = new MemoryStream()
    let binId = binaryIdentity ()
    ms.Write(binId, 0, binId.Length)
    // The image's references depend on where old space starts.
    let geometry =
        Encoding.UTF8.GetBytes(
            sprintf "heap=%s nursery=%s"
                (Environment.GetEnvironmentVariable "JS_HEAP_SIZE_MB")
                (Environment.GetEnvironmentVariable "JS_GC_NURSERY_KB"))
    ms.Write(geometry, 0, geometry.Length)
    sha.ComputeHash(ms.ToArray())

let private allowStaleSnapshotForFastIteration () =
    match Environment.GetEnvironmentVariable("JS_SNAPSHOT_ALLOW_STALE") with
    | "1"
    | "true"
    | "True"
    | "TRUE"
    | "on"
    | "On"
    | "ON" -> true
    | _ -> false

let private writeU32 (w: BinaryWriter) (v: uint32) = w.Write(v)
let private writeU64 (w: BinaryWriter) (v: uint64) = w.Write(v)
let private writeI64 (w: BinaryWriter) (v: int64) = w.Write(v)
let private writeI32 (w: BinaryWriter) (v: int32) = w.Write(v)
let private writeBytes (w: BinaryWriter) (b: byte[]) = w.Write(b)
let private writeU8 (w: BinaryWriter) (v: byte) = w.Write(v)
let private writeString (w: BinaryWriter) (s: string) =
    let utf8 = Encoding.UTF8.GetBytes(s)
    writeU32 w (uint32 utf8.Length)
    writeBytes w utf8

let private writeByteArray (w: BinaryWriter) (bytes: byte[]) =
    writeU32 w (uint32 bytes.Length)
    if bytes.Length > 0 then
        writeBytes w bytes

let private int64BitsToUInt64 (value: int64) =
    BitConverter.ToUInt64(BitConverter.GetBytes(value), 0)

let private writeStringI32Pairs (w: BinaryWriter) (pairs: (string * int32)[]) =
    writeU32 w (uint32 pairs.Length)
    for (name, bits) in pairs do
        writeString w name
        writeI32 w bits

let private writeBuiltinMode (w: BinaryWriter) (mode: Js.QuoteLang.Compile.BuiltinMode option) =
    let tag =
        match mode with
        | Some Js.QuoteLang.Compile.RuntimeGc -> 1uy
        | Some Js.QuoteLang.Compile.LowLevelNoGc -> 2uy
        | None -> 0uy
    writeU8 w tag

/// Snapshot one JIT segment into memory so the file writer and relocation
/// metadata builder use the same byte image.
let private captureJitSegment (seg: Js.Asm.Memory.DualMappedRegion) =
    let usedBytes = seg.Position
    let bytes = Array.zeroCreate<byte> usedBytes
    if usedBytes > 0 then
        Marshal.Copy(seg.WritePtr, bytes, 0, usedBytes)
    { ExecBase = seg.ExecPtr; Bytes = bytes }

/// Snapshot the entire JIT compiler (all segments) to a binary writer.
let private captureJitSegments (jit: Js.Asm.Jit.JitCompiler) =
    jit.Segments |> Seq.map captureJitSegment |> Seq.toArray

let private writeJitSegments (w: BinaryWriter) (segs: JitSegmentSnapshot[]) =
    writeU32 w (uint32 segs.Length)
    for seg in segs do
        writeU64 w (uint64 (int64 seg.ExecBase))
        writeU64 w (uint64 seg.Bytes.Length)
        if seg.Bytes.Length > 0 then
            writeBytes w seg.Bytes

let private locateAddressInCapturedSegments (segs: JitSegmentSnapshot[]) (addr: int64) : (int * int64) option =
    let mutable found = None
    let mutable i = 0
    while Option.isNone found && i < segs.Length do
        let seg = segs.[i]
        let segBase = int64 seg.ExecBase
        let segEnd = segBase + int64 seg.Bytes.Length
        if addr >= segBase && addr < segEnd then
            found <- Some(i, addr - segBase)
        i <- i + 1
    found

let private relocDebugEnabled () =
    match Environment.GetEnvironmentVariable("JS_SNAPSHOT_RELOC_DEBUG") with
    | "1" | "true" | "True" | "TRUE" -> true
    | _ -> false

/// One mapping of /proc/self/maps.
type private ProcMapping =
    { Start: int64
      End: int64
      Perms: string
      Path: string }

let private readProcMappings () : ProcMapping[] =
    try
        File.ReadAllLines "/proc/self/maps"
        |> Array.choose (fun line ->
            let parts = line.Split([| ' ' |], 6, StringSplitOptions.RemoveEmptyEntries)
            if parts.Length < 5 then None
            else
                let range = parts.[0].Split('-')
                Some
                    { Start = Convert.ToInt64(range.[0], 16)
                      End = Convert.ToInt64(range.[1], 16)
                      Perms = parts.[1]
                      Path = if parts.Length >= 6 then parts.[5].Trim() else "" })
    with _ -> [||]

/// JS_SNAPSHOT_RELOC_DEBUG=1: the inventory of absolute addresses in the captured code.
/// Every `movabs r64, imm64` (REX.W B8+r) and every `mov rax, [moffs64]` (REX.W A1) is
/// classified by what its immediate points at in this process: JIT code (a relocation),
/// a mapping of this process (named by its path, or anonymous with its start address),
/// or nothing (a plain constant). An opcode-byte scan: an immediate that happens to
/// contain the pattern is counted too, so the counts are an upper bound.
let private reportEmbeddedAddressInventory (segs: JitSegmentSnapshot[]) =
    let mappings = readProcMappings () |> Array.sortBy (fun m -> m.Start)
    let findMapping (addr: int64) =
        let mutable lo = 0
        let mutable hi = mappings.Length - 1
        let mutable found = None
        while Option.isNone found && lo <= hi do
            let mid = (lo + hi) / 2
            let m = mappings.[mid]
            if addr < m.Start then hi <- mid - 1
            elif addr >= m.End then lo <- mid + 1
            else found <- Some m
        found
    let counts = System.Collections.Generic.Dictionary<string, int>()
    let examples = System.Collections.Generic.Dictionary<string, System.Collections.Generic.List<string>>()
    let bump key (example: string) =
        counts.[key] <- (match counts.TryGetValue key with | true, v -> v + 1 | _ -> 1)
        let list =
            match examples.TryGetValue key with
            | true, l -> l
            | _ ->
                let l = System.Collections.Generic.List<string>()
                examples.[key] <- l
                l
        if list.Count < 4 then list.Add example
    let describe (segIdx: int) (offset: int) =
        let addr = int64 segs.[segIdx].ExecBase + int64 offset
        match Js.Compile.Compile.tryDescribeCodeAddress addr with
        | Some d -> d
        | None -> sprintf "seg%d+0x%X" segIdx offset
    let mutable constants = 0
    for segIdx = 0 to segs.Length - 1 do
        let bytes = segs.[segIdx].Bytes
        for i = 0 to bytes.Length - 10 do
            let rex = bytes.[i]
            let op = bytes.[i + 1]
            let isMovabs = (rex = 0x48uy || rex = 0x49uy) && op >= 0xB8uy && op <= 0xBFuy
            let isMoffsLoad = rex = 0x48uy && op = 0xA1uy
            if isMovabs || isMoffsLoad then
                let imm = BitConverter.ToInt64(bytes, i + 2)
                let form = if isMovabs then "movabs" else "mov rax,[moffs64]"
                match locateAddressInCapturedSegments segs imm with
                | Some _ -> bump (sprintf "%s -> JIT code" form) (describe segIdx i)
                | None ->
                    match findMapping imm with
                    | Some m ->
                        let label =
                            if m.Path <> "" then m.Path
                            else sprintf "anonymous mapping at 0x%X (%s)" m.Start m.Perms
                        bump (sprintf "%s -> %s" form label) (sprintf "%s imm=0x%X" (describe segIdx i) imm)
                    | None -> constants <- constants + 1
    eprintfn "[snapshot-inventory] rel32 operands patched to a target outside JIT code (this process): %d"
        Js.Asm.Jit.JitCompiler.ExternalRel32PatchCount
    eprintfn "[snapshot-inventory] code bytes: %d in %d segment(s); unmapped movabs immediates (constants): %d"
        (segs |> Array.sumBy (fun s -> s.Bytes.Length)) segs.Length constants
    for kv in counts |> Seq.sortByDescending (fun kv -> kv.Value) do
        eprintfn "[snapshot-inventory] %6d %s" kv.Value kv.Key
        for example in examples.[kv.Key] do
            eprintfn "[snapshot-inventory]          e.g. %s" example

let private buildJitRelocations (segs: JitSegmentSnapshot[]) : JitRelocationSnapshot[] =
    let relocs = System.Collections.Generic.List<JitRelocationSnapshot>()
    for sourceIdx = 0 to segs.Length - 1 do
        let bytes = segs.[sourceIdx].Bytes
        if bytes.Length >= 10 then
            for instrOffset = 0 to bytes.Length - 10 do
                let rex = bytes.[instrOffset]
                let opcode = bytes.[instrOffset + 1]
                // The code generator embeds relocatable JIT addresses as x64
                // movabs immediates. Scanning arbitrary bytes for pointer-like
                // values corrupts large code blobs through false positives.
                if (rex = 0x48uy || rex = 0x49uy) && opcode >= 0xB8uy && opcode <= 0xBFuy then
                    let offset = instrOffset + 2
                    let candidate = BitConverter.ToInt64(bytes, offset)
                    match locateAddressInCapturedSegments segs candidate with
                    | Some(targetIdx, targetOff) ->
                        relocs.Add(
                            { SourceSegment = sourceIdx
                              SourceOffset = offset
                              TargetSegment = targetIdx
                              TargetOffset = targetOff })
                    | None -> ()
    let result = relocs.ToArray()
    if relocDebugEnabled () then
        reportEmbeddedAddressInventory segs
    match Environment.GetEnvironmentVariable("JS_SNAPSHOT_RELOC_DEBUG") with
    | "1" | "true" | "True" | "TRUE" ->
        let counts = System.Collections.Generic.Dictionary<string, int>()
        for reloc in result do
            let instrAddr = int64 segs.[reloc.SourceSegment].ExecBase + int64 (reloc.SourceOffset - 2)
            let sourceLabel =
                match Js.Compile.Compile.tryDescribeCodeAddress instrAddr with
                | Some desc -> desc
                | None -> sprintf "seg%d+0x%X" reloc.SourceSegment (reloc.SourceOffset - 2)
            let targetAddr = int64 segs.[reloc.TargetSegment].ExecBase + int64 reloc.TargetOffset
            let targetLabel =
                match Js.Compile.Compile.tryDescribeCodeAddress targetAddr with
                | Some desc -> desc
                | None -> sprintf "seg%d+0x%X" reloc.TargetSegment reloc.TargetOffset
            let label = sprintf "%s -> %s" sourceLabel targetLabel
            counts.[label] <- (match counts.TryGetValue label with true, v -> v + 1 | _ -> 1)
        counts
        |> Seq.sortByDescending (fun kv -> kv.Value)
        |> Seq.truncate 60
        |> Seq.iter (fun kv -> eprintfn "[snapshot-reloc] %5d %s" kv.Value kv.Key)
        eprintfn "[snapshot-reloc] total JIT relocations: %d" result.Length
    | _ -> ()
    result

let private writeJitRelocations (w: BinaryWriter) (relocs: JitRelocationSnapshot[]) =
    writeU32 w (uint32 relocs.Length)
    for reloc in relocs do
        writeU32 w (uint32 reloc.SourceSegment)
        writeU64 w (uint64 reloc.SourceOffset)
        writeU32 w (uint32 reloc.TargetSegment)
        writeU64 w (uint64 reloc.TargetOffset)

let private snapshotExternalCallTargets () : (string * int64)[] =
    Array.append
        (Js.IR.LowCodeGen.snapshotExternalCallTargets())
        (Js.Compile.Compile.snapshotExternalCallTargets())

let private writeExternalCallTargets (w: BinaryWriter) (segments: JitSegmentSnapshot[]) =
    let targets = snapshotExternalCallTargets()
    let locations: System.Collections.Generic.List<int * int>[] =
        Array.init targets.Length (fun _ -> System.Collections.Generic.List<int * int>())
    let targetIndexesByAddress = System.Collections.Generic.Dictionary<uint64, System.Collections.Generic.List<int>>()
    for i = 0 to targets.Length - 1 do
        let (_, addr) = targets.[i]
        if addr <> 0L then
            let bits = int64BitsToUInt64 addr
            let indexes =
                match targetIndexesByAddress.TryGetValue(bits) with
                | true, existing -> existing
                | false, _ ->
                    let created = System.Collections.Generic.List<int>()
                    targetIndexesByAddress.[bits] <- created
                    created
            indexes.Add(i)
    if targetIndexesByAddress.Count > 0 then
        for segIdx = 0 to segments.Length - 1 do
            let bytes = segments.[segIdx].Bytes
            if bytes.Length >= 8 then
                for offset = 0 to bytes.Length - 8 do
                    let candidate = BitConverter.ToUInt64(bytes, offset)
                    match targetIndexesByAddress.TryGetValue(candidate) with
                    | true, targetIndexes ->
                        for targetIndex in targetIndexes do
                            locations.[targetIndex].Add((segIdx, offset))
                    | false, _ -> ()
    if relocDebugEnabled () then
        for i = 0 to targets.Length - 1 do
            let (key, addr) = targets.[i]
            if locations.[i].Count > 0 then
                eprintfn "[snapshot-external] %5d %s (0x%X)" locations.[i].Count key addr
        eprintfn "[snapshot-external] total byte-scan patch locations: %d" (locations |> Array.sumBy (fun l -> l.Count))
    writeU32 w (uint32 targets.Length)
    for i = 0 to targets.Length - 1 do
        let (key, addr) = targets.[i]
        writeString w key
        writeI64 w addr
        writeU32 w (uint32 locations.[i].Count)
        for (segIdx, offset) in locations.[i] do
            writeU32 w (uint32 segIdx)
            writeU64 w (uint64 offset)

let private patchExternalCallTargetsInSegments
    (targets: ExternalCallTargetSnapshot[])
    (segData: (nativeint * byte[])[])
    : int =
    let mutable patched = 0
    for target in targets do
        let resolved =
            match Js.IR.LowCodeGen.tryResolveSnapshotExternalCallTarget target.Key with
            | Some addr -> Some addr
            | None -> Js.Compile.Compile.tryResolveSnapshotExternalCallTarget target.Key
        match resolved with
        | Some currentAddr when target.SavedAddr <> 0L && currentAddr <> 0L && currentAddr <> target.SavedAddr ->
            let newBytes = BitConverter.GetBytes(currentAddr)
            for (segIdx, offset) in target.Locations do
                if segIdx >= 0 && segIdx < segData.Length then
                    let (_, bytes) = segData.[segIdx]
                    if offset >= 0 && offset <= bytes.Length - 8 then
                        Buffer.BlockCopy(newBytes, 0, bytes, offset, 8)
                        patched <- patched + 1
        | _ -> ()
    patched

let private relocateSavedAddress
    (savedSegments: (nativeint * byte[])[])
    (newSegmentBases: nativeint[])
    (addr: int64)
    : int64 =
    if addr = 0L then
        0L
    else
        let mutable relocated = addr
        let mutable found = false
        let mutable i = 0
        while (not found) && i < savedSegments.Length && i < newSegmentBases.Length do
            let (savedBaseNative, bytes) = savedSegments.[i]
            let savedBase = int64 savedBaseNative
            let savedEnd = savedBase + int64 bytes.Length
            if addr >= savedBase && addr < savedEnd then
                relocated <- int64 newSegmentBases.[i] + (addr - savedBase)
                found <- true
            i <- i + 1
        relocated

let private patchJitRelocationsInSegments
    (relocs: JitRelocationSnapshot[])
    (segData: (nativeint * byte[])[])
    (newSegmentBases: nativeint[])
    : int =
    let mutable patched = 0
    for reloc in relocs do
        if reloc.SourceSegment >= 0
           && reloc.SourceSegment < segData.Length
           && reloc.TargetSegment >= 0
           && reloc.TargetSegment < newSegmentBases.Length then
            let (_, sourceBytes) = segData.[reloc.SourceSegment]
            if reloc.SourceOffset >= 0 && reloc.SourceOffset <= sourceBytes.Length - 8 then
                let newAddr = int64 newSegmentBases.[reloc.TargetSegment] + reloc.TargetOffset
                Buffer.BlockCopy(BitConverter.GetBytes(newAddr), 0, sourceBytes, reloc.SourceOffset, 8)
                patched <- patched + 1
    patched

let private relocateFuncTableSnapshot
    (savedSegments: (nativeint * byte[])[])
    (newSegmentBases: nativeint[])
    (image: Js.Runtime.FuncTable.Snapshot)
    : Js.Runtime.FuncTable.Snapshot =
    if image.Bytes.Length < 8 then
        image
    else
        let bytes = Array.copy image.Bytes
        let mutable changed = false
        for offset in 0 .. 8 .. (bytes.Length - 8) do
            let oldAddr = BitConverter.ToInt64(bytes, offset)
            let newAddr = relocateSavedAddress savedSegments newSegmentBases oldAddr
            if newAddr <> oldAddr then
                Buffer.BlockCopy(BitConverter.GetBytes(newAddr), 0, bytes, offset, 8)
                changed <- true
        if changed then { image with Bytes = bytes } else image

// NOTE: This snapshot intentionally does NOT serialize heap content, the
// Context struct, the shape table, or validity cells.  Those depend on
// many F# in-memory data structures (Shape.registry transitions, accessor
// side tables, hidden carriers, etc.) that are expensive to pickle and easy to get
// subtly wrong across processes.  Instead, we save only the slow parts of
// init (compiled-builtin JIT bytes + IC slow path + GC trampoline +
// compile-time stub addresses) and let the load path re-run the cheap
// prelude (~120 ms) on a fresh heap.  Heap allocations are deterministic
// in order, so the prelude produces the same heap offsets the saved
// builtins expect.

/// Find which JIT segment a given absolute address lives in, and return
/// (segment_index, offset_within_segment).  Used to store builtin
/// addresses as PIC offsets so the snapshot can be loaded at any base.
let private locateAddressInSegments (jit: Js.Asm.Jit.JitCompiler) (addr: int64) : (int * int64) option =
    let mutable result = None
    let mutable idx = 0
    for seg in jit.Segments do
        let segBase = int64 seg.ExecPtr
        let segEnd = segBase + int64 seg.Position
        if addr >= segBase && addr < segEnd then
            result <- Some (idx, addr - segBase)
        idx <- idx + 1
    result

/// Snapshot the F# compile-time mutable cells that hold key JIT-stub
/// addresses (IC slow path, TypeError throw, GC trampoline, ...) which the
/// baseline emitter consults at compile time but are never registered by
/// name in BuiltinRegistry.  Without these the snapshot loads cleanly but
/// the first dynamic compile fails with "ic_slow_get not yet compiled".
let private writeCompileTimeAddrs (w: BinaryWriter) =
    writeI64 w (Js.IR.LowCodeGen.getICSlowPath())
    writeI64 w (Js.IR.LowCodeGen.getTypeErrorThrow())
    writeI64 w (Js.IR.LowCodeGen.getGcTrampoline())
    writeI64 w (Js.IR.LowCodeGen.getFnApply())
    writeI64 w (Js.IR.LowCodeGen.getToPrimStr())
    writeI64 w (Js.IR.LowCodeGen.getToPrimNum())

/// Snapshot the builtin registry as (name, segment_index, offset, paramCount,
/// isManaged, mode) tuples.  Storing offsets instead of absolute addresses keeps
/// the snapshot relocatable: the loader computes
///     new_address = new_segments.[segment_index].ExecPtr + offset
/// to re-register each builtin against the freshly-mmap'd JIT region.
let private writeBuiltinRegistry (w: BinaryWriter) (jit: Js.Asm.Jit.JitCompiler) =
    let names = Js.Runtime.BuiltinRegistry.getAllNames()
    // Pre-filter so we know the count before writing.
    let entries =
        names
        |> List.choose (fun name ->
            Js.Runtime.BuiltinRegistry.tryGet name
            |> Option.map (fun b -> (name, b)))
    writeU32 w (uint32 (List.length entries))
    for (name, b) in entries do
        writeString w name
        writeU32 w (uint32 b.ParamCount)
        writeU8 w (if b.IsManaged then 1uy else 0uy)
        writeBuiltinMode w b.Mode
        match locateAddressInSegments jit b.Address with
        | Some (segIdx, off) ->
            writeU32 w (uint32 segIdx)
            writeU64 w (uint64 off)
        | None ->
            // Address isn't inside any segment.  Pure native entries in this
            // state are unexpected; direct managed delegates cannot be patched
            // after load, so record a sentinel and skip them on restore.
            writeU32 w (if b.IsManaged then 0xFFFFFFFFu else 0xFFFFFFFEu)
            writeU64 w (uint64 b.Address)

let private writeNameSymbolsSnapshot (w: BinaryWriter) (image: Js.Runtime.NameSymbols.Snapshot) =
    writeI32 w image.Capacity
    writeI32 w image.Count
    writeI32 w image.MapCapacity
    writeI32 w image.MapUsed
    writeByteArray w image.TableBytes
    writeByteArray w image.MapBytes

let private writeRuntimeImage (w: BinaryWriter) (image: Js.Runtime.RuntimeImageData.Image) =
    eprintfn "[snap-size]   image: heap=%.1fMB permanent=%.1fMB shape=%.1fMB ctx=%dKB nameTbl=%dKB nameMap=%dKB validity=%dKB propNameCache=%d"
        (float image.HeapBytes.Length / 1048576.0) (float image.PermanentBytes.Length / 1048576.0)
        (float image.ShapeBytes.Length / 1048576.0) (image.ContextBytes.Length / 1024)
        (image.NameSymbols.TableBytes.Length / 1024) (image.NameSymbols.MapBytes.Length / 1024)
        (image.ValidityBytes.Length / 1024) image.PropNameStringCache.Length
    writeI64 w image.AllocPtrOffset
    writeI64 w image.ShapeCount
    writeI64 w image.ValidityCell
    writeNameSymbolsSnapshot w image.NameSymbols
    writeStringI32Pairs w image.PropNameStringCache
    writeByteArray w image.ContextBytes
    writeI64 w image.HeapBytesOffset
    writeByteArray w image.HeapBytes
    writeByteArray w image.ObjectBitsBytes
    writeByteArray w image.ObjectCoverBytes
    writeI64 w image.OldUsedBytes
    writeI64 w image.PermanentBytesOffset
    writeByteArray w image.PermanentBytes
    writeByteArray w image.ShapeBytes
    writeByteArray w image.ValidityBytes
    writeU32 w (uint32 image.NativeTables.Length)
    for table in image.NativeTables do
        writeI64 w table.Count
        writeByteArray w table.Entries
        writeU32 w (uint32 table.BucketHeads.Length)
        for v in table.BucketHeads do writeI64 w v

let private writeFuncTableSnapshot (w: BinaryWriter) (image: Js.Runtime.FuncTable.Snapshot) =
    writeI32 w image.Count
    writeByteArray w image.Bytes

let private writeRuntimeExtension (w: BinaryWriter) (jit: Js.Asm.Jit.JitCompiler) (extension: RuntimeExtension option) =
    match extension with
    | None -> writeU8 w 0uy
    | Some ext ->
        writeU8 w 1uy
        writeFuncTableSnapshot w ext.FuncTable
        writeRuntimeImage w ext.RuntimeImage
        let thunkEntries =
            ext.Thunks
            |> Array.choose (fun entry ->
                locateAddressInSegments jit entry.Address
                |> Option.map (fun (segIdx, off) -> entry.Label, segIdx, off))
        writeU32 w (uint32 thunkEntries.Length)
        for (label, segIdx, off) in thunkEntries do
            writeString w label
            writeU32 w (uint32 segIdx)
            writeU64 w (uint64 off)

/// Write a snapshot of the current runtime state to `path`.  Caller is
/// responsible for invoking this only after init has completed and no
/// concurrent JS is running.  Returns the number of bytes written.
let saveWithRuntimeExtension
    (path: string)
    (jit: Js.Asm.Jit.JitCompiler)
    (extension: RuntimeExtension option)
    : int64 =
    use fs = File.Create(path)
    use w = new BinaryWriter(fs)
    // Header
    writeBytes w (Encoding.ASCII.GetBytes(MAGIC))
    writeU32 w VERSION
    writeI64 w (DateTimeOffset.UtcNow.ToUnixTimeSeconds())
    writeBytes w (computeSnapshotKey ())
    // Body
    let mb (a: int64) = float a / 1048576.0
    let mark (label: string) (prev: int64) = w.Flush(); eprintfn "[snap-size] %-16s %.1f MB" label (mb (fs.Position - prev)); fs.Position
    let mutable p = fs.Position
    let jitSegments = captureJitSegments jit
    eprintfn "[snap-size] (jit segments: %d, total code %.1f MB)" jitSegments.Length (mb (jitSegments |> Array.sumBy (fun s -> int64 s.Bytes.Length)))
    writeJitSegments w jitSegments; p <- mark "jitCode" p
    writeJitRelocations w (buildJitRelocations jitSegments); p <- mark "relocations" p
    writeExternalCallTargets w jitSegments; p <- mark "externalTargets" p
    writeCompileTimeAddrs w; p <- mark "compileTimeAddrs" p
    writeBuiltinRegistry w jit; p <- mark "builtinRegistry" p
    writeRuntimeExtension w jit extension; p <- mark "runtimeExt(heap+shapes)" p
    eprintfn "[snap-size] TOTAL %.1f MB" (mb fs.Length)
    fs.Length

/// Write a snapshot of the current runtime state to `path`.  Caller is
/// responsible for invoking this only after init has completed and no
/// concurrent JS is running.  Returns the number of bytes written.
let save (path: string) (jit: Js.Asm.Jit.JitCompiler) : int64 =
    saveWithRuntimeExtension path jit None

let private readU32 (r: BinaryReader) : uint32 = r.ReadUInt32()
let private readU64 (r: BinaryReader) : uint64 = r.ReadUInt64()
let private readI64 (r: BinaryReader) : int64 = r.ReadInt64()
let private readI32 (r: BinaryReader) : int32 = r.ReadInt32()
let private readU8 (r: BinaryReader) : byte = r.ReadByte()
let private readBytes (r: BinaryReader) (n: int) : byte[] = r.ReadBytes(n)
let private readString (r: BinaryReader) : string =
    let len = int (readU32 r)
    Encoding.UTF8.GetString(readBytes r len)

let private readExternalCallTargets (r: BinaryReader) : ExternalCallTargetSnapshot[] =
    let count = int (readU32 r)
    Array.init count (fun _ ->
        let key = readString r
        let savedAddr = readI64 r
        let locationCount = int (readU32 r)
        let locations =
            Array.init locationCount (fun _ ->
                let segIdx = int (readU32 r)
                let offset = int (readU64 r)
                segIdx, offset)
        { Key = key; SavedAddr = savedAddr; Locations = locations })

let private readJitRelocations (r: BinaryReader) : JitRelocationSnapshot[] =
    let count = int (readU32 r)
    Array.init count (fun _ ->
        { SourceSegment = int (readU32 r)
          SourceOffset = int (readU64 r)
          TargetSegment = int (readU32 r)
          TargetOffset = int64 (readU64 r) })

let private readByteArray (r: BinaryReader) : byte[] =
    let len = int (readU32 r)
    if len = 0 then [||] else readBytes r len

let private readStringI32Pairs (r: BinaryReader) : (string * int32)[] =
    let count = int (readU32 r)
    Array.init count (fun _ ->
        let name = readString r
        let bits = readI32 r
        name, bits)

let private readBuiltinMode (r: BinaryReader) : Js.QuoteLang.Compile.BuiltinMode option =
    match readU8 r with
    | 1uy -> Some Js.QuoteLang.Compile.RuntimeGc
    | 2uy -> Some Js.QuoteLang.Compile.LowLevelNoGc
    | _ -> None

let private readNameSymbolsSnapshot (r: BinaryReader) : Js.Runtime.NameSymbols.Snapshot =
    { Capacity = int (readI32 r)
      Count = int (readI32 r)
      MapCapacity = int (readI32 r)
      MapUsed = int (readI32 r)
      TableBytes = readByteArray r
      MapBytes = readByteArray r }

let private readRuntimeImage (r: BinaryReader) : Js.Runtime.RuntimeImageData.Image =
    { AllocPtrOffset = readI64 r
      ShapeCount = readI64 r
      ValidityCell = readI64 r
      NameSymbols = readNameSymbolsSnapshot r
      PropNameStringCache = readStringI32Pairs r
      ContextBytes = readByteArray r
      HeapBytesOffset = readI64 r
      HeapBytes = readByteArray r
      ObjectBitsBytes = readByteArray r
      ObjectCoverBytes = readByteArray r
      OldUsedBytes = readI64 r
      PermanentBytesOffset = readI64 r
      PermanentBytes = readByteArray r
      ShapeBytes = readByteArray r
      ValidityBytes = readByteArray r
      NativeTables =
        Array.init (int (readU32 r)) (fun _ ->
            let count = readI64 r
            let entries = readByteArray r
            let heads = Array.init (int (readU32 r)) (fun _ -> readI64 r)
            { Js.Runtime.Context.NativeTableImage.Count = count; Entries = entries; BucketHeads = heads }) }

let private readFuncTableSnapshot (r: BinaryReader) : Js.Runtime.FuncTable.Snapshot =
    { Count = int (readI32 r)
      Bytes = readByteArray r }

/// Result of a successful Snapshot.load.  Only the JitCompiler is
/// returned — heap/context/shape state are NOT in the snapshot;
/// the caller re-runs the prelude on a fresh heap.
type LoadedSnapshot = {
    /// The JitCompiler that owns the loaded JIT bytes.  Subsequent emissions
    /// (trampolines, per-page scripts) append to this same compiler.
    Jit: Js.Asm.Jit.JitCompiler
    RuntimeExtension: RuntimeExtension option
}

/// Parse a snapshot file from `path` and apply the JIT + builtin-registry
/// portions.  Returns the heap/context/shape/validity state for the caller
/// to apply once the heap is initialized.  Does NOT touch the heap or
/// Context directly — the caller orchestrates that since heap allocation
/// and Context initialization live in the init flow.
///
/// Throws if the file is missing, has the wrong magic/version, or its key is not
/// the running engine's (another build, or another heap geometry).
/// Caller should catch and fall back to the slow init path.
let load (path: string) : LoadedSnapshot =
    use fs = File.OpenRead(path)
    use r = new BinaryReader(fs)
    // Header
    let magicBytes = readBytes r MAGIC.Length
    let magic = Encoding.ASCII.GetString(magicBytes)
    if magic <> MAGIC then
        failwithf "Snapshot magic mismatch: got %A, want %A" magic MAGIC
    let version = readU32 r
    if version <> VERSION then
        failwithf "Snapshot version mismatch: got %d, want %d" version VERSION
    let _createdUnix = readI64 r
    let savedHash = readBytes r 32
    let currentHash = computeSnapshotKey ()
    if not (System.Linq.Enumerable.SequenceEqual(savedHash, currentHash)) then
        if allowStaleSnapshotForFastIteration () then
            eprintfn "[snapshot] WARNING: loading stale snapshot because JS_SNAPSHOT_ALLOW_STALE=1"
        else
            failwith "Snapshot stale: written by another build of the engine or for another heap geometry (key mismatch)"
    // JIT segments — map each saved segment at a fresh executable base, then
    // relocate embedded absolute JIT addresses through the saved relocation
    // table. The saved exec base remains only the coordinate system for
    // decoding relocation targets.
    let segCount = int (readU32 r)
    // First pass: read headers + bytes into RAM so we know all desired bases
    // before constructing the JitCompiler.
    let segData = Array.zeroCreate<nativeint * byte[]> segCount
    for i = 0 to segCount - 1 do
        let savedExecBase = readU64 r
        let usedBytes = int (readU64 r)
        let bytes = if usedBytes > 0 then readBytes r usedBytes else [||]
        segData.[i] <- (nativeint (int64 savedExecBase), bytes)
    let jitRelocations = readJitRelocations r
    let externalCallTargets = readExternalCallTargets r
    // Reserve enough room in each segment for the saved bytes plus headroom
    // for additional emissions (page scripts) that will be appended after
    // load.  The default region size matches the slow-init path.
    let regionSize = 256 * 1024 * 1024
    let segmentSizes =
        segData
        |> Array.map (fun (_, bytes) -> (max regionSize bytes.Length, nativeint 0))
        |> Array.toList
    let jit = new Js.Asm.Jit.JitCompiler(regionSize, segmentSizes)
    let segBases = Array.zeroCreate<nativeint> segCount
    let segs = jit.Segments |> Seq.toArray
    for i = 0 to segCount - 1 do
        segBases.[i] <- segs.[i].ExecPtr
    let externalPatchCount = patchExternalCallTargetsInSegments externalCallTargets segData
    if externalPatchCount > 0 then
        eprintfn "[snapshot] patched %d process-local external call targets" externalPatchCount
    let relocPatchCount = patchJitRelocationsInSegments jitRelocations segData segBases
    if relocPatchCount > 0 then
        eprintfn "[snapshot] relocated %d embedded JIT addresses" relocPatchCount
    for i = 0 to segCount - 1 do
        let (_, bytes) = segData.[i]
        let seg = segs.[i]
        if bytes.Length > 0 then
            let execAddr = seg.Write(bytes)
            Js.Asm.Jit.JitCompiler.RegisterExecInterval(int64 execAddr, bytes.Length)
    // Compile-time mutable cells (IC slow path, TypeError throw, GC
    // trampoline).  These addresses live inside the saved JIT
    // region, so relocate them through the same segment coordinate system.
    let icSlowAddr = relocateSavedAddress segData segBases (readI64 r)
    let typeErrorAddr = relocateSavedAddress segData segBases (readI64 r)
    let gcTrampAddr = relocateSavedAddress segData segBases (readI64 r)
    let fnApplyAddr = relocateSavedAddress segData segBases (readI64 r)
    let toPrimStrAddr = relocateSavedAddress segData segBases (readI64 r)
    let toPrimNumAddr = relocateSavedAddress segData segBases (readI64 r)
    if icSlowAddr <> 0L then Js.IR.LowCodeGen.setICSlowPath icSlowAddr
    if typeErrorAddr <> 0L then Js.IR.LowCodeGen.setTypeErrorThrow typeErrorAddr
    if gcTrampAddr <> 0L then Js.IR.LowCodeGen.setGcTrampoline gcTrampAddr
    if fnApplyAddr <> 0L then Js.IR.LowCodeGen.setFnApply fnApplyAddr
    if toPrimStrAddr <> 0L then Js.IR.LowCodeGen.setToPrimStr toPrimStrAddr
    if toPrimNumAddr <> 0L then Js.IR.LowCodeGen.setToPrimNum toPrimNumAddr
    // BuiltinRegistry.initialize normally sets this after compiling the
    // builtin batch. Snapshot loading restores the batch from bytes instead.
    Js.Runtime.BuiltinRegistry.markInitializedForSnapshot ()
    // Builtin registry — re-register each pure native entry at its new address.
    // Skip entries that reach managed code. JIT-generated callback trampolines
    // embed process-local delegate addresses and must be rebuilt by normal
    // initialization helpers in the loading process.
    let builtinCount = int (readU32 r)
    for _ = 1 to builtinCount do
        let name = readString r
        let paramCount = int (readU32 r)
        let isManaged = readU8 r <> 0uy
        let mode = readBuiltinMode r
        let segIdx = int (readU32 r)
        let off = readU64 r
        if segIdx < segCount then
            let newAddr = int64 segBases.[segIdx] + int64 off
            if isManaged then
                // Keep the saved managed stub address as a placeholder. The
                // current process will register a fresh callback stub later;
                // registration patches this old entry point to jump to it so
                // cached QuoteLang call sites remain valid.
                Js.Runtime.BuiltinRegistry.registerManagedCallbackByAddressWithMode mode name newAddr paramCount
            else
                Js.Runtime.BuiltinRegistry.registerByAddressWithMode mode name newAddr paramCount
        elif isManaged then
            // Direct managed delegate address outside JIT code: cannot patch.
            ()
        else
            // Address outside any segment (unexpected). Skip.
            ()
    // These allocation slow-path targets are named builtins, not part of the
    // serialized compile-time address cells above. Rebind them to this JIT's
    // relocated entries before compiling any new code. The managed exhaustion
    // stub is subsequently patched/replaced by registerHeapExhaustedCallback.
    Js.IR.LowCodeGen.setOldAllocHandler (Js.Runtime.BuiltinRegistry.getAddress "gc_old_alloc")
    Js.IR.LowCodeGen.setHeapExhaustedHandler (Js.Runtime.BuiltinRegistry.getAddress "gc_heap_exhausted")
    let runtimeExtension =
        if fs.Position < fs.Length && readU8 r <> 0uy then
            let funcTable = readFuncTableSnapshot r |> relocateFuncTableSnapshot segData segBases
            let runtimeImage = readRuntimeImage r
            let thunkCount = int (readU32 r)
            let thunks =
                Array.init thunkCount (fun _ ->
                    let label = readString r
                    let segIdx = int (readU32 r)
                    let off = readU64 r
                    let addr =
                        if segIdx < segCount then int64 segBases.[segIdx] + int64 off else 0L
                    { Label = label; Address = addr })
                |> Array.filter (fun entry -> entry.Address <> 0L)
            Some { FuncTable = funcTable; RuntimeImage = runtimeImage; Thunks = thunks }
        else
            None
    { Jit = jit; RuntimeExtension = runtimeExtension }

/// Check a completed file before publishing it, without mapping JIT code or
/// restoring any process-global runtime state. Large code/heap blocks are
/// traversed in the file rather than copied into a second heap.
let validateForPublication (path: string) (requiredThunkLabels: string[]) : unit =
    use fs = File.OpenRead(path)
    use r = new BinaryReader(fs)
    let invalid message = failwithf "Invalid snapshot for publication: %s" message
    let remaining () = fs.Length - fs.Position
    let skip (size: int64) =
        if size < 0L || size > remaining () then invalid "truncated or invalid block length"
        fs.Seek(size, SeekOrigin.Current) |> ignore
    let count (minimumBytes: int64) =
        let n = int64 (readU32 r)
        if n > int64 Int32.MaxValue || n > remaining () / minimumBytes then
            invalid "truncated or invalid entry count"
        int n
    let block () = skip (int64 (readU32 r))
    let skipString () = block ()
    let readLabel () =
        let size = int64 (readU32 r)
        if size = 0L || size > 65536L || size > remaining () then
            invalid "invalid thunk label length"
        let bytes = r.ReadBytes(int size)
        (UTF8Encoding(false, true)).GetString(bytes)
    let checkLocation (segments: uint64[]) (segIdx: uint32) (off: uint64) =
        if uint64 segIdx >= uint64 segments.Length || off >= segments.[int segIdx] then
            invalid "invalid JIT code location"
    let magic = r.ReadBytes(MAGIC.Length)
    if magic.Length <> MAGIC.Length || Encoding.ASCII.GetString(magic) <> MAGIC then
        invalid "magic mismatch"
    if readU32 r <> VERSION then invalid "version mismatch"
    readI64 r |> ignore // creation time
    let savedKey = r.ReadBytes(32)
    if savedKey.Length <> 32
       || not (System.Linq.Enumerable.SequenceEqual(savedKey, computeSnapshotKey ())) then
        invalid "build or heap-geometry key mismatch"

    let segments =
        Array.init (count 16L) (fun _ ->
            let execBase = readU64 r
            let size = readU64 r
            if execBase = 0UL || size > uint64 (remaining ()) then
                invalid "invalid JIT segment"
            skip (int64 size)
            size)
    if not (Array.exists (fun size -> size > 0UL) segments) then invalid "missing JIT code"
    for _ = 1 to count 24L do
        let source = readU32 r
        let sourceOffset = readU64 r
        let target = readU32 r
        let targetOffset = readU64 r
        checkLocation segments source sourceOffset
        if segments.[int source] - sourceOffset < 8UL then
            invalid "truncated JIT relocation location"
        checkLocation segments target targetOffset
    for _ = 1 to count 16L do
        skipString ()
        readI64 r |> ignore
        for _ = 1 to count 12L do
            let segment = readU32 r
            let offset = readU64 r
            if uint64 segment >= uint64 segments.Length
               || offset > segments.[int segment]
               || segments.[int segment] - offset < 8UL then
                invalid "invalid external call location"
    skip 48L // six compile-time JIT addresses
    for _ = 1 to count 18L do
        skipString ()
        skip 6L // param count, managed flag, mode
        let segment = readU32 r
        let offset = readU64 r
        if segment <> 0xFFFFFFFFu && segment <> 0xFFFFFFFEu then
            checkLocation segments segment offset

    if readU8 r <> 1uy then invalid "missing runtime extension"
    let funcCount = readI32 r
    if funcCount < 0 then invalid "invalid function table count"
    let funcBytes = readU32 r
    if uint64 funcBytes <> uint64 funcCount * 8UL then
        invalid "invalid function table length"
    skip (int64 funcBytes)
    skip 24L // runtime image allocation pointer, shape count, validity cell
    skip 16L // name-symbol capacities and counts
    block () // name-symbol table
    block () // name-symbol map
    for _ = 1 to count 8L do
        skipString ()
        skip 4L
    let contextSize = readU32 r
    if contextSize = 0u then invalid "empty runtime context"
    skip (int64 contextSize)
    skip 8L // heap-byte offset
    block () // heap bytes
    block () // object start bits
    block () // object cover bytes
    skip 8L // old-space used bytes
    skip 8L // permanent-space offset
    block () // permanent bytes
    block () // shapes
    block () // validity cells
    for _ = 1 to count 16L do
        skip 8L // native table count
        block () // entries
        let heads = count 8L
        skip (int64 heads * 8L)

    let required = System.Collections.Generic.HashSet<string>(StringComparer.Ordinal)
    for label in requiredThunkLabels do
        if String.IsNullOrEmpty label || not (required.Add label) then
            invalid "invalid or duplicate required thunk label"
    let seen = System.Collections.Generic.HashSet<string>(StringComparer.Ordinal)
    for _ = 1 to count 16L do
        let label = readLabel ()
        if not (seen.Add label) then invalid (sprintf "duplicate thunk label %s" label)
        let segment = readU32 r
        let offset = readU64 r
        checkLocation segments segment offset
    for label in required do
        if not (seen.Contains label) then invalid (sprintf "missing thunk %s" label)
    if fs.Position <> fs.Length then invalid "unexpected trailing bytes"
