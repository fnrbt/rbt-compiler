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
///   version       : u32      = 18
///   created_unix  : i64      = unix epoch seconds (for staleness checks)
///   source_hash   : 32 bytes = SHA-256 over the MVIDs of the assemblies in the
///                              application directory and the heap geometry; if the loader
///                              recomputes a different hash, the snapshot is
///                              treated as stale and ignored
///
///   jit_segment_count : u32
///   per segment:
///     exec_base       : u64   = address the segment was compiled at (and is mapped at)
///     used_size       : u64
///   zero padding to the next page; then per segment its used_size bytes of code,
///   padded with int3 to whole pages (the shared code image: docs/SHARED-CODE-IMAGE.md)
///
///   jit_relocation_count : u32   (applied by the private-copy fallback; the
///                                 site records are also re-registered on load)
///   per relocation:
///     kind           : u8    = 1 site (JitCompiler.RecordedSites: re-filled with
///                              IMasm.PatchSite), 0 legacy x64 movabs imm64 found by scan
///     site_kind      : u8    = SiteKind (0 ShortBranch, 1 LongBranch, 2 AddressOf, 3 Imm64)
///     source_segment : u32
///     source_offset  : u64   = segment offset of the site (kind 1) / of the imm64 (kind 0)
///     target_segment : i32   = -1: target_offset is an absolute address outside JIT code
///     target_offset  : u64   = target as segment-relative offset (or absolute)
///
///   import_slot_count : u32
///   per slot (in slot order):
///     key_len     : u32
///     key         : key_len bytes (UTF-8)
///     slot        : u32      = index in Js.Asm.Memory.ImportSlots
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
///   static_stack_map_present : u8     // 0 = absent / InlineBitmapFrame, 1 = present
///   if present:
///     entry_count            : u32
///     bitmap_pool_words      : u32
///     per entry (36 bytes, position-independent):
///       segment_idx          : u32    // index into jit_segments
///       code_offset          : u64    // byte offset within segment (< used_size)
///       base_offset          : i32    // NativeSafepointEntry.BaseOffset  (+8)
///       slot_count           : u16    // NativeSafepointEntry.SlotCount   (+12)
///       flags                : u16    // bit 0 = FlagArgsArea (1), bit 1 = FlagInlineBitmap (2) (+14)
///       bitmap_lo            : u64    // inline word if FlagInlineBitmap else wordCount (+16)
///       bitmap_off           : u64    // byte offset into bitmap_pool if !FlagInlineBitmap else 0 (+24)
///     bitmap_pool            : bitmap_pool_words * u64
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
let private VERSION = 18u

/// Start-up phase marks: the host sets it to time snapshot loading (no-op by default).
let mutable phaseProbe: string -> unit = ignore

/// Gate noisy snapshot/runtime startup diagnostics behind JS_SNAPSHOT_TRACE=1.
let traceEnabled () =
    Environment.GetEnvironmentVariable "JS_SNAPSHOT_TRACE" = "1"

type RuntimeThunkEntry =
    { Label: string
      Address: int64 }

type RuntimeExtension =
    { FuncTable: Js.Runtime.FuncTable.Snapshot
      FuncTableRestored: bool
      RuntimeImage: Js.Runtime.RuntimeImageData.Image
      BrowserRuntimeImage: Js.Runtime.RuntimeImageData.Image option
      Thunks: RuntimeThunkEntry[] }

type private JitSegmentSnapshot =
    { ExecBase: nativeint
      Bytes: byte[] }

type private JitRelocationSnapshot =
    { /// 1: a recorded site (re-filled with IMasm.PatchSite); 0: legacy x64 movabs imm64 (8 raw bytes).
      Kind: byte
      SiteKind: byte
      SourceSegment: int
      SourceOffset: int
      /// -1: TargetOffset is an absolute address outside JIT code (kind 1 only).
      TargetSegment: int
      TargetOffset: int64 }

let private siteKindByte (k: Js.Asm.BackendInterface.SiteKind) =
    match k with
    | Js.Asm.BackendInterface.SiteKind.ShortBranch -> 0uy
    | Js.Asm.BackendInterface.SiteKind.LongBranch -> 1uy
    | Js.Asm.BackendInterface.SiteKind.AddressOf -> 2uy
    | Js.Asm.BackendInterface.SiteKind.Imm64 -> 3uy

let private siteKindOfByte (b: byte) =
    match b with
    | 0uy -> Js.Asm.BackendInterface.SiteKind.ShortBranch
    | 1uy -> Js.Asm.BackendInterface.SiteKind.LongBranch
    | 2uy -> Js.Asm.BackendInterface.SiteKind.AddressOf
    | 3uy -> Js.Asm.BackendInterface.SiteKind.Imm64
    | b -> failwithf "Snapshot: unknown site kind %d" b


/// The build identity of the running engine: the module version id of every
/// managed assembly in the application directory (name-sorted). The compiler
/// writes a new MVID whenever an assembly's content changes, so a rebuild of
/// the engine, the compiler, the assembler, the app or a language pack gives a
/// different identity. A file that is not a managed assembly contributes its bytes.
let private mvidCacheMagic = 0x4D564944u
let private mvidCacheVersion = 1u

let private readMvidCache (cachePath: string) (files: string[]) : byte[] option =
    try
        if not (File.Exists cachePath) then None
        else
            use fs = new FileStream(cachePath, FileMode.Open, FileAccess.Read, FileShare.ReadWrite ||| FileShare.Delete)
            use r = new BinaryReader(fs)
            if r.ReadUInt32() <> mvidCacheMagic || r.ReadUInt32() <> mvidCacheVersion then None
            else
                let count = r.ReadInt32()
                if count <> files.Length then None
                else
                    use ms = new MemoryStream()
                    let mutable ok = true
                    let mutable i = 0
                    while ok && i < count do
                        let name = r.ReadString()
                        let len = r.ReadInt64()
                        let mtime = r.ReadInt64()
                        let idLen = r.ReadInt32()
                        let fileName = Path.GetFileName files.[i]
                        if name <> fileName || idLen < 0 || idLen > 256 then ok <- false
                        else
                            let fi = FileInfo(files.[i])
                            if not fi.Exists || fi.Length <> len || fi.LastWriteTimeUtc.Ticks <> mtime then ok <- false
                            else
                                let idBytes = r.ReadBytes(idLen)
                                if idBytes.Length <> idLen then ok <- false
                                else
                                    let nameBytes = Encoding.UTF8.GetBytes(fileName)
                                    ms.Write(nameBytes, 0, nameBytes.Length)
                                    ms.Write(idBytes, 0, idBytes.Length)
                        i <- i + 1
                    if ok then Some (ms.ToArray()) else None
    with _ -> None

let private writeMvidCache (cachePath: string) (entries: (string * int64 * int64 * byte[])[]) =
    try
        let tmp = cachePath + "." + string Environment.ProcessId + ".tmp"
        do
            use fs = new FileStream(tmp, FileMode.Create, FileAccess.Write, FileShare.None)
            use w = new BinaryWriter(fs)
            w.Write(mvidCacheMagic)
            w.Write(mvidCacheVersion)
            w.Write(entries.Length)
            for name, len, mtime, idBytes in entries do
                w.Write(name)
                w.Write(len)
                w.Write(mtime)
                w.Write(idBytes.Length)
                w.Write(idBytes)
        File.Move(tmp, cachePath, true)
    with _ -> ()

let private binaryIdentity () : byte[] =
    let baseDir = AppContext.BaseDirectory
    let files =
        if Directory.Exists baseDir then
            Directory.GetFiles(baseDir, "*.dll", SearchOption.TopDirectoryOnly)
            |> Array.sortWith (fun a b -> String.CompareOrdinal(Path.GetFileName a, Path.GetFileName b))
        else [||]
    let cachePath = Path.Combine(baseDir, ".rbt-mvid.cache")
    match (if files.Length > 0 then readMvidCache cachePath files else None) with
    | Some cached -> cached
    | None ->
        use ms = new MemoryStream()
        let entries = Array.zeroCreate<string * int64 * int64 * byte[]> files.Length
        let mutable cacheable = files.Length > 0
        for i = 0 to files.Length - 1 do
            let path = files.[i]
            let fileName = Path.GetFileName path
            let nameBytes = Encoding.UTF8.GetBytes(fileName)
            ms.Write(nameBytes, 0, nameBytes.Length)
            let len, mtime =
                try
                    let fi = FileInfo(path)
                    fi.Length, fi.LastWriteTimeUtc.Ticks
                with _ ->
                    cacheable <- false
                    0L, 0L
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
            entries.[i] <- (fileName, len, mtime, id)
        if cacheable then writeMvidCache cachePath entries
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
    phaseProbe "snapshot.key.binary-identity"
    ms.Write(binId, 0, binId.Length)
    // The image's references depend on where old space starts.
    let heapEnv = match Environment.GetEnvironmentVariable "JS_HEAP_SIZE_MB" with null -> "" | s -> s
    let nurseryEnv = match Environment.GetEnvironmentVariable "JS_GC_NURSERY_KB" with null -> "" | s -> s
    let archStr =
        match Js.Asm.Target.current with
        | Js.Asm.Target.X64 -> "X64"
        | Js.Asm.Target.Arm64 -> "Arm64"
        | Js.Asm.Target.Ppc64BE -> "Ppc64BE"
        | Js.Asm.Target.Ppc32BE -> "Ppc32BE"
    let stackMapFlag = if Js.Runtime.BuiltinRegistry.staticStackMapEnabled () then "1" else "0"
    let geometry =
        Encoding.UTF8.GetBytes(
            String.Concat(
                "heap=", heapEnv,
                " nursery=", nurseryEnv,
                " arch=", archStr,
                " page=", string Environment.SystemPageSize,
                " stackmap=", stackMapFlag))
    ms.Write(geometry, 0, geometry.Length)
    sha.ComputeHash(ms.ToArray())

let computeSnapshotKeyHex () : string =
    Convert.ToHexString(computeSnapshotKey ())

let mutable private lastValidatedKeyHex : string option = None

let tryGetValidatedKeyHex () : string option = lastValidatedKeyHex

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

let private writeU16 (w: BinaryWriter) (v: uint16) = w.Write(v)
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

/// Copy one range of emitted code (a shared image or a writable segment) out of
/// its executable view, so the file writer and the relocation builder see the
/// same bytes.
let private captureCodeRange (execBase: nativeint, usedBytes: int) =
    let bytes = Array.zeroCreate<byte> usedBytes
    if usedBytes > 0 then
        Marshal.Copy(execBase, bytes, 0, usedBytes)
    { ExecBase = execBase; Bytes = bytes }

let private captureJitSegments (jit: Js.Asm.Jit.JitCompiler) =
    jit.CodeRanges |> Array.map captureCodeRange

let private PageSize = int64 (max 4096 Environment.SystemPageSize)

let private pageAlign (n: int64) = (n + PageSize - 1L) &&& ~~~(PageSize - 1L)

/// File offset of each segment's code: the first page after the segment table,
/// each segment padded to whole pages, so the loader can map it directly.
let private segmentFileOffsets (tableEnd: int64) (sizes: int64[]) =
    let offsets = Array.zeroCreate<int64> sizes.Length
    let mutable at = pageAlign tableEnd
    for i = 0 to sizes.Length - 1 do
        offsets.[i] <- at
        at <- at + pageAlign sizes.[i]
    offsets, at

let private writeJitSegments (w: BinaryWriter) (fs: FileStream) (segs: JitSegmentSnapshot[]) =
    writeU32 w (uint32 segs.Length)
    for seg in segs do
        writeU64 w (uint64 (int64 seg.ExecBase))
        writeU64 w (uint64 seg.Bytes.Length)
    w.Flush()
    let offsets, codeEnd = segmentFileOffsets fs.Position (segs |> Array.map (fun seg -> int64 seg.Bytes.Length))
    for i = 0 to segs.Length - 1 do
        w.Flush()
        // Zero padding up to the page; the code's own last page is padded with int3.
        let gap = offsets.[i] - fs.Position
        if gap > 0L then writeBytes w (Array.zeroCreate<byte> (int gap))
        writeBytes w segs.[i].Bytes
        let tail = pageAlign (int64 segs.[i].Bytes.Length) - int64 segs.[i].Bytes.Length
        if tail > 0L then writeBytes w (Array.create (int tail) 0xCCuy)
    w.Flush()
    if fs.Position < codeEnd then writeBytes w (Array.zeroCreate<byte> (int (codeEnd - fs.Position)))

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
    let bump key (example: unit -> string) =
        counts.[key] <- (match counts.TryGetValue key with | true, v -> v + 1 | _ -> 1)
        let list =
            match examples.TryGetValue key with
            | true, l -> l
            | _ ->
                let l = System.Collections.Generic.List<string>()
                examples.[key] <- l
                l
        if list.Count < 4 then list.Add(example ())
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
                | Some _ -> bump (sprintf "%s -> JIT code" form) (fun () -> describe segIdx i)
                | None ->
                    match findMapping imm with
                    | Some m ->
                        let label =
                            if m.Path <> "" then m.Path
                            else sprintf "anonymous mapping at 0x%X (%s)" m.Start m.Perms
                        bump (sprintf "%s -> %s" form label) (fun () -> sprintf "%s imm=0x%X" (describe segIdx i) imm)
                    | None -> constants <- constants + 1
    eprintfn "[snapshot-inventory] code bytes: %d in %d segment(s); unmapped movabs immediates (constants): %d"
        (segs |> Array.sumBy (fun s -> s.Bytes.Length)) segs.Length constants
    for kv in counts |> Seq.sortByDescending (fun kv -> kv.Value) do
        eprintfn "[snapshot-inventory] %6d %s" kv.Value kv.Key
        for example in examples.[kv.Key] do
            eprintfn "[snapshot-inventory]          e.g. %s" example

[<DllImport("/usr/lib/libSystem.B.dylib")>]
extern int mach_vm_region(int task, uint64& address, uint64& size, int flavor, nativeint info, uint32& count, uint32& objectName)

/// The engine's fixed-address reservations (code base 0x4600.., heap and its cells
/// 0x5000.., FuncTable 0x52.., import table / exec intervals 0x53.., IC/shape
/// tables 0x54..): an address in this window means the same thing in every process.
let private isFixedReservation (addr: int64) = addr >= 0x400000000000L && addr < 0x560000000000L

/// A value that is an address of this process that the next process will not share:
/// inside a mapping of this process (Linux /proc/self/maps; macOS mach_vm_region,
/// above 1 TiB only), outside the fixed reservations.
let private processLocalAddressClassifier () : int64 -> string option =
    let mappings = readProcMappings () |> Array.sortBy (fun m -> m.Start)
    if mappings.Length = 0 then
        // No /proc (macOS): mach_vm_region finds the first region at or above an
        // address; the address is mapped when that region starts at or below it.
        // (VM_REGION_BASIC_INFO_64: protection is its first field.)
        let task =
            try
                let lib = NativeLibrary.Load "/usr/lib/libSystem.B.dylib"
                Some (Marshal.ReadInt32(NativeLibrary.GetExport(lib, "mach_task_self_")))
            with _ -> None
        let info = Marshal.AllocHGlobal 256
        let isMapped (addr: int64) =
            match task with
            | None -> true
            | Some t ->
                let mutable a = uint64 addr
                let mutable size = 0UL
                let mutable count = 9u      // VM_REGION_BASIC_INFO_COUNT_64
                let mutable obj = 0u
                // Mapped and accessible (a PROT_NONE reservation, such as the .NET GC's, holds nothing).
                mach_vm_region(t, &a, &size, 9, info, &count, &obj) = 0 && a <= uint64 addr
                && Marshal.ReadInt32 info <> 0
        fun addr ->
            // Below 1 TiB (the dyld shared cache, the .NET runtime's own mappings) a mapped
            // address and a tagged constant cannot be told apart here: not reported.
            if addr >= 0x10000000000L && addr < 0x800000000000L && not (isFixedReservation addr) && isMapped addr then
                Some "a mapping of this process"
            else None
    else
        fun addr ->
            if isFixedReservation addr then None
            else
                let mutable lo = 0
                let mutable hi = mappings.Length - 1
                let mutable found = None
                while Option.isNone found && lo <= hi do
                    let mid = (lo + hi) / 2
                    let m = mappings.[mid]
                    if addr < m.Start then hi <- mid - 1
                    elif addr >= m.End then lo <- mid + 1
                    else found <- Some m
                // A PROT_NONE reservation holds nothing an address could name.
                match found with
                | Some m when not (m.Perms.StartsWith "---") ->
                    Some (if m.Path <> "" then m.Path else sprintf "anonymous mapping at 0x%X (%s)" m.Start m.Perms)
                | _ -> None

/// Every recorded site whose target is outside the captured JIT code must name the
/// same thing in the next process: a fixed reservation or a plain constant. A
/// process-local target (a libc export, a managed delegate, a non-fixed mapping)
/// would be stale after load and nothing re-binds it; such a call must go through
/// an import slot (Js.Asm.Memory.ImportSlots), whose table is at a fixed address.
let private checkSiteTargetsAreStable (segs: JitSegmentSnapshot[]) (relocs: seq<JitRelocationSnapshot>) =
    let classify = processLocalAddressClassifier ()
    let found = System.Collections.Generic.List<string>()
    for r in relocs do
        if r.TargetSegment < 0 then
            match classify r.TargetOffset with
            | Some what ->
                let addr = int64 segs.[r.SourceSegment].ExecBase + int64 r.SourceOffset
                let where =
                    match Js.Compile.Compile.tryDescribeCodeAddress addr with
                    | Some d -> d
                    | None -> sprintf "seg%d+0x%X" r.SourceSegment r.SourceOffset
                found.Add(sprintf "site (kind %d) at %s -> 0x%X in %s" r.SiteKind where r.TargetOffset what)
            | None -> ()
    if found.Count > 0 then
        for line in found |> Seq.truncate 40 do eprintfn "[snapshot] process-local site target: %s" line
        failwithf "Snapshot code has %d site(s) targeting a process-local address (first: %s); such a target must go through an import slot (Js.Asm.Memory.ImportSlots)" found.Count found.[0]

/// AArch64 snapshots are opt-in until verified on every AArch64 OS.
let private arm64SnapshotsDisabled () =
    Js.Asm.Target.isArm64 () && Environment.GetEnvironmentVariable "JS_SNAPSHOT_ARM64" <> "1"

let private snapshotVerifyEnabled () =
    match Environment.GetEnvironmentVariable "JS_SNAPSHOT_VERIFY" with
    | "1" | "true" | "True" | "TRUE" -> true
    | _ -> false

/// JS_SNAPSHOT_VERIFY=1, at save (x64: every `movabs` imm64; AArch64: every `movz/movk`
/// run): check 64-bit immediates of the captured code that are not covered by a
/// recorded site's operand. A mapped address here would have been materialised as
/// a plain immediate (no site, so nothing relocates it) and be stale in the next process.
let private scanForUnrecordedProcessLocalAddresses (segs: JitSegmentSnapshot[]) (relocs: seq<JitRelocationSnapshot>) =
    let classify = processLocalAddressClassifier ()
    let found = System.Collections.Generic.List<string>()
    let describeAt segIdx (off: int) =
        let addr = int64 segs.[segIdx].ExecBase + int64 off
        match Js.Compile.Compile.tryDescribeCodeAddress addr with
        | Some d -> sprintf "%s (seg%d+0x%X)" d segIdx off
        | None -> sprintf "seg%d+0x%X" segIdx off
    // `isImmediate`: the value is certainly an instruction's 64-bit immediate (a
    // movabs, a movz/movk run), not just eight code bytes.
    let consider segIdx (off: int) (v: int64) (isImmediate: bool) =
        match locateAddressInCapturedSegments segs v with
        | Some (tseg, toff) ->
            // A JIT address as a plain immediate: nothing relocates it on AArch64,
            // and on x64 only the legacy movabs scan (record kind 0) does.
            if isImmediate then
                let bytes = segs.[segIdx].Bytes
                let lo = max 0 (off - 24)
                let context = BitConverter.ToString(bytes, lo, min (off + 8) bytes.Length - lo)
                found.Add(sprintf "0x%X (JIT code seg%d+0x%X) as a plain immediate at %s [code before it: %s]" v tseg toff (describeAt segIdx off) context)
        | None when isImmediate && Js.Asm.Jit.JitCompiler.IsCodeAddress v ->
            found.Add(sprintf "0x%X (JIT code outside the snapshot) at %s" v (describeAt segIdx off))
        | None when isImmediate ->
            match classify v with
            | Some what -> found.Add(sprintf "0x%X (%s) at %s" v what (describeAt segIdx off))
            | None -> ()
        | None -> ()
    if Js.Asm.Target.isX64 () then
        let covered = System.Collections.Generic.HashSet<struct (int * int)>()
        for r in relocs do
            // An x64 Imm64 site is `REX.W B8+r imm64`: its operand starts 2 bytes in.
            if r.Kind = 1uy then
                for k in 0 .. 10 do covered.Add(struct (r.SourceSegment, r.SourceOffset + k)) |> ignore
        for segIdx = 0 to segs.Length - 1 do
            let bytes = segs.[segIdx].Bytes
            for off = 0 to bytes.Length - 8 do
                let v = BitConverter.ToInt64(bytes, off)
                if v >= 0x10000L && not (covered.Contains(struct (segIdx, off))) then
                    let isMovabs =
                        off >= 2 && (bytes.[off - 2] = 0x48uy || bytes.[off - 2] = 0x49uy)
                        && bytes.[off - 1] >= 0xB8uy && bytes.[off - 1] <= 0xBFuy
                    consider segIdx off v isMovabs
    else
        // AArch64: a 64-bit immediate is a `movz` followed by `movk`s of the same
        // register (MovImm64Fixed and wide MovImm alike); decode every such run.
        let covered = System.Collections.Generic.HashSet<struct (int * int)>()
        for r in relocs do covered.Add(struct (r.SourceSegment, r.SourceOffset)) |> ignore
        for segIdx = 0 to segs.Length - 1 do
            let bytes = segs.[segIdx].Bytes
            let word i = BitConverter.ToUInt32(bytes, i)
            let mutable off = 0
            while off + 8 <= bytes.Length do
                let w = word off
                if w &&& 0xFF800000u = 0xD2800000u then
                    let rd = w &&& 31u
                    let mutable v = int64 ((w >>> 5) &&& 0xFFFFu) <<< (16 * int ((w >>> 21) &&& 3u))
                    let mutable j = off + 4
                    while j + 4 <= bytes.Length && (word j &&& 0xFF800000u) = 0xF2800000u && (word j &&& 31u) = rd do
                        let k = word j
                        let shift = 16 * int ((k >>> 21) &&& 3u)
                        v <- (v &&& ~~~(0xFFFFL <<< shift)) ||| (int64 ((k >>> 5) &&& 0xFFFFu) <<< shift)
                        j <- j + 4
                    if j > off + 4 && not (covered.Contains(struct (segIdx, off))) then
                        consider segIdx off v true
                    off <- j
                else off <- off + 4
    eprintfn "[snapshot-verify] unrecorded addresses in code: %d" found.Count
    if found.Count > 0 then
        for line in found |> Seq.truncate 60 do eprintfn "[snapshot-verify]   %s" line
        failwithf "JS_SNAPSHOT_VERIFY: snapshot code embeds %d address(es) outside recorded sites (first: %s)" found.Count found.[0]

/// JS_SNAPSHOT_VERIFY=1, after load: every recorded site of the loaded code holds
/// its target in this process (relocated or, for the shared image, as saved).
let private verifyLoadedSites (jit: Js.Asm.Jit.JitCompiler) (relocs: JitRelocationSnapshot[]) (bases: nativeint[]) (lengths: int64[]) =
    let masm = Js.Asm.Masm.current ()
    let code = Array.init bases.Length (fun i -> if lengths.[i] > 0L then jit.ReadCode(int64 bases.[i], int lengths.[i]) else [||])
    let mutable bad = 0
    let mutable checkedSites = 0
    for r in relocs do
        if r.Kind = 1uy && r.SourceSegment < bases.Length then
            let expected =
                if r.TargetSegment >= 0 then int64 bases.[r.TargetSegment] + r.TargetOffset else r.TargetOffset
            let site : Js.Asm.BackendInterface.Site = { Kind = siteKindOfByte r.SiteKind; Pos = r.SourceOffset }
            let actual = masm.ReadSite(code.[r.SourceSegment], 0, site, int64 bases.[r.SourceSegment] + int64 r.SourceOffset)
            checkedSites <- checkedSites + 1
            if actual <> expected then
                bad <- bad + 1
                if bad <= 20 then
                    eprintfn "[snapshot-verify] site seg%d+0x%X (kind %d): holds 0x%X, expected 0x%X"
                        r.SourceSegment r.SourceOffset r.SiteKind actual expected
    eprintfn "[snapshot-verify] loaded sites checked: %d, wrong: %d" checkedSites bad
    if bad > 0 then failwithf "JS_SNAPSHOT_VERIFY: %d loaded site(s) do not hold their target" bad

/// The relocations of the captured code: every site the JitCompiler recorded
/// (WriteCodeWithSites, PatchLiveCode, veneers; the last record of a position
/// wins), plus, on x64 only and until the last AddrPatch/raw-byte writer is gone,
/// the legacy scan for `movabs r64, imm64` whose immediate points into JIT code.
let private buildJitRelocations (jit: Js.Asm.Jit.JitCompiler) (segs: JitSegmentSnapshot[]) : JitRelocationSnapshot[] =
    let relocs = System.Collections.Generic.List<JitRelocationSnapshot>()
    let siteRelocs = System.Collections.Generic.Dictionary<struct (int * int), JitRelocationSnapshot>()
    let mutable outside = 0
    for (blockAddr, sites) in jit.RecordedSites do
        for es in sites do
            let siteAddr = blockAddr + int64 es.Site.Pos
            match locateAddressInCapturedSegments segs siteAddr with
            | Some (srcIdx, srcOff) ->
                let tgtSeg, tgtOff =
                    match locateAddressInCapturedSegments segs es.Target with
                    | Some (t, o) -> t, o
                    | None -> -1, es.Target
                siteRelocs.[struct (srcIdx, int srcOff)] <-
                    { Kind = 1uy
                      SiteKind = siteKindByte es.Site.Kind
                      SourceSegment = srcIdx
                      SourceOffset = int srcOff
                      TargetSegment = tgtSeg
                      TargetOffset = tgtOff }
            | None -> outside <- outside + 1
    relocs.AddRange siteRelocs.Values
    checkSiteTargetsAreStable segs siteRelocs.Values
    if snapshotVerifyEnabled () then scanForUnrecordedProcessLocalAddresses segs siteRelocs.Values
    if relocDebugEnabled () then
        eprintfn "[snapshot-reloc] recorded sites: %d, %d of them with a target outside JIT code (this process); sites outside the captured code: %d"
            siteRelocs.Count (siteRelocs.Values |> Seq.filter (fun r -> r.TargetSegment < 0) |> Seq.length) outside
    for sourceIdx = 0 to segs.Length - 1 do
        let bytes = segs.[sourceIdx].Bytes
        if Js.Asm.Target.isX64 () && bytes.Length >= 10 then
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
                            { Kind = 0uy
                              SiteKind = 3uy
                              SourceSegment = sourceIdx
                              SourceOffset = offset
                              TargetSegment = targetIdx
                              TargetOffset = targetOff })
                    | None -> ()
    let result = relocs.ToArray()
    if relocDebugEnabled () && Js.Asm.Target.isX64 () then
        reportEmbeddedAddressInventory segs
    match Environment.GetEnvironmentVariable("JS_SNAPSHOT_RELOC_DEBUG") with
    | "1" | "true" | "True" | "TRUE" ->
        let counts = System.Collections.Generic.Dictionary<string, int>()
        // Labels are looked up linearly through every code block: only a sample.
        for reloc in result |> Seq.filter (fun r -> r.TargetSegment >= 0) |> Seq.truncate 2000 do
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
        writeU8 w reloc.Kind
        writeU8 w reloc.SiteKind
        writeU32 w (uint32 reloc.SourceSegment)
        writeU64 w (uint64 reloc.SourceOffset)
        writeI32 w reloc.TargetSegment
        writeU64 w (uint64 reloc.TargetOffset)

/// The import table's slot assignment, and a check that no process-local call
/// target is left in the code: every 8-byte value of the code is compared with the
/// current target of every import slot (libm exports, managed delegates). Such a
/// value would be wrong in the next process, and nothing patches code any more.
let private writeImportSlots (w: BinaryWriter) (segments: JitSegmentSnapshot[]) =
    let entries = Js.Asm.Memory.ImportSlots.entries ()
    let keysByTarget = System.Collections.Generic.Dictionary<uint64, string>()
    for (key, _) in entries do
        let target = Js.Asm.Memory.ImportSlots.get key
        if target <> 0L then keysByTarget.[int64BitsToUInt64 target] <- key
    let found = System.Collections.Generic.List<string>()
    if keysByTarget.Count > 0 then
        for segIdx = 0 to segments.Length - 1 do
            let bytes = segments.[segIdx].Bytes
            for offset = 0 to bytes.Length - 8 do
                match keysByTarget.TryGetValue(BitConverter.ToUInt64(bytes, offset)) with
                | true, key ->
                    let addr = int64 segments.[segIdx].ExecBase + int64 offset
                    let where =
                        match Js.Compile.Compile.tryDescribeCodeAddress addr with
                        | Some d -> d
                        | None -> sprintf "seg%d+0x%X" segIdx offset
                    found.Add(sprintf "%s at %s" key where)
                | _ -> ()
    if relocDebugEnabled () then
        for (key, index) in entries do
            eprintfn "[snapshot-import] slot %4d %s = 0x%X" index key (Js.Asm.Memory.ImportSlots.get key)
        eprintfn "[snapshot-import] %d import slots; process-local targets embedded in code: %d" entries.Length found.Count
    if found.Count > 0 then
        for line in found |> Seq.truncate 20 do eprintfn "[snapshot] embedded process-local address: %s" line
        failwithf "Snapshot code embeds %d process-local call target address(es) (first: %s); such a call must go through an import slot (Js.Asm.Memory.ImportSlots)" found.Count found.[0]
    writeU32 w (uint32 entries.Length)
    for (key, index) in entries do
        writeString w key
        writeU32 w (uint32 index)

/// Fill the restored import slots with this process's targets. Managed callback
/// slots are filled when the callback is registered; others must resolve.
let private resolveImportSlots (entries: (string * int)[]) =
    let mutable unresolved = 0
    for (key, _) in entries do
        let resolved =
            match Js.Asm.LinuxIpc.OsNative.tryResolveImportKey key with
            | Some addr -> Some addr
            | None ->
            match Js.IR.LowCodeGen.tryResolveSnapshotExternalCallTarget key with
            | Some addr -> Some addr
            | None -> Js.Compile.Compile.tryResolveSnapshotExternalCallTarget key
        match resolved with
        | Some addr when addr <> 0L -> Js.Asm.Memory.ImportSlots.set key addr
        | _ -> unresolved <- unresolved + 1
    unresolved

let private relocateSavedAddress
    (savedSegments: (nativeint * int64)[])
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
            let (savedBaseNative, length) = savedSegments.[i]
            let savedBase = int64 savedBaseNative
            let savedEnd = savedBase + length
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
    let masm = Js.Asm.Masm.current ()
    for reloc in relocs do
        if reloc.SourceSegment >= 0
           && reloc.SourceSegment < segData.Length
           && reloc.TargetSegment < newSegmentBases.Length then
            let (_, sourceBytes) = segData.[reloc.SourceSegment]
            let newTarget =
                if reloc.TargetSegment >= 0 then int64 newSegmentBases.[reloc.TargetSegment] + reloc.TargetOffset
                else reloc.TargetOffset
            if reloc.Kind = 1uy then
                if reloc.SourceOffset >= 0 && reloc.SourceOffset < sourceBytes.Length then
                    let site : Js.Asm.BackendInterface.Site = { Kind = siteKindOfByte reloc.SiteKind; Pos = reloc.SourceOffset }
                    let siteAddr = int64 newSegmentBases.[reloc.SourceSegment] + int64 reloc.SourceOffset
                    masm.PatchSite(sourceBytes, 0, site, siteAddr, newTarget)
                    patched <- patched + 1
            elif reloc.TargetSegment >= 0 && reloc.SourceOffset >= 0 && reloc.SourceOffset <= sourceBytes.Length - 8 then
                Buffer.BlockCopy(BitConverter.GetBytes(newTarget), 0, sourceBytes, reloc.SourceOffset, 8)
                patched <- patched + 1
    patched

/// Register the site relocations of loaded code with the new JitCompiler (at the
/// segment bases the code now runs at), so a snapshot taken later records them.
let private reRecordSites (jit: Js.Asm.Jit.JitCompiler) (relocs: JitRelocationSnapshot[]) (bases: nativeint[]) =
    for group in relocs |> Array.filter (fun r -> r.Kind = 1uy && r.SourceSegment < bases.Length) |> Array.groupBy (fun r -> r.SourceSegment) do
        let (segIdx, rs) = group
        let sites =
            rs
            |> Array.map (fun r ->
                let target =
                    if r.TargetSegment >= 0 && r.TargetSegment < bases.Length then int64 bases.[r.TargetSegment] + r.TargetOffset
                    else r.TargetOffset
                ({ Site = { Kind = siteKindOfByte r.SiteKind; Pos = r.SourceOffset }; Target = target } : Js.Asm.Masm.ExternalSite))
        jit.AddRecordedSites(int64 bases.[segIdx], sites)

let private relocateFuncTableSnapshot
    (savedSegments: (nativeint * int64)[])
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
    for (execBase, length) in jit.CodeRanges do
        let segBase = int64 execBase
        let segEnd = segBase + int64 length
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

/// Serialize static PC->frame-layout stack maps as position-independent
/// `(segment_idx, code_offset, base_offset, slot_count, flags, bitmap_lo, bitmap_off)`
/// records (36 bytes each) followed by the overflow `bitmap_pool`.
let private writeStaticStackMap (w: BinaryWriter) (jit: Js.Asm.Jit.JitCompiler) =
    if not (Js.Runtime.BuiltinRegistry.staticStackMapEnabled ()) then
        writeU8 w 0uy
    else
        let records = Js.Runtime.BuiltinRegistry.snapshotStaticStackMapRecords ()
        if records.Length = 0 then
            writeU8 w 0uy
        else
            let entries = System.Collections.Generic.List<struct (uint32 * uint64 * int32 * uint16 * uint16 * uint64 * uint64)>(records.Length)
            let pool = System.Collections.Generic.List<uint64>()
            for (absRetIp, baseOffset, slotCount, bitmapWords, argsArea) in records do
                match locateAddressInSegments jit (int64 absRetIp) with
                | Some (segIdx, codeOffset) ->
                    if slotCount < 0 || slotCount > int UInt16.MaxValue then
                        failwithf "Snapshot: static stack map slotCount %d out of uint16 range for returnIp 0x%X" slotCount absRetIp
                    let isInline = slotCount <= 64 && bitmapWords.Length <= 1
                    let mutable flags = if argsArea then Js.IR.JitConvention.StaticStackMap.FlagArgsArea else 0us
                    let bitmapLo, bitmapOff =
                        if isInline then
                            flags <- flags ||| Js.IR.JitConvention.StaticStackMap.FlagInlineBitmap
                            let w0 = if bitmapWords.Length = 1 then bitmapWords.[0] else 0UL
                            w0, 0UL
                        else
                            let offBytes = uint64 pool.Count * 8UL
                            for word in bitmapWords do pool.Add word
                            uint64 bitmapWords.Length, offBytes
                    entries.Add(struct (uint32 segIdx, uint64 codeOffset, int32 baseOffset, uint16 slotCount, flags, bitmapLo, bitmapOff))
                | None -> ()
            if entries.Count = 0 then
                writeU8 w 0uy
            else
                writeU8 w 1uy
                writeU32 w (uint32 entries.Count)
                writeU32 w (uint32 pool.Count)
                for struct (segIdx, codeOffset, baseOffset, slotCount, flags, bitmapLo, bitmapOff) in entries do
                    writeU32 w segIdx
                    writeU64 w codeOffset
                    writeI32 w baseOffset
                    writeU16 w slotCount
                    writeU16 w flags
                    writeU64 w bitmapLo
                    writeU64 w bitmapOff
                for word in pool do
                    writeU64 w word

let private writeNameSymbolsSnapshot (w: BinaryWriter) (image: Js.Runtime.NameSymbols.Snapshot) =
    writeI32 w image.Capacity
    writeI32 w image.Count
    writeI32 w image.MapCapacity
    writeI32 w image.MapUsed
    writeByteArray w image.TableBytes
    writeByteArray w image.MapBytes

let private writeRuntimeImage (w: BinaryWriter) (fs: FileStream) (image: Js.Runtime.RuntimeImageData.Image) =
    eprintfn "[snap-size]   image: heap=%.1fMB permanent=%.1fMB shape=%.1fMB ctx=%dKB nameTbl=%dKB nameMap=%dKB validity=%dKB propNameCache=%d"
        (float image.HeapBytes.Length / 1048576.0) (float image.PermanentBytes.Length / 1048576.0)
        (float image.ShapeBytes.Length / 1048576.0) (image.ContextBytes.Length / 1024)
        (image.NameSymbols.TableBytes.Length / 1024) (image.NameSymbols.MapBytes.Length / 1024)
        (image.ValidityBytes.Length / 1024) image.PropNameStringCache.Length
    w.Flush()
    let lenPos = fs.Position
    writeI64 w 0L
    w.Flush()
    let payloadStart = fs.Position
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
    w.Flush()
    let payloadEnd = fs.Position
    fs.Seek(lenPos, SeekOrigin.Begin) |> ignore
    writeI64 w (payloadEnd - payloadStart)
    w.Flush()
    fs.Seek(payloadEnd, SeekOrigin.Begin) |> ignore

let private writeFuncTableSnapshot (w: BinaryWriter) (image: Js.Runtime.FuncTable.Snapshot) =
    writeI32 w image.Count
    writeByteArray w image.Bytes

let private writeRuntimeExtension (w: BinaryWriter) (fs: FileStream) (jit: Js.Asm.Jit.JitCompiler) (extension: RuntimeExtension option) =
    match extension with
    | None -> writeU8 w 0uy
    | Some ext ->
        writeU8 w 1uy
        writeFuncTableSnapshot w ext.FuncTable
        writeRuntimeImage w fs ext.RuntimeImage
        match ext.BrowserRuntimeImage with
        | None -> writeU8 w 0uy
        | Some browserImage ->
            writeU8 w 1uy
            writeRuntimeImage w fs browserImage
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
    if arm64SnapshotsDisabled () then
        raise (PlatformNotSupportedException "Runtime snapshots are not enabled on AArch64 yet (JS_SNAPSHOT_ARM64=1 enables them)")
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
    writeJitSegments w fs jitSegments; p <- mark "jitCode" p
    writeJitRelocations w (buildJitRelocations jit jitSegments); p <- mark "relocations" p
    writeImportSlots w jitSegments; p <- mark "importSlots" p
    writeCompileTimeAddrs w; p <- mark "compileTimeAddrs" p
    writeBuiltinRegistry w jit; p <- mark "builtinRegistry" p
    writeStaticStackMap w jit; p <- mark "staticStackMap" p
    writeRuntimeExtension w fs jit extension; p <- mark "runtimeExt(heap+shapes)" p
    eprintfn "[snap-size] TOTAL %.1f MB" (mb fs.Length)
    fs.Length

/// Write a snapshot of the current runtime state to `path`.  Caller is
/// responsible for invoking this only after init has completed and no
/// concurrent JS is running.  Returns the number of bytes written.
let save (path: string) (jit: Js.Asm.Jit.JitCompiler) : int64 =
    saveWithRuntimeExtension path jit None

let private readU16 (r: BinaryReader) : uint16 = r.ReadUInt16()
let private readU32 (r: BinaryReader) : uint32 = r.ReadUInt32()
let private readU64 (r: BinaryReader) : uint64 = r.ReadUInt64()
let private readI64 (r: BinaryReader) : int64 = r.ReadInt64()
let private readI32 (r: BinaryReader) : int32 = r.ReadInt32()
let private readU8 (r: BinaryReader) : byte = r.ReadByte()
let private readBytes (r: BinaryReader) (n: int) : byte[] = r.ReadBytes(n)
let private readString (r: BinaryReader) : string =
    let len = int (readU32 r)
    Encoding.UTF8.GetString(readBytes r len)

let private readImportSlots (r: BinaryReader) : (string * int)[] =
    let count = int (readU32 r)
    Array.init count (fun _ ->
        let key = readString r
        let index = int (readU32 r)
        key, index)

let private readJitRelocations (r: BinaryReader) : JitRelocationSnapshot[] =
    let count = int (readU32 r)
    Array.init count (fun _ ->
        { Kind = readU8 r
          SiteKind = readU8 r
          SourceSegment = int (readU32 r)
          SourceOffset = int (readU64 r)
          TargetSegment = readI32 r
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

let private mappedDataRegionsLock = obj()
let private mappedDataRegions =
    System.Collections.Generic.Dictionary<nativeint, struct (nativeint * unativeint)>()

let private dataMmapEnabled () =
    Js.Asm.Memory.isLinux
    && PageSize > 0L
    && (PageSize &&& (PageSize - 1L)) = 0L
    && Environment.GetEnvironmentVariable "JS_SNAPSHOT_MMAP_DATA" <> "0"

/// Map the immutable runtime-image payload slice read-only with MAP_PRIVATE so
/// workers share clean pages via the OS page cache instead of allocating and
/// reading private copies. Always returns None on non-Linux or mmap failure so
/// callers fall back cleanly to AllocHGlobal + ReadExactly.
let private tryMapRuntimeImagePayload
    (fs: FileStream)
    (payloadStart: int64)
    (byteLen: int64)
    : struct (nativeint * unativeint * int64) option =
    if not (dataMmapEnabled ()) || byteLen <= 0L || payloadStart < 0L || payloadStart + byteLen > fs.Length then
        None
    else
        let alignedOffset = payloadStart &&& ~~~(PageSize - 1L)
        let delta = payloadStart - alignedOffset
        let mapLen = pageAlign (delta + byteLen)
        if mapLen <= 0L then
            None
        else
            let fd = int (fs.SafeFileHandle.DangerousGetHandle())
            let p =
                Js.Asm.Memory.Unix.mmap(
                    0n,
                    unativeint mapLen,
                    Js.Asm.Memory.Unix.PROT_READ,
                    Js.Asm.Memory.Unix.MAP_PRIVATE,
                    fd,
                    alignedOffset)
            if p = nativeint -1 then
                None
            else
                Some struct (p, unativeint mapLen, alignedOffset)

let private readNativeBuffer (fs: FileStream) (r: BinaryReader) : Js.Runtime.RuntimeImageData.NativeBuffer =
    let len = readU32 r
    let len64 = int64 len
    if len64 > fs.Length - fs.Position || len64 > int64 Int32.MaxValue then
        failwithf "Snapshot truncated in native buffer (len=%d)" len64
    let n = int len
    if n = 0 then Js.Runtime.RuntimeImageData.emptyNativeBuffer
    else
        let ptr = Marshal.AllocHGlobal(n)
        try
            let span = Span<byte>(NativeInterop.NativePtr.toVoidPtr (NativeInterop.NativePtr.ofNativeInt<byte> ptr), n)
            fs.ReadExactly(span)
            { Ptr = ptr; Length = n }
        with _ ->
            Marshal.FreeHGlobal(ptr)
            reraise ()

let private readNativeBufferFromStreamOrMap
    (fs: FileStream)
    (r: BinaryReader)
    (payloadEnd: int64)
    (mapping: struct (nativeint * unativeint * int64) option)
    : Js.Runtime.RuntimeImageData.NativeBuffer =
    match mapping with
    | Some struct (mapBase, _, alignedOffset) ->
        let len = readU32 r
        let len64 = int64 len
        let pos = fs.Position
        if len64 > payloadEnd - pos || len64 > fs.Length - pos || len64 > int64 Int32.MaxValue then
            failwithf "Snapshot truncated in native buffer (len=%d)" len64
        let n = int len
        if n = 0 then
            Js.Runtime.RuntimeImageData.emptyNativeBuffer
        else
            let relOffset = pos - alignedOffset
            if relOffset < 0L then
                failwithf "Snapshot native buffer offset before mmap base (pos=%d, aligned=%d)" pos alignedOffset
            let dataPtr = mapBase + nativeint relOffset
            fs.Seek(len64, SeekOrigin.Current) |> ignore
            { Ptr = dataPtr; Length = n }
    | None ->
        readNativeBuffer fs r

let private freeNativeBuffer (buf: Js.Runtime.RuntimeImageData.NativeBuffer) =
    if buf.Ptr <> 0n then Marshal.FreeHGlobal(buf.Ptr)

/// Release native buffers owned by a loaded runtime image, unmapping shared
/// MAP_PRIVATE regions once per base address or freeing AllocHGlobal fallbacks.
let releaseImageNativeBuffers (image: Js.Runtime.RuntimeImageData.Image) : unit =
    let buffers = [| image.HeapNative; image.PermanentNative; image.ShapeNative; image.ValidityNative |]
    let unmapList = System.Collections.Generic.List<struct (nativeint * unativeint)>()
    let freeList = System.Collections.Generic.List<nativeint>()
    lock mappedDataRegionsLock (fun () ->
        let seenBases = System.Collections.Generic.HashSet<nativeint>()
        for buf in buffers do
            if buf.Ptr <> 0n then
                match mappedDataRegions.TryGetValue buf.Ptr with
                | true, struct (mapBase, mapLen) ->
                    mappedDataRegions.Remove buf.Ptr |> ignore
                    if seenBases.Add mapBase then
                        unmapList.Add(struct (mapBase, mapLen))
                | false, _ ->
                    freeList.Add buf.Ptr)
    for struct (mapBase, mapLen) in unmapList do
        Js.Asm.Memory.Unix.munmap(mapBase, mapLen) |> ignore
    for ptr in freeList do
        Marshal.FreeHGlobal(ptr)

let private readRuntimeImageCore (useNativeBuffers: bool) (fs: FileStream option) (r: BinaryReader) : Js.Runtime.RuntimeImageData.Image =
    let byteLen = readI64 r
    let payloadStart = r.BaseStream.Position
    if byteLen < 0L || byteLen > r.BaseStream.Length - payloadStart then
        failwithf "Snapshot truncated in runtime image (len=%d)" byteLen
    let payloadEnd = payloadStart + byteLen
    let mapping =
        match useNativeBuffers, fs with
        | true, Some stream -> tryMapRuntimeImagePayload stream payloadStart byteLen
        | _ -> None
    let mutable heapNative = Js.Runtime.RuntimeImageData.emptyNativeBuffer
    let mutable permNative = Js.Runtime.RuntimeImageData.emptyNativeBuffer
    let mutable shapeNative = Js.Runtime.RuntimeImageData.emptyNativeBuffer
    let mutable validityNative = Js.Runtime.RuntimeImageData.emptyNativeBuffer
    try
        let allocPtrOffset = readI64 r
        let shapeCount = readI64 r
        let validityCell = readI64 r
        let nameSymbols = readNameSymbolsSnapshot r
        let propNameStringCache = readStringI32Pairs r
        let contextBytes = readByteArray r
        let heapBytesOffset = readI64 r
        let heapBytes =
            match useNativeBuffers, fs with
            | true, Some stream ->
                heapNative <- readNativeBufferFromStreamOrMap stream r payloadEnd mapping
                [||]
            | _ -> readByteArray r
        let objectBitsBytes = readByteArray r
        let objectCoverBytes = readByteArray r
        let oldUsedBytes = readI64 r
        let permanentBytesOffset = readI64 r
        let permanentBytes =
            match useNativeBuffers, fs with
            | true, Some stream ->
                permNative <- readNativeBufferFromStreamOrMap stream r payloadEnd mapping
                [||]
            | _ -> readByteArray r
        let shapeBytes =
            match useNativeBuffers, fs with
            | true, Some stream ->
                shapeNative <- readNativeBufferFromStreamOrMap stream r payloadEnd mapping
                [||]
            | _ -> readByteArray r
        let validityBytes =
            match useNativeBuffers, fs with
            | true, Some stream ->
                validityNative <- readNativeBufferFromStreamOrMap stream r payloadEnd mapping
                [||]
            | _ -> readByteArray r
        let nativeTables : Js.Runtime.Context.NativeTableImage[] =
            Array.init (int (readU32 r)) (fun _ ->
                let count = readI64 r
                let entries = readByteArray r
                let heads = Array.init (int (readU32 r)) (fun _ -> readI64 r)
                { Count = count; Entries = entries; BucketHeads = heads })
        let actualLen = r.BaseStream.Position - payloadStart
        if actualLen <> byteLen then
            failwithf "Snapshot runtime image length mismatch: got %d, want %d" actualLen byteLen
        match mapping with
        | Some struct (mapBase, mapLen, _) ->
            let anyPtr =
                heapNative.Ptr <> 0n || permNative.Ptr <> 0n || shapeNative.Ptr <> 0n || validityNative.Ptr <> 0n
            if anyPtr then
                lock mappedDataRegionsLock (fun () ->
                    let register (buf: Js.Runtime.RuntimeImageData.NativeBuffer) =
                        if buf.Ptr <> 0n then mappedDataRegions.[buf.Ptr] <- struct (mapBase, mapLen)
                    register heapNative
                    register permNative
                    register shapeNative
                    register validityNative)
            else
                Js.Asm.Memory.Unix.munmap(mapBase, mapLen) |> ignore
        | None -> ()
        { AllocPtrOffset = allocPtrOffset
          ShapeCount = shapeCount
          ValidityCell = validityCell
          NameSymbols = nameSymbols
          PropNameStringCache = propNameStringCache
          ContextBytes = contextBytes
          HeapBytesOffset = heapBytesOffset
          HeapBytes = heapBytes
          HeapNative = heapNative
          ObjectBitsBytes = objectBitsBytes
          ObjectCoverBytes = objectCoverBytes
          OldUsedBytes = oldUsedBytes
          PermanentBytesOffset = permanentBytesOffset
          PermanentBytes = permanentBytes
          PermanentNative = permNative
          ShapeBytes = shapeBytes
          ShapeNative = shapeNative
          ValidityBytes = validityBytes
          ValidityNative = validityNative
          NativeTables = nativeTables }
    with _ ->
        match mapping with
        | Some struct (mapBase, mapLen, _) ->
            Js.Asm.Memory.Unix.munmap(mapBase, mapLen) |> ignore
        | None ->
            freeNativeBuffer heapNative
            freeNativeBuffer permNative
            freeNativeBuffer shapeNative
            freeNativeBuffer validityNative
        reraise ()

let private readRuntimeImage (r: BinaryReader) : Js.Runtime.RuntimeImageData.Image =
    readRuntimeImageCore false None r

let private readFuncTableSnapshot (r: BinaryReader) : Js.Runtime.FuncTable.Snapshot =
    { Count = int (readI32 r)
      Bytes = readByteArray r }

/// Map every non-empty code segment of an open snapshot file at the address it was
/// compiled at, PROT_READ|PROT_EXEC, MAP_PRIVATE|MAP_FIXED_NOREPLACE, from its
/// page-aligned file offset, and find room for the private code segment next to
/// them (rel32 calls go both ways between the two). Error when an address is
/// taken; nothing stays mapped then.
let private tryMapSharedImages
    (fs: FileStream)
    (headers: (int64 * int64)[])
    (fileOffsets: int64[])
    (regionSize: int)
    : Result<Js.Asm.Jit.SharedCodeImage list * nativeint, string> =
    let mutable hasCode = false
    for i = 0 to headers.Length - 1 do
        let (_, used) = headers.[i]
        if used <> 0L then hasCode <- true
    if not Js.Asm.Memory.isLinux then
        Error "a shared code image needs Linux (MAP_FIXED_NOREPLACE)"
    elif not hasCode then
        Error "the snapshot has no code"
    else
        if Environment.GetEnvironmentVariable "JS_SHARED_CODE_IMAGE_OCCUPY" = "1" then
            // Test hook: take the first segment's address before mapping it.
            let (first, _) = headers |> Array.find (fun (_, used) -> used > 0L)
            let p =
                Js.Asm.Memory.Unix.mmap(nativeint first, unativeint PageSize, Js.Asm.Memory.Unix.PROT_NONE,
                     Js.Asm.Memory.Unix.MAP_PRIVATE ||| Js.Asm.Memory.Unix.MAP_ANON_FLAG ||| Js.Asm.Memory.Unix.MAP_FIXED_NOREPLACE, -1, 0L)
            eprintfn "[snapshot] test hook JS_SHARED_CODE_IMAGE_OCCUPY=1: occupied 0x%X (mmap returned 0x%X)" first (int64 p)
        let fd = int (fs.SafeFileHandle.DangerousGetHandle())
        let mapped = System.Collections.Generic.List<Js.Asm.Jit.SharedCodeImage>()
        let unmapAll () =
            for img in mapped do
                Js.Asm.Memory.Unix.munmap(img.ExecBase, unativeint img.MappedLength) |> ignore
        let mutable failure = None
        for i = 0 to headers.Length - 1 do
            let (execBase, used) = headers.[i]
            if failure.IsNone && used > 0L then
                let length = pageAlign used
                let p =
                    Js.Asm.Memory.Unix.mmap(nativeint execBase, unativeint length,
                         Js.Asm.Memory.Unix.PROT_READ ||| Js.Asm.Memory.Unix.PROT_EXEC,
                         Js.Asm.Memory.Unix.MAP_PRIVATE ||| Js.Asm.Memory.Unix.MAP_FIXED_NOREPLACE,
                         fd, fileOffsets.[i])
                if p = nativeint execBase then
                    mapped.Add({ ExecBase = p; Length = int used; MappedLength = int length })
                else
                    let errno = Marshal.GetLastWin32Error()
                    if p <> nativeint -1 then Js.Asm.Memory.Unix.munmap(p, unativeint length) |> ignore
                    failure <- Some (sprintf "segment %d's address 0x%X is taken (mmap errno %d)" i execBase errno)
        match failure with
        | Some why ->
            unmapAll ()
            Error why
        | None ->
            let firstImg = mapped.[0]
            let mutable imageStart = int64 firstImg.ExecBase
            let mutable imageEnd = imageStart + int64 firstImg.MappedLength
            for i = 1 to mapped.Count - 1 do
                let img = mapped.[i]
                let s = int64 img.ExecBase
                let e = s + int64 img.MappedLength
                if s < imageStart then imageStart <- s
                if e > imageEnd then imageEnd <- e
            let align2M (a: int64) = (a + 0x1FFFFFL) &&& ~~~0x1FFFFFL
            let alignedEnd = align2M imageEnd
            let c0 = alignedEnd
            let c1 = alignedEnd + int64 regionSize
            let c2 = (imageStart - int64 regionSize - 0x200000L) &&& ~~~0x1FFFFFL
            let isFree (a: int64) =
                let p =
                    Js.Asm.Memory.Unix.mmap(nativeint a, unativeint regionSize, Js.Asm.Memory.Unix.PROT_NONE,
                         Js.Asm.Memory.Unix.MAP_PRIVATE ||| Js.Asm.Memory.Unix.MAP_ANON_FLAG ||| Js.Asm.Memory.Unix.MAP_FIXED_NOREPLACE, -1, 0L)
                if p <> nativeint -1 then Js.Asm.Memory.Unix.munmap(p, unativeint regionSize) |> ignore
                p = nativeint a
            let mutable privateBase = 0L
            if c0 > 0L && isFree c0 then privateBase <- c0
            elif c1 > 0L && isFree c1 then privateBase <- c1
            elif c2 > 0L && isFree c2 then privateBase <- c2
            if privateBase <> 0L then
                let mutable resultList = []
                for i = mapped.Count - 1 downto 0 do
                    resultList <- mapped.[i] :: resultList
                Ok (resultList, nativeint privateBase)
            else
                unmapAll ()
                Error (sprintf "no room for the private code segment next to the image at 0x%X-0x%X" imageStart imageEnd)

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
    if arm64SnapshotsDisabled () then
        raise (PlatformNotSupportedException "Runtime snapshots are not enabled on AArch64 yet (JS_SNAPSHOT_ARM64=1 enables them)")
    phaseProbe "snapshot.load.start"
    use fs = new FileStream(path, FileMode.Open, FileAccess.Read, FileShare.Read, 262144)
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
    phaseProbe "snapshot.load.open"
    let currentHash =
        match Environment.GetEnvironmentVariable "JS_SNAPSHOT_VERIFIED_KEY" with
        | hex when not (String.IsNullOrEmpty hex) && hex.Length = 64 ->
            try Convert.FromHexString hex
            with _ -> computeSnapshotKey ()
        | _ -> computeSnapshotKey ()
    phaseProbe "snapshot.load.key"
    if not (ReadOnlySpan<byte>(savedHash).SequenceEqual(ReadOnlySpan<byte>(currentHash))) then
        if allowStaleSnapshotForFastIteration () then
            eprintfn "[snapshot] WARNING: loading stale snapshot because JS_SNAPSHOT_ALLOW_STALE=1"
        else
            failwith "Snapshot stale: written by another build of the engine or for another heap geometry (key mismatch)"
    // JIT code. The shared path maps each segment's pages straight from this
    // file at the address the code was compiled at: read-only, executable,
    // MAP_PRIVATE and never written, so every process that loads this file shares
    // the pages through the page cache, and nothing is relocated. When an address
    // is taken (or JS_SHARED_CODE_IMAGE=0), the code is copied into private
    // segments and relocated through the saved table, as before.
    let segCount = int (readU32 r)
    let segHeaders = Array.init segCount (fun _ -> let b = readU64 r in let u = readU64 r in int64 b, int64 u)
    let fileOffsets, codeEnd = segmentFileOffsets fs.Position (segHeaders |> Array.map snd)
    if codeEnd > fs.Length then failwith "Snapshot truncated in its code segments"
    let savedRanges = segHeaders |> Array.map (fun (b, used) -> nativeint b, used)
    // Room for code emitted after load (page scripts, callback stubs).
    let regionSize = 256 * 1024 * 1024
    let sharedAllowed = Environment.GetEnvironmentVariable "JS_SHARED_CODE_IMAGE" <> "0"
    let fastReadOnly =
        sharedAllowed
        && Environment.GetEnvironmentVariable "JS_SNAPSHOT_READONLY" = "1"
        && not (snapshotVerifyEnabled ())
    let sharedAttempt =
        if not sharedAllowed then Error "disabled by JS_SHARED_CODE_IMAGE=0"
        else tryMapSharedImages fs segHeaders fileOffsets regionSize
    let isSharedImage = match sharedAttempt with Ok _ -> true | Error _ -> false
    let jit, segBases =
        match sharedAttempt with
        | Ok (images, privateBase) ->
            fs.Seek(codeEnd, SeekOrigin.Begin) |> ignore
            let jitRelocations =
                if fastReadOnly then
                    let relocCount = int (readU32 r)
                    fs.Seek(int64 relocCount * 26L, SeekOrigin.Current) |> ignore
                    [||]
                else readJitRelocations r
            let importSlots = readImportSlots r
            Js.Asm.Memory.ImportSlots.restore importSlots
            let unresolvedImports = resolveImportSlots importSlots
            phaseProbe "snapshot.load.relocations-imports"
            let jit = new Js.Asm.Jit.JitCompiler(regionSize, [ (regionSize, privateBase) ], images)
            for img in images do
                Js.Asm.Jit.JitCompiler.RegisterExecInterval(int64 img.ExecBase, img.Length)
            if traceEnabled () then
                let mutable totalImageBytes = 0L
                for img in images do totalImageBytes <- totalImageBytes + int64 img.Length
                let firstExecBase = match images with first :: _ -> int64 first.ExecBase | [] -> 0L
                eprintfn "[snapshot] shared code image: %d segment(s), %.1f MB mapped read-only at 0x%X from %s; private code at 0x%X; %d import slots (%d filled at registration)"
                    images.Length
                    (float totalImageBytes / 1048576.0)
                    firstExecBase
                    path
                    (int64 privateBase)
                    importSlots.Length
                    unresolvedImports
            let bases = savedRanges |> Array.map fst
            if not fastReadOnly then
                reRecordSites jit jitRelocations bases
                if snapshotVerifyEnabled () then verifyLoadedSites jit jitRelocations bases (segHeaders |> Array.map snd)
            jit, bases
        | Error why ->
            fs.Seek(codeEnd, SeekOrigin.Begin) |> ignore
            let jitRelocations = readJitRelocations r
            let importSlots = readImportSlots r
            Js.Asm.Memory.ImportSlots.restore importSlots
            let _unresolvedImports = resolveImportSlots importSlots
            phaseProbe "snapshot.load.relocations-imports"
            eprintfn "[snapshot] WARNING: shared code image NOT used (%s): loading a private, relocated copy of %s; its code pages are not shared with other processes" why path
            let segData =
                Array.init segCount (fun i ->
                    let (savedBase, used) = segHeaders.[i]
                    fs.Seek(fileOffsets.[i], SeekOrigin.Begin) |> ignore
                    let bytes = if used > 0L then readBytes r (int used) else [||]
                    nativeint savedBase, bytes)
            fs.Seek(codeEnd, SeekOrigin.Begin) |> ignore
            readJitRelocations r |> ignore
            readImportSlots r |> ignore
            let segmentSizes =
                segData
                |> Array.map (fun (_, bytes) -> (max regionSize bytes.Length, nativeint 0))
                |> Array.toList
            let jit = new Js.Asm.Jit.JitCompiler(regionSize, segmentSizes)
            let segs = jit.Segments |> Seq.toArray
            let segBases = segs |> Array.map (fun seg -> seg.ExecPtr)
            let relocPatchCount = patchJitRelocationsInSegments jitRelocations segData segBases
            eprintfn "[snapshot] relocated %d embedded JIT addresses" relocPatchCount
            for i = 0 to segCount - 1 do
                let (_, bytes) = segData.[i]
                if bytes.Length > 0 then
                    let execAddr = segs.[i].Write(bytes)
                    Js.Asm.Jit.JitCompiler.RegisterExecInterval(int64 execAddr, bytes.Length)
            reRecordSites jit jitRelocations segBases
            if snapshotVerifyEnabled () then verifyLoadedSites jit jitRelocations segBases (segHeaders |> Array.map snd)
            jit, segBases
    phaseProbe "snapshot.load.map-code"
    let segData = savedRanges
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
    Js.Runtime.BuiltinRegistry.reserveBuiltins builtinCount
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
    phaseProbe "snapshot.load.builtins"
    let hasStaticStackMap = readU8 r
    if hasStaticStackMap > 1uy then
        failwithf "Snapshot: invalid static stack map flag %d" hasStaticStackMap
    if hasStaticStackMap = 1uy then
        let entryCount = int (readU32 r)
        let poolWords = int (readU32 r)
        let rawEntries =
            Array.init entryCount (fun _ ->
                let segIdx = int (readU32 r)
                let codeOffset = readU64 r
                let baseOffset = readI32 r
                let slotCount = readU16 r
                let flags = readU16 r
                let bitmapLo = readU64 r
                let bitmapOff = readU64 r
                struct (segIdx, codeOffset, baseOffset, slotCount, flags, bitmapLo, bitmapOff))
        let bitmapPool = Array.init poolWords (fun _ -> readU64 r)
        if Js.Runtime.BuiltinRegistry.staticStackMapEnabled () then
            let poolWordsU = uint64 poolWords
            let relocated =
                Array.init entryCount (fun i ->
                    let struct (segIdx, codeOffset, baseOffset, slotCount, flags, bitmapLo, bitmapOff) = rawEntries.[i]
                    if segIdx < 0 || segIdx >= segCount then
                        failwithf "Snapshot: static stack map segment index %d out of range" segIdx
                    if (flags &&& 0xFFFCus) <> 0us then
                        failwithf "Snapshot: invalid static stack map entry flags 0x%X" flags
                    if (flags &&& Js.IR.JitConvention.StaticStackMap.FlagInlineBitmap) = 0us then
                        if bitmapOff % 8UL <> 0UL then
                            failwithf "Snapshot: unaligned static stack map bitmap offset %d" bitmapOff
                        let wordOff = bitmapOff / 8UL
                        if wordOff > poolWordsU || bitmapLo > poolWordsU - wordOff then
                            failwithf "Snapshot: static stack map bitmap out of bounds (off=%d count=%d pool=%d)" bitmapOff bitmapLo poolWords
                    let absRetIp = uint64 (int64 segBases.[segIdx] + int64 codeOffset)
                    struct (absRetIp, baseOffset, slotCount, flags, bitmapLo, bitmapOff))
            // Re-sort ascending by relocated absRetIp (required for binary search in Builtins.fs
            // since private-copy fallback segments can reorder relative segment addresses).
            Array.sortInPlaceBy (fun (struct (absRetIp, _, _, _, _, _)) -> absRetIp) relocated
            if relocated.Length > 0 then
                let entriesPtr = Marshal.AllocHGlobal(relocated.Length * Js.IR.JitConvention.StaticStackMap.EntrySize)
                let bitmapPoolPtr =
                    if poolWords = 0 then 0n
                    else Marshal.AllocHGlobal(poolWords * 8)
                for i = 0 to poolWords - 1 do
                    Marshal.WriteInt64(bitmapPoolPtr + nativeint (i * 8), int64 bitmapPool.[i])
                let seedRecords = Array.zeroCreate<uint64 * int * int * uint64[] * bool> relocated.Length
                for i = 0 to relocated.Length - 1 do
                    let struct (absRetIp, baseOffset, slotCount, flags, bitmapLo, bitmapOff) = relocated.[i]
                    let p = entriesPtr + nativeint (i * Js.IR.JitConvention.StaticStackMap.EntrySize)
                    Marshal.WriteInt64(p + nativeint Js.IR.JitConvention.StaticStackMap.ReturnIpOff, int64 absRetIp)
                    Marshal.WriteInt32(p + nativeint Js.IR.JitConvention.StaticStackMap.BaseOffsetOff, baseOffset)
                    Marshal.WriteInt16(p + nativeint Js.IR.JitConvention.StaticStackMap.SlotCountOff, int16 slotCount)
                    Marshal.WriteInt16(p + nativeint Js.IR.JitConvention.StaticStackMap.FlagsOff, int16 flags)
                    Marshal.WriteInt64(p + nativeint Js.IR.JitConvention.StaticStackMap.BitmapLoOff, int64 bitmapLo)
                    Marshal.WriteInt64(p + nativeint Js.IR.JitConvention.StaticStackMap.BitmapOffOff, int64 bitmapOff)
                    let argsArea = (flags &&& Js.IR.JitConvention.StaticStackMap.FlagArgsArea) <> 0us
                    let bitmapWords =
                        if (flags &&& Js.IR.JitConvention.StaticStackMap.FlagInlineBitmap) <> 0us then
                            if bitmapLo = 0UL then [||] else [| bitmapLo |]
                        else
                            let startWord = int (bitmapOff / 8UL)
                            Array.sub bitmapPool startWord (int bitmapLo)
                    seedRecords.[i] <- (absRetIp, int baseOffset, int slotCount, bitmapWords, argsArea)
                let mutable header = Unchecked.defaultof<Js.IR.JitConvention.StaticStackMap.TableHeader>
                header.EntriesPtr <- entriesPtr
                header.EntryCount <- int64 relocated.Length
                header.BitmapPoolPtr <- bitmapPoolPtr
                let table : Js.IR.JitConvention.StaticStackMap.UnmanagedTable =
                    { Header = header
                      EntriesPtr = entriesPtr
                      EntryCount = relocated.Length
                      BitmapPoolPtr = bitmapPoolPtr
                      BitmapPoolWords = poolWords }
                Js.Runtime.BuiltinRegistry.ensureStaticStackMapPolicy ()
                Js.Runtime.BuiltinRegistry.setStaticStackMapPublisher Js.Runtime.Builtins.setStaticStackMapTable
                Js.Runtime.Builtins.setStaticStackMapTable (int64 entriesPtr) (int64 relocated.Length) (int64 bitmapPoolPtr)
                Js.Runtime.BuiltinRegistry.seedStaticStackMapTable seedRecords table
    phaseProbe "snapshot.load.static-stack-map"
    let runtimeExtension =
        if fs.Position < fs.Length && readU8 r <> 0uy then
            let funcTable, funcTableRestored =
                if isSharedImage then
                    let funcCount = int (readI32 r)
                    let funcBytes = int (readU32 r)
                    try
                        Js.Runtime.FuncTable.restoreFromStream funcCount funcBytes fs
                    with _ ->
                        Js.Runtime.FuncTable.reset ()
                        reraise ()
                    ({ Count = funcCount; Bytes = [||] } : Js.Runtime.FuncTable.Snapshot), true
                else
                    readFuncTableSnapshot r |> relocateFuncTableSnapshot segData segBases, false
            let skipImg () =
                let byteLen = readI64 r
                if byteLen < 0L || byteLen > fs.Length - fs.Position then
                    failwith "Snapshot truncated in runtime image"
                if byteLen > 0L then
                    fs.Seek(byteLen, SeekOrigin.Current) |> ignore
            let readonlyWorker =
                match Environment.GetEnvironmentVariable "JS_SNAPSHOT_READONLY" with
                | "1" -> true
                | _ -> false
            let imgStart = fs.Position
            let runtimeImage, browserRuntimeImage =
                if readonlyWorker then
                    skipImg ()
                    phaseProbe "snapshot.load.skip-runtime-image"
                    if readU8 r <> 0uy then
                        let browserImg = readRuntimeImageCore true (Some fs) r
                        phaseProbe "snapshot.load.read-browser-image"
                        let emptyImg : Js.Runtime.RuntimeImageData.Image =
                            { AllocPtrOffset = 0L; ShapeCount = 0L; ValidityCell = 0L
                              NameSymbols = { Capacity = 0; Count = 0; MapCapacity = 0; MapUsed = 0; TableBytes = [||]; MapBytes = [||] }
                              PropNameStringCache = [||]
                              ContextBytes = [||]; HeapBytesOffset = 0L; HeapBytes = [||]
                              HeapNative = Js.Runtime.RuntimeImageData.emptyNativeBuffer
                              ObjectBitsBytes = [||]; ObjectCoverBytes = [||]; OldUsedBytes = 0L
                              PermanentBytesOffset = 0L; PermanentBytes = [||]
                              PermanentNative = Js.Runtime.RuntimeImageData.emptyNativeBuffer
                              ShapeBytes = [||]; ShapeNative = Js.Runtime.RuntimeImageData.emptyNativeBuffer
                              ValidityBytes = [||]; ValidityNative = Js.Runtime.RuntimeImageData.emptyNativeBuffer
                              NativeTables = [||] }
                        emptyImg, Some browserImg
                    else
                        fs.Seek(imgStart, SeekOrigin.Begin) |> ignore
                        let rt = readRuntimeImage r
                        let br = if readU8 r <> 0uy then Some (readRuntimeImage r) else None
                        rt, br
                else
                    let rt = readRuntimeImage r
                    let br = if readU8 r <> 0uy then Some (readRuntimeImage r) else None
                    rt, br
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
            Some { FuncTable = funcTable; FuncTableRestored = funcTableRestored; RuntimeImage = runtimeImage; BrowserRuntimeImage = browserRuntimeImage; Thunks = thunks }
        else
            None
    phaseProbe "snapshot.load.image"
    { Jit = jit; RuntimeExtension = runtimeExtension }

/// Check a completed file before publishing it, without mapping JIT code or
/// restoring any process-global runtime state. Large code/heap blocks are
/// traversed in the file rather than copied into a second heap.
let validateForPublication (path: string) (requiredThunkLabels: string[]) : unit =
    use fs = new FileStream(path, FileMode.Open, FileAccess.Read, FileShare.Read, 262144)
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
    phaseProbe "snapshot.validate.header"
    if savedKey.Length <> 32 then
        invalid "build or heap-geometry key mismatch"
    if not (allowStaleSnapshotForFastIteration ()) then
        let expectedKey = computeSnapshotKey ()
        if not (ReadOnlySpan<byte>(savedKey).SequenceEqual(ReadOnlySpan<byte>(expectedKey))) then
            invalid "build or heap-geometry key mismatch"
        lastValidatedKeyHex <- Some (Convert.ToHexString expectedKey)
    phaseProbe "snapshot.validate.key"

    let segments =
        Array.init (count 16L) (fun _ ->
            let execBase = readU64 r
            let size = readU64 r
            if execBase = 0UL || size > uint64 (remaining ()) || execBase % uint64 PageSize <> 0UL then
                invalid "invalid JIT segment"
            size)
    let _, codeEnd = segmentFileOffsets fs.Position (segments |> Array.map int64)
    if codeEnd > fs.Length then invalid "truncated JIT code"
    fs.Seek(codeEnd, SeekOrigin.Begin) |> ignore
    if not (Array.exists (fun size -> size > 0UL) segments) then invalid "missing JIT code"
    for _ = 1 to count 26L do
        let kind = readU8 r
        let siteKind = readU8 r
        if kind <> 0uy && kind <> 1uy then invalid "invalid JIT relocation kind"
        if siteKind > 3uy then invalid "invalid JIT relocation site kind"
        let source = readU32 r
        let sourceOffset = readU64 r
        let target = readI32 r
        let targetOffset = readU64 r
        checkLocation segments source sourceOffset
        let minWidth = if kind = 0uy then 8UL elif Js.Asm.Target.isArm64 () then 4UL else 1UL
        if segments.[int source] - sourceOffset < minWidth then
            invalid "truncated JIT relocation location"
        if target >= 0 then
            checkLocation segments (uint32 target) targetOffset
        elif target <> -1 then
            invalid "invalid JIT relocation target segment"
    let importSlots = count 8L
    for i = 0 to importSlots - 1 do
        skipString ()
        if readU32 r <> uint32 i then invalid "import slots not dense"
    skip 48L // six compile-time JIT addresses
    for _ = 1 to count 18L do
        skipString ()
        skip 6L // param count, managed flag, mode
        let segment = readU32 r
        let offset = readU64 r
        if segment <> 0xFFFFFFFFu && segment <> 0xFFFFFFFEu then
            checkLocation segments segment offset

    let hasStaticStackMap = readU8 r
    if hasStaticStackMap > 1uy then invalid "invalid static stack map flag"
    if hasStaticStackMap = 1uy then
        let entryCount = count 36L
        let poolWords = count 8L
        let poolWordsU = uint64 poolWords
        for _ = 1 to entryCount do
            let segIdx = readU32 r
            let codeOffset = readU64 r
            checkLocation segments segIdx codeOffset
            skip 6L // base_offset (i32) + slot_count (u16)
            let flags = readU16 r
            let bitmapLo = readU64 r
            let bitmapOff = readU64 r
            if (flags &&& 0xFFFCus) <> 0us then
                invalid "invalid static stack map entry flags"
            if (flags &&& Js.IR.JitConvention.StaticStackMap.FlagInlineBitmap) = 0us then
                if bitmapOff % 8UL <> 0UL then
                    invalid "unaligned static stack map bitmap offset"
                let wordOff = bitmapOff / 8UL
                if wordOff > poolWordsU || bitmapLo > poolWordsU - wordOff then
                    invalid "static stack map bitmap out of bounds"
        skip (int64 poolWords * 8L)

    if readU8 r <> 1uy then invalid "missing runtime extension"
    let funcCount = readI32 r
    if funcCount < 0 then invalid "invalid function table count"
    let funcBytes = readU32 r
    if uint64 funcBytes <> uint64 funcCount * 8UL then
        invalid "invalid function table length"
    skip (int64 funcBytes)
    let skipRuntimeImage () =
        let expectedLen = readI64 r
        if expectedLen < 0L || expectedLen > remaining () then
            invalid "invalid runtime image byte length"
        let payloadStart = fs.Position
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
        if fs.Position - payloadStart <> expectedLen then
            invalid "runtime image byte length mismatch"
    skipRuntimeImage ()
    let hasBrowserImage = readU8 r
    if hasBrowserImage > 1uy then invalid "invalid browser runtime image flag"
    if hasBrowserImage = 1uy then skipRuntimeImage ()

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
