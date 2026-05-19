/// Disk template of the post-init runtime state.  Persists the compiled-
/// builtin JIT bytes + heap-image bytes + the builtin name→address registry
/// so subsequent runs can skip the ~15s builtin/IC compile phase.  Intended
/// for dev iteration; not yet hooked up for end-user cold-start savings.
///
/// File layout (single binary file, little-endian):
///
///   magic         : 8 bytes  = "BLV4SNAP"
///   version       : u32      = 2
///   created_unix  : i64      = unix epoch seconds (for staleness checks)
///   source_hash   : 32 bytes = SHA-256 over key source files; if the loader
///                              recomputes a different hash, the snapshot is
///                              treated as stale and ignored
///
///   jit_segment_count : u32
///   per segment:
///     exec_base       : u64   = address the segment must be remapped to on
///                                load (absolute pointers inside the bytes
///                                refer to this address space; the loader
///                                MUST MAP_FIXED at this base or relocate)
///     used_size       : u64
///     bytes           : used_size bytes
///
///   heap_base         : u64   = address heap memory was at on save
///   heap_used_size    : u64
///   heap_bytes        : heap_used_size bytes (the active young-space prefix
///                        from FromSpaceBase to AllocPtr)
///   context_size      : u32
///   context_bytes     : context_size bytes (the Js.Runtime.Context struct)
///   shape_count       : u64
///   shape_table_size  : u64
///   shape_table_bytes : shape_table_size bytes
///   validity_size     : u32
///   validity_bytes    : validity_size bytes
///
///   builtin_count : u32
///   per builtin:
///     name_len    : u32
///     name        : name_len bytes (UTF-8)
///     address     : u64
///     param_count : u32
///     is_managed  : u8
///     mode        : u8       = 0 legacy/conservative, 1 RuntimeGc, 2 LowLevelNoGc
///
/// LOAD STATUS: Save is implemented (this module).  Load is TODO and
/// requires:
///   1. mmap heap + JIT segments at the recorded fixed addresses (MAP_FIXED_
///      NOREPLACE on Linux) — and surface failure if the addresses are
///      taken by ASLR.
///   2. Restore the runtime-image structures (GlobalStore, AccessorGetters,
///      etc.) that are F#-side and not currently serialized — these will
///      need pickling logic alongside the binary snapshot.
///   3. Re-register builtinsByName from the manifest, bypassing the CPS-
///      compile step that normally populates it.
///   4. Wire `ensureJitInitialized` to short-circuit when a snapshot loads
///      successfully (skip the 15s init).
///
/// See HANDOFF.md for the broader plan.
module Js.Runtime.Snapshot

open System
open System.IO
open System.Runtime.InteropServices
open System.Security.Cryptography
open System.Text

[<Literal>]
let private MAGIC = "BLV4SNAP"

[<Literal>]
let private VERSION = 2u

/// Source inputs hashed for snapshot freshness.  A file or directory is
/// listed here iff editing it can change the bytes/contents of the
/// compiled-builtin blob saved into the snapshot.
///
/// What DOES belong here:
///   - Builtin definitions (Builtins.fs, SpecBuiltins.fs, BuiltinRegistry.fs)
///   - The entire compiler/ pipeline that turns F# quotations into JIT
///     bytes (IR/, CodeGen/LowCodeGen.fs, QuoteLang/, and the Asm
///     subproject), since any change there alters the emitted code.
///
/// What DOES NOT belong here (intentionally excluded so dev iteration is
/// fast):
///   - js/Compile/BaselineV4.fs / BaselineV3.fs / BaselineJIT*.fs — the
///     baseline JIT compiles per-script at runtime; its source has no
///     bearing on the snapshot's builtin bytes.
///   - js/Lang/*, js/Compile/Js*.fs — front-end (parser, AST lowering)
///     for user JS, not for builtin compilation.
///   - js/Runtime/LegacyManagedRuntime.fs and other managed runtime helpers — those
///     are called via managed delegates that are re-resolved per process.
///   - js/Program.fs and the rest of Program/entry plumbing.
///
/// Note: the entries below can be either file paths (single file) or
/// directory paths (every .fs file under the directory, sorted by path).
let private sourceInputsToHash =
    [ "js/Runtime/Builtins.fs"
      "js/Runtime/BuiltinRegistry.fs"
      "js/Runtime/SpecBuiltins.fs"
      "compiler/IR"
      "compiler/CodeGen/LowCodeGen.fs"
      "compiler/CodeGen/LinearCodeGen.fs"
      "compiler/QuoteLang"
      "compiler/Asm" ]

let private enumerateSourceFiles (repoRoot: string) : string list =
    [ for relPath in sourceInputsToHash do
        let p = Path.Combine(repoRoot, relPath)
        if File.Exists(p) then
            yield p
        elif Directory.Exists(p) then
            yield! Directory.GetFiles(p, "*.fs", SearchOption.AllDirectories)
                   |> Array.sort ]

let private computeSourceHash (repoRoot: string) : byte[] =
    use sha = SHA256.Create()
    use ms = new MemoryStream()
    // Include the file path in the hash so that adding/removing a file
    // from a hashed directory causes a fresh hash even if total bytes
    // happen to match.
    for path in enumerateSourceFiles repoRoot do
        let relBytes = Encoding.UTF8.GetBytes(path.Replace(repoRoot, ""))
        ms.Write(relBytes, 0, relBytes.Length)
        let bytes = File.ReadAllBytes(path)
        ms.Write(bytes, 0, bytes.Length)
    sha.ComputeHash(ms.ToArray())

let private writeU32 (w: BinaryWriter) (v: uint32) = w.Write(v)
let private writeU64 (w: BinaryWriter) (v: uint64) = w.Write(v)
let private writeI64 (w: BinaryWriter) (v: int64) = w.Write(v)
let private writeBytes (w: BinaryWriter) (b: byte[]) = w.Write(b)
let private writeU8 (w: BinaryWriter) (v: byte) = w.Write(v)
let private writeString (w: BinaryWriter) (s: string) =
    let utf8 = Encoding.UTF8.GetBytes(s)
    writeU32 w (uint32 utf8.Length)
    writeBytes w utf8

let private writeBuiltinMode (w: BinaryWriter) (mode: Js.QuoteLang.Compile.BuiltinMode option) =
    let tag =
        match mode with
        | Some Js.QuoteLang.Compile.RuntimeGc -> 1uy
        | Some Js.QuoteLang.Compile.LowLevelNoGc -> 2uy
        | None -> 0uy
    writeU8 w tag

/// Snapshot one JIT segment (header + raw bytes).
let private writeJitSegment (w: BinaryWriter) (seg: Js.Asm.Memory.DualMappedRegion) =
    let usedBytes = seg.Position
    writeU64 w (uint64 (int64 seg.ExecPtr))
    writeU64 w (uint64 usedBytes)
    if usedBytes > 0 then
        let buf = Array.zeroCreate<byte> usedBytes
        Marshal.Copy(seg.WritePtr, buf, 0, usedBytes)
        writeBytes w buf

/// Snapshot the entire JIT compiler (all segments) to a binary writer.
let private writeJit (w: BinaryWriter) (jit: Js.Asm.Jit.JitCompiler) =
    let segs = jit.Segments |> Seq.toList
    writeU32 w (uint32 segs.Length)
    for seg in segs do
        writeJitSegment w seg

// NOTE: This snapshot intentionally does NOT serialize heap content, the
// Context struct, the shape table, or validity cells.  Those depend on
// many F# in-memory data structures (Shape.registry transitions, GlobalStore,
// AccessorGetters, etc.) that are expensive to pickle and easy to get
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
    writeI64 w (Js.IR.LowCodeGen.getPolyICSlowPath())
    writeI64 w (Js.IR.LowCodeGen.getTypeErrorThrow())
    writeI64 w (Js.IR.LowCodeGen.getGcTrampoline())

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
        if b.IsManaged then
            // Managed delegates can't be relocated.  Loader will re-resolve
            // these via Marshal.GetFunctionPointerForDelegate at runtime.
            writeU32 w 0xFFFFFFFFu
            writeU64 w 0UL
        else
            match locateAddressInSegments jit b.Address with
            | Some (segIdx, off) ->
                writeU32 w (uint32 segIdx)
                writeU64 w (uint64 off)
            | None ->
                // Address isn't inside any segment — probably a managed
                // delegate that wasn't flagged.  Record sentinel.
                writeU32 w 0xFFFFFFFEu
                writeU64 w (uint64 b.Address)

/// Write a snapshot of the current runtime state to `path`.  Caller is
/// responsible for invoking this only after init has completed and no
/// concurrent JS is running.  Returns the number of bytes written.
let save (path: string) (jit: Js.Asm.Jit.JitCompiler) (repoRoot: string) : int64 =
    let heap = Js.Runtime.Heap.get()
    use fs = File.Create(path)
    use w = new BinaryWriter(fs)
    // Header
    writeBytes w (Encoding.ASCII.GetBytes(MAGIC))
    writeU32 w VERSION
    writeI64 w (DateTimeOffset.UtcNow.ToUnixTimeSeconds())
    writeBytes w (computeSourceHash repoRoot)
    // Body
    writeJit w jit
    writeCompileTimeAddrs w
    writeBuiltinRegistry w jit
    fs.Length

let private readU32 (r: BinaryReader) : uint32 = r.ReadUInt32()
let private readU64 (r: BinaryReader) : uint64 = r.ReadUInt64()
let private readI64 (r: BinaryReader) : int64 = r.ReadInt64()
let private readU8 (r: BinaryReader) : byte = r.ReadByte()
let private readBytes (r: BinaryReader) (n: int) : byte[] = r.ReadBytes(n)
let private readString (r: BinaryReader) : string =
    let len = int (readU32 r)
    Encoding.UTF8.GetString(readBytes r len)

let private readBuiltinMode (r: BinaryReader) : Js.QuoteLang.Compile.BuiltinMode option =
    match readU8 r with
    | 1uy -> Some Js.QuoteLang.Compile.RuntimeGc
    | 2uy -> Some Js.QuoteLang.Compile.LowLevelNoGc
    | _ -> None

/// Result of a successful Snapshot.load.  Only the JitCompiler is
/// returned — heap/context/shape state are NOT in the snapshot;
/// the caller re-runs the prelude on a fresh heap.
type LoadedSnapshot = {
    /// The JitCompiler that owns the loaded JIT bytes.  Subsequent emissions
    /// (trampolines, per-page scripts) append to this same compiler.
    Jit: Js.Asm.Jit.JitCompiler
}

/// Parse a snapshot file from `path` and apply the JIT + builtin-registry
/// portions.  Returns the heap/context/shape/validity state for the caller
/// to apply once the heap is initialized.  Does NOT touch the heap or
/// Context directly — the caller orchestrates that since heap allocation
/// and Context initialization live in the init flow.
///
/// Throws if the file is missing, has the wrong magic/version, or the
/// source-hash check fails (i.e., builtin sources changed since save).
/// Caller should catch and fall back to the slow init path.
let load (path: string) (repoRoot: string) : LoadedSnapshot =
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
    let currentHash = computeSourceHash repoRoot
    if not (System.Linq.Enumerable.SequenceEqual(savedHash, currentHash)) then
        failwith "Snapshot stale: source files changed since save (sha256 mismatch)"
    // JIT segments — remap each saved segment at its original exec base via
    // MAP_FIXED_NOREPLACE.  This keeps absolute pointers inside JIT code (and
    // heap-stored function-object code pointers) valid across processes.
    // If MAP_FIXED_NOREPLACE fails for any segment (address taken, kernel
    // too old) we propagate the failure so the caller falls back to a slow
    // init from scratch.
    let segCount = int (readU32 r)
    // First pass: read headers + bytes into RAM so we know all desired bases
    // before constructing the JitCompiler.
    let segData = Array.zeroCreate<nativeint * byte[]> segCount
    for i = 0 to segCount - 1 do
        let savedExecBase = readU64 r
        let usedBytes = int (readU64 r)
        let bytes = if usedBytes > 0 then readBytes r usedBytes else [||]
        segData.[i] <- (nativeint (int64 savedExecBase), bytes)
    // Reserve enough room in each segment for the saved bytes plus headroom
    // for additional emissions (page scripts) that will be appended after
    // load.  The default region size matches the slow-init path.
    let regionSize = 256 * 1024 * 1024
    let segmentSizes =
        segData
        |> Array.map (fun (base_, bytes) -> (max regionSize bytes.Length, base_))
        |> Array.toList
    let jit = new Js.Asm.Jit.JitCompiler(regionSize, segmentSizes)
    let segBases = Array.zeroCreate<nativeint> segCount
    let segs = jit.Segments |> Seq.toArray
    for i = 0 to segCount - 1 do
        let (_, bytes) = segData.[i]
        let seg = segs.[i]
        if bytes.Length > 0 then
            seg.Write(bytes) |> ignore
        segBases.[i] <- seg.ExecPtr
    // Compile-time mutable cells (IC slow path, TypeError throw, GC
    // trampoline, poly IC).  These addresses live inside the JIT region;
    // MAP_FIXED keeps them valid across reload, so we just push the saved
    // values back into LowCodeGen.
    let icSlowAddr = readI64 r
    let polyIcSlowAddr = readI64 r
    let typeErrorAddr = readI64 r
    let gcTrampAddr = readI64 r
    if icSlowAddr <> 0L then Js.IR.LowCodeGen.setICSlowPath icSlowAddr
    if polyIcSlowAddr <> 0L then Js.IR.LowCodeGen.setPolyICSlowPath polyIcSlowAddr
    if typeErrorAddr <> 0L then Js.IR.LowCodeGen.setTypeErrorThrow typeErrorAddr
    if gcTrampAddr <> 0L then Js.IR.LowCodeGen.setGcTrampoline gcTrampAddr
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
        if not isManaged && segIdx < segCount then
            let newAddr = int64 segBases.[segIdx] + int64 off
            Js.Runtime.BuiltinRegistry.registerByAddressWithMode mode name newAddr paramCount
        elif isManaged then
            // Sentinel: managed delegates are re-resolved on load — skip.
            ()
        else
            // Address outside any segment (unexpected). Skip.
            ()
    { Jit = jit }
