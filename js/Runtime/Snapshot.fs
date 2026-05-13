/// Disk template of the post-init runtime state.  Persists the compiled-
/// builtin JIT bytes + heap-image bytes + the builtin name→address registry
/// so subsequent runs can skip the ~15s builtin/IC compile phase.  Intended
/// for dev iteration; not yet hooked up for end-user cold-start savings.
///
/// File layout (single binary file, little-endian):
///
///   magic         : 8 bytes  = "BLV4SNAP"
///   version       : u32      = 1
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
let private VERSION = 1u

/// Hash key source files so a stale snapshot (compiled against older
/// builtin sources) is rejected on load.  Keep the list tight — adding
/// files that legitimately change without affecting the compiled-builtin
/// output will cause spurious cache misses.
let private sourceFilesToHash =
    [ "js/Runtime/Builtins.fs"
      "js/Runtime/Intrinsics.fs"
      "js/Runtime/BuiltinRegistry.fs"
      "compiler/CodeGen/LowCodeGen.fs" ]

let private computeSourceHash (repoRoot: string) : byte[] =
    use sha = SHA256.Create()
    use ms = new MemoryStream()
    for relPath in sourceFilesToHash do
        let p = Path.Combine(repoRoot, relPath)
        if File.Exists(p) then
            let bytes = File.ReadAllBytes(p)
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

/// Snapshot the active heap-young-space used prefix + the validity cell
/// array.  Doesn't capture the inactive semispace (assumed empty at
/// snapshot time — caller must ensure no GC promotion is mid-flight).
let private writeHeap (w: BinaryWriter) (heap: Js.Runtime.Heap.Heap) =
    let allocPtr = Js.Runtime.Context.readCtx(int Js.Runtime.Context.ContextOffsets.AllocPtr)
    let fromBase = heap.FromSpaceBase()
    let usedBytes = int (int64 allocPtr - int64 fromBase)
    writeU64 w (uint64 (int64 heap.HeapBase))
    writeU64 w (uint64 usedBytes)
    if usedBytes > 0 then
        let buf = Array.zeroCreate<byte> usedBytes
        Marshal.Copy(fromBase, buf, 0, usedBytes)
        writeBytes w buf
    // Context struct
    let ctxBytes = Array.zeroCreate<byte> Js.Runtime.Context.ContextSize
    Marshal.Copy(Js.Runtime.Context.contextPtr, ctxBytes, 0, ctxBytes.Length)
    writeU32 w (uint32 ctxBytes.Length)
    writeBytes w ctxBytes
    // Shape table
    let shapeCount = Js.Runtime.Context.readCtx64(int Js.Runtime.Context.ContextOffsets.ShapeCount)
    let shapeBytesLen = int (shapeCount * int64 Js.Runtime.Context.ShapeDescriptorSize)
    writeU64 w (uint64 shapeCount)
    writeU64 w (uint64 shapeBytesLen)
    if shapeBytesLen > 0 then
        let buf = Array.zeroCreate<byte> shapeBytesLen
        Marshal.Copy(nativeint (Js.Compile.Compile.getShapeTableBase()), buf, 0, shapeBytesLen)
        writeBytes w buf
    // Validity cell array
    let validitySize = Js.Runtime.Context.getValidityCellSize()
    let validityBuf = Array.zeroCreate<byte> validitySize
    Marshal.Copy(Js.Runtime.Context.validityCellPtr, validityBuf, 0, validitySize)
    writeU32 w (uint32 validitySize)
    writeBytes w validityBuf

/// Snapshot the builtin registry name→address mapping.  Captures the
/// subset of state needed to re-register addresses after the JIT bytes
/// are remapped at the same exec base on load.
let private writeBuiltinRegistry (w: BinaryWriter) =
    let names = Js.Runtime.BuiltinRegistry.getAllNames()
    writeU32 w (uint32 (List.length names))
    for name in names do
        match Js.Runtime.BuiltinRegistry.tryGet name with
        | Some b ->
            writeString w b.Name
            writeU64 w (uint64 b.Address)
            writeU32 w (uint32 b.ParamCount)
            writeU8 w (if b.IsManaged then 1uy else 0uy)
        | None -> failwithf "Snapshot: builtin '%s' disappeared mid-write" name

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
    writeHeap w heap
    writeBuiltinRegistry w
    fs.Length

/// TODO: load(path) — see module-level docstring for the open items.
/// Roughly:
///   1. Parse header, validate MAGIC + VERSION + source hash.
///   2. For each JIT segment: mmap(MAP_FIXED_NOREPLACE) at recorded exec_base
///      with the recorded size, copy bytes in.  Fail if the address is taken.
///   3. mmap the heap region at recorded heap_base, copy heap bytes in,
///      restore context struct + shape table + validity cells.
///   4. Walk the builtin registry section and call
///      BuiltinRegistry.registerByAddress for each entry so subsequent
///      getAddress lookups resolve correctly.
///   5. Return a fully-initialized JitCompiler that ensureJitInitialized
///      can adopt instead of running the slow compile path.
let load (_path: string) : unit =
    failwith "Snapshot.load not yet implemented — see module docstring"
