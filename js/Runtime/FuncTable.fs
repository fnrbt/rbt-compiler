/// Global function table: maps integer indices to code addresses.
/// Closures store an SMI index into this table instead of raw code pointers.
/// This keeps code addresses off the heap so GC never sees stale pointers.
///
/// Uses mmap with a large virtual reservation (4GB) to make out-of-bounds reads safe.
/// When a non-function value is called as a function, the garbage "funcIdx" can produce
/// an arbitrary 32-bit offset into this table. With a 4GB reservation, any such read
/// returns 0 (demand-zero pages), and the null-check in JsCallIndirect handles it.
/// Only actual entries consume physical memory.
module Js.Runtime.FuncTable

open System.Runtime.InteropServices

// Reserve 4GB of virtual address space — only touched pages use physical memory.
// This covers the full 32-bit offset range from garbage funcIdx values.
let private reservationSize = 4L * 1024L * 1024L * 1024L  // 4GB

[<DllImport("libc", EntryPoint = "mmap", SetLastError = true)>]
extern nativeint private mmap(nativeint addr, unativeint length, int prot, int flags, int fd, int64 offset)

[<DllImport("libc", EntryPoint = "munmap", SetLastError = true)>]
extern int private munmap(nativeint addr, unativeint length)

let private PROT_READ = 1
let private PROT_WRITE = 2
let private MAP_PRIVATE = 0x02
let private MAP_ANONYMOUS = 0x20
let private MAP_FIXED_NOREPLACE = 0x100000

// Snapshot-stable preferred base: many compiled-builtin closures bake the
// FuncTable base address as an int64 immediate.
[<Literal>]
let private preferredBase = 0x520000000000L

let mutable private tablePtr: nativeint =
    // Try MAP_FIXED_NOREPLACE first so addresses survive snapshot reload.
    let p = mmap(nativeint preferredBase, unativeint reservationSize, PROT_READ ||| PROT_WRITE, MAP_PRIVATE ||| MAP_ANONYMOUS ||| MAP_FIXED_NOREPLACE, -1, 0L)
    let ptr =
        if p <> nativeint -1 && p = nativeint preferredBase then p
        else
            if p <> nativeint -1 && p <> nativeint preferredBase then
                munmap(p, unativeint reservationSize) |> ignore
            // Compiled code (snapshot code too) embeds the table's address: a table
            // anywhere else would be read through stale addresses. Fail instead.
            failwithf "FATAL: FuncTable cannot be mapped at its fixed address 0x%X (errno %d)" preferredBase (Marshal.GetLastWin32Error())
    if ptr = nativeint -1 then
        failwithf "FuncTable mmap failed: %d" (Marshal.GetLastWin32Error())
    ptr

// Capacity is effectively unlimited (limited by virtual address space)
let mutable private capacity = int (reservationSize / 8L)
let mutable private count = 0
let private activationCountPtr = Js.Asm.Memory.StableAlloc.allocFixed Js.Asm.Memory.StableAlloc.FuncTableActivationCountAddress 8

type Snapshot =
    { Count: int
      Bytes: byte[] }

/// Get the base address of the function table (stable — never reallocated)
let baseAddress () : nativeint = tablePtr

/// Allocate a slot (placeholder), return its index. Address set later via patch.
let allocSlot () : int =
    if count >= capacity then
        failwithf "FuncTable exhausted: %d entries (4GB limit)" count
    let idx = count
    // Slot is already 0 (demand-zero from mmap)
    count <- count + 1
    idx

/// Register a code address, return its index
let register (codeAddr: int64) : int =
    let idx = allocSlot ()
    Marshal.WriteInt64(tablePtr + nativeint (idx * 8), codeAddr)
    idx

/// Patch slot at index with a real address
let patch (idx: int) (codeAddr: int64) =
    Marshal.WriteInt64(tablePtr + nativeint (idx * 8), codeAddr)

/// Look up a code address by index
let lookup (idx: int) : int64 =
    Marshal.ReadInt64(tablePtr + nativeint (idx * 8))

// ---------------------------------------------------------------------------
// Per-function metadata of page (baseline) functions, indexed by FuncIdx like the
// table above: 16 bytes per slot, [formalLength:int32][sourceLength:int32]
// [sourceAddress:int64]. `formalLength` is the spec `length` (parameters before the
// first default / rest) in its low 16 bits; above them metaNoPrototype /
// metaSloppyOrdinary say which own properties the function has; the source fields are the function's text (UTF-16 code
// units) for Function.prototype.toString (0 / 0 when there is none). Written once when the
// function's slot is allocated (BaselineV4.compileFunctionBody); read by the
// `fn_meta` builtin. Nothing is paid per call or per closure creation.
// ---------------------------------------------------------------------------

[<Literal>]
let private metaPreferredBase = 0x528000000000L
let private metaReservationSize = 8L * 1024L * 1024L * 1024L
let private MAP_NORESERVE = 0x4000

let private metaPtr: nativeint =
    let p = mmap(nativeint metaPreferredBase, unativeint metaReservationSize, PROT_READ ||| PROT_WRITE, MAP_PRIVATE ||| MAP_ANONYMOUS ||| MAP_NORESERVE ||| MAP_FIXED_NOREPLACE, -1, 0L)
    if p = nativeint metaPreferredBase then p
    else
        if p <> nativeint -1 then munmap(p, unativeint metaReservationSize) |> ignore
        failwithf "FuncTable metadata mmap at 0x%X failed: %d" metaPreferredBase (Marshal.GetLastWin32Error())

/// Fixed address of the metadata table (baked into the `fn_meta` builtin).
let metaBaseAddress : int64 = metaPreferredBase
let private metaCapacity = int (metaReservationSize / 16L)

/// A private, non-callable metadata slot for a tier probe. Its FuncTable entry
/// stays null; no JS function object is ever given this index. Like `fn_meta`
/// these cells have stable addresses, are cleared on reset, and start zero
/// (disabled) in another process. No JS heap address is stored here.
let tierSiteAddress (site: int) = metaBaseAddress + int64 site * 16L

let allocTierSite (remaining: int64) =
    let site = allocSlot ()
    let cell = nativeint (tierSiteAddress site)
    Marshal.WriteInt64(cell, remaining)
    Marshal.WriteInt64(cell + 8n, 0L)
    site

let private clearMeta (idx: int) =
    if idx >= 0 && idx < metaCapacity then
        let p = metaPtr + nativeint (int64 idx * 16L)
        if Marshal.ReadInt64(p) <> 0L then Marshal.WriteInt64(p, 0L)
        if Marshal.ReadInt64(p + 8n) <> 0L then Marshal.WriteInt64(p + 8n, 0L)

/// Script sources retained for Function.prototype.toString. A source is registered
/// by the parser when it meets the first function of a script; its native copy
/// (UTF-16 code units, the engine's string representation, so the builtin copies a
/// span straight into a new string) is made when the first function of that script
/// gets a FuncTable slot. Retained until the engine is reset.
type private SourceEntry =
    { mutable Text: string
      mutable Native: nativeint
      mutable Length: int }

let private sources = System.Collections.Generic.List<SourceEntry>()
let private sourcesLock = obj()

let registerSource (text: string) : int =
    lock sourcesLock (fun () ->
        sources.Add({ Text = text; Native = 0n; Length = text.Length })
        sources.Count - 1)

let private materializeSource (entry: SourceEntry) =
    if entry.Native = 0n then
        let chars = entry.Text.ToCharArray()
        // 4 bytes of padding: the builtin reads code units with 32-bit loads.
        let native = Marshal.AllocHGlobal(chars.Length * 2 + 4)
        Marshal.Copy(chars, 0, native, chars.Length)
        Marshal.WriteInt32(native + nativeint (chars.Length * 2), 0)
        entry.Native <- native
        entry.Text <- null

/// Record the metadata of the function in slot `idx`. `sourceId` < 0: no source text.
/// Bit of the formalLength word: the function has no own `prototype` (an arrow, a
/// method that is not a generator, an async function). Clear in a word no one set.
let metaNoPrototype = 0x10000
/// Bit of the formalLength word: a sloppy ordinary function, with own `arguments`
/// and `caller` (null, non-writable, non-enumerable, non-configurable).
let metaSloppyOrdinary = 0x20000

let setMeta (idx: int) (formalLength: int) (sourceId: int) (startChar: int) (endChar: int) =
    if idx >= 0 && idx < metaCapacity then
        let p = metaPtr + nativeint (int64 idx * 16L)
        Marshal.WriteInt32(p, formalLength)
        let mutable written = false
        if sourceId >= 0 then
            lock sourcesLock (fun () ->
                if sourceId < sources.Count then
                    let entry = sources.[sourceId]
                    if startChar >= 0 && endChar > startChar && endChar <= entry.Length then
                        materializeSource entry
                        Marshal.WriteInt32(p + 4n, endChar - startChar)
                        Marshal.WriteInt64(p + 8n, int64 entry.Native + int64 startChar * 2L)
                        written <- true)
        if not written then
            Marshal.WriteInt32(p + 4n, 0)
            Marshal.WriteInt64(p + 8n, 0L)

let private releaseSources () =
    lock sourcesLock (fun () ->
        for entry in sources do
            if entry.Native <> 0n then Marshal.FreeHGlobal entry.Native
        sources.Clear())

let snapshot () =
    let bytes = Array.zeroCreate<byte> (count * 8)
    if bytes.Length > 0 then
        Marshal.Copy(tablePtr, bytes, 0, bytes.Length)
    { Count = count; Bytes = bytes }

let restore (image: Snapshot) =
    let newCount = max 0 image.Count
    let byteCount = newCount * 8
    if newCount > capacity then
        failwithf "FuncTable snapshot too large: %d entries (capacity %d)" newCount capacity
    if byteCount > 0 then
        Marshal.Copy(image.Bytes, 0, tablePtr, min image.Bytes.Length byteCount)
    if count > newCount then
        for idx = newCount to count - 1 do
            Marshal.WriteInt64(tablePtr + nativeint (idx * 8), 0L)
            clearMeta idx
    count <- newCount
    Marshal.WriteInt64(activationCountPtr, 0L)

/// Counter used by activation stubs that patch a function-table slot on first call.
let activationCountAddress () : nativeint =
    activationCountPtr

/// Reset (for testing)
let reset () =
    // Keep the virtual reservation stable for the lifetime of the process.
    // Generated code still embeds the FuncTable base in several paths; unmapping
    // and remapping here can make old in-process stubs or snapshot-restored code
    // observe a stale table base during repeated test resets.
    if count > 0 then
        for idx = 0 to count - 1 do
            Marshal.WriteInt64(tablePtr + nativeint (idx * 8), 0L)
            clearMeta idx
    releaseSources ()
    count <- 0
    Marshal.WriteInt64(activationCountPtr, 0L)
