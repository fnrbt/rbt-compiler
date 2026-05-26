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
            // Fallback to kernel-chosen address (snapshot loads will fail).
            mmap(nativeint 0, unativeint reservationSize, PROT_READ ||| PROT_WRITE, MAP_PRIVATE ||| MAP_ANONYMOUS, -1, 0L)
    if ptr = nativeint -1 then
        failwithf "FuncTable mmap failed: %d" (Marshal.GetLastWin32Error())
    ptr

// Capacity is effectively unlimited (limited by virtual address space)
let mutable private capacity = int (reservationSize / 8L)
let mutable private count = 0
let private activationCountPtr = Js.Asm.Memory.StableAlloc.alloc 8

type Snapshot =
    { Count: int
      Bytes: byte[] }

/// Get the base address of the function table (stable — never reallocated)
let baseAddress () : nativeint = tablePtr

/// Get current count of allocated slots
let getCount () : int = count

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
    count <- newCount
    Marshal.WriteInt64(activationCountPtr, 0L)

/// Counter used by activation stubs that patch a function-table slot on first call.
let activationCountAddress () : nativeint =
    activationCountPtr

/// Reset (for testing)
let reset () =
    // Unmap old region
    munmap(tablePtr, unativeint reservationSize) |> ignore
    // Allocate new region
    let p =
        mmap(
            nativeint preferredBase,
            unativeint reservationSize,
            PROT_READ ||| PROT_WRITE,
            MAP_PRIVATE ||| MAP_ANONYMOUS ||| MAP_FIXED_NOREPLACE,
            -1,
            0L)
    let ptr =
        if p <> nativeint -1 && p = nativeint preferredBase then p
        else
            if p <> nativeint -1 && p <> nativeint preferredBase then
                munmap(p, unativeint reservationSize) |> ignore
            mmap(nativeint 0, unativeint reservationSize, PROT_READ ||| PROT_WRITE, MAP_PRIVATE ||| MAP_ANONYMOUS, -1, 0L)
    if ptr = nativeint -1 then
        failwithf "FuncTable mmap failed on reset: %d" (Marshal.GetLastWin32Error())
    tablePtr <- ptr
    capacity <- int (reservationSize / 8L)
    count <- 0
    Marshal.WriteInt64(activationCountPtr, 0L)
