/// Global function table: maps integer indices to code addresses.
/// Closures store an SMI index into this table instead of raw code pointers.
/// This keeps code addresses off the heap so GC never sees stale pointers.
/// Uses native memory (AllocHGlobal) to prevent GC from scanning the table
/// and misinterpreting native code addresses as managed object references.
module Js.Runtime.FuncTable

open System.Runtime.InteropServices

let mutable private capacity = 65536
let mutable private tablePtr: nativeint = Marshal.AllocHGlobal(capacity * 8)
let mutable private count = 0

// Zero-initialize
do
    for i in 0..capacity-1 do
        Marshal.WriteInt64(tablePtr + nativeint (i * 8), 0L)

/// Get the base address of the function table (stable native pointer)
let baseAddress () : nativeint = tablePtr

/// Get current count of allocated slots
let getCount () : int = count

/// Allocate a slot (placeholder), return its index. Address set later via patch.
let allocSlot () : int =
    if count >= capacity then
        eprintfn "CRITICAL: FuncTable reallocation at count=%d! Base address will change!" count
        let oldBase = tablePtr
        let newCapacity = capacity * 2
        let newPtr = Marshal.AllocHGlobal(newCapacity * 8)
        // Copy old data
        for i in 0..capacity-1 do
            Marshal.WriteInt64(newPtr + nativeint (i * 8), Marshal.ReadInt64(oldBase + nativeint (i * 8)))
        // Zero-initialize new slots
        for i in capacity..newCapacity-1 do
            Marshal.WriteInt64(newPtr + nativeint (i * 8), 0L)
        Marshal.FreeHGlobal(oldBase)
        tablePtr <- newPtr
        capacity <- newCapacity
        eprintfn "  Old base: 0x%X  New base: 0x%X" oldBase newPtr
    let idx = count
    Marshal.WriteInt64(tablePtr + nativeint (idx * 8), 0L)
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

/// Reset (for testing)
let reset () =
    Marshal.FreeHGlobal(tablePtr)
    capacity <- 256
    tablePtr <- Marshal.AllocHGlobal(capacity * 8)
    for i in 0..capacity-1 do
        Marshal.WriteInt64(tablePtr + nativeint (i * 8), 0L)
    count <- 0
