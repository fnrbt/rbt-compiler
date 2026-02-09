/// Global function table: maps integer indices to code addresses.
/// Closures store an SMI index into this table instead of raw code pointers.
/// This keeps code addresses off the heap so GC never sees stale pointers.
module Js.Runtime.FuncTable

/// Backing store (pinned for stable address accessible from JIT code)
let mutable private table: int64[] = Array.zeroCreate 65536
let mutable private handle: System.Runtime.InteropServices.GCHandle =
    System.Runtime.InteropServices.GCHandle.Alloc(table, System.Runtime.InteropServices.GCHandleType.Pinned)
let mutable private count = 0

/// Get the base address of the function table (stable, pinned)
let baseAddress () : nativeint =
    handle.AddrOfPinnedObject()

/// Get current count of allocated slots
let getCount () : int = count

/// Allocate a slot (placeholder), return its index. Address set later via patch.
let allocSlot () : int =
    if count >= table.Length then
        eprintfn "CRITICAL: FuncTable reallocation at count=%d! Base address will change!" count
        let oldBase = handle.AddrOfPinnedObject()
        handle.Free()
        let newTable = Array.zeroCreate (table.Length * 2)
        System.Array.Copy(table, newTable, table.Length)
        table <- newTable
        handle <- System.Runtime.InteropServices.GCHandle.Alloc(table, System.Runtime.InteropServices.GCHandleType.Pinned)
        let newBase = handle.AddrOfPinnedObject()
        eprintfn "  Old base: 0x%X  New base: 0x%X" oldBase newBase
    let idx = count
    table.[idx] <- 0L
    count <- count + 1
    idx

/// Register a code address, return its index
let register (codeAddr: int64) : int =
    let idx = allocSlot ()
    table.[idx] <- codeAddr
    idx

/// Patch slot at index with a real address
let patch (idx: int) (codeAddr: int64) =
    table.[idx] <- codeAddr

/// Look up a code address by index
let lookup (idx: int) : int64 =
    table.[idx]

/// Reset (for testing)
let reset () =
    handle.Free()
    table <- Array.zeroCreate 256
    handle <- System.Runtime.InteropServices.GCHandle.Alloc(table, System.Runtime.InteropServices.GCHandleType.Pinned)
    count <- 0
