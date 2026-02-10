/// Two-space copying collector heap for JavaScript objects
module Js.Runtime.Heap

open System
open System.Runtime.InteropServices
open Js.Value.Tagged
open Js.Object.Shape
open Js.Object.JsObject

module Tagged = Js.Value.Tagged

/// Default heap size (4 MB total, 2MB per semispace)
[<Literal>]
let DEFAULT_HEAP_SIZE = 4 * 1024 * 1024

/// Two-space heap allocator
type Heap(size: int) =
    let memory = Marshal.AllocHGlobal(nativeint size)
    let spaceSize = size / 2

    // Current semispace (0 or 1)
    let mutable currentSpace = 0
    // Start at offset 8 - reserve offset 0 for pointer compression
    // With compressed pointers, offset 0 would compress to 0 which looks like null
    // Starting at 8 ensures all valid objects have non-zero compressed offsets
    let mutable nextFree = 8

    /// Get base of current from-space
    member _.FromSpaceBase() =
        memory + nativeint (currentSpace * spaceSize)

    /// Get limit of current from-space
    member _.FromSpaceLimit() =
        memory + nativeint ((currentSpace + 1) * spaceSize)

    /// Get base of to-space
    member _.ToSpaceBase() =
        memory + nativeint ((1 - currentSpace) * spaceSize)

    /// Get current free pointer
    member _.FreePtr() =
        memory + nativeint (currentSpace * spaceSize + nextFree)

    /// Get space size
    member _.SpaceSize = spaceSize

    /// Allocate raw bytes, returns pointer
    member this.AllocRaw(bytes: int) : nativeint =
        // Align to 8 bytes
        let aligned = (bytes + 7) &&& ~~~7
        if nextFree + aligned > spaceSize then
            failwith "Heap overflow - need GC"
        let ptr = this.FromSpaceBase() + nativeint nextFree
        nextFree <- nextFree + aligned
        ptr

    /// Sync nextFree with JIT's allocation pointer
    /// jitAllocPtr is the absolute pointer; convert to offset from fromSpace
    member this.SyncWithJitAllocPtr(jitAllocPtr: nativeint) =
        let fromBase = this.FromSpaceBase()
        let offset = int (jitAllocPtr - fromBase)
        if offset >= 8 && offset <= spaceSize then
            nextFree <- offset
        else
            eprintfn "WARNING: Invalid JIT allocPtr 0x%X (fromBase=0x%X, offset=%d)" jitAllocPtr fromBase offset

    /// Flip spaces (called after GC)
    member this.FlipSpaces(newFree: int) =
        currentSpace <- 1 - currentSpace
        nextFree <- newFree

    /// Allocate a JavaScript object with given initial slot capacity
    member this.AllocObject(initialSlots: int) : nativeint =
        let size = objectSize (max initialSlots MAX_SLOTS)
        let ptr = this.AllocRaw(size)
        // Initialize with empty shape
        initObject ptr
        initSlots ptr (max initialSlots MAX_SLOTS)
        ptr

    /// Allocate a JavaScript object and return as JsValue
    member this.AllocObjectValue(initialSlots: int) : JsValue =
        let ptr = this.AllocObject(initialSlots)
        ofObject ptr

    /// Allocate a string (stores [tag:4][cu0:2][cu1:2]...)
    /// Layout matches JsStringHeader: tag=1 (HeapTag.String), then UTF-16 code units
    member this.AllocString(s: string) : nativeint =
        let numCodeUnits = s.Length
        let ptr = this.AllocRaw(4 + numCodeUnits * 2)  // 4 (uniform header) + code units * 2
        // Write uniform header: [tag:8=1][gc:8=0][slotCount:16=numCodeUnits]
        let header = 1 ||| (numCodeUnits <<< 16)
        Marshal.WriteInt32(ptr, header)
        // Write UTF-16 code units at offset 4
        for i = 0 to numCodeUnits - 1 do
            Marshal.WriteInt16(ptr + nativeint (4 + i * 2), int16 s.[i])
        ptr

    /// Allocate a string and return as JsValue
    member this.AllocStringValue(s: string) : JsValue =
        let ptr = this.AllocString(s)
        ofString ptr

    /// Read a string from a string pointer
    /// Layout: [tag:4][cu0:2][cu1:2]...
    member _.ReadString(ptr: nativeint) : string =
        // Read length from uniform header (upper 16 bits at offset 0)
        let header = Marshal.ReadInt32(ptr)
        let numCodeUnits = (header >>> 16) &&& 0xFFFF
        let chars = Array.zeroCreate<char> numCodeUnits
        // Read UTF-16 code units starting at offset 4
        for i = 0 to numCodeUnits - 1 do
            chars.[i] <- char (uint16 (Marshal.ReadInt16(ptr + nativeint (4 + i * 2))))
        new string(chars)

    /// Get used memory
    member _.Used = nextFree

    /// Get total size
    member _.Size = size

    /// Reset heap (for testing/GC)
    member _.Reset() =
        // Start at 0 - no reserved slots needed (special values are immediate)
        nextFree <- 0

    interface IDisposable with
        member _.Dispose() =
            Marshal.FreeHGlobal(memory)

/// Global heap instance
let mutable globalHeap : Heap option = None

/// Initialize global heap
let init (size: int) =
    match globalHeap with
    | Some h -> (h :> IDisposable).Dispose()
    | None -> ()
    let heap = new Heap(size)
    globalHeap <- Some heap

    // Set heap base for pointer compression
    // Note: With 3-bit tagging, special values (null, undefined, true, false)
    // are immediate tagged values, not heap addresses
    Tagged.initHeapBase (heap.FromSpaceBase())

/// Initialize with default size
let initDefault() = init DEFAULT_HEAP_SIZE

/// Get global heap
let get() =
    match globalHeap with
    | Some h -> h
    | None ->
        initDefault()
        globalHeap.Value

/// Sync heap's nextFree with JIT's allocation pointer
/// Call this after running JIT code that allocates, before F# allocations
let syncWithJitAllocPtr (jitAllocPtr: nativeint) =
    get().SyncWithJitAllocPtr(jitAllocPtr)

/// Allocate an object
let allocObject() =
    get().AllocObject(8)

/// Allocate an object as JsValue
let allocObjectValue() =
    get().AllocObjectValue(8)

/// Allocate a string as JsValue
let allocStringValue (s: string) =
    get().AllocStringValue(s)

/// Allocate a HeapNumber: [tag:4][padding:4][float64:8] = 16 bytes
let allocNumber (d: float) : Js.Value.Tagged.JsValue =
    let heap = get()
    let ptr = heap.AllocRaw(16)
    Marshal.WriteInt32(ptr, 0)  // uniform header: tag=0 (Number), slotCount=0
    let bits = System.BitConverter.DoubleToInt64Bits(d)
    Marshal.WriteInt64(ptr + 4n, bits)  // float at offset 4
    Js.Value.Tagged.ofPointer ptr  // heap offset (tag=000, converted from absolute)

/// Read a string from pointer
let readString (ptr: nativeint) =
    get().ReadString(ptr)
