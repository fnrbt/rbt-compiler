/// Runtime context structs and type aliases
/// These define the memory layout accessed by generated code
module Js.Runtime.Context

open System.Runtime.InteropServices

// ============================================================================
// Type Aliases for Clarity
// ============================================================================

/// Tagged JS value (Smi or heap pointer, 32-bit with 3-bit tag)
type Val = int32

/// Raw untagged pointer (absolute address, stays 64-bit)
type Ptr = int64

/// Slot index within an object
type SlotIndex = int32

/// Byte count for sizes
type Size = int32

/// Property name hash
type PropHash = int64

// ============================================================================
// Shape Descriptors (native memory layout)
// ============================================================================

/// Single property descriptor within a shape
/// 16 bytes: hash + slot index + padding
[<Struct; StructLayout(LayoutKind.Sequential)>]
type PropDescriptor =
    val mutable NameHash: int64    // Property name hash (8 bytes)
    val mutable SlotIndex: int32   // Slot index within object (4 bytes)
    val mutable Padding: int32     // Padding for alignment (4 bytes)

/// Shape descriptor header (variable size follows)
/// Fixed part: 16 bytes, followed by PropDescriptor array
[<Struct; StructLayout(LayoutKind.Sequential)>]
type ShapeHeader =
    val mutable PropCount: int32   // Number of properties (4 bytes)
    val mutable ObjectSize: int32  // Total object size in bytes (4 bytes)
    val mutable Padding1: int64    // Alignment padding (8 bytes)
    // PropDescriptor[] follows immediately after

/// Maximum properties per shape (for fixed-size allocation)
let MaxPropsPerShape = 32

/// Size of shape descriptor in bytes (header + max descriptors)
let ShapeDescriptorSize = 16 + MaxPropsPerShape * 16  // 528 bytes

// ============================================================================
// Runtime Context (native memory layout)
// ============================================================================

/// Runtime context - single struct holding all runtime state
/// Passed to JIT code, pointer saved on stack, accessed via offsets
[<Struct; StructLayout(LayoutKind.Sequential)>]
type RuntimeContext =
    val mutable AllocPtr: int64        // [0:8]   Current bump allocation pointer (young gen)
    val mutable AllocEnd: int64        // [8:8]   End of young from-space (GC trigger)
    val mutable ShapeTableBase: int64  // [16:8]  Base address of shape descriptor array
    val mutable ShapeCount: int64      // [24:8]  Number of shapes allocated
    val mutable ICDataBase: int64      // [32:8]  Base address of IC data region
    val mutable CardTableBase: int64   // [40:8]  Base address of card table (for GC)
    val mutable HeapBase: int64        // [48:8]  Base address of heap (for card index calc)
    val mutable ICSlotCount: int64     // [56:8]  Number of IC slots allocated
    // Generational GC fields
    val mutable YoungFromBase: int64   // [64:8]  Base of young from-space
    val mutable YoungToBase: int64     // [72:8]  Base of young to-space
    val mutable YoungSize: int64       // [80:8]  Size of each young semispace
    val mutable OldGenBase: int64      // [88:8]  Base of old generation
    val mutable OldAllocPtr: int64     // [96:8]  Allocation pointer in old gen
    val mutable OldGenEnd: int64       // [104:8] End of old generation
    // Exception handling fields
    val mutable ExceptionHandlerChain: int64  // [112:8] Pointer to current catch handler frame
    // Catch frame layout (on stack):
    //   [0:8]  = Previous handler frame pointer (or 0 for base)
    //   [8:8]  = Handler address (catch block code)
    //   [16:8] = Saved RBP (frame to restore on catch)
    // Microtask queue (for promises)
    val mutable MicrotaskQueueHead: int64     // [120:8] Head of microtask queue (first node)
    val mutable MicrotaskQueueTail: int64     // [128:8] Tail of microtask queue (last node)
    // Global object
    val mutable GlobalThis: int32             // [136:4] globalThis heap offset (tagged Val)
    val mutable GlobalThisPad: int32          // [140:4] Padding for alignment

/// Field offset constants (for use in quotations without struct ops)
module ContextOffsets =
    let AllocPtr = 0L
    let AllocEnd = 8L
    let ShapeTableBase = 16L
    let ShapeCount = 24L
    let ICDataBase = 32L
    let CardTableBase = 40L
    let HeapBase = 48L
    let ICSlotCount = 56L
    // Generational GC
    let YoungFromBase = 64L
    let YoungToBase = 72L
    let YoungSize = 80L
    let OldGenBase = 88L
    let OldAllocPtr = 96L
    let OldGenEnd = 104L
    // Exception handling
    let ExceptionHandlerChain = 112L
    // Microtask queue
    let MicrotaskQueueHead = 120L
    let MicrotaskQueueTail = 128L
    // Global object
    let GlobalThis = 136L

/// Catch frame layout offsets (stack-allocated)
module CatchFrameOffsets =
    let PreviousHandler = 0L   // Previous handler frame or 0
    let HandlerAddress = 8L    // Address of catch block
    let SavedRBP = 16L         // RBP to restore on catch
    let FrameSize = 24L        // Total size of catch frame

// ============================================================================
// Inline Cache Data Structures
// ============================================================================

/// IC data layout struct (16 bytes) - monomorphic (legacy)
[<Struct; StructLayout(LayoutKind.Sequential)>]
type ICData =
    val mutable CachedShapeId: int64   // [0:8]
    val mutable ByteOffset: int32      // [8:4]
    val mutable Padding: int32         // [12:4]

/// Single entry in polymorphic IC (16 bytes)
[<Struct; StructLayout(LayoutKind.Sequential)>]
type PolyICEntry =
    val mutable ShapeId: int64         // [0:8] Shape ID (0 = empty)
    val mutable ByteOffset: int32      // [8:4] Byte offset to slot
    val mutable Padding: int32         // [12:4]

/// Polymorphic IC data layout (72 bytes for 4 entries)
/// Supports monomorphic -> polymorphic -> megamorphic transitions
[<Struct; StructLayout(LayoutKind.Sequential)>]
type PolyICData =
    val mutable EntryCount: int32      // [0:4] Number of valid entries (0-4)
    val mutable State: int32           // [4:4] IC state: 0=uninit, 1=mono, 2=poly, 3=mega
    val mutable Entry0: PolyICEntry    // [8:16]
    val mutable Entry1: PolyICEntry    // [24:16]
    val mutable Entry2: PolyICEntry    // [40:16]
    val mutable Entry3: PolyICEntry    // [56:16]
    // Total: 72 bytes

/// IC state constants
module ICState =
    let Uninitialized = 0
    let Monomorphic = 1
    let Polymorphic = 2
    let Megamorphic = 3

/// Size of polymorphic IC data
let PolyICDataSize = Marshal.SizeOf<PolyICData>()

// ============================================================================
// Runtime Context Manager
// Allocates and pins native memory for runtime state
// ============================================================================

/// RuntimeContext manager - allocates and pins all runtime memory
/// Only does initial allocation - runtime operations use compiled intrinsics
type RuntimeContextManager() =
    // Generational heap layout:
    // - Young from-space: 256KB (allocation happens here)
    // - Young to-space: 256KB (Cheney copy target)
    // - Old generation: 512KB (promoted objects)
    // Total: 1MB
    let heapSize = 1024 * 1024
    let youngSize = 256 * 1024  // Each semispace
    let oldSize = 512 * 1024

    let heapBuffer = Array.zeroCreate<byte> heapSize
    let heapHandle = GCHandle.Alloc(heapBuffer, GCHandleType.Pinned)
    let heapBase = int64 (heapHandle.AddrOfPinnedObject())

    // Young generation: two semispaces for Cheney copying
    let youngFromBase = heapBase
    let youngToBase = heapBase + int64 youngSize

    // Old generation: bump allocation for promoted objects
    let oldGenBase = heapBase + int64 (2 * youngSize)
    let oldGenEnd = heapBase + int64 heapSize

    // Allocate shape table (enough for 1024 shapes)
    let maxShapes = 1024
    let shapeTableBuffer = Array.zeroCreate<byte> (maxShapes * ShapeDescriptorSize)
    let shapeTableHandle = GCHandle.Alloc(shapeTableBuffer, GCHandleType.Pinned)
    let shapeTableBase = int64 (shapeTableHandle.AddrOfPinnedObject())

    // Allocate IC data region for polymorphic ICs (16KB = 226 IC slots at 72 bytes each)
    let polyICSlotSize = 72  // sizeof(PolyICData)
    let icDataBuffer = Array.zeroCreate<byte> (16 * 1024)
    let icDataHandle = GCHandle.Alloc(icDataBuffer, GCHandleType.Pinned)
    let icDataBase = int64 (icDataHandle.AddrOfPinnedObject())

    // Allocate card table (heap_size / 512 bytes = 2KB for 1MB heap)
    // Each byte covers 512 bytes of heap; dirty = old gen object has young ptr
    let cardTableSize = heapSize / 512
    let cardTableBuffer = Array.zeroCreate<byte> cardTableSize
    let cardTableHandle = GCHandle.Alloc(cardTableBuffer, GCHandleType.Pinned)
    let cardTableBase = int64 (cardTableHandle.AddrOfPinnedObject())

    // Allocate and initialize RuntimeContext struct (144 bytes for all fields)
    let contextBuffer = Array.zeroCreate<byte> 144
    let contextHandle = GCHandle.Alloc(contextBuffer, GCHandleType.Pinned)
    let contextAddr = contextHandle.AddrOfPinnedObject()

    do
        // Initialize context fields
        Marshal.WriteInt64(contextAddr, 0, youngFromBase)               // AllocPtr (start of young from-space)
        Marshal.WriteInt64(contextAddr, 8, youngFromBase + int64 youngSize) // AllocEnd (end of young from-space)
        Marshal.WriteInt64(contextAddr, 16, shapeTableBase)             // ShapeTableBase
        Marshal.WriteInt64(contextAddr, 24, 1L)                         // ShapeCount (0 reserved)
        Marshal.WriteInt64(contextAddr, 32, icDataBase)                 // ICDataBase
        Marshal.WriteInt64(contextAddr, 40, cardTableBase)              // CardTableBase
        Marshal.WriteInt64(contextAddr, 48, heapBase)                   // HeapBase
        Marshal.WriteInt64(contextAddr, 56, 0L)                         // ICSlotCount
        // Generational GC fields
        Marshal.WriteInt64(contextAddr, 64, youngFromBase)              // YoungFromBase
        Marshal.WriteInt64(contextAddr, 72, youngToBase)                // YoungToBase
        Marshal.WriteInt64(contextAddr, 80, int64 youngSize)            // YoungSize
        Marshal.WriteInt64(contextAddr, 88, oldGenBase)                 // OldGenBase
        Marshal.WriteInt64(contextAddr, 96, oldGenBase)                 // OldAllocPtr (start at base)
        Marshal.WriteInt64(contextAddr, 104, oldGenEnd)                 // OldGenEnd

    /// Get the pinned address of the RuntimeContext
    member _.ContextAddress : int64 = int64 contextAddr

    /// Get shape table base address (for compile-time shape registration)
    member _.ShapeTableBase : int64 = shapeTableBase

    /// Get IC data base address
    member _.ICDataBase : int64 = icDataBase

    /// Shape descriptor size (for calculating addresses)
    member _.ShapeDescriptorSize : int = ShapeDescriptorSize

    interface System.IDisposable with
        member _.Dispose() =
            heapHandle.Free()
            shapeTableHandle.Free()
            icDataHandle.Free()
            cardTableHandle.Free()
            contextHandle.Free()
