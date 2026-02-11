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
/// 16 bytes: hash + slot index + name string
[<Struct; StructLayout(LayoutKind.Sequential)>]
type PropDescriptor =
    val mutable NameHash: int64    // Property name hash (8 bytes)
    val mutable SlotIndex: int32   // Slot index within object (4 bytes)
    val mutable NameStr: int32     // Tagged string value for property name (4 bytes)

/// Shape descriptor header (variable size follows)
/// Fixed part: 16 bytes, followed by PropDescriptor array
[<Struct; StructLayout(LayoutKind.Sequential)>]
type ShapeHeader =
    val mutable PropCount: int32       // Number of properties (4 bytes)
    val mutable ObjectSize: int32      // Total object size in bytes (4 bytes)
    val mutable Flags: int32           // [8:4] bit 0 = HAS_PROTO (slot 0 is __proto__)
    val mutable ValidityCellIdx: int32 // [12:4] Byte offset into validity cell array (0 = none)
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
    // Validity cells for proto IC caching
    val mutable ValidityCellBase: int64       // [144:8] Base address of validity cell array
    val mutable NextValidityCell: int64       // [152:8] Next byte offset to allocate (starts at 4)
    // Function prototype for method dispatch on closures
    val mutable FunctionProtoAddr: int64      // [160:8] Compressed pointer to Function.prototype object (0 = not set)
    // Property flags table (per-shape per-slot flags for defineProperty)
    val mutable PropFlagsBase: int64          // [168:8] Base address of property flags array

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
    // Validity cells
    let ValidityCellBase = 144L
    let NextValidityCell = 152L
    // Function prototype
    let FunctionProtoAddr = 160L
    // Property flags
    let PropFlagsBase = 168L

/// Catch frame layout offsets (stack-allocated)
module CatchFrameOffsets =
    let PreviousHandler = 0L   // Previous handler frame or 0
    let HandlerAddress = 8L    // Address of catch block
    let SavedRBP = 16L         // RBP to restore on catch
    let FrameSize = 24L        // Total size of catch frame

// ============================================================================
// Global Pinned Context Buffer
// Single RuntimeContext buffer shared by JIT code and managed runtime
// ============================================================================

let private contextBuffer = Array.zeroCreate<byte> 176
let private contextHandle = GCHandle.Alloc(contextBuffer, GCHandleType.Pinned)
let contextPtr = contextHandle.AddrOfPinnedObject()

// Validity cell array for proto IC caching (4096 cells * 4 bytes = 16KB)
// Cell 0 (byte offset 0) is always 0 (sentinel for "no cell")
// Real cells start at byte offset 4
let private validityCellBuffer = Array.zeroCreate<byte> (4096 * 4)
let private validityCellHandle = GCHandle.Alloc(validityCellBuffer, GCHandleType.Pinned)
let validityCellPtr = validityCellHandle.AddrOfPinnedObject()

let readCtx (offset: int) : nativeint = Marshal.ReadIntPtr(contextPtr + nativeint offset)
let writeCtx (offset: int) (value: nativeint) = Marshal.WriteIntPtr(contextPtr + nativeint offset, value)
let readCtx64 (offset: int) : int64 = Marshal.ReadInt64(contextPtr + nativeint offset)
let writeCtx64 (offset: int) (value: int64) = Marshal.WriteInt64(contextPtr + nativeint offset, value)
let readCtx32 (offset: int) : int32 = Marshal.ReadInt32(contextPtr + nativeint offset)
let writeCtx32 (offset: int) (value: int32) = Marshal.WriteInt32(contextPtr + nativeint offset, value)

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
    val mutable ByteOffset: int32      // [8:4] Own: byte offset to slot. Proto: cached 32-bit value
    val mutable ProtoValidity: int32   // [12:4] 0 = own property. Non-zero = validity cell byte offset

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

