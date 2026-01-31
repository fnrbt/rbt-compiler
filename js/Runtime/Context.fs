/// Runtime context structs and type aliases
/// These define the memory layout accessed by generated code
module Js.Runtime.Context

open System.Runtime.InteropServices

// ============================================================================
// Type Aliases for Clarity
// ============================================================================

/// Tagged JS value (Smi or heap pointer, LSB distinguishes)
type Value = int64

/// Raw untagged pointer
type Ptr = int64

/// Slot index within an object
type SlotIndex = int64

/// Byte count for sizes
type Size = int64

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
