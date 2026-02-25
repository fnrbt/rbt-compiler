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

/// Maximum properties per shape (for fixed-size allocation, legacy)
let MaxPropsPerShape = 32

/// Maximum usable property descriptors per shape block (before link slot)
/// Block layout: 16-byte header + 2047 descriptors; last descriptor slot is reserved as overflow link.
let MaxPropsPerBlock = 2046

/// Size of each shape block in bytes: 16-byte header + 2047 PropDescriptor slots (2047 x 16 = 32752)
let ShapeBlockSize = 32768

/// Size of shape descriptor in bytes: one shape block
let ShapeDescriptorSize = ShapeBlockSize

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
    // GC: entry point RBP (top of JIT stack for GC stack scanning)
    val mutable EntryRBP: int64              // [168:8] RBP from main entry (top of JIT stack)
    // Console output buffer (shared with host for stdout/browser console)
    val mutable ConsoleOutputBase: int64      // [176:8] Base address of console output buffer
    val mutable ConsoleOutputPos: int64       // [184:8] Current write position in buffer
    // Exception value (written by ThrowWithUnwind and lexical throw, read by handler)
    val mutable ExceptionValue: int64        // [192:8] Current exception value
    // Primitive prototype addresses (for method dispatch on strings, numbers, booleans)
    val mutable StringProtoAddr: int64       // [200:8] Compressed pointer to String.prototype object
    val mutable NumberProtoAddr: int64       // [208:8] Compressed pointer to Number.prototype object
    val mutable BooleanProtoAddr: int64      // [216:8] Compressed pointer to Boolean.prototype object
    val mutable ArrayProtoAddr: int64        // [224:8] Compressed pointer to Array.prototype object
    // Prebuilt TypeError objects (allocated by JS prelude, loaded by throw stub)
    val mutable TypeErrorNullValue: int64       // [232:8] "Cannot read properties of null"
    val mutable TypeErrorUndefinedValue: int64  // [240:8] "Cannot read properties of undefined"
    val mutable ObjectProtoAddr: int64          // [248:8] Compressed pointer to Object.prototype object
    // Accessor (getter/setter) communication fields
    val mutable AccessorGetterFn: int64        // [256:8] Getter function (heap offset) for accessor sentinel
    val mutable AccessorThisObj: int64         // [264:8] This object (heap offset) for accessor sentinel
    // RegExp prototype
    val mutable RegExpProtoAddr: int64         // [272:8] Compressed pointer to RegExp.prototype object
    // Accessor setter communication fields
    val mutable AccessorSetterFn: int64        // [280:8] Setter function (heap offset) for accessor sentinel
    val mutable AccessorSetterThisObj: int64   // [288:8] This object (heap offset) for setter accessor
    val mutable AccessorSetterValue: int64     // [296:8] Value to pass to setter function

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
    // GC: entry RBP
    let EntryRBP = 168L
    // Console output
    let ConsoleOutputBase = 176L
    let ConsoleOutputPos = 184L
    // Exception value (written by ThrowWithUnwind and lexical throw, read by handler)
    let ExceptionValue = 192L
    // Primitive prototypes
    let StringProtoAddr = 200L
    let NumberProtoAddr = 208L
    let BooleanProtoAddr = 216L
    let ArrayProtoAddr = 224L
    let TypeErrorNullValue = 232L
    let TypeErrorUndefinedValue = 240L
    let ObjectProtoAddr = 248L
    let AccessorGetterFn = 256L
    let AccessorThisObj = 264L
    let RegExpProtoAddr = 272L
    let AccessorSetterFn = 280L
    let AccessorSetterThisObj = 288L
    let AccessorSetterValue = 296L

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

/// Size of RuntimeContext struct in bytes
/// This must match the actual struct layout.
[<Literal>]
let ContextSize = 304

// Use native memory (Marshal.AllocHGlobal) instead of pinned managed arrays
// to avoid GC scanning these buffers as potential managed references.
// These contain native pointers that could confuse the GC if pinned in managed heap.
//
// Initially allocated standalone. When heap is initialized, this gets re-pointed
// to the heap's context prefix (immediately before heap memory) so that R14 (heap base)
// can access context fields via negative offsets: [R14 - ContextSize + fieldOffset].
let mutable contextPtr =
    let p = Marshal.AllocHGlobal(ContextSize)
    for i in 0..ContextSize-1 do Marshal.WriteByte(p + nativeint i, 0uy)
    p

/// Migrate context data to the heap's context prefix area.
/// Called once after heap allocation. Copies current context to heapContextBase,
/// frees the old standalone buffer, and updates contextPtr.
let migrateContextToHeap (heapContextBase: nativeint) =
    if contextPtr = heapContextBase then () // Already migrated
    else
        // Copy existing context data to the new location
        for i in 0..ContextSize-1 do
            Marshal.WriteByte(heapContextBase + nativeint i, Marshal.ReadByte(contextPtr + nativeint i))
        let oldPtr = contextPtr
        contextPtr <- heapContextBase
        Marshal.FreeHGlobal(oldPtr)

// Validity cell array for proto IC caching (growable)
// Cell 0 (byte offset 0) is always 0 (sentinel for "no cell")
// Real cells start at byte offset 4
let mutable private validityCellCapacity = 16384  // 16K cells
let mutable private validityCellSize = validityCellCapacity * 4
let mutable validityCellPtr =
    let p = Marshal.AllocHGlobal(validityCellSize)
    for i in 0..validityCellSize-1 do Marshal.WriteByte(p + nativeint i, 0uy)
    p

/// Ensure validity cell array has capacity for at least neededBytes
let ensureValidityCellCapacity (neededBytes: int) =
    if neededBytes > validityCellSize then
        let oldSize = validityCellSize
        while neededBytes > validityCellCapacity * 4 do
            validityCellCapacity <- validityCellCapacity * 2
        validityCellSize <- validityCellCapacity * 4
        let newPtr = Marshal.AllocHGlobal(validityCellSize)
        for i in 0..validityCellSize-1 do Marshal.WriteByte(newPtr + nativeint i, 0uy)
        // Copy old data
        for i in 0..oldSize-1 do
            Marshal.WriteByte(newPtr + nativeint i, Marshal.ReadByte(validityCellPtr + nativeint i))
        let oldPtr = validityCellPtr
        validityCellPtr <- newPtr
        Marshal.FreeHGlobal(oldPtr)
        // Update context pointer (ValidityCellBase offset = 144)
        Marshal.WriteInt64(contextPtr + nativeint (int ContextOffsets.ValidityCellBase), int64 validityCellPtr)

// Console output buffer (1MB native buffer for JIT to write into)
let private consoleOutputSize = 1024 * 1024
let consoleOutputPtr =
    let p = Marshal.AllocHGlobal(consoleOutputSize)
    for i in 0..consoleOutputSize-1 do Marshal.WriteByte(p + nativeint i, 0uy)
    p

/// Initialize console output buffer fields in context
let initConsoleOutput () =
    Marshal.WriteInt64(contextPtr + nativeint (int ContextOffsets.ConsoleOutputBase), int64 consoleOutputPtr)
    Marshal.WriteInt64(contextPtr + nativeint (int ContextOffsets.ConsoleOutputPos), 0L)

/// Flush console output buffer: returns output string and resets position
let flushConsoleOutput () : string option =
    eprintfn "[flush] entering, contextPtr=0x%X" (int64 contextPtr)
    let pos = Marshal.ReadInt64(contextPtr + nativeint (int ContextOffsets.ConsoleOutputPos))
    eprintfn "[flush] pos=%d" pos
    if pos > 0L then
        let len = int pos
        eprintfn "[flush] allocating %d bytes" len
        let bytes = Array.zeroCreate<byte> len
        eprintfn "[flush] copying from 0x%X" (int64 consoleOutputPtr)
        Marshal.Copy(consoleOutputPtr, bytes, 0, len)
        eprintfn "[flush] decoding"
        let output = System.Text.Encoding.UTF8.GetString(bytes, 0, len)
        eprintfn "[flush] resetting pos"
        Marshal.WriteInt64(contextPtr + nativeint (int ContextOffsets.ConsoleOutputPos), 0L)
        eprintfn "[flush] done, len=%d" output.Length
        Some output
    else
        eprintfn "[flush] nothing to flush"
        None

let readCtx (offset: int) : nativeint = Marshal.ReadIntPtr(contextPtr + nativeint offset)
let writeCtx (offset: int) (value: nativeint) = Marshal.WriteIntPtr(contextPtr + nativeint offset, value)
let readCtx64 (offset: int) : int64 = Marshal.ReadInt64(contextPtr + nativeint offset)
let writeCtx64 (offset: int) (value: int64) = Marshal.WriteInt64(contextPtr + nativeint offset, value)
let readCtx32 (offset: int) : int32 = Marshal.ReadInt32(contextPtr + nativeint offset)
let writeCtx32 (offset: int) (value: int32) = Marshal.WriteInt32(contextPtr + nativeint offset, value)

// ============================================================================
// Array expando table (non-index properties on arrays)
// ============================================================================

[<Literal>]
let ArrayExpandoEntrySize = 24  // [arrayOff:i64][propHash:i64][value:i64]

[<Literal>]
let ArrayExpandoCapacity = 8192  // must stay power-of-two

let mutable private arrayExpandoTablePtr = 0n

let private ensureArrayExpandoTableAllocated () =
    if arrayExpandoTablePtr = 0n then
        let totalBytes = ArrayExpandoCapacity * ArrayExpandoEntrySize
        arrayExpandoTablePtr <- Marshal.AllocHGlobal(totalBytes)

let initArrayExpandoTable () =
    let totalBytes = ArrayExpandoCapacity * ArrayExpandoEntrySize
    ensureArrayExpandoTableAllocated()
    for i in 0..totalBytes-1 do
        Marshal.WriteByte(arrayExpandoTablePtr + nativeint i, 0uy)

let getArrayExpandoTableBase () : int64 =
    ensureArrayExpandoTableAllocated()
    int64 arrayExpandoTablePtr

let getArrayExpandoTableMask () : int64 =
    int64 (ArrayExpandoCapacity - 1)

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
