/// Runtime context structs and type aliases
/// These define the memory layout accessed by generated code
module Js.Runtime.Context

open System
open System.Runtime.InteropServices
open Js.QuoteLang.TypedPtr

// ============================================================================
// Type Aliases for Clarity
// ============================================================================

/// Tagged JS value (Smi or heap pointer, 32-bit with 3-bit tag): QuoteLang's `Val`, one type for
/// the runtime's quotations and the managed code that handles the same values.
type Val = Js.QuoteLang.QuoteLang.Val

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
/// 24 bytes: hash + slot index + name string + interned name symbol
[<Struct; StructLayout(LayoutKind.Sequential)>]
type PropDescriptor =
    val mutable NameHash: int64    // Property name hash (8 bytes)
    val mutable SlotIndex: int32   // Slot index within object (4 bytes)
    [<Js.IR.StructLayout.TaggedValue>] val mutable NameStr: int32     // Tagged string value for property name (4 bytes)
    val mutable NameSymbol: int32  // Interned property name symbol (4 bytes; 0 = unknown)
    val mutable Padding: int32     // Keep descriptor size 8-byte aligned

/// Shape descriptor header (variable size follows)
/// Fixed part: 16 bytes, followed by PropDescriptor array
[<Struct; StructLayout(LayoutKind.Sequential)>]
type ShapeHeader =
    val mutable PropCount: int32       // Number of properties (4 bytes)
    val mutable ObjectSize: int32      // Total object size in bytes (4 bytes)
    val mutable Flags: int32           // [8:4] bit 0 = HAS_PROTO (slot 0 is __proto__), bit 11 (0x800) = HAS_OWN_PROTO_PROP
    val mutable ValidityCellIdx: int32 // [12:4] Byte offset into validity cell array (0 = none)
    // PropDescriptor[] follows immediately after

/// Size of each shape block in bytes.
/// 1KB is large enough for common small shapes while avoiding the old 4KB-per-shape waste.
let ShapeBlockSize = 1024

/// Total descriptor slots that fit after the fixed header.
let ShapeDescriptorSlotsPerBlock =
    (ShapeBlockSize - Marshal.SizeOf<ShapeHeader>()) / Marshal.SizeOf<PropDescriptor>()

/// Maximum usable property descriptors per shape block (before link slot).
/// The last slot is reserved as the overflow-link sentinel for multi-block shapes.
let MaxPropsPerBlock = ShapeDescriptorSlotsPerBlock - 1

/// Size of shape descriptor in bytes: one shape block.
let ShapeDescriptorSize = ShapeBlockSize

[<Struct; StructLayout(LayoutKind.Sequential)>]
type ShapeOverflowLink =
    val mutable NextBlockAddr: int64

[<Struct>]
type ShapeProp =
    val Ptr: Ptr<PropDescriptor>
    new(ptr) = { Ptr = ptr }
    member x.NameHashPtr = x.Ptr.field(fun d -> d.NameHash)
    member x.SlotIndexPtr = x.Ptr.field(fun d -> d.SlotIndex)
    member x.NameStrPtr = x.Ptr.field(fun d -> d.NameStr)
    member x.NameSymbolPtr = x.Ptr.field(fun d -> d.NameSymbol)
    member x.NameHash = x.NameHashPtr.load()
    member x.SlotIndex = x.SlotIndexPtr.load()
    member x.NameStr = x.NameStrPtr.load()
    member x.NameSymbol = x.NameSymbolPtr.load()
    member x.WriteNameHash(v) = x.NameHashPtr.store(v)
    member x.WriteSlotIndex(v) = x.SlotIndexPtr.store(v)
    member x.WriteNameStr(v) = x.NameStrPtr.store(v)
    member x.WriteNameSymbol(v) = x.NameSymbolPtr.store(v)

[<Struct>]
type ShapeBlock =
    val HeaderPtr: Ptr<ShapeHeader>
    new(headerPtr) = { HeaderPtr = headerPtr }
    member x.RawAddr = x.HeaderPtr.raw
    member x.RawNative = nativeint x.RawAddr
    member x.PropCountPtr = x.HeaderPtr.field(fun h -> h.PropCount)
    member x.ObjectSizePtr = x.HeaderPtr.field(fun h -> h.ObjectSize)
    member x.FlagsPtr = x.HeaderPtr.field(fun h -> h.Flags)
    member x.ValidityCellIdxPtr = x.HeaderPtr.field(fun h -> h.ValidityCellIdx)
    member x.PropCount = x.PropCountPtr.load()
    member x.ObjectSize = x.ObjectSizePtr.load()
    member x.Flags = x.FlagsPtr.load()
    member x.ValidityCellIdx = x.ValidityCellIdxPtr.load()
    member x.WritePropCount(v) = x.PropCountPtr.store(v)
    member x.WriteObjectSize(v) = x.ObjectSizePtr.store(v)
    member x.WriteFlags(v) = x.FlagsPtr.store(v)
    member x.WriteValidityCellIdx(v) = x.ValidityCellIdxPtr.store(v)
    member x.DescriptorBase =
        x.HeaderPtr.byteOffset(int64 (Marshal.SizeOf<ShapeHeader>())).cast<PropDescriptor>()
    member x.Prop(slotIndex: int) =
        ShapeProp(x.DescriptorBase.byteOffset(int64 slotIndex * int64 (Marshal.SizeOf<PropDescriptor>())))
    member x.LinkPtr =
        x.HeaderPtr
            .byteOffset(
                int64 (Marshal.SizeOf<ShapeHeader>())
                + int64 MaxPropsPerBlock * int64 (Marshal.SizeOf<PropDescriptor>()))
            .cast<ShapeOverflowLink>()
            .field(fun link -> link.NextBlockAddr)
    member x.NextBlockAddr = x.LinkPtr.load()
    member x.WriteNextBlockAddr(v) = x.LinkPtr.store(v)
    member x.NextBlock =
        let next = x.NextBlockAddr
        if next = 0L then None else Some(ShapeBlock(ptr<ShapeHeader> next))
    member x.SetNextBlock(nextBlock: ShapeBlock) =
        x.WriteNextBlockAddr(nextBlock.RawAddr)

[<Struct>]
type ShapeTable =
    val BaseAddr: int64
    new(baseAddr) = { BaseAddr = baseAddr }
    member x.Block(tableIndex: int64) =
        ShapeBlock(ptr<ShapeHeader>(x.BaseAddr + tableIndex * int64 ShapeDescriptorSize))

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
    [<Js.IR.StructLayout.TaggedValue>] val mutable MicrotaskQueueHead: int64     // [120:8] Head of microtask queue (first node)
    [<Js.IR.StructLayout.TaggedValue>] val mutable MicrotaskQueueTail: int64     // [128:8] Tail of microtask queue (last node)
    // Global object
    val mutable GlobalThis: int32             // [136:4] globalThis heap offset (tagged Val)
    val mutable GlobalThisPad: int32          // [140:4] Padding for alignment
    // Validity cells for proto IC caching
    val mutable ValidityCellBase: int64       // [144:8] Base address of validity cell array
    val mutable NextValidityCell: int64       // [152:8] Next byte offset to allocate (starts at 4)
    // Function prototype for method dispatch on closures
    [<Js.IR.StructLayout.TaggedValue>] val mutable FunctionProtoAddr: int64      // [160:8] Compressed pointer to Function.prototype object (0 = not set)
    // GC: entry point RBP (top of JIT stack for GC stack scanning)
    val mutable EntryRBP: int64              // [168:8] RBP from main entry (top of JIT stack)
    // Console output buffer (shared with host for stdout/browser console)
    val mutable ConsoleOutputBase: int64      // [176:8] Base address of console output buffer
    val mutable ConsoleOutputPos: int64       // [184:8] Current write position in buffer
    // Exception value (written by ThrowWithUnwind and lexical throw, read by handler)
    [<Js.IR.StructLayout.TaggedValue>] val mutable ExceptionValue: int64        // [192:8] Current exception value
    // Primitive prototype addresses (for method dispatch on strings, numbers, booleans)
    [<Js.IR.StructLayout.TaggedValue>] val mutable StringProtoAddr: int64       // [200:8] Compressed pointer to String.prototype object
    [<Js.IR.StructLayout.TaggedValue>] val mutable NumberProtoAddr: int64       // [208:8] Compressed pointer to Number.prototype object
    [<Js.IR.StructLayout.TaggedValue>] val mutable BooleanProtoAddr: int64      // [216:8] Compressed pointer to Boolean.prototype object
    [<Js.IR.StructLayout.TaggedValue>] val mutable ArrayProtoAddr: int64        // [224:8] Compressed pointer to Array.prototype object
    // Prebuilt TypeError objects (allocated by JS prelude, loaded by throw stub)
    [<Js.IR.StructLayout.TaggedValue>] val mutable TypeErrorNullValue: int64       // [232:8] "Cannot read properties of null"
    [<Js.IR.StructLayout.TaggedValue>] val mutable TypeErrorUndefinedValue: int64  // [240:8] "Cannot read properties of undefined"
    [<Js.IR.StructLayout.TaggedValue>] val mutable ObjectProtoAddr: int64          // [248:8] Compressed pointer to Object.prototype object
    // Accessor (getter/setter) communication fields
    [<Js.IR.StructLayout.TaggedValue>] val mutable AccessorGetterFn: int64        // [256:8] Getter function (heap offset) for accessor sentinel
    [<Js.IR.StructLayout.TaggedValue>] val mutable AccessorThisObj: int64         // [264:8] This object (heap offset) for accessor sentinel
    // RegExp prototype
    [<Js.IR.StructLayout.TaggedValue>] val mutable RegExpProtoAddr: int64         // [272:8] Compressed pointer to RegExp.prototype object
    // Accessor setter communication fields
    [<Js.IR.StructLayout.TaggedValue>] val mutable AccessorSetterFn: int64        // [280:8] Setter function (heap offset) for accessor sentinel
    [<Js.IR.StructLayout.TaggedValue>] val mutable AccessorSetterThisObj: int64   // [288:8] This object (heap offset) for setter accessor
    [<Js.IR.StructLayout.TaggedValue>] val mutable AccessorSetterValue: int64     // [296:8] Value to pass to setter function
    // Proxy dispatch fields
    [<Js.IR.StructLayout.TaggedValue>] val mutable ProxyTarget: int64             // [304:8] Proxy target object (0 = not in proxy dispatch)
    [<Js.IR.StructLayout.TaggedValue>] val mutable ProxyPropKey: int64            // [312:8] Property name string for proxy trap call
    [<Js.IR.StructLayout.TaggedValue>] val mutable ProxyReceiver: int64           // [320:8] Proxy receiver (the proxy itself)
    // Unicode Character Database (pinned pointer to ucd.dat bytes)
    val mutable UcdBaseAddr: int64             // [328:8] Base address of pinned UCD blob
    // Retired compatibility slot; number formatting is JIT-owned.
    [<Js.IR.StructLayout.TaggedValue>] val mutable NumToStrFuncPtr: int64         // [336:8] Reserved
    // UCD trie table offsets (relative to UcdBaseAddr)
    val mutable UcdCoreOff: int64              // [344:8] CORE table offset
    val mutable UcdBprpOff: int64              // [352:8] BPRP table offset
    // Native GC root table (64-bit tagged values)
    val mutable NativeRootTableBase: int64     // [360:8] Base address of native root table
    val mutable NativeRootCount: int64         // [368:8] Number of live native roots
    // Remembered set: a byte per 2 MiB of heap, set with the card; and the first heap
    // offset that is not nursery (a reference below it is young).
    val mutable CardSummaryBase: int64         // [376:8] Base address of the card summary
    val mutable YoungLimit: int64              // [384:8] End of the two nursery spaces, as a heap offset
    // Exact GC root spill buffer for current safepoint
    val mutable GcRootSpillBase: int64         // [392:8] Base address of exact root spill buffer
    val mutable GcRootSpillCount: int64        // [400:8] Number of 64-bit root entries in spill buffer
    val mutable RegexScratchBase: int64        // [408:8] Base address of regex scratch buffer
    val mutable RegexScratchSize: int64        // [416:8] Size of regex scratch buffer in bytes
    val mutable CurrentBaselineFtIdx: int64    // [424:8] Current baseline function table index (-1 = main/unknown)
    [<Js.IR.StructLayout.TaggedValue>] val mutable BridgeSymbolScriptStarted: int64 // [432:8] Bridge-private symbol/value slot
    [<Js.IR.StructLayout.TaggedValue>] val mutable BridgeSymbolCeUp: int64          // [440:8] Bridge-private symbol/value slot
    [<Js.IR.StructLayout.TaggedValue>] val mutable BridgeSymbolHostHandle: int64    // [448:8] Bridge-private symbol/value slot
    [<Js.IR.StructLayout.TaggedValue>] val mutable BridgeSymbolAttrStore: int64     // [456:8] Bridge-private symbol/value slot
    val mutable SymbolCtorAddr: int64            // [464:8] Active Symbol constructor
    [<Js.IR.StructLayout.TaggedValue>] val mutable SymbolProtoAddr: int64           // [472:8] Active Symbol.prototype
    [<Js.IR.StructLayout.TaggedValue>] val mutable SymbolIteratorValue: int64       // [480:8] Active Symbol.iterator value
    [<Js.IR.StructLayout.TaggedValue>] val mutable SymbolToPrimitiveValue: int64    // [488:8] Active Symbol.toPrimitive value
    [<Js.IR.StructLayout.TaggedValue>] val mutable SymbolToStringTagValue: int64    // [496:8] Active Symbol.toStringTag value
    [<Js.IR.StructLayout.TaggedValue>] val mutable SymbolHasInstanceValue: int64    // [504:8] Active Symbol.hasInstance value
    val mutable NameTableBase: int64             // [512:8] Native NameEntry table base
    val mutable NameTableCount: int64            // [520:8] Number of allocated name symbols
    val mutable NameTableCapacity: int64         // [528:8] Allocated NameEntry capacity
    val mutable NameMapBase: int64               // [536:8] Native name interning map base
    val mutable NameMapCapacity: int64           // [544:8] Native name interning map capacity
    val mutable CurrentNameSymbol: int64         // [552:8] Last named-property symbol operand
    val mutable ValidityCellLimit: int64          // [560:8] Byte size of the validity cell array (allocation limit)
    [<Js.IR.StructLayout.TaggedValue>] val mutable RegexLegacyInput: int64 // [568:8] subject of RegExp.$1…$9
    val mutable StackLimit: int64                 // [576:8] lowest RSP JS function entry may run at (0: no check)
    val mutable GcYoungSurvivorEnd: int64         // [584:8] end of age-1 survivors in active nursery
    val mutable Unused592: int64                  // [592:8] unused
    val mutable JsonParseNext: int64              // [600:8] next input offset from JSON parser helpers
    val mutable JsonParseSourceSlot: int64        // [608:8] native root slot for active JSON source string
    [<Js.IR.StructLayout.TaggedValue>] val mutable FetchResponseFactory: int64       // [616:8] bridge-private function value for fetch response construction
    [<Js.IR.StructLayout.TaggedValue>] val mutable FetchCompleteHandler: int64       // [624:8] bridge-private function value for fetch/XHR completion dispatch
    [<Js.IR.StructLayout.TaggedValue>] val mutable WsDispatchHandler: int64          // [632:8] bridge-private function value for WebSocket event dispatch
    [<Js.IR.StructLayout.TaggedValue>] val mutable RuntimeScratchRoot0: int64        // [640:8] transient JIT runtime root
    [<Js.IR.StructLayout.TaggedValue>] val mutable RuntimeScratchRoot1: int64        // [648:8] transient JIT runtime root
    [<Js.IR.StructLayout.TaggedValue>] val mutable RuntimeScratchRoot2: int64        // [656:8] transient JIT runtime root
    [<Js.IR.StructLayout.TaggedValue>] val mutable RuntimeScratchRoot3: int64        // [664:8] transient JIT runtime root
    val mutable PropertyLookupFound: int64        // [672:8] last property lookup found bit
    // Native shape transition side table. Shape descriptors can use their full
    // block for properties/overflow links, so transitions must live separately.
    val mutable ShapeTransitionBucketsBase: int64 // [680:8] int64 bucket heads (1-based entry indexes)
    val mutable ShapeTransitionBucketCapacity: int64 // [688:8] power-of-two bucket count
    val mutable ShapeTransitionEntriesBase: int64 // [696:8] dense ShapeTransitionEntry array
    val mutable ShapeTransitionEntryCapacity: int64 // [704:8] entry capacity
    val mutable ShapeTransitionCount: int64       // [712:8] used entry count
    [<Js.IR.StructLayout.TaggedValue>] val mutable TypedArraySetFn: int64            // [720:8] shared TypedArray.prototype.set function
    [<Js.IR.StructLayout.TaggedValue>] val mutable TypedArraySubarrayFn: int64       // [728:8] shared TypedArray.prototype.subarray function
    [<Js.IR.StructLayout.TaggedValue>] val mutable TypedArraySliceFn: int64          // [736:8] shared TypedArray.prototype.slice function
    // Hidden-shape tables for object-attached engine-private hidden slots.
    val mutable HiddenShapeTransitionBucketsBase: int64 // [744:8] hidden-shape transition bucket heads
    val mutable HiddenShapeTransitionCount: int64  // [752:8] used hidden-shape transition count
    val mutable HiddenShapeEntriesBase: int64      // [760:8] hidden shape entries, then transitions
    val mutable HiddenShapeEntryCapacity: int64    // [768:8] hidden shape entry capacity
    val mutable HiddenShapeCount: int64            // [776:8] used hidden shape count
    val mutable HiddenSlotICEntriesBase: int64     // [784:8] hidden-slot monomorphic IC entries
    val mutable HiddenSlotICEntryCapacity: int64   // [792:8] hidden-slot monomorphic IC capacity
    [<Js.IR.StructLayout.TaggedValue>] val mutable RuntimeScratchRoot4: int64         // [800:8] transient JIT runtime root
    [<Js.IR.StructLayout.TaggedValue>] val mutable RuntimeScratchRoot5: int64         // [808:8] transient JIT runtime root
    [<Js.IR.StructLayout.TaggedValue>] val mutable RuntimeScratchRoot6: int64         // [816:8] transient JIT runtime root
    [<Js.IR.StructLayout.TaggedValue>] val mutable DomNodeForHandleFunction: int64    // [824:8] bridge-private DOM handle wrapper
    [<Js.IR.StructLayout.TaggedValue>] val mutable DomHostHandleOfFunction: int64     // [832:8] bridge-private DOM host-handle getter
    [<Js.IR.StructLayout.TaggedValue>] val mutable DomScriptDidLoadHandler: int64     // [840:8] bridge-private script load callback
    [<Js.IR.StructLayout.TaggedValue>] val mutable TimerRunForFunction: int64         // [848:8] bridge-private event-loop runner
    [<Js.IR.StructLayout.TaggedValue>] val mutable WebRtcDispatchHandler: int64       // [856:8] bridge-private function value for WebRTC event dispatch
    // Engine-private overflow for accessor setters that do not fit in hidden slots.
    val mutable AccessorSetterOverflowBucketsBase: int64 // [864:8] int64 bucket heads
    val mutable AccessorSetterOverflowBucketCapacity: int64 // [872:8] power-of-two bucket count
    val mutable AccessorSetterOverflowEntriesBase: int64 // [880:8] dense entry array
    val mutable AccessorSetterOverflowEntryCapacity: int64 // [888:8] entry capacity
    val mutable AccessorSetterOverflowCount: int64 // [896:8] used entry count
    val mutable CurrentBaselineSite: int64 // [904:8] opt-in baseline statement-site marker
/// Field offset constants (for use in quotations without struct ops)
/// The nursery reserve: the allocation limit `AllocEnd` is this many bytes below
/// the real end of the active semispace (never above it).
///
/// Most allocation sites check "is the allocation pointer below the limit?" and
/// then allocate a small object without comparing its size with anything; some
/// (the hand-written bump allocations in runtime builtins) do not check at all
/// and rely on the next checked one. With a reserve larger than any such object,
/// none of them can write past the end of the semispace: the pointer is below the
/// limit when they start, and the collector guarantees the same after every
/// collection (it stops the process when less than the reserve is free: the heap
/// is exhausted). Allocations whose size is not bounded by the reserve - arrays,
/// strings, argument lists - compare their size with the limit and, after
/// collecting, with the real end.
let nurseryReserveBytes (spaceSize: int64) : int64 =
    if spaceSize >= 8L * 65536L then 65536L else spaceSize / 8L

/// The allocation limit of a semispace `[spaceBase, spaceBase + spaceSize)`.
let nurseryAllocLimit (spaceBase: nativeint) (spaceSize: int64) : nativeint =
    nativeint (int64 spaceBase + spaceSize - nurseryReserveBytes spaceSize)

/// Fixed native descriptor, pushed below an active B4 frame only at a safepoint:
/// [previous link; Kind; frame pointer; exclusive eval end (including consumed operands)].
/// The frame pointer names the owning activation, not the current collector frame.
module BaselineFrame =
    [<Literal>]
    let Kind = -3L
    [<Literal>]
    let FramePointerOffset = 16L
    [<Literal>]
    let EvalEndOffset = 24L
    [<Literal>]
    let EnvDisp = -40
    [<Literal>]
    let EvalBaseDisp = -48
    [<Literal>]
    let LocalTableDisp = -56
    [<Literal>]
    let LocalCountDisp = -64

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
    let MicrotaskQueueHead = Js.IR.RuntimeContextLayout.MicrotaskQueueHead
    let MicrotaskQueueTail = Js.IR.RuntimeContextLayout.MicrotaskQueueTail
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
    // Proxy dispatch
    let ProxyTarget = 304L
    let ProxyPropKey = 312L
    let ProxyReceiver = 320L
    // Unicode Character Database (pinned pointer to ucd.dat bytes)
    let UcdBaseAddr = 328L
    // Retired compatibility slot. Number formatting is JIT-owned; reuse it for
    // the cached RangeError object without shifting the RuntimeContext layout.
    let NumToStrFuncPtr = 336L
    let RangeErrorValue = NumToStrFuncPtr
    // UCD trie table offsets (relative to UcdBaseAddr)
    let UcdCoreOff = 344L   // CORE table offset (GeneralCategory in low 5 bits)
    let UcdBprpOff = 352L   // BPRP table offset (binary property flags, 16 bits)
    // Native GC root table (64-bit tagged values)
    let NativeRootTableBase = 360L
    let NativeRootCount = 368L
    let CardSummaryBase = 376L
    let YoungLimit = 384L
    // Exact GC root spill buffer for current safepoint
    let GcRootSpillBase = 392L
    let GcRootSpillCount = 400L
    // Regex VM scratch buffer (native, not GC-managed)
    let RegexScratchBase = 408L
    let RegexScratchSize = 416L
    let CurrentBaselineFtIdx = 424L
    // Bridge/engine-private symbol values used by JS bridge code.
    let BridgeSymbolScriptStarted = 432L
    let BridgeSymbolCeUp = 440L
    let BridgeSymbolHostHandle = 448L
    let BridgeSymbolAttrStore = 456L
    let SymbolCtorAddr = 464L
    let SymbolProtoAddr = 472L
    let SymbolIteratorValue = 480L
    let SymbolToPrimitiveValue = 488L
    let SymbolToStringTagValue = 496L
    let SymbolHasInstanceValue = 504L
    let NameTableBase = 512L
    let NameTableCount = 520L
    let NameTableCapacity = 528L
    let NameMapBase = 536L
    let NameMapCapacity = 544L
    let CurrentNameSymbol = 552L
    let ValidityCellLimit = 560L
    let RegexLegacyInput = 568L
    /// The baseline prologue throws RangeError below it (StackGuard, Compile.runWithHeapNamedCore).
    let StackLimit = 576L
    let GcYoungSurvivorEnd = Js.IR.RuntimeContextLayout.GcYoungSurvivorEnd
    let JsonParseNext = 600L
    let JsonParseSourceSlot = 608L
    let FetchResponseFactory = 616L
    let FetchCompleteHandler = 624L
    let WsDispatchHandler = 632L
    let RuntimeScratchRoot0 = 640L
    let RuntimeScratchRoot1 = 648L
    let RuntimeScratchRoot2 = 656L
    let RuntimeScratchRoot3 = 664L
    let PropertyLookupFound = 672L
    let ShapeTransitionBucketsBase = Js.IR.RuntimeContextLayout.ShapeTransitionBucketsBase
    let ShapeTransitionBucketCapacity = Js.IR.RuntimeContextLayout.ShapeTransitionBucketCapacity
    let ShapeTransitionEntriesBase = Js.IR.RuntimeContextLayout.ShapeTransitionEntriesBase
    let ShapeTransitionEntryCapacity = Js.IR.RuntimeContextLayout.ShapeTransitionEntryCapacity
    let ShapeTransitionCount = Js.IR.RuntimeContextLayout.ShapeTransitionCount
    let TypedArraySetFn = Js.IR.RuntimeContextLayout.TypedArraySetFn
    let TypedArraySubarrayFn = Js.IR.RuntimeContextLayout.TypedArraySubarrayFn
    let TypedArraySliceFn = Js.IR.RuntimeContextLayout.TypedArraySliceFn
    let HiddenShapeTransitionBucketsBase = Js.IR.RuntimeContextLayout.HiddenShapeTransitionBucketsBase
    let HiddenShapeTransitionCount = Js.IR.RuntimeContextLayout.HiddenShapeTransitionCount
    let HiddenShapeEntriesBase = Js.IR.RuntimeContextLayout.HiddenShapeEntriesBase
    let HiddenShapeEntryCapacity = Js.IR.RuntimeContextLayout.HiddenShapeEntryCapacity
    let HiddenShapeCount = Js.IR.RuntimeContextLayout.HiddenShapeCount
    let HiddenSlotICEntriesBase = Js.IR.RuntimeContextLayout.HiddenSlotICEntriesBase
    let HiddenSlotICEntryCapacity = Js.IR.RuntimeContextLayout.HiddenSlotICEntryCapacity
    let RuntimeScratchRoot4 = Js.IR.RuntimeContextLayout.RuntimeScratchRoot4
    let RuntimeScratchRoot5 = Js.IR.RuntimeContextLayout.RuntimeScratchRoot5
    let RuntimeScratchRoot6 = Js.IR.RuntimeContextLayout.RuntimeScratchRoot6
    let DomNodeForHandleFunction = Js.IR.RuntimeContextLayout.DomNodeForHandleFunction
    let DomHostHandleOfFunction = Js.IR.RuntimeContextLayout.DomHostHandleOfFunction
    let DomScriptDidLoadHandler = Js.IR.RuntimeContextLayout.DomScriptDidLoadHandler
    let TimerRunForFunction = Js.IR.RuntimeContextLayout.TimerRunForFunction
    let WebRtcDispatchHandler = Js.IR.RuntimeContextLayout.WebRtcDispatchHandler
    let AccessorSetterOverflowBucketsBase = Js.IR.RuntimeContextLayout.AccessorSetterOverflowBucketsBase
    let AccessorSetterOverflowBucketCapacity = Js.IR.RuntimeContextLayout.AccessorSetterOverflowBucketCapacity
    let AccessorSetterOverflowEntriesBase = Js.IR.RuntimeContextLayout.AccessorSetterOverflowEntriesBase
    let AccessorSetterOverflowEntryCapacity = Js.IR.RuntimeContextLayout.AccessorSetterOverflowEntryCapacity
    let AccessorSetterOverflowCount = Js.IR.RuntimeContextLayout.AccessorSetterOverflowCount
    let CurrentBaselineSite = Js.IR.RuntimeContextLayout.CurrentBaselineSite
    let RuntimeContextHeapSlotsBase = Js.IR.RuntimeContextLayout.RuntimeContextHeapSlotsBase
    let RuntimeContextHeapSlotCount = Js.IR.RuntimeContextLayout.RuntimeContextHeapSlotCount
/// Catch frame layout offsets (stack-allocated)
module CatchFrameOffsets =
    let PreviousHandler = 0L   // Previous handler frame or 0
    let HandlerAddress = 8L    // Address of catch block
    let SavedRBP = 16L         // RBP to restore on catch
    let FrameSize = 24L        // Total size of catch frame

// ============================================================================
// Global Pinned Context Buffer
// Single RuntimeContext buffer shared by JIT code and host runtime services.
// ============================================================================

/// Size of RuntimeContext struct in bytes
/// This must match the actual struct layout.
[<Literal>]
let ContextSize = Js.IR.RuntimeContextLayout.ContextSize

[<Literal>]
let NativeSideTableBucketSize = 8

[<Literal>]
let NativeSideTableEntrySize = 40

[<Literal>]
let NativeAccessorSetterOverflowBucketCapacity = 1 <<< 18

[<Literal>]
let NativeAccessorSetterOverflowEntryCapacity = 1 <<< 20

[<Literal>]
let NativeAccessorSetterOverflowBucketSize = NativeSideTableBucketSize

[<Literal>]
let NativeAccessorSetterOverflowEntrySize = NativeSideTableEntrySize

[<Literal>]
let NativeShapeTransitionBucketCapacity = 1 <<< 20

[<Literal>]
let NativeShapeTransitionEntryCapacity = 1 <<< 22

[<Literal>]
let NativeShapeTransitionBucketSize = 8

[<Literal>]
let NativeShapeTransitionEntrySize = 32

// A bounded direct-mapped cache of (shape index + 1, absent descriptor hash).
// It follows the transition buckets in the same native allocation: both are
// scoped to the currently installed shape table. The cache is not a root or
// part of a serialized transition table; restoring a world starts it cold.
let DescriptorMissCacheOffset = int64 NativeShapeTransitionBucketCapacity * int64 NativeShapeTransitionBucketSize
let DescriptorMissCacheCapacity = 4096L
let DescriptorMissCacheEntrySize = 16L
// Global megamorphic own-data property cache (zero heap ptrs -> zero GC roots; cold on reset/restore).
let MegaPropCacheOffset = DescriptorMissCacheOffset + DescriptorMissCacheCapacity * DescriptorMissCacheEntrySize
let MegaPropCacheCapacity = Js.IR.RuntimeContextLayout.MegaPropCacheCapacity
let MegaPropCacheEntrySize = Js.IR.RuntimeContextLayout.MegaPropCacheEntrySize
// Lazy per-shape open-addressing property hash side-table (for propCount > 8).
// Appended to the transition-bucket mapping so resets/snapshots start clean automatically.
let ShapePropDirOffset = MegaPropCacheOffset + MegaPropCacheCapacity * MegaPropCacheEntrySize
let ShapePropDirCapacity = 1048576L
let ShapePropDirBytes = ShapePropDirCapacity * 4L
let ShapePropPoolMetaOffset = ShapePropDirOffset + ShapePropDirBytes
let ShapePropPoolOffset = ShapePropPoolMetaOffset + 16L
let ShapePropPoolBytes = 32L * 1024L * 1024L

[<Literal>]
let NativeHiddenShapeTransitionBucketCapacity = HiddenShapeLayout.TransitionBucketCapacity

[<Literal>]
let NativeHiddenShapeEntryCapacity = HiddenShapeLayout.EntryCapacity

[<Literal>]
let NativeHiddenShapeTransitionEntryCapacity = HiddenShapeLayout.TransitionEntryCapacity

[<Literal>]
let NativeHiddenShapeTransitionBucketSize = 8

[<Literal>]
let NativeHiddenShapeEntrySize = 32

[<Literal>]
let NativeHiddenShapeTransitionEntrySize = 40

[<Literal>]
let NativeHiddenSlotICEntryCapacity = HiddenSlotICLayout.EntryCapacity

[<Literal>]
let NativeHiddenSlotICEntrySize = 24

module private NativeVirtualMemory =
    [<Literal>]
    let private PROT_READ = 0x1
    [<Literal>]
    let private PROT_WRITE = 0x2
    [<Literal>]
    let private MAP_PRIVATE = 0x02
    let private MAP_ANONYMOUS = Js.Asm.Memory.Unix.MAP_ANON_FLAG
    let private MAP_NORESERVE = Js.Asm.Memory.Unix.MAP_NORESERVE_FLAG

    [<DllImport("libc", SetLastError = true)>]
    extern nativeint private mmap(nativeint addr, UIntPtr length, int prot, int flags, int fd, nativeint offset)

    [<DllImport("libc", EntryPoint = "memset")>]
    extern nativeint private memset(nativeint dest, int value, UIntPtr length)

    let private fallbackAlloc (bytes: int64) =
        let ptr = Marshal.AllocHGlobal(nativeint bytes)
        memset(ptr, 0, UIntPtr(uint64 bytes)) |> ignore
        ptr

    let allocateZeroed (bytes: int64) =
        try
            let ptr =
                mmap(
                    0n,
                    UIntPtr(uint64 bytes),
                    PROT_READ ||| PROT_WRITE,
                    MAP_PRIVATE ||| MAP_ANONYMOUS ||| MAP_NORESERVE,
                    -1,
                    0n)
            if ptr = 0n || ptr = nativeint -1 then fallbackAlloc bytes else ptr
        with _ ->
            fallbackAlloc bytes

    let clear (ptr: nativeint) (bytes: int64) =
        memset(ptr, 0, UIntPtr(uint64 bytes)) |> ignore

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

let mutable private nativeAccessorSetterOverflowBuckets = 0n
let mutable private nativeAccessorSetterOverflowEntries = 0n
let mutable private nativeShapeTransitionBuckets = 0n
let mutable private nativeShapeTransitionEntries = 0n
let mutable private nativeHiddenShapeTransitionBuckets = 0n
let mutable private nativeHiddenShapeEntries = 0n
let mutable private nativeHiddenSlotICEntries = 0n

let mutable private nativeSideTablesDirty = false
let mutable private nativeHiddenShapeDirty = false
let mutable private nativeShapeTransDirty = false

let markNativeSideTablesDirty () =
    nativeSideTablesDirty <- true
    nativeHiddenShapeDirty <- true
    nativeShapeTransDirty <- true

let initNativeSideTables () =
    if nativeAccessorSetterOverflowBuckets = 0n then
        nativeAccessorSetterOverflowBuckets <-
            NativeVirtualMemory.allocateZeroed
                (int64 NativeAccessorSetterOverflowBucketCapacity * int64 NativeAccessorSetterOverflowBucketSize)
    elif nativeSideTablesDirty then
        NativeVirtualMemory.clear
            nativeAccessorSetterOverflowBuckets
            (int64 NativeAccessorSetterOverflowBucketCapacity * int64 NativeAccessorSetterOverflowBucketSize)
        nativeSideTablesDirty <- false

    if nativeAccessorSetterOverflowEntries = 0n then
        nativeAccessorSetterOverflowEntries <-
            NativeVirtualMemory.allocateZeroed
                (int64 NativeAccessorSetterOverflowEntryCapacity * int64 NativeAccessorSetterOverflowEntrySize)

    Marshal.WriteInt64(contextPtr + nativeint (int ContextOffsets.AccessorSetterOverflowBucketsBase), int64 nativeAccessorSetterOverflowBuckets)
    Marshal.WriteInt64(contextPtr + nativeint (int ContextOffsets.AccessorSetterOverflowBucketCapacity), int64 NativeAccessorSetterOverflowBucketCapacity)
    Marshal.WriteInt64(contextPtr + nativeint (int ContextOffsets.AccessorSetterOverflowEntriesBase), int64 nativeAccessorSetterOverflowEntries)
    Marshal.WriteInt64(contextPtr + nativeint (int ContextOffsets.AccessorSetterOverflowEntryCapacity), int64 NativeAccessorSetterOverflowEntryCapacity)
    Marshal.WriteInt64(contextPtr + nativeint (int ContextOffsets.AccessorSetterOverflowCount), 0L)

let initNativeHiddenShapeTable () =
    if nativeHiddenShapeTransitionBuckets = 0n then
        nativeHiddenShapeTransitionBuckets <-
            NativeVirtualMemory.allocateZeroed
                (int64 NativeHiddenShapeTransitionBucketCapacity * int64 NativeHiddenShapeTransitionBucketSize)
    elif nativeHiddenShapeDirty then
        NativeVirtualMemory.clear
            nativeHiddenShapeTransitionBuckets
            (int64 NativeHiddenShapeTransitionBucketCapacity * int64 NativeHiddenShapeTransitionBucketSize)

    if nativeHiddenShapeEntries = 0n then
        let shapeBytes = int64 NativeHiddenShapeEntryCapacity * int64 NativeHiddenShapeEntrySize
        let transitionBytes =
            int64 NativeHiddenShapeTransitionEntryCapacity * int64 NativeHiddenShapeTransitionEntrySize
        nativeHiddenShapeEntries <-
            NativeVirtualMemory.allocateZeroed
                (shapeBytes + transitionBytes)

    if nativeHiddenSlotICEntries = 0n then
        nativeHiddenSlotICEntries <-
            NativeVirtualMemory.allocateZeroed
                (int64 NativeHiddenSlotICEntryCapacity * int64 NativeHiddenSlotICEntrySize)
    elif nativeHiddenShapeDirty then
        NativeVirtualMemory.clear
            nativeHiddenSlotICEntries
            (int64 NativeHiddenSlotICEntryCapacity * int64 NativeHiddenSlotICEntrySize)
        nativeHiddenShapeDirty <- false

    let mutable emptyShape = Unchecked.defaultof<HiddenShapeEntry>
    emptyShape.ParentShapeId <- 0L
    emptyShape.SlotId <- 0L
    emptyShape.DenseIndex <- -1L
    emptyShape.SlotCount <- 0L
    Marshal.StructureToPtr(emptyShape, nativeHiddenShapeEntries, false)

    Marshal.WriteInt64(contextPtr + nativeint (int ContextOffsets.HiddenShapeTransitionBucketsBase), int64 nativeHiddenShapeTransitionBuckets)
    Marshal.WriteInt64(contextPtr + nativeint (int ContextOffsets.HiddenShapeTransitionCount), 0L)
    Marshal.WriteInt64(contextPtr + nativeint (int ContextOffsets.HiddenShapeEntriesBase), int64 nativeHiddenShapeEntries)
    Marshal.WriteInt64(contextPtr + nativeint (int ContextOffsets.HiddenShapeEntryCapacity), int64 NativeHiddenShapeEntryCapacity)
    Marshal.WriteInt64(contextPtr + nativeint (int ContextOffsets.HiddenShapeCount), 1L)
    Marshal.WriteInt64(contextPtr + nativeint (int ContextOffsets.HiddenSlotICEntriesBase), int64 nativeHiddenSlotICEntries)
    Marshal.WriteInt64(contextPtr + nativeint (int ContextOffsets.HiddenSlotICEntryCapacity), int64 NativeHiddenSlotICEntryCapacity)

let initNativeShapeTransitionTable () =
    let bucketRegionBytes = ShapePropPoolOffset + ShapePropPoolBytes
    if nativeShapeTransitionBuckets = 0n then
        nativeShapeTransitionBuckets <- NativeVirtualMemory.allocateZeroed bucketRegionBytes
    elif nativeShapeTransDirty then
        NativeVirtualMemory.clear nativeShapeTransitionBuckets ShapePropDirOffset
        let maxIdx = Marshal.ReadInt64(nativeShapeTransitionBuckets + nativeint (ShapePropPoolMetaOffset + 8L))
        if maxIdx > 0L then
            let clearDirBytes = min ShapePropDirBytes (maxIdx * 4L)
            NativeVirtualMemory.clear (nativeShapeTransitionBuckets + nativeint ShapePropDirOffset) clearDirBytes
        Marshal.WriteInt64(nativeShapeTransitionBuckets + nativeint ShapePropPoolMetaOffset, 0L)
        Marshal.WriteInt64(nativeShapeTransitionBuckets + nativeint (ShapePropPoolMetaOffset + 8L), 0L)
        nativeShapeTransDirty <- false

    if nativeShapeTransitionEntries = 0n then
        nativeShapeTransitionEntries <-
            NativeVirtualMemory.allocateZeroed
                (int64 NativeShapeTransitionEntryCapacity * int64 NativeShapeTransitionEntrySize)

    Marshal.WriteInt64(contextPtr + nativeint (int ContextOffsets.ShapeTransitionBucketsBase), int64 nativeShapeTransitionBuckets)
    Marshal.WriteInt64(contextPtr + nativeint (int ContextOffsets.ShapeTransitionBucketCapacity), int64 NativeShapeTransitionBucketCapacity)
    Marshal.WriteInt64(contextPtr + nativeint (int ContextOffsets.ShapeTransitionEntriesBase), int64 nativeShapeTransitionEntries)
    Marshal.WriteInt64(contextPtr + nativeint (int ContextOffsets.ShapeTransitionEntryCapacity), int64 NativeShapeTransitionEntryCapacity)
    Marshal.WriteInt64(contextPtr + nativeint (int ContextOffsets.ShapeTransitionCount), 0L)

let clearShapePropHashRange (startIndex: int64) (endIndexExclusive: int64) =
    if nativeShapeTransitionBuckets <> 0n then
        let s = max 0L startIndex
        let e = min ShapePropDirCapacity endIndexExclusive
        if e > s then
            NativeVirtualMemory.clear
                (nativeShapeTransitionBuckets + nativeint (ShapePropDirOffset + s * 4L))
                ((e - s) * 4L)
            NativeVirtualMemory.clear
                (nativeShapeTransitionBuckets + nativeint MegaPropCacheOffset)
                (MegaPropCacheCapacity * MegaPropCacheEntrySize)
        if s = 0L then
            Marshal.WriteInt64(nativeShapeTransitionBuckets + nativeint ShapePropPoolMetaOffset, 0L)
            Marshal.WriteInt64(nativeShapeTransitionBuckets + nativeint (ShapePropPoolMetaOffset + 8L), 0L)

/// One process-wide native table as part of a runtime image: the used entries and
/// the non-empty bucket heads as (bucket index, head) pairs.
type NativeTableImage =
    { Count: int64
      Entries: byte[]
      BucketHeads: int64[] }

/// The native tables heap objects refer to by index: hidden shapes (an object's
/// hidden storage holds a hidden-shape id), hidden-shape transitions, shape
/// transitions and the accessor-setter overflow. They live outside the JS
/// heap, so a runtime image that restores heap bytes must restore them with it: a
/// cloned world whose tables start empty reads no hidden slot of any image object
/// (ids at or above the count are "unknown"), and once the page has created as many
/// hidden shapes of its own, those objects answer with the page's layouts.
let private nativeSideTables () =
    [| int ContextOffsets.HiddenShapeCount, nativeHiddenShapeEntries, NativeHiddenShapeEntrySize, 0n, 0
       int ContextOffsets.HiddenShapeTransitionCount,
       nativeHiddenShapeEntries + nativeint (int64 NativeHiddenShapeEntryCapacity * int64 NativeHiddenShapeEntrySize),
       NativeHiddenShapeTransitionEntrySize, nativeHiddenShapeTransitionBuckets, NativeHiddenShapeTransitionBucketCapacity
       int ContextOffsets.ShapeTransitionCount, nativeShapeTransitionEntries, NativeShapeTransitionEntrySize,
       nativeShapeTransitionBuckets, NativeShapeTransitionBucketCapacity
       int ContextOffsets.AccessorSetterOverflowCount, nativeAccessorSetterOverflowEntries, NativeAccessorSetterOverflowEntrySize,
       nativeAccessorSetterOverflowBuckets, NativeAccessorSetterOverflowBucketCapacity |]

let captureNativeSideTables () : NativeTableImage[] =
    nativeSideTables ()
    |> Array.map (fun (countOffset, entries, entrySize, buckets, bucketCapacity) ->
        let count = Marshal.ReadInt64(contextPtr + nativeint countOffset)
        let bytes = Array.zeroCreate<byte> (int (count * int64 entrySize))
        if bytes.Length > 0 then Marshal.Copy(entries, bytes, 0, bytes.Length)
        let heads = System.Collections.Generic.List<int64>()
        // An empty table has no bucket heads (the hidden-shape table's count starts at
        // 1 for the empty shape and has no buckets at all).
        if count > 0L && buckets <> 0n then
            for bucket in 0 .. bucketCapacity - 1 do
                let head = Marshal.ReadInt64(buckets + nativeint (bucket * 8))
                if head <> 0L then
                    heads.Add(int64 bucket)
                    heads.Add head
        { Count = count; Entries = bytes; BucketHeads = heads.ToArray() })

/// Restore what `captureNativeSideTables` saved. Call after the init functions,
/// which empty the buckets and reset the counts.
let restoreNativeSideTables (tables: NativeTableImage[]) =
    let layout = nativeSideTables ()
    if tables.Length <> layout.Length then
        failwithf "runtime image has %d native tables, this build has %d" tables.Length layout.Length
    for i in 0 .. layout.Length - 1 do
        let (countOffset, entries, _, buckets, bucketCapacity) = layout.[i]
        let table = tables.[i]
        if table.Entries.Length > 0 then Marshal.Copy(table.Entries, 0, entries, table.Entries.Length)
        let mutable h = 0
        while h + 1 < table.BucketHeads.Length do
            let bucket = table.BucketHeads.[h]
            if bucket < 0L || bucket >= int64 bucketCapacity then failwithf "runtime image: bucket %d out of range in native table %d" bucket i
            Marshal.WriteInt64(buckets + nativeint (bucket * 8L), table.BucketHeads.[h + 1])
            h <- h + 2
        Marshal.WriteInt64(contextPtr + nativeint countOffset, table.Count)
    markNativeSideTablesDirty ()

// Validity cell array for proto IC caching (growable)
// Cell 0 (byte offset 0) is always 0 (sentinel for "no cell")
// Real cells start at byte offset 4
let mutable private validityCellCapacity = 16384  // 16K cells
let mutable private validityCellSize = validityCellCapacity * 4
let mutable validityCellPtr =
    let p = Marshal.AllocHGlobal(validityCellSize)
    for i in 0..validityCellSize-1 do Marshal.WriteByte(p + nativeint i, 0uy)
    p

/// Get validity cell capacity/size (for per-tab save)
let getValidityCellCapacity () = validityCellCapacity
let getValidityCellSize () = validityCellSize

/// Set validity cell state (for per-tab restore)
let setValidityCellState (ptr: nativeint) (cap: int) (sz: int) =
    validityCellPtr <- ptr
    validityCellCapacity <- cap
    validityCellSize <- sz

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
        Marshal.WriteInt64(contextPtr + nativeint (int ContextOffsets.ValidityCellLimit), int64 validityCellSize)

// Console output buffer (1MB native buffer for JIT to write into)
let private consoleOutputSize = 1024 * 1024
let consoleOutputPtr =
    let p = Marshal.AllocHGlobal(consoleOutputSize)
    for i in 0..consoleOutputSize-1 do Marshal.WriteByte(p + nativeint i, 0uy)
    p

// Regex scratch buffer (8 MB native buffer for regex VM backtracking/capture state)
let private regexScratchSize = 8 * 1024 * 1024
let regexScratchPtr =
    let p = Marshal.AllocHGlobal(regexScratchSize)
    for i in 0..regexScratchSize-1 do Marshal.WriteByte(p + nativeint i, 0uy)
    p

/// Initialize console output buffer fields in context
let initConsoleOutput () =
    Marshal.WriteInt64(contextPtr + nativeint (int ContextOffsets.ConsoleOutputBase), int64 consoleOutputPtr)
    Marshal.WriteInt64(contextPtr + nativeint (int ContextOffsets.ConsoleOutputPos), 0L)

/// Initialize regex scratch buffer fields in context
let initRegexScratch () =
    Marshal.WriteInt64(contextPtr + nativeint (int ContextOffsets.RegexScratchBase), int64 regexScratchPtr)
    Marshal.WriteInt64(contextPtr + nativeint (int ContextOffsets.RegexScratchSize), int64 regexScratchSize)

/// Process-local host delivery; command-line callers retain stdout by default.
let mutable consoleOutputSink: string -> unit = fun output ->
    System.Console.Out.Write(output)
    System.Console.Out.Flush()

/// Flush console output buffer: returns output string and resets position
let flushConsoleOutput () : string option =
    let pos = Marshal.ReadInt64(contextPtr + nativeint (int ContextOffsets.ConsoleOutputPos))
    if pos > 0L then
        let len = int pos
        let bytes = Array.zeroCreate<byte> len
        Marshal.Copy(consoleOutputPtr, bytes, 0, len)
        let output = System.Text.Encoding.UTF8.GetString(bytes, 0, len)
        Marshal.WriteInt64(contextPtr + nativeint (int ContextOffsets.ConsoleOutputPos), 0L)
        Some output
    else
        None

let readCtx (offset: int) : nativeint = Marshal.ReadIntPtr(contextPtr + nativeint offset)
let writeCtx (offset: int) (value: nativeint) = Marshal.WriteIntPtr(contextPtr + nativeint offset, value)
let readCtx64 (offset: int) : int64 = Marshal.ReadInt64(contextPtr + nativeint offset)
let writeCtx64 (offset: int) (value: int64) = Marshal.WriteInt64(contextPtr + nativeint offset, value)
let readCtx32 (offset: int) : int32 = Marshal.ReadInt32(contextPtr + nativeint offset)
let writeCtx32 (offset: int) (value: int32) = Marshal.WriteInt32(contextPtr + nativeint offset, value)

// ============================================================================
// Inline Cache Data Structures
// ============================================================================

/// Monomorphic IC data layout struct (16 bytes).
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

/// Per-name IC slot: the normal PolyICData payload plus stable metadata used
/// by BaselineV4 named access words.
[<Struct; StructLayout(LayoutKind.Sequential)>]
type NamedICData =
    val mutable Payload: PolyICData
    [<Js.IR.StructLayout.TaggedValue>] val mutable NameStr: int32
    val mutable NameMagic: int32
    val mutable PropHash: int64

module ICGuardSentinel =
    [<Literal>]
    let StringPrimitivePrototype = 0x53545201L
    [<Literal>]
    let ArrayPrototype = 0x41525201L
    [<Literal>]
    let ArraySize = 0x41535A01L
    [<Literal>]
    let OwnDynMapEntry = 0x444D5901L
    [<Literal>]
    let ComputedOwnShape = 0x434F5301L
    [<Literal>]
    let FunctionPrototype = 0x46504E01L
    /// ProtoValidity of a named-read entry for an own accessor in a shape slot: the entry's
    /// ByteOffset names the slot, which holds the getter (read live at each hit). Own-data
    /// readers (ProtoValidity 0) and write ICs never take it for data.
    [<Literal>]
    let OwnAccessor = 0x4F574101L
    [<Literal>]
    let WriteTransitionFlag = 0x40000000L
    [<Literal>]
    let WriteTransitionCellMask = 0x3FFFFFFFL
    [<Literal>]
    let InheritedEntryFlag = 0x80000000L
    [<Literal>]
    let InheritedAccessorFlag = 0x40000000L
    [<Literal>]
    let InheritedCellMask = 0x3FFFFFFFL

/// IC state constants
module ICState =
    let Uninitialized = 0
    let Monomorphic = 1
    let Polymorphic = 2
    let Megamorphic = 3

/// Native IC arena stride.  Each slot stores the 72-byte PolyICData payload
/// followed by B4 property metadata used by threaded IC words.
[<Literal>]
let ICDataSlotSize = 88

[<Literal>]
let ICDataNameStrOffset = 72

[<Literal>]
let ICDataNameMagicOffset = 76

[<Literal>]
let ICDataPropHashOffset = 80
