/// Typed pointer system for QuoteLang
/// Provides type-safe pointer operations that compile to efficient loads/stores
module Js.QuoteLang.TypedPtr

open System.Runtime.InteropServices

// ============================================================================
// Core Types
// ============================================================================

/// Typed pointer - 'T is phantom (tracks type at compile time, erased at runtime)
[<Struct>]
type Ptr<'T> = Ptr of int64

/// Typed array slice - pointer + length
[<Struct>]
type Arr<'T> = Arr of base':int64 * len:int64

// ============================================================================
// Functions (markers for QuoteLang)
// ============================================================================

/// Dereference pointer (load)
let inline deref (Ptr p: Ptr<'T>) : 'T = Unchecked.defaultof<'T>

/// Store through pointer
let inline store (Ptr p: Ptr<'T>) (v: 'T) : unit = ()

/// Modify through pointer (load, apply f, store)
let inline modify (Ptr p: Ptr<'T>) (f: 'T -> 'T) : unit = ()

/// Array element pointer
let inline elemPtr (Arr(b,_): Arr<'T>) (i: int64) : Ptr<'T> = Ptr 0L

/// Tail array immediately following a struct header. The compiler derives the
/// base from the header struct layout; callers never spell byte offsets.
let inline tailArr<'Header, 'Elem when 'Header : struct and 'Elem : struct>
    (_hdr: Ptr<'Header>)
    (_len: int64)
    : Arr<'Elem> =
    Arr(0L, 0L)

/// Pointer to an element in a struct tail array.
let inline tailPtr<'Header, 'Elem when 'Header : struct and 'Elem : struct>
    (_hdr: Ptr<'Header>)
    (_index: int64)
    : Ptr<'Elem> =
    Ptr 0L

/// Pointer to a typed struct immediately after a struct header plus a typed
/// tail array. The compiler derives both struct sizes; callers provide counts,
/// not byte offsets.
let inline tailAfterArrPtr<'Header, 'Elem, 'Tail
    when 'Header : struct
    and 'Elem : struct
    and 'Tail : struct>
    (_hdr: Ptr<'Header>)
    (_count: int64)
    : Ptr<'Tail> =
    Ptr 0L

/// Field pointer (usage: p |> fieldPtr (fun x -> x.Field))
let inline fieldPtr (f: 'T -> 'F) (Ptr p: Ptr<'T>) : Ptr<'F> = Ptr 0L

/// Raw byte offset helper. New QuoteLang code should use fieldPtr, elemPtr,
/// and typed arrays; the compiler rejects this outside raw memory mode.
let inline ptrAdd (offset: int64) (Ptr p: Ptr<'T>) : Ptr<'T> = Ptr 0L

/// Array base pointer
let inline basePtr (Arr(b,_): Arr<'T>) : Ptr<'T> = Ptr b

/// Array length
let inline arrLen (Arr(_,len): Arr<'T>) : int64 = len

// ============================================================================
// Constructors
// ============================================================================

/// Create typed pointer from raw address
let inline ptr<'T> (addr: int64) : Ptr<'T> = Ptr addr

/// Convert a compressed heap value to a typed heap pointer. The compiler owns
/// the heap-base calculation so runtime code does not do address arithmetic.
let inline heapPtr<'T when 'T : struct> (_bits: int64) : Ptr<'T> = Ptr 0L

/// Create typed array from base + length
let inline arr<'T> (base': int64) (len: int64) : Arr<'T> = Arr(base', len)

/// Raw address escape hatch. New QuoteLang code should keep values in
/// Ptr<'T>/Arr<'T>; the compiler rejects this outside raw memory mode.
let inline raw (Ptr p: Ptr<'a>) : int64 = p

/// Cast pointer to different type (unsafe but sometimes needed)
let inline cast<'T, 'U> (p: Ptr<'T>) : Ptr<'U> =
    let (Ptr addr) = p
    Ptr addr

// ============================================================================
// Operators
// ============================================================================

/// p .*-> (fun x -> x.Field) - field pointer
let inline ( .*-> ) (p: Ptr<'T>) (f: 'T -> 'F) : Ptr<'F> = fieldPtr f p

/// arr .@. i - element pointer
let inline ( .@. ) (a: Arr<'T>) (i: int64) : Ptr<'T> = elemPtr a i

/// Raw byte offset helper. Prefer Arr<'T> .@. i or field pointers.
let inline ( .+. ) (p: Ptr<'T>) (offset: int64) : Ptr<'T> = ptrAdd offset p

/// p *<- v - store through pointer
let inline ( *<- ) (p: Ptr<'T>) (v: 'T) : unit = store p v

/// p .! - dereference (postfix-ish, use as: p.!)
/// Note: F# doesn't have true postfix, so use |> deref or p.! via extension
type Ptr<'T> with
    member inline p.raw : int64 = raw p
    member inline p.byteOffset(offset: int64) : Ptr<'T> = ptrAdd offset p
    member inline p.cast<'U>() : Ptr<'U> = cast<'T, 'U> p
    member inline p.field(f: 'T -> 'F) : Ptr<'F> = fieldPtr f p
    member inline p.load() : 'T = deref p
    member inline p.store(v: 'T) : unit = store p v
    member inline p.asArr(len: int64) : Arr<'T> = arr (raw p) len
    member inline p.i : 'T = deref p  // p.i to dereference ("indirect")

type Arr<'T> with
    member inline a.baseAddr : int64 = raw (basePtr a)
    member inline a.length : int64 = arrLen a
    member inline a.itemPtr(i: int64) : Ptr<'T> = elemPtr a i
    member inline a.load(i: int64) : 'T = elemPtr a i |> deref
    member inline a.store(i: int64, v: 'T) : unit = elemPtr a i |> fun p -> store p v

// ============================================================================
// JS Heap Structure Definitions
// ============================================================================

/// JS Array header: [packed:4 = tag:8|magic:8|length:16][companion-or-capacity:4].
/// A small array with named properties retains its private companion at +4; the
/// companion object's otherwise unused alignment word at +20 records the raw
/// reserved element capacity (0 means use the visible length).
[<Struct; StructLayout(LayoutKind.Sequential, Pack=4)>]
type JsArrayHeader =
    val mutable Packed: uint32      // [tag:8|magic:8|length:16]
    [<Js.IR.StructLayout.TaggedValue>] val mutable Companion: int32    // companion ref or Smi capacity

/// JS Array element (compressed pointer)
[<Struct; StructLayout(LayoutKind.Sequential, Pack=4)>]
type JsArrayElem =
    [<Js.IR.StructLayout.TaggedValue>] val mutable Value: int32

/// Large array (heap tag 4, discriminated by packed bits 16-31 == 0xFFFF sentinel):
/// flat layout [packed:4][length:4 full-32-bit][capacity:4][mapRef:4][elements...].
/// MapRef is either a dynamic-map ref or the private companion inherited from a
/// small array promoted past 65,534 elements; both are GC-traced.
/// Offsets/element base re-derive from this struct via Marshal.OffsetOf/SizeOf.
[<Struct; StructLayout(LayoutKind.Sequential, Pack=4)>]
type JsLargeArrayHeader =
    val mutable Packed: uint32      // [tag:8|magic:8|0xFFFF sentinel]
    val mutable Length: int32       // full 32-bit element count
    val mutable Capacity: int32     // element capacity
    [<Js.IR.StructLayout.TaggedValue>] val mutable MapRef: int32       // dynamic map or promoted private companion (0 = none)

/// JS Object: FIXED 20-byte struct [packed:4][shapeId:4][props*:4][dynMap*:4][hidden*:4].
/// Named-prop VALUES live out-of-line in the JsPropsArray that Props points to (slot 0 = proto
/// when present), indexed by the shape's slot index. Adding props reallocs the props array,
/// not the object. gcSlotCount is always 4 (shapeId + 3 refs).
[<Struct; StructLayout(LayoutKind.Sequential, Pack=4)>]
type JsObjectHeader =
    val mutable Packed: int32
    val mutable ShapeId: int32
    [<Js.IR.StructLayout.TaggedValue>] val mutable Props: int32     // -> JsPropsArray (compressed offset; 0 = no props)
    [<Js.IR.StructLayout.TaggedValue>] val mutable DynMap: int32    // -> per-object dynamic-key map (0 = none)
    [<Js.IR.StructLayout.TaggedValue>] val mutable Hidden: int32    // -> hidden-storage companion (0 = none)

/// JS Object slot (compressed pointer)
[<Struct; StructLayout(LayoutKind.Sequential, Pack=4)>]
type JsObjectSlot =
    [<Js.IR.StructLayout.TaggedValue>] val mutable Value: int32

/// Out-of-line property values store: [packed:4 = tag:8|magic:8|capacity:16][slot0][slot1]...
/// Heap tag = PropsArrayTag (8). Indexed by the shape's slot index. Reallocated on growth.
[<Struct; StructLayout(LayoutKind.Sequential, Pack=4)>]
type JsPropsArrayHeader =
    val mutable Packed: uint32      // [tag:8|magic:8|capacity:16]

/// Per-object dynamic-property map: [packed][liveCountSmi][flags*][countSmi][capacitySmi][buckets*].
/// Heap tag = DynMapTag (9). Buckets points at a GC-managed JS array buffer of
/// JsDynMapEntry records (open-addressing slots). Flags is an optional GC-managed
/// JS array with one tagged-smi descriptor flag value per bucket.
[<Struct; StructLayout(LayoutKind.Sequential, Pack=4)>]
type JsDynMapHeader =
    val mutable Packed: uint32
    [<Js.IR.StructLayout.TaggedValue>] val mutable Reserved0: int32
    [<Js.IR.StructLayout.TaggedValue>] val mutable Reserved1: int32
    [<Js.IR.StructLayout.TaggedValue>] val mutable CountSmi: int32
    [<Js.IR.StructLayout.TaggedValue>] val mutable CapacitySmi: int32
    [<Js.IR.StructLayout.TaggedValue>] val mutable Buckets: int32

/// One open-addressing slot of a dyn-map buckets array. Key=0 is an empty slot,
/// Value=7 (deleted sentinel) is a tombstone. Both are heap refs (GC-forwarded).
/// 2-field (key,value) stride; every reader uses typed access so offsets derive
/// from this struct (the migration off raw idx*2 arithmetic). A stored-hash field
/// was attempted (step B) but reverted — it broke the inline dyn-map IC; see
/// dynmap-perf-rework memory.
[<Struct; StructLayout(LayoutKind.Sequential, Pack=4)>]
type JsDynMapEntry =
    [<Js.IR.StructLayout.TaggedValue>] val mutable Key: int32
    [<Js.IR.StructLayout.TaggedValue>] val mutable Value: int32

/// JS Function header: [packed:4 = tag:8|magic:8|gcSlotCount:16]
/// followed by [funcIdx][companion][name][captures...].
[<Struct; StructLayout(LayoutKind.Sequential, Pack=4)>]
type JsFunctionHeader =
    val mutable Packed: int32
    val mutable FuncIdx: int32
    [<Js.IR.StructLayout.TaggedValue>] val mutable Companion: int32
    [<Js.IR.StructLayout.TaggedValue>] val mutable Name: int32

/// JS String header: [packed:4 = tag:8|magic:8|length:16]
[<Struct; StructLayout(LayoutKind.Sequential, Pack=4)>]
type JsStringHeader =
    val mutable Packed: uint32      // [tag:8|magic:8|length:16]

/// JS String character (UTF-16 code unit)
[<Struct; StructLayout(LayoutKind.Sequential, Pack=2)>]
type JsStringChar =
    val mutable Char: uint16

/// JS Number header: [tag:4] then float64 at offset 4
[<Struct; StructLayout(LayoutKind.Sequential, Pack=4)>]
type JsNumberHeader =
    val mutable Tag: int32

/// JS Number value (float64)
[<Struct; StructLayout(LayoutKind.Sequential, Pack=8)>]
type JsNumberValue =
    val mutable Bits: int64

/// F# aggregate: records/tuples/list cons/DU payloads.
/// [packed:4 = tag:8|magic:8|gcSlotCount:16][meta:4][field0][field1]...
/// gcSlotCount includes the metadata slot so the generic object sizer can use
/// 4 + gcSlotCount * 4; the collector skips meta and scans only fields.
[<Struct; StructLayout(LayoutKind.Sequential, Pack=4)>]
type FSharpAggregateHeader =
    val mutable Packed: int32
    val mutable Meta: int32

/// Forwarding header written into relocated heap objects during GC/reallocation.
[<Struct; StructLayout(LayoutKind.Sequential, Pack=4)>]
type JsForwardingHeader =
    val mutable Tag: int32
    [<Js.IR.StructLayout.TaggedValue>] val mutable Forwarded: int32

/// Native shape header: [propCount:4][objectSize:4][flags:4][validityCellIdx:4]
[<Struct; StructLayout(LayoutKind.Sequential, Pack=4)>]
type NativeShapeHeader =
    val mutable PropCount: int32
    val mutable ObjectSize: int32
    val mutable Flags: int32
    val mutable ValidityCellIdx: int32

/// Native property descriptor: [nameHash:8][slotIndex:4][nameStr:4][nameSymbol:4][padding:4]
[<Struct; StructLayout(LayoutKind.Sequential, Pack=4)>]
type NativePropDescriptor =
    val mutable NameHash: int64
    val mutable SlotIndex: int32
    [<Js.IR.StructLayout.TaggedValue>] val mutable NameStr: int32
    val mutable NameSymbol: int32
    val mutable Padding: int32

/// Overflow link stored in the reserved last descriptor slot
[<Struct; StructLayout(LayoutKind.Sequential, Pack=8)>]
type NativeShapeOverflowLink =
    val mutable NextBlockAddr: int64

// ============================================================================
// Runtime-internal structures (64-bit values for full pointers)
// ============================================================================

/// Arguments object header: [shapeId:8][length:8]
[<Struct; StructLayout(LayoutKind.Sequential, Pack=8)>]
type ArgumentsHeader =
    val mutable ShapeId: int64
    val mutable Length: int64

/// Arguments element (full 64-bit JsVal)
[<Struct; StructLayout(LayoutKind.Sequential, Pack=8)>]
type ArgumentsElem =
    [<Js.IR.StructLayout.TaggedValue>] val mutable Value: int64

/// Object header with full 64-bit shape (for runtime use)
[<Struct; StructLayout(LayoutKind.Sequential, Pack=8)>]
type RuntimeObjectHeader =
    val mutable ShapeId: int64

/// Object slot with full 64-bit value
[<Struct; StructLayout(LayoutKind.Sequential, Pack=8)>]
type RuntimeSlot =
    [<Js.IR.StructLayout.TaggedValue>] val mutable Value: int64

/// Engine-private hidden slot shape entry. Hidden shapes are stored out of the
/// JS heap; storage objects keep only the compact hidden shape id.
[<Struct; StructLayout(LayoutKind.Sequential, Pack=8)>]
type HiddenShapeEntry =
    val mutable ParentShapeId: int64
    val mutable SlotId: int64
    val mutable DenseIndex: int64
    val mutable SlotCount: int64

/// Transition entry keyed by (parent hidden shape, hidden slot id).
[<Struct; StructLayout(LayoutKind.Sequential, Pack=8)>]
type HiddenShapeTransitionEntry =
    val mutable Hash: int64
    val mutable ParentShapeId: int64
    val mutable SlotId: int64
    val mutable ChildShapeId: int64
    val mutable Next: int64

/// Hidden-shape transition bucket head. Heads are 1-based transition indexes.
[<Struct; StructLayout(LayoutKind.Sequential, Pack=8)>]
type HiddenShapeBucket =
    val mutable Head: int64

/// Monomorphic cache entry for a hidden-slot get call site.
[<Struct; StructLayout(LayoutKind.Sequential, Pack=8)>]
type HiddenSlotICEntry =
    val mutable CachedShapeId: int64
    val mutable SlotId: int64
    val mutable DenseIndex: int64

module HiddenShapeLayout =
    [<Literal>]
    let EmptyShapeId = 2L

    [<Literal>]
    let ShapeIdTag = 2L

    [<Literal>]
    let ShapeIdShift = 8

    [<Literal>]
    let EntryCapacity = 1 <<< 20

    [<Literal>]
    let TransitionEntryCapacity = 1 <<< 20

    [<Literal>]
    let TransitionBucketCapacity = 1 <<< 18

    [<Literal>]
    let TransitionBucketMask = TransitionBucketCapacity - 1

module HiddenSlotICLayout =
    [<Literal>]
    let EntryCapacity = 1 <<< 16
    /// The last entries are the private-field caches of Builtins js_private_get / _set
    /// (one per private name, by id); below them are dedicated TypedArray element IC entries;
    /// QuoteLang's per-site entries stay below both.
    [<Literal>]
    let PrivateFieldEntries = 1 <<< 12

    [<Literal>]
    let TypedArrayEntries = 16

/// Pointer to a hidden shape entry by compact hidden shape id.
let inline hiddenShapeEntry (_shapeId: int64) : Ptr<HiddenShapeEntry> = Ptr 0L

/// Pointer to a hidden shape transition entry by zero-based transition index.
let inline hiddenShapeTransitionEntry (_entryIndex: int64) : Ptr<HiddenShapeTransitionEntry> = Ptr 0L

/// Pointer to the transition bucket for a precomputed transition hash.
let inline hiddenShapeTransitionBucket (_hash: int64) : Ptr<HiddenShapeBucket> = Ptr 0L

/// Pointer to the used hidden shape count in runtime context.
let inline hiddenShapeCountPtr () : Ptr<int64> = Ptr 0L

/// Pointer to the used hidden shape transition count in runtime context.
let inline hiddenShapeTransitionCountPtr () : Ptr<int64> = Ptr 0L

/// Compile-time hidden shape entry capacity.
let inline hiddenShapeEntryCapacity () : int64 = 0L

/// Compile-time hidden shape transition entry capacity.
let inline hiddenShapeTransitionEntryCapacity () : int64 = 0L

/// Pointer to a hidden-slot inline cache entry by call-site index.
let inline hiddenSlotICEntry (_entryIndex: int64) : Ptr<HiddenSlotICEntry> = Ptr 0L

/// Compile-time hidden-slot inline cache entry capacity.
let inline hiddenSlotICEntryCapacity () : int64 = 0L

// ============================================================================
// Large Array / Trie Structures
// ============================================================================

/// Large array header: [tag:4][len:4][depth:4][tailLen:4][root:8][tail:8]
/// Total: 32 bytes
[<Struct; StructLayout(LayoutKind.Sequential, Pack=4)>]
type LargeArrayHeader =
    val mutable Tag: int32        // 1 = large array
    val mutable Length: int32     // Total element count
    val mutable Depth: int32      // Trie depth (0 = leaves only)
    val mutable TailLen: int32    // Elements in tail buffer (0-32)
    val mutable Root: int64       // Pointer to trie root (or 0 if empty)
    val mutable Tail: int64       // Pointer to tail buffer

// ============================================================================
// Array Tag Constants
// ============================================================================

// ============================================================================
// Size Constants
// ============================================================================

let inline sizeOf<'T when 'T : struct> () : int64 = int64 (Marshal.SizeOf<'T>())

module Sizes =
    let ArrayHeader = 8L   // sizeOf<JsArrayHeader>()
    let ArrayElem = 4L     // sizeOf<JsArrayElem>()
    let ObjectHeader = 8L  // sizeOf<JsObjectHeader>()
    let ObjectSlot = 4L    // sizeOf<JsObjectSlot>()
    let StringHeader = 4L  // sizeOf<JsStringHeader>() - packed header only
    let StringChar = 2L    // sizeOf<JsStringChar>()
    let NumberHeader = 4L  // sizeOf<JsNumberHeader>()
    let NumberValue = 8L   // sizeOf<JsNumberValue>()
    let FSharpAggregateHeader = 8L // sizeOf<FSharpAggregateHeader>()
    let ShapeHeader = 16L  // sizeOf<NativeShapeHeader>()
    let ShapePropDesc = 24L // sizeOf<NativePropDescriptor>()
    let ShapeBlock = 1024L
    let ShapeDescriptorSlotsPerBlock = (int ((ShapeBlock - ShapeHeader) / ShapePropDesc))
    let ShapePropsPerBlock = ShapeDescriptorSlotsPerBlock - 1
    // Runtime-internal (64-bit)
    let ArgumentsHeader = 16L  // sizeOf<ArgumentsHeader>()
    let ArgumentsElem = 8L     // sizeOf<ArgumentsElem>()
    let RuntimeSlot = 8L       // sizeOf<RuntimeSlot>()
    let HiddenShapeEntry = 32L // sizeOf<HiddenShapeEntry>()
    let HiddenShapeTransitionEntry = 40L // sizeOf<HiddenShapeTransitionEntry>()
    let HiddenShapeBucket = 8L // sizeOf<HiddenShapeBucket>()
    let HiddenSlotICEntry = 24L // sizeOf<HiddenSlotICEntry>()
    // Large array / trie
    let LargeArrayHeader = 32L  // 4+4+4+4+8+8
    let TrieNode = 256L         // 32 * 8 bytes (child pointers)
    let TrieLeaf = 128L         // 32 * 4 bytes (compressed values)
    let TailBuffer = 128L       // Same as TrieLeaf

/// Single source of truth for heap object tag bytes (low 8 bits of packed header).
/// Keep in sync with Js.Value.Tagged.HeapTag and Js.IR.Types.HeapTag.
module HeapTags =
    [<Literal>]
    let Number = 0L
    [<Literal>]
    let String = 1L
    [<Literal>]
    let Object = 2L
    [<Literal>]
    let Function = 3L
    [<Literal>]
    let Array = 4L
    [<Literal>]
    let Symbol = 5L
    [<Literal>]
    let RegExp = 6L
    [<Literal>]
    let Forwarded = 7L
    [<Literal>]
    let Props = 8L
    [<Literal>]
    let DynMap = 9L
    [<Literal>]
    let FSharpAggregate = 10L
    [<Literal>]
    let SlotsBlock = 12L
    [<Literal>]
    let BytesBlock = 13L

/// Single source of truth for uniform 32-bit heap header encoding:
/// [tag:8 | magic:8 | slotCountOrLen:16].
module HeapHeader =
    /// Standard magic byte for JS objects, functions, arrays, symbols, props arrays,
    /// dyn maps, numbers, F# aggregates, and slots blocks.
    [<Literal>]
    let StandardMagic = 0x42L
    /// Magic byte for runtime-internal closures and BaselineV4 environment objects.
    [<Literal>]
    let RuntimeMagic = 0x43L
    /// Header magic of an array whose elements are raw bytes (not GC references).
    [<Literal>]
    let RawPayloadMagic = 0x44L
    /// Header magic of a weak-key F# record (first field weak, last field collector link).
    [<Literal>]
    let WeakRecordMagic = 0x45L

    [<Literal>]
    let MagicShift = 8
    [<Literal>]
    let SlotCountShift = 16
    [<Literal>]
    let SmiShift = 3
    [<Literal>]
    let SmiTag = 1L

    [<Literal>]
    let TagMask = 0xFFL
    [<Literal>]
    let MagicMask = 0xFFL
    [<Literal>]
    let TagMagicMask = 0xFFFFL
    [<Literal>]
    let MagicFieldMask = 0xFF00L
    [<Literal>]
    let SlotCountMask = 0xFFFFL

    /// Packed length bits sentinel indicating a large (flat 32-bit) array header.
    [<Literal>]
    let LargeArrayLengthSentinel = 0xFFFFL

    /// Pack [tag:8 | magic:8 | slotCount:16] into a 32-bit header word (returned as int64).
    let inline packHeader (tag: int64) (magic: int64) (slotCount: int64) : int64 =
        (tag &&& TagMask)
        ||| ((magic &&& MagicMask) <<< MagicShift)
        ||| ((slotCount &&& SlotCountMask) <<< SlotCountShift)

    /// Pack [tag:8 | magic:8] (slotCount = 0) into the low 16 bits of a header word.
    let inline tagMagicWord (tag: int64) (magic: int64) : int64 =
        (tag &&& TagMask) ||| ((magic &&& MagicMask) <<< MagicShift)

    /// Uniform HeapNumber header word: tag=Number(0), magic=StandardMagic(0x42), slotCount=0.
    [<Literal>]
    let numberHeader = HeapTags.Number ||| (StandardMagic <<< MagicShift)

    /// Small-array header word: tag=Array(4), explicit magic, 16-bit element length.
    let inline smallArrayHeader (magic: int64) (len: int64) : int64 =
        packHeader HeapTags.Array magic len

    /// Large-array header word: tag=Array(4), explicit magic, length sentinel 0xFFFF.
    let inline largeArrayHeader (magic: int64) : int64 =
        packHeader HeapTags.Array magic LargeArrayLengthSentinel

    /// Forwarding header word: tag=Forwarded(7), explicit magic, explicit slotCount/capacity.
    /// Callers must pass capacity explicitly so GC sizing never loses allocated array capacity.
    let inline forwardingHeader (magic: int64) (slotCount: int64) : int64 =
        packHeader HeapTags.Forwarded magic slotCount

    /// Encode a raw element capacity as a tagged Smi for small array's +4 slot.
    let inline smiCapacity (cap: int64) : int64 =
        (cap <<< SmiShift) ||| SmiTag

    /// Extract low 8-bit tag byte from a packed header word.
    let inline tagOf (header: int64) : int64 = header &&& TagMask
    /// Extract 8-bit magic byte (bits 8-15) from a packed header word.
    let inline magicOf (header: int64) : int64 = (header >>> MagicShift) &&& MagicMask
    /// Extract 16-bit slotCount / small length field (bits 16-31) from a packed header word.
    let inline slotCountOf (header: int64) : int64 = (header >>> SlotCountShift) &&& SlotCountMask

/// Offset constants for heap object field access. Prefer accessor modules below.
module Offsets =
    // String layout: [packed:4 = tag:8|magic:8|length:16][chars...]
    let StringLength = 0L      // Length is packed in header word (bits 16-31)
    let StringData = 4L        // Offset to string data (UTF-16 code units)

    // Object layout: [packed:4][shapeId:4][props*:4][dynMap*:4][hidden*:4] (fixed 20 bytes).
    let ObjectSlots = 8L       // legacy alias (= ObjPropsRef)
    let ObjPropsRef = 8L       // -> JsPropsArray (0 = none)
    let ObjDynMapRef = 12L     // -> per-object dynamic-key map (0 = none)
    let ObjHiddenRef = 16L     // -> hidden-storage companion (0 = none)
    let ObjectFixedSize = 20L  // header(4)+shapeId(4)+props(4)+dynMap(4)+hidden(4)
    // Props array: [packed:4 = tag|magic|capacity:16][slot0][slot1]...
    let PropsArrayCapShift = int64 HeapHeader.SlotCountShift
    let PropsArrayData = int64 (Marshal.SizeOf<JsPropsArrayHeader>())  // = 4, first slot
    let PropsArrayTag = HeapTags.Props
    // Dynamic-property side map. Offsets derive from JsDynMapHeader.
    let DynMapTag = HeapTags.DynMap
    let DynMapSize = int64 (Marshal.SizeOf<JsDynMapHeader>())
    let DynMapFlags = int64 (Marshal.OffsetOf<JsDynMapHeader>("Reserved1"))
    let DynMapCountSmi = int64 (Marshal.OffsetOf<JsDynMapHeader>("CountSmi"))
    let DynMapCapacitySmi = int64 (Marshal.OffsetOf<JsDynMapHeader>("CapacitySmi"))
    let DynMapBuckets = int64 (Marshal.OffsetOf<JsDynMapHeader>("Buckets"))

    // Small array: [packed:4][companion ref or Smi capacity:4][elements...].
    // A private companion's raw reserved capacity uses its 24-byte object's
    // otherwise unused alignment word at +20; the collector traces no ref there.
    [<Literal>]
    let HeaderOffset = 0L
    [<Literal>]
    let CapOrCompanionOffset = 4L
    [<Literal>]
    let ElementsOffset = 8L
    let ArrayCompanionCapacity = int64 (Marshal.SizeOf<JsObjectHeader>()) // = 20
    let ArrayLength = HeaderOffset   // Length is packed in header word (bits 16-31)
    let ArrayData = ElementsOffset   // Offset to array elements (after companion)

    // Large array (SAME heap tag 4, small length == LargeArrayLengthSentinel):
    // [packed:4][length:4 full-32-bit][capacity:4][mapRef:4][elements...].
    // MapRef holds a dynamic map or a promoted private companion.
    // Header magic of an array whose elements are raw data (Arr.createRaw: the backing store of an
    // ArrayBuffer). The collector sizes and moves it like any array but never reads its elements as references.
    let RawPayloadMagic = HeapHeader.RawPayloadMagic
    let LargeArrayLengthSentinel = HeapHeader.LargeArrayLengthSentinel  // packed bits 16-31 == this => large
    // Derived from JsLargeArrayHeader's struct layout — never hand-maintained.
    // Adding/moving a field re-derives these automatically.
    let LargeArrayLength = int64 (Marshal.OffsetOf<JsLargeArrayHeader>("Length"))
    let LargeArrayCapacity = int64 (Marshal.OffsetOf<JsLargeArrayHeader>("Capacity"))
    let LargeArrayMapRef = int64 (Marshal.OffsetOf<JsLargeArrayHeader>("MapRef"))
    let LargeArrayData = int64 (Marshal.SizeOf<JsLargeArrayHeader>())

    // F# aggregate layout: [packed][meta][fields...].
    // Keep in sync with Js.Value.Tagged.HeapTag.FSharpAggregate and Js.IR.Types.HeapTag.FSharpAggregate.
    // (Tag 11, the F# byte[] with a 16-bit length, is retired: byte[] is a bytes block.)
    let FSharpAggregateTag = HeapTags.FSharpAggregate
    let HeapRecordTag = FSharpAggregateTag

    // The backend's storage primitives (docs/HEAP-LAYOUTS.md). Both have a 32-bit length at +4
    // and their elements at +8; each has one checked allocator (heap_slots_alloc,
    // heap_bytes_alloc) and one size and one scan case in the collector.
    //   slots block [header = SlotsBlockHeader][capacity:32][capacity 32-bit slots]: every slot is
    //     traced; the capacity is fixed at allocation.
    //   bytes block [header = bytesBlockHeader width][length:32][length elements of `width`
    //     bytes]: never traced. The element width (1, 2, 4 or 8) is the header's flags byte.
    // Keep the tags in sync with Js.Value.Tagged.HeapTag, Js.IR.Types.HeapTag and
    // Js.Runtime.SpecBuiltins.HeapTagI64.
    let SlotsBlockTag = HeapTags.SlotsBlock
    let BytesBlockTag = HeapTags.BytesBlock
    let SlotsBlockFlags = HeapHeader.StandardMagic
    let SlotsBlockHeader = HeapHeader.tagMagicWord SlotsBlockTag SlotsBlockFlags
    let bytesBlockHeader (width: int64) = HeapHeader.tagMagicWord BytesBlockTag width
    let BlockLength = 4L
    let BlockData = 8L
    /// The largest block, in bytes after the 8-byte header: a heap reference is 32 bits.
    let MaxBlockPayloadBytes = 0x7FFFFFF0L
    let FSharpAggregateMagic = HeapHeader.StandardMagic
    // A weak-key record (BuiltinMetadata.WeakKeyRecord): the record layout with this magic. Its first
    // field is weak: the collector does not keep the referent alive, and when the referent dies the
    // field reads 0 after the collection. Its last field is raw and belongs to the collector (the link
    // of the records it found during one collection, cleared or updated after the copy is done).
    let WeakRecordMagic = HeapHeader.WeakRecordMagic
    let FSharpAggregateMeta = int64 (Marshal.OffsetOf<FSharpAggregateHeader>("Meta"))
    let FSharpAggregateData = int64 (Marshal.SizeOf<FSharpAggregateHeader>())
    let HeapRecordData = FSharpAggregateData

    // Number layout: [tag:4][float64:8]
    let NumberBits = 4L        // Offset to float64 bits

/// The pre-built RangeErrors the no-argument throwers raise (js/Compile/Compile.fs
/// initRangeErrorThrow): a fixed array in the context's RangeErrorValue field, built
/// by ErrorRuntime in this order. Pre-built because a thrower may run when the heap
/// has no room for a new object (an AllocBytes that found none). One message per
/// cause: they used to share one, "Offset is outside the bounds of the DataView",
/// whatever had failed (an array length, a string past the header's length field, a
/// full heap).
module PrebuiltRangeError =
    let InvalidArrayLength = 0L
    let DataViewBounds = 1L
    let InvalidStringLength = 2L
    let OutOfMemory = 3L
    /// "Maximum call stack size exceeded": a JS function entered below Context.StackLimit.
    let StackOverflow = 4L
    let Count = 5L
    /// The thrower of each, by index (registered by initRangeErrorThrow).
    let throwerNames =
        [| "js_throw_range_error"; "js_throw_dataview_range_error"
           "js_throw_invalid_string_length"; "js_throw_out_of_memory"; "js_throw_stack_overflow" |]
    /// The heap-exhausted handler's reason code for a call of one of these throwers in code for a
    /// host that does not define it (a native runtime without the JS engine); aux is the error's
    /// index above. (1-4 are the collector's, 5 NativeBuiltins.InvalidBlockSizeReason.)
    let UndefinedThrowerReason = 6L
    /// What an AllocBytes with no second operand throws when the heap has no room.
    let AllocBytesDefault = OutOfMemory
    /// The longest string: its length is the 24 bits above the tag byte of the header.
    let MaxStringLength = 16777215L

// ============================================================================
// Type-Safe Accessor Modules
// These provide clean APIs for accessing heap object fields and data
// ============================================================================

/// JS Object accessors: [packed][shapeId][slot0][slot1]...
/// Out-of-line property values store: [packed:4 = tag|magic|capacity:16][slot0][slot1]...
module JsPropsArray =
    let inline header (p: int64) : Ptr<JsPropsArrayHeader> = ptr p
    let inline ofObjectField (compressed: int64) : Ptr<JsPropsArrayHeader> =
        heapPtr<JsPropsArrayHeader> compressed
    let inline packed (ph: Ptr<JsPropsArrayHeader>) : uint32 =
        (ph .*-> fun h -> h.Packed) |> deref
    /// Capacity (number of value slots) packed in header bits 16-31.
    let inline capacity (ph: Ptr<JsPropsArrayHeader>) : int64 =
        (int64 (packed ph) &&& 0xFFFFFFFFL) >>> 16
    /// Pointer to value slot i within the props array.
    let inline slotPtr (ph: Ptr<JsPropsArrayHeader>) (i: int64) : Ptr<JsObjectSlot> =
        tailPtr<JsPropsArrayHeader, JsObjectSlot> ph i
    let inline slots (ph: Ptr<JsPropsArrayHeader>) (n: int64) : Arr<JsObjectSlot> =
        tailArr<JsPropsArrayHeader, JsObjectSlot> ph n

module JsDynMap =
    let inline header (p: int64) : Ptr<JsDynMapHeader> = ptr p
    let inline ofHeapRef (compressed: int64) : Ptr<JsDynMapHeader> =
        heapPtr<JsDynMapHeader> compressed
    let inline packed (hdr: Ptr<JsDynMapHeader>) : uint32 =
        (hdr .*-> fun h -> h.Packed) |> deref
    let inline countSmiPtr (hdr: Ptr<JsDynMapHeader>) : Ptr<int32> =
        hdr .*-> fun h -> h.CountSmi
    let inline capacitySmiPtr (hdr: Ptr<JsDynMapHeader>) : Ptr<int32> =
        hdr .*-> fun h -> h.CapacitySmi
    let inline flagsPtr (hdr: Ptr<JsDynMapHeader>) : Ptr<int32> =
        hdr .*-> fun h -> h.Reserved1
    let inline bucketsPtr (hdr: Ptr<JsDynMapHeader>) : Ptr<int32> =
        hdr .*-> fun h -> h.Buckets

module JsObject =
    /// Get typed header pointer from raw address
    let inline header (p: int64) : Ptr<JsObjectHeader> = ptr p

    /// Get shapeId from header
    let inline shapeId (hdr: Ptr<JsObjectHeader>) : int32 =
        (hdr .*-> fun h -> h.ShapeId) |> deref

    /// Get packed heap header.
    let inline packed (hdr: Ptr<JsObjectHeader>) : int32 =
        (hdr .*-> fun h -> h.Packed) |> deref

    /// Number of 32-bit GC slots (always 4: shapeId+props+dynMap+hidden).
    let inline gcSlotCount (hdr: Ptr<JsObjectHeader>) : int64 =
        (int64 (packed hdr) &&& 0xFFFFFFFFL) >>> 16

    /// Read/write the Props compressed-offset field itself.
    let inline propsRefPtr (hdr: Ptr<JsObjectHeader>) : Ptr<int32> =
        hdr .*-> fun h -> h.Props
    let inline propsRef (hdr: Ptr<JsObjectHeader>) : Val =
        Val ((hdr .*-> fun h -> h.Props) |> deref)

    /// Resolve the out-of-line props array (caller ensures Props <> 0).
    let inline propsArray (hdr: Ptr<JsObjectHeader>) : Ptr<JsPropsArrayHeader> =
        JsPropsArray.ofObjectField (int64 (propsRef hdr))

    /// Public property capacity = the props array's capacity (0 if no array).
    let inline publicSlotCapacity (hdr: Ptr<JsObjectHeader>) : int64 =
        if int32 (propsRef hdr) = 0 then 0L else JsPropsArray.capacity (propsArray hdr)

    /// Per-object dynamic-property map reference (0 = none). Fixed header field.
    let inline dynMapSlot (hdr: Ptr<JsObjectHeader>) : Ptr<JsObjectSlot> =
        cast<int32, JsObjectSlot> (hdr .*-> fun h -> h.DynMap)

    /// Engine-private hidden-storage reference. Fixed header field.
    let inline hiddenStorageSlot (hdr: Ptr<JsObjectHeader>) : Ptr<JsObjectSlot> =
        cast<int32, JsObjectSlot> (hdr .*-> fun h -> h.Hidden)

    /// Pointer to public property slot i, in the out-of-line props array.
    let inline slotPtr (hdr: Ptr<JsObjectHeader>) (i: int64) : Ptr<JsObjectSlot> =
        JsPropsArray.slotPtr (propsArray hdr) i

    /// Props value slots as an array.
    let inline slots (hdr: Ptr<JsObjectHeader>) (n: int64) : Arr<JsObjectSlot> =
        JsPropsArray.slots (propsArray hdr) n

/// JS Function accessors: [packed][funcIdx][companion][name][captures...].
module JsFunction =
    let inline header (p: int64) : Ptr<JsFunctionHeader> = ptr p

    let inline packed (hdr: Ptr<JsFunctionHeader>) : int32 =
        (hdr .*-> fun h -> h.Packed) |> deref

    let inline companionSlot (hdr: Ptr<JsFunctionHeader>) : Ptr<int32> =
        hdr .*-> fun h -> h.Companion

/// Small JS array accessors: [packed length:4][companion ref or Smi capacity:4][elem0:4]...
module JsArray =
    /// Get typed header pointer from raw address
    let inline header (p: int64) : Ptr<JsArrayHeader> = ptr p

    /// Get elements array from header (uses length from packed header)
    let inline elems (hdr: Ptr<JsArrayHeader>) : Arr<JsArrayElem> =
        let packed = (hdr .*-> fun h -> h.Packed) |> deref
        let len = int64 (packed >>> 16)
        tailArr<JsArrayHeader, JsArrayElem> hdr len

    /// Get elements array with explicit length
    let inline elemsN (hdr: Ptr<JsArrayHeader>) (n: int64) : Arr<JsArrayElem> =
        tailArr<JsArrayHeader, JsArrayElem> hdr n

    /// Get tag from packed header (low 8 bits)
    let inline tag (hdr: Ptr<JsArrayHeader>) : int32 =
        let packed = (hdr .*-> fun h -> h.Packed) |> deref
        int32 (packed &&& 0xFFu)

    /// Get length from packed header (bits 16-31)
    let inline length (hdr: Ptr<JsArrayHeader>) : int32 =
        let packed = (hdr .*-> fun h -> h.Packed) |> deref
        int32 (packed >>> 16)

    /// Set length in packed header (preserve tag+magic in bits 0-15)
    let inline setLength (hdr: Ptr<JsArrayHeader>) (len: int32) : unit =
        let packed = (hdr .*-> fun h -> h.Packed) |> deref
        let newPacked = (packed &&& 0xFFFFu) ||| (uint32 len <<< 16)
        (hdr .*-> fun h -> h.Packed) *<- newPacked

/// JS String accessors: [packed:4 = tag:8|length:24][char0:2][char1:2]...
module JsString =
    /// Get typed header pointer from raw address
    let inline header (p: int64) : Ptr<JsStringHeader> = ptr p

    /// Get chars array from header (uses length from packed header)
    let inline chars (hdr: Ptr<JsStringHeader>) : Arr<JsStringChar> =
        let packed = (hdr .*-> fun h -> h.Packed) |> deref
        let len = int64 (packed >>> 8)
        tailArr<JsStringHeader, JsStringChar> hdr len

    /// Get chars array with explicit length
    let inline charsN (hdr: Ptr<JsStringHeader>) (n: int64) : Arr<JsStringChar> =
        tailArr<JsStringHeader, JsStringChar> hdr n

    /// Get tag from packed header (low 8 bits)
    let inline tag (hdr: Ptr<JsStringHeader>) : int32 =
        let packed = (hdr .*-> fun h -> h.Packed) |> deref
        int32 (packed &&& 0xFFu)

    /// Get length from packed header (bits 8-31)
    let inline length (hdr: Ptr<JsStringHeader>) : int32 =
        let packed = (hdr .*-> fun h -> h.Packed) |> deref
        int32 (packed >>> 8)

/// Heap string objects as bytes, for a loader that places them itself (an AOT image's literal
/// area, copied into each heap at a fixed offset). The layout is JsString's: a header word
/// `tag 1 | length << 8` (length in UTF-16 code units, at most PrebuiltRangeError.MaxStringLength),
/// then the code units, padded to 8 bytes. There is no reference and no address inside, so the
/// object is valid at any 8-aligned heap offset.
module StringObject =
    /// The heap tag of a string (the header's low byte).
    let Tag = 1L
    /// The size in bytes of the object holding `codeUnits` UTF-16 code units (8-aligned).
    let sizeOf (codeUnits: int) = (4 + codeUnits * 2 + 7) &&& ~~~7
    /// The object holding `s`, `sizeOf s.Length` bytes, 8-aligned.
    let encode (s: string) : byte[] =
        if int64 s.Length > 16777215L then
            invalidArg "s" (sprintf "a string of %d code units does not fit the 24-bit length field" s.Length)
        let bytes = Array.zeroCreate<byte> (sizeOf s.Length)
        let hdr = uint32 (Tag ||| (int64 s.Length <<< 8))
        if Js.Asm.Target.isBigEndian () then
            System.Buffers.Binary.BinaryPrimitives.WriteUInt32BigEndian(System.Span<byte>(bytes, 0, 4), hdr)
            for i = 0 to s.Length - 1 do
                System.Buffers.Binary.BinaryPrimitives.WriteUInt16BigEndian(System.Span<byte>(bytes, 4 + 2 * i, 2), uint16 s.[i])
        else
            System.Buffers.Binary.BinaryPrimitives.WriteUInt32LittleEndian(System.Span<byte>(bytes, 0, 4), hdr)
            for i = 0 to s.Length - 1 do
                System.Buffers.Binary.BinaryPrimitives.WriteUInt16LittleEndian(System.Span<byte>(bytes, 4 + 2 * i, 2), uint16 s.[i])
        bytes

/// JS Number accessors: [tag:4][bits:8]
module JsNumber =
    /// Get typed header pointer from raw address
    let inline header (p: int64) : Ptr<JsNumberHeader> = ptr p

    /// Get value pointer from header
    let inline valuePtr (hdr: Ptr<JsNumberHeader>) : Ptr<JsNumberValue> =
        tailPtr<JsNumberHeader, JsNumberValue> hdr 0L

    /// Get float64 bits from header
    let inline bits (hdr: Ptr<JsNumberHeader>) : int64 =
        let vp = valuePtr hdr
        (vp .*-> fun v -> v.Bits) |> deref

    /// Set float64 bits
    let inline setBits (hdr: Ptr<JsNumberHeader>) (b: int64) : unit =
        let vp = valuePtr hdr
        (vp .*-> fun v -> v.Bits) *<- b

module JsForwarding =
    /// Get typed forwarding header pointer from raw address.
    let inline header (p: int64) : Ptr<JsForwardingHeader> = ptr p

    /// Read forwarded compressed heap value.
    let inline forwarded (hdr: Ptr<JsForwardingHeader>) : Val =
        Val ((hdr .*-> fun h -> h.Forwarded) |> deref)

/// Native shape table accessors.
module Shape =
    let inline header (p: int64) : Ptr<NativeShapeHeader> = ptr p
    let inline propCountPtr (hdr: Ptr<NativeShapeHeader>) = hdr .*-> fun h -> h.PropCount
    let inline objectSizePtr (hdr: Ptr<NativeShapeHeader>) = hdr .*-> fun h -> h.ObjectSize
    let inline flagsPtr (hdr: Ptr<NativeShapeHeader>) = hdr .*-> fun h -> h.Flags
    let inline validityCellIdxPtr (hdr: Ptr<NativeShapeHeader>) = hdr .*-> fun h -> h.ValidityCellIdx
    let inline props (hdr: Ptr<NativeShapeHeader>) : Arr<NativePropDescriptor> =
        tailArr<NativeShapeHeader, NativePropDescriptor> hdr (int64 Sizes.ShapePropsPerBlock)
    let inline propPtr (hdr: Ptr<NativeShapeHeader>) (i: int64) : Ptr<NativePropDescriptor> =
        props hdr .@. i
    let inline nextBlockPtr (hdr: Ptr<NativeShapeHeader>) : Ptr<int64> =
        (tailAfterArrPtr<NativeShapeHeader, NativePropDescriptor, NativeShapeOverflowLink>
            hdr
            (int64 Sizes.ShapePropsPerBlock)) .*-> fun link -> link.NextBlockAddr

module ShapeProp =
    let inline nameHashPtr (desc: Ptr<NativePropDescriptor>) = desc .*-> fun d -> d.NameHash
    let inline slotIndexPtr (desc: Ptr<NativePropDescriptor>) = desc .*-> fun d -> d.SlotIndex
    let inline nameStrPtr (desc: Ptr<NativePropDescriptor>) = desc .*-> fun d -> d.NameStr
    let inline nameSymbolPtr (desc: Ptr<NativePropDescriptor>) = desc .*-> fun d -> d.NameSymbol
