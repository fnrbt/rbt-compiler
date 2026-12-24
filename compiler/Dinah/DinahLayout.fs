/// Physical heap layouts, tagged-value constants, and reserved shape IDs for Dinah
/// executing on `rbt-compiler`'s language-neutral `SemispaceRuntime` / `.rbo` ABI.
///
/// Every Dinah heap structure maps directly onto existing collector-known backend
/// primitives (zero new GC tags required):
///   * Exact integers: 29-bit signed Smi fast path + `BigIntCore` (`BytesBlock` 0x1040D),
///     kept canonical (`bi_to_smi_or_self`) so equal integers have one representation.
///   * Strings: `HeapTag.String` (tag 1, UTF-16 code units).
///   * Mutable capture cells (`d/box`): `BoxLayout` (tag 5, header 0x00014205, 1 slot).
///   * Multi-entry objects & closures: `SlotsBlock` (tag 12, header 0x420C):
///       slot 0 (+8)        = mkSmi shapeId
///       slot 1+2k (+12+8k) = layer[k].env (SlotsBlock capture vector or Null)
///       slot 2+2k (+16+8k) = layer[k].proxy (proxy target object or Null)
///     Layer 0 is self; layers 1..L-1 are flattened ancestors in right-to-left precedence order.
module Dinah.Layout

open Js.IR.Types

// ============================================================================
// Tagged immediate values (matching Js.IR.Types.Tag)
// ============================================================================

[<Literal>]
let SmiMin = -268435456L

[<Literal>]
let SmiMax = 268435455L

let inline mkSmi (n: int64) : int64 = (n <<< 3) ||| Tag.Smi
let inline mkSmi32 (n: int) : int64 = ((int64 n) <<< 3) ||| Tag.Smi
let inline decodeSmi (v: int64) : int64 = v >>> 3
let inline isSmi (v: int64) : bool = (v &&& Tag.Mask) = Tag.Smi

[<Literal>]
let ValNull = Tag.Null           // 2L
[<Literal>]
let ValVoid = Tag.Undefined      // 3L
[<Literal>]
let ValFalse = Tag.False         // 4L
[<Literal>]
let ValTrue = Tag.True           // 5L

[<Literal>]
let BigIntHeader = Js.Runtime.BigIntCore.Header // 0x1040D

[<Literal>]
let BoxHeader = 0x00014205

[<Literal>]
let BoxValueOffset = 4L

[<Literal>]
let SlotsBlockTag = 12L

[<Literal>]
let BytesBlockTag = 13L

[<Literal>]
let StringTag = 1L

[<Literal>]
let BlockLengthOffset = 4L

[<Literal>]
let BlockDataOffset = 8L

// ============================================================================
// Dinah object slot offsets (byte offsets from object start)
// ============================================================================

[<Literal>]
let ObjShapeIdOffset = 8         // slot 0: mkSmi shapeId
[<Literal>]
let ObjFirstEnvOffset = 12       // slot 1: layer 0 env vector
[<Literal>]
let ObjFirstProxyOffset = 16     // slot 2: layer 0 proxy target
[<Literal>]
let ObjLayerStride = 8           // 2 x 32-bit slots (env, proxy) per layer

let inline layerEnvOffset (layerIdx: int) = ObjFirstEnvOffset + layerIdx * ObjLayerStride
let inline layerProxyOffset (layerIdx: int) = ObjFirstProxyOffset + layerIdx * ObjLayerStride

// ============================================================================
// Reserved built-in shape IDs (1..15)
// ============================================================================

[<Literal>]
let ShapeInvalid = 0
[<Literal>]
let ShapeInt = 1                 // Smi + BigIntCore.Header
[<Literal>]
let ShapeString = 2              // HeapTag.String
[<Literal>]
let ShapeBool = 3                // ValFalse / ValTrue
[<Literal>]
let ShapeNull = 4                // ValNull / ValVoid
[<Literal>]
let ShapeList = 5                // env: SlotsBlock [mkSmi len; backingSlotsBlock]
[<Literal>]
let ShapeTuple = 6               // env: SlotsBlock [elem0; elem1; ...]
[<Literal>]
let ShapeMap = 7                 // env: SlotsBlock [mkSmi count; keysSlots; valsSlots]
[<Literal>]
let ShapeSymbol = 8              // env: SlotsBlock [nameString; mkSmi symbolId]
[<Literal>]
let ShapeMessage = 9             // env: SlotsBlock [nameStr; isSetterBool; argsList; mkSmi selectorId]
[<Literal>]
let ShapeDynamicSlot = 10        // env: SlotsBlock [valueBox]
[<Literal>]
let ShapeExitToken = 11          // env: SlotsBlock [mkSmi tokenId; payload]
[<Literal>]
let ShapeDynRestore = 12         // env: SlotsBlock [valueBox; savedVal]
[<Literal>]
let ShapeBytes = 13              // env: SlotsBlock [mkSmi len; backingBytesBlock]
[<Literal>]
let ShapeUserStart = 16

// ============================================================================
// Arity encoding flags (uint32)
// ============================================================================

[<Literal>]
let ArityCountMask = 0x3FFFFFFFu
[<Literal>]
let ArityRestFlag = 0x40000000u
[<Literal>]
let AritySetterFlag = 0x80000000u

let inline encodeArity (argCount: int) (hasRest: bool) (isSetter: bool) : uint32 =
    (uint32 argCount &&& ArityCountMask)
    ||| (if hasRest then ArityRestFlag else 0u)
    ||| (if isSetter then AritySetterFlag else 0u)

let inline arityCount (flags: uint32) : int = int (flags &&& ArityCountMask)
let inline arityHasRest (flags: uint32) : bool = (flags &&& ArityRestFlag) <> 0u
let inline arityIsSetter (flags: uint32) : bool = (flags &&& AritySetterFlag) <> 0u

// ============================================================================
// 4-way data PIC layout (72 bytes per send site, identical to abi.dinah/IcSlots)
// ============================================================================

[<Literal>]
let PicWays = 4
[<Literal>]
let PicCursorOffset = 0
[<Literal>]
let PicWaysOffset = 8
[<Literal>]
let PicWaySize = 16
[<Literal>]
let PicSlotSize = 72             // 8-byte header + 4 * 16-byte ways

// Way layout:
//   +0  shapeId     : int32  (0 = empty)
//   +4  offsetFlags : int32  (env/proxy byte offset | flags)
//   +8  entryAddr   : int64  (method entry address, or 0 for proxy/slow)
[<Literal>]
let PicWayProxyBit = 0x80000000u
[<Literal>]
let PicWaySlowBit = 0x40000000u
[<Literal>]
let PicWayOffsetMask = 0x3FFFFFFFu

// Miss callback return codes
[<Literal>]
let PicMissRetry = 0L
[<Literal>]
let PicMissSlow = 1L
[<Literal>]
let PicMissNotFound = -1L
[<Literal>]
let PicMissArity = -2L

// Scratch slots in RuntimeContext (below R14) for passing PIC-hit (recv, env, status)
// from `dinah_pic_probe` to the adjacent `NeverSafepoints` loads before the call.
[<Literal>]
let PicRecvContextDisp = -1568 + 800 // -ContextSize + RuntimeScratchRoot4
[<Literal>]
let PicEnvContextDisp = -1568 + 808  // -ContextSize + RuntimeScratchRoot5
[<Literal>]
let PicStatusContextDisp = -1568 + 816 // -ContextSize + RuntimeScratchRoot6
[<Literal>]
let PicExceptionValueDisp = -1568 + 192

// ============================================================================
// AOT dynamic `.rbo` symbols & metadata blob (`"DNM1"`)
// ============================================================================

[<Literal>]
let DinahPicBaseSymbol = "__rbt_dinah_pic_base"
[<Literal>]
let DinahModCtxSymbol = "__rbt_dinah_mod_ctx"
[<Literal>]
let DinahMetaSymbol = "__rbt_dinah_meta"
[<Literal>]
let DinahDynLitBaseSymbol = "__rbt_dyn_lit_base"
[<Literal>]
let DinahDynFuncBaseSymbol = "__rbt_dyn_func_base"
[<Literal>]
let DinahMetaMagic = 0x314D4E44u // "DNM1"

[<Literal>]
let DinahRtPicMissSymbol = "dinah_rt_pic_miss"
[<Literal>]
let DinahRtInternExtendSymbol = "dinah_rt_intern_extend"
[<Literal>]
let DinahRtResolveSlowSymbol = "dinah_rt_resolve_slow"

// ModCtx layout (40 bytes, allocated in native memory per loaded Dinah module):
//   +0  WorldPtr       : int64
//   +8  SlowOutBufPtr  : int64 (32 bytes: [0]=entry, [8]=env, [16]=mFlagsOrLen, [24]=effRecv)
//   +16 SelMapPtr      : int64 (u32[selCount + 1], localSelId -> worldSelId)
//   +24 TemplateMapPtr : int64 (u32[tmplCount], localTemplateId -> worldTemplateId)
//   +32 ShapeMapPtr    : int64 (u32[tmplCount], localTemplateId -> worldShapeId)
[<Literal>]
let ModCtxWorldOff = 0
[<Literal>]
let ModCtxSlowOutOff = 8
[<Literal>]
let ModCtxSelMapOff = 16
[<Literal>]
let ModCtxTmplMapOff = 24
[<Literal>]
let ModCtxShapeMapOff = 32
[<Literal>]
let ModCtxSize = 40
