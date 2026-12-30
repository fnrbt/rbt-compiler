module Js.Runtime.RuntimeImageData

/// Unmanaged buffer carrier used by cold worker loads to avoid managed LOH
/// allocations and GC zero-fill while preserving a pristine copy for resets.
[<Struct>]
type NativeBuffer =
    { Ptr: nativeint
      Length: int }

let emptyNativeBuffer : NativeBuffer = { Ptr = 0n; Length = 0 }

/// Serializable image for the initialized JS world. Pointer-bearing context
/// bytes are restored by Program.fs, which rewrites process-local fields such
/// as heap, shape-table, validity-cell, IC, root, and name-symbol bases.
type Image =
    { AllocPtrOffset: int64
      ShapeCount: int64
      ValidityCell: int64
      NameSymbols: Js.Runtime.NameSymbols.Snapshot
      PropNameStringCache: (string * int32)[]
      ContextBytes: byte[]
      HeapBytesOffset: int64
      HeapBytes: byte[]
      HeapNative: NativeBuffer
      /// The collector's object maps of those bytes (heap bytes are old space).
      ObjectBitsBytes: byte[]
      ObjectCoverBytes: byte[]
      OldUsedBytes: int64
      PermanentBytesOffset: int64
      PermanentBytes: byte[]
      PermanentNative: NativeBuffer
      ShapeBytes: byte[]
      ShapeNative: NativeBuffer
      ValidityBytes: byte[]
      ValidityNative: NativeBuffer
      /// Hidden shapes and transitions, shape transitions, accessor-setter
      /// overflow: native tables the heap bytes refer to (Context.captureNativeSideTables).
      NativeTables: Js.Runtime.Context.NativeTableImage[] }
