module Js.Runtime.RuntimeImageData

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
      /// The collector's object maps of those bytes (heap bytes are old space).
      ObjectBitsBytes: byte[]
      ObjectCoverBytes: byte[]
      OldUsedBytes: int64
      PermanentBytesOffset: int64
      PermanentBytes: byte[]
      ShapeBytes: byte[]
      ValidityBytes: byte[]
      /// Hidden shapes and transitions, shape transitions, accessor-setter
      /// overflow: native tables the heap bytes refer to (Context.captureNativeSideTables).
      NativeTables: Js.Runtime.Context.NativeTableImage[] }
