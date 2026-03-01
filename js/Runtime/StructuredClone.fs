/// StructuredClone: Serialize/deserialize JIT heap values to byte[].
/// Used by IndexedDB to persist JS objects and by postMessage for structured clone.
module Js.Runtime.StructuredClone

open System
open System.Collections.Generic
open System.IO
open System.Runtime.InteropServices
open Js.Value.Tagged
open Js.Object.JsObject
open Js.Runtime.Context

// ============================================================================
// Property name registry: maps FNV-1a hash → property name
// Populated by BridgeClass.setProperty and NetRuntime.setPropertyNative
// ============================================================================

let private hashToName = Dictionary<int64, string>()

/// Register a property name so StructuredClone can serialize objects with this property.
let registerPropertyName (name: string) =
    let hash = Builtins.hashPropertyName name
    hashToName.[hash] <- name

/// Look up a property name by its FNV-1a hash.
let tryGetPropertyName (hash: int64) : string option =
    match hashToName.TryGetValue(hash) with
    | true, name -> Some name
    | _ -> None

// ============================================================================
// Binary format tags
// ============================================================================

[<Literal>]
let private TagSmi = 0x01uy
[<Literal>]
let private TagNull = 0x02uy
[<Literal>]
let private TagUndefined = 0x03uy
[<Literal>]
let private TagTrue = 0x04uy
[<Literal>]
let private TagFalse = 0x05uy
[<Literal>]
let private TagHeapNumber = 0x06uy
[<Literal>]
let private TagString = 0x07uy
[<Literal>]
let private TagObject = 0x08uy
[<Literal>]
let private TagArray = 0x09uy
[<Literal>]
let private TagReference = 0x0Cuy

// ============================================================================
// Binary helpers
// ============================================================================

let private writeInt32 (buf: MemoryStream) (v: int) =
    let bytes = BitConverter.GetBytes(v)
    buf.Write(bytes, 0, 4)

let private writeUint16 (buf: MemoryStream) (v: int) =
    let bytes = BitConverter.GetBytes(uint16 v)
    buf.Write(bytes, 0, 2)

let private writeUint32 (buf: MemoryStream) (v: int) =
    let bytes = BitConverter.GetBytes(uint32 v)
    buf.Write(bytes, 0, 4)

let private writeFloat64 (buf: MemoryStream) (v: float) =
    let bytes = BitConverter.GetBytes(v)
    buf.Write(bytes, 0, 8)

let private writeStringBuf (buf: MemoryStream) (s: string) =
    writeUint16 buf s.Length
    for c in s do
        let bytes = BitConverter.GetBytes(uint16 c)
        buf.Write(bytes, 0, 2)

let private readInt32From (stream: MemoryStream) : int =
    let bytes = Array.zeroCreate<byte> 4
    stream.Read(bytes, 0, 4) |> ignore
    BitConverter.ToInt32(bytes, 0)

let private readUint16From (stream: MemoryStream) : int =
    let bytes = Array.zeroCreate<byte> 2
    stream.Read(bytes, 0, 2) |> ignore
    int (BitConverter.ToUInt16(bytes, 0))

let private readUint32From (stream: MemoryStream) : int =
    let bytes = Array.zeroCreate<byte> 4
    stream.Read(bytes, 0, 4) |> ignore
    int (BitConverter.ToUInt32(bytes, 0))

let private readFloat64From (stream: MemoryStream) : float =
    let bytes = Array.zeroCreate<byte> 8
    stream.Read(bytes, 0, 8) |> ignore
    BitConverter.ToDouble(bytes, 0)

let private readStringFrom (stream: MemoryStream) : string =
    let len = readUint16From stream
    let chars = Array.zeroCreate<char> len
    for i in 0..len-1 do
        let bytes = Array.zeroCreate<byte> 2
        stream.Read(bytes, 0, 2) |> ignore
        chars.[i] <- char (BitConverter.ToUInt16(bytes, 0))
    new string(chars)

// ============================================================================
// Enumerate native shape properties
// ============================================================================

/// Read all (name, slotIndex) pairs from a native shape descriptor.
/// Returns only properties whose name hash is registered in our name table.
let enumerateNativeProperties (shapeId: int64) : (string * int) list =
    let tableIdx = shapeId >>> 8
    let ctx = contextPtr
    if ctx = 0n then []
    else
        let shapeTableBase = Marshal.ReadInt64(ctx + nativeint (int ContextOffsets.ShapeTableBase))
        if shapeTableBase = 0L || tableIdx < 0L then []
        else
            let shapeDescSize = int64 ShapeDescriptorSize
            let descAddr = nativeint (shapeTableBase + tableIdx * shapeDescSize)
            let propCount = Marshal.ReadInt32(descAddr)
            let headerSize = 16
            let propDescSize = 16
            let maxPB = MaxPropsPerBlock
            let mutable blk = descAddr
            let mutable bj = 0
            let mutable result = []
            for i in 0..propCount-1 do
                if bj >= maxPB then
                    blk <- nativeint (Marshal.ReadInt64(blk + nativeint (headerSize + maxPB * propDescSize)))
                    bj <- 0
                let pd = blk + nativeint (headerSize + bj * propDescSize)
                let hash = Marshal.ReadInt64(pd)
                let slotIdx = int (Marshal.ReadInt32(pd + 8n)) &&& 0xFFFF
                match tryGetPropertyName hash with
                | Some name -> result <- (name, slotIdx) :: result
                | None ->
                    // Try to read the nameStr tagged value
                    let nameStr = Marshal.ReadInt32(pd + 12n)
                    if nameStr <> 0 && isHeap nameStr then
                        let strPtr = nativeint (int64 nameStr + int64 heapBase)
                        let tag = Marshal.ReadByte(strPtr)
                        if tag = 1uy then
                            let heap = Heap.get()
                            let name = heap.ReadString(strPtr)
                            hashToName.[hash] <- name
                            result <- (name, slotIdx) :: result
                bj <- bj + 1
            List.rev result

// ============================================================================
// Serialize (int32 compressed value → byte[])
// ============================================================================

/// Serialize a JIT heap value to a byte array using structured clone algorithm.
let serialize (valueBits: int32) : byte[] =
    let buf = MemoryStream()
    let seen = Dictionary<nativeint, int>()

    let rec write (v: int32) =
        if isSmi v then
            buf.WriteByte(TagSmi)
            writeInt32 buf (smiValue v)
        elif v = jsNull then
            buf.WriteByte(TagNull)
        elif v = jsUndefined then
            buf.WriteByte(TagUndefined)
        elif v = jsTrue then
            buf.WriteByte(TagTrue)
        elif v = jsFalse then
            buf.WriteByte(TagFalse)
        elif isHeap v then
            let ptr = nativeint (heapAbsolute v)
            match seen.TryGetValue(ptr) with
            | true, id ->
                buf.WriteByte(TagReference)
                writeUint32 buf id
            | _ ->
                let tag = Marshal.ReadByte(ptr)
                match int tag with
                | 0 ->  // HeapNumber (tag=0 means double)
                    buf.WriteByte(TagHeapNumber)
                    let d = Marshal.ReadInt64(ptr + 4n)
                    writeFloat64 buf (BitConverter.Int64BitsToDouble d)
                | 1 ->  // String
                    buf.WriteByte(TagString)
                    let heap = Heap.get()
                    let s = heap.ReadString(ptr)
                    writeStringBuf buf s
                | 2 ->  // Object
                    let id = seen.Count
                    seen.[ptr] <- id
                    let shapeId = int64 (Marshal.ReadInt32(ptr + 4n))
                    // Try managed shape first
                    let managedProps =
                        match Js.Object.Shape.registry.GetShape(shapeId) with
                        | Some shape ->
                            shape.PropertyMap
                            |> Seq.map (fun kv -> (kv.Key, kv.Value))
                            |> Seq.toList
                        | None ->
                            enumerateNativeProperties shapeId
                    // Filter out __proto__ (slot 0 if HAS_PROTO)
                    let props =
                        managedProps
                        |> List.filter (fun (name, _) -> name <> "__proto__")
                    buf.WriteByte(TagObject)
                    writeUint16 buf props.Length
                    for (name, slotIdx) in props do
                        writeStringBuf buf name
                        let slotVal = Marshal.ReadInt32(ptr + nativeint (8 + slotIdx * 4))
                        write slotVal
                | 3 ->  // Function — not cloneable, write undefined
                    buf.WriteByte(TagUndefined)
                | 4 ->  // Array
                    let id = seen.Count
                    seen.[ptr] <- id
                    let len = Marshal.ReadInt32(ptr + 4n)
                    buf.WriteByte(TagArray)
                    writeUint32 buf len
                    for i in 0..len-1 do
                        let elemBits = Marshal.ReadInt32(ptr + nativeint (8 + i * 4))
                        write elemBits
                | _ ->
                    buf.WriteByte(TagUndefined)
        else
            buf.WriteByte(TagUndefined)

    write valueBits
    buf.ToArray()

// ============================================================================
// Deserialize (byte[] → int32 compressed value)
// ============================================================================

/// Deserialize a byte array to a JIT heap value.
let deserialize (data: byte[]) : int32 =
    let heap = Heap.get()
    let stream = MemoryStream(data)
    let refs = Dictionary<int, int32>()

    let rec read () =
        let tag = stream.ReadByte()
        match tag with
        | 0x01 -> mkSmi (readInt32From stream)
        | 0x02 -> jsNull
        | 0x03 -> jsUndefined
        | 0x04 -> jsTrue
        | 0x05 -> jsFalse
        | 0x06 ->
            let d = readFloat64From stream
            let ptr = heap.AllocRaw(12)  // 4-byte header + 8-byte double
            // HeapNumber: tag=0 at byte 0
            let header = 0 ||| (0x42 <<< 8) ||| (2 <<< 16)  // gcSlotCount=2 for 8 bytes of double
            Marshal.WriteInt32(ptr, header)
            Marshal.WriteInt64(ptr + 4n, BitConverter.DoubleToInt64Bits d)
            int32 (int64 ptr - int64 heapBase)
        | 0x07 ->
            let s = readStringFrom stream
            heap.AllocStringValue(s).Bits
        | 0x08 ->
            let id = refs.Count
            let objPtr = heap.AllocObject(32)
            let objBits = int32 (int64 objPtr - int64 heapBase)
            refs.[id] <- objBits
            let propCount = readUint16From stream
            for _ in 0..propCount-1 do
                let name = readStringFrom stream
                let valueBits = read ()
                NetRuntime.setPropertyNative objPtr name valueBits
            objBits
        | 0x09 ->
            let id = refs.Count
            let len = readUint32From stream
            let ptr = heap.AllocRaw(8 + len * 4)
            // Array header: tag=4
            let gcSlotCount = (8 + len * 4 - 4) / 4
            let header = 4 ||| (0x42 <<< 8) ||| (gcSlotCount <<< 16)
            Marshal.WriteInt32(ptr, header)
            Marshal.WriteInt32(ptr + 4n, len)
            let arrBits = int32 (int64 ptr - int64 heapBase)
            refs.[id] <- arrBits
            for i in 0..len-1 do
                let elemBits = read ()
                Marshal.WriteInt32(ptr + nativeint (8 + i * 4), elemBits)
            arrBits
        | 0x0C ->
            let refId = readUint32From stream
            match refs.TryGetValue(refId) with
            | true, v -> v
            | _ -> jsUndefined
        | _ -> jsUndefined

    if data.Length = 0 then jsUndefined
    else read ()

