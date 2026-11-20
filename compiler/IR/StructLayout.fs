/// Struct layout computation for typed memory access
/// Structs are zero-cost: fromPtr just provides type info for offset computation
module Js.IR.StructLayout

open System
open System.Reflection
open Microsoft.FSharp.Reflection

/// Primitive types with known sizes
type PrimType =
    | Int8
    | Int16
    | Int32
    | Int64
    | NativeInt  // pointer-sized
    | Float32
    | Float64

/// Type representation for layout computation
type LayoutType =
    | Prim of PrimType
    | Struct of StructLayout
    | Array of elementType:LayoutType  // runtime-sized array (pointer + length)
    | FixedArray of elementType:LayoutType * length:int

and StructLayout = {
    Name: string
    Fields: StructField list
    Size: int
    Alignment: int
}

and StructField = {
    Name: string
    Type: LayoutType
    Offset: int
    /// What the field holds, as the layout declares it (`TaggedValueAttribute`): a read of it states this kind.
    Kind: Js.IR.Types.ValueKind
}

/// Declares a layout field that holds a tagged value word (a Smi, a constant or a compressed heap
/// reference): a read of it states ValueKind.Value. Every other integer field of a layout holds an
/// integer (a header word, a count, flags, a hash, a shape id, a native address) and a read of it
/// states ValueKind.Int; a float field states ValueKind.Float.
[<AttributeUsage(AttributeTargets.Field ||| AttributeTargets.Property, AllowMultiple = false)>]
type TaggedValueAttribute() =
    inherit Attribute()

/// Get size of a primitive type
let primSize = function
    | Int8 -> 1
    | Int16 -> 2
    | Int32 -> 4
    | Int64 -> 8
    | NativeInt -> 8  // x64
    | Float32 -> 4
    | Float64 -> 8

/// Get alignment of a primitive type
let primAlignment = primSize  // Natural alignment

/// Get size of a layout type
let rec layoutSize = function
    | Prim p -> primSize p
    | Struct s -> s.Size
    | Array _ -> 8  // Just a pointer
    | FixedArray(elem, len) -> layoutSize elem * len

/// Get alignment of a layout type
let rec layoutAlignment = function
    | Prim p -> primAlignment p
    | Struct s -> s.Alignment
    | Array _ -> 8
    | FixedArray(elem, _) -> layoutAlignment elem

/// Align an offset to the given alignment
let alignTo offset alignment =
    let rem = offset % alignment
    if rem = 0 then offset else offset + (alignment - rem)

/// Compute struct layout from field types (C-style sequential layout)
let computeLayout (name: string) (fields: (string * LayoutType * Js.IR.Types.ValueKind) list) : StructLayout =
    let mutable offset = 0
    let mutable maxAlign = 1

    let layoutFields =
        fields |> List.map (fun (fname, ftype, kind) ->
            let align = layoutAlignment ftype
            maxAlign <- max maxAlign align
            offset <- alignTo offset align
            let field = { Name = fname; Type = ftype; Offset = offset; Kind = kind }
            offset <- offset + layoutSize ftype
            field)

    // Struct size is padded to alignment
    let size = alignTo offset maxAlign

    { Name = name
      Fields = layoutFields
      Size = size
      Alignment = maxAlign }

/// Find field by name
let findField (layout: StructLayout) (fieldName: string) : StructField option =
    layout.Fields |> List.tryFind (fun f -> f.Name = fieldName)

/// Get field offset
let fieldOffset (layout: StructLayout) (fieldName: string) : int =
    match findField layout fieldName with
    | Some f -> f.Offset
    | None -> failwithf "Field '%s' not found in struct '%s'" fieldName layout.Name

/// Cache for reflected struct layouts
let private layoutCache = System.Collections.Concurrent.ConcurrentDictionary<Type, StructLayout>()

/// Convert .NET type to LayoutType
let rec typeToLayout (t: Type) : LayoutType =
    if t = typeof<int8> || t = typeof<sbyte> then Prim Int8
    elif t = typeof<byte> || t = typeof<uint8> then Prim Int8  // Unsigned byte treated as Int8 for layout
    elif t = typeof<int16> then Prim Int16
    elif t = typeof<uint16> then Prim Int16  // Unsigned short treated as Int16 for layout
    elif t = typeof<int32> || t = typeof<int> then Prim Int32
    elif t = typeof<uint32> then Prim Int32  // Unsigned int treated as Int32 for layout
    elif t = typeof<int64> then Prim Int64
    elif t = typeof<uint64> then Prim Int64  // Unsigned long treated as Int64 for layout
    elif t = typeof<nativeint> then Prim NativeInt
    elif t = typeof<float32> || t = typeof<single> then Prim Float32
    elif t = typeof<float> || t = typeof<double> then Prim Float64
    elif t.IsArray then
        Array (typeToLayout (t.GetElementType()))
    elif FSharpType.IsRecord t then
        Struct (getStructLayout t)
    elif t.IsValueType && not t.IsPrimitive then
        // Other value types (structs)
        Struct (getStructLayout t)
    else
        failwithf "Unsupported type for layout: %s" t.FullName

/// The kind a layout declares for a field of type `t` (TaggedValueAttribute).
and private fieldKind (declaresValue: bool) (t: Type) : Js.IR.Types.ValueKind =
    if declaresValue then Js.IR.Types.ValueKind.Value
    elif t = typeof<float> || t = typeof<float32> then Js.IR.Types.ValueKind.Float
    else Js.IR.Types.ValueKind.Int

/// Get struct layout from .NET type (cached)
and getStructLayout (t: Type) : StructLayout =
    layoutCache.GetOrAdd(t, fun t ->
        let fields =
            if FSharpType.IsRecord t then
                FSharpType.GetRecordFields t
                |> Array.map (fun pi ->
                    let declared = pi.IsDefined(typeof<TaggedValueAttribute>, false)
                    (pi.Name, typeToLayout pi.PropertyType, fieldKind declared pi.PropertyType))
                |> Array.toList
            else
                t.GetFields(BindingFlags.Public ||| BindingFlags.Instance)
                |> Array.map (fun fi ->
                    let declared = fi.IsDefined(typeof<TaggedValueAttribute>, false)
                    (fi.Name, typeToLayout fi.FieldType, fieldKind declared fi.FieldType))
                |> Array.toList
        computeLayout t.Name fields)

// ============================================================================
// Built-in struct definitions for JS engine
// ============================================================================
