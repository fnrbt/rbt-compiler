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
let layoutSize layout =
    let rec size count = function
        | Prim p -> count * primSize p
        | Struct s -> count * s.Size
        | Array _ -> count * 8
        | FixedArray(elem, len) -> size (count * len) elem
    size 1 layout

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

let private primitiveLayout (t: Type) =
    if t = typeof<sbyte> || t = typeof<byte> then ValueSome(Prim Int8)
    elif t = typeof<int16> || t = typeof<uint16> then ValueSome(Prim Int16)
    elif t = typeof<int32> || t = typeof<uint32> then ValueSome(Prim Int32)
    elif t = typeof<int64> || t = typeof<uint64> then ValueSome(Prim Int64)
    elif t = typeof<nativeint> then ValueSome(Prim NativeInt)
    elif t = typeof<float32> then ValueSome(Prim Float32)
    elif t = typeof<float> then ValueSome(Prim Float64)
    else ValueNone

/// The kind a layout declares for a field of type `t` (TaggedValueAttribute).
let private fieldKind (declaresValue: bool) (t: Type) : Js.IR.Types.ValueKind =
    if declaresValue then Js.IR.Types.ValueKind.Value
    elif t = typeof<float> || t = typeof<float32> then Js.IR.Types.ValueKind.Float
    else Js.IR.Types.ValueKind.Int

type private LayoutWork =
    | VisitType of Type
    | VisitStruct of Type
    | FinishArray
    | FinishStruct of Type * (string * Type * Js.IR.Types.ValueKind) array

let private resolveLayout root =
    let work = Collections.Generic.Stack<LayoutWork>()
    let results = Collections.Generic.Stack<LayoutType>()
    let active = Collections.Generic.HashSet<Type>()
    work.Push root
    while work.Count > 0 do
        match work.Pop() with
        | VisitType t ->
            match primitiveLayout t with
            | ValueSome layout -> results.Push layout
            | ValueNone when t.IsArray ->
                work.Push FinishArray
                work.Push(VisitType(t.GetElementType()))
            | ValueNone when FSharpType.IsRecord t || (t.IsValueType && not t.IsPrimitive) ->
                work.Push(VisitStruct t)
            | ValueNone -> failwithf "Unsupported type for layout: %s" t.FullName
        | VisitStruct t ->
            match layoutCache.TryGetValue t with
            | true, layout -> results.Push(Struct layout)
            | _ ->
                if not (active.Add t) then
                    failwithf "Recursive type has no finite reflected layout: %s" t.FullName
                let fields =
                    if FSharpType.IsRecord t then
                        FSharpType.GetRecordFields t
                        |> Array.map (fun p -> p.Name, p.PropertyType, fieldKind (p.IsDefined(typeof<TaggedValueAttribute>, false)) p.PropertyType)
                    else
                        t.GetFields(BindingFlags.Public ||| BindingFlags.Instance)
                        |> Array.map (fun f -> f.Name, f.FieldType, fieldKind (f.IsDefined(typeof<TaggedValueAttribute>, false)) f.FieldType)
                work.Push(FinishStruct(t, fields))
                for i = fields.Length - 1 downto 0 do
                    let _, ty, _ = fields.[i]
                    work.Push(VisitType ty)
        | FinishArray -> results.Push(Array(results.Pop()))
        | FinishStruct(t, fields) ->
            let mutable layouts = []
            for i = fields.Length - 1 downto 0 do
                let name, _, kind = fields.[i]
                layouts <- (name, results.Pop(), kind) :: layouts
            active.Remove t |> ignore
            results.Push(Struct(layoutCache.GetOrAdd(t, computeLayout t.Name layouts)))
    results.Pop()

/// Convert .NET type to LayoutType.
let typeToLayout t =
    match primitiveLayout t with
    | ValueSome layout -> layout
    | ValueNone -> resolveLayout (VisitType t)

/// Get struct layout from .NET type (cached).
let getStructLayout t =
    match layoutCache.TryGetValue t with
    | true, layout -> layout
    | _ ->
        match resolveLayout (VisitStruct t) with
        | Struct layout -> layout
        | _ -> invalidOp "Expected a reflected struct layout"

// ============================================================================
// Built-in struct definitions for JS engine
// ============================================================================
