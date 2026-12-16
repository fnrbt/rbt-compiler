/// RAW OVERLAY RECORDS: a record type that is a typed view of raw memory, not a heap value.
///
/// A record marked `[<RawOverlay>]` (an attribute class of that simple name, in any namespace) is
/// never allocated. Its value is a raw 64-bit address (an integer shape, never a GC root), which
/// comes from the overlay constructor: an intrinsic stub `[<CompilerIntrinsic("struct_at")>]`
/// (TypedLower.tryIntrinsicBuiltin) whose call the front end lowers to its address argument. Reading a field is a raw load at `address + offset` of
/// the field's width; writing one is a raw store. Typical use is a device register block, a
/// hardware descriptor, or a message in a shared buffer:
///
///     [<Struct; RawOverlay>]
///     type Desc = { mutable Addr: int64; mutable Len: int; [<Bits 4>] mutable Kind: int; [<Bits 1>] mutable Valid: int }
///     let mutable d = structAt<Desc> addr
///     d.Len <- 512                     // 4-byte store at addr + 8
///
/// LAYOUT. Fields are laid out in declaration order with natural alignment. The width of a field
/// comes from its type: byte / sbyte / bool 1, int16 / uint16 / char 2, int / uint32 4,
/// int64 / uint64 / nativeint / unativeint / float 8.
///
/// BITFIELDS. A field marked `[<Bits N>]` (1 <= N <= 32, an integer or bool field) takes N bits of
/// a 32-bit container, from bit 0 up. Adjacent bitfields share a container; a bitfield that does
/// not fit in the open one starts a new 4-byte-aligned container, and so does the first bitfield
/// after a plain field. A plain field after a bitfield starts after the open container. A read is
/// `(load32 >>> bitOffset) &&& mask`; a write is a read-modify-write of the 32-bit container that
/// keeps the other bits.
///
/// The same layout rules as fsc's [<Struct>] records, so the hosts can share definitions. A host
/// whose dialect treats every `[<Struct>]` record as an overlay sets `structRecordsAreOverlays`.
module Rbt.Compiler.FSharpFrontend.RawOverlay

open System
open FSharp.Compiler.Symbols
open Js.IR
open Js.IR.Types
open Rbt.Compiler.FSharpFrontend.LayoutShapes
open Rbt.Compiler.FSharpFrontend.LayoutEmit

module HL = Js.IR.HighLang

/// Simple names of the attribute classes that mark a record as an overlay.
let mutable overlayAttributeNames : Set<string> = Set.ofList [ "RawOverlayAttribute" ]

/// Dialect knob: treat every `[<Struct>]` F# record as an overlay. Off by default: an ordinary
/// struct record keeps value semantics.
let mutable structRecordsAreOverlays = false

/// Simple names of the attribute classes whose single int argument makes a field a bitfield.
let mutable bitsAttributeNames : Set<string> = Set.ofList [ "BitsAttribute" ]

/// Intrinsic names that make an overlay from an address: `structAt<'T> (addr) : 'T`.
let mutable constructorIntrinsics : Set<string> = Set.ofList [ "struct_at" ]

/// Intrinsic names that give an overlay type's size in bytes: `overlaySizeOf<'T> () : int`.
let mutable sizeIntrinsics : Set<string> = Set.ofList [ "overlay_size_of" ]

/// One field of an overlay: its byte offset, its width in bytes (4 for a bitfield: the
/// container), and for a bitfield its bit offset and bit width (BitWidth 0: a plain field).
type OverlayField =
    { Name: string
      Offset: int
      Width: int
      BitOffset: int
      BitWidth: int
      /// A bool field: a plain read is normalized to 0 / 1.
      IsBool: bool }

/// The layout of fields given in declaration order as (name, byte width, bits).
let computeLayout (fields: (string * int * int option) list) : OverlayField list =
    let alignUp n a = (n + a - 1) / a * a
    let mutable off = 0 // the next free byte, or the open container's offset while bitAccum > 0
    let mutable bitAccum = 0
    [ for name, width, bits in fields do
        match bits with
        | Some n ->
            if n < 1 || n > 32 then failwithf "raw overlay: field '%s' has [<Bits %d>]; 1 to 32 bits fit a container" name n
            if bitAccum > 0 && bitAccum + n > 32 then
                off <- alignUp (off + 4) 4
                bitAccum <- 0
            elif bitAccum = 0 then
                off <- alignUp off 4
            yield { Name = name; Offset = off; Width = 4; BitOffset = bitAccum; BitWidth = n; IsBool = false }
            bitAccum <- bitAccum + n
        | None ->
            if bitAccum > 0 then
                off <- off + 4
                bitAccum <- 0
            let at = alignUp off width
            yield { Name = name; Offset = at; Width = width; BitOffset = 0; BitWidth = 0; IsBool = false }
            off <- at + width ]

/// The size of a layout in bytes (the end of its last field or container; no tail padding).
let layoutSize (layout: OverlayField list) =
    layout |> List.fold (fun acc f -> max acc (f.Offset + f.Width)) 0

let private simpleName (a: FSharpAttribute) =
    try a.AttributeType.CompiledName with _ -> ""

let private hasStructAttribute (ent: FSharpEntity) =
    try
        ent.Attributes
        |> Seq.exists (fun a -> (try a.AttributeType.FullName with _ -> "") = "Microsoft.FSharp.Core.StructAttribute")
    with _ -> false

/// Is this record type an overlay?
let isOverlayEntity (ent: FSharpEntity) =
    ent.IsFSharpRecord
    && (try ent.Attributes |> Seq.exists (fun a -> overlayAttributeNames.Contains(simpleName a)) with _ -> false
        || (structRecordsAreOverlays && (ent.IsValueType || hasStructAttribute ent)))

let isOverlayType (ty: FSharpType) =
    let ty = ty.StripAbbreviations()
    ty.HasTypeDefinition && isOverlayEntity ty.TypeDefinition

/// The value of an overlay: its address.
let overlayShape = IntValue(W64, Unsigned)

let private bitsOf (f: FSharpField) =
    let pick (attrs: seq<FSharpAttribute>) =
        attrs
        |> Seq.tryPick (fun a ->
            if bitsAttributeNames.Contains(simpleName a) then
                match List.ofSeq a.ConstructorArguments with
                | [ (_, (:? int as n)) ] -> Some n
                | _ -> failwithf "raw overlay: field '%s': the bits attribute takes one int literal" f.Name
            else None)
    match (try pick f.PropertyAttributes with _ -> None) with
    | Some n -> Some n
    | None -> try pick f.FieldAttributes with _ -> None

/// FSharp.Core's unit-of-measure forms of the primitives (`int64<kva>`, `float<m>`, `int<bufh>`)
/// are measure-annotated abbreviations. FCS keeps them as entities of their own (`int64`1`), and
/// StripAbbreviations does not remove them. Units are erased at run time, so each one takes the
/// shape of the primitive it annotates.
let measureAnnotatedPrimitive (fullName: string) =
    let name = match fullName.IndexOf '`' with -1 -> fullName | i -> fullName.Substring(0, i)
    match name with
    | "Microsoft.FSharp.Core.sbyte" | "Microsoft.FSharp.Core.int8" -> Some "System.SByte"
    | "Microsoft.FSharp.Core.byte" | "Microsoft.FSharp.Core.uint8" -> Some "System.Byte"
    | "Microsoft.FSharp.Core.int16" -> Some "System.Int16"
    | "Microsoft.FSharp.Core.uint16" -> Some "System.UInt16"
    | "Microsoft.FSharp.Core.int" | "Microsoft.FSharp.Core.int32" -> Some "System.Int32"
    | "Microsoft.FSharp.Core.uint" | "Microsoft.FSharp.Core.uint32" -> Some "System.UInt32"
    | "Microsoft.FSharp.Core.int64" -> Some "System.Int64"
    | "Microsoft.FSharp.Core.uint64" -> Some "System.UInt64"
    | "Microsoft.FSharp.Core.nativeint" -> Some "System.IntPtr"
    | "Microsoft.FSharp.Core.unativeint" -> Some "System.UIntPtr"
    | "Microsoft.FSharp.Core.float" -> Some "System.Double"
    | "Microsoft.FSharp.Core.float32" -> Some "System.Single"
    | "Microsoft.FSharp.Core.decimal" -> Some "System.Decimal"
    | _ -> None

/// Byte width of an overlay field, and whether it is a bool.
let private fieldWidth (ownerName: string) (f: FSharpField) =
    let ty = f.FieldType.StripAbbreviations()
    let name = if ty.HasTypeDefinition then (try ty.TypeDefinition.FullName with _ -> "") else ""
    let name = measureAnnotatedPrimitive name |> Option.defaultValue name   // int<sid>, int64<kva>, ...
    match name with
    | "System.Byte" | "System.SByte" -> 1, false
    | "System.Boolean" -> 1, true
    | "System.Int16" | "System.UInt16" | "System.Char" -> 2, false
    | "System.Int32" | "System.UInt32" -> 4, false
    | "System.Int64" | "System.UInt64" | "System.IntPtr" | "System.UIntPtr" | "System.Double" -> 8, false
    | _ ->
        failwithf "raw overlay %s: field '%s' has type %s; an overlay field is an integer, bool, char or float"
            ownerName f.Name (if name = "" then (try ty.Format(FSharpDisplayContext.Empty) with _ -> "?") else name)

/// The layout of an overlay record type, by field name. Not cached: a host that compiles many
/// times (a JIT) may see a type of the same name change between compilations.
let layoutOf (ent: FSharpEntity) : Map<string, OverlayField> =
    let key = try ent.FullName with _ -> ent.CompiledName
    let fields = ent.FSharpFields |> Seq.filter (fun f -> not f.IsStatic) |> List.ofSeq
    let described =
        fields
        |> List.map (fun f ->
            let width, isBool = fieldWidth key f
            let bits = bitsOf f
            if bits.IsSome && (try f.FieldType.StripAbbreviations().TypeDefinition.FullName = "System.Double" with _ -> false) then
                failwithf "raw overlay %s: field '%s': a float cannot be a bitfield" key f.Name
            (f.Name, width, bits), isBool)
    List.map2 (fun (field: OverlayField) (_, isBool) -> { field with IsBool = isBool && field.BitWidth = 0 })
        (computeLayout (described |> List.map fst)) described
    |> List.map (fun f -> f.Name, f)
    |> Map.ofList

/// The size in bytes of an overlay record type: the end of its last field or bitfield
/// container (layoutSize; no tail padding).
let sizeOf (ent: FSharpEntity) =
    layoutOf ent |> Map.toList |> List.map snd |> layoutSize

let private widthOfBytes =
    function
    | 1 -> W8
    | 2 -> W16
    | 4 -> W32
    | _ -> W64

let mutable private counter = 0

let private freshInt (prefix: string) =
    counter <- counter + 1
    Js.IR.Ident.src (sprintf "__overlay_%s_%d" prefix counter) |> Js.IR.Ident.withKind ValueKind.Int

let private fieldAddress (address: HL.Expr) (field: OverlayField) =
    if field.Offset = 0 then address else HL.Op(IAdd W64, [ address; intLit (int64 field.Offset) ])

let private containerMask (field: OverlayField) =
    let ones = if field.BitWidth = 32 then 0xFFFFFFFFL else (1L <<< field.BitWidth) - 1L
    ones <<< field.BitOffset

/// Read `field` of the overlay at `address` (a raw 64-bit address), as a value of `shape`.
let load (shape: ValueShape) (address: HL.Expr) (field: OverlayField) : HL.Expr =
    let at = fieldAddress address field
    if field.BitWidth = 0 then
        match shape with
        | RawFloat64Value -> HL.Load(W64, LoadKind.stated ValueKind.Float, at)
        | _ ->
            let raw = HL.Load(widthOfBytes field.Width, LoadKind.stated ValueKind.Int, at)
            let width = widthOfBytes field.Width
            let exact =
                match width with
                | W8 -> zeroExtend8 raw
                | W16 -> zeroExtend16 raw
                | W32 -> zeroExtend32 raw
                | W64 -> raw
            if field.IsBool then HL.Op(ICmp(W64, Ne), [ exact; intLit 0L ])
            else convertIntegerRawToShape shape exact
    else
        let word = zeroExtend32 (HL.Load(W32, LoadKind.stated ValueKind.Int, at))
        let shifted = if field.BitOffset = 0 then word else HL.Op(IShrU W64, [ word; intLit (int64 field.BitOffset) ])
        let bits = HL.Op(IAnd W64, [ shifted; intLit (containerMask field >>> field.BitOffset) ])
        convertIntegerRawToShape shape bits

/// Write `value` (of `shape`) to `field` of the overlay at `address`. The result is the store's.
let store (shape: ValueShape) (address: HL.Expr) (field: OverlayField) (value: HL.Expr) : HL.Expr =
    if field.BitWidth = 0 then
        let width = match shape with RawFloat64Value -> W64 | _ -> widthOfBytes field.Width
        HL.Store(width, fieldAddress address field, value)
    else
        // The address and the value are each evaluated once, in source order.
        let addrId = freshInt "addr"
        let valueId = freshInt "value"
        let mask = containerMask field
        let old = HL.Load(W32, LoadKind.stated ValueKind.Int, HL.Var addrId)
        let kept = HL.Op(IAnd W64, [ old; intLit (~~~mask &&& 0xFFFFFFFFL) ])
        let placed =
            let raw = coerceIntExpr W64 (HL.Var valueId) shape
            let shifted = if field.BitOffset = 0 then raw else HL.Op(IShl W64, [ raw; intLit (int64 field.BitOffset) ])
            HL.Op(IAnd W64, [ shifted; intLit mask ])
        HL.Let(
            [ addrId ], fieldAddress address field,
            HL.Let(
                [ valueId ], value,
                HL.Store(W32, HL.Var addrId, HL.Op(IOr W64, [ kept; placed ]))))
