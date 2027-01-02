/// T3: typed lowering skeleton. FSharpExpr (the FCS TYPED tree) -> HighLang.
///
/// The point of this file is `shapeOfFSharpType`: every expression node carries a real
/// `FSharpExpr.Type`, so shapes are READ off the checker instead of being inferred by the
/// legacy 43-case fixpoint (Program.fs `inferExprShape`, ~996 lines, iteration limit 4).
///
/// This is the front-end of every path (Program.fs `buildHighLangEntry`, `buildTypedWholeFile`).
///
/// Anything not handled raises `failwithf "typed-lower: unsupported ..."` - there are NO silent
/// fallbacks, because a silent fallback is exactly the bug factory this migration exists to
/// kill. JS_FSHARP_TYPED_COLLECT_GAPS=1 lists every unsupported construct reachable from an
/// entry in one run instead of stopping at the first.
///
/// Beyond the scalar/aggregate/intrinsic core this file lowers: exceptions (try/with,
/// try/finally, failwith/raise/reraise, `:? T` on an exception - see EXCEPTION VALUES), classes
/// with a primary constructor (see Classes), `lazy`, ref cells (see CELLS), closures and
/// module-level values that hold raw scalars (see CAPTURES, MODULE-LEVEL VALUES), structural
/// equality / comparison (see STRUCTURAL EQUALITY AND COMPARISON), Set and Map (see SETS AND
/// MAPS), structural `hash` and identity `PhysicalHash` (see HASHING), and `sprintf` /
/// `failwithf` (see PRINTF).
///
/// The whole lowering runs in LayoutEmit's exact-integer mode: every F# integer type keeps
/// every bit in every container (LayoutEmit: EXACT INTEGERS).
module Rbt.Compiler.FSharpFrontend.TypedLower

open System
open System.Collections.Generic
open FSharp.Compiler.Symbols
open FSharp.Compiler.Symbols.FSharpExprPatterns
open Js.IR
open Js.IR.Types
open Rbt.Compiler.FSharpFrontend
open Rbt.Compiler.FSharpFrontend.LayoutShapes
open Rbt.Compiler.FSharpFrontend.LayoutEmit
open Rbt.Compiler.FSharpFrontend.LayoutIntrinsics

module HL = Js.IR.HighLang
module Ops = Js.FSharpBackend.Ops
module StringOps = Js.FSharpBackend.StringOps
module FieldOps = Js.FSharpBackend.FieldOps

/// The source paths of the corpus currently being compiled (Program.fs `setFSharpSources`).
let mutable private sourcePaths: string list = []

let setSourcePaths (paths: string list) = sourcePaths <- paths
let getSourcePaths () = sourcePaths

let mutable private jsInteropUsed = false
let usedJsInterop () = jsInteropUsed

/// Host-configurable hooks so the F# frontend stays decoupled from host-specific schemas/modules.
let mutable sharedJsObjectAttributeNames : Set<string> = Set.ofList [ "Browser.SharedJsObjectAttribute" ]
let mutable jsInteropModuleNames : Set<string> = Set.ofList [ "Browser.JsInterop" ]
let mutable customNativeLowerer : string -> HL.Expr list -> HL.Expr option = fun _ _ -> None

// ---------------------------------------------------------------------------
// shapeOfFSharpType : FSharpType -> ValueShape
//
// This single function replaces the legacy shape-inference layer. Element types are
// EXACT everywhere: 'a list -> ListValue elem, 'a[] -> ArrayValue elem,
// Map<k,v> -> TypedMapValue(k,v) (never the untyped MapValue).
// ---------------------------------------------------------------------------

/// bool and unit both lower to a 32-bit int, matching the legacy lattice
/// (Program.fs: `isBoolType || isUnitType -> int32Shape`).
let private int32Shape = IntValue(W32, Signed)

let private intShapeOf (fullName: string) =
    match fullName with
    | "System.SByte" -> Some(IntValue(W8, Signed))
    | "System.Byte" -> Some(IntValue(W8, Unsigned))
    | "System.Int16" -> Some(IntValue(W16, Signed))
    | "System.UInt16" -> Some(IntValue(W16, Unsigned))
    | "System.Int32" -> Some(IntValue(W32, Signed))
    | "System.UInt32" -> Some(IntValue(W32, Unsigned))
    | "System.Int64" -> Some(IntValue(W64, Signed))
    | "System.UInt64" -> Some(IntValue(W64, Unsigned))
    | "System.IntPtr" -> Some(IntValue(W64, Signed))
    | "System.UIntPtr" -> Some(IntValue(W64, Unsigned))
    | _ -> None

let private floatShape () =
    RawFloat64Value

/// FSharp.Core's unit-of-measure forms of the primitives: see RawOverlay.measureAnnotatedPrimitive.
let private measureAnnotatedPrimitive (fullName: string) = RawOverlay.measureAnnotatedPrimitive fullName

/// A float literal: its raw bits.
let private floatLit (value: float) =
    rawFloat64BitsLit value

/// A structural key for a fully-instantiated type. Two instantiations with the same key compile
/// to the same code, so they share a specialization. It is NOT the ValueShape: `bool` and `int`
/// have the same shape but are different types to the checker (overload resolution, printf),
/// so they are not merged.
let private typeKey (ty: FSharpType) : string =
    let output = Text.StringBuilder()
    let work = Stack<Choice<FSharpType, string>>()
    let text (s: string) = output.Append(s) |> ignore
    let group prefix suffix separator (t: FSharpType) (names: string array option) =
        text prefix
        work.Push(Choice2Of2 suffix)
        let args = t.GenericArguments
        let count = match names with Some ns -> min ns.Length args.Count | None -> args.Count
        for i = count - 1 downto 0 do
            work.Push(Choice1Of2 args[i])
            match names with Some ns -> work.Push(Choice2Of2(ns[i] + ":")) | None -> ()
            if i <> 0 then work.Push(Choice2Of2 separator)
    work.Push(Choice1Of2 ty)
    while work.Count <> 0 do
        match work.Pop() with
        | Choice2Of2 s -> text s
        | Choice1Of2 raw ->
            let t = raw.StripAbbreviations()
            if t.IsGenericParameter then text "'"; text t.GenericParameter.Name
            elif t.IsFunctionType then group "(" ")" "->" t None
            elif t.IsTupleType || t.IsStructTupleType then group "(" ")" "*" t None
            elif t.IsAnonRecordType then group "{" "}" ";" t (Some t.AnonRecordTypeDetails.SortedFieldNames)
            elif t.HasTypeDefinition then
                text (try t.TypeDefinition.FullName with _ -> t.TypeDefinition.CompiledName)
                if t.GenericArguments.Count <> 0 then group "<" ">" "," t None
            else text "?"
    output.ToString()

/// The checker type behind each NOMINAL shape (record / union / class / Choice), recorded when
/// the shape is taken. Structural equality, comparison and the Set / Map order are generated from
/// shapes - that is what the shared emitters hand over - and need the fields, which only the type
/// has. A generic union's shape carries its instantiation in the name, so two instantiations are
/// two entries.
let private nominalTypes = Dictionary<ValueShape, FSharpType>(shapeComparer)

let private rememberNominal (ty: FSharpType) (shape: ValueShape) : ValueShape =
    if not (nominalTypes.ContainsKey shape) then nominalTypes[shape] <- ty
    shape

type private ShapePlan =
    | KnownShape of ValueShape
    | ShapeChildren of FSharpType list * (ValueShape list -> ValueShape)

let private planShape (raw: FSharpType) =
    let ty = raw.StripAbbreviations()
    let args build =
        let children = List.ofSeq ty.GenericArguments
        if children.IsEmpty then KnownShape(build []) else ShapeChildren(children, build)
    let unary wrap = args (function first :: _ -> wrap first | [] -> wrap UnknownValue)
    if ty.IsGenericParameter then KnownShape UnknownValue
    elif ty.IsFunctionType then
        // The return is read first, then the domains from innermost to outermost.
        let mutable domains = []
        let mutable result = ty
        while result.IsFunctionType do
            let parts = result.GenericArguments
            domains <- parts[0] :: domains
            result <- parts[1].StripAbbreviations()
        ShapeChildren(result :: domains, fun shapes -> FunctionValue(List.rev shapes.Tail, shapes.Head))
    elif ty.IsTupleType || ty.IsStructTupleType then args TupleValue
    elif ty.IsAnonRecordType then
        let names = List.ofSeq ty.AnonRecordTypeDetails.SortedFieldNames
        args (fun shapes -> AnonRecordValue(List.zip (List.truncate shapes.Length names) shapes))
    elif not ty.HasTypeDefinition then KnownShape UnknownValue
    else
    let ent = ty.TypeDefinition
    let fullName =
        try ent.FullName
        with _ -> ent.CompiledName
    let fullName = measureAnnotatedPrimitive fullName |> Option.defaultValue fullName

    if ent.IsByRef then
        if ty.GenericArguments.Count = 1 then
            ShapeChildren([ ty.GenericArguments[0] ], function
                | [ inner ] when isSpanLikeShape inner -> inner
                | _ -> UnknownValue)
        else KnownShape UnknownValue
    elif ent.IsArrayType then
        match ent.ArrayRank with
        | 1 -> unary ArrayValue
        | 2 -> unary Array2DValue
        | n -> failwithf "typed-lower: unsupported array rank %d" n
    else

    match intShapeOf fullName with
    | Some shape -> KnownShape shape
    | None ->

    match fullName with
    | "System.Double" | "System.Single" -> KnownShape(floatShape ())
    | "System.String" -> KnownShape(StringValue)
    | "System.Char" -> KnownShape(CharValue)
    // The legacy lattice has no Bool/Unit case: both are 32-bit ints.
    | "System.Boolean" | "System.Void" | "Microsoft.FSharp.Core.Unit" -> KnownShape(int32Shape)
    | "Microsoft.FSharp.Core.FSharpOption`1" -> unary OptionValue
    | "Microsoft.FSharp.Core.FSharpValueOption`1" -> unary ValueOptionValue
    | "Microsoft.FSharp.Core.FSharpResult`2" ->
        args (function
            | ok :: err :: _ -> ResultValue(ok, err)
            | _ -> ResultValue(UnknownValue, UnknownValue))
    | "Microsoft.FSharp.Core.FSharpChoice`2"
    | "Microsoft.FSharp.Core.FSharpChoice`3"
    | "Microsoft.FSharp.Core.FSharpChoice`4"
    | "Microsoft.FSharp.Core.FSharpChoice`5" -> args (ChoiceValue >> rememberNominal ty)
    | "System.Lazy`1" | "Microsoft.FSharp.Control.Lazy`1" -> unary LazyValue
    | "Microsoft.FSharp.Collections.FSharpList`1" -> unary ListValue
    | "Microsoft.FSharp.Collections.FSharpMap`2" ->
        // Exact key/value types: the untyped MapValue is never produced here.
        args (function
            | k :: v :: _ -> TypedMapValue(k, v)
            | _ -> MapValue)
    // An F# Set is a balanced tree, as a Map is (see SETS AND MAPS).
    | "Microsoft.FSharp.Collections.FSharpSet`1" -> unary TypedSetValue
    | "System.Collections.Generic.List`1" -> unary ResizeArrayValue
    | "System.Collections.Generic.Dictionary`2"
    | "System.Collections.Generic.IDictionary`2"
    | "System.Collections.Generic.IReadOnlyDictionary`2"
    | "System.Collections.Concurrent.ConcurrentDictionary`2" ->
        args (function
            | k :: v :: _ -> DictionaryValue(k, v)
            | _ -> DictionaryValue(UnknownValue, UnknownValue))
    | "System.Collections.Generic.HashSet`1" -> unary HashSetValue
    | "System.Collections.Generic.Stack`1" -> unary StackValue
    | "System.Span`1" -> unary SpanValue
    | "System.ReadOnlySpan`1" -> unary ReadOnlySpanValue
    | "System.Memory`1" -> unary MemoryValue
    | "System.ReadOnlyMemory`1" -> unary ReadOnlyMemoryValue
    // A bare `seq<'T>` / IEnumerable (after StripAbbreviations `seq` IS IEnumerable`1) is
    // represented as a CONS LIST, because the Seq module's transforming emitters (Seq.map, mapi,
    // filter, choose, ...) all build cons lists, and op_Range / the list-comprehension desugaring
    // do too. An array-backed value can be consumed directly where its shape is known. An
    // escaping coercion to seq is refused: a cons-list snapshot would lose the live view of
    // the array. IReadOnlyList/ICollection keep their indexed (ResizeArray) representation.
    | "System.Collections.Generic.IReadOnlyList`1"
    | "System.Collections.Generic.ICollection`1" -> unary ResizeArrayValue
    | "System.Collections.Generic.IEnumerable`1"
    | "Microsoft.FSharp.Collections.seq`1" -> unary ListValue
    // `d.Keys` / `d.Values`: a snapshot, as a cons list (see the instance members).
    | "System.Collections.Generic.Dictionary`2.KeyCollection" ->
        args (function k :: _ -> ListValue k | [] -> ListValue UnknownValue)
    | "System.Collections.Generic.Dictionary`2.ValueCollection" ->
        args (function [ _; v ] -> ListValue v | _ -> ListValue UnknownValue)
    | "System.Text.StringBuilder" -> KnownShape(StringBuilderValue)
    | "System.IO.MemoryStream" -> KnownShape(MemoryStreamValue)
    | "System.Reflection.Assembly" -> KnownShape(AssemblyValue)
    | "System.IO.Compression.DeflateStream"
    | "System.IO.Compression.GZipStream"
    | "System.IO.Compression.ZLibStream"
    | "System.IO.Compression.BrotliStream" -> KnownShape(CompressionStreamValue)
    // The only producer of a bare `Stream` this pipeline models is
    // Assembly.GetManifestResourceStream (the embedded UCD table).
    | "System.IO.Stream"
    | "System.IO.UnmanagedMemoryStream" -> KnownShape(ResourceStreamValue)
    | _ ->

    if ent.IsEnum then KnownShape(EnumValue fullName)
    // A raw overlay record is its address (RawOverlay.fs), never a heap value.
    elif RawOverlay.isOverlayEntity ent then KnownShape RawOverlay.overlayShape
    elif ent.IsFSharpRecord then
        args (function
            | [] -> RecordValue fullName |> rememberNominal ty
            | _ ->
                // GenericRecordValue carries the type-argument NAMES in the legacy lattice; here they
                // are the type KEYS, so each instantiation is its own shape.
                GenericRecordValue(fullName, ty.GenericArguments |> Seq.map typeKey |> List.ofSeq)
                |> rememberNominal ty)
    elif ent.IsFSharpUnion then
        // The instantiation is part of the shape: `Tree<int>` and `Tree<string>` have different
        // payload layouts and different equality.
        KnownShape(UnionValue(if Seq.isEmpty ty.GenericArguments then fullName else typeKey ty) |> rememberNominal ty)
    elif ent.IsValueType || ent.IsClass || ent.IsInterface then args (fun xs -> ClassValue(fullName, xs) |> rememberNominal ty)
    else KnownShape UnknownValue

let shapeOfFSharpType (ty: FSharpType) : ValueShape =
    match planShape ty with
    | KnownShape shape -> shape
    | ShapeChildren(children, build) ->
        let work = Stack<Choice<FSharpType, int * (ValueShape list -> ValueShape)>>()
        let values = Stack<ValueShape>()
        let schedule children build =
            work.Push(Choice2Of2(List.length children, build))
            for t in List.rev children do work.Push(Choice1Of2 t)
        schedule children build
        while work.Count <> 0 do
            match work.Pop() with
            | Choice1Of2 t ->
                match planShape t with
                | KnownShape shape -> values.Push shape
                | ShapeChildren(ts, finish) -> schedule ts finish
            | Choice2Of2(count, finish) ->
                let mutable shapes = []
                for _ = 1 to count do shapes <- values.Pop() :: shapes
                values.Push(finish shapes)
        values.Pop()

// ---------------------------------------------------------------------------
// Identifiers
// ---------------------------------------------------------------------------

// NOTE on Ident: `Ident = string * int` and `Ident.gen name` is NOT fresh - it just tags the
// name with namespace 1, so two calls with the same name collide. Uniqueness has to come from
// the NAME, exactly as the legacy front-end does it (Program.fs:4065 freshIdent).
let mutable private freshCounter = 0

// ---------------------------------------------------------------------------
// [<NoAlloc>] functions
// ---------------------------------------------------------------------------
// A function marked with an attribute named here (simple name, any namespace) must not allocate
// or reach a safepoint. The front end only records WHICH functions are marked; the check is the
// backend's (IrVerify.noAllocationPass over LowIR, run by the AOT front door). The record holds
// the HighLang names of the marked specializations and of every function created while lowering
// one (its lambdas, local functions and lowering helpers), so a closure defined inside a NoAlloc
// function is checked as part of it.

/// Attribute names that mark a function NoAlloc.
let mutable noAllocAttributeNames : Set<string> = Set.ofList [ "NoAllocAttribute" ]

/// Attribute names that mark a function non-preemptible (no safe-point preemption polls emitted).
let mutable noPreemptAttributeNames : Set<string> = Set.ofList [ "NoPreemptAttribute" ]

/// Attribute names that mark a function as a heap-independent System V AMD64 export.
let mutable noAllocSysVAttributeNames : Set<string> = Set.ofList [ "NoAllocSysVAttribute" ]

/// Attribute names that mark a parameter for guaranteed lambda inlining (`[<InlineIfLambda>]`).
let mutable inlineIfLambdaAttributeNames : Set<string> = Set.ofList [ "InlineIfLambdaAttribute" ]

/// Attribute names marking spinlock acquire / release / forbidden-under-spinlock functions.
let mutable spinLockAcquireAttributeNames : Set<string> = Set.ofList [ "SpinLockAcquireAttribute" ]
let mutable spinLockReleaseAttributeNames : Set<string> = Set.ofList [ "SpinLockReleaseAttribute" ]
let mutable spinLockForbidAttributeNames  : Set<string> = Set.ofList [ "SpinLockForbidAttribute" ]

/// When true (set by `--verify-spinlocks`), also treat conventional kernel lock/forbid
/// function names (`spinLockK`, `spinUnlockK`, `yieldProc`, `syncUntil`, `gcCollect`) as
/// spinlock markers even without attributes.
let mutable verifyKnownSpinLockNames : bool = false

let private knownSpinLockAcquireNames = Set.ofList [ "spinLockK"; "spinLockIrq"; "spinLockAcquire" ]
let private knownSpinLockReleaseNames = Set.ofList [ "spinUnlockK"; "spinUnlockIrq"; "spinLockRelease" ]
let private knownSpinLockForbidNames  = Set.ofList [ "yieldProc"; "syncUntil"; "gcCollect" ]

let private noAllocNames = HashSet<string>()
let private noPreemptNames = HashSet<string>()
let private spinLockAcquireNames = HashSet<string>()
let private spinLockReleaseNames = HashSet<string>()
let private spinLockForbidNames = HashSet<string>()
let private sharedContinuations = HashSet<string>()
let private exportInternalNames = HashSet<string>()
let private noAllocSysVSpecs = ResizeArray<Js.Asm.AotObject.NoAllocSysVSpec>()
let mutable private noAllocActive = false
let mutable private noPreemptActive = false

/// Verified `[<NoAllocSysV>]` exports from the last `buildEntryMain`.
let noAllocSysVExports () : Js.Asm.AotObject.NoAllocSysVSpec list = List.ofSeq noAllocSysVSpecs

let private tryGetNoAllocSysVName (mfv: FSharpMemberOrFunctionOrValue) : string option =
    try
        mfv.Attributes
        |> Seq.tryPick (fun a ->
            if noAllocSysVAttributeNames.Contains a.AttributeType.CompiledName then
                if a.ConstructorArguments.Count = 1 then
                    match snd a.ConstructorArguments.[0] with
                    | :? string as s when s.Length > 0 -> Some s
                    | _ -> failwithf "typed-lower: [<NoAllocSysV>] on '%s' requires a non-empty string export name" mfv.DisplayName
                elif a.ConstructorArguments.Count = 0 then
                    Some mfv.CompiledName
                else
                    failwithf "typed-lower: [<NoAllocSysV>] on '%s' accepts 0 or 1 string argument" mfv.DisplayName
            else None)
    with
    | :? System.Exception as ex when ex.Message.StartsWith "typed-lower:" -> reraise ()
    | _ -> None

let private classifySysVScalar (context: string) (allowVoid: bool) (ty: FSharpType) : Js.Asm.AotObject.SysVScalarKind =
    let t = try ty.StripAbbreviations() with _ -> ty
    if t.IsGenericParameter || t.IsFunctionType || t.IsTupleType || t.IsStructTupleType || t.IsAnonRecordType || not t.HasTypeDefinition then
        failwithf "typed-lower: [<NoAllocSysV>] %s has non-scalar type '%s'" context (typeKey t)
    let ent = t.TypeDefinition
    let fullName = try ent.FullName with _ -> ent.CompiledName
    let fullName = measureAnnotatedPrimitive fullName |> Option.defaultValue fullName
    match fullName with
    | "System.Double" -> Js.Asm.AotObject.SysVFloat64
    | "System.SByte" | "System.Byte" | "System.Int16" | "System.UInt16"
    | "System.Int32" | "System.UInt32" | "System.Int64" | "System.UInt64"
    | "System.Boolean" | "System.IntPtr" | "System.UIntPtr" -> Js.Asm.AotObject.SysVInt64
    | "Microsoft.FSharp.Core.Unit" when allowVoid -> Js.Asm.AotObject.SysVVoid
    | _ -> failwithf "typed-lower: [<NoAllocSysV>] %s has unsupported non-scalar type '%s'" context fullName

/// Shared-library entries use ordinary RBT functions (including allocation), with a
/// target ABI adapter at the boundary. Private adapters can be taken as callbacks.
type NativeExportSpec =
    { InternalLabel: string
      ExportName: string
      Public: bool
      Abi: string
      ParamKinds: string list
      RetKind: string }

let private nativeSpecs = ResizeArray<NativeExportSpec>()
let nativeExports () : NativeExportSpec list = List.ofSeq nativeSpecs

let private nativeKind (owner: string) (ty: FSharpType) =
    let t = ty.StripAbbreviations()
    let unsupported () =
        failwithf "typed-lower: native entry '%s' has unsupported ABI type '%s'" owner (typeKey t)
    if not t.HasTypeDefinition then unsupported () else
    let name = t.TypeDefinition.TryFullName |> Option.defaultValue t.TypeDefinition.CompiledName
    match measureAnnotatedPrimitive name |> Option.defaultValue name with
    | "System.SByte" -> "i8"
    | "System.Boolean" | "System.Byte" -> "u8"
    | "System.Int16" -> "i16"
    | "System.UInt16" | "System.Char" -> "u16"
    | "System.Int32" -> "i32"
    | "System.UInt32" -> "u32"
    | "System.Int64" | "System.IntPtr" -> "i64"
    | "System.UInt64" | "System.UIntPtr" -> "u64"
    // Both are raw double bits internally. The adapter converts Single at the boundary.
    | "System.Single" -> "f32"
    | "System.Double" -> "f64"
    | "Microsoft.FSharp.Core.Unit" | "System.Void" -> "unit"
    | _ -> unsupported ()

/// A C identifier outside the runtime's reserved names.
let private isNativeSymbol (name: string) =
    not (String.IsNullOrEmpty name || Char.IsAsciiDigit name[0])
    && name |> Seq.forall (fun c -> Char.IsAsciiLetterOrDigit c || c = '_')
    && not (name.StartsWith("__rbt_", StringComparison.Ordinal))

let private nativeAttribute (mfv: FSharpMemberOrFunctionOrValue) =
    let invalid reason = failwithf "typed-lower: native entry '%s': %s" mfv.DisplayName reason
    let abi = function
        | ("sysv" | "win64") as name -> name
        | _ -> invalid "ABI must be 'sysv' or 'win64'"
    let publicName (name: string) =
        if not (isNativeSymbol name) then
            invalid "expected a C identifier for the export name (the __rbt_ prefix is reserved)"
        Some name
    let mutable entry = None
    let register name convention =
        if entry.IsSome then invalid "multiple native entry attributes"
        entry <- Some(name, convention)
    for attr in mfv.Attributes do
        match attr.AttributeType.CompiledName with
        | "NativeExportAttribute" | "NativeCallableAttribute" as kind ->
            if attr.NamedArguments.Count <> 0 then invalid "expected positional arguments"
            let args = attr.ConstructorArguments |> Seq.map snd |> List.ofSeq
            match kind, args with
            | "NativeExportAttribute", [] -> register (publicName mfv.CompiledName) ""
            | "NativeExportAttribute", [ (:? string as name) ] -> register (publicName name) ""
            | "NativeExportAttribute", [ (:? string as name); (:? string as convention) ] ->
                register (publicName name) (abi convention)
            | "NativeCallableAttribute", [] -> register None ""
            | "NativeCallableAttribute", [ (:? string as convention) ] -> register None (abi convention)
            | _ -> invalid "expected NativeExport(name[, abi]) or NativeCallable([abi])"
        | "UnmanagedCallersOnlyAttribute" when attr.AttributeType.FullName = "System.Runtime.InteropServices.UnmanagedCallersOnlyAttribute" ->
            match List.ofSeq attr.NamedArguments with
            | [] -> register None ""
            | [ (_, "EntryPoint", _, (:? string as name)) ] -> register (publicName name) ""
            | _ -> invalid "UnmanagedCallersOnly accepts only EntryPoint; use NativeExport for an explicit ABI"
        | _ -> ()
    entry

/// Attribute names that mark a function-typed PARAMETER NoAllocArg: what is passed there runs
/// where it must not allocate (an ISR handler, a raw entry). The argument at each call site must
/// be a lambda, which is then lowered as NoAlloc (`noAllocFunctions`, checked by the AOT front
/// door like a marked function, callees included), or a `[<NoAlloc>]` function. A function that
/// passes its own parameter on to one makes that parameter one too. Anything else is an error.
let mutable noAllocArgAttributeNames : Set<string> = Set.ofList [ "NoAllocArgAttribute" ]
/// The lambdas passed to NoAllocArg parameters in the last `buildEntryMain` (range keys).
let private noAllocLambdas = HashSet<string>()
let private noAllocRangeKey (r: FSharp.Compiler.Text.range) =
    sprintf "%s|%d|%d|%d|%d" r.FileName r.StartLine r.StartColumn r.EndLine r.EndColumn

/// Is `mfv` marked NoAlloc?
let isNoAllocMember (mfv: FSharpMemberOrFunctionOrValue) =
    try
        mfv.Attributes
        |> Seq.exists (fun a -> noAllocAttributeNames.Contains a.AttributeType.CompiledName)
    with _ -> false

/// Is `mfv` marked NoPreempt?
let isNoPreemptMember (mfv: FSharpMemberOrFunctionOrValue) =
    try
        mfv.Attributes
        |> Seq.exists (fun a -> noPreemptAttributeNames.Contains a.AttributeType.CompiledName)
    with _ -> false

/// Is `mfv` marked SpinLockAcquire?
let isSpinLockAcquireMember (mfv: FSharpMemberOrFunctionOrValue) =
    (verifyKnownSpinLockNames && (knownSpinLockAcquireNames.Contains mfv.CompiledName || knownSpinLockAcquireNames.Contains mfv.DisplayName))
    || (try
            mfv.Attributes
            |> Seq.exists (fun a -> spinLockAcquireAttributeNames.Contains a.AttributeType.CompiledName)
        with _ -> false)

/// Is `mfv` marked SpinLockRelease?
let isSpinLockReleaseMember (mfv: FSharpMemberOrFunctionOrValue) =
    (verifyKnownSpinLockNames && (knownSpinLockReleaseNames.Contains mfv.CompiledName || knownSpinLockReleaseNames.Contains mfv.DisplayName))
    || (try
            mfv.Attributes
            |> Seq.exists (fun a -> spinLockReleaseAttributeNames.Contains a.AttributeType.CompiledName)
        with _ -> false)

/// Is `mfv` marked SpinLockForbid?
let isSpinLockForbidMember (mfv: FSharpMemberOrFunctionOrValue) =
    (verifyKnownSpinLockNames && (knownSpinLockForbidNames.Contains mfv.CompiledName || knownSpinLockForbidNames.Contains mfv.DisplayName))
    || (try
            mfv.Attributes
            |> Seq.exists (fun a -> spinLockForbidAttributeNames.Contains a.AttributeType.CompiledName)
        with _ -> false)

let private matchesLabelSet (names: HashSet<string>) (label: string) : bool =
    names.Contains label
    || (let i = label.LastIndexOf '$'
        i > 0 && label.Substring(i + 1) |> Seq.forall Char.IsDigit && names.Contains(label.Substring(0, i)))

/// The HighLang function names of the last `buildEntryMain` that are NoAlloc (see above).
let noAllocFunctions () : Set<string> = Set.ofSeq noAllocNames

/// The HighLang function names of the last `buildEntryMain` that are NoPreempt.
let noPreemptFunctions () : Set<string> = Set.ofSeq noPreemptNames

/// The HighLang function names of the last `buildEntryMain` marked `[<SpinLockAcquire>]`.
let spinLockAcquireFunctions () : Set<string> = Set.ofSeq spinLockAcquireNames

/// The HighLang function names of the last `buildEntryMain` marked `[<SpinLockRelease>]`.
let spinLockReleaseFunctions () : Set<string> = Set.ofSeq spinLockReleaseNames

/// The HighLang function names of the last `buildEntryMain` marked `[<SpinLockForbid>]`.
let spinLockForbidFunctions () : Set<string> = Set.ofSeq spinLockForbidNames

/// Is a LowIR function label one of `noAllocFunctions`? Labels are HighLang names, possibly with
/// the "$<n>" suffix that uniquification adds.
let isNoAllocLabel (label: string) : bool = matchesLabelSet noAllocNames label

/// Is a LowIR function label one of `noPreemptFunctions`?
let isNoPreemptLabel (label: string) : bool = matchesLabelSet noPreemptNames label

/// Is a LowIR function label one of `spinLockAcquireFunctions`?
let isSpinLockAcquireLabel (label: string) : bool = matchesLabelSet spinLockAcquireNames label

/// Is a LowIR function label one of `spinLockReleaseFunctions`?
let isSpinLockReleaseLabel (label: string) : bool = matchesLabelSet spinLockReleaseNames label

/// Is a LowIR function label one of `spinLockForbidFunctions`?
let isSpinLockForbidLabel (label: string) : bool = matchesLabelSet spinLockForbidNames label

let private freshIdent (prefix: string) : Ident.Ident =
    freshCounter <- freshCounter + 1
    let name = sprintf "__typed_%s_%d" prefix freshCounter
    if noAllocActive then noAllocNames.Add name |> ignore
    if noPreemptActive then noPreemptNames.Add name |> ignore
    Js.IR.Ident.src name

/// A fresh identifier for a binder of `shape`: a parameter, a variable, or a function definition's
/// name (then `shape` is what calls of the function return). It states the kind of a value of the
/// shape (`shapeValueKind`).
let private freshOfShape (prefix: string) (shape: ValueShape) : Ident.Ident =
    freshIdent prefix |> Ident.withKind (shapeValueKind shape)

/// `fn` naming a function definition whose calls return a value of `shape`.
let private returning (shape: ValueShape) (fn: Ident.Ident) : Ident.Ident =
    Ident.withKind (shapeValueKind shape) fn

/// We key the environment on the SYMBOL rather than on its name. That is the whole point of
/// the migration: two different `x`es are two different symbols, so no shadow gates are needed.
///
/// CAREFUL: symbol identity is NOT reference identity. FCS mints a fresh
/// FSharpMemberOrFunctionOrValue wrapper on every access, so the `i` in `let mutable i = 0`
/// and the `i` in `while i < n` are two different OBJECTS for the same binding. FCS defines
/// Equals/GetHashCode as "effectively the same symbol" (it compares the underlying Val by
/// reference), which still distinguishes two same-named locals in different scopes - so this
/// is symbol identity, just not object identity.
let private symbolIdentity = HashIdentity.Structural<FSharpMemberOrFunctionOrValue>

/// The identity of a TOP-LEVEL binding.
///
/// Symbol identity is what this whole front-end is built on, but FCS's structural
/// equality/hashing on `FSharpMemberOrFunctionOrValue` does NOT round-trip through a Dictionary
/// for a module-level VALUE: a use of `Border.none` fails to find the declaration of
/// `Border.none` that was put in the map moments earlier (Equals says yes, GetHashCode disagrees).
/// It happens to work for functions, which is why it went unnoticed.
///
/// The DECLARATION SITE is a stable identity that does round-trip, and it is still symbol
/// identity rather than a name: two shadowing bindings are declared in different places. Locals
/// keep the structural symbol identity - they are keyed off the very objects the tree hands us
/// and they work.
type private TopKey = string * int * int * string

let private topKey (mfv: FSharpMemberOrFunctionOrValue) : TopKey =
    // Not every symbol HAS a declaration site: FSharp.Core's operators, compiler-generated
    // members and BCL members all throw here. None of them is a corpus top-level binding, so a
    // sentinel that can never collide with a real declaration is exactly right - they simply miss
    // the tables and fall through to the symbol table / primitive path.
    let file, line, col =
        try
            let r = mfv.DeclarationLocation
            r.FileName, r.StartLine, r.StartColumn
        with _ ->
            "<no-declaration>", 0, 0
    // FullName alone does not separate a property's getter from its setter
    // (`member _.pos with get() = .. and set v = ..`): both report `R.pos` and both are declared
    // at the `pos` identifier. The COMPILED name (`get_pos` / `set_pos`) does.
    let name =
        (try mfv.FullName with _ -> "")
        + "/"
        + (try mfv.CompiledName with _ -> "")
    file, line, col, name

/// One MONOMORPHIC instance of a top-level corpus function: the symbol plus the type arguments
/// it is instantiated at. See the MONOMORPHISATION note below for why this has to exist.
type private Specialization =
    { Key: TopKey
      Mfv: FSharpMemberOrFunctionOrValue
      /// Curried parameter groups, as FCS declares them. NB FCS FLATTENS a tuple-typed top-level
      /// parameter into one parameter per element, and the call sites agree with it, so
      /// `max: Score -> Score -> Score` over `Score = int*int*int*int` arrives here as EIGHT
      /// parameters and the body reconstructs the two tuples.
      Params: FSharpMemberOrFunctionOrValue list list
      Body: FSharpExpr
      /// The instantiation this specialization is lowered under: generic parameter -> concrete
      /// type. Empty for a non-generic function, which is the overwhelming majority.
      Inst: (FSharpGenericParameter * FSharpType) list
      /// Parameters known to hold a value of exactly this type (by flattened index), whatever
      /// their declared type says: see KNOWN ARGUMENT TYPES.
      KnownParams: (int * FSharpType) list
      Ident: Ident.Ident }

/// One closed interface slot. Its target set grows as lowering discovers concrete
/// constructor instantiations; implementing a method can itself reach more constructors.
type private InterfaceCall =
    { Method: FSharpMemberOrFunctionOrValue
      Interface: string
      ParamTypes: string list
      Args: Ident.Ident list
      Name: Ident.Ident
      Targets: ResizeArray<int64 * HL.Expr>
      mutable Visited: int }

type private DecisionTarget =
    { Bindings: FSharpMemberOrFunctionOrValue list
      Body: FSharpExpr
      mutable Incoming: int
      mutable Helper: (Ident.Ident * HL.Params * HL.Expr * (HL.Expr list -> HL.Expr)) option }

type private Env =
    { Vars: Dictionary<FSharpMemberOrFunctionOrValue, Ident.Ident>
      // Only data bindings, not the function names also held in Vars. A
      // specialised/inlined binding can have several distinct live identifiers.
      SourceValues: Dictionary<Ident.Ident, FSharpMemberOrFunctionOrValue>
      /// Values already supplied to a compiler-generated partial application.
      Snapshots: (FSharpMemberOrFunctionOrValue * Ident.Ident) list
      /// Lexically scoped factories. Each owns its specialization queue, so
      /// emitted closures still capture the environment at the definition.
      LocalGenerics: (FSharpMemberOrFunctionOrValue * (FSharpType list -> Ident.Ident * int * ValueShape)) list
      /// Top-level corpus VALUES (no parameters). A value cannot be generic (the F# value
      /// restriction), so it needs no specialization. A reference to one arrives as a
      /// zero-argument Call (`voidTags` is `Call(None, voidTags, [], [], [])`, not a Value), and
      /// emitting that as an HL.PlainClosureCall would call a cons list as if it were a function.
      TopValues: Dictionary<TopKey, int>
      /// The module record: one slot per live module-level value (see MODULE-LEVEL VALUES in
      /// `buildEntryMain`). `TopValues` maps a value to its slot.
      Globals: Ident.Ident
      /// Only shared-library builds expose private ABI adapters and load globals via the context.
      NativeCallbacks: Dictionary<TopKey, string> option
      /// Top-level corpus FUNCTIONS. The declaration, not yet specialized.
      TopFunctions: Dictionary<TopKey, FSharpMemberOrFunctionOrValue list list * FSharpExpr>
      /// The specializations minted so far, keyed by (binding, instantiation key).
      Specializations: Dictionary<TopKey * string, Specialization>
      /// The ones still to be lowered.
      Pending: Queue<Specialization>
      ClassTags: Dictionary<string, int64>
      TaggedClasses: ResizeArray<FSharpType>
      InterfaceCalls: Dictionary<TopKey * string, InterfaceCall>
      /// THE CURRENT INSTANTIATION. Every type read off the checker is instantiated through this
      /// before its shape is taken; that is what turns a generic body's `UnknownValue`s into
      /// exact shapes.
      mutable TypeInst: (FSharpGenericParameter * FSharpType) list
      /// `let f = <lambda>` bindings, with the identifier reserved for f.
      ///
      /// FCS introduces these on its own: `xs |> List.iteri (fun i x -> ...)` arrives as
      /// `let action = fun i x -> ... in IterateIndexed(action, xs)`. If we emitted the closure,
      /// every mutable local it captures would be BOXED, and the intrinsic emitter would call it
      /// through a closure instead of inlining its body - which is both slower than the legacy
      /// front-end and trips ClosureConvert's stale-read/write invariants. So the lambda is
      /// remembered instead, inlined at every higher-order intrinsic site, and the binding is
      /// only materialised if f is genuinely used as a VALUE somewhere.
      Lambdas: Dictionary<FSharpMemberOrFunctionOrValue, FSharpExpr * Ident.Ident>
      LambdaUsedAsValue: HashSet<FSharpMemberOrFunctionOrValue>
      /// Inlined `[<InlineIfLambda>]` / `let inline` lambda arguments bound in the current
      /// inlined combinator scope, paired with the caller lexical environment snapshot.
      InlineLambdas: Dictionary<FSharpMemberOrFunctionOrValue, InlineLambdaEntry>
      /// Active top-level combinator keys currently being inlined (cycle guard).
      InlineStack: Set<TopKey>
      /// Current nesting depth of combinator inlining (bounded to prevent exponential blowup).
      InlineDepth: int
      /// Moving-GC-safe deferred Span.Item targets: maps a compiler-generated `byref<'T>`
      /// returned by `Span<'T>.get_Item(index)` to the managed `(spanTripleId, spanShape, indexId, indexShape)`.
      /// No interior pointer is ever stored.
      SpanItemRefs: Dictionary<FSharpMemberOrFunctionOrValue, Ident.Ident * ValueShape * Ident.Ident * ValueShape>
      /// The FLATTENED arity of every local function already materialised in `Vars` (`let rec`
      /// groups). A curried chain becomes ONE n-ary HL function, so applying it to fewer arguments
      /// than this is not a call - see `tryPartialApplicationOfMaterialisedFunction`.
      Arities: Dictionary<FSharpMemberOrFunctionOrValue, int>
      AdjacentArguments: (FSharp.Compiler.Text.range -> FSharp.Compiler.Text.range -> bool) option
      /// Shared by all edges of this decision tree, not by other instantiations.
      mutable Targets: DecisionTarget array
      TargetWork: Stack<HL.Expr>
      /// Keep recursive calls in their own function for self-tail lowering.
      mutable CurrentFunction: Ident.Ident option
      /// The object under construction, inside a class CONSTRUCTOR body (FCS's `ThisValue` node).
      /// An instance MEMBER does not use this: its `this` is an ordinary first parameter.
      mutable This: Ident.Ident option
      /// The local recursive-self cell of `type T(...) as self`, when FCS
      /// keeps it in a let instead of storing it in an instance field.
      ThisCell: Ident.Ident option
      /// The exception bound by each enclosing `try .. with` handler, innermost first. `reraise ()`
      /// (and the rethrow FCS synthesises for an incomplete handler match) throws the head again.
      mutable Handlers: Ident.Ident list
      /// `let mutable` locals that live in an explicit REF CELL (see the CELLS note).
      /// Identifier names already given to a specialization (see `specializationIdent`).
      SpecNames: HashSet<string>
      /// Temporaries (not source variables) a closure may capture, with their shapes - the
      /// applied arguments of a partial application. See `closureCaptures`.
      CaptureShapes: Dictionary<Ident.Ident, ValueShape>
      Cells: HashSet<FSharpMemberOrFunctionOrValue>
      PipelineDefs: Dictionary<FSharpMemberOrFunctionOrValue, FSharpExpr>
      /// Mutable locals the current lowering pass found captured by a closure VALUE, and which
      /// are not cells yet: the body is lowered again with them added to `Cells`.
      CellRequests: HashSet<FSharpMemberOrFunctionOrValue>
      /// The current specialization's parameters known to hold exactly a type (KnownParams).
      KnownTypes: Dictionary<FSharpMemberOrFunctionOrValue, FSharpType> }

/// Captured lambda argument passed to an `inline` / `[<InlineIfLambda>]` combinator parameter,
/// along with any already-applied prefix arguments and the caller's lexical environment snapshot.
and private InlineLambdaEntry =
    { Lambda: FSharpExpr
      AppliedArgs: LoweredExpr list
      Env: Env }

let private snapshotLexicalEnv (env: Env) : Env =
    { env with
        Vars = Dictionary<_, _>(env.Vars, symbolIdentity)
        Lambdas = Dictionary<_, _>(env.Lambdas, symbolIdentity)
        InlineLambdas = Dictionary<_, _>(env.InlineLambdas, symbolIdentity)
        SpanItemRefs = Dictionary<_, _>(env.SpanItemRefs, symbolIdentity)
        Arities = Dictionary<_, _>(env.Arities, symbolIdentity)
        PipelineDefs = Dictionary<_, _>(env.PipelineDefs, symbolIdentity)
        KnownTypes = Dictionary<_, _>(env.KnownTypes, symbolIdentity) }

let private hasParameterAttrNamed (names: Set<string>) (attrs: seq<FSharpAttribute>) =
    try
        attrs |> Seq.exists (fun a ->
            let cn = try a.AttributeType.CompiledName with _ -> ""
            names.Contains cn)
    with _ -> false

let private inlineIfLambdaParamIndices (mfv: FSharpMemberOrFunctionOrValue) (ps: FSharpMemberOrFunctionOrValue list list) : Set<int> =
    let flat = List.concat ps
    let groups = try mfv.CurriedParameterGroups |> Seq.collect id |> Array.ofSeq with _ -> [||]
    let indices = HashSet<int>()
    flat |> List.iteri (fun i p ->
        let onParam = i < groups.Length && hasParameterAttrNamed inlineIfLambdaAttributeNames groups[i].Attributes
        let onMfv = hasParameterAttrNamed inlineIfLambdaAttributeNames p.Attributes
        if onParam || onMfv then indices.Add i |> ignore)
    Set.ofSeq indices

// ---------------------------------------------------------------------------
// MONOMORPHISATION. Why a generic corpus function CANNOT be lowered once.
//
// This runtime's value representation is chosen PER SHAPE, and the two halves of every
// aggregate slot (store and load) must agree on it. In a GENERIC function body the checker's
// types are type VARIABLES, so `shapeOfFSharpType` can only say `UnknownValue` - and
// `shapeIsGcRoot UnknownValue = true`, i.e. "this slot holds a traceable heap reference".
//
// That is a LIE for an `int`. `let max left right = let (a1,b1,c1,d1) = left in ... (a1,b1,c1,d1)`
// is inferred generic (`'a*'b*'c*'d -> ...`), so its NewTuple was emitted with the all-roots mask
// 0xF while the slots actually held RAW small integers. The collector then traced 1, 3, 4 as
// pointers. That is the whole `local-qualified-max-fold` miscompile: 3026903 instead of 10304 -
// not a wrong fold, a corrupted heap. The legacy front-end never hits it because its call-site
// shape OBSERVATION fixpoint accidentally monomorphises: it sees `max` called with int tuples and
// records int shapes for the parameters.
//
// So: every call to a corpus function is keyed by (symbol, instantiated type arguments), and the
// body is lowered once per distinct instantiation with `Env.TypeInst` set, which makes every
// `FSharpType` in that body concrete. Instantiations are composed on the way in (`instantiate`
// below), so a generic function calling another generic function specializes correctly.
//
// A type argument that is STILL a type variable after substitution means we are lowering a
// generic body that nobody instantiated - impossible from a reachable entry point, and a silent
// heap-corrupter if we guessed. It fails LOUDLY.
// ---------------------------------------------------------------------------

/// The type variables a type mentions.
let private typeVariablesOf (ty: FSharpType) : FSharpGenericParameter list =
    let pending = Stack<FSharpType>()
    let result = ResizeArray<_>()
    pending.Push ty
    while pending.Count <> 0 do
        let node = pending.Pop().StripAbbreviations()
        if node.IsGenericParameter then result.Add node.GenericParameter
        // A concrete measure expression has no GenericArguments in FCS.
        elif node.HasTypeDefinition || node.IsFunctionType || node.IsTupleType || node.IsStructTupleType || node.IsAnonRecordType then
            let args = node.GenericArguments
            for i = args.Count - 1 downto 0 do pending.Push args[i]
    List.ofSeq result

/// Apply the current instantiation to a type read off the checker.
///
/// FCS does not always hand out one generic-parameter object per type variable: in the body of an
/// inferred generic function (`let expect (state: ParserState<'Token>) tok = ... matchTok state tok`)
/// the type argument of an inner call can be a variable that is not the very object the function's
/// GenericParameters list holds, and Instantiate leaves it alone. A variable left over is mapped
/// by its name, which is the function's own: two type variables of one function have two names.
let private instantiate (env: Env) (ty: FSharpType) =
    if List.isEmpty env.TypeInst then ty else
    let first = ty.Instantiate env.TypeInst
    match typeVariablesOf first with
    | [] -> first
    | leftovers ->
        let byName =
            leftovers
            |> List.choose (fun gp ->
                env.TypeInst |> List.tryFind (fun (p, _) -> p.Name = gp.Name) |> Option.map (fun (_, t) -> gp, t))
        if byName.IsEmpty then first else first.Instantiate byName

// ---------------------------------------------------------------------------
// Entities and generic instantiation.
//
// A record's or a union case's field representation is keyed on the field's SHAPE under the
// owning type's instantiation (see RECORD / CLASS / UNION-CASE LAYOUT): `bool` is a 32-bit
// integer shape and is stored as one, in a record and in a union alike. (The legacy front-end
// keys union payloads on the source type name and record fields on the shape, and tags
// integers in both.)
// ---------------------------------------------------------------------------

let private entityName (ent: FSharpEntity) =
    try ent.FullName
    with _ -> ent.CompiledName

/// The type arguments of an instantiated record/union type, paired with the entity's
/// generic parameters, so a declared field type can be instantiated at the use site.
let private genericInstantiation (ty: FSharpType) =
    if not ty.HasTypeDefinition then
        []
    else
        let ps = ty.TypeDefinition.GenericParameters |> List.ofSeq
        let args = ty.GenericArguments |> List.ofSeq
        if ps.Length = args.Length && not ps.IsEmpty then List.zip ps args else []

let private instantiatedFieldType (ownerTy: FSharpType) (fieldTy: FSharpType) =
    match genericInstantiation ownerTy with
    | [] -> fieldTy
    | inst -> fieldTy.Instantiate inst

// F# `list` and `option` are NOT generic unions: they have dedicated representations
// (fsharp_list_cons / __FSharpOption with an immediate-nullary fast path), and their payload
// slots use the RAW-int aggregate convention (aggregateSlotExprForShape) because that is what
// the runtime builtins (fsharp_list_head, ...) already assume.
let [<Literal>] private ListEntity = "Microsoft.FSharp.Collections.FSharpList`1"
let [<Literal>] private OptionEntity = "Microsoft.FSharp.Core.FSharpOption`1"
let [<Literal>] private ValueOptionEntity = "Microsoft.FSharp.Core.FSharpValueOption`1"
let [<Literal>] private ResultEntity = "Microsoft.FSharp.Core.FSharpResult`2"

let private fsharpOptionUnionName = "__FSharpOption"
let private fsharpResultUnionName = "__FSharpResult"

let private lowerOptionNone () =
    intLit (smi 0L)

let private lowerOptionSome (valueShape: ValueShape) (valueExpr: HL.Expr) =
    slottedOptionSome valueShape valueExpr

let private lowerResultCase (caseName: string) (tag: int64) (valueShape: ValueShape) (valueExpr: HL.Expr) =
    fsharpBuiltin
        (fsharpAggregateCtorWithMask
            (sprintf "fsharp_union_new:%s:%s" fsharpResultUnionName caseName)
            [ false; aggregateSlotIsGcRoot valueShape ])
        [ intLit (smi tag); aggregateSlotExprForShape valueShape valueExpr ]

let private rawEq left right = HL.Op(ICmp(W64, Eq), [ left; right ])
let private rawNe left right = HL.Op(ICmp(W64, Ne), [ left; right ])

/// The default for a scalar or reference: raw zero, boxed 0.0, or the tagged null that `isNull` tests.
let private zeroValueForShape (shape: ValueShape) : HL.Expr =
    match shape with
    | IntValue _
    | CharValue
    | EnumValue _ -> intLit 0L
    | RawFloat64Value -> rawFloat64BitsLit 0.0
    | FloatValue -> HL.Lit(HL.LFloat 0.0)
    | _ -> dwJsNullLit

// ---------------------------------------------------------------------------
// CELLS: small heap records the front-end itself introduces - the cell behind `lazy`, and the
// ref cell of a captured `let mutable`. They are ordinary compact records (same slot
// representation, same per-slot GC-root mask, same MUTABLE field instructions as a record with
// `mutable` fields), built from a list of field shapes instead of an FSharpEntity.
// ---------------------------------------------------------------------------

let private cellSlots (shapes: ValueShape list) =
    shapes |> List.mapFold (fun slot shape -> (slot, shape), slot + compactRecordFieldSlotCount shape) 0 |> fst

/// Allocate a cell. `values` are already-lowered, each in the representation of its shape, and
/// must be cheap to duplicate (a literal or a variable): a two-slot field stores its value twice.
let private cellNew (name: string) (shapes: ValueShape list) (values: HL.Expr list) =
    let elems =
        List.map2
            (fun shape value ->
                if compactRecordFieldIsTwoSlot shape then
                    inlineFloat64StoreSlots (twoSlotFieldBits shape shape value)
                else
                    [ compactRecordFieldStoredValue shape shape value ])
            shapes
            values
        |> List.concat
    fsharpRecordNewNamed name elems (shapes |> List.collect compactRecordFieldSlotRoots)

/// Read field `index` of a cell. `isMutable` picks the load instruction: a cell that is written
/// after it is built (a ref cell, a lazy) must be read with the mutable one.
let private cellGetWith (isMutable: bool) (shapes: ValueShape list) (index: int) (cell: HL.Expr) =
    let slot, shape = (cellSlots shapes)[index]
    if compactRecordFieldIsTwoSlot shape then compactRecordTwoSlotGet shape isMutable cell (int64 slot)
    else compactRecordFieldGet shape isMutable cell (int64 slot)

let private cellGet (shapes: ValueShape list) (index: int) (cell: HL.Expr) = cellGetWith true shapes index cell

let private cellSet (shapes: ValueShape list) (index: int) (cell: HL.Expr) (value: HL.Expr) =
    let slot, shape = (cellSlots shapes)[index]
    if compactRecordFieldIsTwoSlot shape then
        compactRecordTwoSlotSet cell (int64 slot) (twoSlotFieldBits shape shape value)
    else
        compactRecordFieldSet shape cell (int64 slot) (compactRecordFieldStoredValue shape shape value)

/// The cell behind `lazy e`: [forced flag; value; thunk].
let private lazyCellShapes (valueShape: ValueShape) =
    [ IntValue(W32, Signed); valueShape; FunctionValue([ IntValue(W32, Signed) ], valueShape) ]

// ---------------------------------------------------------------------------
// RECORD / CLASS / UNION-CASE LAYOUT. One derivation of "which slot, how many slots, is it a
// root" for every nominal aggregate the typed front-end builds: LayoutEmit.aggregateSlotOrder
// over the INSTANTIATED field types. Construction, field access, structural equality /
// comparison and hashing all read the layout from here, so they cannot disagree about it.
// ---------------------------------------------------------------------------

/// Explicit representation metadata; unrelated records retain the compact F# layout.
let private isSharedJsObjectRecord (ty: FSharpType) =
    let ty = ty.StripAbbreviations()
    ty.HasTypeDefinition && ty.TypeDefinition.IsFSharpRecord
    && (ty.TypeDefinition.Attributes
        |> Seq.exists (fun a ->
            sharedJsObjectAttributeNames.Contains (try a.AttributeType.FullName with _ -> "")))

// ---------------------------------------------------------------------------
// SHARED RECORDS. A record marked [<SharedJsObject>] is a JS object, so that JS sees the record
// itself. Its fields live in the object's hidden storage (the fifth header word points at it, a
// private JS object whose property array holds the hidden slots) in a FIXED LAYOUT: field i (in
// declaration order) is hidden slot i, and slot N (N fields) holds the type mark. Every hidden
// slot still has an id - field i the id `DomSchema.recordFieldSlot`, the mark the type's mark
// slot id - and the hidden shape of the storage maps the ids to the indices, so a slot set or
// read by id (the QuoteLang runtime's own slots, which it appends after N) resolves as before.
// The runtime side (js/Runtime/Builtins.fs "THE FIXED LAYOUT OF A SHARED RECORD") builds the
// storage with that shape.
//
// So a field read is three loads - the hidden word, the storage's property array, the slot -
// with no shape check (the F# type guarantees the layout), and a field write is the store into
// the slot (the code generator adds the write barrier). Both go through the current hidden word
// and property array every time: the collector moves objects, and the property array grows
// (by copying the slots in order) when the runtime appends hidden slots.
//
// Each slot holds what `scannedFieldStoredValue` makes of the field (the collector traces
// every slot as a JS value): an integer as a scanned-slot integer, a float boxed, a reference
// as it is.
//
// THE TYPE NUMBER. The shared record types of a compilation are numbered 1.. in the order of
// their entities' full names (`setSharedRecordTypes`, from every entity the checked sources
// declare), so the number of a type does not depend on the order in which code is lowered.
// The number gives the mark slot id (`sharedRecordTypeSlotBase` + n, out of the hashed
// field-slot range), the mark (a Smi `sharedRecordMarkBase` + n, a value no runtime slot
// holds by chance) and the hidden-slot cache entry that keeps the type's hidden shape (counted
// down from the top of the table; the call-site caches count up from 0).
// ---------------------------------------------------------------------------

let private sharedRecordTypeSlotBase = 0x400000000L
let private sharedRecordMarkBase = 0x0A5A0000L

/// The shared record types of the current compilation: entity full name -> type number.
let mutable private sharedRecordNumbers : IReadOnlyDictionary<string, int> = Dictionary<string, int>()

let private sharedRecordEntityKey (ent: FSharpEntity) =
    try ent.FullName with _ -> ent.CompiledName

let private isSharedJsObjectEntity (ent: FSharpEntity) =
    ent.IsFSharpRecord
    && (ent.Attributes
        |> Seq.exists (fun a -> sharedJsObjectAttributeNames.Contains (try a.AttributeType.FullName with _ -> "")))

/// Number every shared record type the checked sources declare (see SHARED RECORDS).
let private setSharedRecordTypes (results: FSharp.Compiler.CodeAnalysis.FSharpCheckProjectResults) =
    let found = HashSet<string>(StringComparer.Ordinal)
    let pending = Stack<FSharpImplementationFileDeclaration>()
    for file in results.AssemblyContents.ImplementationFiles do
        for d in file.Declarations do pending.Push d
    let rec visitEntity (ent: FSharpEntity) =
        if isSharedJsObjectEntity ent then found.Add(sharedRecordEntityKey ent) |> ignore
        for nested in ent.NestedEntities do visitEntity nested
    while pending.Count <> 0 do
        match pending.Pop() with
        | FSharpImplementationFileDeclaration.Entity(ent, children) ->
            visitEntity ent
            for child in children do pending.Push child
        | _ -> ()
    let numbers = Dictionary<string, int>(StringComparer.Ordinal)
    found |> Seq.sortWith (fun a b -> String.CompareOrdinal(a, b)) |> Seq.iteri (fun i key -> numbers[key] <- i + 1)
    sharedRecordNumbers <- numbers

/// The layout facts of one shared record type.
type private SharedRecordLayout =
    { Fields: FSharpField list
      /// The hidden slot id of each field, in declaration order.
      FieldSlotIds: int64 list
      MarkSlotId: int64
      /// The mark, as the slot holds it (a Smi).
      Mark: int64
      CacheIndex: int64 }

let private sharedRecordLayout (ty: FSharpType) : SharedRecordLayout =
    let ent = ty.StripAbbreviations().TypeDefinition
    let key = sharedRecordEntityKey ent
    if ent.GenericParameters.Count <> 0 then
        failwithf "typed-lower: shared record type %s is generic (its type mark could not tell instantiations apart)" key
    let number =
        match sharedRecordNumbers.TryGetValue key with
        | true, n -> int64 n
        | _ -> failwithf "typed-lower: shared record type %s is not declared in the compiled sources" key
    let capacity = int64 Js.QuoteLang.TypedPtr.HiddenSlotICLayout.EntryCapacity
    if number >= capacity / 2L then
        failwithf "typed-lower: %d shared record types: their cache entries would meet the call-site caches" number
    let fields = ent.FSharpFields |> Seq.filter (fun f -> not f.IsStatic) |> List.ofSeq
    let name = ent.FullName
    let ids = fields |> List.map (fun f -> SharedObjectSchema.recordFieldSlot name f.Name)
    if (List.distinct ids).Length <> ids.Length then
        failwithf "typed-lower: hidden-slot collision between fields of shared record %s" name
    { Fields = fields
      FieldSlotIds = ids
      MarkSlotId = sharedRecordTypeSlotBase + number
      Mark = smi (sharedRecordMarkBase + number)
      CacheIndex = capacity - 1L - number }

let private sharedRecordFieldIndex (layout: SharedRecordLayout) (field: FSharpField) =
    match layout.Fields |> List.tryFindIndex (fun f -> f.Name = field.Name) with
    | Some i -> i
    | None -> failwithf "typed-lower: shared record has no field '%s'" field.Name

/// The 32-bit word at `offset` of the heap object `reference`, a JS value.
let private sharedHeapWord (reference: HL.Expr) (offset: int64) =
    HL.Load(W32, LoadKind.stated ValueKind.Value, HL.Op(IAdd W64, [ HL.Op(IAdd W64, [ HL.HeapBase; reference ]); intLit offset ]))

/// The property array of a shared record's hidden storage (`record` read once).
let private sharedRecordSlots (record: HL.Expr) =
    sharedHeapWord (sharedHeapWord record Js.QuoteLang.TypedPtr.Offsets.ObjHiddenRef) Js.QuoteLang.TypedPtr.Offsets.ObjPropsRef

let private sharedSlotOffset (index: int) =
    Js.QuoteLang.TypedPtr.Offsets.PropsArrayData + 4L * int64 index

/// Hidden slot `index` of a shared record.
let private sharedRecordSlotGet (record: HL.Expr) (index: int) =
    sharedHeapWord (sharedRecordSlots record) (sharedSlotOffset index)

/// Store `stored` (a variable or literal: nothing that can collect) in hidden slot `index` of
/// `record` (a variable). The address is computed after both are evaluated and used at once.
let private sharedRecordSlotSet (record: HL.Expr) (index: int) (stored: HL.Expr) =
    HL.Seq(
        HL.Store(W32, HL.Op(IAdd W64, [ HL.Op(IAdd W64, [ HL.HeapBase; sharedRecordSlots record ]); intLit (sharedSlotOffset index) ]), stored),
        intLit 0L)

let private sharedValueIdent (prefix: string) = freshIdent prefix |> Ident.withKind ValueKind.Value

let private sharedRecordLoad (ty: FSharpType) (field: FSharpField) shape receiver =
    let layout = sharedRecordLayout ty
    let word = sharedRecordSlotGet receiver (sharedRecordFieldIndex layout field)
    if isRawIntegerShape shape then scannedSlotIntLoad shape word
    else compactRecordFieldLoadedValue shape word

let private sharedRecordStore (ty: FSharpType) (field: FSharpField) shape receiver value =
    let layout = sharedRecordLayout ty
    let recordId, storedId = sharedValueIdent "shared_record", sharedValueIdent "shared_stored"
    HL.Let([ recordId ], receiver,
        HL.Let([ storedId ], scannedFieldStoredValue shape shape value,
            sharedRecordSlotSet (HL.Var recordId) (sharedRecordFieldIndex layout field) (HL.Var storedId)))

let private sourceInterface (ty: FSharpType) =
    ty.HasTypeDefinition && ty.TypeDefinition.IsInterface && ty.TypeDefinition.IsFSharp

/// Like a union tag, a class tag occupies slot zero. It is a tagged small integer so
/// that even a wide record whose every slot is scanned can hold it. Upcasts remain
/// representation-preserving, including for reference identity and mutable fields.
let private needsClassTag (ent: FSharpEntity) =
    ent.IsClass && not ent.IsFSharpRecord && not ent.IsFSharpUnion
    && (ent.DeclaredInterfaces |> Seq.exists sourceInterface)

/// The instance fields of a record / class type with their slots and per-slot GC flags.
/// This is computed per monomorphisation, because field shapes can differ by type arguments.
let private recordLayoutOfType (ty: FSharpType) =
    let ent = ty.TypeDefinition
    let fields =
        ent.FSharpFields
        |> Seq.filter (fun f -> not f.IsStatic)
        |> Seq.map (fun f -> f, shapeOfFSharpType (instantiatedFieldType ty f.FieldType))
        |> List.ofSeq
    let withSlots, slotRoots, scanned = aggregateSlotOrder (if needsClassTag ent then 1 else 0) fields
    ent, withSlots, slotRoots, scanned

/// Read the record / class / union-case field that starts at `slot`. `scanned` is the
/// aggregate's layout (LayoutEmit: SLOT ORDER).
let private recordFieldLoad (scanned: bool) (fieldShape: ValueShape) (isMutable: bool) (receiver: HL.Expr) (slot: int) =
    if scanned then scannedFieldGet fieldShape receiver (int64 slot)
    elif compactRecordFieldIsTwoSlot fieldShape then compactRecordTwoSlotGet fieldShape isMutable receiver (int64 slot)
    else compactRecordFieldGet fieldShape isMutable receiver (int64 slot)

let private recordRepresentationLoad ty scanned shape isMutable receiver slot field =
    if isSharedJsObjectRecord ty then sharedRecordLoad ty field shape receiver
    else recordFieldLoad scanned shape isMutable receiver slot

/// The slot value(s) a field stores for `value` (a variable or literal: a two-slot field reads
/// it twice), in slot order.
let private recordFieldStoreSlots (scanned: bool) (fieldShape: ValueShape) (valueShape: ValueShape) (value: HL.Expr) : HL.Expr list =
    if scanned then [ scannedFieldStoredValue fieldShape valueShape value ]
    elif compactRecordFieldIsTwoSlot fieldShape then inlineFloat64StoreSlots (twoSlotFieldBits fieldShape valueShape value)
    else [ compactRecordFieldStoredValue fieldShape valueShape value ]

/// An ordinary struct record is a heap record, so a zero slot cannot stand for its default.
let rec private tryStructRecordDefault (ty: FSharpType) shape =
    match shape with
    | RecordValue _
    | GenericRecordValue _ ->
        let ty = ty.StripAbbreviations()
        if not ty.TypeDefinition.IsValueType || isSharedJsObjectRecord ty then None
        else
            let ent, fields, slotRoots, scanned = recordLayoutOfType ty
            let mutable needsFresh = false
            let elems =
                fields
                |> List.sortBy (fun (slot, _, _) -> slot)
                |> List.collect (fun (_, field, fieldShape) ->
                    needsFresh <- needsFresh || field.IsMutable
                    let fieldTy = instantiatedFieldType ty field.FieldType
                    let value =
                        match tryStructRecordDefault fieldTy fieldShape with
                        | Some(nested, nestedNeedsFresh) ->
                            needsFresh <- needsFresh || nestedNeedsFresh
                            nested
                        | None ->
                            match fieldShape with
                            | OptionValue _ | ValueOptionValue _ -> lowerOptionNone ()
                            | _ -> zeroValueForShape fieldShape
                    recordFieldStoreSlots scanned fieldShape fieldShape value)
            Some(fsharpRecordNewNamed (entityName ent) elems slotRoots, needsFresh)
    | _ -> None

let private spanEmptyValue () : HL.Expr =
    spanTripleNew dwJsNullLit (intLit 0L) (intLit 0L)

let private isNullManagedRef (x: HL.Expr) : HL.Expr =
    HL.Op(IOr W64, [ HL.Op(ICmp(W64, Eq), [ x; dwJsNullLit ]); HL.Op(ICmp(W64, Eq), [ x; intLit 0L ]) ])

let private zeroValueForType ty shape =
    match tryStructRecordDefault ty shape with
    | Some(value, _) -> value
    | None ->
        if isSpanLikeShape shape then spanEmptyValue ()
        else zeroValueForShape shape

/// The fields of one union case with their slots (slot 0 is the tag), and the root flags of the
/// field slots in slot order.
let private unionCaseLayoutOf (ty: FSharpType) (case: FSharpUnionCase) =
    let fields =
        case.Fields
        |> Seq.map (fun f -> f, shapeOfFSharpType (instantiatedFieldType ty f.FieldType))
        |> List.ofSeq
    aggregateSlotOrder 1 fields

// ---------------------------------------------------------------------------
// EXCEPTION VALUES. A thrown F#/.NET exception is a two-field cell: [type chain; message].
// The type chain is the exception class and its base classes, each between bars -
// "|System.ArgumentException|System.SystemException|System.Exception|" - computed from the
// checker's entity when the exception is constructed, so a handler's `:? T` test is a substring
// test for "|T|" and `ex.Message` is a field load. This runtime carries no type identity on its
// values; the chain is the one place where it is needed and it is carried explicitly.
//
// LIMIT: only exceptions THIS front-end throws have that representation (failwith, failwithf,
// invalidArg, raise (SomeException ..)). A value thrown by a runtime builtin is whatever the
// builtin threw; a catch-all handler (`with _ ->`) is correct for it, a handler that inspects it
// is not.
// ---------------------------------------------------------------------------

let private baseTypeOf (ent: FSharpEntity) : FSharpEntity option =
    // The base type can be an ABBREVIATION (`exn`, `obj`), whose entity is the abbreviation.
    match (try ent.BaseType |> Option.map (fun t -> t.StripAbbreviations()) with _ -> None) with
    | Some baseTy when (try baseTy.HasTypeDefinition with _ -> false) -> Some baseTy.TypeDefinition
    | _ -> None

/// The class and its base classes, most derived first, by full name. Stops at System.Object.
let private classChainOf (ent: FSharpEntity) : string list =
    let names = ResizeArray<string>()
    let mutable current = Some ent
    let mutable depth = 0
    while current.IsSome && depth <= 32 do
        let cls = current.Value
        let name = try cls.FullName with _ -> cls.CompiledName
        if name = "System.Object" then current <- None
        else
            names.Add name
            current <- baseTypeOf cls
            depth <- depth + 1
    List.ofSeq names

let private exnShapes = [ StringValue; StringValue ]

let private exceptionChainOf (ent: FSharpEntity) : string =
    "|" + String.concat "|" (classChainOf ent) + "|"

let private exnNew (chain: string) (message: HL.Expr) =
    cellNew "__FSharpExn" exnShapes [ stringLit chain; message ]

let private throwExn (chain: string) (message: HL.Expr) = HL.Throw(0, [ exnNew chain message ])

/// What a handler binds for a thrown value. Everything this front-end throws is an exception
/// cell; a runtime builtin throws whatever it throws - a string, a JS error object. A handler
/// that reads `ex.Message` or tests `:? T` would read slots of something that is not a cell, so
/// a foreign value is wrapped: a thrown string becomes the message of a System.Exception,
/// anything else a System.Exception that says a runtime error occurred.
let private caughtAsException (caught: HL.Expr) : HL.Expr =
    let aggregateTag = int64 Js.QuoteLang.TypedPtr.Offsets.FSharpAggregateTag
    let stringTag = Js.IR.Types.HeapTag.String
    let tagId = freshIdent "caught_tag"
    let tag = HL.Var tagId
    let isHeapReference =
        HL.Op(
            IAnd W64,
            [ HL.Op(ICmp(W64, Eq), [ HL.Op(IAnd W64, [ caught; intLit 7L ]); intLit 0L ])
              HL.Op(ICmp(W64, Ne), [ caught; intLit 0L ]) ])
    let wrap (message: HL.Expr) = cellNew "__FSharpExn" [ StringValue; StringValue ] [ stringLit "|System.Exception|"; message ]
    let foreign = wrap (stringLit "A runtime error occurred.")
    HL.IfRawBool(
        isHeapReference,
        HL.Let(
            [ tagId ],
            // The first byte of a heap object is its type tag. The address is used at once and
            // not kept: nothing between computing it and the load can move the object.
            HL.Load(W8, LoadKind.stated ValueKind.Int, HL.Op(IAdd W64, [ HL.HeapBase; caught ])),
            HL.IfRawBool(
                HL.Op(ICmp(W64, Eq), [ tag; intLit aggregateTag ]),
                caught,
                HL.IfRawBool(HL.Op(ICmp(W64, Eq), [ tag; intLit stringTag ]), wrap caught, foreign))),
        foreign)

let [<Literal>] private PlainExceptionChain = "|System.Exception|"
let [<Literal>] private ArgumentExceptionChain = "|System.ArgumentException|System.SystemException|System.Exception|"
let [<Literal>] private InvalidOperationExceptionChain = "|System.InvalidOperationException|System.SystemException|System.Exception|"
let [<Literal>] private NotSupportedChain = "|System.NotSupportedException|System.SystemException|System.Exception|"
let [<Literal>] private KeyNotFoundChain = "|System.Collections.Generic.KeyNotFoundException|System.SystemException|System.Exception|"
let [<Literal>] private ArgumentOutOfRangeChain = "|System.ArgumentOutOfRangeException|System.ArgumentException|System.SystemException|System.Exception|"
let [<Literal>] private ArgumentChain = "|System.ArgumentException|System.SystemException|System.Exception|"
let [<Literal>] private IndexOutOfRangeChain = "|System.IndexOutOfRangeException|System.SystemException|System.Exception|"

// ---------------------------------------------------------------------------
// BOUNDS. `a.[i]` and `a.[i] <- v` on an F# array, and `s.[i]` on a string, throw IndexOutOfRangeException when `i`
// is outside 0 .. a.Length - 1, as in .NET (the unchecked read returned a sentinel, and the
// unchecked write stored past the array). The test is one unsigned comparison: the index is a
// sign-extended int32, so its low 32 bits read as unsigned are >= any length exactly when it
// is negative or too large. The length is an inline header load.
// ---------------------------------------------------------------------------

/// `access array index`, preceded by the bounds check when `shape` is an F# array.
/// `operands` are bound after the index and before the check (the stored value of a write: F#
/// evaluates all three operands before the store can fail).
let private withArrayBoundsCheck (shape: ValueShape) (array: HL.Expr) (index: HL.Expr) (operands: (Ident.Ident * HL.Expr) list) (access: HL.Expr -> HL.Expr -> HL.Expr) : HL.Expr =
    let bindOperands body =
        let mutable result = body
        for id, value in List.rev operands do result <- HL.Let([ id ], value, result)
        result
    match shape with
    | ArrayValue _ ->
        let arrayId = freshIdent "bounds_array"
        let indexId = freshIdent "bounds_index"
        let a, i = HL.Var arrayId, HL.Var indexId
        let outOfRange =
            HL.Op(ICmp(W64, Ge), [ HL.Op(IAnd W64, [ i; intLit 0xFFFFFFFFL ]); arrayLengthForShape shape a ])
        HL.Let(
            [ arrayId ],
            array,
            HL.Let(
                [ indexId ],
                index,
                bindOperands
                    (HL.IfRawBool(
                        outOfRange,
                        throwExn IndexOutOfRangeChain (stringLit "Index was outside the bounds of the array."),
                        access a i))))
    | _ -> bindOperands (access array index)

/// `s.[i]`, with the same test as an array. The exception is .NET's too: IndexOutOfRangeException
/// with the array message.
let private stringCharChecked (source: HL.Expr) (index: HL.Expr) : HL.Expr =
    let sourceId = freshIdent "bounds_string"
    let indexId = freshIdent "bounds_index"
    let s, i = HL.Var sourceId, HL.Var indexId
    let outOfRange =
        HL.Op(ICmp(W64, Ge), [ HL.Op(IAnd W64, [ i; intLit 0xFFFFFFFFL ]); lowerLengthValue { Expr = s; Shape = StringValue } ])
    HL.Let(
        [ sourceId ],
        source,
        HL.Let(
            [ indexId ],
            index,
            HL.IfRawBool(
                outOfRange,
                throwExn IndexOutOfRangeChain (stringLit "Index was outside the bounds of the array."),
                lowerStringCharCodeAtValue s i)))

// ---------------------------------------------------------------------------
// SPAN / MEMORY / ARRAYPOOL / ARRAYBUFFERWRITER (moving-GC-safe triples).
//
// Span<'T>, ReadOnlySpan<'T>, Memory<'T>, and ReadOnlyMemory<'T> are ALL
// represented as an immutable 3-slot managed record:
//   slot 0: backing array (GC root, mask bit 0 = 1)
//   slot 1: offset (raw i32, mask bit 1 = 0)
//   slot 2: length (raw i32, mask bit 2 = 0)
// No interior pointers exist anywhere, so a compacting/moving GC relocates the
// backing array cleanly. Slicing allocates a new triple sharing the backing
// array. String-backed ReadOnlySpan<char>/ReadOnlyMemory<char> copy the slice
// into a fresh char[] so every operation uses one uniform representation.
// ---------------------------------------------------------------------------

let private lowerSpanFromArray (elemShape: ValueShape) (arr: LoweredExpr) : HL.Expr =
    let arrId = freshIdent "span_arr"
    let a = HL.Var arrId
    HL.Let(
        [ arrId ],
        arr.Expr,
        HL.IfRawBool(
            isNullManagedRef a,
            spanEmptyValue (),
            spanTripleNew a (intLit 0L) (arrayLengthForShape (ArrayValue elemShape) a)))

let private lowerSpanFromArrayRange (elemShape: ValueShape) (arr: LoweredExpr) (startVal: LoweredExpr) (lenVal: LoweredExpr) : HL.Expr =
    let arrId = freshIdent "span_arr"
    let startId = freshIdent "span_start"
    let lenId = freshIdent "span_len"
    let totalId = freshIdent "span_total"
    let a, s, l, total = HL.Var arrId, HL.Var startId, HL.Var lenId, HL.Var totalId
    let badRange =
        HL.Op(IOr W64, [
            HL.Op(ICmp(W64, Lt), [ s; intLit 0L ])
            HL.Op(IOr W64, [
                HL.Op(ICmp(W64, Lt), [ l; intLit 0L ])
                HL.Op(IOr W64, [
                    HL.Op(ICmp(W64, Gt), [ s; total ])
                    HL.Op(ICmp(W64, Gt), [ l; HL.Op(ISub W64, [ total; s ]) ])
                ])
            ])
        ])
    HL.Let(
        [ arrId ],
        arr.Expr,
        HL.Let(
            [ startId ],
            coerceIntExpr W64 startVal.Expr startVal.Shape,
            HL.Let(
                [ lenId ],
                coerceIntExpr W64 lenVal.Expr lenVal.Shape,
                HL.IfRawBool(
                    isNullManagedRef a,
                    HL.IfRawBool(
                        HL.Op(IOr W64, [ HL.Op(ICmp(W64, Ne), [ s; intLit 0L ]); HL.Op(ICmp(W64, Ne), [ l; intLit 0L ]) ]),
                        throwExn ArgumentOutOfRangeChain (stringLit "Specified argument was out of the range of valid values."),
                        spanEmptyValue ()),
                    HL.Let(
                        [ totalId ],
                        arrayLengthForShape (ArrayValue elemShape) a,
                        HL.IfRawBool(
                            badRange,
                            throwExn ArgumentOutOfRangeChain (stringLit "Specified argument was out of the range of valid values."),
                            spanTripleNew a s l))))))

let private lowerSpanFromArrayStart (elemShape: ValueShape) (arr: LoweredExpr) (startVal: LoweredExpr) : HL.Expr =
    let arrId = freshIdent "span_arr"
    let startId = freshIdent "span_start"
    let totalId = freshIdent "span_total"
    let a, s, total = HL.Var arrId, HL.Var startId, HL.Var totalId
    let badRange =
        HL.Op(IOr W64, [
            HL.Op(ICmp(W64, Lt), [ s; intLit 0L ])
            HL.Op(ICmp(W64, Gt), [ s; total ])
        ])
    HL.Let(
        [ arrId ],
        arr.Expr,
        HL.Let(
            [ startId ],
            coerceIntExpr W64 startVal.Expr startVal.Shape,
            HL.IfRawBool(
                isNullManagedRef a,
                HL.IfRawBool(
                    HL.Op(ICmp(W64, Ne), [ s; intLit 0L ]),
                    throwExn ArgumentOutOfRangeChain (stringLit "Specified argument was out of the range of valid values."),
                    spanEmptyValue ()),
                HL.Let(
                    [ totalId ],
                    arrayLengthForShape (ArrayValue elemShape) a,
                    HL.IfRawBool(
                        badRange,
                        throwExn ArgumentOutOfRangeChain (stringLit "Specified argument was out of the range of valid values."),
                        spanTripleNew a s (HL.Op(ISub W64, [ total; s ])))))))

let private lowerSpanFromStringRange (str: LoweredExpr) (startOpt: LoweredExpr option) (lenOpt: LoweredExpr option) : HL.Expr =
    let strId = freshIdent "span_str"
    let totalId = freshIdent "span_str_total"
    let startId = freshIdent "span_str_start"
    let lenId = freshIdent "span_str_len"
    let bufId = freshIdent "span_str_buf"
    let iId = freshIdent "span_str_i"
    let text, total, s, l, buf, i =
        HL.Var strId, HL.Var totalId, HL.Var startId, HL.Var lenId, HL.Var bufId, HL.Var iId
    let startExpr =
        match startOpt with
        | Some v -> coerceIntExpr W64 v.Expr v.Shape
        | None -> intLit 0L
    let lenExpr =
        match lenOpt with
        | Some v -> coerceIntExpr W64 v.Expr v.Shape
        | None -> HL.Op(ISub W64, [ total; s ])
    let badRange =
        HL.Op(IOr W64, [
            HL.Op(ICmp(W64, Lt), [ s; intLit 0L ])
            HL.Op(IOr W64, [
                HL.Op(ICmp(W64, Lt), [ l; intLit 0L ])
                HL.Op(IOr W64, [
                    HL.Op(ICmp(W64, Gt), [ s; total ])
                    HL.Op(ICmp(W64, Gt), [ l; HL.Op(ISub W64, [ total; s ]) ])
                ])
            ])
        ])
    let copyLoop =
        HL.Let(
            [ bufId ],
            fsharpFixedArrayAlloc CharValue l,
            HL.Let(
                [ iId ],
                intLit 0L,
                HL.Seq(
                    HL.rawBoolWhileLoop
                        (HL.Op(ICmp(W64, Lt), [ i; l ]))
                        (HL.Seq(
                            fsharpArraySetRawForShape CharValue buf i (lowerStringCharCodeAtValue text (HL.Op(IAdd W64, [ s; i ]))),
                            HL.Set(iId, HL.Op(IAdd W64, [ i; intLit 1L ])))),
                    spanTripleNew buf (intLit 0L) l)))
    let nullCheck =
        match startOpt, lenOpt with
        | None, None -> spanEmptyValue ()
        | _ ->
            let nonZeroStart =
                match startOpt with
                | Some _ -> HL.Op(ICmp(W64, Ne), [ s; intLit 0L ])
                | None -> intLit 0L
            let nonZeroLen =
                match lenOpt with
                | Some _ -> HL.Op(ICmp(W64, Ne), [ l; intLit 0L ])
                | None -> intLit 0L
            HL.IfRawBool(
                HL.Op(IOr W64, [ nonZeroStart; nonZeroLen ]),
                throwExn ArgumentOutOfRangeChain (stringLit "Specified argument was out of the range of valid values."),
                spanEmptyValue ())
    HL.Let(
        [ strId ],
        str.Expr,
        HL.IfRawBool(
            isNullManagedRef text,
            (match startOpt, lenOpt with
             | None, None -> spanEmptyValue ()
             | _ ->
                 HL.Let(
                     [ startId ],
                     startExpr,
                     HL.Let(
                         [ lenId ],
                         (match lenOpt with Some v -> coerceIntExpr W64 v.Expr v.Shape | None -> intLit 0L),
                         nullCheck))),
            HL.Let(
                [ totalId ],
                lowerLengthValue { Expr = text; Shape = StringValue },
                HL.Let(
                    [ startId ],
                    startExpr,
                    HL.Let(
                        [ lenId ],
                        lenExpr,
                        HL.IfRawBool(
                            badRange,
                            throwExn ArgumentOutOfRangeChain (stringLit "Specified argument was out of the range of valid values."),
                            HL.IfRawBool(
                                HL.Op(ICmp(W64, Eq), [ l; intLit 0L ]),
                                spanEmptyValue (),
                                copyLoop)))))))

let private lowerSpanGet (span: LoweredExpr) (indexVal: LoweredExpr) : HL.Expr =
    let elemShape = arrayElementShape span.Shape
    let spanId = freshIdent "span_get"
    let indexId = freshIdent "span_get_i"
    let s, i = HL.Var spanId, HL.Var indexId
    let outOfRange =
        HL.Op(ICmp(W64, Ge), [ HL.Op(IAnd W64, [ i; intLit 0xFFFFFFFFL ]); spanTripleLength s ])
    HL.Let(
        [ spanId ],
        span.Expr,
        HL.Let(
            [ indexId ],
            coerceIntExpr W64 indexVal.Expr indexVal.Shape,
            HL.IfRawBool(
                outOfRange,
                throwExn IndexOutOfRangeChain (stringLit "Index was outside the bounds of the array."),
                arrayGetForShape (ArrayValue elemShape) (spanTripleArray elemShape s) (HL.Op(IAdd W64, [ spanTripleOffset s; i ])))))

let private lowerSpanSet (span: LoweredExpr) (indexVal: LoweredExpr) (value: LoweredExpr) : HL.Expr =
    let elemShape = arrayElementShape span.Shape
    let spanId = freshIdent "span_set"
    let indexId = freshIdent "span_set_i"
    let valId = freshIdent "span_set_v"
    let s, i = HL.Var spanId, HL.Var indexId
    let outOfRange =
        HL.Op(ICmp(W64, Ge), [ HL.Op(IAnd W64, [ i; intLit 0xFFFFFFFFL ]); spanTripleLength s ])
    HL.Let(
        [ spanId ],
        span.Expr,
        HL.Let(
            [ indexId ],
            coerceIntExpr W64 indexVal.Expr indexVal.Shape,
            HL.Let(
                [ valId ],
                value.Expr,
                HL.IfRawBool(
                    outOfRange,
                    throwExn IndexOutOfRangeChain (stringLit "Index was outside the bounds of the array."),
                    HL.Seq(
                        arraySetForShape
                            (ArrayValue elemShape)
                            (spanTripleArray elemShape s)
                            (HL.Op(IAdd W64, [ spanTripleOffset s; i ]))
                            { value with Expr = HL.Var valId },
                        intLit 0L)))))

let private lowerSpanSlice (span: LoweredExpr) (startVal: LoweredExpr) (lenOpt: LoweredExpr option) : HL.Expr =
    let elemShape = arrayElementShape span.Shape
    let spanId = freshIdent "span_slice"
    let startId = freshIdent "span_slice_start"
    let lenId = freshIdent "span_slice_len"
    let newLenId = freshIdent "span_slice_newlen"
    let s, st, l, nl = HL.Var spanId, HL.Var startId, HL.Var lenId, HL.Var newLenId
    match lenOpt with
    | None ->
        let bad =
            HL.Op(IOr W64, [
                HL.Op(ICmp(W64, Lt), [ st; intLit 0L ])
                HL.Op(ICmp(W64, Gt), [ st; l ])
            ])
        HL.Let(
            [ spanId ],
            span.Expr,
            HL.Let(
                [ startId ],
                coerceIntExpr W64 startVal.Expr startVal.Shape,
                HL.Let(
                    [ lenId ],
                    spanTripleLength s,
                    HL.IfRawBool(
                        bad,
                        throwExn ArgumentOutOfRangeChain (stringLit "Specified argument was out of the range of valid values."),
                        spanTripleNew (spanTripleArray elemShape s) (HL.Op(IAdd W64, [ spanTripleOffset s; st ])) (HL.Op(ISub W64, [ l; st ]))))))
    | Some lenVal ->
        let bad =
            HL.Op(IOr W64, [
                HL.Op(ICmp(W64, Lt), [ st; intLit 0L ])
                HL.Op(IOr W64, [
                    HL.Op(ICmp(W64, Lt), [ nl; intLit 0L ])
                    HL.Op(IOr W64, [
                        HL.Op(ICmp(W64, Gt), [ st; l ])
                        HL.Op(ICmp(W64, Gt), [ nl; HL.Op(ISub W64, [ l; st ]) ])
                    ])
                ])
            ])
        HL.Let(
            [ spanId ],
            span.Expr,
            HL.Let(
                [ startId ],
                coerceIntExpr W64 startVal.Expr startVal.Shape,
                HL.Let(
                    [ newLenId ],
                    coerceIntExpr W64 lenVal.Expr lenVal.Shape,
                    HL.Let(
                        [ lenId ],
                        spanTripleLength s,
                        HL.IfRawBool(
                            bad,
                            throwExn ArgumentOutOfRangeChain (stringLit "Specified argument was out of the range of valid values."),
                            spanTripleNew (spanTripleArray elemShape s) (HL.Op(IAdd W64, [ spanTripleOffset s; st ])) nl)))))

let private lowerSpanCopyTo (src: LoweredExpr) (dst: LoweredExpr) : HL.Expr =
    let elemShape = arrayElementShape src.Shape
    let srcId = freshIdent "span_copy_src"
    let dstId = freshIdent "span_copy_dst"
    let srcLenId = freshIdent "span_copy_srclen"
    let s, d, n = HL.Var srcId, HL.Var dstId, HL.Var srcLenId
    let arrShape = ArrayValue elemShape
    HL.Let(
        [ srcId ],
        src.Expr,
        HL.Let(
            [ dstId ],
            dst.Expr,
            HL.Let(
                [ srcLenId ],
                spanTripleLength s,
                HL.IfRawBool(
                    HL.Op(ICmp(W64, Gt), [ n; spanTripleLength d ]),
                    throwExn ArgumentExceptionChain (stringLit "Destination is too short."),
                    HL.IfRawBool(
                        HL.Op(ICmp(W64, Eq), [ n; intLit 0L ]),
                        intLit 0L,
                        HL.Seq(
                            lowerArrayBlitValue
                                { Expr = spanTripleArray elemShape s; Shape = arrShape }
                                (spanTripleOffset s)
                                { Expr = spanTripleArray elemShape d; Shape = arrShape }
                                (spanTripleOffset d)
                                n,
                            intLit 0L))))))

let private lowerSpanToArray (src: LoweredExpr) : HL.Expr =
    let elemShape = arrayElementShape src.Shape
    let srcId = freshIdent "span_toarray_src"
    let arrId = freshIdent "span_toarray_arr"
    let offId = freshIdent "span_toarray_off"
    let lenId = freshIdent "span_toarray_len"
    let dstId = freshIdent "span_toarray_dst"
    let iId = freshIdent "span_toarray_i"
    let s, a, off, n, dst, i =
        HL.Var srcId, HL.Var arrId, HL.Var offId, HL.Var lenId, HL.Var dstId, HL.Var iId
    let copyLoop =
        HL.Let(
            [ iId ],
            intLit 0L,
            HL.Seq(
                HL.rawBoolWhileLoop
                    (HL.Op(ICmp(W64, Lt), [ i; n ]))
                    (HL.Seq(
                        fsharpArraySetRawForShape elemShape dst i (arrayGetForShape (ArrayValue elemShape) a (HL.Op(IAdd W64, [ off; i ]))),
                        HL.Set(iId, HL.Op(IAdd W64, [ i; intLit 1L ])))),
                dst))
    HL.Let(
        [ srcId ],
        src.Expr,
        HL.Let(
            [ lenId ],
            spanTripleLength s,
            HL.Let(
                [ dstId ],
                fsharpFixedArrayAlloc elemShape n,
                HL.IfRawBool(
                    HL.Op(ICmp(W64, Eq), [ n; intLit 0L ]),
                    dst,
                    HL.Let(
                        [ arrId ],
                        spanTripleArray elemShape s,
                        HL.Let([ offId ], spanTripleOffset s, copyLoop))))))

let private abwShapes (elemShape: ValueShape) =
    [ ArrayValue elemShape; IntValue(W32, Signed) ]

let private abwNew (elemShape: ValueShape) (capacity: HL.Expr) : HL.Expr =
    let bufId = freshIdent "abw_buf"
    HL.Let(
        [ bufId ],
        fsharpFixedArrayAlloc elemShape capacity,
        cellNew "__FSharpArrayBufferWriter" (abwShapes elemShape) [ HL.Var bufId; intLit 0L ])

let private abwEnsureAndGetSpan (elemShape: ValueShape) (writer: LoweredExpr) (sizeHintOpt: LoweredExpr option) : HL.Expr =
    let wId = freshIdent "abw_w"
    let hintId = freshIdent "abw_hint"
    let needId = freshIdent "abw_need"
    let bufId = freshIdent "abw_curbuf"
    let writtenId = freshIdent "abw_written"
    let capId = freshIdent "abw_cap"
    let newCapId = freshIdent "abw_newcap"
    let newBufId = freshIdent "abw_newbuf"
    let w, hint, need, buf, written, cap, newCap, newBuf =
        HL.Var wId, HL.Var hintId, HL.Var needId, HL.Var bufId, HL.Var writtenId, HL.Var capId, HL.Var newCapId, HL.Var newBufId
    let shapes = abwShapes elemShape
    let arrShape = ArrayValue elemShape
    let grow =
        HL.Let(
            [ newCapId ],
            HL.Op(IAdd W64, [ cap; HL.IfRawBool(HL.Op(ICmp(W64, Gt), [ cap; need ]), cap, need) ]),
            HL.Let(
                [ newBufId ],
                fsharpFixedArrayAlloc elemShape newCap,
                HL.Seq(
                    HL.IfRawBool(
                        HL.Op(ICmp(W64, Gt), [ written; intLit 0L ]),
                        lowerArrayBlitValue { Expr = buf; Shape = arrShape } (intLit 0L) { Expr = newBuf; Shape = arrShape } (intLit 0L) written,
                        intLit 0L),
                    HL.Seq(
                        cellSet shapes 0 w newBuf,
                        spanTripleNew newBuf written (HL.Op(ISub W64, [ newCap; written ]))))))
    let body =
        HL.Let(
            [ needId ],
            HL.IfRawBool(HL.Op(ICmp(W64, Le), [ hint; intLit 0L ]), intLit 1L, hint),
            HL.Let(
                [ bufId ],
                cellGet shapes 0 w,
                HL.Let(
                    [ writtenId ],
                    cellGet shapes 1 w,
                    HL.Let(
                        [ capId ],
                        arrayLengthForShape arrShape buf,
                        HL.IfRawBool(
                            HL.Op(ICmp(W64, Gt), [ need; HL.Op(ISub W64, [ cap; written ]) ]),
                            grow,
                            spanTripleNew buf written (HL.Op(ISub W64, [ cap; written ])))))))
    HL.Let(
        [ wId ],
        writer.Expr,
        match sizeHintOpt with
        | None -> HL.Let([ hintId ], intLit 0L, body)
        | Some h ->
            HL.Let(
                [ hintId ],
                coerceIntExpr W64 h.Expr h.Shape,
                HL.IfRawBool(
                    HL.Op(ICmp(W64, Lt), [ hint; intLit 0L ]),
                    throwExn ArgumentExceptionChain (stringLit "Size hint must be non-negative."),
                    body)))

let private lowerArrayClear (elemShape: ValueShape) (arrExpr: HL.Expr) (countExpr: HL.Expr) : HL.Expr =
    let iId = freshIdent "arr_clear_i"
    let i = HL.Var iId
    HL.Let(
        [ iId ],
        intLit 0L,
        HL.rawBoolWhileLoop
            (HL.Op(ICmp(W64, Lt), [ i; countExpr ]))
            (HL.Seq(
                fsharpArraySetRawForShape elemShape arrExpr i (zeroValueForShape elemShape),
                HL.Set(iId, HL.Op(IAdd W64, [ i; intLit 1L ])))))

// ---------------------------------------------------------------------------
// CAPTURES. A closure environment, a ClosureConvert box and the variable behind a module-level
// value (which the functions that read it capture) are all slots the collector SCANS, and they
// are 32 bits wide. A raw scalar must not go there as it is: an int64 or an f64 would lose its
// high half, and a raw int32 that happens to equal the offset of a young object would be
// "forwarded" by the collector. What crosses is always a REFERENCE to a compact record with an
// exact layout (raw slots, mask bits clear - see CELLS):
//
//   the IMMUTABLE raw scalars a closure (or a `let rec` group) captures are copied into one
//       CAPTURE RECORD when the closure is built, and read back out of it at the top of each
//       function body (`closureCaptures`). A snapshot is the right meaning: the local cannot
//       change. (Not a tagged-or-boxed word per variable: the variable a closure captures must
//       not be the join of a conditional - ClosureConvert treats such a variable as assigned,
//       boxes it, and hands the closure a second box that still holds the value from before the
//       assignment.)
//   a MUTABLE raw scalar a closure captures lives in a REF CELL from its `let` onwards, so the
//       closure and the enclosing function share one variable. (A captured mutable of a
//       reference type is left to ClosureConvert's box, which is right for a reference.)
//   a module-level scalar - mutable or not - is a one-field cell (`scalarCellNew`); so is a
//       scalar boxed to `obj`.
// ---------------------------------------------------------------------------

// ---------------------------------------------------------------------------
// STRUCTURAL EQUALITY AND COMPARISON, generated from the type.
//
// F# `=`, `compare`, `<`, `max`, and everything keyed on them (`Set`, `Map`, `List.contains`,
// `distinct`, `sort`, `Dictionary` lookup) are STRUCTURAL on records, unions, tuples, lists,
// arrays, options and strings. The shared emitters decide from the ValueShape alone and so
// compared records and lists by reference, unions by tag only (`Tag 1u = Tag 2u` was true) and
// strings by address when ordering. Here every composite shape gets ONE generated function per
// operation - `eq(a, b)` returning a raw bool, `cmp(a, b)` returning -1 / 0 / 1 - which walks the
// value with the same layout derivation construction uses (`recordLayoutOfType`,
// `unionCaseLayoutOf`, the aggregate-slot conversions) and recurses through the functions of its
// parts, so a recursive type (a list, a tree) terminates. Scalars are compared inline.
//
// The generators are driven by the SHAPE, because that is what the shared emitters hand over;
// the checker type a record / union / class shape came from is recorded when the shape is taken
// (`nominalTypes`), and its fields are read from there.
//
// What F# says, and what is done:
//   int / char / enum / bool   by value, at the type's width and signedness
//   float                      `=` is IEEE (nan <> nan); `compare` orders nan below everything
//   string                     ordinal (String.CompareOrdinal), including the magnitude
//   tuple, record              field by field, in declaration order
//   union                      case index first, then the case's fields in order
//   option                     None < Some
//   list                       element by element; a proper prefix is smaller
//   array                      `=` element-wise; `compare` by LENGTH first, then element-wise
//   Set / Map                  as their sorted element lists (see SETS AND MAPS)
//   class                      reference identity for `=`; refused for `compare`
//
// REFUSED, loudly: [<CustomEquality>] / [<CustomComparison>] / a class overriding Equals (the
// user's method would have to be called; the corpus has none), [<NoEquality>] /
// [<NoComparison>], struct classes, functions. [<ReferenceEquality>] is reference identity.
// ---------------------------------------------------------------------------

type private GeneratedFn = Ident.Ident * HL.Params * Ident.Ident option * HL.Expr

/// The functions generated for one (key, value) instantiation of a hash table (see HASH TABLES).
type private HashTableFns =
    { /// (table, key) -> the entry, or 0.
      Find: Ident.Ident
      /// (table, key, hash) -> the entry, or 0.
      FindHashed: Ident.Ident
      /// (table, key, value, hash): add a key that is not present.
      AddNew: Ident.Ident
      /// (table, key, value): add, or replace the value of a key that is present.
      Set: Ident.Ident
      /// (table, key) -> raw bool: remove, answering whether the key was present.
      Remove: Ident.Ident }

/// The functions generated for one instantiation of a balanced tree (see SETS AND MAPS).
type private AvlFns =
    { Find: Ident.Ident
      Add: Ident.Ident
      Remove: Ident.Ident
      ToList: Ident.Ident }

// Dispatch depends on argument conversion and capture layout, not nominal types.
// In particular, ValueKind alone loses signedness, integer widths and the
// difference between a tagged float, an erased value and an ordinary reference.
type private ApplyRepresentation =
    | ApplyInt of Width * IntSign
    | ApplyEnum
    | ApplyChar
    | ApplyRawFloat
    | ApplyTaggedFloat
    | ApplyErased
    | ApplyReference

let private applyRepresentation = function
    | IntValue(w, s) -> ApplyInt(w, s)
    | EnumValue _ -> ApplyEnum
    | CharValue -> ApplyChar
    | RawFloat64Value -> ApplyRawFloat
    | FloatValue -> ApplyTaggedFloat
    | UnknownValue -> ApplyErased
    | _ -> ApplyReference

type private ApplySignature =
    { Parameters: ApplyRepresentation list
      Supplied: ApplyRepresentation list
      Result: ValueKind
      NoAlloc: bool
      NoPreempt: bool }

type private StructuralState =
    { EqFns: Dictionary<ValueShape, Ident.Ident>
      CmpFns: Dictionary<ValueShape, Ident.Ident>
      HashFns: Dictionary<ValueShape, Ident.Ident>
      HashTableFns: Dictionary<ValueShape * ValueShape, HashTableFns>
      /// Flat hash-set instantiations (no `values` parallel array).
      HashSetFns: Dictionary<ValueShape, HashTableFns>
      /// The identity table's instance: its entries are weak-key records (see the identity table).
      mutable IdentityTableFns: HashTableFns option
      TreeFns: Dictionary<ValueShape * ValueShape, AvlFns>
      /// The function behind `PhysicalHash` (see HASHING), minted on first use.
      mutable PhysicalHashFn: Ident.Ident option
      /// The text helpers behind `sprintf` (see PRINTF), by name.
      TextFns: Dictionary<string, Ident.Ident>
      ApplyFns: Dictionary<ApplySignature, Ident.Ident>
      Defs: ResizeArray<GeneratedFn> }

let private newStructuralState () =
    { EqFns = Dictionary<_, _>(shapeComparer)
      CmpFns = Dictionary<_, _>(shapeComparer)
      HashFns = Dictionary<_, _>(shapeComparer)
      HashTableFns = Dictionary<_, _>(shapePairComparer)
      HashSetFns = Dictionary<_, _>(shapeComparer)
      IdentityTableFns = None
      TreeFns = Dictionary<_, _>(shapePairComparer)
      PhysicalHashFn = None
      TextFns = Dictionary<_, _>()
      ApplyFns = Dictionary<_, _>()
      Defs = ResizeArray<_>() }

/// The functions generated for the entry being lowered. Reset by `buildEntryMain`.
let mutable private structural = newStructuralState ()


/// Module-level values that are integer LITERALS (`let displayBase = 0x560000000000L`): they take
/// no slot of the module record, a read is the literal (see MODULE-LEVEL VALUES). Keyed by the
/// negative pseudo-slot `TopValues` gives them.
let private topConstantBodies = Dictionary<int, FSharpExpr>()

/// STATIC SCALAR GLOBALS (option, off by default; the AOT front door turns it on). Module-level
/// integer scalars (mutable, or immutable with a computed initialiser) live in one static,
/// non-moving data area instead of one-field cells in the module record: 8 bytes each, at
/// `<staticsSymbol> + 8*i`, addressed absolutely (`Intrinsic.SymbolAddress`). The area is not
/// part of any heap: it is shared by every heap and CPU that runs the code, and no collector or
/// heap copy sees it. A value whose initialiser is an integer literal starts with that value
/// (`StaticsLayout.Initial`); any other is written by its initialiser. Floats and references keep
/// their module-record slots.
let mutable staticScalarGlobals = false
/// Link-time symbol of the static scalar area.
let mutable staticsSymbol = "__rbt_statics"

/// One static scalar: its binding, its byte offset in the area, and its initial value.
type StaticScalar = { Name: string; Offset: int; Initial: int64 }

/// The static scalar area of the last `buildEntryMain` (empty when the option is off).
type StaticsLayout =
    { Slots: StaticScalar list }
    member this.Size = 8 * this.Slots.Length
    /// The area's initial bytes (little-endian 64-bit words).
    member this.Bytes =
        let b = Array.zeroCreate<byte> this.Size
        for slot in this.Slots do
            BitConverter.GetBytes(slot.Initial).CopyTo(b, slot.Offset)
        b

let mutable private lastStatics : StaticsLayout = { Slots = [] }

/// HEAP-ENTRY ROOTS (option, off by default). A heap-entry root is a closure that starts running
/// on another heap (a spawned process, another CPU): it is passed to a HEAP-ENTRY PARAMETER, a
/// function-typed parameter carrying `[<HeapEntry>]` (any attribute of that name) or any
/// function-typed parameter of a function named in `heapEntryFunctions`. A function that passes
/// its own parameter on to a heap-entry parameter makes that parameter one too, so only the
/// innermost API needs marking. For each root (each call site whose argument is not such a
/// pass-through), the module values the closure can reach - through the functions it calls,
/// transitively - are computed. Such a heap cannot see another heap's objects, so a reached
/// module-level heap value that is MUTABLE (`let mutable` of a non-scalar, an array, a record
/// with a mutable field) is an error unless the binding carries `[<PerProc>]` (each heap gets its
/// own copy) or `[<Immutable>]` (filled by its initialiser, never written after). Each root's
/// module-record slot set (`HeapEntryRoot.Slots`) is what the runtime copies into the new heap.
let mutable heapEntryFunctions : Set<string> = Set.empty
/// Short type names (`CompiledName`) of the attributes the analysis recognises; settable, so a
/// host can use its own (the fsc OS declares these in `RcAttrs`).
let mutable heapEntryAttributeNames : Set<string> = Set.ofList [ "HeapEntryAttribute" ]
let mutable perProcAttributeNames : Set<string> = Set.ofList [ "PerProcAttribute" ]
let mutable immutableAttributeNames : Set<string> = Set.ofList [ "ImmutableAttribute" ]
/// "off" (default), "report" (record roots and violations), or "error" (a violation fails).
let mutable heapEntryCheck = "off"

/// One heap-entry root of the last `buildEntryMain`: where it is, the module-record slots it
/// reaches, and the violations (mutable module heap values reached without an attribute).
type HeapEntryRoot = { Site: string; Owner: string; Slots: int list; Violations: string list }

let mutable private lastRoots : HeapEntryRoot list = []

/// Store the module record in the context root `EmbedderModuleRoot` when it is built, in the
/// non-persistent mode too (off by default; the AOT front door turns it on: the runtime's
/// `rt_copy_graph` reads the record from there).
let mutable publishModuleRecord = false

/// Dynamic `.rbo` module-record root slot symbol: patched by the loader to `&RootBase[slot]`
/// (a GC-traced strong root) so stateful dynamic `.rbo` libraries do not capture `env.Globals`
/// into closure environments and do not collide on `EmbedderModuleRoot`.
let mutable dynamicModuleRootSymbol : string option = None

/// Emit "FSM1" zero-codegen Dinah interop metadata from the typed FCS AST + exact heap layouts.
let mutable emitFSharpMeta = false
/// Optional export filter when `emitFSharpMeta` is true (empty = export all public module funcs).
let mutable fsharpMetaExports : string list = []
let mutable private lastFSharpMetaModule : Js.FSharpBackend.MetaEmit.MetaModule option = None
let mutable private lastFSharpMetaLabelsList : string list = []
let lastFSharpMeta () = lastFSharpMetaModule
let lastFSharpMetaLabels () = lastFSharpMetaLabelsList

/// Symbol of root i's slot set (the AOT front door emits it).
let mutable slotSetSymbol : int -> string = sprintf "__rbt_slots$%d"
/// HIDDEN SLOT-SET ARGUMENTS. Every heap-entry parameter of a function gets a hidden extra
/// parameter after the declared ones: the address of the slot set of the root passed to it. A
/// root call site passes `slotSetSymbol i`; a pass-through call forwards its own hidden value;
/// `[<CompilerIntrinsic("heap_entry_slots")>] f` reads it inside the API (0 = copy everything).
let private heapEntryHidden = Dictionary<TopKey, int list>(HashIdentity.Structural)
let private rootSiteIndex = Dictionary<string, int>()
let private hiddenOfParam = Dictionary<FSharpMemberOrFunctionOrValue, Ident.Ident>(HashIdentity.Structural)
let private siteKey (callee: FSharpMemberOrFunctionOrValue) (i: int) (a: FSharpExpr) =
    let r = a.Range
    sprintf "%s|%d|%d|%d|%d|%s|%d" r.FileName r.StartLine r.StartColumn r.EndLine r.EndColumn callee.FullName i
let lastHeapEntryRoots () = lastRoots
let lastStaticsLayout () = lastStatics

/// `TopValues` slots at or above this are static scalars: (slot - base) is the index in the area.
let private staticSlotBase = 1 <<< 30
let private isStaticSlot (slot: int) = slot >= staticSlotBase

let private staticAddress (slot: int) : HL.Expr =
    HL.Op(IAdd W64, [ HL.Intrinsic(SymbolAddress staticsSymbol, []); HL.Lit(HL.LInt(int64 (8 * (slot - staticSlotBase)))) ])

/// Is this the shape of a raw scalar (no reference, no tag)?
let private isRawScalarShape (shape: ValueShape) = isRawIntegerShape shape || shape = RawFloat64Value

/// A raw scalar as a one-field cell: what an `obj` holds for `box 5`, and what the variable of
/// a module-level scalar holds. Exact layout (raw slot(s), mask bit clear), one allocation.
let private scalarCellNew (shape: ValueShape) (value: HL.Expr) : HL.Expr =
    let valueId = freshIdent "scalar"
    HL.Let([ valueId ], value, cellNew "__FSharpScalar" [ shape ] [ HL.Var valueId ])

let private nominalTypeOf (what: string) (shape: ValueShape) : FSharpType =
    match nominalTypes.TryGetValue shape with
    | true, ty -> ty
    | _ -> failwithf "typed-lower: %s over a value of shape %A, whose type was never seen" what shape

let private hasAttribute (ent: FSharpEntity) (attributeFullName: string) =
    try ent.Attributes |> Seq.exists (fun a -> (try a.AttributeType.FullName with _ -> "") = attributeFullName)
    with _ -> false

let private overridesMember (ent: FSharpEntity) (compiledName: string) =
    try
        ent.MembersFunctionsAndValues
        |> Seq.exists (fun m -> (try m.CompiledName = compiledName && m.IsOverrideOrExplicitInterfaceImplementation with _ -> false))
    with _ -> false

/// Does this type define its own Equals ([<CustomEquality>], or an override)? Its equality and hash
/// are then the user's methods (`customEqualityCall`, `customHashCall`).
let private hasCustomEquality (ent: FSharpEntity) =
    hasAttribute ent "Microsoft.FSharp.Core.CustomEqualityAttribute" || overridesMember ent "Equals"

/// USER-DEFINED EQUALITY. `a = b` over a type with its own Equals calls it, and its hash calls the
/// type's GetHashCode. Both are corpus members; the lowering installs these (they need its
/// environment) for the entry being compiled.
let private equalityOutsideLowering (ty: FSharpType) (_: HL.Expr) (_: HL.Expr) : HL.Expr =
    failwithf "typed-lower: user-defined equality of '%s' outside a lowering" (entityName ty.TypeDefinition)
let private hashOutsideLowering (ty: FSharpType) (_: HL.Expr) : HL.Expr =
    failwithf "typed-lower: user-defined hash of '%s' outside a lowering" (entityName ty.TypeDefinition)
let mutable private customEqualityCall = equalityOutsideLowering
let mutable private customHashCall = hashOutsideLowering

/// Is equality on this record / union type reference identity ([<ReferenceEquality>])? Refuses
/// the equality attributes that are not lowered.
let private isReferenceEqualityEntity (ent: FSharpEntity) =
    let name = entityName ent
    if hasAttribute ent "Microsoft.FSharp.Core.NoEqualityAttribute" then
        failwithf "typed-lower: equality over '%s', which is [<NoEquality>]" name
    hasAttribute ent "Microsoft.FSharp.Core.ReferenceEqualityAttribute"

let private refuseUnlessStructurallyComparable (ent: FSharpEntity) =
    let name = entityName ent
    if hasAttribute ent "Microsoft.FSharp.Core.CustomComparisonAttribute" || overridesMember ent "CompareTo" then
        failwithf "typed-lower: comparison over '%s', which defines its own CompareTo ([<CustomComparison>]): a user-defined comparison is not lowered" name
    if hasAttribute ent "Microsoft.FSharp.Core.NoComparisonAttribute"
       || hasAttribute ent "Microsoft.FSharp.Core.ReferenceEqualityAttribute" then
        failwithf "typed-lower: comparison over '%s', which has no structural comparison ([<NoComparison>] / [<ReferenceEquality>])" name

/// Shapes whose equality / comparison is a generated function.
let private isCompositeShape (shape: ValueShape) =
    match shape with
    | TupleValue _
    | AnonRecordValue _
    | OptionValue _
    | ValueOptionValue _
    | ResultValue _
    | ChoiceValue _
    | ListValue _
    | ArrayValue _
    | RecordValue _
    | GenericRecordValue _
    | UnionValue _
    | TypedSetValue _
    | TypedMapValue _ -> true
    | _ -> false

let private tupleElementShapes (shape: ValueShape) =
    match shape with
    | TupleValue elems -> elems
    | AnonRecordValue fields -> fields |> List.map snd
    | other -> failwithf "typed-lower: %A is not a tuple shape" other

let private tupleSlotValue (elemShapes: ValueShape list) (tuple: HL.Expr) (index: int) =
    slottedTupleGet elemShapes tuple index

let private optionPayload (elemShape: ValueShape) (option: HL.Expr) =
    slottedOptionGet elemShape option

let private rawAnd (left: HL.Expr) (right: HL.Expr) = HL.Op(IAnd W64, [ left; right ])
let private rawIsZero (value: HL.Expr) = HL.Op(ICmp(W64, Eq), [ value; intLit 0L ])
let private rawNonZero (value: HL.Expr) = HL.Op(ICmp(W64, Ne), [ value; intLit 0L ])
let private rawSame (left: HL.Expr) (right: HL.Expr) = HL.Op(ICmp(W64, Eq), [ left; right ])
let private rawLt (a: HL.Expr) (b: HL.Expr) = HL.Op(ICmp(W64, Lt), [ a; b ])
let private rawGe (a: HL.Expr) (b: HL.Expr) = HL.Op(ICmp(W64, Ge), [ a; b ])
let private rawAdd (a: HL.Expr) (b: HL.Expr) = HL.Op(IAdd W64, [ a; b ])
let private rawSub (a: HL.Expr) (b: HL.Expr) = HL.Op(ISub W64, [ a; b ])

/// The case index of a union value (the stored tag is an SMI; an immediate nullary case is one too).
let private unionCaseIndexOf (value: HL.Expr) = untagIntFromHiddenSlot W32 Signed (compactUnionTag value)

/// Bind both operands so each is evaluated once, whatever the emitter handed over.
let private bindOperands (prefix: string) (a: HL.Expr) (b: HL.Expr) (body: HL.Expr -> HL.Expr -> HL.Expr) =
    let aId = freshIdent (prefix + "_a")
    let bId = freshIdent (prefix + "_b")
    HL.Let([ aId ], a, HL.Let([ bId ], b, body (HL.Var aId) (HL.Var bId)))

let private intCompareFor (shape: ValueShape) (cmp: CmpOp) (a: HL.Expr) (b: HL.Expr) =
    match shape with
    | IntValue(w, sign) -> Ops.op(Ops.FSharpIntCompare(w, (sign = Unsigned), cmp), [ a; b ])
    | CharValue -> Ops.op(Ops.FSharpIntCompare(W32, true, cmp), [ a; b ])
    | _ -> Ops.op(Ops.FSharpIntCompare(W32, false, cmp), [ a; b ])

// --- equality -----------------------------------------------------------------------------

let private treeNodeShape = UnknownValue
let private treeLeft (keyShape: ValueShape) (valueShape: ValueShape) (node: HL.Expr) =
    compactRecordFieldGet treeNodeShape false node (avlNodeLeftSlot keyShape valueShape)
let private treeRight (keyShape: ValueShape) (valueShape: ValueShape) (node: HL.Expr) =
    compactRecordFieldGet treeNodeShape false node (avlNodeRightSlot keyShape valueShape)

// A shared subtree can be skipped only if comparing an entry to itself is a no-op.
// In particular, floats can be NaN and a custom Equals must still be called.
let private identityImpliesEqual shape =
    match shape with
    | IntValue _ | CharValue | EnumValue _ | StringValue -> true
    | RecordValue _ | GenericRecordValue _ | UnionValue _ ->
        not (hasCustomEquality (nominalTypeOf "equality" shape).TypeDefinition)
    | _ -> false

/// The effectful tree hook is installed alongside the ordinary emitter hook below. Keeping
/// helper generation in the same trampoline preserves the old depth-first ID/definition order.
let mutable private treeToListLoweringHook : LoweredExpr -> Lowering<LoweredExpr> =
    fun _ -> failwith "typed-lower: tree helper outside a lowering"
/// `a = b` for two values of `shape`, as a raw bool. A recursive child is generated
/// before the parent resumes: the trampoline preserves DFS ID order and postorder defs.
let rec private structuralEqLowering (shape: ValueShape) (a: HL.Expr) (b: HL.Expr) : Lowering<HL.Expr> =
    lowering {
        match shape with
        | IntValue _
        | CharValue
        | EnumValue _ -> return intCompareFor shape Eq a b
        | FloatValue
        | RawFloat64Value
        | StringValue -> return eqExprShapeDriven { Expr = a; Shape = shape } { Expr = b; Shape = shape }
        | FunctionValue _ -> return failwith "typed-lower: equality over a function value"
        | ClassValue(name, _) ->
            match nominalTypes.TryGetValue shape with
            | true, ty when ty.HasTypeDefinition ->
                let ent = ty.TypeDefinition
                if hasAttribute ent "Microsoft.FSharp.Core.CustomEqualityAttribute" || overridesMember ent "Equals" then
                    failwithf "typed-lower: equality over '%s', which overrides Equals: a user-defined equality is not lowered" name
                if ent.IsValueType then failwithf "typed-lower: equality over the struct type '%s' is not lowered" name
            | _ -> ()
            return rawSame a b
        | _ when isCompositeShape shape ->
            let! id = eqFnLowering shape
            return HL.PlainClosureCall(HL.Var id, [ a; b ])
        | _ -> return rawSame a b
    }

and private eqFnLowering (shape: ValueShape) : Lowering<Ident.Ident> =
    lowering {
        match structural.EqFns.TryGetValue shape with
        | true, id -> return id
        | _ ->
            let id = freshOfShape "eq_fn" int32Shape
            structural.EqFns[shape] <- id
            let aId = freshOfShape "eq_a" shape
            let bId = freshOfShape "eq_b" shape
            let! body = eqBodyLowering shape (HL.Var aId) (HL.Var bId)
            structural.Defs.Add(id, HL.Params.plain [ aId; bId ], None, body)
            return id
    }

and private eqBodyLowering (shape: ValueShape) (a: HL.Expr) (b: HL.Expr) : Lowering<HL.Expr> =
    lowering {
        let allOf (tests: HL.Expr list) =
            let mutable result = intLit 1L
            for test in List.rev tests do result <- HL.IfRawBool(test, result, intLit 0L)
            result
        let unlessSame body = HL.IfRawBool(rawSame a b, intLit 1L, body)
        let listsEqual (elemShape: ValueShape) (a: HL.Expr) (b: HL.Expr) =
            lowering {
                let curAId = freshIdent "eq_cur_a"
                let curBId = freshIdent "eq_cur_b"
                let resultId = freshIdent "eq_result"
                let curA, curB, result = HL.Var curAId, HL.Var curBId, HL.Var resultId
                let! test = structuralEqLowering elemShape (listHeadValueForShape elemShape curA) (listHeadValueForShape elemShape curB)
                return
                    HL.Let(
                        [ curAId ], a,
                        HL.Let(
                            [ curBId ], b,
                            HL.Let(
                                [ resultId ], intLit 1L,
                                HL.Seq(
                                    HL.rawBoolWhileLoop
                                        (rawAnd (rawAnd (listIsConsRaw curA) (listIsConsRaw curB)) (rawNonZero result))
                                        (HL.IfRawBool(test,
                                            HL.Seq(HL.Set(curAId, listTailUnchecked curA), HL.Set(curBId, listTailUnchecked curB)),
                                            HL.Set(resultId, intLit 0L))),
                                    rawAnd (rawNonZero result) (rawAnd (listIsEmptyRaw curA) (listIsEmptyRaw curB))))))
            }
        match shape with
        | TupleValue _
        | AnonRecordValue _ ->
            let elemShapes = tupleElementShapes shape
            let! tests =
                elemShapes
                |> List.mapi (fun i elemShape -> elemShape, i)
                |> Lowering.mapList (fun (elemShape, i) ->
                    structuralEqLowering elemShape (tupleSlotValue elemShapes a i) (tupleSlotValue elemShapes b i))
            return allOf tests
        | OptionValue elemShape
        | ValueOptionValue elemShape ->
            let! test = structuralEqLowering elemShape (optionPayload elemShape a) (optionPayload elemShape b)
            return HL.IfRawBool(privateOptionSomeTest a,
                HL.IfRawBool(privateOptionSomeTest b, test, intLit 0L),
                HL.IfRawBool(privateOptionSomeTest b, intLit 0L, intLit 1L))
        | ResultValue(okShape, errorShape) ->
            let payload s v = aggregateSlotLoadExprForShape s (compactUnionField v 0)
            let! okTest = structuralEqLowering okShape (payload okShape a) (payload okShape b)
            let! errorTest = structuralEqLowering errorShape (payload errorShape a) (payload errorShape b)
            return HL.IfRawBool(privateResultOkTest a,
                HL.IfRawBool(privateResultOkTest b, okTest, intLit 0L),
                HL.IfRawBool(privateResultOkTest b, intLit 0L, errorTest))
        | ListValue elemShape ->
            let! body = listsEqual elemShape a b
            return unlessSame body
        | TypedSetValue _ | TypedMapValue _ ->
            let entry, canSkipShared =
                match shape with
                | TypedMapValue(k, v) -> TupleValue [ k; v ], identityImpliesEqual k && identityImpliesEqual v
                | TypedSetValue k -> k, identityImpliesEqual k
                | _ -> failwith "not a tree"
            let keyShape, valShape =
                match shape with
                | TypedMapValue(k, v) -> k, v
                | TypedSetValue k -> k, EnumValue "__FSharpSetNoValue"
                | _ -> failwith "not a tree"
            let heightOf (tree: HL.Expr) =
                HL.IfRawBool(
                    rawNonZero tree,
                    compactRecordFieldGet hashTableCountShape false tree (avlNodeHeightSlot keyShape valShape),
                    intLit 0L)
            let node t =
                match shape with
                | TypedMapValue _ -> t
                | _ -> tupleSlotValue [ entry ] t 0
            let! sameRoot = structuralEqLowering entry (node a) (node b)
            let! sameLeft = structuralEqLowering shape (treeLeft keyShape valShape a) (treeLeft keyShape valShape b)
            let! sameRight = structuralEqLowering shape (treeRight keyShape valShape a) (treeRight keyShape valShape b)
            let valId prefix = Ident.withKind ValueKind.Value (freshIdent prefix)
            let stackAId, stackBId = valId "eq_stack_a", valId "eq_stack_b"
            let spAId, spBId = freshIdent "eq_sp_a", freshIdent "eq_sp_b"
            let curAId, curBId = valId "eq_cur_a", valId "eq_cur_b"
            let nAId, nBId = valId "eq_n_a", valId "eq_n_b"
            let resultId = freshIdent "eq_tree_res"
            let stackA, stackB = HL.Var stackAId, HL.Var stackBId
            let spA, spB = HL.Var spAId, HL.Var spBId
            let curA, curB = HL.Var curAId, HL.Var curBId
            let nA, nB = HL.Var nAId, HL.Var nBId
            let result = HL.Var resultId
            let! stepEq = structuralEqLowering entry (node nA) (node nB)
            let pushLeft (stack: HL.Expr) (spId: Ident.Ident) (sp: HL.Expr) (curId: Ident.Ident) (cur: HL.Expr) =
                HL.Seq(
                    emitIgnored (fsharpArraySetRaw stack sp cur) (intLit 0L),
                    HL.Seq(
                        HL.Set(spId, rawAdd sp (intLit 1L)),
                        HL.Set(curId, treeLeft keyShape valShape cur)))
            let lockstepPush =
                HL.rawBoolWhileLoop
                    (rawAnd (rawNonZero curA) (rawNonZero curB))
                    (if canSkipShared then
                        HL.IfRawBool(
                            rawSame curA curB,
                            HL.Seq(HL.Set(curAId, intLit 0L), HL.Set(curBId, intLit 0L)),
                            HL.Seq(pushLeft stackA spAId spA curAId curA, pushLeft stackB spBId spB curBId curB))
                     else
                        HL.Seq(pushLeft stackA spAId spA curAId curA, pushLeft stackB spBId spB curBId curB))
            let drainLeft (stack: HL.Expr) (spId: Ident.Ident) (sp: HL.Expr) (curId: Ident.Ident) (cur: HL.Expr) =
                HL.rawBoolWhileLoop (rawNonZero cur) (pushLeft stack spId sp curId cur)
            let popAndCompare =
                HL.IfRawBool(
                    rawAnd (HL.Op(ICmp(W64, Gt), [ spA; intLit 0L ])) (HL.Op(ICmp(W64, Gt), [ spB; intLit 0L ])),
                    HL.Seq(
                        HL.Set(spAId, rawSub spA (intLit 1L)),
                        HL.Seq(
                            HL.Set(spBId, rawSub spB (intLit 1L)),
                            HL.Seq(
                                HL.Set(nAId, fsharpArrayGetRaw UnknownValue stackA spA),
                                HL.Seq(
                                    HL.Set(nBId, fsharpArrayGetRaw UnknownValue stackB spB),
                                    HL.IfRawBool(
                                        stepEq,
                                        HL.Seq(
                                            HL.Set(curAId, treeRight keyShape valShape nA),
                                            HL.Set(curBId, treeRight keyShape valShape nB)),
                                        HL.Set(resultId, intLit 0L)))))),
                    HL.IfRawBool(
                        HL.Op(IOr W64, [
                            HL.Op(ICmp(W64, Gt), [ spA; intLit 0L ])
                            HL.Op(ICmp(W64, Gt), [ spB; intLit 0L ])
                        ]),
                        HL.Set(resultId, intLit 0L),
                        intLit 0L))
            let cursorBody =
                HL.Let([ stackAId ], fsharpFixedArrayAlloc UnknownValue (heightOf a),
                    HL.Let([ stackBId ], fsharpFixedArrayAlloc UnknownValue (heightOf b),
                        HL.Let([ spAId ], intLit 0L,
                            HL.Let([ spBId ], intLit 0L,
                                HL.Let([ curAId ], a,
                                    HL.Let([ curBId ], b,
                                        HL.Let([ nAId ], intLit 0L,
                                            HL.Let([ nBId ], intLit 0L,
                                                HL.Let([ resultId ], intLit 1L,
                                                    HL.Seq(
                                                        HL.rawBoolWhileLoop
                                                            (rawAnd
                                                                (rawNonZero result)
                                                                (HL.Op(IOr W64, [
                                                                    rawNonZero curA
                                                                    HL.Op(IOr W64, [
                                                                        rawNonZero curB
                                                                        HL.Op(IOr W64, [
                                                                            HL.Op(ICmp(W64, Gt), [ spA; intLit 0L ])
                                                                            HL.Op(ICmp(W64, Gt), [ spB; intLit 0L ])
                                                                        ])
                                                                    ])
                                                                ])))
                                                            (HL.Seq(
                                                                lockstepPush,
                                                                HL.Seq(
                                                                    drainLeft stackA spAId spA curAId curA,
                                                                    HL.Seq(
                                                                        drainLeft stackB spBId spB curBId curB,
                                                                        popAndCompare)))),
                                                        result))))))))))
            let twoStackCheck =
                HL.IfRawBool(rawIsZero a, intLit 1L, cursorBody)
            let countMatch =
                rawSame (treeCountForShapes keyShape valShape a) (treeCountForShapes keyShape valShape b)
            if not canSkipShared then
                return HL.IfRawBool(countMatch, twoStackCheck, intLit 0L)
            else
                let aligned =
                    rawSame
                        (treeCountForShapes keyShape valShape (treeLeft keyShape valShape a))
                        (treeCountForShapes keyShape valShape (treeLeft keyShape valShape b))
                return unlessSame (
                    HL.IfRawBool(countMatch,
                        HL.IfRawBool(aligned, allOf [ sameLeft; sameRoot; sameRight ], twoStackCheck),
                        intLit 0L))
        | ArrayValue elemShape ->
            let lenId = freshIdent "eq_len"
            let iId = freshIdent "eq_i"
            let resultId = freshIdent "eq_result"
            let len, i, result = HL.Var lenId, HL.Var iId, HL.Var resultId
            let! test = structuralEqLowering elemShape (arrayGetForShape shape a i) (arrayGetForShape shape b i)
            return unlessSame (
                HL.Let([ lenId ], arrayLengthForShape shape a,
                    HL.IfRawBool(HL.Op(ICmp(W64, Ne), [ len; arrayLengthForShape shape b ]), intLit 0L,
                        HL.Let([ iId ], intLit 0L,
                            HL.Let([ resultId ], intLit 1L,
                                HL.Seq(
                                    HL.rawBoolWhileLoop
                                        (rawAnd (HL.Op(ICmp(W64, Lt), [ i; len ])) (rawNonZero result))
                                        (HL.IfRawBool(test, HL.Set(iId, HL.Op(IAdd W64, [ i; intLit 1L ])), HL.Set(resultId, intLit 0L))),
                                    result))))))
        | RecordValue _
        | GenericRecordValue _ ->
            let ty = nominalTypeOf "equality" shape
            if hasCustomEquality ty.TypeDefinition then return customEqualityCall ty a b
            elif isReferenceEqualityEntity ty.TypeDefinition then return rawSame a b
            else
                let _, fields, _, scanned = recordLayoutOfType ty
                let! tests =
                    Lowering.mapList
                        (fun ((slot, f, fieldShape): int * FSharpField * ValueShape) ->
                            structuralEqLowering fieldShape
                                (recordRepresentationLoad ty scanned fieldShape f.IsMutable a slot f)
                                (recordRepresentationLoad ty scanned fieldShape f.IsMutable b slot f))
                        fields
                return unlessSame (allOf tests)
        | UnionValue _
        | ChoiceValue _ ->
            let ty = nominalTypeOf "equality" shape
            let ent = ty.TypeDefinition
            if hasCustomEquality ent then return customEqualityCall ty a b
            elif isReferenceEqualityEntity ent then return rawSame a b
            else
                let tagId = freshIdent "eq_tag"
                let tag = HL.Var tagId
                let cases =
                    ent.UnionCases
                    |> Seq.mapi (fun index case -> index, unionCaseLayoutOf ty case)
                    |> Seq.filter (fun (_, (fields, _, _)) -> not fields.IsEmpty)
                    |> List.ofSeq
                // foldBack calls a case's children from the last case towards the first.
                let mutable byCase = intLit 1L
                for (index, (fields, _, scanned)) in List.rev cases do
                    let! tests =
                        Lowering.mapList
                            (fun (slot, _, fieldShape) ->
                                structuralEqLowering fieldShape
                                    (recordFieldLoad scanned fieldShape false a slot)
                                    (recordFieldLoad scanned fieldShape false b slot))
                            fields
                    byCase <- HL.IfRawBool(rawSame tag (intLit (int64 index)), allOf tests, byCase)
                return unlessSame (HL.IfRawBool(
                    rawSame (compactUnionTag a) (compactUnionTag b),
                    HL.Let([ tagId ], unionCaseIndexOf a, byCase), intLit 0L))
        | other -> return failwithf "typed-lower: no structural equality for a value of shape %A" other
    }

let private structuralEq shape a b = Lowering.run (structuralEqLowering shape a b)


// --- comparison ---------------------------------------------------------------------------

/// -1 / 0 / 1 from `less` and `greater` tests.
let private threeWay (less: HL.Expr) (greater: HL.Expr) =
    HL.IfRawBool(less, intLit -1L, HL.IfRawBool(greater, intLit 1L, intLit 0L))

/// Build the lexicographic ladder inside out, minting IDs and emitting comparisons
/// in encounter order (a step may itself generate more comparison functions).
let private lexicographicLowering (steps: (unit -> Lowering<HL.Expr>) list) =
    lowering {
        let mutable frames = []
        let mutable rest = steps
        let mutable tail = intLit 0L
        while not rest.IsEmpty do
            let! comparison = rest.Head ()
            rest <- rest.Tail
            if rest.IsEmpty then tail <- comparison
            else frames <- (freshIdent "cmp_step", comparison) :: frames
        for id, comparison in frames do
            tail <- HL.Let([ id ], comparison, HL.IfRawBool(rawNonZero (HL.Var id), HL.Var id, tail))
        return tail
    }

/// String equality: one generated function. The same reference, a null, or a different length
/// answer without the runtime call, which is what most comparisons of unequal strings need.
let private stringEqFn () : Ident.Ident =
    match structural.TextFns.TryGetValue "string_eq" with
    | true, id -> id
    | _ ->
        let id = freshOfShape "string_eq_fn" int32Shape
        structural.TextFns["string_eq"] <- id
        let aId, bId = freshOfShape "streq_a" StringValue, freshOfShape "streq_b" StringValue
        let body = call "fsharp_string_equals" [ HL.Var aId; HL.Var bId ]
        structural.Defs.Add(id, HL.Params.plain [ aId; bId ], None, body)
        id

/// `compare a b` for two values of `shape`: -1, 0 or 1.
let rec private structuralCompareLowering (shape: ValueShape) (a: HL.Expr) (b: HL.Expr) : Lowering<HL.Expr> =
    lowering {
        match shape with
        | IntValue _
        | CharValue
        | EnumValue _ ->
            return bindOperands "cmp" a b (fun a b -> threeWay (intCompareFor shape Lt a b) (intCompareFor shape Gt a b))
        | FloatValue
        | RawFloat64Value ->
            return bindOperands "cmp" a b (fun a b ->
                let test intCmp code x y =
                    (numericCompare (ICmp(W64, intCmp)) code [ { Expr = x; Shape = shape }; { Expr = y; Shape = shape } ]).Expr
                let eq x y = eqExprShapeDriven { Expr = x; Shape = shape } { Expr = y; Shape = shape }
                HL.IfRawBool(test Lt 0L a b, intLit -1L,
                    HL.IfRawBool(test Gt 2L a b, intLit 1L,
                        HL.IfRawBool(eq a b, intLit 0L,
                            HL.IfRawBool(eq b b, intLit -1L, HL.IfRawBool(eq a a, intLit 1L, intLit 0L))))))
        | StringValue -> return call "fsharp_string_compare_ordinal" [ a; b ]
        | _ when isCompositeShape shape ->
            let! id = cmpFnLowering shape
            return HL.PlainClosureCall(HL.Var id, [ a; b ])
        | other ->
            return failwithf "typed-lower: comparison over a value of shape %A is not lowered (no structural order)" other
    }

and private cmpFnLowering (shape: ValueShape) : Lowering<Ident.Ident> =
    lowering {
        match structural.CmpFns.TryGetValue shape with
        | true, id -> return id
        | _ ->
            let id = freshOfShape "cmp_fn" int32Shape
            structural.CmpFns[shape] <- id
            let aId = freshOfShape "cmp_a" shape
            let bId = freshOfShape "cmp_b" shape
            let! body = cmpBodyLowering shape (HL.Var aId) (HL.Var bId)
            structural.Defs.Add(id, HL.Params.plain [ aId; bId ], None, body)
            return id
    }

and private cmpBodyLowering (shape: ValueShape) (a: HL.Expr) (b: HL.Expr) : Lowering<HL.Expr> =
    lowering {
        let unlessSame body = HL.IfRawBool(rawSame a b, intLit 0L, body)
        let listsCompare (elemShape: ValueShape) (a: HL.Expr) (b: HL.Expr) =
            lowering {
                let curAId = freshIdent "cmp_cur_a"
                let curBId = freshIdent "cmp_cur_b"
                let resultId = freshIdent "cmp_result"
                let stepId = freshIdent "cmp_elem"
                let curA, curB, result = HL.Var curAId, HL.Var curBId, HL.Var resultId
                let! comparison =
                    structuralCompareLowering elemShape
                        (listHeadValueForShape elemShape curA) (listHeadValueForShape elemShape curB)
                return HL.Let([ curAId ], a, HL.Let([ curBId ], b, HL.Let([ resultId ], intLit 0L,
                    HL.Seq(
                        HL.rawBoolWhileLoop
                            (rawAnd (rawAnd (listIsConsRaw curA) (listIsConsRaw curB)) (rawIsZero result))
                            (HL.Let([ stepId ], comparison,
                                HL.IfRawBool(rawNonZero (HL.Var stepId),
                                    HL.Set(resultId, HL.Var stepId),
                                    HL.Seq(HL.Set(curAId, listTailUnchecked curA), HL.Set(curBId, listTailUnchecked curB))))),
                        HL.IfRawBool(rawNonZero result, result,
                            HL.IfRawBool(listIsEmptyRaw curA,
                                HL.IfRawBool(listIsEmptyRaw curB, intLit 0L, intLit -1L), intLit 1L))))))
            }
        match shape with
        | TupleValue _
        | AnonRecordValue _ ->
            let elemShapes = tupleElementShapes shape
            let steps =
                elemShapes
                |> List.mapi (fun i elemShape ->
                    fun () -> structuralCompareLowering elemShape (tupleSlotValue elemShapes a i) (tupleSlotValue elemShapes b i))
            return! lexicographicLowering steps
        | OptionValue elemShape
        | ValueOptionValue elemShape ->
            let! comparison = structuralCompareLowering elemShape (optionPayload elemShape a) (optionPayload elemShape b)
            return HL.IfRawBool(privateOptionSomeTest a,
                HL.IfRawBool(privateOptionSomeTest b, comparison, intLit 1L),
                HL.IfRawBool(privateOptionSomeTest b, intLit -1L, intLit 0L))
        | ResultValue(okShape, errorShape) ->
            let payload s v = aggregateSlotLoadExprForShape s (compactUnionField v 0)
            let! okCmp = structuralCompareLowering okShape (payload okShape a) (payload okShape b)
            let! errCmp = structuralCompareLowering errorShape (payload errorShape a) (payload errorShape b)
            return HL.IfRawBool(privateResultOkTest a,
                HL.IfRawBool(privateResultOkTest b, okCmp, intLit -1L),
                HL.IfRawBool(privateResultOkTest b, intLit 1L, errCmp))
        | ListValue elemShape ->
            let! body = listsCompare elemShape a b
            return unlessSame body
        | TypedSetValue elemShape ->
            let! left = treeToListLoweringHook { Expr = a; Shape = shape }
            let! right = treeToListLoweringHook { Expr = b; Shape = shape }
            let! body = listsCompare elemShape left.Expr right.Expr
            return unlessSame body
        | TypedMapValue(keyShape, valueShape) ->
            let! left = treeToListLoweringHook { Expr = a; Shape = shape }
            let! right = treeToListLoweringHook { Expr = b; Shape = shape }
            let! body = listsCompare (TupleValue [ keyShape; valueShape ]) left.Expr right.Expr
            return unlessSame body
        | ArrayValue elemShape ->
            let lenAId, lenBId = freshIdent "cmp_len_a", freshIdent "cmp_len_b"
            let iId, resultId, stepId = freshIdent "cmp_i", freshIdent "cmp_result", freshIdent "cmp_elem"
            let lenA, lenB, i, result = HL.Var lenAId, HL.Var lenBId, HL.Var iId, HL.Var resultId
            let lt x y = HL.Op(ICmp(W64, Lt), [ x; y ])
            let! comparison =
                structuralCompareLowering elemShape (arrayGetForShape shape a i) (arrayGetForShape shape b i)
            return unlessSame (
                HL.Let([ lenAId ], arrayLengthForShape shape a,
                    HL.Let([ lenBId ], arrayLengthForShape shape b,
                        HL.IfRawBool(HL.Op(ICmp(W64, Ne), [ lenA; lenB ]),
                            threeWay (lt lenA lenB) (lt lenB lenA),
                            HL.Let([ iId ], intLit 0L, HL.Let([ resultId ], intLit 0L,
                                HL.Seq(
                                    HL.rawBoolWhileLoop
                                        (rawAnd (lt i lenA) (rawIsZero result))
                                        (HL.Let([ stepId ], comparison,
                                            HL.IfRawBool(rawNonZero (HL.Var stepId),
                                                HL.Set(resultId, HL.Var stepId),
                                                HL.Set(iId, HL.Op(IAdd W64, [ i; intLit 1L ]))))),
                                    result)))))))
        | RecordValue _
        | GenericRecordValue _ ->
            let ty = nominalTypeOf "comparison" shape
            refuseUnlessStructurallyComparable ty.TypeDefinition
            let _, fields, _, scanned = recordLayoutOfType ty
            let steps =
                fields
                |> List.map (fun ((slot, f, fieldShape): int * FSharpField * ValueShape) ->
                    fun () ->
                        structuralCompareLowering fieldShape
                            (recordRepresentationLoad ty scanned fieldShape f.IsMutable a slot f)
                            (recordRepresentationLoad ty scanned fieldShape f.IsMutable b slot f))
            let! body = lexicographicLowering steps
            return unlessSame body
        | UnionValue _
        | ChoiceValue _ ->
            let ty = nominalTypeOf "comparison" shape
            let ent = ty.TypeDefinition
            refuseUnlessStructurallyComparable ent
            let tagAId, tagBId = freshIdent "cmp_tag_a", freshIdent "cmp_tag_b"
            let tagA, tagB = HL.Var tagAId, HL.Var tagBId
            let cases =
                ent.UnionCases
                |> Seq.mapi (fun index case -> index, unionCaseLayoutOf ty case)
                |> Seq.filter (fun (_, (fields, _, _)) -> not fields.IsEmpty)
                |> List.ofSeq
            let mutable byCase = intLit 0L
            for (index, (fields, _, scanned)) in List.rev cases do
                let steps =
                    fields
                    |> List.map (fun (slot, _, fieldShape) ->
                        fun () ->
                            structuralCompareLowering fieldShape
                                (recordFieldLoad scanned fieldShape false a slot)
                                (recordFieldLoad scanned fieldShape false b slot))
                let! body = lexicographicLowering steps
                byCase <- HL.IfRawBool(rawSame tagA (intLit (int64 index)), body, byCase)
            let lt x y = HL.Op(ICmp(W64, Lt), [ x; y ])
            return unlessSame (
                HL.Let([ tagAId ], unionCaseIndexOf a,
                    HL.Let([ tagBId ], unionCaseIndexOf b,
                        HL.IfRawBool(HL.Op(ICmp(W64, Ne), [ tagA; tagB ]),
                            threeWay (lt tagA tagB) (lt tagB tagA), byCase))))
        | other -> return failwithf "typed-lower: no structural comparison for a value of shape %A" other
    }

let private structuralCompare shape a b = Lowering.run (structuralCompareLowering shape a b)

// ---------------------------------------------------------------------------
// SETS AND MAPS.
//
// An F# Set is a cons list of its elements and a Map a cons list of (key, value) tuples - that
// is the representation every shared emitter iterates. What makes such a list a Set / Map is an
// invariant the list has to keep: STRICTLY ASCENDING in the element's (key's) structural order,
// so no duplicates. Then iteration, `Set.toList`, `Map.fold`, `minElement` come out in F#'s
// order, and two equal sets are equal lists. (Before this, `Set.ofList` was the identity and a
// set iterated in insertion order with its duplicates.) Insertion is a linear walk: these are
// the small sets and maps of the layout engine, not a general-purpose balanced tree.
// ---------------------------------------------------------------------------

// ---------------------------------------------------------------------------
// SETS AND MAPS: a persistent balanced tree, an AVL tree as in FSharp.Core.
//
// The empty tree is 0 (the empty list's value, so `isEmpty` needs no tree-specific code). A node is
// a heap record [key; value; left; right; height; size] whose first two slots follow the tuple
// convention, so a node can be read as a (key, value) tuple and a Map's entry list is a list of
// its nodes. A Set is a tree whose value is the int 0.
//
// `size` is why `count` is O(1). Add and remove copy one path. Comparison, hashing and
// enumeration use the sorted list `treeToList` builds. Equality can walk aligned nodes directly.
//
// GC: slots travel as SLOT BITS (no re-boxing of a float or int64), and the backend knows such a
// value is a reference only from its use. So no slot bits are held across a call: each function
// reads the fields of a node AFTER the calls it makes, from the node itself, and a key or value
// parameter is passed on before anything is allocated.
// ---------------------------------------------------------------------------

/// The bits of a slot of `shape`, unconverted. The getter is chosen from the same bit as the root
/// mask: a raw integer read with a getter the backend may root is rewritten by the collector
/// whenever it equals the offset of a young object.
let private slotBitsOf (shape: ValueShape) (record: HL.Expr) (slot: int64) =
    if aggregateSlotIsGcRoot shape then fsharpFieldGet FieldOps.FSharpPrivateImmutableFieldGet record slot
    else fsharpFieldGet FieldOps.FSharpPrivateImmutableFieldGetSmi record slot

/// The value "shape" of a Set's tree: a raw 0, and not any type a Map could have, so a Set and a
/// Map<_, int> over one key type do not share functions (they enumerate differently).
let private TreeSetValueShape = EnumValue "__FSharpSetNoValue"
let private treeHeightOfNode keyShape valueShape (node: HL.Expr) =
    compactRecordFieldGet hashTableCountShape false node (avlNodeHeightSlot keyShape valueShape)
/// The height of a tree, 0 for the empty one. `tree` is read several times: a variable.
let private treeHeight keyShape valueShape (tree: HL.Expr) =
    HL.IfRawBool(rawNonZero tree, treeHeightOfNode keyShape valueShape tree, intLit 0L)

let private avlFnsLowering (keyShape: ValueShape) (valueShape: ValueShape) : Lowering<AvlFns> =
    let instance = keyShape, valueShape
    match structural.TreeFns.TryGetValue instance with
    | true, fns -> Lowering.result fns
    | _ ->
        // A tree is a node or 0, a node a heap record: every tree function returns a tagged value,
        // as its tree parameters are. The key and value slots of a node travel as slot bits (or
        // raw 64-bit values for 2-slot shapes).
        let tree prefix = Ident.withKind ValueKind.Value (freshIdent prefix)
        let keyIsTwoSlot = compactRecordFieldIsTwoSlot keyShape
        let valueIsTwoSlot = compactRecordFieldIsTwoSlot valueShape
        let valSlot = int64 (compactRecordFieldSlotCount keyShape)
        let slotParamKind shape =
            if compactRecordFieldIsTwoSlot shape then shapeValueKind shape
            else aggregateSlotBitsKind shape
        let slotBits prefix shape = Ident.withKind (slotParamKind shape) (freshIdent prefix)
        let fns =
            { Find = tree "tree_find"
              Add = tree "tree_add"
              Remove = tree "tree_remove"
              ToList = tree "tree_to_list" }
        structural.TreeFns[instance] <- fns
        let mkId, balId, removeMinId = tree "tree_mk", tree "tree_bal", tree "tree_remove_min"
        let mk k v l r = HL.PlainClosureCall(HL.Var mkId, [ k; v; l; r ])
        let bal k v l r = HL.PlainClosureCall(HL.Var balId, [ k; v; l; r ])
        let treeKeySlot (node: HL.Expr) =
            if keyIsTwoSlot then compactRecordTwoSlotGet keyShape false node 0L
            else slotBitsOf keyShape node 0L
        let treeValueSlot (node: HL.Expr) =
            if valueIsTwoSlot then compactRecordTwoSlotGet valueShape false node valSlot
            else slotBitsOf valueShape node valSlot
        let keyValue (slot: HL.Expr) =
            if keyIsTwoSlot then slot
            else aggregateSlotLoadExprForShape keyShape slot
        let leftOf node = treeLeft keyShape valueShape node
        let rightOf node = treeRight keyShape valueShape node
        let heightOf tree = treeHeight keyShape valueShape tree
        let countOf tree = treeCountForShapes keyShape valueShape tree
        let rawGt (a: HL.Expr) (b: HL.Expr) = HL.Op(ICmp(W64, Gt), [ a; b ])
        let let1 (id: Ident.Ident) value body = HL.Let([ id ], value, body)

        let mkNodeBody kExpr vExpr lExpr rExpr hlExpr hrExpr =
            let keyElems =
                if keyIsTwoSlot then inlineFloat64StoreSlots (twoSlotFieldBits keyShape keyShape kExpr)
                else [ kExpr ]
            let valElems =
                if valueIsTwoSlot then inlineFloat64StoreSlots (twoSlotFieldBits valueShape valueShape vExpr)
                else [ vExpr ]
            let roots =
                compactRecordFieldSlotRoots keyShape
                @ compactRecordFieldSlotRoots valueShape
                @ [ true; true; false; false ]
            fsharpTupleNewWithMask
                (keyElems
                 @ valElems
                 @ [ lExpr
                     rExpr
                     rawAdd (HL.IfRawBool(rawGt hlExpr hrExpr, hlExpr, hrExpr)) (intLit 1L)
                     rawAdd (rawAdd (countOf lExpr) (countOf rExpr)) (intLit 1L) ])
                roots

        // mk (key slot, value slot, left, right)
        let () =
            let kId, vId, lId, rId = slotBits "mk_k" keyShape, slotBits "mk_v" valueShape, tree "mk_l", tree "mk_r"
            let hlId, hrId = freshIdent "mk_hl", freshIdent "mk_hr"
            let l, r, hl, hr = HL.Var lId, HL.Var rId, HL.Var hlId, HL.Var hrId
            let body =
                let1 hlId (heightOf l) (
                    let1 hrId (heightOf r) (
                        mkNodeBody (HL.Var kId) (HL.Var vId) l r hl hr))
            structural.Defs.Add(mkId, HL.Params.plain [ kId; vId; lId; rId ], None, body)

        // bal: mk, rotating when the two sides differ by more than one.
        let () =
            let kId, vId, lId, rId = slotBits "bal_k" keyShape, slotBits "bal_v" valueShape, tree "bal_l", tree "bal_r"
            let hlId, hrId, innerId, aId, bId =
                freshIdent "bal_hl", freshIdent "bal_hr", freshIdent "bal_inner", freshIdent "bal_a", freshIdent "bal_b"
            let k, v, l, r, hl, hr = HL.Var kId, HL.Var vId, HL.Var lId, HL.Var rId, HL.Var hlId, HL.Var hrId
            let inner, a, b = HL.Var innerId, HL.Var aId, HL.Var bId
            let leftHeavy =
                let1 innerId (rightOf l) (
                    HL.IfRawBool(
                        rawGe (heightOf (leftOf l)) (heightOf inner),
                        // single rotation
                        let1 bId (mk k v inner r) (mk (treeKeySlot l) (treeValueSlot l) (leftOf l) b),
                        // double rotation
                        let1 bId (mk k v (rightOf inner) r) (
                            let1 aId (mk (treeKeySlot l) (treeValueSlot l) (leftOf l) (leftOf inner)) (
                                mk (treeKeySlot inner) (treeValueSlot inner) a b))))
            let rightHeavy =
                let1 innerId (leftOf r) (
                    HL.IfRawBool(
                        rawGe (heightOf (rightOf r)) (heightOf inner),
                        let1 aId (mk k v l inner) (mk (treeKeySlot r) (treeValueSlot r) a (rightOf r)),
                        let1 aId (mk k v l (leftOf inner)) (
                            let1 bId (mk (treeKeySlot r) (treeValueSlot r) (rightOf inner) (rightOf r)) (
                                mk (treeKeySlot inner) (treeValueSlot inner) a b))))
            let body =
                let1 hlId (heightOf l) (
                    let1 hrId (heightOf r) (
                        HL.IfRawBool(
                            rawGt hl (rawAdd hr (intLit 1L)),
                            leftHeavy,
                            HL.IfRawBool(rawGt hr (rawAdd hl (intLit 1L)), rightHeavy, mkNodeBody k v l r hl hr))))
            structural.Defs.Add(balId, HL.Params.plain [ kId; vId; lId; rId ], None, body)

        // Find (key, tree) -> the node, or 0
        let find () =
            let keyId, treeId, curId, resultId, cmpId =
                freshOfShape "find_key" keyShape, tree "find_tree", freshIdent "find_cur", freshIdent "find_result", freshIdent "find_cmp"
            let cur, result, c = HL.Var curId, HL.Var resultId, HL.Var cmpId
            Lowering.map
                (fun comparison ->
                    let body =
                        let1 curId (HL.Var treeId) (
                            let1 resultId (intLit 0L) (
                                HL.Seq(
                                    HL.rawBoolWhileLoop (rawNonZero cur)
                                        (let1 cmpId comparison (
                                            HL.IfRawBool(rawIsZero c,
                                                HL.Seq(HL.Set(resultId, cur), HL.Set(curId, intLit 0L)),
                                                HL.IfRawBool(rawLt c (intLit 0L),
                                                    HL.Set(curId, leftOf cur), HL.Set(curId, rightOf cur))))),
                                    result)))
                    structural.Defs.Add(fns.Find, HL.Params.plain [ keyId; treeId ], None, body))
                (structuralCompareLowering keyShape (HL.Var keyId) (keyValue (treeKeySlot cur)))

        // Add (key slot, value slot, tree)
        let add () =
            let kId, vId, treeId, cmpId, subId =
                slotBits "add_k" keyShape, slotBits "add_v" valueShape, tree "add_tree", freshIdent "add_cmp", freshIdent "add_sub"
            let k, v, t, c, sub = HL.Var kId, HL.Var vId, HL.Var treeId, HL.Var cmpId, HL.Var subId
            let recur child = HL.PlainClosureCall(HL.Var fns.Add, [ k; v; child ])
            Lowering.map
                (fun comparison ->
                    let sameEntry =
                        if not keyIsTwoSlot && not valueIsTwoSlot then
                            HL.IfRawBool(
                                rawSame v (treeValueSlot t),
                                HL.IfRawBool(rawSame k (treeKeySlot t), t, mk k v (leftOf t) (rightOf t)),
                                mk k v (leftOf t) (rightOf t))
                        else
                            mk k v (leftOf t) (rightOf t)
                    let body =
                        HL.IfRawBool(
                            rawIsZero t,
                            mk k v (intLit 0L) (intLit 0L),
                            let1 cmpId comparison (
                                HL.IfRawBool(
                                    rawLt c (intLit 0L),
                                    let1 subId (recur (leftOf t)) (
                                        HL.IfRawBool(rawSame sub (leftOf t), t, bal (treeKeySlot t) (treeValueSlot t) sub (rightOf t))),
                                    HL.IfRawBool(
                                        rawIsZero c,
                                        sameEntry,
                                        let1 subId (recur (rightOf t)) (
                                            HL.IfRawBool(rawSame sub (rightOf t), t, bal (treeKeySlot t) (treeValueSlot t) (leftOf t) sub))))))
                    structural.Defs.Add(fns.Add, HL.Params.plain [ kId; vId; treeId ], None, body))
                (structuralCompareLowering keyShape (keyValue k) (keyValue (treeKeySlot t)))

        // removeMin (tree)
        let removeMin () =
            let treeId, subId = tree "rmin_tree", freshIdent "rmin_sub"
            let t, sub = HL.Var treeId, HL.Var subId
            let body =
                HL.IfRawBool(
                    rawIsZero (leftOf t),
                    rightOf t,
                    let1 subId (HL.PlainClosureCall(HL.Var removeMinId, [ leftOf t ])) (
                        bal (treeKeySlot t) (treeValueSlot t) sub (rightOf t)))
            structural.Defs.Add(removeMinId, HL.Params.plain [ treeId ], None, body)

        // Remove (key, tree)
        let remove () =
            let keyId, treeId, cmpId, subId, minId =
                freshOfShape "rem_key" keyShape, tree "rem_tree", freshIdent "rem_cmp", freshIdent "rem_sub", freshIdent "rem_min"
            let key, t, c, sub, m = HL.Var keyId, HL.Var treeId, HL.Var cmpId, HL.Var subId, HL.Var minId
            let recur child = HL.PlainClosureCall(HL.Var fns.Remove, [ key; child ])
            let minLoop = HL.rawBoolWhileLoop (rawNonZero (leftOf m)) (HL.Set(minId, leftOf m))
            Lowering.map
                (fun comparison ->
                    let body =
                        HL.IfRawBool(
                            rawIsZero t,
                            intLit 0L,
                            let1 cmpId comparison (
                                HL.IfRawBool(
                                    rawLt c (intLit 0L),
                                    let1 subId (recur (leftOf t)) (
                                        HL.IfRawBool(rawSame sub (leftOf t), t, bal (treeKeySlot t) (treeValueSlot t) sub (rightOf t))),
                                    HL.IfRawBool(
                                        HL.Op(ICmp(W64, Gt), [ c; intLit 0L ]),
                                        let1 subId (recur (rightOf t)) (
                                            HL.IfRawBool(rawSame sub (rightOf t), t, bal (treeKeySlot t) (treeValueSlot t) (leftOf t) sub)),
                                        HL.IfRawBool(
                                            rawIsZero (leftOf t),
                                            rightOf t,
                                            HL.IfRawBool(
                                                rawIsZero (rightOf t),
                                                leftOf t,
                                                let1 minId (rightOf t) (
                                                    HL.Seq(
                                                        minLoop,
                                                        let1 subId (HL.PlainClosureCall(HL.Var removeMinId, [ rightOf t ])) (
                                                            bal (treeKeySlot m) (treeValueSlot m) (leftOf t) sub)))))))))
                    structural.Defs.Add(fns.Remove, HL.Params.plain [ keyId; treeId ], None, body))
                (structuralCompareLowering keyShape key (keyValue (treeKeySlot t)))

        // ToList (tree, tail): the elements, ascending, in front of `tail`.
        let toList () =
            let treeId, tailId = tree "tolist_tree", tree "tolist_tail"
            let t, tail = HL.Var treeId, HL.Var tailId
            let body (element: HL.Expr) =
                HL.Seq(
                    HL.rawBoolWhileLoop
                        (rawNonZero t)
                        (HL.Seq(
                            HL.Set(tailId, HL.PlainClosureCall(HL.Var fns.ToList, [ rightOf t; tail ])),
                            HL.Seq(HL.Set(tailId, element), HL.Set(treeId, leftOf t)))),
                    tail)
            let element =
                if valueShape = TreeSetValueShape then
                    if keyIsTwoSlot then listConsWithHeadShape (treeKeySlot t) tail keyShape
                    else listConsSlotBitsWithHeadShape (treeKeySlot t) tail keyShape
                else
                    listConsWithHeadShape t tail (TupleValue [ keyShape; valueShape ])
            structural.Defs.Add(fns.ToList, HL.Params.plain [ treeId; tailId ], None, body element)
        Lowering.bind (fun () ->
            Lowering.bind (fun () ->
                removeMin ()
                Lowering.bind (fun () ->
                    toList ()
                    Lowering.result fns) (remove ())) (add ())) (find ())

let private avlFnsOf keyShape valueShape = Lowering.run (avlFnsLowering keyShape valueShape)

/// The sorted list of a tree: of keys for a Set, of (key, value) entries (its nodes) for a Map.
let private treeToListLowering (tree: LoweredExpr) : Lowering<LoweredExpr> =
    lowering {
        match tree.Shape with
        | TypedSetValue elemShape ->
            let! fns = avlFnsLowering elemShape TreeSetValueShape
            return { Expr = HL.PlainClosureCall(HL.Var fns.ToList, [ tree.Expr; listNilValue ]); Shape = ListValue elemShape }
        | TypedMapValue(keyShape, valueShape) ->
            let! fns = avlFnsLowering keyShape valueShape
            return { Expr = HL.PlainClosureCall(HL.Var fns.ToList, [ tree.Expr; listNilValue ])
                     Shape = ListValue(TupleValue [ keyShape; valueShape ]) }
        | other -> return failwithf "typed-lower: a set or map is a tree, not a value of shape %A" other
    }

let private treeToList (tree: LoweredExpr) = Lowering.run (treeToListLowering tree)

let private treeKeyValueExprs (keyShape: ValueShape) (valueShape: ValueShape) (node: HL.Expr) : HL.Expr * HL.Expr =
    let keyIsTwoSlot = compactRecordFieldIsTwoSlot keyShape
    let valueIsTwoSlot = compactRecordFieldIsTwoSlot valueShape
    let valSlot = int64 (compactRecordFieldSlotCount keyShape)
    let keySlot =
        if keyIsTwoSlot then compactRecordTwoSlotGet keyShape false node 0L
        else slotBitsOf keyShape node 0L
    let keyExpr =
        if keyIsTwoSlot then keySlot
        else aggregateSlotLoadExprForShape keyShape keySlot
    let valExpr =
        if valueShape = TreeSetValueShape then intLit 0L
        elif valueIsTwoSlot then compactRecordTwoSlotGet valueShape false node valSlot
        else aggregateSlotLoadExprForShape valueShape (slotBitsOf valueShape node valSlot)
    keyExpr, valExpr

/// In-order zero-allocation fold over an AVL tree (`Set` or `Map`), ascending in key order.
/// Recurses left and loops right so deep right spines stay stack-bounded.
let private lowerTreeFoldValue
    (keyShape: ValueShape)
    (valueShape: ValueShape)
    (state: LoweredExpr)
    (treeExpr: HL.Expr)
    (step: LoweredExpr -> HL.Expr -> Lowering<LoweredExpr>)
    : Lowering<LoweredExpr> =
    lowering {
        let curId = Ident.withKind ValueKind.Value (freshIdent "tree_fold_cur")
        let accSeedId = freshOfShape "tree_fold_acc" state.Shape
        let cur = HL.Var curId
        let! applied = step { Expr = HL.Var accSeedId; Shape = state.Shape } cur
        let resultShape = mergeValueShape state.Shape applied.Shape
        let accId = Ident.withKind (shapeValueKind resultShape) accSeedId
        let walkId = returning resultShape (freshIdent "tree_fold_walk")
        let acc = HL.Var accId
        let walkBody =
            HL.Seq(
                HL.rawBoolWhileLoop
                    (rawNonZero cur)
                    (HL.Seq(
                        HL.Set(accId, HL.PlainClosureCall(HL.Var walkId, [ treeLeft keyShape valueShape cur; acc ])),
                        HL.Seq(
                            HL.Set(accId, applied.Expr),
                            HL.Set(curId, treeRight keyShape valueShape cur)))),
                acc)
        return
            { Expr =
                HL.LetRec(
                    [ walkId, HL.Params.plain [ curId; accId ], None, walkBody ],
                    HL.PlainClosureCall(HL.Var walkId, [ treeExpr; state.Expr ]))
              Shape = resultShape }
    }

/// In-order zero-allocation iter over an AVL tree (`Set` or `Map`), ascending in key order.
let private lowerTreeIterValue
    (keyShape: ValueShape)
    (valueShape: ValueShape)
    (treeExpr: HL.Expr)
    (step: HL.Expr -> Lowering<HL.Expr>)
    : Lowering<LoweredExpr> =
    lowering {
        let curId = Ident.withKind ValueKind.Value (freshIdent "tree_iter_cur")
        let cur = HL.Var curId
        let! body = step cur
        let walkId = Ident.withKind ValueKind.Int (freshIdent "tree_iter_walk")
        let walkBody =
            HL.Seq(
                HL.rawBoolWhileLoop
                    (rawNonZero cur)
                    (emitIgnored (HL.PlainClosureCall(HL.Var walkId, [ treeLeft keyShape valueShape cur ]))
                        (emitIgnored body
                            (HL.Set(curId, treeRight keyShape valueShape cur)))),
                intLit 0L)
        return
            { Expr =
                HL.LetRec(
                    [ walkId, HL.Params.plain [ curId ], None, walkBody ],
                    HL.PlainClosureCall(HL.Var walkId, [ treeExpr ]))
              Shape = int32Shape }
    }

/// A `SortedSet<T>` is a one-slot cell holding a Set's tree (SETS AND MAPS): the same order, the
/// same functions, and the set replaced on each change.
let private sortedSetElementShape (shape: ValueShape) =
    match shape with
    | ClassValue("System.Collections.Generic.SortedSet`1", [ elem ]) -> Some elem
    | _ -> None

let private sortedSetTree (set: LoweredExpr) : LoweredExpr =
    match sortedSetElementShape set.Shape with
    | Some elem -> { Expr = cellGet [ TypedSetValue elem ] 0 set.Expr; Shape = TypedSetValue elem }
    | None -> failwithf "typed-lower: not a SortedSet: a value of shape %A" set.Shape

let private setElementShapeOf (shape: ValueShape) =
    match shape with
    | TypedSetValue elem -> elem
    | other -> failwithf "typed-lower: a set is a tree here, not a value of shape %A" other

let private setAddValue (item: LoweredExpr) (set: LoweredExpr) : LoweredExpr =
    let elemShape = setElementShapeOf set.Shape
    let fns = avlFnsOf elemShape TreeSetValueShape
    let itemSlot =
        if compactRecordFieldIsTwoSlot elemShape then item.Expr
        else aggregateSlotExprForShape elemShape item.Expr
    { Expr = HL.PlainClosureCall(HL.Var fns.Add, [ itemSlot; intLit 0L; set.Expr ]); Shape = set.Shape }

let private setRemoveValue (item: LoweredExpr) (set: LoweredExpr) : LoweredExpr =
    let elemShape = setElementShapeOf set.Shape
    { Expr = HL.PlainClosureCall(HL.Var (avlFnsOf elemShape TreeSetValueShape).Remove, [ item.Expr; set.Expr ]); Shape = set.Shape }

/// `Set.contains`: a raw bool.
let private setContainsValue (item: LoweredExpr) (set: LoweredExpr) : LoweredExpr =
    let elemShape = setElementShapeOf set.Shape
    { Expr = rawNonZero (HL.PlainClosureCall(HL.Var (avlFnsOf elemShape TreeSetValueShape).Find, [ item.Expr; set.Expr ])); Shape = int32Shape }

let private mapShapesOf (shape: ValueShape) =
    match shape with
    | TypedMapValue(k, v) -> k, v
    | ListValue(TupleValue [ k; v ]) -> k, v
    | other -> failwithf "typed-lower: a map is a tree of (key, value) here, not a value of shape %A" other

let private mapAddValue (key: LoweredExpr) (value: LoweredExpr) (map: LoweredExpr) : LoweredExpr =
    let keyShape, valueShape = mapShapesOf map.Shape
    let fns = avlFnsOf keyShape valueShape
    let keySlot =
        if compactRecordFieldIsTwoSlot keyShape then key.Expr
        else aggregateSlotExprForShape keyShape key.Expr
    let valSlot =
        if compactRecordFieldIsTwoSlot valueShape then value.Expr
        else aggregateSlotExprForShape valueShape value.Expr
    { Expr =
        HL.PlainClosureCall(
            HL.Var fns.Add,
            [ keySlot; valSlot; map.Expr ])
      Shape = TypedMapValue(keyShape, valueShape) }

let private mapRemoveValue (key: LoweredExpr) (map: LoweredExpr) : LoweredExpr =
    let keyShape, valueShape = mapShapesOf map.Shape
    { Expr = HL.PlainClosureCall(HL.Var (avlFnsOf keyShape valueShape).Remove, [ key.Expr; map.Expr ])
      Shape = TypedMapValue(keyShape, valueShape) }

/// The node of `key` in a map, or 0.
let private mapFindNode (key: LoweredExpr) (map: LoweredExpr) =
    let keyShape, valueShape = mapShapesOf map.Shape
    HL.PlainClosureCall(HL.Var (avlFnsOf keyShape valueShape).Find, [ key.Expr; map.Expr ])

/// `Map.tryFind`: an option.
let private mapTryFindValue (key: LoweredExpr) (map: LoweredExpr) : LoweredExpr =
    let keyShape, valueShape = mapShapesOf map.Shape
    let nodeId = freshIdent "map_found"
    { Expr =
        HL.Let(
            [ nodeId ],
            mapFindNode key map,
            HL.IfRawBool(
                rawNonZero (HL.Var nodeId),
                lowerOptionSome valueShape (tupleSlotValue [ keyShape; valueShape ] (HL.Var nodeId) 1),
                lowerOptionNone ()))
      Shape = OptionValue valueShape }

/// `Map.find` / `m.[key]`: a missing key throws, as in .NET.
let private mapFindValue (key: LoweredExpr) (map: LoweredExpr) : LoweredExpr =
    let keyShape, valueShape = mapShapesOf map.Shape
    let nodeId = freshIdent "map_found"
    { Expr =
        HL.Let(
            [ nodeId ],
            mapFindNode key map,
            HL.IfRawBool(
                rawNonZero (HL.Var nodeId),
                tupleSlotValue [ keyShape; valueShape ] (HL.Var nodeId) 1,
                throwExn KeyNotFoundChain (stringLit "The given key was not present in the dictionary.")))
      Shape = valueShape }

/// The entry shape of a map value, and the same value as the sorted list of its entries.
let private mapEntryShapeOf (shape: ValueShape) =
    match shape with
    | TypedMapValue(k, v) -> TupleValue [ k; v ]
    | ListValue(TupleValue [ _; _ ] as entry) -> entry
    | other -> failwithf "typed-lower: not a map: a value of shape %A" other

let private mapAsEntryList (map: LoweredExpr) : LoweredExpr =
    match map.Shape with
    | TypedMapValue _ -> treeToList map
    | _ -> map

/// The (key, value) of a map entry. `entry.Expr` is read twice, so it must be a variable - which
/// is what the iterating emitters hand an Applier.
let private mapEntryParts (entry: LoweredExpr) : LoweredExpr * LoweredExpr =
    match entry.Shape with
    | TupleValue [ keyShape; valueShape ] ->
        let entryShapes = [ keyShape; valueShape ]
        { Expr = tupleSlotValue entryShapes entry.Expr 0; Shape = keyShape },
        { Expr = tupleSlotValue entryShapes entry.Expr 1; Shape = valueShape }
    | other -> failwithf "typed-lower: a map entry is a (key, value) tuple, not a value of shape %A" other

/// `Set.ofList` / `Set.ofSeq` / `set`: every element of `source` added in turn (so the result is
/// sorted and duplicate-free whatever the source's order).
let private setOfSequence (resultShape: ValueShape) (source: LoweredExpr) : LoweredExpr =
    let add : Applier =
        fun _ args ->
            match args with
            | [ acc; item ] -> Lowering.result (setAddValue item acc)
            | _ -> failwith "typed-lower: Set.ofSeq step expects (set, item)"
    // This Applier builds only a tree call; it never requests another typed expression.
    { Lowering.run (lowerCollectionFoldValue add { Expr = listNilValue; Shape = resultShape } source) with Shape = resultShape }

/// `Map.ofList` / `Map.ofSeq`: every (key, value) of `source` added in turn - a later entry for
/// the same key replaces the earlier one, as in F#.
let private mapOfSequence (resultShape: ValueShape) (source: LoweredExpr) : LoweredExpr =
    let add : Applier =
        fun _ args ->
            match args with
            | [ acc; entry ] ->
                let key, value = mapEntryParts entry
                Lowering.result (mapAddValue key value acc)
            | _ -> failwith "typed-lower: Map.ofSeq step expects (map, entry)"
    // This Applier builds only a tree call; it never requests another typed expression.
    { Lowering.run (lowerCollectionFoldValue add { Expr = listNilValue; Shape = resultShape } source) with Shape = resultShape }

/// `Map.filter`-style results: a sorted entry list as a map.
let private mapOfEntryList (resultShape: ValueShape) (entries: LoweredExpr) = mapOfSequence resultShape entries

/// The hooks the shared emitters consult (LayoutIntrinsics: HOOKS). Installed for one lowering.
let private withStructuralHooks (f: unit -> 'T) : 'T =
    /// The shape two operands are compared at. The checker gives both sides one type; the
    /// emitters occasionally hand over a less precise shape for one of them.
    let commonShape (what: string) (left: LoweredExpr) (right: LoweredExpr) : ValueShape option =
        if equalValueShapes left.Shape right.Shape then Some left.Shape
        else
            match mergeValueShape left.Shape right.Shape with
            | UnknownValue when isCompositeShape left.Shape || isCompositeShape right.Shape ->
                // Guessing here is how records came to be compared by reference.
                failwithf "typed-lower: %s between values of different shapes (%A and %A)" what left.Shape right.Shape
            | UnknownValue -> None
            | merged -> Some merged
    let savedEq, savedCmp = structuralEqualityHook, structuralCompareHook
    let savedStringEq = stringEqualHook
    let savedToList = treeToListHook
    let savedToListLowering = treeToListLoweringHook
    structuralEqualityHook <-
        fun left right ->
            let claimed shape =
                match shape with
                | EnumValue _ | CharValue | ClassValue _ | FunctionValue _ -> true
                | _ -> isCompositeShape shape
            if claimed left.Shape || claimed right.Shape then
                commonShape "equality" left right |> Option.map (fun shape -> structuralEq shape left.Expr right.Expr)
            else None
    structuralCompareHook <-
        fun left right ->
            let claimed shape =
                match shape with
                | StringValue | EnumValue _ -> true
                | _ -> isCompositeShape shape
            if claimed left.Shape || claimed right.Shape then
                commonShape "comparison" left right |> Option.map (fun shape -> structuralCompare shape left.Expr right.Expr)
            else None
    stringEqualHook <- fun left right -> call "fsharp_string_equals" [ left; right ]
    treeToListHook <- treeToList
    treeToListLoweringHook <- treeToListLowering
    try f ()
    finally
        structuralEqualityHook <- savedEq
        structuralCompareHook <- savedCmp
        stringEqualHook <- savedStringEq
        treeToListHook <- savedToList
        treeToListLoweringHook <- savedToListLowering

// ---------------------------------------------------------------------------
// HASHING.
//
// The collector MOVES every object, so an address is neither a structural hash (two equal values
// live at two addresses) nor an identity (the address changes at the next collection).
//
//   hash x          generated from x's shape, one function per composite shape, combining the
//                   hashes of its parts, so structurally equal values hash equal. (The numbers
//                   are not .NET's for composites; no portable program depends on them.)
//   PhysicalHash x  1 + the position of x in the identity table: a hash table keyed on the
//                   reference (see `physicalHashBody`). The table is a GC root like any other
//                   value, so the collector keeps its entries pointing at the moved objects, and
//                   the answer is stable for the object's life and distinct between objects.
//
// A value with no structural hash (a class instance, a BCL object: their equality is reference
// identity) hashes as PhysicalHash does, which is what makes such a value a Dictionary key.
// ---------------------------------------------------------------------------

/// The case fold of an IgnoreCase comparison (StringComparison mode: 1 CurrentCultureIgnoreCase,
/// 3 InvariantCultureIgnoreCase, 5 OrdinalIgnoreCase). Ordinal ignore-case is .NET's: both sides
/// upper-cased with the invariant simple mapping, except U+017F and U+16EBB..16ED3 (the Kelvin sign is not 'k'
/// there, nor long s 'S'): fsharp_string_ordinal_ignore_case_fold. The culture modes compare by
/// collation in .NET, which this does not implement; folding to lower case is the closer
/// approximation (the Kelvin sign IS 'k' there) and the known divergence.
let private ignoreCaseFold (mode: int64) (e: HL.Expr) : HL.Expr =
    if mode = 5L then call "fsharp_string_ordinal_ignore_case_fold" [ e ]
    else invariantStringCase StringOps.FSharpStringToLower e

let private hashCombine (acc: HL.Expr) (item: HL.Expr) : HL.Expr =
    // acc * 33 ^ item, kept non-negative in 31 bits. `acc` is used twice, so a compound one is
    // bound first: folded over n parts, the expression would otherwise have 2^n copies of the
    // first part (a record of 18 fields gave a hash function of 300 000 nodes).
    let combine acc =
        let acc33 = HL.Op(IAdd W64, [ HL.Op(IShl W64, [ acc; intLit 5L ]); acc ])
        HL.Op(IAnd W64, [ HL.Op(IXor W64, [ acc33; item ]); intLit 0x7FFFFFFFL ])
    match acc with
    | HL.Var _ | HL.Lit _ -> combine acc
    | _ ->
        let accId = freshIdent "hash_part"
        HL.Let([ accId ], acc, combine (HL.Var accId))

let private physicalHashFn () : Ident.Ident =
    match structural.PhysicalHashFn with
    | Some id -> id
    | None ->
        let id = freshOfShape "physical_hash" int32Shape
        structural.PhysicalHashFn <- Some id
        id

/// The hash of a value of `shape`. Scalars are inline; composite helper bodies run
/// on the same trampoline as equality and comparison.
let rec private structuralHashLowering (shape: ValueShape) (value: HL.Expr) : Lowering<HL.Expr> =
    lowering {
        match shape with
        | IntValue(W8, Signed) ->
            let vId = freshIdent "hash_v"
            return HL.Let([ vId ], value, HL.Op(IXor W64, [ HL.Op(IShl W64, [ HL.Var vId; intLit 8L ]); HL.Var vId ]))
        | IntValue(W16, Signed) ->
            let vId = freshIdent "hash_v"
            return HL.Let([ vId ], value,
                HL.Op(IOr W64, [ HL.Op(IAnd W64, [ HL.Var vId; intLit 0xFFFFL ]); HL.Op(IShl W64, [ HL.Var vId; intLit 16L ]) ]))
        | CharValue ->
            let vId = freshIdent "hash_v"
            return HL.Let([ vId ], value, HL.Op(IOr W64, [ HL.Op(IShl W64, [ HL.Var vId; intLit 16L ]); HL.Var vId ]))
        | IntValue(W64, _) ->
            let vId = freshIdent "hash_v"
            return HL.Let([ vId ], value, HL.Op(IXor W64, [ HL.Var vId; HL.Op(IShrU W64, [ HL.Var vId; intLit 32L ]) ]))
        | IntValue _ | EnumValue _ -> return value
        | FloatValue | RawFloat64Value ->
            let bitsId = freshIdent "hash_bits"
            return HL.Let([ bitsId ], rawFloat64BitsExprForShape shape value,
                HL.Op(IAnd W64,
                    [ HL.Op(IXor W64, [ HL.Var bitsId; HL.Op(IShrU W64, [ HL.Var bitsId; intLit 32L ]) ]); intLit 0x7FFFFFFFL ]))
        | StringValue -> return call "fsharp_string_hash" [ value ]
        | _ when isCompositeShape shape ->
            let! id = hashFnLowering shape
            return HL.PlainClosureCall(HL.Var id, [ value ])
        | _ -> return HL.PlainClosureCall(HL.Var(physicalHashFn ()), [ value ])
    }

and private hashFnLowering (shape: ValueShape) : Lowering<Ident.Ident> =
    lowering {
        match structural.HashFns.TryGetValue shape with
        | true, id -> return id
        | _ ->
            let id = freshOfShape "hash_fn" int32Shape
            structural.HashFns[shape] <- id
            let argId = freshOfShape "hash_arg" shape
            let! body = hashBodyLowering shape (HL.Var argId)
            structural.Defs.Add(id, HL.Params.plain [ argId ], None, body)
            return id
    }

and private hashBodyLowering (shape: ValueShape) (v: HL.Expr) : Lowering<HL.Expr> =
    lowering {
        let accId = freshIdent "hash_acc"
        let acc = HL.Var accId
        let overList (elemShape: ValueShape) (seed: int64) (source: HL.Expr) =
            lowering {
                let curId = freshIdent "hash_cur"
                let cur = HL.Var curId
                let! item = structuralHashLowering elemShape (listHeadValueForShape elemShape cur)
                return HL.Let([ accId ], intLit seed,
                    HL.Let([ curId ], source,
                        HL.Seq(
                            HL.rawBoolWhileLoop (listIsConsRaw cur)
                                (HL.Seq(HL.Set(accId, hashCombine acc item), HL.Set(curId, listTailUnchecked cur))),
                            acc)))
            }
        let combineAll (seed: int64) (parts: HL.Expr list) =
            parts |> List.fold hashCombine (intLit seed)
        match shape with
        | StringValue ->
            return call "fsharp_string_hash" [ v ]
        | TupleValue _
        | AnonRecordValue _ ->
            let elemShapes = tupleElementShapes shape
            let! parts =
                elemShapes
                |> List.mapi (fun i elemShape -> elemShape, i)
                |> Lowering.mapList (fun (elemShape, i) ->
                    structuralHashLowering elemShape (tupleSlotValue elemShapes v i))
            return combineAll 23L parts
        | OptionValue elemShape
        | ValueOptionValue elemShape ->
            let! item = structuralHashLowering elemShape (optionPayload elemShape v)
            return HL.IfRawBool(privateOptionSomeTest v, hashCombine (intLit 1L) item, intLit 0L)
        | ResultValue(okShape, errorShape) ->
            let payload s = aggregateSlotLoadExprForShape s (compactUnionField v 0)
            let! okHash = structuralHashLowering okShape (payload okShape)
            let! errHash = structuralHashLowering errorShape (payload errorShape)
            return HL.IfRawBool(privateResultOkTest v,
                hashCombine (intLit 1L) okHash, hashCombine (intLit 2L) errHash)
        | ListValue elemShape -> return! overList elemShape 17L v
        | TypedSetValue elemShape ->
            let curId = Ident.withKind ValueKind.Value (freshIdent "thash_t")
            let hAccId = Ident.withKind ValueKind.Int (freshIdent "thash_acc")
            let cur, hAcc = HL.Var curId, HL.Var hAccId
            let kExpr, _ = treeKeyValueExprs elemShape TreeSetValueShape cur
            let! item = structuralHashLowering elemShape kExpr
            let fnId = Ident.withKind ValueKind.Int (freshIdent "tree_hash")
            let body =
                HL.Seq(
                    HL.rawBoolWhileLoop
                        (rawNonZero cur)
                        (HL.Seq(
                            HL.Set(hAccId, HL.PlainClosureCall(HL.Var fnId, [ treeLeft elemShape TreeSetValueShape cur; hAcc ])),
                            HL.Seq(
                                HL.Set(hAccId, hashCombine hAcc item),
                                HL.Set(curId, treeRight elemShape TreeSetValueShape cur)))),
                    hAcc)
            structural.Defs.Add(fnId, HL.Params.plain [ curId; hAccId ], None, body)
            return HL.PlainClosureCall(HL.Var fnId, [ v; intLit 13L ])
        | TypedMapValue(keyShape, valueShape) ->
            let curId = Ident.withKind ValueKind.Value (freshIdent "thash_t")
            let hAccId = Ident.withKind ValueKind.Int (freshIdent "thash_acc")
            let cur, hAcc = HL.Var curId, HL.Var hAccId
            let kExpr, vExpr = treeKeyValueExprs keyShape valueShape cur
            let! kHash = structuralHashLowering keyShape kExpr
            let! vHash = structuralHashLowering valueShape vExpr
            let item = combineAll 23L [ kHash; vHash ]
            let fnId = Ident.withKind ValueKind.Int (freshIdent "tree_hash")
            let body =
                HL.Seq(
                    HL.rawBoolWhileLoop
                        (rawNonZero cur)
                        (HL.Seq(
                            HL.Set(hAccId, HL.PlainClosureCall(HL.Var fnId, [ treeLeft keyShape valueShape cur; hAcc ])),
                            HL.Seq(
                                HL.Set(hAccId, hashCombine hAcc item),
                                HL.Set(curId, treeRight keyShape valueShape cur)))),
                    hAcc)
            structural.Defs.Add(fnId, HL.Params.plain [ curId; hAccId ], None, body)
            return HL.PlainClosureCall(HL.Var fnId, [ v; intLit 19L ])
        | ArrayValue elemShape ->
            let iId = freshIdent "hash_i"
            let i = HL.Var iId
            let! item = structuralHashLowering elemShape (arrayGetForShape shape v i)
            return HL.Let([ accId ], intLit 29L, HL.Let([ iId ], intLit 0L,
                HL.Seq(
                    HL.rawBoolWhileLoop (HL.Op(ICmp(W64, Lt), [ i; arrayLengthForShape shape v ]))
                        (HL.Seq(
                            HL.Set(accId, hashCombine acc item),
                            HL.Set(iId, HL.Op(IAdd W64, [ i; intLit 1L ])))),
                    acc)))
        | RecordValue _
        | GenericRecordValue _ ->
            let ty = nominalTypeOf "hashing" shape
            if hasCustomEquality ty.TypeDefinition then return customHashCall ty v
            elif isReferenceEqualityEntity ty.TypeDefinition then
                return HL.PlainClosureCall(HL.Var(physicalHashFn ()), [ v ])
            else
                let _, fields, _, scanned = recordLayoutOfType ty
                let! parts =
                    Lowering.mapList
                        (fun ((slot, f, fieldShape): int * FSharpField * ValueShape) ->
                            structuralHashLowering fieldShape
                                (recordRepresentationLoad ty scanned fieldShape f.IsMutable v slot f))
                        fields
                return combineAll 31L parts
        | UnionValue _
        | ChoiceValue _ ->
            let ty = nominalTypeOf "hashing" shape
            let ent = ty.TypeDefinition
            if hasCustomEquality ent then return customHashCall ty v
            elif isReferenceEqualityEntity ent then
                return HL.PlainClosureCall(HL.Var(physicalHashFn ()), [ v ])
            else
                let tagId = freshIdent "hash_tag"
                let tag = HL.Var tagId
                let cases = ent.UnionCases |> Seq.mapi (fun index case -> index, case) |> List.ofSeq
                let! bodies =
                    Lowering.mapList
                        (fun (index, case) ->
                            lowering {
                                let fields, _, scanned = unionCaseLayoutOf ty case
                                let! parts =
                                    Lowering.mapList
                                        (fun (slot, _, fieldShape) ->
                                            structuralHashLowering fieldShape (recordFieldLoad scanned fieldShape false v slot))
                                        fields
                                return index, combineAll (int64 index + 37L) parts
                            })
                        cases
                let mutable byCase = intLit 0L
                for index, body in List.rev bodies do
                    byCase <- HL.IfRawBool(rawSame tag (intLit (int64 index)), body, byCase)
                return HL.Let([ tagId ], unionCaseIndexOf v, byCase)
        | other -> return failwithf "typed-lower: structural hash of a value of shape %A" other
    }

let private structuralHash shape value = Lowering.run (structuralHashLowering shape value)

/// Diagnostic proof for the typed pass oracle: long shape spines use constant host stack,
/// children precede parents in Defs, and fresh helper IDs follow the old DFS traversal.
let checkStructuralStack (depth: int) =
    if depth < 0 then invalidArg "depth" "Shape depth must be non-negative."
    let savedState, savedCounter = structural, freshCounter
    try
        structural <- newStructuralState ()
        let chain = ResizeArray<ValueShape>()
        let mutable deep = int32Shape
        for _ = 1 to depth do
            deep <- OptionValue deep
            chain.Add deep
        let value = intLit 0L
        let helperId prefix serial =
            Js.IR.Ident.src (sprintf "__typed_%s_%d" prefix serial)
            |> Ident.withKind (shapeValueKind int32Shape)
        let checkDefs start (fns: Dictionary<ValueShape, Ident.Ident>) prefix serial =
            if structural.Defs.Count <> start + depth then
                failwithf "typed-lower: %s emitted %d definitions, expected %d" prefix (structural.Defs.Count - start) depth
            for i = 0 to depth - 1 do
                let expected = fns[chain[i]]
                let actual, _, _, _ = structural.Defs[start + i]
                if actual <> expected then failwithf "typed-lower: %s child published after parent at %d" prefix i
                let preorderId = fns[chain[i]]
                if preorderId <> helperId prefix (serial + 1 + 3 * (depth - 1 - i)) then
                    failwithf "typed-lower: %s fresh ID order changed at %d" prefix i
        withStructuralHooks (fun () ->
            let startEq, eqSerial = structural.Defs.Count, freshCounter
            structuralEq deep value value |> ignore
            checkDefs startEq structural.EqFns "eq_fn" eqSerial
            let startCmp, cmpSerial = structural.Defs.Count, freshCounter
            structuralCompare deep value value |> ignore
            checkDefs startCmp structural.CmpFns "cmp_fn" cmpSerial
            let startHash, hashSerial = structural.Defs.Count, freshCounter
            structuralHash deep value |> ignore
            checkDefs startHash structural.HashFns "hash_fn" hashSerial
            // Different children exercise the suspended AVL Find/Add/Remove comparators,
            // including a comparator that itself requests another tree helper.
            let setChild = TypedSetValue(ListValue int32Shape)
            let mapChild = TypedMapValue(TypedSetValue int32Shape, ArrayValue int32Shape)
            let asymmetric = TupleValue [ setChild; mapChild; deep ]
            let checkAsymmetric (fns: Dictionary<ValueShape, Ident.Ident>) prefix serial =
                let root = fns[asymmetric]
                let setId, mapId = fns[setChild], fns[mapChild]
                if setId <> helperId prefix (serial + 4) then
                    failwithf "typed-lower: %s first asymmetric child ID changed" prefix
                let mutable setPosition = -1
                let mutable mapPosition = -1
                let mutable rootPosition = -1
                for i = 0 to structural.Defs.Count - 1 do
                    let id, _, _, _ = structural.Defs[i]
                    if id = setId then setPosition <- i
                    if id = mapId then mapPosition <- i
                    if id = root then rootPosition <- i
                if setPosition < 0 || mapPosition <= setPosition || rootPosition <= mapPosition then
                    failwithf "typed-lower: %s asymmetric children not in DFS publication order" prefix
            let eqMixedSerial = freshCounter
            structuralEq asymmetric value value |> ignore
            checkAsymmetric structural.EqFns "eq_fn" eqMixedSerial
            let cmpMixedSerial = freshCounter
            structuralCompare asymmetric value value |> ignore
            checkAsymmetric structural.CmpFns "cmp_fn" cmpMixedSerial
            let hashMixedSerial = freshCounter
            structuralHash asymmetric value |> ignore
            checkAsymmetric structural.HashFns "hash_fn" hashMixedSerial)
    finally
        structural <- savedState
        freshCounter <- savedCounter

// ---------------------------------------------------------------------------
// HASH TABLES: Dictionary, HashSet, the identity table.
//
// A table is a cell [entries; buckets; count; free head; shift]:
//
//   entries  a resize array of entries, in SLOT order. It is what enumeration walks.
//   buckets  a compact array of chain heads (an entry, or 0).
//   count    live entries.
//   free     the slot of the last removed entry, or -1; the removed entries chain through their
//            index slot.
//   shift    a hash selects bucket (hash * golden ratio, low 32 bits) >>> shift. Keys are often
//            multiples of something (an int key is its own hash), and a power-of-two table that
//            took the low bits of the hash would pile them into a few buckets.
//
// An entry is a heap record [key; value; hash; next; index], which a (key, value) tuple reader can
// read as a tuple: the first two slots follow the tuple convention (`aggregateSlotExprForShape`).
// `next` is a direct reference, so a lookup follows no array. `hash` is negative in a removed
// entry. A HashSet is a table whose value is the int 0.
//
// ENUMERATION ORDER is .NET's, which programs can see: slots in order, a removed entry's slot taken
// (last removed first) by the next addition, and order untouched by growth.
//
// EQUALITY is what .NET's default comparer says: `structuralEq`, except that a float key equals
// itself when it is nan (Double.Equals), and 0.0 and -0.0 are one key.
//
// Not matched: a null key does not throw ArgumentNullException, and changing a collection while
// enumerating it does not throw (enumeration runs over a snapshot list of its entries).
//
// LIMIT: the bucket array stops at 2^15 (set when a compact array held at most 65534 elements; F#
// arrays now have 32-bit lengths, and raising it is a separate change to measure). Past
// that a table keeps working and its chains lengthen (about 3 at 10^5 entries, 30 at 10^6).
// ---------------------------------------------------------------------------

/// Store the bits of a slot of `shape`. The store, like the load (`slotBitsOf`), is chosen from the
/// root bit: a raw integer stored with the reference store makes the backend treat the value, and
/// every caller's argument it came from, as a reference, which the collector then rewrites.
let private slotSetOf (shape: ValueShape) (record: HL.Expr) (slot: int64) (bits: HL.Expr) =
    if aggregateSlotIsGcRoot shape then fsharpPackedFieldSet record slot bits
    else FieldOps.fieldSet FieldOps.FSharpPrivateFieldSetSmiUnchecked record (intLit slot) bits

/// Weak identity table cell (`__FSharpHashTable`, 5 slots) and flat parallel-array table cell
/// (`__FSharpFlatHashTable`, 9 slots). Both keep `count` at slot 2 so `LayoutIntrinsics.hashTableCount`
/// works uniformly for both.
///
/// Flat table layout (`__FSharpFlatHashTable`):
///   0: keys      (ArrayValue keyShape: BytesBlock / byte[] / SlotsBlock)
///   1: buckets   (BytesBlock of int32: 0 = empty, idx + 1 = chain head)
///   2: count     (raw i32: live entry count)
///   3: freeHead  (raw i32: 0 = empty, idx + 1 = LIFO head of removed slots)
///   4: shift     (raw i32: bucket = ((hash * 0x9E3779B1L) &&& 0xFFFFFFFFL) >>> shift)
///   5: values    (ArrayValue valueShape for Dictionary, or 0 for HashSet)
///   6: hashes    (BytesBlock of int32: 0 = empty/removed, hash + 1 = live)
///   7: nexts     (BytesBlock of int32: 0 = end, idx + 1 = next live or next free slot)
///   8: entryLen  (raw i32: high-water mark of allocated entry slots, 0 <= entryLen <= cap)
let private hashEntrySlotShape = UnknownValue
let private hashBucketsShape = ArrayValue UnknownValue
let private hashTableShapes =
    [ hashTableEntriesShape; hashBucketsShape; hashTableCountShape; hashTableCountShape; hashTableCountShape ]
let private flatHashTableShapes =
    [ UnknownValue
      flatHashIntArrayShape
      hashTableCountShape
      hashTableCountShape
      hashTableCountShape
      UnknownValue
      flatHashIntArrayShape
      flatHashIntArrayShape
      hashTableCountShape ]
let [<Literal>] private InitialBuckets = 8L
let [<Literal>] private InitialFlatCap = 8L
let [<Literal>] private InitialShift = 29L
/// Minimum shift so bucket count 1 <<< (32 - 5) = 2^27 <= MaxFSharpArrayLength (2^28 - 1).
let [<Literal>] private MinFlatShift = 5L

let private hashEntryNextAt (nextSlot: int64) (entry: HL.Expr) = compactRecordFieldGet hashEntrySlotShape true entry nextSlot
let private hashEntrySetNextAt (nextSlot: int64) (entry: HL.Expr) (next: HL.Expr) = compactRecordFieldSet hashEntrySlotShape entry nextSlot next
let private hashEntryIndexAt (indexSlot: int64) (entry: HL.Expr) = compactRecordFieldGet hashTableCountShape true entry indexSlot
let private hashEntrySetInt (entry: HL.Expr) (slot: int64) (value: HL.Expr) =
    compactRecordFieldSet hashTableCountShape entry slot (compactRecordFieldStoredValue hashTableCountShape hashTableCountShape value)

let private hashBucketOf (hash: HL.Expr) (shift: HL.Expr) =
    HL.Op(IShrU W64, [ HL.Op(IAnd W64, [ HL.Op(IMul W64, [ hash; intLit 0x9E3779B1L ]); intLit 0xFFFFFFFFL ]); shift ])

let private hashTableNew () =
    let entriesId = freshIdent "hash_table_entries"
    let bucketsId = freshIdent "hash_table_buckets"
    HL.Let(
        [ entriesId ],
        fsharpResizeArrayNew (),
        HL.Let(
            [ bucketsId ],
            fsharpFixedArrayAlloc UnknownValue (intLit InitialBuckets),
            cellNew
                "__FSharpHashTable"
                hashTableShapes
                [ HL.Var entriesId; HL.Var bucketsId; intLit 0L; intLit -1L; intLit InitialShift ]))

/// The hash a table stores for a key: non-negative, and equal for keys its equality calls equal.
let private tableKeyHash (keyShape: ValueShape) (key: HL.Expr) =
    let raw =
        match keyShape with
        | FloatValue
        | RawFloat64Value ->
            HL.IfRawBool(
                eqExprShapeDriven { Expr = key; Shape = keyShape } { Expr = zeroValueForShape keyShape; Shape = keyShape },
                intLit 0L,
                structuralHash keyShape key)
        | _ -> structuralHash keyShape key
    HL.Op(IAnd W64, [ raw; intLit 0x7FFFFFFFL ])

let private tableKeyEq (keyShape: ValueShape) (a: HL.Expr) (b: HL.Expr) =
    match keyShape with
    | FloatValue
    | RawFloat64Value ->
        let eq x y = eqExprShapeDriven { Expr = x; Shape = keyShape } { Expr = y; Shape = keyShape }
        HL.IfRawBool(eq a b, intLit 1L, HL.IfRawBool(eq a a, intLit 0L, HL.IfRawBool(eq b b, intLit 0L, intLit 1L)))
    | _ -> structuralEq keyShape a b

/// Rebuild the buckets from the entries, at `shift` (a table of 2^(32 - shift) buckets). The new
/// array is allocated first: a collection moves the table, not its meaning.
let private hashTableRehashFn (payloadSlots: int) : Ident.Ident =
    let fnKey = sprintf "hash_table_rehash_%d" payloadSlots
    match structural.TextFns.TryGetValue fnKey with
    | true, id -> id
    | _ ->
        let hashSlot = int64 payloadSlots
        let nextSlot = hashSlot + 1L
        let id = freshOfShape fnKey int32Shape
        structural.TextFns[fnKey] <- id
        let tableId, shiftId, bucketsId =
            Ident.withKind ValueKind.Value (freshIdent "rehash_table"), freshOfShape "rehash_shift" int64Shape, freshIdent "rehash_buckets"
        let entriesId, lenId, iId = freshIdent "rehash_entries", freshIdent "rehash_len", freshIdent "rehash_i"
        let entryId, bucketId = freshIdent "rehash_entry", freshIdent "rehash_bucket"
        let table, shift, buckets = HL.Var tableId, HL.Var shiftId, HL.Var bucketsId
        let entries, len, i, entry, bucket = HL.Var entriesId, HL.Var lenId, HL.Var iId, HL.Var entryId, HL.Var bucketId
        let reinsert =
            HL.Let(
                [ entryId ],
                fsharpResizeArrayGetRaw entries i,
                HL.IfRawBool(
                    rawGe (hashEntryHashAt hashSlot entry) (intLit 0L),
                    HL.Let(
                        [ bucketId ],
                        hashBucketOf (hashEntryHashAt hashSlot entry) shift,
                        HL.Seq(
                            hashEntrySetNextAt nextSlot entry (arrayGetForShape hashBucketsShape buckets bucket),
                            emitIgnored (fsharpArraySetRawForShape UnknownValue buckets bucket entry) (intLit 0L))),
                    intLit 0L))
        let body =
            HL.Let(
                [ bucketsId ],
                fsharpFixedArrayAlloc UnknownValue (HL.Op(IShl W64, [ intLit 1L; rawSub (intLit 32L) shift ])),
                HL.Let(
                    [ entriesId ],
                    hashTableEntries table,
                    HL.Let(
                        [ lenId ],
                        fsharpResizeArrayLengthRaw entries,
                        HL.Let(
                            [ iId ],
                            intLit 0L,
                            HL.Seq(
                                HL.rawBoolWhileLoop
                                    (rawLt i len)
                                    (HL.Seq(reinsert, HL.Set(iId, rawAdd i (intLit 1L)))),
                                HL.Seq(
                                    cellSet hashTableShapes 1 table buckets,
                                    HL.Seq(cellSet hashTableShapes 4 table shift, intLit 0L)))))))
        structural.Defs.Add(id, HL.Params.plain [ tableId; shiftId ], None, body)
        id

let private flatHashTableNew (keyShape: ValueShape) (valueShape: ValueShape) (hasValues: bool) =
    let keysId = freshIdent "flat_ht_keys" |> Ident.withKind ValueKind.Value
    let valuesId = freshIdent "flat_ht_values" |> Ident.withKind ValueKind.Value
    let hashesId = freshIdent "flat_ht_hashes" |> Ident.withKind ValueKind.Value
    let nextsId = freshIdent "flat_ht_nexts" |> Ident.withKind ValueKind.Value
    let bucketsId = freshIdent "flat_ht_buckets" |> Ident.withKind ValueKind.Value
    let cell valuesExpr =
        cellNew
            "__FSharpFlatHashTable"
            flatHashTableShapes
            [ HL.Var keysId
              HL.Var bucketsId
              intLit 0L
              intLit 0L
              intLit InitialShift
              valuesExpr
              HL.Var hashesId
              HL.Var nextsId
              intLit 0L ]
    let withMeta valuesExpr =
        HL.Let(
            [ hashesId ],
            fsharpFixedArrayAlloc int32Shape (intLit InitialFlatCap),
            HL.Let(
                [ nextsId ],
                fsharpFixedArrayAlloc int32Shape (intLit InitialFlatCap),
                HL.Let(
                    [ bucketsId ],
                    fsharpFixedArrayAlloc int32Shape (intLit InitialBuckets),
                    cell valuesExpr)))
    HL.Let(
        [ keysId ],
        fsharpFixedArrayAlloc keyShape (intLit InitialFlatCap),
        if hasValues then
            HL.Let([ valuesId ], fsharpFixedArrayAlloc valueShape (intLit InitialFlatCap), withMeta (HL.Var valuesId))
        else
            withMeta (intLit 0L))

let private flatArraySet (elemShape: ValueShape) (arr: HL.Expr) (idx: HL.Expr) (value: HL.Expr) =
    emitIgnored (fsharpArraySetRawForShape elemShape arr idx value) (intLit 0L)

let private flatArrayClearIfRoot (elemShape: ValueShape) (arr: HL.Expr) (idx: HL.Expr) =
    if aggregateSlotIsGcRoot elemShape then
        emitIgnored (fsharpArraySetRaw arr idx (intLit 0L)) (intLit 0L)
    else
        intLit 0L

/// Copy indices `0 .. len - 1` between parallel arrays. For root-tracked arrays (including boxed
/// `float` and `int64` elements), copy the slot reference directly to avoid unbox/rebox allocation.
let private flatArrayCopy (elemShape: ValueShape) (oldArr: HL.Expr) (newArr: HL.Expr) (len: HL.Expr) =
    let iId = freshOfShape "flat_ht_copy_i" int64Shape
    let i = HL.Var iId
    let copyOne =
        if isFSharpByteArrayElementShape elemShape then
            emitIgnored (fsharpArraySetRawForShape elemShape newArr i (fsharpArrayGetRaw elemShape oldArr i)) (intLit 0L)
        elif aggregateSlotIsGcRoot elemShape then
            emitIgnored (fsharpArraySetRaw newArr i (fsharpArrayGetRaw UnknownValue oldArr i)) (intLit 0L)
        else
            emitIgnored (fsharpArraySetScalar newArr i (fsharpArrayGetRaw int32Shape oldArr i)) (intLit 0L)
    HL.Let(
        [ iId ],
        intLit 0L,
        HL.rawBoolWhileLoop (rawLt i len) (HL.Seq(copyOne, HL.Set(iId, rawAdd i (intLit 1L)))))

/// Shared bucket-rebuild function for all flat hash tables (`buckets`, `hashes`, `nexts`, and
/// `entryLen` always sit at fixed slots with identical raw-int32 layout).
let private flatHashTableRehashFn () : Ident.Ident =
    let fnKey = "__flat_hash_table_rehash"
    match structural.TextFns.TryGetValue fnKey with
    | true, id -> id
    | _ ->
        let id = freshOfShape fnKey int64Shape
        structural.TextFns[fnKey] <- id
        let tableId = freshIdent "flat_rehash_table" |> Ident.withKind ValueKind.Value
        let shiftId = freshOfShape "flat_rehash_shift" int64Shape
        let bucketsId = freshIdent "flat_rehash_buckets" |> Ident.withKind ValueKind.Value
        let hashesId = freshIdent "flat_rehash_hashes" |> Ident.withKind ValueKind.Value
        let nextsId = freshIdent "flat_rehash_nexts" |> Ident.withKind ValueKind.Value
        let lenId = freshOfShape "flat_rehash_len" int64Shape
        let iId = freshOfShape "flat_rehash_i" int64Shape
        let hId = freshOfShape "flat_rehash_h" int64Shape
        let bId = freshOfShape "flat_rehash_b" int64Shape
        let table, shift, buckets, hashes, nexts =
            HL.Var tableId, HL.Var shiftId, HL.Var bucketsId, HL.Var hashesId, HL.Var nextsId
        let len, i, h, b = HL.Var lenId, HL.Var iId, HL.Var hId, HL.Var bId
        let reinsert =
            HL.Let(
                [ hId ],
                arrayGetForShape flatHashIntArrayShape hashes i,
                HL.IfRawBool(
                    rawNonZero h,
                    HL.Let(
                        [ bId ],
                        hashBucketOf (rawSub h (intLit 1L)) shift,
                        HL.Seq(
                            emitIgnored (fsharpArraySetScalar nexts i (arrayGetForShape flatHashIntArrayShape buckets b)) (intLit 0L),
                            emitIgnored (fsharpArraySetScalar buckets b (rawAdd i (intLit 1L))) (intLit 0L))),
                    intLit 0L))
        let body =
            // Allocate zero-filled buckets first (no fill loop needed); re-read table fields after.
            HL.Let(
                [ bucketsId ],
                fsharpFixedArrayAlloc int32Shape (HL.Op(IShl W64, [ intLit 1L; rawSub (intLit 32L) shift ])),
                HL.Let(
                    [ hashesId ],
                    cellGet flatHashTableShapes 6 table,
                    HL.Let(
                        [ nextsId ],
                        cellGet flatHashTableShapes 7 table,
                        HL.Let(
                            [ lenId ],
                            cellGet flatHashTableShapes 8 table,
                            HL.Let(
                                [ iId ],
                                intLit 0L,
                                HL.Seq(
                                    HL.rawBoolWhileLoop
                                        (rawLt i len)
                                        (HL.Seq(reinsert, HL.Set(iId, rawAdd i (intLit 1L)))),
                                    HL.Seq(
                                        cellSet flatHashTableShapes 1 table buckets,
                                        HL.Seq(cellSet flatHashTableShapes 4 table shift, intLit 0L))))))))
        structural.Defs.Add(id, HL.Params.plain [ tableId; shiftId ], None, body)
        id

/// Generate flat parallel-array hash table operations. `Find` / `FindHashed` return raw slot
/// index >= 0 if present, or -1 if missing (all five functions return ValueKind.Int).
let private flatHashTableFnsNew (hasValues: bool) (keyShape: ValueShape) (valueShape: ValueShape) : HashTableFns =
    let table prefix = freshIdent prefix |> Ident.withKind ValueKind.Value
    let key prefix = freshOfShape prefix keyShape
    let rawInt prefix = freshOfShape prefix int64Shape
    let fns =
        { Find = rawInt "flat_hash_find"
          FindHashed = rawInt "flat_hash_find_hashed"
          AddNew = rawInt "flat_hash_add_new"
          Set = rawInt "flat_hash_set"
          Remove = rawInt "flat_hash_remove" }
    let growFn =
        let id = rawInt "flat_hash_grow"
        let tableId = table "grow_table"
        let capId = rawInt "grow_cap"
        let newCapId = rawInt "grow_new_cap"
        let newKeysId = table "grow_new_keys"
        let newValuesId = table "grow_new_values"
        let newHashesId = table "grow_new_hashes"
        let newNextsId = table "grow_new_nexts"
        let lenId = rawInt "grow_len"
        let tbl = HL.Var tableId
        let newCap = HL.Var newCapId
        let newKeys, newValues, newHashes, newNexts =
            HL.Var newKeysId, HL.Var newValuesId, HL.Var newHashesId, HL.Var newNextsId
        let len = HL.Var lenId
        let copyAndSwap =
            HL.Let(
                [ newHashesId ],
                fsharpFixedArrayAlloc int32Shape newCap,
                HL.Let(
                    [ newNextsId ],
                    fsharpFixedArrayAlloc int32Shape newCap,
                    // Re-read old arrays and entryLen from table after all allocations.
                    HL.Let(
                        [ lenId ],
                        cellGet flatHashTableShapes 8 tbl,
                        HL.Seq(
                            flatArrayCopy keyShape (cellGet flatHashTableShapes 0 tbl) newKeys len,
                            HL.Seq(
                                (if hasValues then flatArrayCopy valueShape (cellGet flatHashTableShapes 5 tbl) newValues len else intLit 0L),
                                HL.Seq(
                                    flatArrayCopy int32Shape (cellGet flatHashTableShapes 6 tbl) newHashes len,
                                    HL.Seq(
                                        flatArrayCopy int32Shape (cellGet flatHashTableShapes 7 tbl) newNexts len,
                                        HL.Seq(
                                            cellSet flatHashTableShapes 0 tbl newKeys,
                                            HL.Seq(
                                                (if hasValues then cellSet flatHashTableShapes 5 tbl newValues else intLit 0L),
                                                HL.Seq(
                                                    cellSet flatHashTableShapes 6 tbl newHashes,
                                                    HL.Seq(cellSet flatHashTableShapes 7 tbl newNexts, intLit 0L)))))))))))
        let body =
            HL.Let(
                [ capId ],
                arrayLengthForShape (ArrayValue keyShape) (cellGet flatHashTableShapes 0 tbl),
                HL.Let(
                    [ newCapId ],
                    HL.Op(IShl W64, [ HL.Var capId; intLit 1L ]),
                    HL.Let(
                        [ newKeysId ],
                        fsharpFixedArrayAlloc keyShape newCap,
                        if hasValues then
                            HL.Let([ newValuesId ], fsharpFixedArrayAlloc valueShape newCap, copyAndSwap)
                        else
                            copyAndSwap)))
        structural.Defs.Add(id, HL.Params.plain [ tableId ], None, body)
        id

    let findIdxHashedBody (tableExpr: HL.Expr) (keyExpr: HL.Expr) (hashExpr: HL.Expr) =
        let bucketsId, hashesId, nextsId, keysId =
            table "ht_b", table "ht_h", table "ht_n", table "ht_k"
        let hp1Id, curId, idxId, resId =
            rawInt "ht_hp1", rawInt "ht_cur", rawInt "ht_idx", rawInt "ht_res"
        let buckets, hashes, nexts, keys =
            HL.Var bucketsId, HL.Var hashesId, HL.Var nextsId, HL.Var keysId
        let hp1, cur, idx, res = HL.Var hp1Id, HL.Var curId, HL.Var idxId, HL.Var resId
        HL.Let(
            [ bucketsId ],
            cellGet flatHashTableShapes 1 tableExpr,
            HL.Let(
                [ hashesId ],
                cellGet flatHashTableShapes 6 tableExpr,
                HL.Let(
                    [ nextsId ],
                    cellGet flatHashTableShapes 7 tableExpr,
                    HL.Let(
                        [ keysId ],
                        cellGet flatHashTableShapes 0 tableExpr,
                        HL.Let(
                            [ hp1Id ],
                            rawAdd hashExpr (intLit 1L),
                            HL.Let(
                                [ curId ],
                                arrayGetForShape flatHashIntArrayShape buckets (hashBucketOf hashExpr (cellGet flatHashTableShapes 4 tableExpr)),
                                HL.Let(
                                    [ resId ],
                                    intLit -1L,
                                    HL.Seq(
                                        HL.rawBoolWhileLoop
                                            (rawNonZero cur)
                                            (HL.Let(
                                                [ idxId ],
                                                rawSub cur (intLit 1L),
                                                HL.IfRawBool(
                                                    HL.IfRawBool(
                                                        rawSame (arrayGetForShape flatHashIntArrayShape hashes idx) hp1,
                                                        tableKeyEq keyShape (flatHashArrayGet keyShape keys idx) keyExpr,
                                                        intLit 0L),
                                                    HL.Seq(HL.Set(resId, idx), HL.Set(curId, intLit 0L)),
                                                    HL.Set(curId, arrayGetForShape flatHashIntArrayShape nexts idx)))),
                                        res))))))))

    // FindHashed (table, key, hash) -> slot index >= 0, or -1
    let () =
        let tableId, keyId, hashId = table "find_table", key "find_key", rawInt "find_hash"
        let body = findIdxHashedBody (HL.Var tableId) (HL.Var keyId) (HL.Var hashId)
        structural.Defs.Add(fns.FindHashed, HL.Params.plain [ tableId; keyId; hashId ], None, body)

    // Find (table, key) -> slot index >= 0, or -1 (inlined findIdxHashedBody, preserving Wave 16)
    let () =
        let tableId, keyId, hashId = table "find_table", key "find_key", rawInt "find_hash"
        let body =
            HL.Let(
                [ hashId ],
                tableKeyHash keyShape (HL.Var keyId),
                findIdxHashedBody (HL.Var tableId) (HL.Var keyId) (HL.Var hashId))
        structural.Defs.Add(fns.Find, HL.Params.plain [ tableId; keyId ], None, body)

    // AddNew (table, key, value, hash)
    let () =
        let tableId, keyId, valueId, hashId =
            table "add_table", key "add_key", freshOfShape "add_value" valueShape, rawInt "add_hash"
        let freeId, freeSlotId, endSlotId, slotId =
            rawInt "add_free", rawInt "add_free_slot", rawInt "add_end_slot", rawInt "add_slot"
        let keysId, valuesId, hashesId, nextsId, bucketsId =
            table "add_keys", table "add_values", table "add_hashes", table "add_nexts", table "add_buckets"
        let shiftId, bucketId = rawInt "add_shift", rawInt "add_bucket"
        let tbl, keyV, valV, hashV = HL.Var tableId, HL.Var keyId, HL.Var valueId, HL.Var hashId
        let free, freeSlot, endSlot, slot = HL.Var freeId, HL.Var freeSlotId, HL.Var endSlotId, HL.Var slotId
        let keys, values, hashes, nexts, buckets =
            HL.Var keysId, HL.Var valuesId, HL.Var hashesId, HL.Var nextsId, HL.Var bucketsId
        let shift, bucket = HL.Var shiftId, HL.Var bucketId
        let growBuckets =
            HL.IfRawBool(
                rawAnd
                    (HL.Op(ICmp(W64, Gt), [ shift; intLit MinFlatShift ]))
                    (HL.Op(ICmp(W64, Gt), [ hashTableCount tbl; HL.Op(IShl W64, [ intLit 1L; rawSub (intLit 32L) shift ]) ])),
                emitIgnored (HL.PlainClosureCall(HL.Var(flatHashTableRehashFn ()), [ tbl; rawSub shift (intLit 1L) ])) (intLit 0L),
                intLit 0L)
        let writeEntry =
            HL.Let(
                [ keysId ],
                cellGet flatHashTableShapes 0 tbl,
                HL.Let(
                    [ hashesId ],
                    cellGet flatHashTableShapes 6 tbl,
                    HL.Let(
                        [ nextsId ],
                        cellGet flatHashTableShapes 7 tbl,
                        HL.Let(
                            [ bucketsId ],
                            cellGet flatHashTableShapes 1 tbl,
                            HL.Let(
                                [ shiftId ],
                                cellGet flatHashTableShapes 4 tbl,
                                HL.Let(
                                    [ bucketId ],
                                    hashBucketOf hashV shift,
                                    HL.Seq(
                                        flatArraySet keyShape keys slot keyV,
                                        HL.Seq(
                                            (if hasValues then
                                                 HL.Let([ valuesId ], cellGet flatHashTableShapes 5 tbl, flatArraySet valueShape values slot valV)
                                             else intLit 0L),
                                            HL.Seq(
                                                emitIgnored (fsharpArraySetScalar hashes slot (rawAdd hashV (intLit 1L))) (intLit 0L),
                                                HL.Seq(
                                                    emitIgnored (fsharpArraySetScalar nexts slot (arrayGetForShape flatHashIntArrayShape buckets bucket)) (intLit 0L),
                                                    HL.Seq(
                                                        emitIgnored (fsharpArraySetScalar buckets bucket (rawAdd slot (intLit 1L))) (intLit 0L),
                                                        HL.Seq(
                                                            cellSet flatHashTableShapes 2 tbl (rawAdd (hashTableCount tbl) (intLit 1L)),
                                                            growBuckets))))))))))))
        let body =
            HL.Let(
                [ freeId ],
                cellGet flatHashTableShapes 3 tbl,
                HL.Let(
                    [ slotId ],
                    HL.IfRawBool(
                        rawNonZero free,
                        HL.Let(
                            [ freeSlotId ],
                            rawSub free (intLit 1L),
                            HL.Seq(
                                cellSet flatHashTableShapes 3 tbl (arrayGetForShape flatHashIntArrayShape (cellGet flatHashTableShapes 7 tbl) freeSlot),
                                freeSlot)),
                        HL.Let(
                            [ endSlotId ],
                            cellGet flatHashTableShapes 8 tbl,
                            HL.Seq(
                                HL.IfRawBool(
                                    rawGe endSlot (arrayLengthForShape (ArrayValue keyShape) (cellGet flatHashTableShapes 0 tbl)),
                                    emitIgnored (HL.PlainClosureCall(HL.Var growFn, [ tbl ])) (intLit 0L),
                                    intLit 0L),
                                HL.Seq(
                                    cellSet flatHashTableShapes 8 tbl (rawAdd endSlot (intLit 1L)),
                                    endSlot)))),
                    writeEntry))
        structural.Defs.Add(fns.AddNew, HL.Params.plain [ tableId; keyId; valueId; hashId ], None, body)

    // Set (table, key, value)
    let () =
        let tableId, keyId, valueId, hashId, foundId =
            table "set_table", key "set_key", freshOfShape "set_value" valueShape, rawInt "set_hash", rawInt "set_found"
        let tbl = HL.Var tableId
        let updateValue =
            if hasValues then
                flatArraySet valueShape (cellGet flatHashTableShapes 5 tbl) (HL.Var foundId) (HL.Var valueId)
            else
                intLit 0L
        let body =
            HL.Let(
                [ hashId ],
                tableKeyHash keyShape (HL.Var keyId),
                HL.Let(
                    [ foundId ],
                    HL.PlainClosureCall(HL.Var fns.FindHashed, [ tbl; HL.Var keyId; HL.Var hashId ]),
                    HL.IfRawBool(
                        rawGe (HL.Var foundId) (intLit 0L),
                        updateValue,
                        emitIgnored (HL.PlainClosureCall(HL.Var fns.AddNew, [ tbl; HL.Var keyId; HL.Var valueId; HL.Var hashId ])) (intLit 0L))))
        structural.Defs.Add(fns.Set, HL.Params.plain [ tableId; keyId; valueId ], None, body)

    // Remove (table, key) -> 1 if removed, 0 otherwise
    let () =
        let tableId, keyId, hashId, hp1Id, bucketId =
            table "remove_table", key "remove_key", rawInt "remove_hash", rawInt "remove_hp1", rawInt "remove_bucket"
        let bucketsId, hashesId, nextsId, keysId =
            table "remove_buckets", table "remove_hashes", table "remove_nexts", table "remove_keys"
        let prevId, curId, idxId, foundId, nextId =
            rawInt "remove_prev", rawInt "remove_cur", rawInt "remove_idx", rawInt "remove_found", rawInt "remove_next"
        let tbl, buckets, hashes, nexts, keys =
            HL.Var tableId, HL.Var bucketsId, HL.Var hashesId, HL.Var nextsId, HL.Var keysId
        let hp1, bucket, prev, cur, idx, found, next =
            HL.Var hp1Id, HL.Var bucketId, HL.Var prevId, HL.Var curId, HL.Var idxId, HL.Var foundId, HL.Var nextId
        let matches =
            HL.IfRawBool(
                rawSame (arrayGetForShape flatHashIntArrayShape hashes idx) hp1,
                tableKeyEq keyShape (flatHashArrayGet keyShape keys idx) (HL.Var keyId),
                intLit 0L)
        let unlink =
            HL.Let(
                [ nextId ],
                arrayGetForShape flatHashIntArrayShape nexts idx,
                HL.Seq(
                    HL.IfRawBool(
                        rawNonZero prev,
                        emitIgnored (fsharpArraySetScalar nexts (rawSub prev (intLit 1L)) next) (intLit 0L),
                        emitIgnored (fsharpArraySetScalar buckets bucket next) (intLit 0L)),
                    HL.Seq(
                        emitIgnored (fsharpArraySetScalar hashes idx (intLit 0L)) (intLit 0L),
                        HL.Seq(
                            flatArrayClearIfRoot keyShape keys idx,
                            HL.Seq(
                                (if hasValues then flatArrayClearIfRoot valueShape (cellGet flatHashTableShapes 5 tbl) idx else intLit 0L),
                                HL.Seq(
                                    emitIgnored (fsharpArraySetScalar nexts idx (cellGet flatHashTableShapes 3 tbl)) (intLit 0L),
                                    HL.Seq(
                                        cellSet flatHashTableShapes 3 tbl (rawAdd idx (intLit 1L)),
                                        HL.Seq(
                                            cellSet flatHashTableShapes 2 tbl (rawSub (hashTableCount tbl) (intLit 1L)),
                                            HL.Set(foundId, intLit 1L)))))))))
        let body =
            HL.Let(
                [ hashId ],
                tableKeyHash keyShape (HL.Var keyId),
                HL.Let(
                    [ hp1Id ],
                    rawAdd (HL.Var hashId) (intLit 1L),
                    HL.Let(
                        [ bucketId ],
                        hashBucketOf (HL.Var hashId) (cellGet flatHashTableShapes 4 tbl),
                        HL.Let(
                            [ bucketsId ],
                            cellGet flatHashTableShapes 1 tbl,
                            HL.Let(
                                [ hashesId ],
                                cellGet flatHashTableShapes 6 tbl,
                                HL.Let(
                                    [ nextsId ],
                                    cellGet flatHashTableShapes 7 tbl,
                                    HL.Let(
                                        [ keysId ],
                                        cellGet flatHashTableShapes 0 tbl,
                                        HL.Let(
                                            [ prevId ],
                                            intLit 0L,
                                            HL.Let(
                                                [ curId ],
                                                arrayGetForShape flatHashIntArrayShape buckets bucket,
                                                HL.Let(
                                                    [ foundId ],
                                                    intLit 0L,
                                                    HL.Seq(
                                                        HL.rawBoolWhileLoop
                                                            (rawNonZero cur)
                                                            (HL.Let(
                                                                [ idxId ],
                                                                rawSub cur (intLit 1L),
                                                                HL.IfRawBool(
                                                                    matches,
                                                                    HL.Seq(unlink, HL.Set(curId, intLit 0L)),
                                                                    HL.Seq(HL.Set(prevId, cur), HL.Set(curId, arrayGetForShape flatHashIntArrayShape nexts idx))))),
                                                        found)))))))))))
        structural.Defs.Add(fns.Remove, HL.Params.plain [ tableId; keyId ], None, body)
    fns

/// The functions of one instantiation. `identityTableFns` stays on the weak-key record path
/// (`__FSharpHashTable`); `Dictionary` and `HashSet` use the flat parallel-array path.
let rec private hashTableFnsOf (keyShape: ValueShape) (valueShape: ValueShape) : HashTableFns =
    let instance = keyShape, valueShape
    match structural.HashTableFns.TryGetValue instance with
    | true, fns -> fns
    | _ ->
        let fns = flatHashTableFnsNew true keyShape valueShape
        structural.HashTableFns[instance] <- fns
        fns

and private hashSetFnsOf (elemShape: ValueShape) : HashTableFns =
    match structural.HashSetFns.TryGetValue elemShape with
    | true, fns -> fns
    | _ ->
        let fns = flatHashTableFnsNew false elemShape int32Shape
        structural.HashSetFns[elemShape] <- fns
        fns

and private identityTableFns () : HashTableFns =
    match structural.IdentityTableFns with
    | Some fns -> fns
    | None ->
        let fns = hashTableFnsNew true UnknownValue int32Shape
        structural.IdentityTableFns <- Some fns
        fns

and private hashTableFnsNew (weakKeys: bool) (keyShape: ValueShape) (valueShape: ValueShape) : HashTableFns =
        // A table is a heap record and an entry one or 0: tagged values. Keys and values are
        // values of their shapes, a hash a raw integer; adding, setting and removing return one.
        let table prefix = Ident.withKind ValueKind.Value (freshIdent prefix)
        let key prefix = freshOfShape prefix keyShape
        let hash prefix = freshOfShape prefix int64Shape
        let fns =
            { Find = table "hash_find"
              FindHashed = table "hash_find_hashed"
              AddNew = hash "hash_add_new"
              Set = hash "hash_set"
              Remove = hash "hash_remove" }
        let valSlot = int64 (compactRecordFieldSlotCount keyShape)
        let payloadSlots = hashEntryPayloadSlots keyShape valueShape
        let hashSlot = hashEntryHashSlot keyShape valueShape
        let nextSlot = hashEntryNextSlot keyShape valueShape
        let indexSlot = hashEntryIndexSlot keyShape valueShape
        let entryKey (entry: HL.Expr) = slottedTupleGet [ keyShape; valueShape ] entry 0
        let entryHash (entry: HL.Expr) = hashEntryHashAt hashSlot entry
        let entryNext (entry: HL.Expr) = hashEntryNextAt nextSlot entry
        let entrySetNext (entry: HL.Expr) (next: HL.Expr) = hashEntrySetNextAt nextSlot entry next
        let entryIndex (entry: HL.Expr) = hashEntryIndexAt indexSlot entry
        let bucketHead (table: HL.Expr) (hash: HL.Expr) =
            arrayGetForShape hashBucketsShape (cellGet hashTableShapes 1 table) (hashBucketOf hash (cellGet hashTableShapes 4 table))

        let findHashedBody (tableExpr: HL.Expr) (keyExpr: HL.Expr) (hashExpr: HL.Expr) =
            let curId, resultId = freshIdent "find_cur", freshIdent "find_result"
            let cur, result = HL.Var curId, HL.Var resultId
            HL.Let(
                [ curId ],
                bucketHead tableExpr hashExpr,
                HL.Let(
                    [ resultId ],
                    intLit 0L,
                    HL.Seq(
                        HL.rawBoolWhileLoop
                            (rawNonZero cur)
                            (HL.IfRawBool(
                                HL.IfRawBool(
                                    rawSame (entryHash cur) hashExpr,
                                    tableKeyEq keyShape (entryKey cur) keyExpr,
                                    intLit 0L),
                                HL.Seq(HL.Set(resultId, cur), HL.Set(curId, intLit 0L)),
                                HL.Set(curId, entryNext cur))),
                        result)))

        // FindHashed (table, key, hash)
        let () =
            let tableId, keyId, hashId = table "find_table", key "find_key", hash "find_hash"
            let body = findHashedBody (HL.Var tableId) (HL.Var keyId) (HL.Var hashId)
            structural.Defs.Add(fns.FindHashed, HL.Params.plain [ tableId; keyId; hashId ], None, body)

        // Find (table, key)
        let () =
            let tableId, keyId, hashId = table "find_table", key "find_key", hash "find_hash"
            let body =
                HL.Let(
                    [ hashId ],
                    tableKeyHash keyShape (HL.Var keyId),
                    findHashedBody (HL.Var tableId) (HL.Var keyId) (HL.Var hashId))
            structural.Defs.Add(fns.Find, HL.Params.plain [ tableId; keyId ], None, body)

        // AddNew (table, key, value, hash)
        let () =
            let tableId, keyId, valueId, hashId = table "add_table", key "add_key", freshOfShape "add_value" valueShape, hash "add_hash"
            let shiftId, slotId, freeId, entryId, bucketId, deadId =
                freshIdent "add_shift", freshIdent "add_slot", freshIdent "add_free", freshIdent "add_entry", freshIdent "add_bucket", freshIdent "add_dead"
            let table, slot, free, entry, bucket, dead =
                HL.Var tableId, HL.Var slotId, HL.Var freeId, HL.Var entryId, HL.Var bucketId, HL.Var deadId
            let grow =
                // One bucket per entry (after this one), until the bucket array can grow no further.
                HL.Let(
                    [ shiftId ],
                    cellGet hashTableShapes 4 table,
                    HL.IfRawBool(
                        rawAnd
                            (HL.Op(ICmp(W64, Gt), [ HL.Var shiftId; intLit 17L ]))
                            (HL.Op(ICmp(W64, Gt), [ hashTableCount table; HL.Op(IShl W64, [ intLit 1L; rawSub (intLit 32L) (HL.Var shiftId) ]) ])),
                        emitIgnored (HL.PlainClosureCall(HL.Var(hashTableRehashFn payloadSlots), [ table; rawSub (HL.Var shiftId) (intLit 1L) ])) (intLit 0L),
                        intLit 0L))
            let newEntry =
                let keySlots =
                    if compactRecordFieldIsTwoSlot keyShape then
                        inlineFloat64StoreSlots (twoSlotFieldBits keyShape keyShape (HL.Var keyId))
                    else
                        [ aggregateSlotExprForShape keyShape (HL.Var keyId) ]
                let valSlots =
                    if compactRecordFieldIsTwoSlot valueShape then
                        inlineFloat64StoreSlots (twoSlotFieldBits valueShape valueShape (HL.Var valueId))
                    else
                        [ aggregateSlotExprForShape valueShape (HL.Var valueId) ]
                let fields = keySlots @ valSlots @ [ HL.Var hashId; intLit 0L; intLit 0L ]
                let roots =
                    compactRecordFieldSlotRoots keyShape
                    @ compactRecordFieldSlotRoots valueShape
                    @ [ false; true; false ]
                if weakKeys then fsharpWeakRecordNewNamed "__FSharpIdentityEntry" (fields @ [ intLit 0L ]) (roots @ [ false ])
                else fsharpTupleNewWithMask fields roots
            // GC: no raw integer is carried across an allocation in a variable. The entry is
            // allocated first, from the parameters; everything after it reads what it needs from
            // the entry or the table again; growing, which allocates, comes last. (A raw key or
            // hash that the backend takes for a reference is rewritten by the collector whenever
            // it equals the offset of a young object: keys like 0, 7, 14 did exactly that.)
            let body =
                HL.Let(
                    [ entryId ],
                    newEntry,
                    HL.Let(
                        [ freeId ],
                        cellGet hashTableShapes 3 table,
                        HL.Let(
                            [ slotId ],
                            HL.IfRawBool(
                                rawGe free (intLit 0L),
                                free,
                                fsharpResizeArrayLengthRaw (hashTableEntries table)),
                            HL.Seq(
                                hashEntrySetInt entry indexSlot slot,
                                HL.Let(
                                    [ bucketId ],
                                    hashBucketOf (entryHash entry) (cellGet hashTableShapes 4 table),
                                    HL.Seq(
                                        entrySetNext entry (arrayGetForShape hashBucketsShape (cellGet hashTableShapes 1 table) bucket),
                                        HL.Seq(
                                            emitIgnored (fsharpArraySetRawForShape UnknownValue (cellGet hashTableShapes 1 table) bucket entry) (intLit 0L),
                                            HL.Seq(
                                                cellSet hashTableShapes 2 table (rawAdd (hashTableCount table) (intLit 1L)),
                                                HL.Seq(
                                                    HL.IfRawBool(
                                                        rawGe free (intLit 0L),
                                                        HL.Let(
                                                            [ deadId ],
                                                            fsharpResizeArrayGetRaw (hashTableEntries table) slot,
                                                            HL.Seq(
                                                                cellSet hashTableShapes 3 table (entryIndex dead),
                                                                emitIgnored (fsharpResizeArraySetRaw (hashTableEntries table) slot entry) (intLit 0L))),
                                                        emitIgnored (fsharpResizeArrayPush (hashTableEntries table) entry) (intLit 0L)),
                                                    grow)))))))))
            structural.Defs.Add(fns.AddNew, HL.Params.plain [ tableId; keyId; valueId; hashId ], None, body)

        // Set (table, key, value)
        let () =
            let tableId, keyId, valueId, hashId, foundId =
                table "set_table", key "set_key", freshOfShape "set_value" valueShape, freshIdent "set_hash", freshIdent "set_found"
            let args = [ HL.Var tableId; HL.Var keyId; HL.Var valueId; HL.Var hashId ]
            let updateValue =
                if compactRecordFieldIsTwoSlot valueShape then
                    compactRecordTwoSlotSet (HL.Var foundId) valSlot (twoSlotFieldBits valueShape valueShape (HL.Var valueId))
                else
                    slotSetOf valueShape (HL.Var foundId) valSlot (aggregateSlotExprForShape valueShape (HL.Var valueId))
            let body =
                HL.Let(
                    [ hashId ],
                    tableKeyHash keyShape (HL.Var keyId),
                    HL.Let(
                        [ foundId ],
                        HL.PlainClosureCall(HL.Var fns.FindHashed, [ HL.Var tableId; HL.Var keyId; HL.Var hashId ]),
                        HL.IfRawBool(
                            rawNonZero (HL.Var foundId),
                            HL.Seq(updateValue, intLit 0L),
                            emitIgnored (HL.PlainClosureCall(HL.Var fns.AddNew, args)) (intLit 0L))))
            structural.Defs.Add(fns.Set, HL.Params.plain [ tableId; keyId; valueId ], None, body)

        // Remove (table, key)
        let () =
            let tableId, keyId, hashId, bucketId = table "remove_table", key "remove_key", freshIdent "remove_hash", freshIdent "remove_bucket"
            let prevId, curId, foundId, nextId = freshIdent "remove_prev", freshIdent "remove_cur", freshIdent "remove_found", freshIdent "remove_next"
            let indexId = freshIdent "remove_index"
            let table, prev, cur, found, next, bucket =
                HL.Var tableId, HL.Var prevId, HL.Var curId, HL.Var foundId, HL.Var nextId, HL.Var bucketId
            let hash = HL.Var hashId
            let matches =
                HL.IfRawBool(rawSame (entryHash cur) hash, tableKeyEq keyShape (entryKey cur) (HL.Var keyId), intLit 0L)
            let clearKey =
                if aggregateSlotIsGcRoot keyShape then fsharpPackedFieldSet cur 0L (intLit 0L)
                else intLit 0L
            let clearVal =
                if aggregateSlotIsGcRoot valueShape then fsharpPackedFieldSet cur valSlot (intLit 0L)
                else intLit 0L
            let unlink =
                HL.Let(
                    [ nextId ],
                    entryNext cur,
                    HL.Seq(
                        HL.IfRawBool(
                            rawNonZero prev,
                            entrySetNext prev next,
                            emitIgnored (fsharpArraySetRawForShape UnknownValue (cellGet hashTableShapes 1 table) bucket next) (intLit 0L)),
                        HL.Seq(
                            // The dead entry stays in its slot and chains the free slots; it holds
                            // no reference to the key or value any more.
                            hashEntrySetInt cur hashSlot (intLit -1L),
                            HL.Seq(
                                clearKey,
                                HL.Seq(
                                    clearVal,
                                    HL.Seq(
                                        entrySetNext cur (intLit 0L),
                                        HL.Let(
                                            [ indexId ],
                                            entryIndex cur,
                                            HL.Seq(
                                                hashEntrySetInt cur indexSlot (cellGet hashTableShapes 3 table),
                                                HL.Seq(
                                                    cellSet hashTableShapes 3 table (HL.Var indexId),
                                                    HL.Seq(
                                                        cellSet hashTableShapes 2 table (rawSub (hashTableCount table) (intLit 1L)),
                                                        HL.Set(foundId, intLit 1L)))))))))))
            let body =
                HL.Let(
                    [ hashId ],
                    tableKeyHash keyShape (HL.Var keyId),
                    HL.Let(
                        [ bucketId ],
                        hashBucketOf hash (cellGet hashTableShapes 4 table),
                        HL.Let(
                            [ prevId ],
                            intLit 0L,
                            HL.Let(
                                [ curId ],
                                arrayGetForShape hashBucketsShape (cellGet hashTableShapes 1 table) bucket,
                                HL.Let(
                                    [ foundId ],
                                    intLit 0L,
                                    HL.Seq(
                                        HL.rawBoolWhileLoop
                                            (rawNonZero cur)
                                            (HL.IfRawBool(
                                                matches,
                                                HL.Seq(unlink, HL.Set(curId, intLit 0L)),
                                                HL.Seq(HL.Set(prevId, cur), HL.Set(curId, entryNext cur)))),
                                        found))))))
            structural.Defs.Add(fns.Remove, HL.Params.plain [ tableId; keyId ], None, body)
        fns

/// `d.[key]`, `d.TryGetValue` & co: slot index >= 0 if present, or -1.
let private hashFind (keyShape: ValueShape) (valueShape: ValueShape) (table: HL.Expr) (key: HL.Expr) =
    HL.PlainClosureCall(HL.Var (hashTableFnsOf keyShape valueShape).Find, [ table; key ])

/// `h.Contains x`: slot index >= 0 if present, or -1.
let private hashSetFind (elemShape: ValueShape) (table: HL.Expr) (key: HL.Expr) =
    HL.PlainClosureCall(HL.Var (hashSetFnsOf elemShape).Find, [ table; key ])

/// `d.[key] <- value`.
let private hashSet (keyShape: ValueShape) (valueShape: ValueShape) (table: HL.Expr) (key: HL.Expr) (value: HL.Expr) =
    HL.PlainClosureCall(HL.Var (hashTableFnsOf keyShape valueShape).Set, [ table; key; value ])

/// (table, key) operands evaluated once, in order.
let private withHashOperands (table: HL.Expr) (key: HL.Expr) (body: HL.Expr -> HL.Expr -> HL.Expr) =
    let tableId = freshIdent "hash_op_table" |> Ident.withKind ValueKind.Value
    let keyId = freshIdent "hash_op_key"
    HL.Let([ tableId ], table, HL.Let([ keyId ], key, body (HL.Var tableId) (HL.Var keyId)))

let private concat (left: HL.Expr) (right: HL.Expr) = strConcat left right

let private keyText (key: LoweredExpr) =
    match tryFSharpStringOfValue key with
    | Some text -> text
    | None -> stringLit "(key)"

/// `h.Add x`: add `key` unless present, answering whether it was added.
let private hashSetAdd (elemShape: ValueShape) (table: HL.Expr) (key: HL.Expr) =
    let fns = hashSetFnsOf elemShape
    let hashId, foundId = freshOfShape "hashset_add_hash" int64Shape, freshOfShape "hashset_add_found" int64Shape
    withHashOperands table key (fun table key ->
        HL.Let(
            [ hashId ],
            tableKeyHash elemShape key,
            HL.Let(
                [ foundId ],
                HL.PlainClosureCall(HL.Var fns.FindHashed, [ table; key; HL.Var hashId ]),
                HL.IfRawBool(
                    rawGe (HL.Var foundId) (intLit 0L),
                    intLit 0L,
                    emitIgnored (HL.PlainClosureCall(HL.Var fns.AddNew, [ table; key; intLit 0L; HL.Var hashId ])) (intLit 1L)))))

/// `d.Add(key, value)`: a key that is present throws, as in .NET.
let private dictionaryAdd (keyShape: ValueShape) (valueShape: ValueShape) (table: HL.Expr) (key: LoweredExpr) (value: HL.Expr) =
    let fns = hashTableFnsOf keyShape valueShape
    let hashId, valueId = freshOfShape "dict_add_hash" int64Shape, freshOfShape "dict_add_value" valueShape
    withHashOperands table key.Expr (fun table keyVar ->
        HL.Let(
            [ valueId ],
            value,
            HL.Let(
                [ hashId ],
                tableKeyHash keyShape keyVar,
                HL.IfRawBool(
                    rawGe (HL.PlainClosureCall(HL.Var fns.FindHashed, [ table; keyVar; HL.Var hashId ])) (intLit 0L),
                    throwExn
                        ArgumentChain
                        (concat (stringLit "An item with the same key has already been added. Key: ") (keyText { key with Expr = keyVar })),
                    emitIgnored (HL.PlainClosureCall(HL.Var fns.AddNew, [ table; keyVar; HL.Var valueId; HL.Var hashId ])) (intLit 0L)))))

/// `d.[key]`: a missing key throws, as in .NET.
let private dictionaryGet (keyShape: ValueShape) (valueShape: ValueShape) (table: HL.Expr) (key: LoweredExpr) =
    let idxId = freshOfShape "dict_get_idx" int64Shape
    withHashOperands table key.Expr (fun table keyVar ->
        HL.Let(
            [ idxId ],
            hashFind keyShape valueShape table keyVar,
            HL.IfRawBool(
                rawGe (HL.Var idxId) (intLit 0L),
                flatHashArrayGet valueShape (cellGet flatHashTableShapes 5 table) (HL.Var idxId),
                throwExn
                    KeyNotFoundChain
                    (concat (concat (stringLit "The given key '") (keyText { key with Expr = keyVar })) (stringLit "' was not present in the dictionary.")))))

/// The tuple `d.TryGetValue key` returns when its out parameter is tupled.
let private dictionaryTryGetTuple (keyShape: ValueShape) (valueShape: ValueShape) (table: HL.Expr) (key: HL.Expr) =
    let idxId = freshOfShape "dict_try_idx" int64Shape
    let idx = HL.Var idxId
    withHashOperands table key (fun table keyVar ->
        HL.Let(
            [ idxId ],
            hashFind keyShape valueShape table keyVar,
            HL.IfRawBool(
                rawGe idx (intLit 0L),
                slottedTupleNew [ int32Shape; valueShape ] [ intLit 1L; flatHashArrayGet valueShape (cellGet flatHashTableShapes 5 table) idx ],
                slottedTupleNew [ int32Shape; valueShape ] [ intLit 0L; zeroValueForShape valueShape ])))

// The identity table behind `PhysicalHash`: a hash table keyed on the reference, in a cell
// [table; collection count at the last refresh; next id]. A collection moves the keys, and the
// buckets go stale with them, so the first lookup after a collection takes each entry's hash again
// from the reference the collector has updated and rebuilds the buckets. That is one pass over the
// table per collection in which it is used; the collection itself copied the young entries.
//
// The table is WEAK: its entries are weak-key records (BuiltinMetadata.WeakKeyRecord), so an entry
// does not keep its object alive, and the collector clears the key of an entry whose object died.
// The refresh drops those entries (their slots are reused, as a removed entry's are). A document
// world keeps the table for its life, and every object ever hashed (a cascade cache's keys, which
// the cache itself drops) stayed in it. The answer is an id from a counter, not the entry's slot:
// it is stable for the object's life and distinct between objects even when slots are reused.
// `PhysicalHash null` is 0, as in .NET (and a null key could not be told from a cleared one).
let private physicalHashShapes = [ UnknownValue; IntValue(W64, Signed); IntValue(W64, Signed) ]

let private physicalHashCellNew () =
    let tableId = freshIdent "physical_hash_table"
    HL.Let([ tableId ], hashTableNew (), cellNew "__FSharpIdentityTable" physicalHashShapes [ HL.Var tableId; intLit -1L; intLit 1L ])

let private physicalHashBody (cell: HL.Expr) (objId: Ident.Ident) =
    let fns = identityTableFns ()
    let obj = HL.Var objId
    let tableId, entriesId, lenId, iId, entryId, foundId, hashId =
        freshIdent "identity_table", freshIdent "identity_entries", freshIdent "identity_len", freshIdent "identity_i",
        freshIdent "identity_entry", freshIdent "identity_found", freshIdent "identity_hash"
    let stampId = freshIdent "identity_stamp"
    let table, entries, len, i, entry, found, hash =
        HL.Var tableId, HL.Var entriesId, HL.Var lenId, HL.Var iId, HL.Var entryId, HL.Var foundId, HL.Var hashId
    // A live entry takes its hash again; an entry whose key the collector cleared goes on the free
    // list (as `Remove` leaves one: hash -1, no value, its index slot chaining the free slots).
    let refreshEntry =
        HL.IfRawBool(
            rawGe (hashEntryHashAt 2L entry) (intLit 0L),
            HL.IfRawBool(
                rawEq (slotBitsOf UnknownValue entry 0L) (intLit 0L),
                HL.Seq(
                    hashEntrySetInt entry 2L (intLit -1L),
                    HL.Seq(
                        fsharpPackedFieldSet entry 1L (intLit 0L),
                        HL.Seq(
                            hashEntrySetNextAt 3L entry (intLit 0L),
                            HL.Seq(
                                hashEntrySetInt entry 4L (cellGet hashTableShapes 3 table),
                                HL.Seq(
                                    cellSet hashTableShapes 3 table i,
                                    HL.Seq(cellSet hashTableShapes 2 table (rawSub (hashTableCount table) (intLit 1L)), intLit 0L)))))),
                HL.Seq(
                    hashEntrySetInt entry 2L (HL.Op(IAnd W64, [ slotBitsOf UnknownValue entry 0L; intLit 0x7FFFFFFFL ])),
                    intLit 0L)),
            intLit 0L)
    let refresh =
        HL.Let(
            [ entriesId ],
            hashTableEntries table,
            HL.Let(
                [ lenId ],
                fsharpResizeArrayLengthRaw entries,
                HL.Let(
                    [ iId ],
                    intLit 0L,
                    HL.Seq(
                        HL.rawBoolWhileLoop
                            (rawLt i len)
                            (HL.Let(
                                [ entryId ],
                                fsharpResizeArrayGetRaw entries i,
                                HL.Seq(refreshEntry, HL.Set(iId, rawAdd i (intLit 1L))))),
                        emitIgnored
                            (HL.PlainClosureCall(HL.Var(hashTableRehashFn (hashEntryPayloadSlots UnknownValue int32Shape)), [ table; cellGet hashTableShapes 4 table ]))
                            (intLit 0L)))))
    // The rehash allocates, so it can itself be overtaken by a collection: the stamp is the count
    // from BEFORE the pass, and the pass repeats until no collection has happened since.
    HL.IfRawBool(
        rawEq obj (intLit 0L),
        intLit 0L,
        HL.Let(
            [ tableId ],
            cellGet physicalHashShapes 0 cell,
            HL.Seq(
                HL.rawBoolWhileLoop
                    (rawNe (cellGet physicalHashShapes 1 cell) (call "fsharp_gc_count" [ intLit 0L ]))
                    (HL.Let(
                        [ stampId ],
                        call "fsharp_gc_count" [ intLit 0L ],
                        HL.Seq(refresh, cellSet physicalHashShapes 1 cell (HL.Var stampId)))),
                HL.Let(
                    [ hashId ],
                    HL.Op(IAnd W64, [ obj; intLit 0x7FFFFFFFL ]),
                    HL.Let(
                        [ foundId ],
                        HL.PlainClosureCall(HL.Var fns.FindHashed, [ table; obj; hash ]),
                        HL.IfRawBool(
                            rawNonZero found,
                            slotBitsOf int32Shape found 1L,
                            // The answer is taken before the table can move anything.
                            HL.Let(
                                [ iId ],
                                cellGet physicalHashShapes 2 cell,
                                HL.Seq(
                                    cellSet physicalHashShapes 2 cell (rawAdd i (intLit 1L)),
                                    emitIgnored (HL.PlainClosureCall(HL.Var fns.AddNew, [ table; obj; i; hash ])) i))))))))

/// `t.Clear()`: empty, and back to the initial parallel-array capacities.
let private flatHashTableClear (keyShape: ValueShape) (valueShape: ValueShape) (hasValues: bool) (table: HL.Expr) =
    let tableId = freshIdent "clear_table" |> Ident.withKind ValueKind.Value
    let keysId = freshIdent "clear_keys" |> Ident.withKind ValueKind.Value
    let valuesId = freshIdent "clear_values" |> Ident.withKind ValueKind.Value
    let hashesId = freshIdent "clear_hashes" |> Ident.withKind ValueKind.Value
    let nextsId = freshIdent "clear_nexts" |> Ident.withKind ValueKind.Value
    let bucketsId = freshIdent "clear_buckets" |> Ident.withKind ValueKind.Value
    let t = HL.Var tableId
    let swap valuesExpr =
        HL.Seq(
            cellSet flatHashTableShapes 0 t (HL.Var keysId),
            HL.Seq(
                cellSet flatHashTableShapes 1 t (HL.Var bucketsId),
                HL.Seq(
                    cellSet flatHashTableShapes 2 t (intLit 0L),
                    HL.Seq(
                        cellSet flatHashTableShapes 3 t (intLit 0L),
                        HL.Seq(
                            cellSet flatHashTableShapes 4 t (intLit InitialShift),
                            HL.Seq(
                                cellSet flatHashTableShapes 5 t valuesExpr,
                                HL.Seq(
                                    cellSet flatHashTableShapes 6 t (HL.Var hashesId),
                                    HL.Seq(
                                        cellSet flatHashTableShapes 7 t (HL.Var nextsId),
                                        HL.Seq(cellSet flatHashTableShapes 8 t (intLit 0L), intLit 0L)))))))))
    let allocMeta valuesExpr =
        HL.Let(
            [ hashesId ],
            fsharpFixedArrayAlloc int32Shape (intLit InitialFlatCap),
            HL.Let(
                [ nextsId ],
                fsharpFixedArrayAlloc int32Shape (intLit InitialFlatCap),
                HL.Let(
                    [ bucketsId ],
                    fsharpFixedArrayAlloc int32Shape (intLit InitialBuckets),
                    swap valuesExpr)))
    HL.Let(
        [ tableId ],
        table,
        HL.Let(
            [ keysId ],
            fsharpFixedArrayAlloc keyShape (intLit InitialFlatCap),
            if hasValues then
                HL.Let([ valuesId ], fsharpFixedArrayAlloc valueShape (intLit InitialFlatCap), allocMeta (HL.Var valuesId))
            else
                allocMeta (intLit 0L)))

// ---------------------------------------------------------------------------
// STOPWATCH. A cell [start ms; accumulated ms; running]. The clock is the runtime's monotonic
// host clock, which has millisecond resolution; ticks are nanoseconds, the
// value of `Stopwatch.Frequency` on this platform, so tick arithmetic means the same as on .NET.
// ---------------------------------------------------------------------------

let private stopwatchShapes = [ IntValue(W64, Signed); IntValue(W64, Signed); int32Shape ]
let private clockMs () = untagFromHiddenSlot "int64" (sharedAbiValue "runtime_host_now_ms" [])
let private stopwatchNew (running: bool) =
    let startId = freshIdent "stopwatch_start"
    HL.Let(
        [ startId ],
        clockMs (),
        cellNew "__FSharpStopwatch" stopwatchShapes [ HL.Var startId; intLit 0L; intLit (if running then 1L else 0L) ])

/// The milliseconds a stopwatch has measured, running or not.
let private stopwatchElapsedMs (watch: HL.Expr) =
    HL.Op(
        IAdd W64,
        [ cellGet stopwatchShapes 1 watch
          HL.IfRawBool(
              rawNonZero (cellGet stopwatchShapes 2 watch),
              HL.Op(ISub W64, [ clockMs (); cellGet stopwatchShapes 0 watch ]),
              intLit 0L) ])

// ---------------------------------------------------------------------------
// PRINTF. `sprintf` / `failwithf` formats with any number of conversions, expanded at compile
// time into string concatenations: the format text is a literal, so each conversion is known and
// each argument's type is the checker's.
//
//   %d %i %u      decimal, signed or unsigned as the argument's type says
//   %x %X         hexadecimal of the argument's bits at its own width (-1 is "ffffffff")
//   %s %c %b      a string, a char, "true" / "false"
//   %f %F %.Nf    fixed notation, N decimals (6 by default), from the EXACT value of the double,
//                 rounded to nearest with a tie to even - what .NET's "F" format does
//   %g            six significant digits, trailing zeros dropped, for magnitudes that print
//                 without an exponent; outside that range it THROWS (NotSupported)
//   %A %O         an integer, bool, char (%A quotes it), string (%A quotes it) or float
//   flags         `0` (zero-pad a number), `-` (left-justify), a width
//
// Anything else - %e, `*` widths, `+`, a record or union under %A - is not formatted. `sprintf`
// REFUSES such a format at compile time: its text is a value the program computes with.
// `failwithf` still throws its exception, with the unformattable conversion left in the message
// as written (`%A`): refusing would refuse every function that can fail.
// ---------------------------------------------------------------------------

type private PrintfPiece =
    | PrintfText of string
    | PrintfConversion of flags: string * width: int option * precision: int option * spec: char

let private parsePrintfFormat (format: string) : PrintfPiece list option =
    let pieces = ResizeArray<PrintfPiece>()
    let text = System.Text.StringBuilder()
    let flush () =
        if text.Length > 0 then
            pieces.Add(PrintfText(text.ToString()))
            text.Clear() |> ignore
    let mutable i = 0
    let mutable ok = true
    while ok && i < format.Length do
        if format[i] <> '%' then
            text.Append(format[i]) |> ignore
            i <- i + 1
        elif i + 1 < format.Length && format[i + 1] = '%' then
            text.Append('%') |> ignore
            i <- i + 2
        else
            let mutable j = i + 1
            let flagStart = j
            while j < format.Length && "0-+ #".Contains(format[j]) do j <- j + 1
            let flags = format.Substring(flagStart, j - flagStart)
            let widthStart = j
            while j < format.Length && Char.IsDigit format[j] do j <- j + 1
            let width = if j > widthStart then Some(int (format.Substring(widthStart, j - widthStart))) else None
            let precision =
                if j < format.Length && format[j] = '.' then
                    let precisionStart = j + 1
                    j <- precisionStart
                    while j < format.Length && Char.IsDigit format[j] do j <- j + 1
                    Some(if j > precisionStart then int (format.Substring(precisionStart, j - precisionStart)) else 0)
                else None
            if j < format.Length && Char.IsLetter format[j] then
                flush ()
                pieces.Add(PrintfConversion(flags, width, precision, format[j]))
                i <- j + 1
            else
                ok <- false
    flush ()
    if ok then Some(List.ofSeq pieces) else None

let private strOfInt (value: HL.Expr) = call "fsharp_int64_to_string" [ value ]
let private strOfChar (code: HL.Expr) = call "fsharp_char_to_string" [ code ]
let private strSub (s: HL.Expr) (start: HL.Expr) (stop: HL.Expr) =
    call "fsharp_string_substring" [ s; dwTaggedInt start; dwTaggedInt stop ]

let private generatedFn (key: string) (prefix: string) (resultShape: ValueShape) (parameters: (string * ValueShape) list)
                        (body: HL.Expr list -> HL.Expr) : Ident.Ident =
    match structural.TextFns.TryGetValue key with
    | true, id -> id
    | _ ->
        let id = freshOfShape prefix resultShape
        structural.TextFns[key] <- id
        let paramIds = parameters |> List.map (fun (name, shape) -> freshOfShape name shape)
        structural.Defs.Add(id, HL.Params.plain paramIds, None, body (paramIds |> List.map HL.Var))
        id

/// `repeat(code, count)`: the character `code`, `count` times.
let private repeatCharFn () =
    generatedFn "repeat" "text_repeat_fn" StringValue [ "code", int64Shape; "count", int64Shape ] (fun ps ->
        let code, count = ps[0], ps[1]
        let resultId, iId = freshIdent "repeat_result", freshIdent "repeat_i"
        let result, i = HL.Var resultId, HL.Var iId
        // A builder of tagged char codes, joined once: linear in `count`.
        HL.Let(
            [ resultId ],
            fsharpResizeArrayNew (),
            HL.Let(
                [ iId ],
                intLit 0L,
                HL.Seq(
                    HL.rawBoolWhileLoop
                        (HL.Op(ICmp(W64, Lt), [ i; count ]))
                        (HL.Seq(fsharpResizeArrayPush result (dwTaggedInt code), HL.Set(iId, HL.Op(IAdd W64, [ i; intLit 1L ])))),
                    call "fsharp_string_builder_to_string" [ result ]))))

/// `pad(text, width, mode)`: mode 0 pads on the left with spaces, 1 on the right with spaces,
/// 2 on the left with zeros AFTER a leading minus sign.
let private padFn () =
    generatedFn "pad" "text_pad_fn" StringValue [ "text", StringValue; "width", int64Shape; "mode", int64Shape ] (fun ps ->
        let text, width, mode = ps[0], ps[1], ps[2]
        let lenId, fillId = freshIdent "pad_len", freshIdent "pad_fill"
        let len, fill = HL.Var lenId, HL.Var fillId
        let repeat code = HL.PlainClosureCall(HL.Var(repeatCharFn ()), [ intLit code; fill ])
        let isNegative =
            rawAnd (HL.Op(ICmp(W64, Gt), [ len; intLit 0L ])) (rawSame (lowerStringCharCodeAtValue text (intLit 0L)) (intLit 45L))
        HL.Let(
            [ lenId ],
            fsharpStringLengthValue text,
            HL.IfRawBool(
                HL.Op(ICmp(W64, Ge), [ len; width ]),
                text,
                HL.Let(
                    [ fillId ],
                    HL.Op(ISub W64, [ width; len ]),
                    HL.IfRawBool(
                        rawSame mode (intLit 1L),
                        strConcat text (repeat 32L),
                        HL.IfRawBool(
                            rawSame mode (intLit 2L),
                            HL.IfRawBool(
                                isNegative,
                                strConcat (stringLit "-") (strConcat (repeat 48L) (strSub text (intLit 1L) len)),
                                strConcat (repeat 48L) text),
                            strConcat (repeat 32L) text))))))

/// `hex(bits, upper)`: the hexadecimal digits of an unsigned 64-bit pattern.
let private hexFn () =
    generatedFn "hex" "text_hex_fn" StringValue [ "bits", int64Shape; "upper", int64Shape ] (fun ps ->
        let bits, upper = ps[0], ps[1]
        let curId, resultId, digitId = freshIdent "hex_cur", freshIdent "hex_result", freshIdent "hex_digit"
        let cur, result, digit = HL.Var curId, HL.Var resultId, HL.Var digitId
        let letterBase = HL.IfRawBool(rawNonZero upper, intLit 55L, intLit 87L)
        let code =
            HL.IfRawBool(
                HL.Op(ICmp(W64, Lt), [ digit; intLit 10L ]),
                HL.Op(IAdd W64, [ digit; intLit 48L ]),
                HL.Op(IAdd W64, [ digit; letterBase ]))
        HL.IfRawBool(
            rawIsZero bits,
            stringLit "0",
            HL.Let(
                [ curId ],
                bits,
                HL.Let(
                    [ resultId ],
                    stringLit "",
                    HL.Seq(
                        HL.rawBoolWhileLoop
                            (rawNonZero cur)
                            (HL.Let(
                                [ digitId ],
                                HL.Op(IAnd W64, [ cur; intLit 15L ]),
                                HL.Seq(
                                    HL.Set(resultId, strConcat (strOfChar code) result),
                                    HL.Set(curId, HL.Op(IShrU W64, [ cur; intLit 4L ]))))),
                        result)))))

/// `fixed(bits, decimals)`: a double in fixed notation with `decimals` (0..15) digits after the
/// point, computed from its exact value: the integer part directly, the fraction as
/// floor(mantissa * 10^decimals / 2^k) in 128-bit arithmetic with the remainder deciding the
/// rounding (to nearest, a tie to even). Magnitudes of 2^63 and above are not formatted.
let private fixedFn () =
    generatedFn "fixed" "text_fixed_fn" StringValue [ "bits", int64Shape; "decimals", int64Shape ] (fun ps ->
        let bits, decimals = ps[0], ps[1]
        let v name = freshIdent ("fixed_" + name)
        let absId, intId, fracId, expId, mantId, kId = v "abs", v "int", v "frac", v "exp", v "mant", v "k"
        let powId, pId, loId, hiId, midId, nId, remHiId, remLoId = v "pow", v "p", v "lo", v "hi", v "mid", v "n", v "rem_hi", v "rem_lo"
        let halfHiId, halfLoId, textId, digitsId = v "half_hi", v "half_lo", v "text", v "digits"
        let quotientId = v "quotient"
        let quotient = HL.Var quotientId
        let abs', int', frac, exp', mant, k = HL.Var absId, HL.Var intId, HL.Var fracId, HL.Var expId, HL.Var mantId, HL.Var kId
        let pow, p, lo, hi, mid, n = HL.Var powId, HL.Var pId, HL.Var loId, HL.Var hiId, HL.Var midId, HL.Var nId
        let remHi, remLo, halfHi, halfLo, text, digits = HL.Var remHiId, HL.Var remLoId, HL.Var halfHiId, HL.Var halfLoId, HL.Var textId, HL.Var digitsId
        let op o args = HL.Op(o, args)
        let shl a b = op (IShl W64) [ a; b ]
        let shr a b = op (IShrU W64) [ a; b ]
        let band a b = op (IAnd W64) [ a; b ]
        let add a b = op (IAdd W64) [ a; b ]
        let sub a b = op (ISub W64) [ a; b ]
        let mul a b = op (IMul W64) [ a; b ]
        let ltU a b = op (ICmpU(W64, Lt)) [ a; b ]
        let lt a b = op (ICmp(W64, Lt)) [ a; b ]
        let low32 a = band a (intLit 0xFFFFFFFFL)
        let negative = rawNonZero (shr bits (intLit 63L))
        let signed (body: HL.Expr) = HL.IfRawBool(negative, strConcat (stringLit "-") body, body)
        let floatOf (x: HL.Expr) = Ops.op(Ops.FSharpIntToFloat64(W64, false), [ x ])
        // 10^decimals, by repeated multiplication (decimals <= 15, so it stays below 2^50).
        let powLoop =
            HL.Seq(
                HL.rawBoolWhileLoop (lt p decimals) (HL.Seq(HL.Set(powId, mul pow (intLit 10L)), HL.Set(pId, add p (intLit 1L)))),
                intLit 0L)
        // (hi:lo) = mant * pow, from 32-bit halves. mant < 2^53 and pow < 2^50.
        let mantHi, mantLo, powHi, powLo = shr mant (intLit 32L), low32 mant, shr pow (intLit 32L), low32 pow
        // (hi:lo) >> k for 0 < k < 128, and the remainder (hi:lo) mod 2^k as (remHi:remLo).
        let shifted =
            HL.IfRawBool(
                lt k (intLit 64L),
                op (IOr W64) [ shr lo k; shl hi (sub (intLit 64L) k) ],
                shr hi (sub k (intLit 64L)))
        let maskBelow bitsCount = sub (shl (intLit 1L) bitsCount) (intLit 1L)
        let remainderHi =
            HL.IfRawBool(lt k (intLit 64L), intLit 0L, HL.IfRawBool(rawSame k (intLit 64L), intLit 0L, band hi (maskBelow (sub k (intLit 64L)))))
        let remainderLo = HL.IfRawBool(lt k (intLit 64L), band lo (maskBelow k), lo)
        // half = 2^(k-1) as (halfHi:halfLo).
        let halfHiExpr = HL.IfRawBool(lt k (intLit 65L), intLit 0L, shl (intLit 1L) (sub k (intLit 65L)))
        let halfLoExpr = HL.IfRawBool(lt k (intLit 65L), shl (intLit 1L) (sub k (intLit 1L)), intLit 0L)
        // Round to nearest; an exact tie goes to the EVEN digit (what .NET's "F" format does:
        // 0.25 is "0.2" at one decimal, 0.5 is "0" at none, 1.5 is "2"). 128-bit unsigned compare.
        let roundsUp (quotient: HL.Expr) =
            HL.IfRawBool(
                rawSame remHi halfHi,
                HL.IfRawBool(
                    rawSame remLo halfLo,
                    // The digit that would be rounded: the last decimal, or - with no decimals -
                    // the units digit of the integer part.
                    band (HL.IfRawBool(rawIsZero decimals, int', quotient)) (intLit 1L),
                    ltU halfLo remLo),
                ltU halfHi remHi)
        let bind (bindings: (Ident.Ident * HL.Expr) list) (body: HL.Expr) =
            List.foldBack (fun (id, value) acc -> HL.Let([ id ], value, acc)) bindings body
        // floor(mant * pow / 2^k), plus one if the remainder is half or more.
        let scaled =
            bind
                [ midId, add (mul mantHi powLo) (mul mantLo powHi)
                  loId, add (mul mantLo powLo) (shl mid (intLit 32L))
                  // The last term is the carry out of the low word.
                  hiId, add (add (mul mantHi powHi) (shr mid (intLit 32L))) (ltU lo (mul mantLo powLo))
                  remHiId, remainderHi
                  remLoId, remainderLo
                  halfHiId, halfHiExpr
                  halfLoId, halfLoExpr
                  quotientId, shifted ]
                (add quotient (roundsUp quotient))
        let significand = band frac (intLit 0xFFFFFFFFFFFFFL)
        let fractionDigits =
            // The fraction is frac = m * 2^-k with m the 53-bit significand: k = 1075 - exponent.
            HL.IfRawBool(
                rawIsZero frac,
                intLit 0L,
                bind
                    [ expId, band (shr frac (intLit 52L)) (intLit 0x7FFL)
                      mantId, HL.IfRawBool(rawIsZero exp', significand, op (IOr W64) [ significand; intLit 0x10000000000000L ])
                      kId, HL.IfRawBool(rawIsZero exp', intLit 1074L, sub (intLit 1075L) exp') ]
                    // The product is below 2^103: shifted right by 128 or more it is 0, and so
                    // is its rounding.
                    (HL.IfRawBool(lt (intLit 127L) k, intLit 0L, scaled)))
        let withDigits =
            // n = the rounded fraction digits as an integer; a carry out of them goes to the
            // integer part.
            HL.Let(
                [ nId ],
                fractionDigits,
                HL.Let(
                    [ textId ],
                    HL.IfRawBool(lt n pow, strOfInt int', strOfInt (add int' (intLit 1L))),
                    HL.IfRawBool(
                        rawIsZero decimals,
                        signed text,
                        HL.Let(
                            [ digitsId ],
                            strOfInt (HL.IfRawBool(lt n pow, n, intLit 0L)),
                            signed (
                                strConcat
                                    text
                                    (strConcat
                                        (stringLit ".")
                                        (HL.PlainClosureCall(HL.Var(padFn ()), [ digits; decimals; intLit 2L ]))))))))
        let finite =
            HL.Let(
                [ absId ],
                band bits (intLit 0x7FFFFFFFFFFFFFFFL),
                HL.IfRawBool(
                    // |v| >= 2^63: the integer part does not fit the integer formatter.
                    Ops.op(Ops.FSharpBoolUnary Ops.BoolNot, [ ltU abs' (rawFloat64BitsLit 9223372036854775808.0) ]),
                    throwExn NotSupportedChain (stringLit "fixed-point formatting of a float of magnitude 2^63 or more is not supported by this runtime"),
                    HL.Let(
                        [ intId ],
                        Ops.op(Ops.FSharpFloatToInt64, [ abs' ]),
                        HL.Let(
                            [ fracId ],
                            Ops.op(Ops.FSharpFloatBinary Ops.FloatSub, [ abs'; floatOf int' ]),
                            HL.Let([ powId ], intLit 1L, HL.Let([ pId ], intLit 0L, HL.Seq(powLoop, withDigits)))))))
        HL.IfRawBool(
            rawSame (band (shr bits (intLit 52L)) (intLit 0x7FFL)) (intLit 0x7FFL),
            HL.IfRawBool(
                rawNonZero (band bits (intLit 0xFFFFFFFFFFFFFL)),
                stringLit "NaN",
                HL.IfRawBool(negative, stringLit "-Infinity", stringLit "Infinity")),
            finite))

/// `general(bits)`: `%g` - six significant digits, trailing zeros dropped - for a magnitude that
/// prints without an exponent (zero, or 1e-5 <= |v| < 1e6 after rounding). Others throw.
let private generalFn () =
    generatedFn "general" "text_general_fn" StringValue [ "bits", int64Shape ] (fun ps ->
        let bits = ps[0]
        let absId, decimalsId, textId, endId = freshIdent "general_abs", freshIdent "general_decimals", freshIdent "general_text", freshIdent "general_end"
        let abs', decimals, text, stop = HL.Var absId, HL.Var decimalsId, HL.Var textId, HL.Var endId
        let below (limit: float) = HL.Op(ICmpU(W64, Lt), [ abs'; rawFloat64BitsLit limit ])
        // Decimals that leave six significant digits: 5 for [1, 10), 4 for [10, 100), ...,
        // and 6 + the leading zeros for a fraction.
        let decimalsFor =
            [ 1e-4, 10L; 1e-3, 9L; 1e-2, 8L; 1e-1, 7L; 1.0, 6L; 10.0, 5L; 100.0, 4L; 1000.0, 3L; 10000.0, 2L; 100000.0, 1L ]
            |> List.rev
            |> List.fold (fun acc (limit, d) -> HL.IfRawBool(below limit, intLit d, acc)) (intLit 0L)
        let charAt index = lowerStringCharCodeAtValue text index
        // Drop trailing zeros after the point, and the point itself if nothing is left after it.
        let trimmed =
            HL.Let(
                [ endId ],
                fsharpStringLengthValue text,
                HL.Seq(
                    HL.rawBoolWhileLoop
                        (rawSame (charAt (HL.Op(ISub W64, [ stop; intLit 1L ]))) (intLit 48L))
                        (HL.Set(endId, HL.Op(ISub W64, [ stop; intLit 1L ]))),
                    HL.Seq(
                        HL.IfRawBool(
                            rawSame (charAt (HL.Op(ISub W64, [ stop; intLit 1L ]))) (intLit 46L),
                            HL.Set(endId, HL.Op(ISub W64, [ stop; intLit 1L ])),
                            intLit 0L),
                        strSub text (intLit 0L) stop)))
        let unsupported' =
            throwExn NotSupportedChain (stringLit "%g of a float that needs an exponent is not supported by this runtime")
        HL.Let(
            [ absId ],
            HL.Op(IAnd W64, [ bits; intLit 0x7FFFFFFFFFFFFFFFL ]),
            HL.IfRawBool(
                rawIsZero abs',
                HL.IfRawBool(rawNonZero (HL.Op(IShrU W64, [ bits; intLit 63L ])), stringLit "-0", stringLit "0"),
                HL.IfRawBool(
                    rawSame (HL.Op(IAnd W64, [ HL.Op(IShrU W64, [ bits; intLit 52L ]); intLit 0x7FFL ])) (intLit 0x7FFL),
                    HL.PlainClosureCall(HL.Var(fixedFn ()), [ bits; intLit 0L ]),
                    HL.IfRawBool(
                        // Below 1e-5 (0.0000099999995 already rounds up to it) or at / above
                        // 999999.5 (which rounds to 1e+06): exponent notation.
                        HL.Op(IOr W64, [ below 0.0000099999995; Ops.op(Ops.FSharpBoolUnary Ops.BoolNot, [ below 999999.5 ]) ]),
                        unsupported',
                        HL.Let(
                            [ decimalsId ],
                            decimalsFor,
                            HL.Let(
                                [ textId ],
                                HL.PlainClosureCall(HL.Var(fixedFn ()), [ bits; decimals ]),
                                HL.IfRawBool(rawIsZero decimals, text, trimmed))))))))

/// One conversion applied to its argument: `Some text`, or `None` if it is not formatted.
let private formatConversion (flags: string) (width: int option) (precision: int option) (spec: char) (arg: LoweredExpr) : HL.Expr option =
    let zeroPad = flags.Contains '0'
    let leftJustify = flags.Contains '-'
    if flags |> Seq.exists (fun c -> c <> '0' && c <> '-') then None else
    let padded (isNumber: bool) (text: HL.Expr) =
        match width with
        | None -> text
        | Some w ->
            let mode = if leftJustify then 1L elif zeroPad && isNumber then 2L else 0L
            HL.PlainClosureCall(HL.Var(padFn ()), [ text; intLit (int64 w); intLit mode ])
    let floatBits () =
        match arg.Shape with
        | RawFloat64Value | FloatValue -> Some(rawFloat64BitsExprForShape arg.Shape arg.Expr)
        | _ -> None
    let boolText () = HL.IfRawBool(rawNonZero arg.Expr, stringLit "true", stringLit "false")
    match spec, arg.Shape with
    | ('d' | 'i' | 'u'), IntValue _ when precision.IsNone -> tryFSharpStringOfValue arg |> Option.map (padded true)
    | ('x' | 'X'), IntValue(w, _) when precision.IsNone ->
        let bits =
            match w with
            | W8 -> HL.Op(IAnd W64, [ arg.Expr; intLit 0xFFL ])
            | W16 -> HL.Op(IAnd W64, [ arg.Expr; intLit 0xFFFFL ])
            | W32 -> zeroExtend32 arg.Expr
            | W64 -> arg.Expr
        Some(padded true (HL.PlainClosureCall(HL.Var(hexFn ()), [ bits; intLit (if spec = 'X' then 1L else 0L) ])))
    | 's', StringValue when precision.IsNone -> Some(padded false arg.Expr)
    | 'c', CharValue when precision.IsNone -> Some(padded false (strOfChar arg.Expr))
    // bool has no shape of its own (it is a 32-bit int); `%b` only type-checks on a bool.
    | 'b', IntValue _ when precision.IsNone -> Some(padded false (boolText ()))
    | ('f' | 'F'), _ ->
        match floatBits (), defaultArg precision 6 with
        | Some bits, decimals when decimals <= 15 ->
            Some(padded true (HL.PlainClosureCall(HL.Var(fixedFn ()), [ bits; intLit (int64 decimals) ])))
        | _ -> None
    | 'g', _ when precision.IsNone ->
        floatBits () |> Option.map (fun bits -> padded true (HL.PlainClosureCall(HL.Var(generalFn ()), [ bits ])))
    | ('A' | 'O'), IntValue _ when precision.IsNone && width.IsNone -> tryFSharpStringOfValue arg
    | 'A', StringValue when precision.IsNone && width.IsNone ->
        Some(strConcat (stringLit "\"") (strConcat arg.Expr (stringLit "\"")))
    | 'O', StringValue when precision.IsNone && width.IsNone -> Some arg.Expr
    | 'A', CharValue when precision.IsNone && width.IsNone ->
        Some(strConcat (stringLit "'") (strConcat (strOfChar arg.Expr) (stringLit "'")))
    | 'O', CharValue when precision.IsNone && width.IsNone -> Some(strOfChar arg.Expr)
    | _ -> None

/// The text of `format` applied to `args` (each bound once, in order). `strict` makes an
/// unformattable conversion a `None`; otherwise it is left in the text as written.
let private formatPrintf (strict: bool) (format: string) (args: LoweredExpr list) : HL.Expr option =
    match parsePrintfFormat format with
    | None -> None
    | Some pieces ->
        let conversions = pieces |> List.sumBy (function PrintfConversion _ -> 1 | PrintfText _ -> 0)
        if conversions <> args.Length then None
        else
            let bound = args |> List.map (fun arg -> freshIdent "printf_arg", arg)
            let mutable remaining = bound
            let mutable failed = false
            let parts =
                pieces
                |> List.map (fun piece ->
                    match piece with
                    | PrintfText text -> stringLit text
                    | PrintfConversion(flags, width, precision, spec) ->
                        let id, arg = remaining.Head
                        remaining <- remaining.Tail
                        match formatConversion flags width precision spec { arg with Expr = HL.Var id } with
                        | Some text -> text
                        | None ->
                            failed <- true
                            stringLit (sprintf "%%%s%c" flags spec))
            if failed && strict then None
            else
                let text =
                    match parts with
                    | [] -> stringLit ""
                    | first :: rest -> rest |> List.fold strConcat first
                Some(List.foldBack (fun (id, (arg: LoweredExpr)) acc -> HL.Let([ id ], arg.Expr, acc)) bound text)

// ---------------------------------------------------------------------------
// Lowering
// ---------------------------------------------------------------------------

let rec stripDebugPoints (e: FSharpExpr) =
    match e with
    | DebugPoint(_, inner) -> stripDebugPoints inner
    | _ -> e

/// Strip everything that does NOT change the value representation. A Coerce belongs here: it is
/// a no-op at this level (`lower` drops it), so the SHAPE of a coerced expression is the shape of
/// what is underneath. Reading the shape off the Coerce instead would claim, for `set [...]`,
/// that a seq (resize array) was emitted where a cons list actually was.
let rec stripWrappers (e: FSharpExpr) =
    match e with
    | DebugPoint(_, inner) -> stripWrappers inner
    | Coerce(_, inner) -> stripWrappers inner
    | TypeLambda(_, inner) -> stripWrappers inner
    | _ -> e

/// FCS eta-expands function values, also inserting projections for tupled arguments.
/// Accept only a direct reference: no partial application, captures or argument rewriting.
let private callbackTarget (arg: FSharpExpr) =
    let rec peel revParams expr =
        match stripWrappers expr with
        | Value fn when List.isEmpty revParams -> Some fn
        | Lambda(p, body) ->
            let ty = p.FullType.StripAbbreviations()
            if not ty.IsTupleType then peel (p :: revParams) body else
            let rec unpack i revParams expr =
                if i = ty.GenericArguments.Count then peel revParams expr else
                match stripWrappers expr with
                | Let((v, TupleGet(_, j, Value tuple), _), rest) when i = j && tuple = p ->
                    unpack (i + 1) (v :: revParams) rest
                | _ -> None
            unpack 0 revParams body
        | Call(None, fn, _, _, args) when not revParams.IsEmpty && args.Length = revParams.Length ->
            if List.forall2 (fun p a -> match stripWrappers a with Value v -> p = v | _ -> false) (List.rev revParams) args then
                Some fn
            else None
        | _ -> None
    peel [] arg

/// A type-only application - `Application(f, typeArgs, [])` with NO value arguments - is how FCS
/// represents INSTANTIATING a generic value: a polymorphic `let rec loop` that refers to itself
/// as `loop<'a>` produces `Application(Value loop, [ 'a ], [])`. It changes nothing at this
/// untyped IR level, so peel it and use the callee underneath.
///
/// Why this matters: it only appears when the function is generic. `let rec loop remaining acc =
/// match remaining with [] -> acc | _ :: rest -> loop rest (acc + 1L)` leaves the element type
/// UNCONSTRAINED (the head is dead), so `loop` generalises to `'a list -> ...` and the recursive
/// reference is wrapped in this type application. If left in place it lowers to an under-applied
/// `fsharp_call(loop)()`, and the enclosing application then wraps `fsharp_call(_)(rest, acc+1)`
/// AROUND that under-applied value - a malformed double-call that, for a self-recursive function,
/// never terminates (stack overflow, input-independent). The monomorphic sibling (`h :: rest`,
/// head used) carries no type application and lowers to a clean single call.
let rec stripTypeInstantiation (e: FSharpExpr) =
    match stripDebugPoints e with
    | Application(inner, _, []) -> stripTypeInstantiation inner
    | other -> other

/// JS_FSHARP_TYPED_COLLECT_GAPS=1: a DIAGNOSTIC mode. Instead of stopping at the first construct
/// this front-end does not lower, every one reachable from the entry is recorded (a placeholder
/// stands in for it) and `buildEntryMain` then reports the whole list and fails. Nothing is ever
/// compiled or run from a tree that contains a placeholder.
let private collectGaps = Environment.GetEnvironmentVariable "JS_FSHARP_TYPED_COLLECT_GAPS" = "1"
let private gaps = ResizeArray<string>()

/// `try body with exn -> handler` as a VALUE.
///
/// The HL.Try node itself is used as a STATEMENT and the result is carried by a variable that
/// both arms assign - the completion-variable form the JS front-end uses. Using the node as the
/// value looked right and passed every small test, but a 64-bit result came out with only its
/// low 32 bits (`recursive-depth-score-pack` returned 3648266144 instead of 361500361501188000
/// when the harness wrapped an entry in a bare HL.Try).
let private tryValue (resultShape: ValueShape) (body: HL.Expr) (exnId: Ident.Ident) (handler: HL.Expr) : HL.Expr =
    let resultId = freshOfShape "try_result" resultShape
    HL.Let(
        [ resultId ],
        HL.Lit(HL.LInt 0L),
        HL.Seq(
            HL.Try(
                HL.Seq(HL.Set(resultId, body), HL.Lit(HL.LInt 0L)),
                [ 0, [ exnId ], HL.Seq(HL.Set(resultId, handler), HL.Lit(HL.LInt 0L)) ],
                None),
            HL.Var resultId))

/// `&x` used only to READ through it: FCS takes the address of a struct value before projecting
/// a tuple element / field out of it or calling a member on it (`let struct (a, b) = f ()`).
/// Every value here is already a word or a reference, so reading through the address is reading
/// the value. An address passed as an ARGUMENT (an out-parameter) is a different thing and is
/// not peeled - see `tryLowerByrefOutParamCall`.
let rec private peelAddress (e: FSharpExpr) =
    match stripDebugPoints e with
    | AddressOf inner -> peelAddress inner
    | _ -> e

let private unsupported (what: string) (e: FSharpExpr) : HL.Expr =
    let r = e.Range
    let message = sprintf "typed-lower: unsupported %s at %s(%d,%d)" what r.FileName r.StartLine r.StartColumn
    if collectGaps then
        gaps.Add message
        HL.Lit(HL.LInt 0L)
    else
        failwith message

/// The NumberStyles of a Double.Parse / TryParse call from the arguments after the text: the
/// first one of type NumberStyles (raw, as every enum value is), else the default
/// Float ||| AllowThousands. A format provider is not read: number text is culture-invariant here.
let private floatParseStylesOf (rest: LoweredExpr list) : HL.Expr =
    rest
    |> List.tryPick (fun a ->
        match a.Shape with
        | EnumValue "System.Globalization.NumberStyles" -> Some a.Expr
        | _ -> None)
    |> Option.defaultValue (intLit floatParseDefaultStyles)

/// The full name of a type's definition after abbreviations ("System.Int32" for `int`), with
/// "[]" after the element type's for an array; "" for a type variable.
let private typeDefinitionName (ty: FSharpType) : string =
    let mutable t = ty.StripAbbreviations()
    let mutable depth = 0
    let mutable scanning = true
    let mutable name = ""
    while scanning do
        if t.IsGenericParameter || not t.HasTypeDefinition then scanning <- false
        elif t.TypeDefinition.IsArrayType then
            depth <- depth + 1
            let args = t.GenericArguments
            if args.Count = 1 then t <- args[0].StripAbbreviations() else scanning <- false
        else
            let n = (try t.TypeDefinition.FullName with _ -> "")
            name <- measureAnnotatedPrimitive n |> Option.defaultValue n
            scanning <- false
    if depth = 0 then name else name + String.replicate depth "[]"

/// The parameter types of a resolved method or function, flattened over its groups.
let private parameterTypeNames (mfv: FSharpMemberOrFunctionOrValue) : string list =
    try
        mfv.CurriedParameterGroups
        |> Seq.collect id
        |> Seq.map (fun p -> typeDefinitionName p.Type)
        |> List.ofSeq
    with _ -> []

let private isNumberStylesExpr (e: FSharpExpr) =
    typeDefinitionName e.Type = "System.Globalization.NumberStyles"

let private integerParseRadix (styles: LoweredExpr list) =
    let hex = int64 System.Globalization.NumberStyles.AllowHexSpecifier
    match styles with
    | [] -> None
    | [{ Expr = HL.Lit(HL.LInt n) }] ->
        if n &&& hex = 0L then None else Some(intLit 16L)
    | style :: _ ->
        let bits = HL.Op(IAnd W64, [style.Expr; intLit hex])
        Some(HL.IfRawBool(HL.Op(ICmp(W64, Ne), [bits; intLit 0L]), intLit 16L, intLit 10L))

// Both tuple and byref TryParse consume the same input and style once, in order.
let private lowerNumericTryParse text styles shape finish =
    match shape with
    | FloatValue | RawFloat64Value ->
        lowerFloatTryParseValue text (floatParseStylesOf styles) shape finish
    | _ ->
        let sourceId = freshIdent "try_parse_source"
        let source = HL.Var sourceId
        let parse radix =
            let parsedId, okId = freshIdent "try_parse_value", freshIdent "try_parse_ok"
            let parsed, ok = HL.Var parsedId, HL.Var okId
            let valid = fsharpIntegerParseOkRawExpr shape source radix
            let success, failure = tryParsePayloadExprs false shape parsed
            HL.Let([parsedId], fsharpIntegerParseRawExpr source radix,
                HL.Let([okId], tryParseOkRawExpr (Some valid) false shape parsed,
                    finish ok (HL.IfRawBool(ok, success, failure))))
        let body =
            match integerParseRadix styles with
            | Some (HL.Lit _) as radix -> parse radix
            | Some expr ->
                let id = freshIdent "try_parse_radix"
                HL.Let([id], expr, parse (Some(HL.Var id)))
            | None -> parse None
        HL.Let([sourceId], text, body)

let private isUnitType (ty: FSharpType) =
    let ty = ty.StripAbbreviations()
    (not ty.IsGenericParameter)
    && ty.HasTypeDefinition
    && (try ty.TypeDefinition.FullName = "Microsoft.FSharp.Core.Unit" with _ -> false)

/// Is this expression the `unit` literal? (FCS hands it over as a null Const of type unit.)
let private isUnitExpr (e: FSharpExpr) = isUnitType (stripDebugPoints e).Type

/// Is this entity System.Exception or derived from it? Asked of the checker's base-type chain.
let private isExceptionEntity (ent: FSharpEntity) =
    let chain = classChainOf ent
    if Environment.GetEnvironmentVariable "JS_FSHARP_TYPED_TRACE_EXN" = "1" then
        eprintfn "[typed-exn] %s chain=%A" (try ent.FullName with _ -> "?") chain
    List.contains "System.Exception" chain

let private isDisposableInterface (ty: FSharpType) =
    let ty = ty.StripAbbreviations()
    (not ty.IsGenericParameter)
    && ty.HasTypeDefinition
    && (try ty.TypeDefinition.FullName = "System.IDisposable" with _ -> false)

let private implementsDisposable (ty: FSharpType) =
    let ty = ty.StripAbbreviations()
    (not ty.IsGenericParameter)
    && ty.HasTypeDefinition
    && (isDisposableInterface ty
        || (try ty.AllInterfaces |> Seq.exists isDisposableInterface with _ -> false))

let private isRefCellType (ty: FSharpType) =
    let ty = ty.StripAbbreviations()
    (not ty.IsGenericParameter)
    && ty.HasTypeDefinition
    && (try ty.TypeDefinition.FullName = "Microsoft.FSharp.Core.FSharpRef`1" with _ -> false)

let private isByRefType (ty: FSharpType) =
    let ty = ty.StripAbbreviations()
    (not ty.IsGenericParameter)
    && ty.HasTypeDefinition
    && (try
            ty.TypeDefinition.IsByRef
            || (let n = ty.TypeDefinition.FullName
                n = "Microsoft.FSharp.Core.byref`1" || n = "Microsoft.FSharp.Core.byref`2"
                || n = "Microsoft.FSharp.Core.inref`1" || n = "Microsoft.FSharp.Core.outref`1")
        with _ -> false)

let private isExceptionType (ty: FSharpType) =
    let ty = ty.StripAbbreviations()
    (not ty.IsGenericParameter) && ty.HasTypeDefinition && isExceptionEntity ty.TypeDefinition

// ---------------------------------------------------------------------------
// Rbt.Unicode.Ucd: RUNTIME INTRINSICS, keyed by the resolved symbol.
//
// The Unicode property lookups are not compiled from `Ucd.fs`. That module reads its tables
// out of `TrieReader.data`, a byte[] holding the whole embedded ucd.dat - 815 KB, a copy the
// runtime does not need (it could not even hold one before arrays had 32-bit lengths). The runtime already has the same
// table pinned (it is what the JS engine's regex Unicode support reads) and a `fsharp_ucd_*`
// builtin for every public lookup, so a call to one of these functions is a call to that
// builtin. The legacy front-end did the same by NAME ("Unicode.Ucd.x"), which silently stopped
// matching when the namespace became `Rbt.Unicode`.
// ---------------------------------------------------------------------------

let [<Literal>] private UnicodeUcdEntity = "Rbt.Unicode.Ucd"

let private unicodeUcdMembers =
    HashSet<string>(
        [ "generalCategory"; "bidiClass"; "canonicalCombiningClass"; "bidiPairedBracketType"; "bidiPairedBracket"
          "bidiMirroringGlyph"; "script"; "joiningType"; "joiningGroup"; "indicSyllabicCategory"
          "indicPositionalCategory"; "graphemeClusterBreak"; "wordBreak"; "sentenceBreak"; "lineBreak"
          "eastAsianWidth"; "verticalOrientation"; "isEmoji"; "isEmojiPresentation"; "isEmojiModifier"
          "isEmojiModifierBase"; "isEmojiComponent"; "isExtendedPictographic"; "nfcQuickCheck"; "nfdQuickCheck"
          "nfkcQuickCheck"; "nfkdQuickCheck"; "isAlphabetic"; "isWhiteSpace"; "isDefaultIgnorable"; "isGraphemeBase"
          "isGraphemeExtend"; "isBidiControl"; "isJoinControl"; "isIdStart"; "isIdContinue"; "isXidStart"
          "isXidContinue"; "isMath"; "isUppercase"; "isLowercase"; "isNoncharacter"; "isVariationSelector"
          "canonicalDecomposition"; "compatibilityDecomposition"; "canonicalCompose"; "simpleUppercase"
          "simpleLowercase"; "simpleTitlecase" ])

/// The `fsharp_ucd_*` builtin behind a `Rbt.Unicode.Ucd` function, if it is one of the lookups.
let private tryUnicodeUcdBuiltin (mfv: FSharpMemberOrFunctionOrValue) : string option =
    try
        match mfv.DeclaringEntity with
        | Some ent when ent.FullName = UnicodeUcdEntity && unicodeUcdMembers.Contains mfv.CompiledName ->
            let snake =
                mfv.CompiledName
                |> Seq.collect (fun c -> if Char.IsUpper c then [ '_'; Char.ToLowerInvariant c ] else [ c ])
                |> Array.ofSeq
                |> String
            Some("fsharp_ucd_" + snake)
        | _ -> None
    with _ -> None

/// INTRINSIC STUBS. A function or member that carries an attribute named here, with one string
/// constructor argument (`[<CompilerIntrinsic("name")>]`), is not compiled: a call to it becomes
/// the builtin of that name, which an installed language pack must provide (its BuiltinFacts give
/// the semantic domain; usually an inline builtin). The stub's body is never lowered. Matched by
/// the attribute's simple compiled name, so the attribute class may live in any namespace.
let mutable intrinsicAttributeNames : Set<string> = Set.ofList [ "CompilerIntrinsicAttribute" ]

/// The builtin name of an intrinsic stub, if `mfv` is one.
let tryIntrinsicBuiltin (mfv: FSharpMemberOrFunctionOrValue) : string option =
    try
        mfv.Attributes
        |> Seq.tryPick (fun a ->
            let name = try a.AttributeType.CompiledName with _ -> ""
            if intrinsicAttributeNames.Contains name then
                match List.ofSeq a.ConstructorArguments with
                | [ (_, (:? string as builtin)) ] when builtin <> "" -> Some builtin
                | _ -> None
            else None)
    with _ -> None

[<Literal>]
let private Win64IntrinsicPrefix = "win64:"

/// Reserved symbols `__rbt_win64_<arity>_<C symbol>`: bridges from the internal calling convention to
/// linked Win64 C functions, which a shared library defines (Js.Native.SharedObject.emitWin64Calls).
[<Literal>]
let private Win64CallPrefix = "__rbt_win64_"

/// The arity and C symbol of a Win64 bridge symbol.
let tryWin64Call (symbol: string) : (int * string) option =
    if not (symbol.StartsWith(Win64CallPrefix, StringComparison.Ordinal)) then None
    else
        let arityEnd = symbol.IndexOf('_', Win64CallPrefix.Length)
        Some(int (symbol.Substring(Win64CallPrefix.Length, arityEnd - Win64CallPrefix.Length)), symbol.Substring(arityEnd + 1))

/// The bridge symbol a stub `[<CompilerIntrinsic("win64:<C symbol>")>]` calls. The C function takes
/// integers (or unit) and returns int64 or unit.
let private win64CallSymbol (mfv: FSharpMemberOrFunctionOrValue) (intrinsic: string) : string =
    let invalid reason = failwithf "typed-lower: intrinsic '%s' ('%s'): %s" mfv.DisplayName intrinsic reason
    let target = intrinsic.Substring Win64IntrinsicPrefix.Length
    if not (isNativeSymbol target) then
        invalid "expected a C identifier after 'win64:' (the __rbt_ prefix is reserved)"
    if mfv.IsInstanceMember || mfv.GenericParameters.Count <> 0 || mfv.CurriedParameterGroups.Count = 0 then
        invalid "expected a non-generic module function or static method"
    let types = mfv.CurriedParameterGroups |> Seq.collect id |> Seq.map (fun p -> p.Type) |> List.ofSeq
    let types = match types with [ ty ] when isUnitType ty -> [] | _ -> types
    for ty in types do
        if (intShapeOf (typeDefinitionName ty)).IsNone then
            invalid (sprintf "unsupported parameter type '%s' (expected an integer)" (typeKey ty))
    let result = mfv.ReturnParameter.Type
    if not (isUnitType result) && typeDefinitionName result <> "System.Int64" then
        invalid (sprintf "unsupported result type '%s' (expected int64 or unit)" (typeKey result))
    Win64CallPrefix + string types.Length + "_" + target

/// The overlay constructor (`structAt<'T> addr`): an intrinsic stub named in
/// `RawOverlay.constructorIntrinsics`. Lowered by the front end itself (to its address), so it
/// needs no language pack.
let private isOverlayConstructor (mfv: FSharpMemberOrFunctionOrValue) =
    match tryIntrinsicBuiltin mfv with
    | Some name -> RawOverlay.constructorIntrinsics.Contains name
    | None -> false

/// `overlaySizeOf<'T> ()`: an intrinsic stub named in `RawOverlay.sizeIntrinsics`. Lowered by the
/// front end itself to the constant size of the overlay record 'T (under the current
/// specialization's instantiation), so it needs no language pack.
let private isOverlaySizeOf (mfv: FSharpMemberOrFunctionOrValue) =
    match tryIntrinsicBuiltin mfv with
    | Some name -> RawOverlay.sizeIntrinsics.Contains name
    | None -> false

let private isFailWithFormat (mfv: FSharpMemberOrFunctionOrValue) =
    try
        mfv.CompiledName = "PrintFormatToStringThenFail"
        && (match mfv.DeclaringEntity with
            | Some ent -> ent.FullName = "Microsoft.FSharp.Core.ExtraTopLevelOperators"
            | None -> false)
    with _ -> false

let private isSprintf (mfv: FSharpMemberOrFunctionOrValue) =
    try
        mfv.CompiledName = "PrintFormatToString"
        && (match mfv.DeclaringEntity with
            | Some ent -> ent.FullName = "Microsoft.FSharp.Core.ExtraTopLevelOperators"
            | None -> false)
    with _ -> false

/// Left-to-right preorder, stopping before the first matching node's children.
let private tryPickExpr (normalize: FSharpExpr -> FSharpExpr) choose (root: FSharpExpr) =
    let work = Stack<FSharpExpr>()
    work.Push root
    let mutable found = None
    while found.IsNone && work.Count <> 0 do
        let node = normalize (work.Pop())
        found <- choose node
        if found.IsNone then
            for child in List.rev node.ImmediateSubExpressions do work.Push child
    found

/// The literal text of a printf-style format argument (`NewObject(PrintfFormat, [Const text])`).
let private formatLiteralOf (e: FSharpExpr) =
    tryPickExpr id (function Const((:? string as text), _) -> Some text | _ -> None) e

/// The head of a printf-family application: `(function, format argument)`.
///
/// FCS hands `sprintf fmt a b` over in one of two shapes: the call applied directly,
///     Application(Call(sprintf, [fmt]), [a; b])
/// or - the usual one - eta-expanded through a binding of the partially applied function,
///     Application(Let(clo = Call(sprintf, [fmt]), fun x y -> clo x y), [a; b])
/// Both mean "sprintf fmt, applied to these arguments".
let private (|PrintfHead|_|) (f: FSharpExpr) : (FSharpMemberOrFunctionOrValue * FSharpExpr) option =
    let isPrintfFamily (mfv: FSharpMemberOrFunctionOrValue) =
        try
            (match mfv.DeclaringEntity with
             | Some ent -> ent.FullName = "Microsoft.FSharp.Core.ExtraTopLevelOperators"
             | None -> false)
            && mfv.CompiledName.StartsWith "PrintFormat"
        with _ -> false
    // With several arguments the eta-expansion applies them one at a time:
    //     fun a -> let clo2 = clo1 a in fun b -> clo2 b
    let rec appliesClosure (clo: FSharpMemberOrFunctionOrValue) (body: FSharpExpr) =
        match stripWrappers body with
        | Lambda(_, inner) -> appliesClosure clo inner
        | Application(Value v, _, _) -> v.Equals clo
        | Let((next, bind, _), inner) ->
            match stripWrappers bind with
            | Application(Value v, _, _) when v.Equals clo -> appliesClosure next inner
            | _ -> false
        | _ -> false
    match stripWrappers f with
    | Call(None, mfv, _, _, [ format ]) when isPrintfFamily mfv -> Some(mfv, format)
    | Let((clo, bind, _), body) ->
        match stripWrappers bind with
        | Call(None, mfv, _, _, [ format ]) when isPrintfFamily mfv && appliesClosure clo body -> Some(mfv, format)
        | _ -> None
    | _ -> None

let private isPrintLine (mfv: FSharpMemberOrFunctionOrValue) =
    try
        (mfv.CompiledName = "PrintFormatLine" || mfv.CompiledName = "PrintFormat"
         || mfv.CompiledName = "PrintFormatLineToError" || mfv.CompiledName = "PrintFormatToError")
        && (match mfv.DeclaringEntity with
            | Some ent -> ent.FullName = "Microsoft.FSharp.Core.ExtraTopLevelOperators"
            | None -> false)
    with _ -> false

/// `failwithf` whose format and arguments could not be lined up (see PRINTF): the exception is
/// still thrown, with the format text as its message.
let private throwFormatted (format: FSharpExpr) : HL.Expr =
    throwExn PlainExceptionChain (stringLit (formatLiteralOf format |> Option.defaultValue "failwithf"))

/// Is this symbol a property GETTER? Asked of the checker, never of the name.
let private isPropertyGetter (mfv: FSharpMemberOrFunctionOrValue) =
    try mfv.IsPropertyGetterMethod
    with _ -> false

// --- HL emission helpers, matching the legacy front-end's conventions exactly -------------
// (Program.fs: intLit :1034, stringLit :1043, fsharpBoolIf/fsharpBoolWhile :1037-1041)

/// bool and unit are 32-bit ints in this lattice; unit lowers to 0 (Program.fs:4060).
/// intLit / stringLit / the aggregate ctors / the GC-root-mask derivation all come from the
/// SHARED LayoutEmit module, so the two front-ends cannot drift apart on them.
let private unitLit = HL.Lit(HL.LInt 0L)
let private fsharpBoolIf cond thn els = HL.IfRawBool(cond, thn, els)
let private fsharpBoolWhile cond body =
    HL.Loop(fsharpBoolIf cond (HL.Seq(body, HL.Continue 0)) (HL.Break(0, [])))

let private widthOf shape =
    match shape with
    | IntValue(w, _) -> w
    | _ -> W32

let private isUnsignedShape shape =
    match shape with
    | IntValue(_, Unsigned) -> true
    | _ -> false

/// Arithmetic / comparison on the scalar types, keyed by the CHECKER-RESOLVED symbol
/// (entity + compiled name) rather than by a bare identifier name. Even in T3 a minimal
/// primitive table is unavoidable: `i + 1` arrives as a Call to
/// Microsoft.FSharp.Core.Operators.op_Addition, which has no corpus body to call.
let private intBinaryOps =
    dict [ "op_Addition", Ops.IntAdd
           "op_Subtraction", Ops.IntSub
           "op_Multiply", Ops.IntMul
           "op_Division", Ops.IntDiv
           "op_Modulus", Ops.IntRem
           "op_BitwiseAnd", Ops.IntAnd
           "op_BitwiseOr", Ops.IntOr
           "op_ExclusiveOr", Ops.IntXor
           "op_LeftShift", Ops.IntShl
           "op_RightShift", Ops.IntShr ]

/// The SHARED numeric emitters take (raw int op, float op CODE). This is the general path:
/// boxed floats, raw floats, mixed int/float - numericBinary sorts it out, once, for both
/// front-ends. The bitwise and shift operators have no float form and stay integer-only.
let private numericBinaryOps: IDictionary<string, Js.IR.Types.Op * int64> =
    dict [ "op_Addition", (IAdd W64, 0L)
           "op_Subtraction", (ISub W64, 1L)
           "op_Multiply", (IMul W64, 2L)
           "op_Division", (IDiv W64, 3L)
           "op_Modulus", (IRem W64, 4L) ]

let private compareOps =
    dict [ "op_LessThan", Lt
           "op_LessThanOrEqual", Le
           "op_GreaterThan", Gt
           "op_GreaterThanOrEqual", Ge
           "op_Equality", Eq
           "op_Inequality", Ne ]

/// Scalar conversions, again keyed by the FSharp.Core symbol. `float`/`int64`/... have no
/// corpus body, so they belong with the primitives rather than with the T4 intrinsic table.
/// The float target is resolved lazily because it depends on the raw-float flag.
let private scalarConversions: IDictionary<string, unit -> ValueShape> =
    dict [ "ToSByte", (fun () -> IntValue(W8, Signed))
           "ToByte", (fun () -> IntValue(W8, Unsigned))
           "ToInt16", (fun () -> IntValue(W16, Signed))
           "ToUInt16", (fun () -> IntValue(W16, Unsigned))
           "ToInt", (fun () -> IntValue(W32, Signed))
           "ToInt32", (fun () -> IntValue(W32, Signed))
           "ToUInt32", (fun () -> IntValue(W32, Unsigned))
           "ToInt64", (fun () -> IntValue(W64, Signed))
           "ToUInt64", (fun () -> IntValue(W64, Unsigned))
           "ToChar", (fun () -> CharValue)
           "ToDouble", (fun () -> floatShape ())
           "ToSingle", (fun () -> floatShape ()) ]

/// Convert a scalar between shapes. Ints are widened to W64 first and then narrowed into the
/// target's representation, so the source's sign decides the widening.
let private convertScalar (fromShape: ValueShape) (target: unit -> ValueShape) (expr: HL.Expr) : HL.Expr =
    let toShape = target ()
    match fromShape, toShape with
    | a, b when a = b -> expr
    | (IntValue _ | CharValue | EnumValue _), (IntValue _) ->
        convertIntegerRawToShape toShape (coerceIntExpr W64 expr fromShape)
    | (IntValue _ | CharValue | EnumValue _), CharValue ->
        convertIntegerRawToShape (IntValue(W16, Unsigned)) (coerceIntExpr W64 expr fromShape)
    | (IntValue _ | CharValue | EnumValue _), RawFloat64Value ->
        rawFloat64BitsExprForShape fromShape expr
    | (IntValue _ | CharValue | EnumValue _), FloatValue ->
        boxRawFloat64Bits (rawFloat64BitsExprForShape fromShape expr)
    | (FloatValue | RawFloat64Value), IntValue _ ->
        let bits = rawFloat64BitsExprForShape fromShape expr
        convertIntegerRawToShape toShape (Ops.op(Ops.FSharpFloatToInt64, [ bits ]))
    | (FloatValue | RawFloat64Value), RawFloat64Value -> rawFloat64BitsExprForShape fromShape expr
    | (FloatValue | RawFloat64Value), FloatValue -> boxRawFloat64Bits (rawFloat64BitsExprForShape fromShape expr)
    // `int s` / `int64 s` / `float s` of a string: parsing, culture-invariant, a malformed number
    // throws (FormatException), as F#'s ParseInt32 / Double.Parse do.
    | StringValue, IntValue _ -> lowerIntegerParseValue toShape expr None
    // `float s` is FSharp.Core's ParseDouble: every '_' dropped, then Double.Parse with
    // NumberStyles.Float in the invariant culture (no thousands separators).
    | StringValue, RawFloat64Value ->
        lowerFloatParseValue
            (call "fsharp_string_replace" [ expr; stringLit "_"; stringLit "" ])
            (intLit floatParseFloatStyles)
    | _ -> failwithf "typed-lower: unsupported scalar conversion %A -> %A" fromShape toShape

/// A member call whose compiled name is exactly `name`. Asked of the resolved symbol, never
/// guessed from a receiver.
let private isMemberNamed (name: string) (mfv: FSharpMemberOrFunctionOrValue) =
    try mfv.CompiledName = name with _ -> false

/// `for x in xs do body` is desugared by FCS - BEFORE we see it - into the enumerator protocol:
///
///     let enum = xs.GetEnumerator() in
///     try   while enum.MoveNext() do
///               let x = enum.get_Current() in body
///     finally enum.Dispose()
///
/// Recognise that exact shape and hand back (source, loopVar, body). This is not name-based
/// DISPATCH (the thing CLAUDE.md forbids the JS compiler): the shape is F#'s own foreach
/// desugaring, identified by the three members F# itself emits, and every representation
/// decision below is re-derived from the SOURCE's exact checker type - never from a name. The
/// finaliser is dropped exactly as the legacy `lowerForEach` drops it: a cons-walk / indexed
/// loop over a list, array or string has nothing to dispose.
let private (|ForEachIdiom|_|) (e: FSharpExpr) =
    match e with
    | Let((_, enumBind, _), body) ->
        match stripWrappers enumBind, stripDebugPoints body with
        | Call(Some source, getEnum, _, _, []), TryFinally(loop, _, _, _)
                when isMemberNamed "GetEnumerator" getEnum ->
            match stripDebugPoints loop with
            | WhileLoop(guard, whileBody, _) ->
                match stripDebugPoints guard, stripDebugPoints whileBody with
                | Call(Some _, moveNext, _, _, _), Let((loopVar, curBind, _), realBody)
                        when isMemberNamed "MoveNext" moveNext ->
                    match stripWrappers curBind with
                    | Call(Some _, current, _, _, _) when isMemberNamed "get_Current" current ->
                        Some(source, loopVar, realBody)
                    | _ -> None
                | _ -> None
            | _ -> None
        | _ -> None
    | _ -> None
/// The compiler-generated inputSequence binding of a foreach must not be observable in
/// the loop body before we substitute the original collection expression for it.
let private usesValue (v: FSharpMemberOrFunctionOrValue) (e: FSharpExpr) =
    tryPickExpr stripDebugPoints (function Value other | ValueSet(other, _) when other = v -> Some () | _ -> None) e
    |> Option.isSome


/// An integer operation at the width and sign of `shape`. The 8- and 16-bit types are computed
/// at 32 bits and narrowed afterwards: locals hold them canonical (sign- or zero-extended), and
/// `100y + 100y` has to wrap to -56y, which a wider add does not do by itself.
let rec private intBinaryForShape (shape: ValueShape) (op: Ops.FSharpIntBinaryOp) (left: HL.Expr) (right: HL.Expr) : HL.Expr =
    match op, shape with
    | (Ops.IntDiv | Ops.IntRem), IntValue(width, sign) -> intDivRemChecked width sign op left right
    | _ -> intBinaryRaw shape op left right

and private intBinaryRaw (shape: ValueShape) (op: Ops.FSharpIntBinaryOp) (left: HL.Expr) (right: HL.Expr) : HL.Expr =
    match shape with
    | IntValue((W8 | W16), sign) ->
        convertIntegerRawToShape shape (Ops.op(Ops.FSharpIntBinary(W32, (sign = Unsigned), op), [ left; right ]))
    | IntValue(width, sign) -> Ops.op(Ops.FSharpIntBinary(width, (sign = Unsigned), op), [ left; right ])
    | other -> failwithf "typed-lower: integer operation on a value of shape %A" other

// ---------------------------------------------------------------------------
// INTEGER DIVISION. .NET's `x / y` and `x % y` on integers throw DivideByZeroException when y = 0,
// and OverflowException for MIN / -1 and MIN % -1 at int32 and int64 (the 8- and 16-bit types
// are computed at 32 bits, where -128 / -1 fits). The machine-level IDiv/IRem keep the
// JS/wasm semantics (0 for a zero divisor, MIN / -1 wraps); this front end adds the tests, so
// the choice is per front end. A literal divisor other than 0 and -1 needs no test. Under the
// AOT kernel an exception nobody catches reaches the entry's uncaught-throw path.
// ---------------------------------------------------------------------------
and private intDivRemChecked (width: Width) (sign: IntSign) (op: Ops.FSharpIntBinaryOp) (left: HL.Expr) (right: HL.Expr) : HL.Expr =
    let shape = IntValue(width, sign)
    let raw l r = intBinaryRaw shape op l r
    let overflowPossible = sign = Signed && (width = W32 || width = W64)
    match right with
    | HL.Lit(HL.LInt d) when d <> 0L && (d <> -1L || not overflowPossible) -> raw left right
    | _ ->
        let leftId = freshIdent "div_left"
        let rightId = freshIdent "div_right"
        let l, r = HL.Var leftId, HL.Var rightId
        let cmpWidth = if width = W64 then W64 else W32
        let divByZero =
            throwExn "|System.DivideByZeroException|System.ArithmeticException|System.SystemException|System.Exception|"
                (stringLit "Attempted to divide by zero.")
        let overflow =
            throwExn "|System.OverflowException|System.ArithmeticException|System.SystemException|System.Exception|"
                (stringLit "Arithmetic operation resulted in an overflow.")
        let minValue = if width = W64 then Int64.MinValue else int64 Int32.MinValue
        let body =
            if overflowPossible then
                HL.IfRawBool(
                    HL.Op(ICmp(cmpWidth, Eq), [ r; intLit -1L ]),
                    HL.IfRawBool(HL.Op(ICmp(cmpWidth, Eq), [ l; intLit minValue ]), overflow, raw l r),
                    raw l r)
            else raw l r
        HL.Let([ leftId ], left,
            HL.Let([ rightId ], right,
                HL.IfRawBool(HL.Op(ICmp(cmpWidth, Eq), [ r; intLit 0L ]), divByZero, body)))

// ---------------------------------------------------------------------------
// Expression lowering
//
// T3 scope: the scalar / control-flow core, with every call routed through either the
// generic HL.PlainClosureCall path (corpus functions, resolved by SYMBOL) or the primitive table
// above. Aggregates (records, unions, lists) are deliberately NOT lowered here - see the
// note at the bottom of this file.
// ---------------------------------------------------------------------------

type private SortOrder =
    | Ascending
    | Descending
    | ByKey of Applier
    | WithComparer of Applier

type private PipelineKind =
    | PipelineOption
    | PipelineList

type private MatchedIntrinsic =
    { MatchedLambdas: (FSharpMemberOrFunctionOrValue * FSharpExpr) list
      Op: SymbolKeys.Intrinsic
      ObjOpt: FSharpExpr option
      Args: FSharpExpr list }

type private OptionPipelineStage =
    | OptionMapStage of fnExpr: FSharpExpr * stageLambdas: (FSharpMemberOrFunctionOrValue * FSharpExpr) list
    | OptionBindStage of fnExpr: FSharpExpr * stageLambdas: (FSharpMemberOrFunctionOrValue * FSharpExpr) list

type private OptionPipelineConsumer =
    | OptionDefaultValueConsumer of fallback: FSharpExpr
    | OptionDefaultWithConsumer of thunk: FSharpExpr
    | OptionIsSomeConsumer of wantSome: bool
    | OptionBindConsumer of fnExpr: FSharpExpr
    | OptionMapConsumer of fnExpr: FSharpExpr

type private ListPipelineStageKind =
    | ListMapStage of fnExpr: FSharpExpr * expectedElemShape: ValueShape
    | ListMapiStage of fnExpr: FSharpExpr * expectedElemShape: ValueShape
    | ListFilterStage of fnExpr: FSharpExpr
    | ListChooseStage of fnExpr: FSharpExpr

type private ListPipelineStage =
    { Kind: ListPipelineStageKind
      StageLambdas: (FSharpMemberOrFunctionOrValue * FSharpExpr) list }

type private ListPipelineConsumer =
    | ListTailConsConsumer
    | ListFoldConsumer of fnExpr: FSharpExpr * stateExpr: FSharpExpr
    | ListSumConsumer
    | ListSumByConsumer of fnExpr: FSharpExpr
    | ListExistsConsumer of fnExpr: FSharpExpr * wantExists: bool
    | ListIterConsumer of fnExpr: FSharpExpr
    | ListTryPickConsumer of fnExpr: FSharpExpr
    | ListTryFindConsumer of fnExpr: FSharpExpr
    | ListToArrayConsumer of resultShape: ValueShape

let private symbolOfMfv (mfv: FSharpMemberOrFunctionOrValue) =
    let entity =
        try match mfv.DeclaringEntity with Some ent -> ent.FullName | None -> ""
        with _ -> ""
    SymbolKeys.tryFind entity mfv.CompiledName

let rec private resolveIntrinsicHead lambdas (headExpr: FSharpExpr) (gathered: FSharpExpr list) (remainingPiped: FSharpExpr list) : MatchedIntrinsic option =
    match stripWrappers headExpr with
    | Application(h, _, appArgs) -> resolveIntrinsicHead lambdas h (appArgs @ gathered) remainingPiped
    | Call(objOpt, mfv, _, _, callArgs) ->
        match symbolOfMfv mfv with
        | Some op -> Some { MatchedLambdas = List.rev lambdas; Op = op; ObjOpt = objOpt; Args = callArgs @ gathered @ remainingPiped }
        | None -> None
    | Value mfv ->
        match symbolOfMfv mfv with
        | Some op -> Some { MatchedLambdas = List.rev lambdas; Op = op; ObjOpt = None; Args = gathered @ remainingPiped }
        | None -> None
    | _ -> None

let rec private resolveIntrinsicPipe lambdas (g: FSharpExpr) (remainingPiped: FSharpExpr list) : MatchedIntrinsic option =
    match stripWrappers g with
    | Let((v, bind, _), body) when (match stripWrappers bind with Lambda _ -> true | _ -> false) ->
        resolveIntrinsicPipe ((v, stripWrappers bind) :: lambdas) body remainingPiped
    | Lambda(p, lambdaBody) when remainingPiped.Length = 1 ->
        match resolveIntrinsicPipe lambdas lambdaBody [] with
        | Some m when not m.Args.IsEmpty ->
            let lastIdx = m.Args.Length - 1
            let prefixArgs = m.Args |> List.take lastIdx
            let lastArg = m.Args[lastIdx]
            let objUsesP = match m.ObjOpt with Some o -> usesValue p o | None -> false
            let prefixUsesP = prefixArgs |> List.exists (usesValue p)
            let lambdasUseP = m.MatchedLambdas |> List.exists (fun (_, b) -> usesValue p b)
            match stripWrappers lastArg with
            | Value v when v = p && not objUsesP && not prefixUsesP && not lambdasUseP ->
                Some { m with Args = prefixArgs @ [ remainingPiped.Head ] }
            | _ -> None
        | _ -> None
    | other -> resolveIntrinsicHead lambdas other [] remainingPiped

/// Recognize a direct or piped FSharp.Core intrinsic call without mutating lowering state.
let private tryMatchIntrinsicExpr (e: FSharpExpr) : MatchedIntrinsic option =
    match stripWrappers e with
    | Call(_, mfv, _, _, [ x; f ]) when symbolOfMfv mfv = Some SymbolKeys.OpPipeRight ->
        resolveIntrinsicPipe [] f [ x ]
    | Call(_, mfv, _, _, [ f; x ]) when symbolOfMfv mfv = Some SymbolKeys.OpPipeLeft ->
        resolveIntrinsicPipe [] f [ x ]
    | other -> resolveIntrinsicHead [] other [] []

let rec private peelOptionProducers (env: Env) (e: FSharpExpr) : OptionPipelineStage list * (FSharpMemberOrFunctionOrValue * FSharpExpr) list * FSharpExpr =
    match stripWrappers e with
    | Value v when env.PipelineDefs.ContainsKey v ->
        peelOptionProducers env env.PipelineDefs[v]
    | Let((v, bind, _), body) when not v.IsMutable && not (env.Cells.Contains v) ->
        match stripWrappers bind with
        | Lambda _ as lam ->
            let stages, lets, baseSrc = peelOptionProducers env body
            match stages with
            | OptionMapStage(f, ls) :: rest -> OptionMapStage(f, (v, lam) :: ls) :: rest, lets, baseSrc
            | OptionBindStage(f, ls) :: rest -> OptionBindStage(f, (v, lam) :: ls) :: rest, lets, baseSrc
            | [] -> [], (v, bind) :: lets, baseSrc
        | _ ->
            let stages, lets, baseSrc = peelOptionProducers env body
            if stages.IsEmpty then [], [], e
            else stages, (v, bind) :: lets, baseSrc
    | _ ->
        match tryMatchIntrinsicExpr e with
        | Some { MatchedLambdas = lambdas; Op = SymbolKeys.OptionOp FSharpOptionMap; ObjOpt = None; Args = [ f; src ] } ->
            let earlier, lets, baseSrc = peelOptionProducers env src
            earlier @ [ OptionMapStage(f, lambdas) ], lets, baseSrc
        | Some { MatchedLambdas = lambdas; Op = SymbolKeys.OptionOp FSharpOptionBind; ObjOpt = None; Args = [ f; src ] } ->
            let earlier, lets, baseSrc = peelOptionProducers env src
            earlier @ [ OptionBindStage(f, lambdas) ], lets, baseSrc
        | _ -> [], [], e

let rec private producerKindOf (e: FSharpExpr) : PipelineKind option =
    match stripWrappers e with
    | Let((v, _, _), body) when not v.IsMutable -> producerKindOf body
    | _ ->
        match tryMatchIntrinsicExpr e with
        | Some { Op = SymbolKeys.OptionOp(FSharpOptionMap | FSharpOptionBind); ObjOpt = None; Args = [ _; _ ] } ->
            Some PipelineOption
        | Some { Op = SymbolKeys.CollectionOp(SymbolKeys.ListModule, (FSharpCollectionMap | FSharpCollectionMapi | FSharpCollectionFilter | FSharpCollectionChoose)); ObjOpt = None; Args = [ _; _ ] } ->
            Some PipelineList
        | _ -> None

let rec private isPureForPipelineReordering (e: FSharpExpr) : bool =
    match stripWrappers e with
    | Const _ | Value _ | Lambda _ | DefaultValue _ -> true
    | NewTuple(_, args)
    | NewUnionCase(_, _, args)
    | NewRecord(_, args) -> args |> List.forall isPureForPipelineReordering
    | _ -> false

let private isDirectSourceValue (v: FSharpMemberOrFunctionOrValue) (src: FSharpExpr) : bool =
    match stripWrappers src with
    | Value s -> s = v
    | _ -> false

let rec private usesPipelineSourceOnly (kind: PipelineKind) (v: FSharpMemberOrFunctionOrValue) (expr: FSharpExpr) : bool =
    match stripWrappers expr with
    | Let((w, wBind, _), body) ->
        if w = v then false
        elif usesValue v wBind then
            not (usesValue v body)
            && producerKindOf wBind = Some kind
            && usesPipelineSourceOnly kind v wBind
        elif isPureForPipelineReordering wBind then
            usesPipelineSourceOnly kind v body
        else false
    | other ->
        match tryMatchIntrinsicExpr other with
        | Some m ->
            let objFree = match m.ObjOpt with Some o -> not (usesValue v o) | None -> true
            if not objFree then false
            else
                match kind, m.Op, m.Args with
                | PipelineOption, SymbolKeys.OptionOp(FSharpOptionMap | FSharpOptionBind | FSharpOptionDefaultWith), [ f; src ] ->
                    isDirectSourceValue v src && not (usesValue v f)
                | PipelineOption, SymbolKeys.OptionDefaultValue, [ d; src ] ->
                    isDirectSourceValue v src && not (usesValue v d)
                | PipelineOption, SymbolKeys.OptionOp(FSharpOptionIsSome | FSharpOptionIsNone), [ src ] ->
                    isDirectSourceValue v src
                | PipelineList, SymbolKeys.CollectionOp(SymbolKeys.ListModule, (FSharpCollectionMap | FSharpCollectionMapi | FSharpCollectionFilter | FSharpCollectionChoose | FSharpCollectionSumBy | FSharpCollectionExists | FSharpCollectionForall | FSharpCollectionIter | FSharpCollectionTryPick | FSharpCollectionTryFind)), [ f; src ] ->
                    isDirectSourceValue v src && not (usesValue v f)
                | PipelineList, SymbolKeys.CollectionOp(SymbolKeys.ListModule, FSharpCollectionFold), [ f; state; src ] ->
                    isDirectSourceValue v src && not (usesValue v f) && not (usesValue v state)
                | PipelineList, SymbolKeys.CollectionOp(SymbolKeys.ListModule, FSharpCollectionSum), [ src ]
                | PipelineList, SymbolKeys.CollectionToArray _, [ src ]
                | PipelineList, SymbolKeys.CollectionOfList SymbolKeys.ArrayModule, [ src ] ->
                    isDirectSourceValue v src
                | _ -> false
        | None -> false

/// Run a source composition in application order. Only the final component
/// receives the surrounding result shape. Requesting a typed leaf is staged, so
/// a higher-order intrinsic inside that leaf shares the same lowering driver.
let private composedApplier split leaf root : Applier =
    fun expected args -> lowering {
        match split root, args with
        | Some(first, second), [input] ->
            let pending = Stack<_>()
            pending.Push(struct (second, expected))
            pending.Push(struct (first, UnknownValue))
            let mutable value = input
            while pending.Count <> 0 do
                let struct (node, resultShape) = pending.Pop()
                match split node with
                | Some(a, b) ->
                    pending.Push(struct (b, resultShape))
                    pending.Push(struct (a, UnknownValue))
                | None ->
                    let! applied = leaf node resultShape [value]
                    value <- applied
            return value
        | _ -> return! leaf root expected args }

// FCS eta-expands `show i` into `fun generated -> show i generated`. Unlike
// a source lambda, the generated chain and its call share the application
// range. A mutable argument is read NOW, even when the closure runs later.
let private suppliedMutables (lambda: FSharpExpr) =
    let rec peel e =
        match stripDebugPoints e with
        | Lambda(p, body) when p.IsCompilerGenerated && body.Range = lambda.Range -> peel body
        | Call(_, _, _, _, args) | Application(_, _, args) ->
            args |> List.choose (fun arg ->
                match stripWrappers arg with
                | Value v when v.IsMutable -> Some(v, arg)
                | _ -> None)
        | _ -> []
    peel lambda

// FCS can split the type application from the value application, in
// particular for a recursive call to a generalized local.
let private (|LocalInstance|_|) (env: Env) (e: FSharpExpr) =
    if env.LocalGenerics.IsEmpty then None else
    let rec resolve f types =
        match stripWrappers f with
        | Application(inner, ts, []) when types = [] -> resolve inner ts
        | Value v ->
            env.LocalGenerics |> List.tryPick (fun (source, specialize) ->
                if source = v then Some(specialize (List.map (instantiate env) types)) else None)
        | _ -> None
    match e with
    | Application(f, ts, args) -> resolve f ts |> Option.map (fun instance -> instance, args)
    | Value _ -> resolve e [] |> Option.map (fun instance -> instance, [])
    | _ -> None

let private bindData (env: Env) v id =
    env.Vars[v] <- id
    env.SourceValues[id] <- v

// Only joins need a continuation. A large single-predecessor arm already
// occurs once in the CFG, and outlining it adds a call and lifted arguments.
// A nested decision has its own success indices; don't count those here.
let private countDecisionEdges (scope: DecisionTarget array) decision =
    let work = Stack<FSharpExpr>()
    work.Push decision
    while work.Count <> 0 do
        match stripDebugPoints (work.Pop()) with
        | DecisionTreeSuccess(index, _) ->
            match Array.tryItem index scope with
            | Some target -> target.Incoming <- target.Incoming + 1
            | None -> () // lower reports the malformed index
        | DecisionTree _ -> ()
        | IfThenElse(_, yes, no) -> work.Push yes; work.Push no
        | Let(_, body) -> work.Push body
        | other -> for child in other.ImmediateSubExpressions do work.Push child

// A guarded match may reach the same fallback from several failed tests. That
// fallback can itself be another such match. Bound the amount duplicated at
// each success, and give wide matches a smaller per-arm inlining budget.
// Count nested definitions too: duplicating the enclosing target would emit
// fresh copies of every helper in a shared fallback, defeating the size bound.
let private largeDecisionTarget (env: Env) incoming body =
    let budget = if env.Targets.Length >= 8 then 96 else 384
    let mutable remaining = max 16 (budget / (incoming - 1))
    let work = env.TargetWork
    work.Push body
    while remaining > 0 && work.Count > 0 do
        remaining <- remaining - 1
        HL.pushChildrenReverse work.Push (work.Pop())
    work.Clear()
    remaining = 0

let private outlineDecisionTarget (env: Env) (target: DecisionTarget) resultShape ids body =
    let used = HL.freeVars body
    let free = Set.difference used (Set.ofList ids)
    let writes = HL.modifiedVars body
    let hasReadOnlyUnboxedMutable =
        free |> Set.exists (fun id ->
            not (writes.Contains id)
            && match env.SourceValues.TryGetValue id with
               | true, v -> v.IsMutable && not (env.Cells.Contains v)
               | _ -> false)
    let canLift =
        not (Option.exists free.Contains env.CurrentFunction)
        && not hasReadOnlyUnboxedMutable
        && writes |> Set.forall (fun id ->
            not (free.Contains id)
            || (not noAllocActive &&
                match env.SourceValues.TryGetValue id with
                | true, v -> v.IsMutable && not (env.Cells.Contains v)
                | _ -> false))
        && (not noAllocActive || free |> Set.forall (fun id ->
            match env.SourceValues.TryGetValue id with
            | true, v -> not (v.IsMutable && not (env.Cells.Contains v))
            | _ -> true))
    // Pass data directly, including raw 64-bit scalars and managed cells.
    // A function name stays a direct reference, never a new escaping value.
    // Rebind the original ids just as closureCaptures does; Core uniquifies
    // them. A write through an ordinary parameter would lose the update.
    if canLift then
        let captures =
            [ for id in free do
                match env.SourceValues.TryGetValue id with
                | true, v ->
                    if writes.Contains id && not (env.Cells.Contains v) then env.CellRequests.Add v |> ignore
                    yield id
                | _ when id = env.Globals || env.CaptureShapes.ContainsKey id || env.This = Some id -> yield id
                | _ -> () ]
        let name = freshOfShape "match_target" resultShape
        sharedContinuations.Add name.Name |> ignore
        let live id = used.Contains id || writes.Contains id
        let parameters = List.filter live ids
        let call args = HL.PlainClosureCall(HL.Var name, args @ List.map HL.Var captures)
        let invoke =
            if parameters.Length = ids.Length then call
            else
                // Dead bindings need no parameter, but the edge still evaluates
                // every argument in order, before reading lifted mutable data.
                fun args ->
                    List.foldBack2 (fun id arg rest ->
                        if live id then HL.Let([ id ], arg, rest)
                        else HL.Seq(arg, rest)) ids args (call (List.map HL.Var parameters))
        target.Helper <- Some(name, HL.Params.plain (parameters @ captures), body, invoke)

type private ImmediateOptRhs =
    | OptNone
    | OptSome of FSharpExpr
    | OptIf of FSharpExpr * ImmediateOptRhs * ImmediateOptRhs
    | OptLet of FSharpMemberOrFunctionOrValue * FSharpExpr * ImmediateOptRhs

let rec private tryClassifyImmediateOptRhs (env: Env) (expr: FSharpExpr) : (ImmediateOptRhs * int * int) option =
    match stripDebugPoints expr with
    | NewUnionCase(_, case, []) when case.Name = "None" || case.Name = "ValueNone" ->
        Some(OptNone, 0, 1)
    | NewUnionCase(_, case, [ payload ]) when case.Name = "Some" || case.Name = "ValueSome" ->
        Some(OptSome payload, 1, 0)
    | IfThenElse(cond, thn, els) ->
        match tryClassifyImmediateOptRhs env thn, tryClassifyImmediateOptRhs env els with
        | Some(t, tSome, tNone), Some(e, eSome, eNone) ->
            Some(OptIf(cond, t, e), tSome + eSome, tNone + eNone)
        | _ -> None
    | Let((tv, tRhs, _), inner)
        when not tv.IsMutable
             && not (env.Cells.Contains tv)
             && not (env.SpanItemRefs.ContainsKey tv)
             && not (match stripWrappers tRhs with Lambda _ -> true | _ -> false)
             && (producerKindOf tRhs).IsNone ->
        match tryClassifyImmediateOptRhs env inner with
        | Some(i, iSome, iNone) -> Some(OptLet(tv, tRhs, i), iSome, iNone)
        | None -> None
    | _ -> None

let rec private lower (env: Env) (expr: FSharpExpr) : Lowering<HL.Expr> = lowering {
    let e = stripDebugPoints expr
    match e with
    // FCS first binds an enumerable input to a synthetic local, then gets its enumerator.
    // Keep this a direct collection traversal only when that local cannot escape the loop.
    | Let((v, bind, _), ForEachIdiom(source, loopVar, body))
        when isArrayToSeqCoercion env bind
             && (match stripWrappers source with Value sourceVar -> sourceVar = v | _ -> false)
             && not (usesValue v body) ->
        return! lowerForEachLoop env e bind loopVar body

    // `for x in xs do body`. Placed first so its `Let(enum, GetEnumerator ...)` shape is caught
    // before the generic Let arms below try to emit the enumerator object we do not model.
    | ForEachIdiom(source, loopVar, body) -> return! lowerForEachLoop env e source loopVar body

    | Const(value, ty) -> return lowerConst env value ty e

    | LocalInstance env ((id, arity, shape), args) ->
        match args with
        | [] -> return HL.Var id
        | _ when args.Length = arity ->
            let! values = Lowering.mapList (lower env) args
            return HL.PlainClosureCall(HL.Var id, values)
        | _ ->
            let! values = Lowering.mapList (valueOf env) args
            return applyFunctionValue env (Some arity) { Expr = HL.Var id; Shape = shape } values

    | Value v when not env.Snapshots.IsEmpty && env.Snapshots |> List.exists (fun (source, _) -> source = v) ->
        return HL.Var(snd (List.find (fun (source, _) -> source = v) env.Snapshots))

    | Value v when env.Cells.Contains v && env.Vars.ContainsKey v ->
        return cellGet [ shapeOfIn env v.FullType ] 0 (HL.Var env.Vars[v])

    | Value v ->
        match env.SpanItemRefs.TryGetValue v with
        | true, (spanId, spanShape, idxId, idxShape) ->
            return lowerSpanGet { Expr = HL.Var spanId; Shape = spanShape } { Expr = HL.Var idxId; Shape = idxShape }
        | _ ->
        match env.InlineLambdas.TryGetValue v with
        | true, entry ->
            // An `[<InlineIfLambda>]` parameter escaped as a first-class value rather than being
            // applied directly: materialise it in its captured caller lexical environment.
            let lambdaEnv = { snapshotLexicalEnv entry.Env with InlineDepth = max entry.Env.InlineDepth env.InlineDepth }
            if entry.AppliedArgs.IsEmpty then
                return! lower lambdaEnv entry.Lambda
            else
                let! lowered = betaReduceInlineEntry lambdaEnv entry []
                match lowered with
                | Some res -> return res.Expr
                | None -> return! lower lambdaEnv entry.Lambda
        | _ ->
        match env.Vars.TryGetValue v with
        | true, id -> return HL.Var id
        | _ ->
            match env.Lambdas.TryGetValue v with
            | true, (_, id) ->
                // Used as a value, so the binding really does have to be materialised.
                env.LambdaUsedAsValue.Add v |> ignore
                return HL.Var id
            | _ ->
                match env.TopValues.TryGetValue(topKey v) with
                | true, slot -> return! topValueRead env v slot
                | _ ->
                    // A top-level FUNCTION used as a first-class value carries no type arguments
                    // here, so there is nothing to specialize it at. FCS eta-expands such uses
                    // into a Lambda whose body is a Call (which DOES carry them), so reaching
                    // this is a genuine gap, not a shape we can guess.
                    if env.TopFunctions.ContainsKey(topKey v) then
                        return unsupported (sprintf "top-level function '%s' used as a value" v.FullName) e
                    else
                        return unsupported (sprintf "unbound value '%s'" v.FullName) e

    // For `{ s with Field = ... }` on a struct record (or accessing a Span/Memory struct),
    // FCS binds the source address once, then projects fields/members from that temporary.
    // Records and span triples are managed heap references; bind that reference directly.
    // Do not erase arbitrary byref parameters or out arguments.
    | Let((v, AddressOf source, _), body) when v.IsCompilerGenerated
            && ((let t = (instantiate env source.Type).StripAbbreviations()
                 t.HasTypeDefinition && t.TypeDefinition.IsFSharpRecord && t.TypeDefinition.IsValueType)
                || isSpanLikeShape (shapeOf env source)) ->
        let! bound = lower env source
        let id = freshOfShape v.CompiledName (shapeOf env source)
        bindData env v id
        let! result = lower env body
        return HL.Let([ id ], bound, result)

    | Let((v, bind, _), body)
        when isByRefType v.FullType
             && (let rec isSpanGetItem x =
                     match stripWrappers x with
                     | Call(Some recv, mfv, _, _, [ _ ]) ->
                         (mfv.CompiledName = "get_Item" || mfv.CompiledName = "Item")
                         && isSpanLikeShape (shapeOf env (peelAddress recv))
                     | Let((_, _, _), inner) -> isSpanGetItem inner
                     | _ -> false
                 isSpanGetItem bind) ->
        let rec lowerSpanGetItemPrefix x =
            lowering {
                match stripWrappers x with
                | Let((tmp, rhs, _), inner) ->
                    let rhsExpr =
                        match stripWrappers rhs with
                        | AddressOf src when isSpanLikeShape (shapeOf env (peelAddress src)) -> peelAddress src
                        | _ -> rhs
                    let! loweredRhs = lower env rhsExpr
                    let tmpId = bindSourceValue env tmp
                    let! spanId, spanShape, idxId, idxShape, wrap = lowerSpanGetItemPrefix inner
                    return spanId, spanShape, idxId, idxShape, (fun innerExpr -> HL.Let([ tmpId ], loweredRhs, wrap innerExpr))
                | Call(Some recv, _, _, _, [ index ]) ->
                    let spanExpr = peelAddress recv
                    let! span = valueOf env spanExpr
                    let! idxVal = valueOf env index
                    let spanId = freshOfShape "span_ref" span.Shape
                    let idxId = freshOfShape "span_ref_idx" idxVal.Shape
                    return spanId, span.Shape, idxId, idxVal.Shape,
                           (fun innerExpr -> HL.Let([ spanId ], span.Expr, HL.Let([ idxId ], idxVal.Expr, innerExpr)))
                | _ -> return failwith "unreachable"
            }
        let! spanId, spanShape, idxId, idxShape, wrap = lowerSpanGetItemPrefix bind
        env.SpanItemRefs[v] <- (spanId, spanShape, idxId, idxShape)
        let! loweredBody = lower env body
        env.SpanItemRefs.Remove v |> ignore
        return wrap loweredBody

    | AddressSet(target, value) ->
        match stripWrappers target with
        | Value tv when env.SpanItemRefs.ContainsKey tv ->
            let spanId, spanShape, idxId, idxShape = env.SpanItemRefs[tv]
            let! elemVal = valueOf env value
            return lowerSpanSet { Expr = HL.Var spanId; Shape = spanShape } { Expr = HL.Var idxId; Shape = idxShape } elemVal
        | Call(Some recv, mfv, _, _, [ index ])
            when (mfv.CompiledName = "get_Item" || mfv.CompiledName = "Item")
                 && (match shapeOf env (peelAddress recv) with SpanValue _ -> true | _ -> false) ->
            let! span = valueOf env (peelAddress recv)
            let! idxVal = valueOf env index
            let! elemVal = valueOf env value
            return lowerSpanSet span idxVal elemVal
        | _ -> return unsupported "AddressSet" e

    | Let((v, bind, _), body) when v.GenericParameters.Count > 0 && (match stripWrappers bind with Lambda _ -> true | _ -> false) ->
        return! lowerLocalGroup env [ v, bind ] body

    // A let-bound LAMBDA is remembered, not emitted (see Env.Lambdas). It is inlined at every
    // higher-order intrinsic site, and a binding is only materialised if the body uses it as a
    // value - in which case it must be a LetRec, because writing a closure into the boxed var
    // that a plain Let would produce trips ClosureConvert's "stale write of boxed var".
    | Let((v, bind, _), body) when (match stripWrappers bind with Lambda _ as l -> (suppliedMutables l).IsEmpty | _ -> false) ->
        let lambda = stripWrappers bind
        let id = freshIdent v.CompiledName
        env.Lambdas[v] <- (lambda, id)
        // The mark is per-lowering: the same body is lowered once per specialization.
        env.LambdaUsedAsValue.Remove v |> ignore
        let! loweredBody = lower env body
        if env.LambdaUsedAsValue.Contains v then
            match! peelLambdas env lambda with
            | Some(paramIds, lambdaBody, resultShape) -> return materialiseClosure env id paramIds resultShape lambdaBody loweredBody
            | None -> return unsupported "let-bound lambda" e
        else
            return loweredBody

    // A `let mutable` that a closure VALUE captures lives in a ref cell: F# itself turns such a
    // local into a `ref` (the closure and the enclosing function must see one variable), and
    // this front-end has to do it explicitly - ClosureConvert only boxes a captured mutable when
    // the closure is bound at statement level, and refuses ("stale read of boxed var") when it is
    // built inside an expression, which is where `lazy (.. x <- x + 1 ..)` puts it. Which locals
    // need one is discovered while lowering (`materialiseClosure`); see `lowerWithCells`.
    | Let((v, bind, _), body) when env.Cells.Contains v ->
        let shape = shapeOfIn env v.FullType
        let initId = freshOfShape (v.CompiledName + "_init") shape
        let cellId = freshIdent (v.CompiledName + "_cell") |> Ident.withKind ValueKind.Ref
        let! bound = lower env bind
        bindData env v cellId
        let cell = cellNew "__FSharpRef" [ shape ] [ HL.Var initId ]
        let! loweredBody = lower env body
        return HL.Let(
            [ initId ],
            bound,
            HL.Let([ cellId ], cell, loweredBody))

    | Let((v, bind, _), body)
        when not v.IsMutable
             && not (env.Cells.Contains v)
             && (match producerKindOf bind with
                 | Some kind -> usesPipelineSourceOnly kind v body
                 | None -> false) ->
        env.PipelineDefs[v] <- bind
        let! loweredBody = lower env body
        env.PipelineDefs.Remove v |> ignore
        return loweredBody

    | Let((v, bind, _), body) ->
        match tryLowerImmediateOptionMatch env v bind body with
        | Some lowered -> return! lowered
        | None ->
            let! bound = lower env bind
            let id = bindSourceValue env v
            let inner =
                if v.IsConstructorThisValue && isRefCellType v.FullType then { env with ThisCell = Some id }
                else env
            let! body = lower inner body
            return HL.Let([ id ], bound, body)

    | Sequential(a, b) ->
        let! first = lower env a
        let! second = lower env b
        return HL.Seq(first, second)

    | IfThenElse(cond, thn, els) ->
        let! cond = lower env cond
        let! thn = lower env thn
        let! els = lower env els
        return fsharpBoolIf cond thn els

    | Lambda _ ->
        // The legacy front-end emits a lambda as a single-binding LetRec projected out as a
        // Var (Program.fs lowerLambda), not as a bare HL.Lambda. Match that exactly.
        // The whole curried chain becomes ONE n-ary HL function, so its arity lines up with
        // the (fully applied) call sites. Partial application is not lowered in T3.
        // A lambda passed to a NoAllocArg parameter is lowered as NoAlloc (its function and
        // the functions nested in it).
        let saved = noAllocActive
        if noAllocLambdas.Count <> 0 && noAllocLambdas.Contains(noAllocRangeKey e.Range) then noAllocActive <- true
        let! snapshots =
            suppliedMutables e |> Lowering.mapList (fun (v, arg) -> lowering {
                let! value = valueOf env arg
                let id = freshOfShape "supplied" value.Shape
                env.CaptureShapes[id] <- value.Shape
                return (v, id), value.Expr
            })
        let inner =
            if snapshots.IsEmpty then env
            else { env with Snapshots = (List.map fst snapshots) @ env.Snapshots }
        match! peelLambdas inner e with
        | None ->
            noAllocActive <- saved
            return unsupported "lambda" e
        | Some(paramIds, body, resultShape) ->
            let fnId = freshIdent "lambda"
            noAllocActive <- saved
            let closure = materialiseClosure env fnId paramIds resultShape body (HL.Var fnId)
            return List.foldBack (fun ((_, id), value) acc -> HL.Let([ id ], value, acc)) snapshots closure

    | Application(f, _, args) ->
        // A function-valued Call (notably an indexer) can be followed by a
        // synthetic unary Application per argument. Rejoin only applications
        // whose arguments are adjacent in the same source application. An
        // explicit partial application must enter its callee before later args.
        let rec group fn supplied =
            match stripDebugPoints fn, supplied, env.AdjacentArguments with
            | Application(inner, [], (_ :: _ as prefix)), (next: FSharpExpr) :: _, Some adjacent
                when adjacent (List.last prefix).Range next.Range ->
                group inner (prefix @ supplied)
            | _ -> fn, supplied
        let f, args = group f args
        // FCS models an instance PROPERTY access as a Call to the getter wrapped in an
        // Application to a unit literal: `value.IsNone` is
        //     Application(Call(get_IsNone, [value]), [unit])
        // The Call has already produced the bool, so applying it emits an HL.PlainClosureCall on a
        // BOOL - which is not an error, it is a wrong answer (optionIsNoneBench came out 3864
        // instead of 12543, and `.Value`/`.IsSome`/every other property went the same way).
        //
        // A function-valued property, however, is a real call: `node.Run ()`
        // invokes the callback obtained from the getter, not just the getter.
        match stripDebugPoints f, args with
        | Call(_, mfv, _, _, _), [ unitArg ] when isPropertyGetter mfv && isUnitExpr unitArg
                && (match shapeOf env f with FunctionValue _ -> false | _ -> true) -> return! lower env f
        // The printf family applied to its format arguments: `failwithf "format %d" a b`,
        // `sprintf "x%s" v`, `printfn "..." a`. See `printfHead` for the two shapes FCS uses.
        // `failwithf "format %d" a b`: the formatted message, thrown (see PRINTF). A conversion
        // that is not formatted stays in the message as written; the exception is thrown all the
        // same.
        | PrintfHead(mfv, format), _ when isFailWithFormat mfv ->
            let! loweredArgs = args |> Lowering.mapList (valueOf env)
            match formatLiteralOf format |> Option.bind (fun text -> formatPrintf false text loweredArgs) with
            | Some message ->
                let messageId = freshIdent "failwithf_message"
                return HL.Let([ messageId ], message, throwExn PlainExceptionChain (HL.Var messageId))
            | None ->
                // The format and the arguments do not line up: evaluate the arguments, then throw
                // with the format text.
                return List.foldBack (fun (arg: LoweredExpr) acc -> HL.Seq(arg.Expr, acc)) loweredArgs (throwFormatted format)
        // `sprintf "x=%d y=%s" a b`: the formatted text (see PRINTF). A format it cannot render
        // exactly is refused.
        | PrintfHead(mfv, format), _ when isSprintf mfv ->
            let literal = formatLiteralOf format
            match literal with
            | Some text ->
                let! args = Lowering.mapList (valueOf env) args
                match formatPrintf true text args with
                | Some formatted -> return formatted
                | None -> return unsupported (sprintf "sprintf format %A" literal) e
            | None -> return unsupported (sprintf "sprintf format %A" literal) e
        // `printfn "format %d" a b`: there is no console here. The arguments are evaluated (they
        // may have effects) and the text is dropped; nothing a program computes depends on it.
        | PrintfHead(mfv, _), _ when isPrintLine mfv ->
            let! reversed = Lowering.mapList (lower env) (List.rev args)
            return List.fold (fun acc arg -> HL.Seq(arg, acc)) unitLit reversed
        | _ ->
            // Peel any transparent type-only application (generic instantiation) off the callee so
            // partial-application detection and the final call see the REAL function. Without this,
            // a polymorphic self-recursive `let rec` (e.g. a dead-head cons loop) would be called
            // through `fsharp_call(loop)()` and double-applied - see stripTypeInstantiation.
            let f = stripTypeInstantiation f
            match args with
            // No value args left: this was a pure type instantiation. It is just its callee.
            | [] -> return! lower env f
            | _ ->
                match! tryBetaReduceInlineLambda env f args with
                | Some lowered -> return lowered
                | None ->
                match! tryPartialApplicationOfLocalLambda env f args with
                | Some lowered -> return lowered
                | None ->
                    match! tryPartialApplicationOfMaterialisedFunction env f args with
                    | Some lowered -> return lowered
                    | None ->
                        match! tryApplyUnknownFunctionValue env f args with
                        | Some lowered -> return lowered
                        | None ->
                            let! callee = lower env f
                            let! args = args |> Lowering.mapList (lower env)
                            // A local function defined by name is called directly; anything else
                            // is a closure value.
                            return if Option.isSome (knownFunctionArity env f) then HL.PlainClosureCall(callee, args)
                                   else closureValueCall (shapeOf env e) callee args

    | ValueSet(v, value) when env.Cells.Contains v && env.Vars.ContainsKey v ->
        let valueId = freshIdent (v.CompiledName + "_new")
        let! lowered = lower env value
        return HL.Let(
            [ valueId ],
            lowered,
            HL.Seq(cellSet [ shapeOfIn env v.FullType ] 0 (HL.Var env.Vars[v]) (HL.Var valueId), unitLit))

    | ValueSet(v, value) ->
        match env.Vars.TryGetValue v with
        | true, id -> return! lower env value |> Lowering.map (fun child -> HL.Set(id, child))
        | _ ->
            // A module-level `let mutable` lives in TopValues (reads already resolve there); the
            // write is the same Set against the same ident.
            match env.TopValues.TryGetValue(topKey v) with
            | true, slot when isStaticSlot slot ->
                let! lowered = lower env value
                return HL.Seq(HL.Store(W64, staticAddress slot, lowered), unitLit)
            | true, slot ->
                let shape = shapeOfIn env v.FullType
                if isRawScalarShape shape then
                    // A module-level scalar lives in a one-field cell (see CAPTURES): the write
                    // goes into the cell the slot holds.
                    let valueId = freshIdent (v.CompiledName + "_new")
                    let! lowered = lower env value
                    return HL.Let(
                        [ valueId ],
                        lowered,
                        HL.Seq(cellSet [ shape ] 0 (moduleSlotGet env slot) (HL.Var valueId), unitLit))
                else
                    let! lowered = lower env value
                    return HL.Seq(moduleSlotSet env slot lowered, unitLit)
            | _ -> return unsupported (sprintf "assignment to unbound '%s'" v.FullName) e

    | WhileLoop(cond, body, _) ->
        let! cond = lower env cond
        let! body = lower env body
        return fsharpBoolWhile cond body

    // A coercion is a no-op at this level: the value representation does not change.
    // `Stopwatch.Frequency`: ticks are nanoseconds (see STOPWATCH).
    | ILFieldGet(None, ty, "Frequency") when (try ty.TypeDefinition.FullName = "System.Diagnostics.Stopwatch" with _ -> false) ->
        return intLit 1000000000L
    | Coerce(_, inner) when isSeqOfNonListCollection env e ->
        let! v = valueOf env inner
        return lowerToListValue (if (sortedSetElementShape v.Shape).IsSome then sortedSetTree v else v)
    | Coerce(_, _) when isArrayToSeqCoercion env e ->
        return unsupported "escaping array-backed collection coerced to seq (live sequence views are not supported)" e
    | Coerce(_, inner) -> return! lower env inner
    | TypeLambda(_, body) -> return! lower env body

    | Call(None, mfv, typeArgs1, typeArgs2, _) when isOverlaySizeOf mfv ->
        // `overlaySizeOf<'T> ()`: a compile-time constant; 'T must be an overlay record.
        match List.tryLast (typeArgs1 @ typeArgs2) |> Option.map (instantiate env) with
        | Some t when RawOverlay.isOverlayType t ->
            return intLit (int64 (RawOverlay.sizeOf (t.StripAbbreviations().TypeDefinition)))
        | Some t ->
            return unsupported (sprintf "overlaySizeOf<%s>: the type argument is not a [<RawOverlay>] record" (t.Format FSharpDisplayContext.Empty)) e
        | None -> return unsupported "overlaySizeOf without a type argument" e
    | Call(None, mfv, _, _, [ address ]) when isOverlayConstructor mfv ->
        // `structAt<'T> address`: the overlay IS its address (see RawOverlay.fs).
        let! v = valueOf env address
        return coerceIntExpr W64 v.Expr v.Shape
    // A literal-only sprintf and the head of a stored formatter (`let p =
    // sprintf "%d:%d"`) are standalone Calls, not Applications.
    | Call(None, mfv, _, _, [ format ]) when isSprintf mfv ->
        let shapes, result = flattenCurriedFunctionShape (shapeOf env e)
        let ids = shapes |> List.map (freshOfShape "format_arg")
        let values = List.map2 (fun id shape -> { Expr = HL.Var id; Shape = shape }) ids shapes
        match formatLiteralOf format |> Option.bind (fun text -> formatPrintf true text values) with
        | Some formatted when ids.IsEmpty -> return formatted
        | Some formatted ->
            let fn = freshIdent "formatter"
            return materialiseClosure env fn ids result formatted (HL.Var fn)
        | None -> return unsupported "sprintf without matching arguments" e
    | Call(objOpt, mfv, _, _, args) -> return! lowerCall env e (objOpt |> Option.map peelAddress) mfv args
    | CallWithWitnesses(objOpt, mfv, _, _, _, args) ->
        // The witness args are dropped: |Call| sees the same node without them, and for a
        // dynamically-typed target the runtime resolves the operation anyway.
        return! lowerCall env e (objOpt |> Option.map peelAddress) mfv args

    // --- aggregates ---------------------------------------------------------------------
    // Every one of these allocates through a GC-root-MASKED constructor, and the mask is
    // DERIVED from each slot's ValueShape via LayoutEmit.aggregateSlotIsGcRoot. A wrong mask
    // is not a wrong answer - it is heap corruption that surfaces much later.

    // The owning type is instantiated ONCE here, so every field type derived from it below is
    // concrete even inside a generic function body.
    | NewRecord(ty, args) -> return! lowerNewRecord env e (instantiate env ty) args
    | FSharpFieldGet(objOpt, ty, field) -> return! lowerFieldGet env e (objOpt |> Option.map peelAddress) (instantiate env ty) field
    | FSharpFieldSet(objOpt, ty, field, value) -> return! lowerFieldSet env e (objOpt |> Option.map peelAddress) (instantiate env ty) field value
    | NewUnionCase(ty, case, args) -> return! lowerNewUnionCase env e (instantiate env ty) case args
    | UnionCaseTest(target, ty, case) -> return! lowerUnionCaseTest env e (peelAddress target) (instantiate env ty) case
    | UnionCaseGet(target, ty, case, field) -> return! lowerUnionCaseGet env e (peelAddress target) (instantiate env ty) case field
    | UnionCaseTag(target, ty) -> return! lowerUnionCaseTag env e (peelAddress target) (instantiate env ty)

    | NewTuple(ty, args) ->
        let elemShapes = (instantiate env ty).GenericArguments |> Seq.map shapeOfFSharpType |> List.ofSeq
        if elemShapes.Length <> args.Length then
            return unsupported (sprintf "tuple arity %d vs %d element types" args.Length elemShapes.Length) e
        else
        let! elems = Lowering.mapList (lower env) args
        return slottedTupleNew elemShapes elems

    | TupleGet(ty, index, target) ->
        let target = peelAddress target
        let elemShapes = (instantiate env ty).GenericArguments |> Seq.map shapeOfFSharpType |> List.ofSeq
        match List.tryItem index elemShapes with
        | None -> return unsupported (sprintf "tuple element %d out of range" index) e
        | Some _ ->
            let! value = lower env target
            return slottedTupleGet elemShapes value index

    // An anonymous record `{| A = ..; B = .. |}` is a tuple of its fields in SORTED-name order,
    // which is the order FCS reports both the field types and the arguments in.
    | NewAnonRecord(ty, args) ->
        let elemShapes = (instantiate env ty).GenericArguments |> Seq.map shapeOfFSharpType |> List.ofSeq
        if elemShapes.Length <> args.Length then
            return unsupported (sprintf "anonymous record with %d fields but %d values" elemShapes.Length args.Length) e
        else
        let! elems = Lowering.mapList (lower env) args
        return slottedTupleNew elemShapes elems

    | AnonRecordGet(target, ty, index) ->
        let elemShapes = (instantiate env ty).GenericArguments |> Seq.map shapeOfFSharpType |> List.ofSeq
        match List.tryItem index elemShapes with
        | None -> return unsupported (sprintf "anonymous record field %d out of range" index) e
        | Some _ ->
            let! value = lower env target
            return slottedTupleGet elemShapes value index

    | NewArray(elemTy, args) ->
        let elemShape = shapeOfIn env elemTy
        let! elems = args |> Lowering.mapList (lower env)
        match elemShape with
        | IntValue(W8, Unsigned) ->
            // Byte arrays have their own (unmasked, never-root) packed representation.
            return fsharpBuiltin "fsharp_byte_array_new" (elems |> List.map (fun x -> zeroExtend8 (coerceIntExpr W64 x elemShape)))
        | _ ->
            return fsharpArrayNewWithMask
                (elems |> List.map (aggregateSlotExprForShape elemShape))
                (List.replicate elems.Length (aggregateSlotIsGcRoot elemShape))

    // --- binding / control flow ----------------------------------------------------------

    | LetRec(bindings, body) when bindings |> List.exists (fun (v, _, _) -> v.GenericParameters.Count > 0) ->
        return! lowerLocalGroup env (bindings |> List.map (fun (v, rhs, _) -> v, rhs)) body

    | LetRec(bindings, body) ->
        // Bind every name FIRST so the group can be mutually recursive, then lower the bodies.
        let ids =
            bindings
            |> List.map (fun (v, _, _) ->
                let id = freshIdent v.CompiledName
                env.Vars[v] <- id
                id)
        // The flattened arity has to be known BEFORE any body is lowered: a recursive binding can
        // be partially applied inside its own group.
        for (v, rhs, _) in bindings do
            env.Arities[v] <- curriedArity (stripDebugPoints rhs)
        let! peeled =
            Lowering.map2List
                (fun id (v: FSharpMemberOrFunctionOrValue, rhs, _) -> lowering {
                    match! peelLambdas { env with CurrentFunction = Some id } (stripDebugPoints rhs) with
                    | Some(paramIds, bodyExpr, resultShape) -> return returning resultShape id, paramIds, bodyExpr
                    | None ->
                        unsupported (sprintf "recursive binding '%s' is not a function" v.CompiledName) e
                        |> ignore
                        return id, [], unitLit })
                ids
                bindings
        // What the group captures crosses into its environment (see CAPTURES).
        let wrap, bodies = closureCaptures env ids (peeled |> List.map (fun (_, paramIds, bodyExpr) -> paramIds, bodyExpr)) false
        let fns = List.map2 (fun (id, paramIds, _) bodyExpr -> id, HL.Params.plain paramIds, None, bodyExpr) peeled bodies
        let! body = lower env body
        return wrap (HL.LetRec(fns, body))

    | FastIntegerForLoop(start, limit, consumer, isUp, _, _) ->
        match stripDebugPoints consumer with
        | Lambda(loopVar, loopBody) ->
            let iId = bindSourceValue env loopVar
            let limId = freshIdent "for_limit"
            let i = HL.Var iId
            // `for i = a to b` evaluates the limit exactly once, and the bound is inclusive.
            let cmp =
                Ops.op(
                    Ops.FSharpIntCompare(W32, false, (if isUp then Le else Ge)),
                    [ i; HL.Var limId ])
            let step =
                Ops.op(
                    Ops.FSharpIntBinary(W32, false, (if isUp then Ops.IntAdd else Ops.IntSub)),
                    [ i; intLit 1L ])
            let! start = lower env start
            let! limit = lower env limit
            let! loopBody = lower env loopBody
            return HL.Let(
                [ iId ],
                start,
                HL.Let(
                    [ limId ],
                    limit,
                    HL.Loop(
                        fsharpBoolIf
                            cmp
                            (HL.Seq(loopBody, HL.Seq(HL.Set(iId, step), HL.Continue 0)))
                            (HL.Break(0, [])))))
        | _ -> return unsupported "for-loop consumer is not a lambda" e

    // --- decision trees: keep tests and guards in place, share large targets ---

    | DecisionTree(decision, targets) ->
        let saved = env.Targets
        let scope = [| for vs, code in targets -> { Bindings = vs; Body = code; Incoming = 0; Helper = None } |]
        countDecisionEdges scope decision
        env.Targets <- scope
        let! result = lower env decision
        env.Targets <- saved
        let defs =
            [ for target in scope do
                match target.Helper with
                | Some(name, ps, body, _) -> yield name, ps, None, body
                | None -> () ]
        return if defs.IsEmpty then result else HL.LetRec(defs, result)

    | DecisionTreeSuccess(index, targetArgs) ->
        match Array.tryItem index env.Targets with
        | None -> return unsupported (sprintf "decision-tree target %d out of range" index) e
        | Some target ->
            // Arguments belong to the incoming edge, not the shared body. Evaluate
            // them once in order before reading any extra lifted parameters.
            let! args = targetArgs |> Lowering.mapList (lower env)
            if target.Bindings.Length <> args.Length then
                return unsupported
                    (sprintf "decision-tree target %d expects %d bindings, got %d" index target.Bindings.Length args.Length)
                    e
            else
            match target.Helper with
            | Some(_, _, _, invoke) -> return invoke args
            | None ->
                let ids = List.map (bindSourceValue env) target.Bindings
                let! body = lower env target.Body
                if target.Incoming > 1 && largeDecisionTarget env target.Incoming body then
                    outlineDecisionTarget env target (shapeOf env target.Body) ids body
                match target.Helper with
                | Some(_, _, _, invoke) -> return invoke args
                | None -> return List.foldBack2 (fun id arg acc -> HL.Let([ id ], arg, acc)) ids args body

    // `Unchecked.defaultof<'T>` and the default initialisation FCS emits for a mutable/out-param.
    | DefaultValue ty ->
        let ty = instantiate env ty
        return zeroValueForType ty (shapeOfFSharpType ty)

    // An object constructor: a corpus class (allocate, then run its constructor body), an
    // exception (its message), or one of the BCL collections this pipeline models.
    | NewObject(ctor, typeArgs, args) -> return! lowerNewObject env e ctor typeArgs args

    // `use x = e` desugars to `try .. finally (if (x :> obj) :? IDisposable then x.Dispose())`.
    // The test is how F# spells "x is not null" there: the static type already implements
    // IDisposable, or `use` would not have type-checked. No other type test is modelled - this
    // runtime carries no type identity on its values - so every other one is refused.
    | TypeTest(ty, inner) when isDisposableInterface ty && implementsDisposable (stripWrappers inner).Type ->
        let! inner = lower env inner
        return rawNe inner dwJsNullLit

    // A type test of a parameter whose type is known in this specialization (KNOWN ARGUMENT TYPES).
    | TypeTest(ty, inner) when (match stripWrappers inner with Value v -> env.KnownTypes.ContainsKey v | _ -> false) ->
        let known = match stripWrappers inner with Value v -> env.KnownTypes[v] | _ -> failwith "unreachable"
        return if typeKey (instantiate env ty) = typeKey known then intLit 1L else intLit 0L

    // `:? SomeException` on an exception value: is "|SomeException|" in its type chain?
    | TypeTest(ty, inner) when isExceptionType ty && isExceptionType (stripWrappers inner).Type ->
        let name = (ty.StripAbbreviations()).TypeDefinition.FullName
        let! inner = lower env inner
        return jsBoolToRaw (call "fsharp_string_contains" [ cellGet exnShapes 0 inner; stringLit ("|" + name + "|") ])

    // `this` inside a class CONSTRUCTOR body. (Inside an instance member `this` is an ordinary
    // parameter and arrives as a Value.)
    // FCS also emits ThisValue<T ref> for the local `as self` binding,
    // including inside callbacks. Its contents <- this initializes the cell;
    // writing to the instance instead corrupts its first slot (possibly a tag).
    | ThisValue ty when isRefCellType ty ->
        match env.ThisCell with
        | Some id -> return HL.Var id
        | None -> return unsupported "unbound recursive constructor self reference" e
    | ThisValue _ ->
        match env.This with
        | Some id -> return HL.Var id
        | None -> return unsupported "ThisValue outside a constructor body" e

    // --- exceptions ------------------------------------------------------------------------
    // An exception is a THROWN VALUE (HL.Throw tag 0, one payload), exactly as on the JS side.
    // `try body with <handler>`: FCS hands the handler over as ONE expression over the caught
    // exception - the source's pattern match, already compiled to a decision tree whose
    // fall-through rethrows. So the lowering is a single catch clause that binds the exception
    // and evaluates that expression; the filter expression FCS also supplies (a pre-test of the
    // same patterns, for two-pass unwinding) decides nothing the handler does not decide again.
    // The RESULT travels in a variable that both arms assign (`tryValue`), as on the JS side.
    | TryWith(body, _, _, catchVar, handler, _, _) ->
        // What is thrown, and the exception value the handler sees, are tagged values.
        let caughtId = freshOfShape "caught" UnknownValue
        let exnId = freshOfShape "exn" UnknownValue
        bindData env catchVar exnId
        let! loweredBody = lower env body
        let saved = env.Handlers
        env.Handlers <- exnId :: saved
        let! loweredHandler = lower env handler
        env.Handlers <- saved
        // The handler sees an EXCEPTION VALUE whatever was thrown (see `caughtAsException`).
        return tryValue (shapeOf env e) loweredBody caughtId (HL.Let([ exnId ], caughtAsException (HL.Var caughtId), loweredHandler))

    // `try body finally fin` (and `use x = ..`, which is this plus a null-guarded Dispose).
    // There is no early exit in F# (no break / return), so a completion record is not needed:
    // the finaliser runs once on the normal path, after the body's value is bound, and once on
    // the exceptional path, before the exception is thrown again.
    | TryFinally(body, finalizer, _, _) ->
        let exnId = freshOfShape "finally_exn" UnknownValue
        let resultId = freshOfShape "finally_result" (shapeOf env e)
        let! loweredBody = lower env body
        let! onThrow = lower env finalizer
        let! onNormal = lower env finalizer
        return HL.Let(
            [ resultId ],
            tryValue (shapeOf env e) loweredBody exnId (HL.Seq(onThrow, HL.Throw(0, [ HL.Var exnId ]))),
            HL.Seq(onNormal, HL.Var resultId))

    | _ -> return unsupported (nodeKindName e) e
}

// ---------------------------------------------------------------------------
// Classes. An instance of a corpus class is a COMPACT record of its instance fields - the
// captured constructor parameters and `let` bindings, which is exactly what FCS reports as the
// entity's FSharpFields - so `FSharpFieldGet`/`FSharpFieldSet` on it are the ordinary record
// paths. Construction allocates the instance with every field zeroed and then calls the
// constructor BODY (a corpus function like any other, specialised per instantiation) with the
// new object as `this`. Instance members are corpus functions whose first parameter is `this`.
//
// Not modelled, and refused loudly: inheritance from anything but System.Object, explicit
// (non-primary) constructors, virtual class members.
// ---------------------------------------------------------------------------

and private lowerNewObject env (e: FSharpExpr) (ctor: FSharpMemberOrFunctionOrValue) (typeArgs: FSharpType list) (args: FSharpExpr list) : Lowering<HL.Expr> =
    let declaring =
        try ctor.DeclaringEntity
        with _ -> None
    if env.TopFunctions.ContainsKey(topKey ctor) then
        let ty = instantiate env e.Type
        let ent, fields, slotRoots, scanned = recordLayoutOf e ty
        let zeroSlots =
            fields
            |> List.sortBy (fun (slot, _, _) -> slot)
            |> List.collect (fun (_, _, s) -> recordFieldStoreSlots scanned s s (zeroValueForShape s))
        // A class that captures nothing still needs an identity: one non-root slot.
        let zeroSlots, slotRoots =
            if needsClassTag ent then
                let key = typeKey ty
                let tag =
                    match env.ClassTags.TryGetValue key with
                    | true, tag -> tag
                    | _ ->
                        let tag = smi (int64 (env.TaggedClasses.Count + 1))
                        env.TaggedClasses.Add ty
                        env.ClassTags.Add(key, tag)
                        tag
                intLit tag :: zeroSlots, true :: slotRoots
            elif zeroSlots.IsEmpty then [ intLit 0L ], [ false ]
            else zeroSlots, slotRoots
        let ctorId = specializationIdent env e ctor typeArgs
        let ps, _ = env.TopFunctions[topKey ctor]
        let objId = freshIdent "obj"
        corpusCallArgs env e ctor (List.concat ps) args
        |> Lowering.map (fun ctorArgs ->
            HL.Let(
                [ objId ],
                fsharpRecordNewNamed (entityName ent) zeroSlots slotRoots,
                HL.Seq(HL.PlainClosureCall(HL.Var ctorId, HL.Var objId :: ctorArgs), HL.Var objId)))
    else
    match declaring |> Option.map entityName with
    // The base-constructor call every class constructor body opens with.
    | Some "System.Object" -> Lowering.result unitLit
    | _ ->
    if declaring |> Option.exists isExceptionEntity then
        // See the EXCEPTION VALUES note: [type chain; message].
        let chain = exceptionChainOf declaring.Value
        match args |> List.filter (isUnitExpr >> not) with
        | [] -> exnNew chain (stringLit "") |> Lowering.result
        | message :: _ when shapeOf env message = StringValue ->
            let messageId = freshIdent "exn_message"
            lower env message |> Lowering.map (fun msg -> HL.Let([ messageId ], msg, exnNew chain (HL.Var messageId)))
        | _ -> unsupported "exception constructor whose first argument is not a message string" e |> Lowering.result
    else
    match shapeOfIn env e.Type with
    | ClassValue("System.Diagnostics.Stopwatch", _) -> stopwatchNew false |> Lowering.result
    | ClassValue("System.Buffers.ArrayBufferWriter`1", [ elemShape ]) ->
        let realArgs = args |> List.filter (isUnitExpr >> not)
        match realArgs with
        | [] -> abwNew elemShape (intLit 256L) |> Lowering.result
        | [ capExpr ] ->
            valueOf env capExpr
            |> Lowering.map (fun cap ->
                let capId = freshIdent "abw_cap"
                HL.Let(
                    [ capId ],
                    coerceIntExpr W64 cap.Expr cap.Shape,
                    HL.IfRawBool(
                        HL.Op(ICmp(W64, Le), [ HL.Var capId; intLit 0L ]),
                        throwExn ArgumentExceptionChain (stringLit "Initial capacity must be positive."),
                        abwNew elemShape (HL.Var capId))))
        | _ -> unsupported (sprintf "ArrayBufferWriter constructor with %d argument(s)" realArgs.Length) e |> Lowering.result
    | shape when isSpanLikeShape shape ->
        let elemShape = arrayElementShape shape
        let realArgs = args |> List.filter (isUnitExpr >> not)
        match realArgs with
        | [] -> spanEmptyValue () |> Lowering.result
        | [ arrExpr ] ->
            valueOf env arrExpr |> Lowering.map (fun arr -> lowerSpanFromArray elemShape arr)
        | [ arrExpr; startExpr; lenExpr ] ->
            lowering {
                let! arr = valueOf env arrExpr
                let! startVal = valueOf env startExpr
                let! lenVal = valueOf env lenExpr
                return lowerSpanFromArrayRange elemShape arr startVal lenVal
            }
        | _ -> unsupported (sprintf "Span/Memory constructor with %d argument(s)" realArgs.Length) e |> Lowering.result
    | ClassValue("System.Collections.Generic.SortedSet`1", [ elem ]) when (args |> List.filter (isUnitExpr >> not)).IsEmpty ->
        cellNew "__FSharpSortedSet" [ TypedSetValue elem ] [ listNilValue ] |> Lowering.result
    // Decompression (DeflateStream / BrotliStream / ...) is a runtime capability this pipeline
    // does not have. It is not a front-end gap, so it does not stop the compilation of code
    // that merely CONTAINS a decompression path; it is an exception if that path ever runs.
    | CompressionStreamValue ->
        throwExn NotSupportedChain (stringLit "decompression streams are not supported by this runtime") |> Lowering.result
    | _ ->
    // Every BCL collection this pipeline models (Dictionary, ResizeArray, HashSet, Stack,
    // StringBuilder, MemoryStream) shares ONE array-backed runtime representation minted by
    // fsharp_resize_array_new - exactly as the legacy front-end does. Constructor arguments
    // (capacities, comparers) are irrelevant to that representation.
    // A constructor argument that is a COLLECTION fills the new one (`ResizeArray(xs)`,
    // `HashSet(xs)`, `Stack(xs)`); a capacity is irrelevant to the representation; anything else
    // (an equality comparer, a dictionary to copy) changes semantics and is refused.
    // An equality comparer the table's own equality already is: `HashIdentity.Reference` for a key
    // whose equality here is reference identity (a class, `obj`), `StringComparer.Ordinal` for a
    // string key. Any other comparer changes the semantics and is refused below.
    let isSameComparer (a: FSharpExpr) =
        let keyShape =
            match shapeOfIn env e.Type with
            | DictionaryValue(k, _) -> Some k
            | HashSetValue k -> Some k
            | _ -> None
        let called =
            match stripWrappers a with
            | Call(None, mfv, _, _, _) ->
                (try (match mfv.DeclaringEntity with Some ent -> ent.FullName | None -> "") with _ -> ""), mfv.CompiledName
            | _ -> "", ""
        match keyShape, called with
        | Some(ClassValue _ | UnknownValue), ("Microsoft.FSharp.Collections.HashIdentity", "Reference") -> true
        | Some StringValue, ("System.StringComparer", "get_Ordinal") -> true
        | _ -> false
    let collectionSource =
        args
        |> List.filter (isUnitExpr >> not)
        |> List.filter (isSameComparer >> not)
        |> List.tryPick (fun a ->
            match shapeOf env a with
            | IntValue _ -> None
            | _ -> Some a)
    match shapeOfIn env e.Type, collectionSource with
    | (ResizeArrayValue elemShape | HashSetValue elemShape | StackValue elemShape) as shape, Some source -> lowering {
        let! sequence = immediateSequenceValue env source
        match tryLowerSeqToListConversionValue sequence with
        | None -> return unsupported (sprintf "constructor of %A from an argument of shape %A" shape (shapeOf env source)) e
        | Some list when not (equalValueShapes (arrayElementShape list.Shape) elemShape) ->
            return unsupported (sprintf "constructor of %A from %A (an equality comparer or another element type)" shape list.Shape) e
        | Some list ->
            let resultId = freshIdent "ctor_collection"
            let curId = freshIdent "ctor_cur"
            let cur = HL.Var curId
            let result = HL.Var resultId
            let item = { Expr = listHeadValueForShape elemShape cur; Shape = elemShape }
            let add =
                match shape with
                | HashSetValue _ -> hashSetAdd elemShape result item.Expr
                | _ -> resizeArrayPushValue elemShape result item.Expr
            return HL.Let(
                [ resultId ],
                (match shape with
                 | HashSetValue elemShape -> flatHashTableNew elemShape int32Shape false
                 | _ -> fsharpResizeArrayNew ()),
                HL.Let(
                    [ curId ],
                    list.Expr,
                    HL.Seq(
                        HL.rawBoolWhileLoop (listIsConsRaw cur) (HL.Seq(emitIgnored add unitLit, HL.Set(curId, listTailUnchecked cur))),
                        result)))
      }
    // `MemoryStream(bytes)` / `MemoryStream(bytes, offset, count)`: a stream over those bytes.
    | MemoryStreamValue, Some _ -> lowering {
        let! realArgs = args |> List.filter (isUnitExpr >> not) |> Lowering.mapList (valueOf env)
        let bytes =
            match realArgs with
            | [ src ] when isFSharpByteArrayElementShape (arrayElementShape src.Shape) -> Some src
            | [ src; offset; count ] when isFSharpByteArrayElementShape (arrayElementShape src.Shape) ->
                let srcId = freshIdent "ms_source"
                let startId = freshIdent "ms_start"
                let start = HL.Var startId
                let sliced =
                    lowerArraySliceValue { src with Expr = HL.Var srcId } start
                        (HL.Op(ISub W64, [ HL.Op(IAdd W64, [ start; coerceIntExpr W64 count.Expr count.Shape ]); intLit 1L ]))
                Some { sliced with Expr = HL.Let([ srcId ], src.Expr, HL.Let([ startId ], coerceIntExpr W64 offset.Expr offset.Shape, sliced.Expr)) }
            | _ -> None
        match bytes |> Option.bind tryLowerSeqToListConversionValue with
        | Some list ->
            let msId = freshIdent "ctor_ms"
            let curId = freshIdent "ctor_ms_cur"
            let cur = HL.Var curId
            let elemShape = arrayElementShape list.Shape
            return HL.Let(
                [ msId ],
                fsharpResizeArrayNew (),
                HL.Let(
                    [ curId ],
                    list.Expr,
                    HL.Seq(
                        HL.rawBoolWhileLoop
                            (listIsConsRaw cur)
                            (HL.Seq(emitIgnored (resizeArrayPushValue elemShape (HL.Var msId) (listHeadValueForShape elemShape cur)) unitLit, HL.Set(curId, listTailUnchecked cur))),
                        HL.Var msId)))
        | None -> return unsupported (sprintf "MemoryStream constructor with %d argument(s)" realArgs.Length) e
      }
    | (DictionaryValue _ | StringBuilderValue | MemoryStreamValue) as shape, Some source when (match shapeOf env source with StringValue -> false | _ -> true) ->
        unsupported (sprintf "constructor of %A from an argument of shape %A" shape (shapeOf env source)) e |> Lowering.result
    | StringBuilderValue, Some source ->
        // `StringBuilder(text)`: starts with the text.
        let sbId = freshIdent "ctor_sb"
        let initial = fsharpResizeArrayNew ()
        lower env source |> Lowering.map (fun text ->
            HL.Let([ sbId ], initial, HL.Seq(emitIgnored (fsharpResizeArrayPush (HL.Var sbId) text) unitLit, HL.Var sbId)))
    | DictionaryValue(k, v), _ -> flatHashTableNew k v true |> Lowering.result
    | HashSetValue elem, _ -> flatHashTableNew elem int32Shape false |> Lowering.result
    | (ResizeArrayValue _ | StackValue _ | StringBuilderValue | MemoryStreamValue), _ -> fsharpResizeArrayNew () |> Lowering.result
    | shapeAndSource ->
    match fst shapeAndSource with
    // `String(chars)`.
    | StringValue -> lowering {
        let! values = Lowering.mapList (valueOf env) args
        match values with
        // A compact `char[]` (one raw code unit per slot) becomes a string in ONE runtime call
        // (`fsharp_string_from_char_array`, an F#-pack builtin). The generic emitter below makes
        // two calls per character and is kept for the array-backed collections.
        | [ chars ] when chars.Shape = ArrayValue CharValue ->
            return call "fsharp_string_from_char_array" [ chars.Expr ]
        | [ chars ] when arrayElementShape chars.Shape = CharValue && chars.Shape <> StringValue ->
            return lowerCharArrayToStringValue chars
        | _ -> return unsupported "String constructor other than String(char[])" e
      }
    | other -> unsupported (sprintf "NewObject producing shape %A" other) e |> Lowering.result

/// The arguments of a call to a corpus function, lined up with its DECLARED parameters.
///
/// The two agree except about `unit`: `member _.u8() = ..` declares a unit parameter that the
/// call site `r.u8()` may or may not pass, and a parameterless property getter is declared with
/// none while its call may carry a unit literal. An arity mismatch in HL is not an error - the
/// missing parameter silently reads as 0 - so the two sides are reconciled HERE, and anything
/// that is not a unit discrepancy is refused.
and private corpusCallArgs env (e: FSharpExpr) (mfv: FSharpMemberOrFunctionOrValue) (declared: FSharpMemberOrFunctionOrValue list) (args: FSharpExpr list) : Lowering<HL.Expr list> =
    if declared.Length = args.Length then
        Lowering.mapList (lower env) args
    else
        let isUnitParam (p: FSharpMemberOrFunctionOrValue) = isUnitType p.FullType
        let realArgs = args |> List.filter (isUnitExpr >> not)
        let realParams = declared |> List.filter (isUnitParam >> not)
        if realArgs.Length <> realParams.Length then
            failwithf
                "typed-lower: call to '%s' passes %d argument(s) but it declares %d parameter(s) at %s(%d,%d)"
                mfv.FullName args.Length declared.Length e.Range.FileName e.Range.StartLine e.Range.StartColumn
        let mutable remaining = realArgs
        declared
        |> Lowering.mapList (fun p ->
            if isUnitParam p then Lowering.result unitLit
            else
                let arg = remaining.Head
                remaining <- remaining.Tail
                lower env arg)

/// The hidden slot-set argument for heap-entry parameter `index` of `callee` (see HIDDEN SLOT-SET
/// ARGUMENTS): forwarded from the caller's own heap-entry parameter, the root's slot set, or 0.
and private hiddenSlotArg (callee: FSharpMemberOrFunctionOrValue) (declared: FSharpMemberOrFunctionOrValue list) (args: FSharpExpr list) (index: int) : HL.Expr =
    let aligned =
        if declared.Length = args.Length then List.tryItem index args
        else
            // unit parameters may have no argument (see corpusCallArgs)
            let realArgs = args |> List.filter (isUnitExpr >> not)
            let pos = declared |> List.take (min index declared.Length) |> List.filter (fun p -> not (isUnitType p.FullType)) |> List.length
            List.tryItem pos realArgs
    match aligned with
    | Some a ->
        match stripWrappers a with
        | Value p when hiddenOfParam.ContainsKey p -> HL.Var hiddenOfParam[p]
        | _ ->
            match rootSiteIndex.TryGetValue(siteKey callee index a) with
            | true, i -> HL.Intrinsic(SymbolAddress(slotSetSymbol i), [])
            | _ -> HL.Lit(HL.LInt 0L)
    | None -> HL.Lit(HL.LInt 0L)

/// Lower a recognised `for loopVar in source do body`. The source's EXACT shape decides the
/// iteration - cons-walk for a list, indexed load for an array/ResizeArray, char scan for a
/// string - reusing the same SHARED emitters the legacy `lowerForEach` uses, so the two
/// front-ends iterate identically. `loopVar` is bound to a per-iteration item ident (which the
/// body reads through env.Vars), re-Let inside the loop exactly once per element.
and private lowerForEachLoop env (e: FSharpExpr) (source: FSharpExpr) (loopVar: FSharpMemberOrFunctionOrValue) (body: FSharpExpr) : Lowering<HL.Expr> = lowering {
    let! src = immediateSequenceValue env source
    let itemId = bindSourceValue env loopVar
    match src.Shape with
    | TypedMapValue(keyShape, valueShape) ->
        let! loweredBody = lower env body
        let! res = lowerTreeIterValue keyShape valueShape src.Expr (fun cur ->
            Lowering.result (HL.Let([ itemId ], cur, loweredBody)))
        return res.Expr
    | TypedSetValue elemShape ->
        let! loweredBody = lower env body
        let! res = lowerTreeIterValue elemShape TreeSetValueShape src.Expr (fun cur ->
            let kExpr, _ = treeKeyValueExprs elemShape TreeSetValueShape cur
            Lowering.result (HL.Let([ itemId ], kExpr, loweredBody)))
        return res.Expr
    | shape when (sortedSetElementShape shape).IsSome ->
        let elemShape = (sortedSetElementShape shape).Value
        let! loweredBody = lower env body
        let! res = lowerTreeIterValue elemShape TreeSetValueShape (sortedSetTree src).Expr (fun cur ->
            let kExpr, _ = treeKeyValueExprs elemShape TreeSetValueShape cur
            Lowering.result (HL.Let([ itemId ], kExpr, loweredBody)))
        return res.Expr
    | DictionaryValue _ | HashSetValue _ as shape ->
        let isDict, keyShape, valueShape =
            match shape with
            | DictionaryValue (k, v) -> true, k, v
            | HashSetValue k -> false, k, int32Shape
            | _ -> false, UnknownValue, int32Shape
        let tableId = freshIdent "foreach_ht_table" |> Ident.withKind ValueKind.Value
        let keysId = freshIdent "foreach_ht_keys" |> Ident.withKind ValueKind.Value
        let valuesId = freshIdent "foreach_ht_values" |> Ident.withKind ValueKind.Value
        let hashesId = freshIdent "foreach_ht_hashes" |> Ident.withKind ValueKind.Value
        let lenId = freshOfShape "foreach_ht_len" int64Shape
        let idxId = freshOfShape "foreach_ht_i" int64Shape
        let tbl, keys, values, hashes, len, idx =
            HL.Var tableId, HL.Var keysId, HL.Var valuesId, HL.Var hashesId, HL.Var lenId, HL.Var idxId
        let item =
            if isDict then
                slottedTupleNew [ keyShape; valueShape ] [ flatHashArrayGet keyShape keys idx; flatHashArrayGet valueShape values idx ]
            else
                flatHashArrayGet keyShape keys idx
        let! loweredBody = lower env body
        let loop =
            HL.Let(
                [ lenId ],
                flatHashTableEntryLen tbl,
                HL.Let(
                    [ idxId ],
                    intLit 0L,
                    HL.rawBoolWhileLoop
                        (HL.Op(ICmp(W64, Lt), [ idx; len ]))
                        (HL.Seq(
                            HL.IfRawBool(
                                rawNonZero (arrayGetForShape flatHashIntArrayShape hashes idx),
                                HL.Let([ itemId ], item, loweredBody),
                                intLit 0L),
                            HL.Set(idxId, HL.Op(IAdd W64, [ idx; intLit 1L ]))))))
        let withArrays =
            if isDict then
                HL.Let([ valuesId ], flatHashTableValues tbl, loop)
            else
                loop
        return HL.Let(
            [ tableId ],
            src.Expr,
            HL.Let(
                [ keysId ],
                flatHashTableKeys tbl,
                HL.Let(
                    [ hashesId ],
                    flatHashTableHashes tbl,
                    withArrays)))
    | _ ->
    match src.Shape with
    | ListValue elemShape
    | ArrayBackedListValue elemShape ->
        let curId = freshIdent "foreach_cur"
        let cur = HL.Var curId
        let test = listIsConsRaw cur
        let item = listHeadValueForShape elemShape cur
        let! loweredBody = lower env body
        return HL.Let(
            [ curId ],
            src.Expr,
            HL.rawBoolWhileLoop test
                (HL.Seq(
                    HL.Let([ itemId ], item, loweredBody),
                    HL.Set(curId, listTailUnchecked cur))))
    | StringValue
    | ArrayValue _
    | JsArrayValue _
    | StackValue _
    | ResizeArrayValue _ ->
        let isString = src.Shape = StringValue
        let arrayId = freshIdent (if isString then "foreach_str" else "foreach_array")
        let indexId = freshIdent "foreach_index"
        let index = HL.Var indexId
        let array = HL.Var arrayId
        let length = if isString then lowerLengthValue { src with Expr = array } else arrayLengthForShape src.Shape array
        let test = HL.Op(ICmp(W64, Lt), [ index; length ])
        let item = if isString then fsharpStringCharCodeAtValue array index else arrayGetForShape src.Shape array index
        let! loweredBody = lower env body
        return HL.Let(
            [ arrayId ], src.Expr,
            HL.Let(
                [ indexId ], intLit 0L,
                HL.rawBoolWhileLoop test
                    (HL.Seq(
                        HL.Let([ itemId ], item, loweredBody),
                        HL.Set(indexId, HL.Op(IAdd W64, [ index; intLit 1L ]))))))
    | other -> return unsupported (sprintf "for-in over shape %A" other) e
}

/// Is there another Lambda further down the curried chain, reachable through the bindings FCS
/// interleaves between the lambdas?
///
/// It DOES interleave them. A curried function whose parameters are tuple-typed is compiled with
/// those tuples FLATTENED, and the eta-expansion FCS hands us rebuilds each one immediately after
/// its lambda:
///
///     fun tupledArg ->                       // the accumulator
///         let arg00 = tupledArg.Item1
///         ...
///         fun tupledArg ->                   // the element
///             let arg10 = tupledArg.Item1
///             ...
///             max arg00 ... arg13
///
/// A peel that stops at the first non-Lambda therefore sees a ONE-parameter function where the
/// source has two - and then the fold applies it to two arguments. That is the second half of the
/// `local-qualified-max-fold` miscompile, and it is silent: an arity mismatch in HL is not an
/// error, it is a wrong answer.
and private hasFurtherLambda (e: FSharpExpr) =
    match stripDebugPoints e with
    | Lambda _ -> true
    | TypeLambda(_, inner) -> hasFurtherLambda inner
    | Let(_, body) -> hasFurtherLambda body
    | _ -> false

/// Peel a curried lambda chain into (paramIdents, loweredBody), seeing through the interleaved
/// bindings described above. A binding that sits between two parameters is re-emitted INSIDE the
/// body: the whole chain becomes one n-ary function, so it is only ever entered fully applied and
/// the binding is evaluated exactly once per call, which is what the source says.
///
/// The `unit` parameter of `fun () -> ...` is KEPT: the call site passes a unit literal, so
/// dropping it here would silently desynchronise the arity.
and private peelLambdas (env: Env) (expr: FSharpExpr) : Lowering<(Ident.Ident list * HL.Expr * ValueShape) option> =
    // Look ahead once per run of interleaved lets, not once per binding. Both accumulators
    // are in reverse source order; a parameter and a staged binding cost one cons apiece.
    let rec peel beforeLambda (revParams: Ident.Ident list) (revLets: (Ident.Ident * HL.Expr) list) e =
        match stripDebugPoints e with
        // A generic local function abstracts its type parameters in a TypeLambda before the value
        // lambdas; we monomorphise, so the type abstraction is erased and we peel straight through.
        | TypeLambda(_, inner) -> peel beforeLambda revParams revLets inner
        | Lambda(p, body) ->
            let id = bindSourceValue env p
            peel false (id :: revParams) revLets body
        | Let((v, bind, _), body) when beforeLambda || hasFurtherLambda body ->
            lower env bind |> Lowering.bind (fun bound ->
                let id = bindSourceValue env v
                peel true revParams ((id, bound) :: revLets) body)
        | body ->
            lower env body |> Lowering.map (fun loweredBody ->
                let nested = List.fold (fun acc (id, value) -> HL.Let([ id ], value, acc)) loweredBody revLets
                Some(List.rev revParams, nested, shapeOf env body))
    match stripDebugPoints expr with
    | Lambda _ -> peel false [] [] expr
    // Generic local function: a TypeLambda wrapping the value lambdas. Peel only when it actually
    // wraps a function - a generic VALUE binding (TypeLambda over a non-lambda) is not peelable.
    | TypeLambda _ ->
        match stripWrappers expr with
        | Lambda _ -> peel false [] [] expr
        | _ -> Lowering.result None
    | _ -> Lowering.result None

// Lower the continuation first to discover concrete uses. Reserve names before
// lowering bodies: recursion reuses the same name and a call to a sibling may
// enqueue another specialization. Erasing these parameters instead would give
// int list heads a GC root bit and compare generic strings by pointer.
and private lowerLocalGroup (env: Env) (bindings: (FSharpMemberOrFunctionOrValue * FSharpExpr) list) body = lowering {
    let pending = Queue<_>()
    let templates =
        bindings |> List.map (fun (v, rhs) ->
            let parameters = List.ofSeq v.GenericParameters
            let arity = curriedArity rhs
            let cache = Dictionary<string list, Ident.Ident * int * ValueShape>(HashIdentity.Structural)
            let specialize (types: FSharpType list) =
                if types.Length <> parameters.Length || types |> List.exists (typeVariablesOf >> List.isEmpty >> not) then
                    failwithf "typed-lower: cannot specialize local '%s' at %O" v.CompiledName rhs.Range
                let key = List.map typeKey types
                match cache.TryGetValue key with
                | true, instance -> instance
                | _ ->
                    let inst = List.zip parameters types @ env.TypeInst
                    let id = freshIdent v.CompiledName
                    let shape = shapeOfIn { env with TypeInst = inst } v.FullType
                    let instance = id, arity, shape
                    cache.Add(key, instance)
                    pending.Enqueue((id, rhs, inst))
                    instance
            v, specialize)
    let scope = { env with LocalGenerics = templates @ env.LocalGenerics }
    let! continuation = lower scope body
    let mutable defs = []
    while pending.Count > 0 do
        let id, rhs, inst = pending.Dequeue()
        match! peelLambdas { scope with TypeInst = inst; CurrentFunction = Some id } rhs with
        | Some(args, code, result) -> defs <- (returning result id, args, code) :: defs
        | None -> failwithf "typed-lower: local generic is not a function at %O" rhs.Range
    if defs.IsEmpty then return continuation
    else
        let ids = defs |> List.map (fun (id, _, _) -> id)
        let bodies = defs |> List.map (fun (_, args, code) -> args, code)
        let wrap, lowered = closureCaptures scope ids bodies false
        let functions = List.map2 (fun (id, args, _) code -> id, HL.Params.plain args, None, code) defs lowered
        return wrap (HL.LetRec(functions, continuation))
}

/// The arity of a curried lambda chain, counted exactly the way `peelLambdas` flattens it.
and private curriedArity (expr: FSharpExpr) =
    let rec count n e =
        match stripDebugPoints e with
        | TypeLambda(_, inner) -> count n inner
        | Lambda(_, body) -> count (n + 1) body
        // Lets and type abstractions contribute no parameter, including a trailing run after
        // the final lambda. A single scan gives the same arity without looking ahead per let.
        | Let(_, body) -> count n body
        | _ -> n
    count 0 expr

/// Quick side-effect-free check whether `e` resolves to a statically-known lambda
/// (literal lambda, let-bound local lambda, or `[<InlineIfLambda>]` parameter, with optional
/// leading `let`s or partial applications) without lowering anything or materialising closures.
and private isResolvableInlineLambda (env: Env) (localBoundLambdas: HashSet<FSharpMemberOrFunctionOrValue>) (e: FSharpExpr) : bool =
    match stripWrappers (stripTypeInstantiation e) with
    | Let((v, bind, _), body) ->
        match stripWrappers bind with
        | Lambda _ as l when (suppliedMutables l).IsEmpty ->
            localBoundLambdas.Add v |> ignore
            isResolvableInlineLambda env localBoundLambdas body
        | _ -> isResolvableInlineLambda env localBoundLambdas body
    | Application(f, _, _) -> isResolvableInlineLambda env localBoundLambdas f
    | Lambda _ -> true
    | Value v ->
        localBoundLambdas.Contains v || env.InlineLambdas.ContainsKey v || env.Lambdas.ContainsKey v
    | _ -> false

/// Resolve an argument expression passed to an `[<InlineIfLambda>]` / `let inline` parameter
/// into an `InlineLambdaEntry` (plus any leading `let` / captured-mutable snapshot bindings
/// that must be evaluated once in the caller before entering the combinator body).
/// Never marks a `let`-bound local lambda as `LambdaUsedAsValue`, so zero closure is allocated.
and private resolveInlineLambda (env: Env) (argExpr: FSharpExpr) : Lowering<((Ident.Ident * HL.Expr) list * InlineLambdaEntry) option> =
    if not (isResolvableInlineLambda env (HashSet<_>(symbolIdentity)) argExpr) then
        Lowering.result None
    else
        lowering {
            let scope = snapshotLexicalEnv env
            let prefixLets = ResizeArray<Ident.Ident * HL.Expr>()
            let rec peelLeadingLets e = lowering {
                match stripWrappers (stripTypeInstantiation e) with
                | Let((v, bind, _), body) ->
                    match stripWrappers bind with
                    | Lambda _ as l when (suppliedMutables l).IsEmpty ->
                        scope.Lambdas[v] <- (l, freshIdent v.CompiledName)
                        return! peelLeadingLets body
                    | _ ->
                        let! loweredBind = lower scope bind
                        let id = bindSourceValue scope v
                        prefixLets.Add(id, loweredBind)
                        return! peelLeadingLets body
                | other -> return other }
            let! tail = peelLeadingLets argExpr
            let rec headAndApplied e acc =
                match stripWrappers (stripTypeInstantiation e) with
                | Application(f, _, a) -> headAndApplied f (a @ acc)
                | head -> head, acc
            let head, appliedArgs = headAndApplied tail []
            let! loweredPrefix = Lowering.mapList (valueOf scope) appliedArgs
            match head with
            | Value v when scope.InlineLambdas.ContainsKey v ->
                let existing = scope.InlineLambdas[v]
                let entry = { existing with AppliedArgs = existing.AppliedArgs @ loweredPrefix }
                return Some(List.ofSeq prefixLets, entry)
            | Value v when scope.Lambdas.ContainsKey v ->
                let lambdaExpr, _ = scope.Lambdas[v]
                return Some(List.ofSeq prefixLets, { Lambda = lambdaExpr; AppliedArgs = loweredPrefix; Env = scope })
            | Lambda _ ->
                let! snaps =
                    suppliedMutables head |> Lowering.mapList (fun (v, arg) -> lowering {
                        let! value = valueOf scope arg
                        let id = freshOfShape "supplied" value.Shape
                        scope.CaptureShapes[id] <- value.Shape
                        prefixLets.Add(id, value.Expr)
                        return v, id
                    })
                let capturedEnv =
                    if snaps.IsEmpty then scope
                    else { scope with Snapshots = snaps @ scope.Snapshots }
                return Some(List.ofSeq prefixLets, { Lambda = head; AppliedArgs = loweredPrefix; Env = capturedEnv })
            | _ -> return None
        }

/// Beta-reduce an `InlineLambdaEntry` against `callArgs` directly inside a fresh lexical copy
/// of its captured caller environment, producing zero closure allocation and zero indirect call.
and private betaReduceInlineEntry (callerEnv: Env) (entry: InlineLambdaEntry) (callArgs: LoweredExpr list) : Lowering<LoweredExpr option> =
    let combinedArgs = entry.AppliedArgs @ callArgs
    if combinedArgs.IsEmpty then Lowering.result None
    else
        lowering {
            let lambdaEnv =
                { snapshotLexicalEnv entry.Env with
                    InlineDepth = max entry.Env.InlineDepth callerEnv.InlineDepth }
            let rec peel (steps: (Ident.Ident * HL.Expr) list) (remaining: LoweredExpr list) expr = lowering {
                match stripWrappers expr, remaining with
                | Lambda(p, body), (arg: LoweredExpr) :: rest ->
                    let id = bindSourceValue lambdaEnv p
                    return! peel ((id, arg.Expr) :: steps) rest body
                | Let((lv, bind, _), body), (_ :: _) ->
                    let! bound = lower lambdaEnv bind
                    let id = bindSourceValue lambdaEnv lv
                    return! peel ((id, bound) :: steps) remaining body
                | body, [] -> return Some(steps, body, [])
                | body, rest when not steps.IsEmpty -> return Some(steps, body, rest)
                | _, _ -> return None }
            match! peel [] combinedArgs entry.Lambda with
            | Some(steps, body, []) ->
                let! bodyExpr = lower lambdaEnv body
                let wrapped = List.fold (fun acc (id, value) -> HL.Let([ id ], value, acc)) bodyExpr steps
                return Some { Expr = wrapped; Shape = shapeOf lambdaEnv body }
            | Some(steps, body, remaining) ->
                let! fnVal = valueOf lambdaEnv body
                let applied =
                    match fnVal.Shape with
                    | FunctionValue _ ->
                        let parameters, result = flattenCurriedFunctionShape fnVal.Shape
                        if remaining.Length <= parameters.Length then
                            let rem = List.skip remaining.Length parameters
                            let shape = if rem.IsEmpty then result else FunctionValue(rem, result)
                            { Expr = applyFunctionValue lambdaEnv None fnVal remaining; Shape = shape }
                        else lowerApplyLoweredFunctionValue () fnVal remaining
                    | _ -> lowerApplyLoweredFunctionValue () fnVal remaining
                let wrapped = List.fold (fun acc (id, value) -> HL.Let([ id ], value, acc)) applied.Expr steps
                return Some { Expr = wrapped; Shape = applied.Shape }
            | None -> return None
        }

/// If `f` (possibly through nested `Application`s) targets an `[<InlineIfLambda>]` parameter
/// in `env.InlineLambdas`, beta-reduce it inline at the call site with zero closure allocation.
and private tryBetaReduceInlineLambda (env: Env) (f: FSharpExpr) (args: FSharpExpr list) : Lowering<HL.Expr option> =
    if env.InlineLambdas.Count = 0 then Lowering.result None
    else
        let rec collectApp fn acc =
            match stripWrappers (stripTypeInstantiation fn) with
            | Application(inner, _, a) -> collectApp inner (a @ acc)
            | head -> head, acc
        let head, allCallArgs = collectApp f args
        match head with
        | Value v ->
            match env.InlineLambdas.TryGetValue v with
            | true, entry -> lowering {
                let! loweredCallArgs = Lowering.mapList (valueOf env) allCallArgs
                match! betaReduceInlineEntry env entry loweredCallArgs with
                | Some lowered -> return Some lowered.Expr
                | None -> return None
              }
            | false, _ -> Lowering.result None
        | _ -> Lowering.result None

/// Force-inline a top-level `let inline` / `[<InlineIfLambda>]` combinator call directly into
/// the caller before HighLang/CPS/LowIR optimization and before `verifyNoAlloc` /
/// `noAllocUnderSpinLock`, beta-reducing every lambda argument with zero closure allocation.
and private tryInlineCombinatorCall
    (env: Env)
    (e: FSharpExpr)
    (objOpt: FSharpExpr option)
    (mfv: FSharpMemberOrFunctionOrValue)
    (typeArgs: FSharpType list)
    (args: FSharpExpr list)
    : Lowering<HL.Expr option> =
    let key = topKey mfv
    if mfv.IsConstructor
       || isSpinLockAcquireMember mfv
       || isSpinLockReleaseMember mfv
       || isSpinLockForbidMember mfv
       || isNoPreemptMember mfv
       || heapEntryHidden.ContainsKey key
       || env.InlineStack.Contains key
       || env.InlineDepth >= 32 then
        Lowering.result None
    else
        let ps, calleeBody = env.TopFunctions[key]
        let inlineLambdaParams = inlineIfLambdaParamIndices mfv ps
        if isNoAllocMember mfv && inlineLambdaParams.IsEmpty then
            Lowering.result None
        else
            let flatParams = List.concat ps
            let rawArgs = Option.toList objOpt @ args
            let alignedOpt =
                if flatParams.Length = rawArgs.Length then
                    Some(List.map2 (fun p a -> p, Some a) flatParams rawArgs)
                else
                    let isUnitParam (p: FSharpMemberOrFunctionOrValue) = isUnitType p.FullType
                    let realArgs = rawArgs |> List.filter (isUnitExpr >> not)
                    let realParams = flatParams |> List.filter (isUnitParam >> not)
                    if realArgs.Length <> realParams.Length then None
                    else
                        let mutable rem = realArgs
                        Some(
                            flatParams |> List.map (fun p ->
                                if isUnitParam p then p, None
                                else
                                    let a = rem.Head
                                    rem <- rem.Tail
                                    p, Some a))
            match alignedOpt with
            | None -> Lowering.result None
            | Some aligned ->
                let isFnType (t: FSharpType) = try t.StripAbbreviations().IsFunctionType with _ -> false
                let isAlwaysInline = mfv.InlineAnnotation = FSharpInlineAnnotation.AlwaysInline
                let hasResolvableLambdaArg =
                    aligned
                    |> List.exists (fun (p, argOpt) ->
                        isFnType p.FullType
                        && (match argOpt with
                            | Some a -> isResolvableInlineLambda env (HashSet<_>(symbolIdentity)) a
                            | None -> false))
                if inlineLambdaParams.IsEmpty && not (isAlwaysInline && hasResolvableLambdaArg) then
                    Lowering.result None
                else
                    let genericParams = mfv.GenericParameters |> List.ofSeq
                    let concreteArgs = typeArgs |> List.map (instantiate env)
                    let canInstantiate =
                        genericParams.Length = concreteArgs.Length
                        && not (concreteArgs |> List.exists (fun ty -> (ty.StripAbbreviations()).IsGenericParameter))
                    if not canInstantiate then Lowering.result None
                    else
                        lowering {
                            let inst = List.zip genericParams concreteArgs
                            let calleeEnv =
                                { env with
                                    Vars = Dictionary<_, _>(symbolIdentity)
                                    Snapshots = []
                                    LocalGenerics = []
                                    TypeInst = inst
                                    Lambdas = Dictionary<_, _>(symbolIdentity)
                                    InlineLambdas = Dictionary<_, _>(symbolIdentity)
                                    SpanItemRefs = Dictionary<_, _>(symbolIdentity)
                                    Arities = Dictionary<_, _>(symbolIdentity)
                                    Targets = [||]
                                    CurrentFunction = None
                                    This = None
                                    ThisCell = None
                                    PipelineDefs = Dictionary<_, _>(symbolIdentity)
                                    KnownTypes = Dictionary<_, _>(symbolIdentity)
                                    InlineStack = Set.add key env.InlineStack
                                    InlineDepth = env.InlineDepth + 1 }
                            let bindings = ResizeArray<Ident.Ident * HL.Expr>()
                            let mutable idx = 0
                            for (p, argOpt) in aligned do
                                match argOpt with
                                | None ->
                                    let id = bindSourceValue calleeEnv p
                                    bindings.Add(id, unitLit)
                                | Some argExpr ->
                                    let wantsInline =
                                        inlineLambdaParams.Contains idx
                                        || (isAlwaysInline && isFnType p.FullType)
                                    let! resolved =
                                        if wantsInline then resolveInlineLambda env argExpr
                                        else Lowering.result None
                                    match resolved with
                                    | Some(prefixLets, entry) ->
                                        for pair in prefixLets do bindings.Add pair
                                        calleeEnv.InlineLambdas[p] <- entry
                                    | None ->
                                        let! loweredArg = lower env argExpr
                                        let id = bindSourceValue calleeEnv p
                                        bindings.Add(id, loweredArg)
                                idx <- idx + 1
                            let! loweredBody = lower calleeEnv calleeBody
                            let result =
                                Seq.foldBack (fun (id, value) acc -> HL.Let([ id ], value, acc)) bindings loweredBody
                            return Some result
                        }

/// Zero-closure pipe of a lambda into a wrapper lambda (e.g. `(fun () -> ...) |> withSpinLock lk`
/// or `withSpinLock lk <| fun () -> ...`), peeling any compiler-generated `let` bindings that FCS
/// wraps around a partially applied combinator (`let arg00 = lk in fun body -> withSpinLock arg00 body`),
/// and binding the piped lambda as an `InlineLambdaEntry` instead of materialising a closure.
and private tryPipeLambdaIntoCombinator (env: Env) (pipeRight: bool) (x: FSharpExpr) (f: FSharpExpr) : Lowering<LoweredExpr option> =
    if not (isResolvableInlineLambda env (HashSet<_>(symbolIdentity)) x) then
        Lowering.result None
    else
        let rec hasTargetLambda (e: FSharpExpr) =
            match stripWrappers e with
            | Let(_, body) -> hasTargetLambda body
            | Lambda _ -> true
            | Value v ->
                match env.Lambdas.TryGetValue v with
                | true, (l, _) -> (match stripWrappers l with Lambda _ -> true | _ -> false)
                | _ -> false
            | _ -> false
        if not (hasTargetLambda f) then
            Lowering.result None
        else
            lowering {
                let pipeEnv = snapshotLexicalEnv env
                let fLets = ResizeArray<Ident.Ident * HL.Expr>()
                let rec peelF e = lowering {
                    match stripWrappers e with
                    | Let((v, bind, _), body) ->
                        let! loweredBind = lower pipeEnv bind
                        let id = bindSourceValue pipeEnv v
                        fLets.Add(id, loweredBind)
                        return! peelF body
                    | Lambda(p, body) -> return Some(p, body)
                    | Value v ->
                        match pipeEnv.Lambdas.TryGetValue v with
                        | true, (l, _) ->
                            match stripWrappers l with
                            | Lambda(p, body) -> return Some(p, body)
                            | _ -> return None
                        | _ -> return None
                    | _ -> return None }
                let! xResolved = resolveInlineLambda env x
                match xResolved with
                | None -> return None
                | Some(xLets, entry) ->
                    match! peelF f with
                    | None -> return None
                    | Some(p, body) ->
                        pipeEnv.InlineLambdas[p] <- entry
                        let! loweredBody = lower pipeEnv body
                        let orderedLets =
                            if pipeRight then xLets @ List.ofSeq fLets
                            else List.ofSeq fLets @ xLets
                        let wrapped =
                            List.foldBack (fun (id, value) acc -> HL.Let([ id ], value, acc)) orderedLets loweredBody
                        return Some { Expr = wrapped; Shape = shapeOf pipeEnv body }
            }

/// `let projection = score available` - an UNDER-application of a curried local function. The
/// curried chain is flattened into ONE n-ary HL function, so applying it to fewer than n arguments
/// is not a call at all. Lowering it as `HL.PlainClosureCall(score, [available])` is an ARITY MISMATCH,
/// which HL does not reject: it is simply a wrong number (the missing parameter reads as 0, and
/// `List.sumBy (score available)` then summed zeros).
///
/// Emit the real thing: bind the supplied arguments in the enclosing scope and close over them
/// with a function of the REMAINING parameters. The body is an inline copy, which is what every
/// other use of a remembered lambda already is.
and private tryPartialApplicationOfLocalLambda env (f: FSharpExpr) (args: FSharpExpr list) : Lowering<HL.Expr option> =
    match stripWrappers f with
    | Value v ->
        match env.Lambdas.TryGetValue v with
        | true, (lambda, _) when curriedArity lambda > args.Length -> lowering {
            // The applied arguments belong to the OUTER scope: lower them before the chain's
            // parameters are bound.
            let! loweredArgs = Lowering.mapList (valueOf env) args
            let! peeled = peelLambdas env lambda
            match peeled with
            | Some(paramIds, body, resultShape) when paramIds.Length > loweredArgs.Length ->
                let appliedIds, restIds = List.splitAt loweredArgs.Length paramIds
                let fnId = freshIdent "partial"
                // A captured value crosses into the closure environment, so it travels in its
                // AGGREGATE-SLOT representation - which BOXES a raw float. Storing raw f64 bits in
                // a captured slot loses the value (and would lie to the collector). LayoutEmit owns
                // both halves of the conversion, so the storage and the root mask cannot disagree.
                // The applied arguments are captured by the rest-closure; `closureCaptures` carries
                // the raw scalars among them across (they are registered with their shapes).
                let captures =
                    loweredArgs
                    |> List.map (fun arg ->
                        let captureId = freshIdent "partial_capture"
                        env.CaptureShapes[captureId] <- arg.Shape
                        captureId, arg, arg.Expr)
                let restoreBody =
                    List.foldBack2
                        (fun paramId (captureId, (_: LoweredExpr), _) acc ->
                            HL.Let([ paramId ], HL.Var captureId, acc))
                        appliedIds
                        captures
                        body
                // The rest-closure ALSO captures the lambda's natural free variables (e.g. an outer
                // `maxWidth`); those cross the env boundary too, so box the raw-f64 ones. A bare
                // eta-expansion (0 applied args) reaches here and is exactly this case.
                let closure = materialiseClosure env fnId restIds resultShape restoreBody (HL.Var fnId)
                return Some(List.foldBack (fun (captureId, _, stored) acc -> HL.Let([ captureId ], stored, acc)) captures closure)
            | _ -> return None
          }
        | _ -> Lowering.result None
    | _ -> Lowering.result None

/// The same under-application, but of a function that is ALREADY materialised as an n-ary HL
/// function (a `let rec` group). Its body cannot be inlined - it is recursive and it is emitted
/// once - so eta-expand instead: capture the supplied arguments and call the real function with
/// them plus the remaining parameters.
and private tryPartialApplicationOfMaterialisedFunction env (f: FSharpExpr) (args: FSharpExpr list) : Lowering<HL.Expr option> =
    match stripWrappers f with
    | Value v ->
        match env.Arities.TryGetValue v, env.Vars.TryGetValue v with
        | (true, arity), (true, fnId) when arity > args.Length && not args.IsEmpty -> lowering {
            let! loweredArgs = Lowering.mapList (valueOf env) args
            let captures =
                loweredArgs
                |> List.map (fun arg ->
                    let captureId = freshIdent "partial_capture"
                    env.CaptureShapes[captureId] <- arg.Shape
                    captureId, arg)
            let parameterShapes, resultShape = calledShapes arity (shapeOfIn env v.FullType)
            let restIds =
                parameterShapes |> List.skip args.Length |> List.mapi (fun i shape -> freshOfShape (sprintf "partial_arg%d" i) shape)
            let partialId = freshIdent "partial"
            // Captured values travel in their aggregate-slot representation (a raw float is BOXED);
            // the call restores each one to the representation the callee's parameter expects.
            let callArgs =
                (captures |> List.map (fun (captureId, _) -> HL.Var captureId))
                @ (restIds |> List.map HL.Var)
            let closure = materialiseClosure env partialId restIds resultShape (HL.PlainClosureCall(HL.Var fnId, callArgs)) (HL.Var partialId)
            let bound = List.foldBack (fun (captureId, (arg: LoweredExpr)) acc -> HL.Let([ captureId ], arg.Expr, acc)) captures closure
            return Some bound
          }
        | _ -> Lowering.result None
    | _ -> Lowering.result None

/// A function type describes the logical arrow chain, not the number of arguments accepted by
/// its current closure. A closure may run effects and return another closure after any arrow.
/// Unknown function values therefore use the closure's physical arity in call metadata.
and private knownFunctionArity env (f: FSharpExpr) =
    match stripWrappers f with
    | Value v ->
        match env.Lambdas.TryGetValue v, env.Arities.TryGetValue v with
        | (true, (lambda, _)), _ -> Some (curriedArity lambda)
        | _, (true, arity) -> Some arity
        | _ -> None
    | _ -> None

and private applyFunctionValue env knownArity (fn: LoweredExpr) (args: LoweredExpr list) : HL.Expr =
    let shapes, resultShape = flattenCurriedFunctionShape fn.Shape
    // An FCS Application evaluates its callee and ALL supplied arguments before
    // the first call, even when it crosses an effectful physical arity boundary.
    let boundArgs = args |> List.map (fun value -> freshOfShape "apply_argument" value.Shape, value)
    let argValues =
        boundArgs |> List.map (fun (id, value) -> { Expr = HL.Var id; Shape = value.Shape })
    let count = args.Length
    let first =
        match knownArity with
        | Some n when n > 0 && n < count -> n
        | _ -> 0
    // Each suffix has its own physical call signature. Share it across the
    // entry, including the initial dispatch, but never across checking policies.
    // Partial dispatch returns a closure, not the final arrow's result.
    let _, appliedResult = calledShapes count fn.Shape
    let signature =
        { Parameters = List.map applyRepresentation shapes
          Supplied = List.map (fun (arg: LoweredExpr) -> applyRepresentation arg.Shape) args
          Result = shapeValueKind resultShape
          NoAlloc = noAllocActive
          NoPreempt = noPreemptActive }
    let suffix start =
        { signature with Parameters = List.skip start signature.Parameters
                         Supplied = List.skip start signature.Supplied }
    let dispatch (suffixIds: Ident.Ident array) start (callee: Ident.Ident) (parameters: ValueShape list) (supplied: LoweredExpr list) =
        let count = List.length supplied
        let calleeShape = FunctionValue(parameters, resultShape)
        let arityId = freshIdent "closure_arity"
        // Modern closures store a negative Smi: -(2*arity + hasEnv + 1).
        let meta =
            HL.Load(W32, LoadKind.stated ValueKind.Int,
                HL.Op(IAdd W64,
                    [ HL.Op(IAdd W64, [ HL.HeapBase; HL.Var callee ])
                      intLit Js.IR.LowerToLowIR.ClosureLayout.CallMetaOffset ]))
        let signedMeta = signExtend32 meta
        let payload = HL.Op(ISub W64, [ intLit -1L; HL.Op(IShr W64, [ signedMeta; intLit 3L ]) ])
        let arity = HL.Op(IShrU W64, [ payload; intLit 1L ])
        let case physical =
            let takeCount = min count physical
            let prefixArgs, laterArgs = List.splitAt takeCount supplied
            // A call of the closure value: it returns what a function of `parameters` returns
            // after `physical` of them.
            let makeCall values =
                let expected = parameters |> List.take physical
                let adapted = List.map2 adaptCallArgumentForParamShape expected values
                statedShape (snd (calledShapes physical calleeShape)) (HL.PlainClosureCall(HL.Var callee, adapted))
            let body =
                if physical > count then
                    let remaining =
                        parameters |> List.skip count |> List.take (physical - count)
                        |> List.map (fun shape -> freshOfShape "apply_remaining" shape, shape)
                    let restValues = remaining |> List.map (fun (id, shape) -> { Expr = HL.Var id; Shape = shape })
                    let partialId = freshIdent "partial_value"
                    materialiseClosure env partialId (remaining |> List.map fst)
                        (snd (calledShapes physical calleeShape))
                        (makeCall (prefixArgs @ restValues)) (HL.Var partialId)
                else
                    let call = makeCall prefixArgs
                    if laterArgs.IsEmpty then call
                    else
                        HL.PlainClosureCall(
                            HL.Var suffixIds.[start + physical],
                            call :: (laterArgs |> List.map (fun value -> value.Expr)))
            body
        let invalid = throwExn PlainExceptionChain (stringLit "Invalid F# function arity")
        let cases =
            List.foldBack (fun physical rest ->
                HL.IfRawBool(rawEq (HL.Var arityId) (intLit (int64 physical)), case physical, rest))
                [ 1 .. List.length parameters ] invalid
        HL.Let([ arityId ], arity, cases)
    let key = suffix first
    let helper =
        match structural.ApplyFns.TryGetValue key with
        | true, name -> name
        | _ ->
            // Bottom-up: each case can call only a strictly shorter suffix.
            let suffixIds = Array.zeroCreate<Ident.Ident> count
            for start = count - 1 downto first do
                let current = if start = first then key else suffix start
                match structural.ApplyFns.TryGetValue current with
                | true, name -> suffixIds[start] <- name
                | _ ->
                    let parameters = List.skip start shapes
                    let param prefix shape =
                        let id = freshOfShape prefix shape
                        if count < shapes.Length then env.CaptureShapes[id] <- shape
                        id
                    let callee = param "apply_suffix_function" (FunctionValue(parameters, resultShape))
                    let suffixArgs =
                        args |> List.skip start |> List.map (fun arg -> param "apply_suffix_argument" arg.Shape, arg.Shape)
                    let supplied = suffixArgs |> List.map (fun (id, shape) -> { Expr = HL.Var id; Shape = shape })
                    let body = dispatch suffixIds start callee parameters supplied
                    let name = freshOfShape "apply_suffix" appliedResult
                    sharedContinuations.Add name.Name |> ignore
                    structural.Defs.Add(name, HL.Params.plain (callee :: List.map fst suffixArgs), None, body)
                    structural.ApplyFns.Add(current, name)
                    suffixIds[start] <- name
            suffixIds[first]
    let prefix, rest = List.splitAt first argValues
    let invoke callee =
        HL.PlainClosureCall(HL.Var helper, callee :: List.map (fun (value: LoweredExpr) -> value.Expr) rest)
    let bindArgs body =
        List.foldBack (fun (id, value) rest -> HL.Let([ id ], value.Expr, rest)) boundArgs body
    if first > 0 then
        // A known local is a direct name. Do not materialise a closure just
        // to read back its known arity; dispatch only on what it returns.
        let adapted = List.map2 adaptCallArgumentForParamShape (List.take first shapes) prefix
        bindArgs (invoke (HL.PlainClosureCall(fn.Expr, adapted)))
    else
        let fnId = freshOfShape "apply_function" fn.Shape
        HL.Let([ fnId ], fn.Expr, bindArgs (invoke (HL.Var fnId)))

and private tryApplyUnknownFunctionValue env (f: FSharpExpr) (args: FSharpExpr list) : Lowering<HL.Expr option> =
    // A saturated local call already has an exact physical signature. In particular,
    // its erased generic callee need not have an inspectable monomorphic FCS type.
    let known = knownFunctionArity env f
    if args.IsEmpty || known = Some args.Length then Lowering.result None
    else
        let shape = shapeOf env f
        match shape with
        | FunctionValue _ ->
            let parameters, _ = flattenCurriedFunctionShape shape
            if parameters.Length <= 1 || args.Length > parameters.Length then Lowering.result None
            else lowering {
                let! fn = valueOf env f
                let! supplied = Lowering.mapList (valueOf env) args
                return Some(applyFunctionValue env known fn supplied)
            }
        | _ -> Lowering.result None

/// Materialise a local closure (`fnId`, `paramIds`, `body`) followed by `cont`, BOXING every
/// raw-f64 free variable it captures.
///
/// A materialised (non-inlined) closure carries its free variables into the ClosureConvert
/// environment. The typed front-end keeps floats as RAW f64 bits in locals; a raw f64 stored into
/// an env slot is truncated by the 32-bit slot (the same hazard 082481fc fixed for boxed mutables)
/// and reads back 0.0 - a SILENT wrong answer. It surfaced in engine/TextLayout.fs
/// `layoutSegmentsWithBreak`, whose `widthAtConst _ _ = (maxWidth, 0.0)` is passed to
/// `breakIntoLines`: `maxWidth` came back 0, so `currentX + w > 0` fired on every item and every
/// word wrapped onto its own line (8021755 vs 8079794; the wrap-before-newline variant 17069400 vs
/// 8210500). Arity is irrelevant - even a 0-arg `fun () -> maxWidth` captures the same way; the
/// closures that "worked" were simply inlined before materialisation.
///
/// The partial-application paths above already box their captures via `aggregateSlotExprForShape`;
/// the plain materialisation did not. Box each raw-f64 capture into its tagged aggregate-slot
/// representation OUTSIDE the closure and untag it on entry (rebinding the same ident, so the body
/// is unchanged), so only a tagged value crosses the env boundary - exactly what ClosureConvert's
/// raw-f64 note prescribes ("a value gets tagged when it crosses into a closure capture").
/// Non-raw-float captures (ints, refs, already-tagged floats) are untouched: they cross the env
/// boundary correctly on their own.
and private materialiseClosure (env: Env) (fnId: Ident.Ident) (paramIds: Ident.Ident list) (resultShape: ValueShape)
                               (body: HL.Expr) (cont: HL.Expr) : HL.Expr =
    // A closure that is the VALUE of an expression (`cont` is just the closure): every mutable
    // local it captures has to be a ref cell (see `closureCaptures`).
    let asValue =
        match cont with
        | HL.Var id when id = fnId -> true
        | _ -> false
    let wrap, bodies = closureCaptures env [ fnId ] [ (paramIds, body) ] asValue
    wrap (HL.LetRec([ (returning resultShape fnId, HL.Params.plain paramIds, None, List.head bodies) ], cont))

/// What a group of local functions captures, made safe for the environment it crosses into
/// (see CAPTURES). `fns` are (parameters, lowered body) of the functions `groupIds` name; the
/// result is a wrapper for the LetRec that binds the encoded captures in the ENCLOSING scope, and
/// each body with its captures restored on entry (rebinding the ORIGINAL identifiers, so the body
/// itself is unchanged).
///
/// A captured `let mutable` cannot be snapshotted - the closure and the enclosing function share
/// one variable - so it has to be a ref cell from its `let` onwards: the enclosing body is
/// lowered again with it marked (`Env.CellRequests`, `lowerWithCells`). That is requested for a
/// raw scalar always, and for every captured mutable when the closure is built inside an
/// expression (`asValue`): ClosureConvert boxes a captured mutable only when the closure is bound
/// at statement level, and refuses ("stale read of boxed var") otherwise - which is where
/// `lazy (.. x <- x + 1 ..)` puts it.
and private closureCaptures (env: Env) (groupIds: Ident.Ident list) (fns: (Ident.Ident list * HL.Expr) list)
                            (asValue: bool) : (HL.Expr -> HL.Expr) * HL.Expr list =
    let group = Set.ofList groupIds
    // A body is the function WITHOUT its enclosing LetRec, so its own parameters and the group's
    // functions read as free here - subtract them: they are bound, not captured.
    let frees =
        fns |> List.map (fun (paramIds, body) -> Set.difference (Set.difference (HL.freeVars body) (Set.ofList paramIds)) group)
    let free = Set.unionMany frees
    if Set.isEmpty free then
        id, (fns |> List.map snd)
    else
        let captured =
            [ for id in free do
                match env.SourceValues.TryGetValue id with
                | true, v -> yield v, id, (try shapeOfIn env v.FullType with _ -> UnknownValue)
                | _ -> () ]
        for (v, _, shape) in captured do
            if v.IsMutable && not (env.Cells.Contains v) && (asValue || isRawScalarShape shape) then
                env.CellRequests.Add v |> ignore
        // The immutable raw scalars: source locals, and the temporaries a partial application
        // binds its applied arguments to. (A cell is a reference and crosses as it is.)
        let scalars =
            [ for (v, id, shape) in captured do
                if not v.IsMutable && not (env.Cells.Contains v) && isRawScalarShape shape then yield id, shape
              for id in free do
                match env.CaptureShapes.TryGetValue id with
                | true, shape when isRawScalarShape shape -> yield id, shape
                | _ -> () ]
            |> List.distinctBy fst
        if scalars.IsEmpty then
            id, (fns |> List.map snd)
        else
            let recordId = freshIdent "captures" |> Ident.withKind ValueKind.Ref
            let shapes = scalars |> List.map snd
            let restore (freeHere: Set<Ident.Ident>) (body: HL.Expr) =
                scalars
                |> List.indexed
                |> List.fold
                    (fun acc (index, (origId, _)) ->
                        if Set.contains origId freeHere then
                            HL.Let([ origId ], cellGetWith false shapes index (HL.Var recordId), acc)
                        else acc)
                    body
            let wrap (inner: HL.Expr) =
                HL.Let([ recordId ], cellNew "__FSharpCaptures" shapes (scalars |> List.map (fun (origId, _) -> HL.Var origId)), inner)
            wrap, List.map2 (fun (_, body) freeHere -> restore freeHere body) fns frees

/// An ABI entry or dynamic FSM1 library has no closure environment. Reload the published
/// record so all entries see the same state, including after a moving collection.
and private moduleRecord (env: Env) =
    match dynamicModuleRootSymbol with
    | Some sym ->
        let ptrId = freshIdent "dyn_mod_ptr" |> Ident.withKind ValueKind.RawAddr
        let addrId = freshIdent "dyn_mod_addr" |> Ident.withKind ValueKind.RawAddr
        let fallback = HL.Op(IAdd W64, [ runtimeBuiltin "CtxPtr" []; intLit Js.IR.RuntimeContextLayout.EmbedderModuleRoot ])
        HL.Let([ ptrId ], HL.Intrinsic(SymbolAddress sym, []),
            HL.Let([ addrId ], HL.Load(W64, LoadKind.stated ValueKind.RawAddr, HL.Var ptrId),
                HL.IfRawBool(
                    HL.Op(ICmp(W64, Ne), [ HL.Var addrId; intLit 0L ]),
                    HL.Load(W32, LoadKind.stated ValueKind.Value, HL.Var addrId),
                    HL.Load(W32, LoadKind.stated ValueKind.Value, fallback))))
    | None ->
        match env.NativeCallbacks with
        | None -> HL.Var env.Globals
        | Some _ ->
            let slot = HL.Op(IAdd W64, [ runtimeBuiltin "CtxPtr" []; intLit Js.IR.RuntimeContextLayout.EmbedderModuleRoot ])
            HL.Load(W32, LoadKind.stated ValueKind.Value, slot)

/// Slot `slot` of the module record. The record is built empty and filled as the module's values
/// are initialised, so its slots are read with the getter that is right for a MUTABLE reference
/// field (an "immutable" read in the block that built the record would be forwarded to the
/// constructor's zero).
and private moduleSlotGet (env: Env) (slot: int) : HL.Expr =
    FieldOps.fieldGet FieldOps.FSharpCompactFieldGet (moduleRecord env) (intLit (int64 slot))

and private moduleSlotSet (env: Env) (slot: int) (value: HL.Expr) : HL.Expr =
    FieldOps.fieldSet FieldOps.FSharpPrivateFieldSetUnchecked (moduleRecord env) (intLit (int64 slot)) value

/// Read a module-level value: its slot of the module record, and - for a scalar - the one-field
/// cell that slot holds (see CAPTURES).
and private topValueRead (env: Env) (v: FSharpMemberOrFunctionOrValue) (slot: int) : Lowering<HL.Expr> =
    if slot < 0 then lower env topConstantBodies[slot] else
    let shape = shapeOfIn env v.FullType
    if isStaticSlot slot then Lowering.result (HL.Load(W64, LoadKind.stated (shapeValueKind shape), staticAddress slot)) else
    Lowering.result (if isRawScalarShape shape then cellGetWith v.IsMutable [ shape ] 0 (moduleSlotGet env slot)
                     else moduleSlotGet env slot)

// ---------------------------------------------------------------------------
// Ordinary records use compact slots. Records selected by SharedJsObjectAttribute use the
// generic hidden-slot representation above instead.
// ---------------------------------------------------------------------------

/// A record's (or class instance's) fields with their slots, plus the per-slot root flags in
/// slot order - the GC mask. See `recordLayoutOfType`.
and private recordLayoutOf (e: FSharpExpr) (ty: FSharpType) =
    if not ty.HasTypeDefinition then
        unsupported "record type has no definition" e |> ignore
    recordLayoutOfType ty

// ---------------------------------------------------------------------------
// DOCUMENT-WORLD INTRINSICS. The fixtures declare a module `Native` whose functions have no
// implementation (`failwith "offline compiler intrinsic"`); they are the experiment's boundary to
// the JS DOM surface and the display list. A call to one is keyed on the checker's symbol: the
// declaring entity is an F# module whose name is `Native`, and the member is one of these.
// ---------------------------------------------------------------------------

and private tryDocumentWorldNative (mfv: FSharpMemberOrFunctionOrValue) : string option =
    match mfv.DeclaringEntity with
    | Some ent when ent.IsFSharpModule && ent.DisplayName = "Native" ->
        match mfv.CompiledName with
        | "store64" | "dwIndexOf" | "dwSubstring" | "dwStringEquals" | "dwObjectStringEquals"
        | "dwCreateElement" | "dwCreateTextNode" | "dwAppendChild" | "dwIsNull"
        | "hostBufferLength" | "hostBufferBytes" | "hostBufferUtf16" | "hostBufferUtf8" | "hostBuilderBegin" | "hostBuilderCodeUnit"
        | "hostBuilderCommit" | "hostBuilderAbort" | "hostBuilderByte" | "hostBuilderBytes" | "hostBufferRelease" | "hostQuery"
        | "hostMark" | "hostFontShmLength" | "hostFontShmBytes"
        | "loadDocumentState" | "storeDocumentState" as name -> Some name
        | _ -> None
    | _ -> None

/// A call of an intrinsic stub (see `tryIntrinsicBuiltin`). The stub's declared F# types are the
/// contract: each argument is passed as the 64-bit value of its declared type (a 32-bit `int` is
/// sign-extended, a `uint32` zero-extended: a 32-bit value's register may hold anything above bit
/// 31, and a builtin that adds an `int` offset to an address uses all 64 bits), unit arguments are
/// dropped, and the builtin's raw 64-bit result is
/// brought into the representation of the declared result type (a 32-bit `int` result is
/// sign-extended from its low 32 bits, a `byte` one masked, ...). A unit result is discarded.
and private lowerIntrinsicCall env (e: FSharpExpr) (builtin: string) (args: FSharpExpr list) : Lowering<HL.Expr> =
    lowering {
        let domain = BuiltinMetadata.semanticDomain builtin
        if domain = SemanticDomains.UnknownSemantics then
            failwithf "typed-lower: intrinsic '%s' at %s(%d,%d): no installed language pack provides this builtin"
                builtin e.Range.FileName e.Range.StartLine e.Range.StartColumn
        let! values =
            args
            |> List.filter (fun a -> not (isUnitExpr a))
            |> Lowering.mapList (valueOf env)
        let call = HL.semanticBuiltin domain builtin (values |> List.map (fun v -> coerceIntExpr W64 v.Expr v.Shape))
        if isUnitType e.Type then
            return HL.Seq(call, unitLit)
        else
            match shapeOfIn env e.Type with
            | IntValue _ as shape -> return convertIntegerRawToShape shape call
            | CharValue -> return convertIntegerRawToShape (IntValue(W16, Unsigned)) call
            | _ -> return call
    }

and private lowerDocumentWorldNative env (e: FSharpExpr) (name: string) (args: FSharpExpr list) : Lowering<HL.Expr> =
    let int64Of a = valueOf env a |> Lowering.map (fun v -> coerceIntExpr W64 v.Expr v.Shape)
    let taggedInt64Of a = int64Of a |> Lowering.map dwTaggedInt
    let isTrueJs (value: HL.Expr) = rawEq value (intLit 5L)
    lowering {
        match name, args with
        | "store64", [ addr; value ] ->
            let! addr = int64Of addr
            let! value = int64Of value
            return HL.Seq(HL.Store(W64, addr, value), intLit 0L)
        | "dwIndexOf", [ source; needle; fromIndex ] ->
            let! source = lower env source
            let! needle = lower env needle
            let! fromIndex = taggedInt64Of fromIndex
            return dwUntagInt (javaScriptValueBuiltin "method_str_indexOf" [ source; needle; fromIndex ])
        | "dwSubstring", [ source; startIndex; endIndex ] ->
            let! source = lower env source
            let! startIndex = taggedInt64Of startIndex
            let! endIndex = taggedInt64Of endIndex
            return javaScriptValueBuiltin "method_str_substring" [ source; startIndex; endIndex ]
        | "dwStringEquals", [ left; right ] ->
            let! left = lower env left
            let! right = lower env right
            return isTrueJs (strEq left right)
        | "dwObjectStringEquals", [ node; propertyName; expected ] ->
            let valueId = freshIdent "dw_object_property"
            let value = HL.Var valueId
            let expectedId = freshIdent "dw_object_expected"
            let! node = lower env node
            let! propertyName = lower env propertyName
            let propertyValue = javaScriptInteropBuiltin "obj_get_by_val" [ node; propertyName ]
            let! expected = lower env expected
            return HL.Let(
                [ valueId ], propertyValue,
                HL.Let(
                    [ expectedId ], expected,
                    HL.IfRawBool(
                        rawEq value (intLit (Js.IR.Types.Tag.Undefined)),
                        intLit 0L,
                        HL.IfRawBool(
                            rawEq value (intLit (Js.IR.Types.Tag.Null)),
                            intLit 0L,
                            isTrueJs (strEq value (HL.Var expectedId))))))
        | ("dwCreateElement" | "dwCreateTextNode" | "dwAppendChild") as customName, rawArgs ->
            let! loweredArgs = rawArgs |> Lowering.mapList (lower env)
            match customNativeLowerer customName loweredArgs with
            | Some expr -> return expr
            | None -> return unsupported (sprintf "custom native intrinsic %s (no customNativeLowerer registered)" customName) e
        // An absent node link is the JS null the DOM surface stores (or undefined, or 0).
        | "dwIsNull", [ node ] ->
            let nodeId = freshIdent "dw_is_null"
            let v = HL.Var nodeId
            let! node = lower env node
            return HL.Let(
                [ nodeId ], node,
                HL.Op(
                    IOr W64,
                    [ rawEq v (intLit (Js.IR.Types.Tag.Null))
                      HL.Op(IOr W64, [ rawEq v (intLit (Js.IR.Types.Tag.Undefined)); rawEq v (intLit 0L) ]) ]))
        // The engine's VM entry points (engine/vm/VmEntry.fs) read their input from a host buffer chain
        // and write their output into one: the host's buffer primitives (shared ABI; small integers in
        // and out, tagged as JS Smis).
        | "hostBufferLength", [ chain ] ->
            let! chain = taggedInt64Of chain
            return dwUntagInt (sharedAbiValue "browser_buffer_length" [ chain ])
        // `length` bytes of the chain from `offset`, as a fresh byte[] (the checked allocator), filled
        // by one host copy; past the chain's end the array stays zero.
        | "hostBufferBytes", [ chain; offset; length ] ->
            let chainId, offsetId, bytesId = freshIdent "host_chain", freshIdent "host_offset", freshIdent "host_bytes"
            let! chain = int64Of chain
            let! offset = int64Of offset
            let! length = int64Of length
            return HL.Let(
                [ chainId ], chain,
                HL.Let(
                    [ offsetId ], offset,
                    HL.Let(
                        [ bytesId ], fsharpFixedArrayAlloc (IntValue(W8, Unsigned)) length,
                        emitIgnored
                            (sharedAbiValue "browser_buffer_copy_bytes"
                                [ dwTaggedInt (HL.Var chainId); HL.Var bytesId; dwTaggedInt (HL.Var offsetId) ])
                            (HL.Var bytesId))))
        | "hostBufferUtf8", [ chain; offset; byteLength ] ->
            let chainId, offsetId, lenId, subId, countId, strId =
                freshIdent "host_chain", freshIdent "host_offset", freshIdent "host_byte_len",
                freshIdent "host_sub", freshIdent "host_char_count", freshIdent "host_str"
            let! chain = int64Of chain
            let! offset = int64Of offset
            let! byteLength = int64Of byteLength
            return HL.Let(
                [ chainId ], chain,
                HL.Let(
                    [ offsetId ], offset,
                    HL.Let(
                        [ lenId ], byteLength,
                        HL.Let(
                            [ subId ],
                            sharedAbiValue "browser_buffer_slice"
                                [ dwTaggedInt (HL.Var chainId); dwTaggedInt (HL.Var offsetId); dwTaggedInt (HL.Var lenId) ],
                            HL.Let(
                                [ countId ], sharedAbiValue "browser_buffer_utf8_len" [ HL.Var subId ],
                                HL.Let(
                                    [ strId ], call "fsharp_string_alloc" [ HL.Var countId ],
                                    emitIgnored
                                        (sharedAbiValue "browser_buffer_copy_utf8"
                                            [ HL.Var subId; HL.Var strId; dwTaggedInt (intLit 0L) ])
                                        (emitIgnored
                                            (sharedAbiValue "browser_buffer_release" [ HL.Var subId ])
                                            (HL.Var strId))))))))
        | "hostBufferUtf16", [ chain; offset; count ] ->
            let chainId, offsetId, countId, strId =
                freshIdent "host_chain", freshIdent "host_offset", freshIdent "host_count", freshIdent "host_str"
            let! chain = int64Of chain
            let! offset = int64Of offset
            let! count = int64Of count
            return HL.Let(
                [ chainId ], chain,
                HL.Let(
                    [ offsetId ], offset,
                    HL.Let(
                        [ countId ], count,
                        HL.Let(
                            [ strId ], call "fsharp_string_alloc" [ dwTaggedInt (HL.Var countId) ],
                            emitIgnored
                                (sharedAbiValue "browser_buffer_copy_utf16"
                                    [ dwTaggedInt (HL.Var chainId); HL.Var strId; dwTaggedInt (HL.Var offsetId) ])
                                (HL.Var strId)))))
        | "hostBuilderBegin", ([] | [ _ ]) -> return dwUntagInt (sharedAbiValue "browser_buffer_builder_begin" [])
        | "hostBuilderCodeUnit", [ builder; codeUnit ] ->
            let! builder = taggedInt64Of builder
            let! codeUnit = taggedInt64Of codeUnit
            return dwUntagInt (sharedAbiValue "browser_buffer_builder_code_unit" [ builder; codeUnit ])
        | "hostBuilderCommit", [ builder ] ->
            let! builder = taggedInt64Of builder
            return dwUntagInt (sharedAbiValue "browser_buffer_builder_commit" [ builder ])
        | "hostBuilderByte", [ builder; value ] ->
            let! builder = taggedInt64Of builder
            let! value = taggedInt64Of value
            return dwUntagInt (sharedAbiValue "browser_buffer_builder_byte" [ builder; value ])
        // The first `count` bytes of a byte[] appended with one host copy (the array is the
        // reference of a bytes block; the host reads it and neither allocates nor collects).
        | "hostBuilderBytes", [ builder; bytes; count ] ->
            let builderId, bytesId = freshIdent "host_builder", freshIdent "host_bytes"
            let! builder = int64Of builder
            let! bytes = lower env bytes
            let builderArg = dwTaggedInt (HL.Var builderId)
            let! count = taggedInt64Of count
            return HL.Let(
                [ builderId ], builder,
                HL.Let(
                    [ bytesId ], bytes,
                    dwUntagInt (sharedAbiValue "browser_buffer_builder_bytes" [ builderArg; HL.Var bytesId; count ])))
        | "hostBuilderAbort", [ builder ] ->
            let! builder = taggedInt64Of builder
            return dwUntagInt (sharedAbiValue "browser_buffer_builder_abort" [ builder ])
        | "hostBufferRelease", [ chain ] ->
            let! chain = taggedInt64Of chain
            return dwUntagInt (sharedAbiValue "browser_buffer_release" [ chain ])
        | "hostQuery", [ chain ] ->
            let! chain = taggedInt64Of chain
            return dwUntagInt (sharedAbiValue "browser_engine_query" [ chain ])
        | "hostMark", [ id ] ->
            let! id = taggedInt64Of id
            return emitIgnored (sharedAbiValue "browser_engine_mark" [ id ]) (intLit 0L)
        | "hostFontShmLength", [ handle ] ->
            let! handle = taggedInt64Of handle
            return dwUntagInt (sharedAbiValue "browser_font_shm_length" [ handle ])
        | "hostFontShmBytes", [ handle; offset; length ] ->
            let handleId, offsetId, bytesId = freshIdent "shm_handle", freshIdent "shm_offset", freshIdent "shm_bytes"
            let! handle = int64Of handle
            let! offset = int64Of offset
            let! length = int64Of length
            return HL.Let(
                [ handleId ], handle,
                HL.Let(
                    [ offsetId ], offset,
                    HL.Let(
                        [ bytesId ], fsharpFixedArrayAlloc (IntValue(W8, Unsigned)) length,
                        emitIgnored
                            (sharedAbiValue "browser_font_shm_copy"
                                [ dwTaggedInt (HL.Var handleId); HL.Var bytesId; dwTaggedInt (HL.Var offsetId) ])
                            (HL.Var bytesId))))
        | "loadDocumentState", ([] | [ _ ]) ->
            // The empty native slot is zero; F# None is a tagged immediate.
            let slot = HL.Op(IAdd W64, [ runtimeBuiltin "CtxPtr" []; intLit Js.IR.RuntimeContextLayout.EmbedderStateRoot ])
            let id = freshIdent "embedder_state"
            return HL.Let([ id ], HL.Load(W32, LoadKind.stated ValueKind.Value, slot),
                HL.IfRawBool(rawEq (HL.Var id) (intLit 0L), lowerOptionNone (), HL.Var id))
        | "storeDocumentState", [ state ] ->
            let slot = HL.Op(IAdd W64, [ runtimeBuiltin "CtxPtr" []; intLit Js.IR.RuntimeContextLayout.EmbedderStateRoot ])
            let id = freshIdent "embedder_state"
            let! state = lower env state
            return HL.Let([ id ], state,
                HL.Seq(
                    HL.Store(W64, slot,
                        HL.IfRawBool(rawEq (HL.Var id) (lowerOptionNone ()), intLit 0L, HL.Var id)),
                    intLit 0L))
        | _ -> return unsupported (sprintf "Native.%s with %d argument(s)" name args.Length) e
    }

and private lowerNewRecord env (e: FSharpExpr) (ty: FSharpType) (args: FSharpExpr list) = lowering {
    if RawOverlay.isOverlayType ty then
        return unsupported "a raw overlay record is not constructed: it is a view of memory obtained from an address (the struct_at intrinsic)" e
    elif isSharedJsObjectRecord ty then
        let fields = ty.TypeDefinition.FSharpFields |> Seq.filter (fun f -> not f.IsStatic) |> List.ofSeq
        if fields.Length <> args.Length then
            return unsupported (sprintf "shared record has %d fields but %d args" fields.Length args.Length) e
        else
            // A JS object whose hidden storage has the record's fixed layout (SHARED RECORDS).
            // The field values, as their slots hold them, are computed first: nothing between
            // the allocation and the stores can collect.
            let layout = sharedRecordLayout ty
            let slotCount = int64 fields.Length + 1L
            let objId = sharedValueIdent "shared_record"
            let obj = HL.Var objId
            let! values =
                Lowering.map2List (fun (field: FSharpField) arg -> lowering {
                    let shape = shapeOfFSharpType (instantiatedFieldType ty field.FieldType)
                    let id = freshIdent "shared_field"
                    let storedId = sharedValueIdent "shared_field_stored"
                    let! value = lower env arg
                    return id, value, storedId, scannedFieldStoredValue shape shape (HL.Var id) }) fields args
            // The first record of the type in this world: set the slots by id, in order, which
            // makes the hidden shape, and keep the shape for the next ones.
            let firstOfType =
                let undefinedLit = intLit (Js.IR.Types.Tag.Undefined)
                let byId =
                    (layout.FieldSlotIds |> List.map (fun id -> hiddenSlotSet obj id undefinedLit))
                    @ [ hiddenSlotSet obj layout.MarkSlotId (intLit layout.Mark) ]
                let remembered =
                    HL.IfRawBool(
                        rawEq (sharedAbiBuiltin "shared_record_layout_remember" [ obj; intLit layout.CacheIndex; intLit layout.MarkSlotId ]) (intLit 0L),
                        throwExn InvalidOperationExceptionChain
                            (stringLit (sprintf "The hidden storage of a %s record could not be given its layout." (sharedRecordEntityKey ty.TypeDefinition))),
                        intLit 0L)
                List.foldBack emitIgnored byId remembered
            let stores =
                (values |> List.mapi (fun i (_, _, storedId, _) -> sharedRecordSlotSet obj i (HL.Var storedId)))
                @ [ sharedRecordSlotSet obj fields.Length (intLit layout.Mark) ]
            let body =
                HL.Let(
                    [ objId ], sharedAbiBuiltin "shared_record_alloc" [ intLit layout.CacheIndex; intLit slotCount; intLit layout.MarkSlotId ],
                    emitIgnored
                        (HL.IfRawBool(rawEq (sharedHeapWord obj Js.QuoteLang.TypedPtr.Offsets.ObjHiddenRef) (intLit 0L), firstOfType, intLit 0L))
                        (List.foldBack emitIgnored stores obj))
            return
                List.foldBack
                    (fun (id, value, storedId, stored) acc -> HL.Let([ id ], value, HL.Let([ storedId ], stored, acc)))
                    values body
    elif ty.HasTypeDefinition && ty.TypeDefinition.IsFSharpExceptionDeclaration then
        return! lowerNewFSharpException env e ty args
    else
        let ent, fields, slotRoots, scanned = recordLayoutOf e ty
        if fields.Length <> args.Length then
            return unsupported (sprintf "record '%s' has %d fields but %d args" (entityName ent) fields.Length args.Length) e
        else
            // THE MASK: derived per SLOT, never guessed (`aggregateSlotOrder`). A two-slot field (inline
            // f64, int64) contributes two NON-root slots; every other field contributes its single slot.
            let inDeclarationOrder = fields |> List.map (fun (slot, _, _) -> slot) |> fun slots -> slots = List.sort slots
            if inDeclarationOrder && not scanned && (fields |> List.exists (fun (_, _, s) -> compactRecordFieldIsTwoSlot s) |> not) then
                // Fast path: no inline float, so field ordinal == slot index and each field is one elem.
                let! elems =
                    Lowering.map2List (fun (_, _, fieldShape) arg -> lowering {
                        let argShape = shapeOf env arg
                        let! value = lower env arg
                        return compactRecordFieldStoredValue fieldShape argShape value }) fields args
                return fsharpRecordNewNamed (entityName ent) elems slotRoots
            else
                return! lowerSlottedAggregate env "recfld" scanned fields args (fun elems ->
                    fsharpRecordNewNamed (entityName ent) elems slotRoots)
}

// Bind each field in declaration order (even when one field uses two slots), then build the
// constructor in physical slot order. Allocate the temp immediately before lowering its field.
and private lowerSlottedAggregate env tempName scanned fields args makeCtor = lowering {
    let! temps =
        Lowering.map2List (fun (slot, _, fieldShape) arg -> lowering {
            let id = freshIdent tempName
            let! value = lower env arg
            return slot, id, value, fieldShape, shapeOf env arg }) fields args
    let elems =
        temps
        |> List.sortBy (fun (slot, _, _, _, _) -> slot)
        |> List.collect (fun (_, id, _, fieldShape, argShape) -> recordFieldStoreSlots scanned fieldShape argShape (HL.Var id))
    return List.foldBack (fun (_, id, v, _, _) acc -> HL.Let([ id ], v, acc)) temps (makeCtor elems)
}

/// `exception ParseFailure of position: int * reason: string`: an exception value (see EXCEPTION
/// VALUES) - [type chain; message] - followed by the declared fields, laid out like a record's
/// from slot 2. A handler's `ParseFailure(p, r)` pattern is the type test on the chain and then
/// field reads.
and private fsharpExceptionLayoutOf (ty: FSharpType) =
    let ent = ty.TypeDefinition
    let fields =
        ent.FSharpFields
        |> Seq.filter (fun f -> not f.IsStatic)
        |> Seq.map (fun f -> f, shapeOfFSharpType (instantiatedFieldType ty f.FieldType))
        |> List.ofSeq
    aggregateSlotOrder 2 fields

and private lowerNewFSharpException env (e: FSharpExpr) (ty: FSharpType) (args: FSharpExpr list) = lowering {
    let ent = ty.TypeDefinition
    let fields, slotRoots, scanned = fsharpExceptionLayoutOf ty
    if fields.Length <> args.Length then
        return unsupported (sprintf "exception '%s' has %d fields but %d args" (entityName ent) fields.Length args.Length) e
    else
        return! lowerSlottedAggregate env "exnfld" scanned fields args (fun elems ->
            // What System.Exception.Message says when no message was given.
            let message = sprintf "Exception of type '%s' was thrown." (entityName ent)
            fsharpRecordNewNamed
                (entityName ent)
                (stringLit (exceptionChainOf ent) :: stringLit message :: elems)
                (true :: true :: slotRoots))
}

and private lowerFieldGet env (e: FSharpExpr) (objOpt: FSharpExpr option) (ty: FSharpType) (field: FSharpField) = lowering {
    match objOpt with
    | None -> return unsupported (sprintf "static field get '%s'" field.Name) e
    | Some target when RawOverlay.isOverlayType ty ->
        let shape = shapeOfFSharpType (instantiatedFieldType ty field.FieldType)
        let layout = RawOverlay.layoutOf (ty.StripAbbreviations().TypeDefinition)
        let! address = lower env target
        return RawOverlay.load shape address layout[field.Name]
    | Some target when isSharedJsObjectRecord ty ->
        let shape = shapeOfFSharpType (instantiatedFieldType ty field.FieldType)
        let! target = lower env target
        return sharedRecordLoad ty field shape target
    | Some target when ty.HasTypeDefinition && ty.TypeDefinition.IsFSharpExceptionDeclaration ->
        let fields, _, scanned = fsharpExceptionLayoutOf ty
        match fields |> List.tryFind (fun (_, f, _) -> f.Name = field.Name) with
        | None -> return unsupported (sprintf "unknown exception field '%s'" field.Name) e
        | Some(slot, _, fieldShape) ->
            let! target = lower env target
            return recordFieldLoad scanned fieldShape false target slot
    | Some target ->
        let _, fields, _, scanned = recordLayoutOf e ty
        match fields |> List.tryFind (fun (_, f, _) -> f.Name = field.Name) with
        | None -> return unsupported (sprintf "unknown record field '%s'" field.Name) e
        | Some(slot, f, fieldShape) ->
            // A class instance is allocated zeroed and then written by its constructor, so
            // NONE of its fields is immutable in the sense the load instruction means.
            let isMutable = f.IsMutable || not ty.TypeDefinition.IsFSharpRecord
            let! target = lower env target
            return recordFieldLoad scanned fieldShape isMutable target slot
}

and private lowerFieldSet env (e: FSharpExpr) (objOpt: FSharpExpr option) (ty: FSharpType) (field: FSharpField) (value: FSharpExpr) = lowering {
    match objOpt with
    | None -> return unsupported (sprintf "static field set '%s'" field.Name) e
    | Some target when RawOverlay.isOverlayType ty ->
        let shape = shapeOfFSharpType (instantiatedFieldType ty field.FieldType)
        let layout = RawOverlay.layoutOf (ty.StripAbbreviations().TypeDefinition)
        let! address = lower env target
        let! value = lower env value
        return HL.Seq(RawOverlay.store shape address layout[field.Name] value, unitLit)
    | Some target when isSharedJsObjectRecord ty ->
        let shape = shapeOfFSharpType (instantiatedFieldType ty field.FieldType)
        let! target = lower env target
        let! value = lower env value
        return HL.Seq(sharedRecordStore ty field shape target value, unitLit)
    | Some target ->
        let _, fields, _, scanned = recordLayoutOf e ty
        match fields |> List.tryFind (fun (_, f, _) -> f.Name = field.Name) with
        | None -> return unsupported (sprintf "unknown record field '%s'" field.Name) e
        | Some(slot, _, fieldShape) ->
            let valueShape = shapeOf env value
            let! value = lower env value
            if scanned then
                let stored = scannedFieldStoredValue fieldShape valueShape value
                let! target = lower env target
                return HL.Seq(scannedFieldSet target (int64 slot) stored, unitLit)
            elif compactRecordFieldIsTwoSlot fieldShape then
                let bits = twoSlotFieldBits fieldShape valueShape value
                let! target = lower env target
                return HL.Seq(compactRecordTwoSlotSet target (int64 slot) bits, unitLit)
            else
                let stored = compactRecordFieldStoredValue fieldShape valueShape value
                let! target = lower env target
                return HL.Seq(compactRecordFieldSet fieldShape target (int64 slot) stored, unitLit)
}

// ---------------------------------------------------------------------------
// Unions. Slot 0 is ALWAYS the tag and is never a root; case field i lives at slot i+1.
// list / option / result have dedicated representations and are routed away from the
// generic union path.
// ---------------------------------------------------------------------------

and private unionEntityOf (e: FSharpExpr) (ty: FSharpType) =
    if not ty.HasTypeDefinition then
        unsupported "union type has no definition" e |> ignore
    ty.TypeDefinition

and private unionCaseTag (ent: FSharpEntity) (case: FSharpUnionCase) =
    ent.UnionCases
    |> Seq.tryFindIndex (fun c -> c.Name = case.Name)
    |> Option.map int64
    |> Option.defaultWith (fun () -> failwithf "typed-lower: union case '%s' not found in '%s'" case.Name (entityName ent))

and private lowerNewUnionCase env (e: FSharpExpr) (ty: FSharpType) (case: FSharpUnionCase) (args: FSharpExpr list) = lowering {
    let ent = unionEntityOf e ty
    let elemTyOf i =
        ty.GenericArguments |> Seq.tryItem i |> Option.map shapeOfFSharpType |> Option.defaultValue UnknownValue
    match entityName ent, case.Name, args with
    // F# list: `x :: xs` and `[]` are NOT generic union cases.
    // (`::` reports Name = "op_ColonColon" here, not "Cons".)
    | ListEntity, ("Cons" | "op_ColonColon"), [ head; tail ] ->
        let! head = lower env head
        let! tail = lower env tail
        return listConsWithHeadShape head tail (elemTyOf 0)
    | ListEntity, ("Empty" | "op_Nil"), [] -> return listNilValue
    | ListEntity, name, _ -> return unsupported (sprintf "F# list case '%s'" name) e

    // F# option: __FSharpOption, with an immediate-nullary fast path for None.
    | (OptionEntity | ValueOptionEntity), "None", []
    | (OptionEntity | ValueOptionEntity), "ValueNone", [] -> return lowerOptionNone ()
    | (OptionEntity | ValueOptionEntity), "Some", [ value ]
    | (OptionEntity | ValueOptionEntity), "ValueSome", [ value ] ->
        let shape = elemTyOf 0
        let! value = lower env value
        return lowerOptionSome shape value
    | (OptionEntity | ValueOptionEntity), name, _ -> return unsupported (sprintf "F# option case '%s'" name) e

    | ResultEntity, "Ok", [ value ] ->
        let shape = elemTyOf 0
        let! value = lower env value
        return lowerResultCase "Ok" 0L shape value
    | ResultEntity, "Error", [ value ] ->
        let shape = elemTyOf 1
        let! value = lower env value
        return lowerResultCase "Error" 1L shape value
    | ResultEntity, name, _ -> return unsupported (sprintf "F# result case '%s'" name) e

    | _ ->
        let tag = unionCaseTag ent case
        let caseFields = case.Fields |> List.ofSeq
        if caseFields.Length <> args.Length then
            return unsupported (sprintf "union case '%s' has %d fields but %d args" case.Name caseFields.Length args.Length) e
        elif caseFields.IsEmpty then
            return intLit (smi tag)
        else
            // Same layout rules as a record (see `unionCaseLayoutOf`): a raw slot per integer /
            // enum / char / bool field, two per int64 or inline f64, a reference otherwise. The
            // field values are bound in source order and the slot list is built in slot order.
            let fields, slotRoots, scanned = unionCaseLayoutOf ty case
            return! lowerSlottedAggregate env "unionfld" scanned fields args (fun elems ->
                fsharpUnionNewNamed (entityName ent) case.Name (intLit (smi tag) :: elems) slotRoots)
}

and private lowerUnionCaseTest env (e: FSharpExpr) (target: FSharpExpr) (ty: FSharpType) (case: FSharpUnionCase) = lowering {
    let ent = unionEntityOf e ty
    let! value = lower env target
    match entityName ent, case.Name with
    // The empty list is the immediate 0; a cons cell is a heap reference.
    | ListEntity, ("Empty" | "op_Nil") -> return rawEq value listNilValue
    | ListEntity, ("Cons" | "op_ColonColon") -> return rawNe value listNilValue
    | (OptionEntity | ValueOptionEntity), ("None" | "ValueNone") ->
        return rawEq value (intLit (smi 0L))
    | (OptionEntity | ValueOptionEntity), ("Some" | "ValueSome") ->
        return rawEq (compactUnionTag value) (intLit (smi 1L))
    | ResultEntity, "Ok" -> return rawEq (compactUnionTag value) (intLit (smi 0L))
    | ResultEntity, "Error" -> return rawEq (compactUnionTag value) (intLit (smi 1L))
    | _ ->
        let tag = unionCaseTag ent case
        if Seq.isEmpty case.Fields then
            // A nullary case IS the immediate smi, so no tag load is needed.
            return rawEq value (intLit (smi tag))
        else
            return rawEq (compactUnionTag value) (intLit (smi tag))
}

and private lowerUnionCaseGet env (e: FSharpExpr) (target: FSharpExpr) (ty: FSharpType) (case: FSharpUnionCase) (field: FSharpField) = lowering {
    let ent = unionEntityOf e ty
    let! value = lower env target
    let elemTyOf i =
        ty.GenericArguments |> Seq.tryItem i |> Option.map shapeOfFSharpType |> Option.defaultValue UnknownValue
    match entityName ent, field.Name with
    | ListEntity, "Head" -> return listHeadValueForShape (elemTyOf 0) value
    | ListEntity, "Tail" -> return listTailUnchecked value
    | ListEntity, name -> return unsupported (sprintf "F# list field '%s'" name) e
    | (OptionEntity | ValueOptionEntity), _ ->
        return slottedOptionGet (elemTyOf 0) value
    | ResultEntity, _ ->
        let payload = if case.Name = "Error" then elemTyOf 1 else elemTyOf 0
        return aggregateSlotLoadExprForShape payload (compactUnionField value 0)
    | _ ->
        let caseFields = case.Fields |> List.ofSeq
        match caseFields |> List.tryFindIndex (fun f -> f.Name = field.Name) with
        | None -> return unsupported (sprintf "unknown union field '%s.%s'" case.Name field.Name) e
        | Some index ->
            let fields, _, scanned = unionCaseLayoutOf ty case
            let slot, _, fieldShape = fields[index]
            return recordFieldLoad scanned fieldShape false value slot
}

and private lowerUnionCaseTag env (e: FSharpExpr) (target: FSharpExpr) (ty: FSharpType) = lowering {
    let _ = unionEntityOf e ty
    // The stored tag is SMI-tagged; the node's type is a plain int.
    let! target = lower env target
    return untagIntFromHiddenSlot W32 Signed (compactUnionTag target)
}

and private nodeKindName (e: FSharpExpr) =
    match e with
    | NewRecord _ -> "NewRecord"
    | FSharpFieldGet _ -> "FSharpFieldGet"
    | FSharpFieldSet _ -> "FSharpFieldSet"
    | NewUnionCase _ -> "NewUnionCase"
    | UnionCaseGet _ -> "UnionCaseGet"
    | UnionCaseTest _ -> "UnionCaseTest"
    | UnionCaseTag _ -> "UnionCaseTag"
    | UnionCaseSet _ -> "UnionCaseSet"
    | DecisionTree _ -> "DecisionTree"
    | DecisionTreeSuccess _ -> "DecisionTreeSuccess"
    | LetRec _ -> "LetRec"
    | NewObject _ -> "NewObject"
    | NewArray _ -> "NewArray"
    | TryWith _ -> "TryWith"
    | TryFinally _ -> "TryFinally"
    | FastIntegerForLoop _ -> "FastIntegerForLoop"
    | ObjectExpr _ -> "ObjectExpr"
    | TraitCall _ -> "TraitCall"
    | ILAsm _ -> "ILAsm"
    | AddressOf _ -> "AddressOf"
    | AddressSet _ -> "AddressSet"
    | Quote _ -> "Quote"
    | Application _ -> "Application"
    | Call _ -> "Call"
    | Const _ -> "Const"
    | Value _ -> "Value"
    | ValueSet _ -> "ValueSet"
    | Let _ -> "Let"
    | Sequential _ -> "Sequential"
    | IfThenElse _ -> "IfThenElse"
    | Lambda _ -> "Lambda"
    | WhileLoop _ -> "WhileLoop"
    | Coerce _ -> "Coerce"
    | TypeLambda _ -> "TypeLambda"
    | NewDelegate _ -> "NewDelegate"
    | NewAnonRecord _ -> "NewAnonRecord"
    | AnonRecordGet _ -> "AnonRecordGet"
    | TupleGet _ -> "TupleGet"
    | NewTuple _ -> "NewTuple"
    | BaseValue _ -> "BaseValue"
    | ThisValue _ -> "ThisValue"
    | DefaultValue _ -> "DefaultValue"
    | TypeTest(ty, inner) ->
        sprintf "TypeTest of a '%s' against '%s'"
            ((stripWrappers inner).Type.Format FSharpDisplayContext.Empty)
            (ty.Format FSharpDisplayContext.Empty)
    | ILFieldGet _ -> "ILFieldGet"
    | ILFieldSet _ -> "ILFieldSet"
    | UnionCaseSet _ -> "UnionCaseSet"
    | _ -> "unknown-node"

and private lowerConst env (value: obj) (ty: FSharpType) (e: FSharpExpr) : HL.Expr =
    match value with
    | null -> unitLit
    | :? bool as b -> intLit (if b then 1L else 0L)
    | :? int8 as v -> intLit (int64 v)
    | :? uint8 as v -> intLit (int64 v)
    | :? int16 as v -> intLit (int64 v)
    | :? uint16 as v -> intLit (int64 v)
    | :? int32 as v -> intLit (int64 v)
    | :? uint32 as v -> intLit (int64 v)
    | :? int64 as v -> intLit v
    | :? uint64 as v -> intLit (int64 v)
    | :? char as v -> intLit (int64 v)
    | :? string as v -> stringLit v
    // F# compiles a literal array of a primitive type to a constant blob, and FCS hands it over
    // as ONE Const of array type. It is the same value as the NewArray it was written as.
    | :? (byte[]) as bytes ->
        fsharpBuiltin "fsharp_byte_array_new" (bytes |> Array.map (fun b -> intLit (int64 b)) |> List.ofArray)
    | :? System.Array as items when (items.Rank = 1 && items.GetType().GetElementType().IsPrimitive) ->
        let elemShape = arrayElementShape (shapeOfIn env ty)
        let elems =
            [ for item in items ->
                match item with
                | :? bool as b -> intLit (if b then 1L else 0L)
                | :? char as c -> intLit (int64 c)
                | :? double as d -> floatLit d
                | :? single as f -> floatLit (double f)
                | :? uint64 as u -> intLit (int64 u)
                | other -> intLit (System.Convert.ToInt64 other) ]
        fsharpArrayNewWithMask
            (elems |> List.map (aggregateSlotExprForShape elemShape))
            (List.replicate elems.Length (aggregateSlotIsGcRoot elemShape))
    // A float LITERAL has to be in the same representation as every other float. With the
    // raw-float intrinsics on, that is RAW BITS - `HL.Lit(HL.LFloat v)` is the boxed heap value,
    // and feeding it to a raw-bits instruction is a miscompile (boxmodel came out 24000000
    // instead of 6323221539). The legacy front-end has always keyed this off the flag
    // (lowerResolvedFSharpFloatConstant); this is the same decision, in the same place.
    | :? double as v -> floatLit v
    | :? single as v -> floatLit (double v)
    | _ ->
        // unit arrives as a null/Unit const; anything else is a genuine gap
        if (shapeOfIn env ty) = int32Shape then unitLit
        else unsupported (sprintf "constant of type %O" (value.GetType())) e

/// An expression's shape. Wrappers that do not change the VALUE REPRESENTATION are stripped
/// first: `lower` strips them too, so taking the type off the unstripped node would describe a
/// value nobody emitted (`set [...]` coerces its list argument to `seq`, and reading the shape
/// off the Coerce would claim a resize-array where a cons list was emitted).
and private shapeOfIn (env: Env) (ty: FSharpType) = shapeOfFSharpType (instantiate env ty)

/// The identifier a source variable `v` (a parameter, a `let`, a pattern or loop variable) is bound
/// to: fresh, stating the kind of a value of `v`'s type, and entered in `env.Vars`.
and private bindSourceValue (env: Env) (v: FSharpMemberOrFunctionOrValue) : Ident.Ident =
    let id = freshOfShape v.CompiledName (shapeOfIn env v.FullType)
    bindData env v id
    id

/// Recognize `let opt = <direct option/voption expr> in match opt with | Some x -> a | None -> b`
/// and lower directly to `IfRawBool` / `Let` without allocating `__FSharpOption`.
/// Fires only when `opt` has no other uses and each arm appears at most once (zero duplication).
and private tryLowerImmediateOptionMatch (env: Env) (v: FSharpMemberOrFunctionOrValue) (bind: FSharpExpr) (body: FSharpExpr) : Lowering<HL.Expr> option =
    if v.IsMutable || env.Cells.Contains v || env.SpanItemRefs.ContainsKey v then None
    else
    let vTy = (instantiate env v.FullType).StripAbbreviations()
    let isOpt =
        vTy.HasTypeDefinition
        && (let name = entityName vTy.TypeDefinition in name = OptionEntity || name = ValueOptionEntity)
    if not isOpt then None
    else
    match stripDebugPoints body with
    | DecisionTree(dt, targets) when targets.Length = 2 ->
        match stripDebugPoints dt with
        | IfThenElse(test, thenDt, elseDt) ->
            let testCase =
                match stripDebugPoints test with
                | UnionCaseTest(target, _, case) ->
                    match stripDebugPoints target with
                    | Value tv when tv = v ->
                        match case.Name with
                        | "Some" | "ValueSome" -> Some true
                        | "None" | "ValueNone" -> Some false
                        | _ -> None
                    | _ -> None
                | _ -> None
            match testCase with
            | None -> None
            | Some isSomeTest ->
                let someDt, noneDt = if isSomeTest then thenDt, elseDt else elseDt, thenDt
                let someEdge =
                    match stripDebugPoints someDt with
                    | DecisionTreeSuccess(someIdx, []) -> Some(someIdx, false)
                    | DecisionTreeSuccess(someIdx, [ arg ]) ->
                        match stripDebugPoints arg with
                        | UnionCaseGet(target, _, _, _) ->
                            match stripDebugPoints target with
                            | Value gv when gv = v -> Some(someIdx, true)
                            | _ -> None
                        | _ -> None
                    | _ -> None
                let noneEdge =
                    match stripDebugPoints noneDt with
                    | DecisionTreeSuccess(noneIdx, []) -> Some noneIdx
                    | _ -> None
                match someEdge, noneEdge with
                | Some(someIdx, hasPayload), Some noneIdx
                    when someIdx <> noneIdx && someIdx >= 0 && someIdx < 2 && noneIdx >= 0 && noneIdx < 2 ->
                    let someBindings, someBody = targets[someIdx]
                    let noneBindings, noneBody = targets[noneIdx]
                    let expectedSomeArity = if hasPayload then 1 else 0
                    if someBindings.Length <> expectedSomeArity
                       || noneBindings.Length <> 0
                       || usesValue v someBody
                       || usesValue v noneBody then None
                    else
                        match tryClassifyImmediateOptRhs env bind with
                        | Some(optRhs, someCount, noneCount) when someCount <= 1 && noneCount <= 1 ->
                            let rec lowerOpt optEnv node = lowering {
                                match node with
                                | OptNone -> return! lower optEnv noneBody
                                | OptSome payload ->
                                    let! loweredPayload = lower optEnv payload
                                    match someBindings with
                                    | [ x ] ->
                                        let xId = bindSourceValue optEnv x
                                        let! loweredSome = lower optEnv someBody
                                        return HL.Let([ xId ], loweredPayload, loweredSome)
                                    | _ ->
                                        let! loweredSome = lower optEnv someBody
                                        return emitIgnored loweredPayload loweredSome
                                | OptIf(cond, thn, els) ->
                                    let! loweredCond = lower optEnv cond
                                    let! loweredThn = lowerOpt optEnv thn
                                    let! loweredEls = lowerOpt optEnv els
                                    return fsharpBoolIf loweredCond loweredThn loweredEls
                                | OptLet(tv, tRhs, inner) ->
                                    let! loweredRhs = lower optEnv tRhs
                                    let tvId = bindSourceValue optEnv tv
                                    let! loweredInner = lowerOpt optEnv inner
                                    return HL.Let([ tvId ], loweredRhs, loweredInner)
                            }
                            Some(lowerOpt env optRhs)
                        | _ -> None
                | _ -> None
        | _ -> None
    | _ -> None

and private shapeOf (env: Env) (e: FSharpExpr) =
    if isSeqOfNonListCollection env e then shapeOfIn env e.Type else
    let inner = stripWrappers e
    // FCS can label the synthetic inner nodes of `f x a b` with the type of
    // the NEXT ARGUMENT, not the function returned by `f x`. Recover the
    // declared result of the Call, dropping one arrow for each argument of
    // the subsequent Applications. Keep stages separate: a unary closure can run
    // effects before producing the next one. Logical arrows are not arities.
    let remainingFunction applied (source: FSharpType) =
        let mutable ty = (instantiate env source).StripAbbreviations()
        let mutable remaining = applied
        while remaining > 0 && ty.IsFunctionType do
            ty <- ty.GenericArguments[1].StripAbbreviations()
            remaining <- remaining - 1
        if ty.IsFunctionType then ValueSome ty else ValueNone
    let rec storedFunctionType applied expr =
        match expr with
        | Application(fn, _, args) -> storedFunctionType (applied + args.Length) (stripWrappers fn)
        | Call(None, v, _, _, []) when env.TopValues.ContainsKey(topKey v) ->
            remainingFunction applied v.FullType
        | Call(receiver, getter, _, _, _) when isPropertyGetter getter ->
            let declared = getter.ReturnParameter.Type
            let result =
                match receiver with
                | Some obj -> instantiatedFieldType (instantiate env obj.Type) declared
                | None -> declared
            remainingFunction applied result
        // The same synthetic types occur for callbacks.[i] a b. GetArray's
        // element type survives even when the inner Call reports the type of a.
        | Call(None, v, _, [elem], [_; _]) when
            v.DeclaringEntity |> Option.bind (fun ent -> SymbolKeys.tryFind ent.FullName v.CompiledName)
            = Some SymbolKeys.GetArray ->
            remainingFunction applied elem
        | Call(_, m, ownerArgs, methodArgs, _) when env.TopFunctions.ContainsKey(topKey m) ->
            // The Call already consumed the declared parameter groups. Its
            // result can itself be a multi-argument closure, e.g. a partial
            // application selected by a match in the function body.
            let declared = m.ReturnParameter.Type
            let result =
                if m.GenericParameters.Count = 0 then declared
                else
                    let args = (ownerArgs @ methodArgs) |> List.map (instantiate env)
                    declared.Instantiate(List.zip (List.ofSeq m.GenericParameters) args)
            remainingFunction applied result
        | _ -> ValueNone
    match storedFunctionType 0 inner with
    | ValueSome ty -> shapeOfFSharpType ty
    | ValueNone -> shapeOfIn env inner.Type

/// A seq-typed value is represented as a list, but an array-backed collection is not.
/// Converting it eagerly would also discard subsequent mutations through the original array.
and private isArrayToSeqCoercion (env: Env) (e: FSharpExpr) =
    match stripDebugPoints e with
    | Coerce(ty, inner) ->
        match shapeOfIn env ty, shapeOfIn env (stripWrappers inner).Type with
        | ListValue _, (ArrayValue _ | JsArrayValue _ | ResizeArrayValue _) -> true
        | _ -> false
    | _ -> false

/// Only use for a source whose concrete representation is consumed by the selected emitter.
and private immediateSequenceValue env (e: FSharpExpr) =
    if isArrayToSeqCoercion env e then valueOf env (stripWrappers e)
    else valueOf env e

/// Is `e` a tree or hash table widened to `seq`? A value whose static type is `seq` is a cons list
/// (see `shapeOfFSharpType`), and these are not, so the widening is a conversion.
and private isSeqOfNonListCollection (env: Env) (e: FSharpExpr) =
    match e with
    | Coerce(ty, inner) ->
        match shapeOfIn env ty, shapeOfIn env (stripWrappers inner).Type with
        | ListValue _, (TypedMapValue _ | TypedSetValue _ | DictionaryValue _ | HashSetValue _) -> true
        | ListValue _, shape when (sortedSetElementShape shape).IsSome -> true
        | _ -> false
    | _ -> false

/// An already-lowered value: HL expression + the checker's shape for it. This is the currency of
/// every emitter in LayoutIntrinsics, and the typed front-end can mint it exactly.
and private valueOf env (e: FSharpExpr) : Lowering<LoweredExpr> =
    lower env e |> Lowering.map (fun expr -> { Expr = expr; Shape = shapeOf env e })

/// The Applier for a function ARGUMENT of a higher-order intrinsic (List.map's `f`).
///
/// A literal lambda is INLINED - its parameters are bound to the already-lowered arguments the
/// emitter hands us - so the emitted loop body is the same shape as the legacy front-end's.
/// Anything else is a function value and is called generically.
and private composeParts (fnExpr: FSharpExpr) : (FSharpExpr * FSharpExpr) option =
    // `f >> g` -> Some(f, g); `g << f` -> Some(f, g). The applied function is always (fun x -> g (f x)).
    match stripWrappers fnExpr with
    | Call(_, mfv, _, _, [ a; b ]) ->
        let entity =
            try match mfv.DeclaringEntity with Some ent -> ent.FullName | None -> ""
            with _ -> ""
        match SymbolKeys.tryFind entity mfv.CompiledName with
        | Some SymbolKeys.OpComposeRight -> Some(a, b)
        | Some SymbolKeys.OpComposeLeft -> Some(b, a)
        | _ -> None
    | _ -> None

and private applierOf env (fnExpr: FSharpExpr) : Applier =
    composedApplier composeParts (leafApplier env) fnExpr

and private leafApplier env (fnExpr: FSharpExpr) : Applier =
    fun _ (args: LoweredExpr list) -> lowering {
        // See through FCS's `let action = fun ... in Iterate(action, xs)` indirection to the
        // lambda itself, so it is inlined here rather than called as a closure - AND through a
        // PARTIAL APPLICATION of a curried local function, `List.sumBy (score available)`, whose
        // already-applied arguments must join the inliner's argument list: `score available elem`
        // is a full application of the curried chain, and the chain is flattened to one n-ary
        // function. Without this the partial application lowered to an HL.PlainClosureCall of the
        // arity-2 function with ONE argument - an arity mismatch in HL is not an error, it is a
        // wrong number, and the captured argument read as 0.
        let rec headAndAppliedArgs e (applied: FSharpExpr list) =
            match stripWrappers e with
            | Application(f, _, appliedArgs) -> headAndAppliedArgs f (appliedArgs @ applied)
            | head -> head, applied
        let head, appliedArgs = headAndAppliedArgs fnExpr []
        match head with
        | Value v when env.InlineLambdas.ContainsKey v ->
            let entry = env.InlineLambdas[v]
            let! prefix = Lowering.mapList (valueOf env) appliedArgs
            match! betaReduceInlineEntry env entry (prefix @ args) with
            | Some lowered -> return lowered
            | None ->
                let! fn = valueOf env fnExpr
                return lowerApplyLoweredFunctionValue () fn args
        | _ ->
        let inlineTarget =
            match head with
            | Value v ->
                match env.Lambdas.TryGetValue v with
                | true, (lambda, _) -> Some lambda
                | _ -> None
            | Lambda _ -> Some head
            | _ -> None
        // Only an inlinable head justifies lowering the applied arguments here; otherwise the
        // whole expression goes to the function-value path below, unlowered and untouched.
        let! fnExpr, args =
            match inlineTarget with
            | Some lambda -> Lowering.mapList (valueOf env) appliedArgs |> Lowering.map (fun prefix -> lambda, prefix @ args)
            | None -> Lowering.result (fnExpr, args)
        // Consume exactly `args.Length` parameters, stepping over the bindings FCS interleaves
        // between the lambdas of a curried, tuple-parameter function (see `hasFurtherLambda`).
        // Each step becomes a Let, in source order, so the inlined body is
        //     let acc = <arg0> in let arg00 = acc.Item1 in ... let elem = <arg1> in ... body
        // which is exactly what applying the chain to both arguments means.
        let rec peel (steps: (Ident.Ident * HL.Expr) list) (remaining: LoweredExpr list) e = lowering {
            match stripWrappers e, remaining with
            | Lambda(p, body), (arg: LoweredExpr) :: rest ->
                let id = bindSourceValue env p
                return! peel ((id, arg.Expr) :: steps) rest body
            | Let((v, bind, _), body), (_ :: _) ->
                let! bound = lower env bind
                let id = bindSourceValue env v
                return! peel ((id, bound) :: steps) remaining body
            // Every argument is consumed. What is left is the VALUE of the application - which
            // may itself be a lambda (`List.map (fun k -> fun x -> x * k) ks`, a curried function
            // applied to its first argument): it is lowered as the closure it is, capturing the
            // parameters bound above. (Handing the whole chain to the function-value path instead
            // flattened it into one n-ary function and then called it with fewer arguments.)
            | body, [] -> return Some(steps, body)
            | _, _ -> return None }
        match! (if args.IsEmpty then Lowering.result None else peel [] args fnExpr) with
        | Some(steps, body) ->
            let! bodyExpr = lower env body
            return { Expr = List.fold (fun acc (id, value) -> HL.Let([ id ], value, acc)) bodyExpr steps
                     Shape = shapeOf env body }
        | None ->
            let! fn = valueOf env fnExpr
            match fn.Shape with
            | FunctionValue _ ->
                let parameters, result = flattenCurriedFunctionShape fn.Shape
                if not args.IsEmpty && args.Length <= parameters.Length then
                    let remaining = List.skip args.Length parameters
                    let shape = if remaining.IsEmpty then result else FunctionValue(remaining, result)
                    let known = knownFunctionArity env fnExpr
                    let call =
                        if parameters.Length > 1 && known <> Some args.Length then
                            applyFunctionValue env known fn args
                        else
                            let adapted = List.map2 adaptCallArgumentForParamShape (List.take args.Length parameters) args
                            // A local function defined by name is called directly; anything else
                            // is a closure value.
                            if known.IsSome then HL.PlainClosureCall(fn.Expr, adapted)
                            else closureValueCall shape fn.Expr adapted
                    return { Expr = call; Shape = shape }
                else return lowerApplyLoweredFunctionValue () fn args
            | _ -> return lowerApplyLoweredFunctionValue () fn args }

/// The identifier of the specialization of `mfv` at `typeArgs`, minting (and queueing) it if this
/// instantiation has not been seen. `typeArgs` are the call site's, so they are instantiated
/// through the CALLER's substitution first - that is what composes correctly when a generic
/// function calls another generic function.
and private specializationIdent env (e: FSharpExpr) (mfv: FSharpMemberOrFunctionOrValue) (typeArgs: FSharpType list) =
    specializationIdentKnown env e mfv typeArgs []

/// KNOWN ARGUMENT TYPES. A specialization in which some parameters are known to hold a value of
/// exactly one type: a type test of such a parameter is decided when it is lowered. This runtime
/// carries no type identity on records and unions, so `match (other: obj) with :? T as o` cannot be
/// tested at run time; but the calls the lowering generates itself - a user-defined Equals called
/// from structural equality, where both operands are of the key's type - know the answer.
and private specializationIdentKnown env (e: FSharpExpr) (mfv: FSharpMemberOrFunctionOrValue) (typeArgs: FSharpType list) (known: (int * FSharpType) list) =
    let key0 = topKey mfv
    let ps, body = env.TopFunctions[key0]
    let genericParams = mfv.GenericParameters |> List.ofSeq
    let concreteArgs = typeArgs |> List.map (instantiate env)

    if genericParams.Length <> concreteArgs.Length then
        failwithf
            "typed-lower: '%s' has %d generic parameters but the call site supplies %d type arguments at %s(%d,%d)"
            mfv.FullName genericParams.Length concreteArgs.Length
            e.Range.FileName e.Range.StartLine e.Range.StartColumn

    for ty in concreteArgs do
        if (ty.StripAbbreviations()).IsGenericParameter then
            // Lowering a generic body at a type variable would put UnknownValue in aggregate
            // slots, whose GC-root bit is set - i.e. raw ints traced as pointers. Never guess.
            failwithf
                "typed-lower: call to '%s' at %s(%d,%d) is still generic after substitution (type argument '%s') - cannot monomorphise"
                mfv.FullName e.Range.FileName e.Range.StartLine e.Range.StartColumn
                (ty.Format FSharpDisplayContext.Empty)

    let inst = List.zip genericParams concreteArgs
    let key =
        (concreteArgs |> List.map typeKey |> String.concat ",")
        + (if known.IsEmpty then "" else "|known:" + (known |> List.map (fun (i, t) -> sprintf "%d=%s" i (typeKey t)) |> String.concat ";"))
    match env.Specializations.TryGetValue((key0, key)) with
    | true, spec -> spec.Ident
    | _ ->
        let suffix =
            if key = "" then ""
            else sprintf "__%08X" (uint32 (SymbolName.fnv1a64 key))
        // FullName does not identify a binding: a property's getter and setter share it, and so
        // do the overloads of a method. Two specializations with one identifier are ONE function
        // to HighLang (the later definition wins, silently), so the name is made unique here.
        let baseName = mfv.FullName.Replace(".", "_") + suffix
        let mutable name = baseName
        let mutable n = 1
        while not (env.SpecNames.Add name) do
            n <- n + 1
            name <- sprintf "%s__%d" baseName n
        let spec =
            { Key = key0
              Mfv = mfv
              Params = ps
              Body = body
              Inst = inst
              KnownParams = known
              Ident = Js.IR.Ident.src name }
        env.Specializations[(key0, key)] <- spec
        env.Pending.Enqueue spec
        if Environment.GetEnvironmentVariable "JS_FSHARP_TYPED_TRACE_SPECS" = "1" then
            eprintfn "[typed-spec] %s <%s>" mfv.FullName key
        spec.Ident

/// The interop module is an explicit language boundary. Its Value is an erased JS word;
/// the nominal F# reference shape keeps heap-valued words in the normal root sets.
and private lowerJsInterop env (e: FSharpExpr) (mfv: FSharpMemberOrFunctionOrValue) (args: FSharpExpr list) : Lowering<HL.Expr> =
    let js name values = javaScriptInteropBuiltin name values
    let jsValue name values = javaScriptValueBuiltin name values
    let jsTrue x = rawEq x (intLit 5L)
    let intBits x =
        Lowering.map (fun value -> coerceIntExpr W64 value.Expr value.Shape) (valueOf env x)
    let numberOfInt x =
        Lowering.map (fun bits -> js "num_from_f64_bits" [ Ops.op(Ops.FSharpIntToFloat64(W64, false), [ bits ]) ]) (intBits x)
    let toInt value =
        let number = jsValue "js_bitor" [ value; intLit (smi 0L) ]
        js "number_to_int_raw" [ number ]
    let genericType () =
        let tys =
            match stripDebugPoints e with
            | Call(_, _, a, b, _) -> a @ b
            | CallWithWitnesses(_, _, a, b, _, _) -> a @ b
            | _ -> []
        match tys |> List.map (instantiate env) with
        | [ ty ] when isSharedJsObjectRecord ty -> ty
        | _ ->
            unsupported "JsInterop shared conversion requires a concrete SharedJsObject record type" e |> ignore
            failwith "unreachable"
    let unitArg body =
        lowering {
            match args with
            | [] -> return body
            | [ arg ] ->
                let! value = lower env arg
                return emitIgnored value body
            | _ -> return unsupported "JsInterop intrinsic unit argument" e
        }
    lowering {
        match mfv.CompiledName, args with
        | "ofShared", [ value ] ->
            genericType () |> ignore
            return! lower env value
        | "tryShared", [ value ] ->
            // A plain JS object with hidden storage whose slot N is the type's mark (SHARED
            // RECORDS): a heap reference, object tag, hidden word set, storage with room for
            // slot N.
            let ty = genericType ()
            let layout = sharedRecordLayout ty
            let markIndex = layout.Fields.Length
            let! lowered = lower env value
            let valueId, storageId, slotsId = sharedValueIdent "shared_checked_value", sharedValueIdent "shared_storage", sharedValueIdent "shared_slots"
            let candidate, storage, slots = HL.Var valueId, HL.Var storageId, HL.Var slotsId
            let none = lowerOptionNone ()
            let isHeapReference (v: HL.Expr) =
                HL.Op(IAnd W64, [ rawEq (HL.Op(IAnd W64, [ v; intLit 7L ])) (intLit 0L); rawNe v (intLit 0L) ])
            let tagOf (v: HL.Expr) =
                HL.Load(W8, LoadKind.stated ValueKind.Int, HL.Op(IAdd W64, [ HL.HeapBase; v ]))
            let objectTag = 2L
            let capacity =
                HL.Op(IAnd W64,
                    [ HL.Op(IShrU W64, [ HL.Load(W32, LoadKind.stated ValueKind.Int, HL.Op(IAdd W64, [ HL.HeapBase; slots ]))
                                         intLit Js.QuoteLang.TypedPtr.Offsets.PropsArrayCapShift ])
                      intLit 0xFFFFL ])
            let markMatches =
                HL.IfRawBool(
                    HL.Op(ICmpU(W64, Gt), [ capacity; intLit (int64 markIndex) ]),
                    HL.IfRawBool(
                        rawEq (sharedHeapWord slots (sharedSlotOffset markIndex)) (intLit layout.Mark),
                        lowerOptionSome (shapeOfFSharpType ty) candidate,
                        none),
                    none)
            return HL.Let([ valueId ], lowered,
                HL.IfRawBool(
                    isHeapReference candidate,
                    HL.IfRawBool(
                        rawEq (tagOf candidate) (intLit objectTag),
                        HL.Let([ storageId ], sharedHeapWord candidate Js.QuoteLang.TypedPtr.Offsets.ObjHiddenRef,
                            HL.IfRawBool(
                                isHeapReference storage,
                                HL.Let([ slotsId ], sharedHeapWord storage Js.QuoteLang.TypedPtr.Offsets.ObjPropsRef,
                                    HL.IfRawBool(isHeapReference slots, markMatches, none)),
                                none)),
                        none),
                    none))
        | "undefined", _ -> return! unitArg (intLit (Js.IR.Types.Tag.Undefined))
        | "nullValue", _ -> return! unitArg dwJsNullLit
        | "globalThis", _ -> return! unitArg (jsValue "load_global_this" [])
        | "newObject", _ -> return! unitArg (js "obj_create_default" [ intLit (Js.IR.Types.Tag.Undefined) ])
        | "isNullOrUndefined", [ value ] ->
            let! lowered = lower env value
            let id = freshIdent "js_nullish"
            return HL.Let([ id ], lowered, HL.Op(IOr W64, [ rawEq (HL.Var id) dwJsNullLit; rawEq (HL.Var id) (intLit (Js.IR.Types.Tag.Undefined)) ]))
        | "isCallable", [ value ] ->
            let! lowered = lower env value
            return rawEq (js "js_value_kind" [ lowered ]) (intLit 8L)
        | "strictEquals", [ left; right ] ->
            let! operands = Lowering.mapList (lower env) [ left; right ]
            return jsTrue (HL.JsOp(JsStrictEq, operands))
        | "ofBoolean", [ value ] ->
            let! lowered = lower env value
            return HL.IfRawBool(lowered, intLit 5L, intLit 4L)
        | "toBoolean", [ value ] ->
            let! lowered = lower env value
            return rawEq (jsValue "js_not" [ lowered ]) (intLit 4L)
        | "ofInt", [ value ] -> return! numberOfInt value
        | "toInt", [ value ] ->
            let! lowered = lower env value
            return toInt lowered
        | "ofNumber", [ value ] ->
            let! x = valueOf env value
            return js "num_from_f64_bits" [ rawFloat64BitsExprForShape x.Shape x.Expr ]
        | "toNumber", [ value ] ->
            let! lowered = lower env value
            let number = js "to_number" [ lowered ]
            return match shapeOfIn env e.Type with
                   | RawFloat64Value -> fsharpValueToRawFloat64BitsExpr number
                   | _ -> number
        | "ofString", [ value ] -> return! lower env value
        | "toString", [ value ] ->
            let! lowered = lower env value
            return js "to_string" [ lowered ]
        | "get", [ target; name ] ->
            let! operands = Lowering.mapList (lower env) [ target; name ]
            return HL.JsPropGetDyn(operands[0], operands[1])
        | "set", [ target; name; value ] ->
            let! operands = Lowering.mapList (lower env) [ target; name; value ]
            return emitIgnored (HL.JsPropSetDyn(operands[0], operands[1], operands[2])) unitLit
        | "has", [ target; name ] ->
            let! operands = Lowering.mapList (lower env) [ target; name ]
            let targetId, nameId = freshIdent "js_has_target", freshIdent "js_has_name"
            return HL.Let([ targetId ], operands[0], HL.Let([ nameId ], operands[1],
                jsTrue (jsValue "js_in" [ HL.Var nameId; HL.Var targetId ])))
        | "delete", [ target; name ] ->
            let! operands = Lowering.mapList (lower env) [ target; name ]
            return jsTrue (jsValue "reflect_delete_property" operands)
        | "newArray", [ length ] ->
            let! bits = intBits length
            return fsharpBuiltin "fsharp_js_new_array" [ bits ]
        | "arrayLength", [ array ] ->
            let! lowered = lower env array
            return toInt (HL.JsPropGetDyn(lowered, stringLit "length"))
        | "getIndex", [ array; index ] ->
            let! arrayValue = lower env array
            let! indexValue = numberOfInt index
            return HL.JsPropGetDyn(arrayValue, indexValue)
        | "setIndex", [ array; index; value ] ->
            let! arrayValue = lower env array
            let! indexValue = numberOfInt index
            let! newValue = lower env value
            return emitIgnored (HL.JsPropSetDyn(arrayValue, indexValue, newValue)) unitLit
        | "throwValue", [ value ] ->
            let! lowered = lower env value
            return HL.Throw(0, [ lowered ])
        | "typeError", [ message ] ->
            let! lowered = lower env message
            let messageId, errorId = freshIdent "js_type_error_message", freshIdent "js_type_error"
            let offset = Js.IR.RuntimeContextLayout.RuntimeContextHeapSlotsBase + Js.QuoteLang.CoroutineLayout.ContextSlot.typeErrorPrototype * 8L
            let prototype = HL.Load(W32, LoadKind.stated ValueKind.Value, HL.Op(IAdd W64, [ runtimeBuiltin "CtxPtr" []; intLit offset ]))
            return HL.Let([ messageId ], lowered, HL.Let([ errorId ], js "obj_create" [ prototype ],
                emitIgnored (jsValue "obj_define_own_data_by_name" [ HL.Var errorId; stringLit "message"; HL.Var messageId ])
                    (HL.Throw(0, [ HL.Var errorId ]))))
        | "dynamicFunctionCreator", _ ->
            // The realm intrinsic (LangIntrinsicsRuntime.createDynamicFunction).
            let offset = Js.IR.RuntimeContextLayout.RuntimeContextHeapSlotsBase + Js.QuoteLang.JsHeap.RuntimeContextSlot.iteratorIntrinsics * 8L
            let intrinsics = HL.Load(W32, LoadKind.stated ValueKind.Value, HL.Op(IAdd W64, [ runtimeBuiltin "CtxPtr" []; intLit offset ]))
            return! unitArg (HL.JsPropGetDyn(intrinsics, intLit (smi Js.QuoteLang.JsHeap.IteratorIntrinsic.createDynamicFunction)))
        | "invoke", [ fn; receiver; arguments ] ->
            let! operands = Lowering.mapList (lower env) [ fn; receiver; arguments ]
            return js "fn_apply" operands
        | "invokeCatching", [ fn; receiver; arguments; onThrow ] ->
            // `fn` called; what it throws is passed, as thrown, to `onThrow`, whose result is
            // the call's.
            let! operands = Lowering.mapList (lower env) [ fn; receiver; arguments; onThrow ]
            let handlerId = freshIdent "js_catching_handler" |> Ident.withKind ValueKind.Value
            let caughtId = freshOfShape "js_catching_caught" UnknownValue
            let argsId = freshIdent "js_catching_args" |> Ident.withKind ValueKind.Value
            let handler =
                HL.Let([ argsId ], fsharpBuiltin "fsharp_js_new_array" [ intLit 1L ],
                    emitIgnored (HL.JsPropSetDyn(HL.Var argsId, intLit (smi 0L), HL.Var caughtId))
                        (js "fn_apply" [ HL.Var handlerId; intLit (Js.IR.Types.Tag.Undefined); HL.Var argsId ]))
            return HL.Let([ handlerId ], operands[3],
                tryValue UnknownValue (js "fn_apply" [ operands[0]; operands[1]; operands[2] ]) caughtId handler)
        | "valueKind", [ value ] ->
            let! lowered = lower env value
            return js "js_value_kind" [ lowered ]
        | "copyViewToBytes", [ view; dest ] ->
            let viewId = freshIdent "js_view_src" |> Ident.withKind ValueKind.Value
            let destId = freshIdent "js_bytes_dst" |> Ident.withKind ValueKind.Value
            let! loweredView = lower env view
            let! loweredDest = lower env dest
            return HL.Let([ viewId ], loweredView, HL.Let([ destId ], loweredDest,
                dwUntagInt (sharedAbiValue "browser_view_copy_to_bytes" [ HL.Var viewId; HL.Var destId ])))
        | "stageViewToCanvasShm", [ view; expected ] ->
            let viewId = freshIdent "js_view_src" |> Ident.withKind ValueKind.Value
            let expectedId = freshIdent "js_shm_bytes"
            let! loweredView = lower env view
            let! loweredExpected = intBits expected
            return HL.Let([ viewId ], loweredView, HL.Let([ expectedId ], loweredExpected,
                dwUntagInt (sharedAbiValue "browser_view_stage_canvas_shm" [ HL.Var viewId; dwTaggedInt (HL.Var expectedId) ])))
        | "copyBytesToView", [ view; src ] ->
            let viewId = freshIdent "js_view_dst" |> Ident.withKind ValueKind.Value
            let srcId = freshIdent "js_bytes_src" |> Ident.withKind ValueKind.Value
            let! loweredView = lower env view
            let! loweredSrc = lower env src
            return HL.Let([ viewId ], loweredView, HL.Let([ srcId ], loweredSrc,
                dwUntagInt (sharedAbiValue "browser_view_copy_from_bytes" [ HL.Var viewId; HL.Var srcId ])))
        | ("export" | "exportConstructor" | "export0" | "export1" | "export2" | "export3" | "export4" | "export5" | "export6"), [ name; arity; callback ] ->
            let constructor = mfv.CompiledName = "exportConstructor"
            let builtin = if constructor then "fsharp_js_export" else "fsharp_js_" + mfv.CompiledName
            let! loweredName = lower env name
            let! loweredArity = intBits arity
            let! loweredCallback = lower env callback
            let nameId, arityId, callbackId = freshIdent "js_export_name", freshIdent "js_export_arity", freshIdent "js_export_callback"
            let n = HL.Var arityId
            // The runtime closure payload reserves one bit each for environment and [[Construct]].
            let invalid = HL.Op(IOr W64, [ rawLt n (intLit 0L); HL.Op(ICmp(W64, Gt), [ n; intLit 67108863L ]) ])
            let exported = fsharpBuiltin builtin [ HL.Var nameId; dwTaggedInt n; HL.Var callbackId ]
            let result = if constructor then jsValue "fn_set_constructor" [ exported; intLit 1L ] else exported
            return HL.Let([ nameId ], loweredName, HL.Let([ arityId ], loweredArity, HL.Let([ callbackId ], loweredCallback,
                HL.IfRawBool(invalid, jsValue "js_throw_range_error" [], result))))
        | _ -> return unsupported (sprintf "JsInterop.%s with %d argument(s)" mfv.CompiledName args.Length) e
    }

and private lowerCall env (e: FSharpExpr) (objOpt: FSharpExpr option) (mfv: FSharpMemberOrFunctionOrValue) (args: FSharpExpr list) : Lowering<HL.Expr> =
    lowering {
        // AddressOf is meaningless to ordinary argument lowering.
        let! byrefResult =
            if args |> List.exists (fun a -> match stripWrappers a with AddressOf _ -> true | _ -> false)
            then tryLowerByrefOutParamCall env objOpt mfv.CompiledName args
            else Lowering.result None
        match byrefResult with
        | Some lowered -> return lowered.Expr
        | None ->
          match tryIntrinsicBuiltin mfv with
          | Some "nativeFunctionPointer" when env.NativeCallbacks.IsSome ->
                match args, shapeOf env e with
                | [ arg ], IntValue(W64, _) ->
                    match callbackTarget arg with
                    | Some fn when env.NativeCallbacks.Value.ContainsKey(topKey fn) ->
                        return HL.Intrinsic(SymbolAddress env.NativeCallbacks.Value[topKey fn], [])
                    | _ ->
                        return failwithf "typed-lower: %s(%d): nativeFunctionPointer requires a direct [<NativeCallable>] function reference"
                            e.Range.FileName e.Range.StartLine
                | _ -> return failwith "typed-lower: nativeFunctionPointer expects one function and returns a native-sized integer"
          | Some "heap_entry_slots" ->
                match args |> List.map stripWrappers with
                | [ Value p ] when hiddenOfParam.ContainsKey p -> return HL.Var hiddenOfParam[p]
                | _ ->
                    return failwithf "typed-lower: %s(%d): heap_entry_slots takes a heap-entry parameter of the enclosing function"
                        e.Range.FileName e.Range.StartLine
          // `str_char_unchecked s i`: the UTF-16 code unit at i, WITHOUT the bounds check (and
          // so without its IndexOutOfRangeException path, which allocates): i < s.Length is
          // the caller's duty. Lowered here, so every back end has it and [<NoAlloc>] accepts it.
          | Some "str_char_unchecked" ->
                match args with
                | [ str; index ] ->
                    let! s = valueOf env str
                    let! i = valueOf env index
                    let code = lowerStringCharCodeAtValue s.Expr (coerceIntExpr W64 i.Expr i.Shape)
                    let resultShape = shapeOfIn env e.Type
                    return convertScalar CharValue (fun () -> resultShape) code
                | _ ->
                    return failwithf "typed-lower: %s(%d): str_char_unchecked takes (string, int)"
                        e.Range.FileName e.Range.StartLine
          | Some intrinsic when intrinsic.StartsWith(Win64IntrinsicPrefix, StringComparison.Ordinal) ->
                if env.NativeCallbacks.IsNone then
                    failwithf "typed-lower: %s(%d): intrinsic '%s' is available only in a shared library (rbtc --shared --target x86_64-windows)"
                        e.Range.FileName e.Range.StartLine intrinsic
                let bridge = HL.Intrinsic(SymbolAddress(win64CallSymbol mfv intrinsic), [])
                let! values = args |> List.filter (isUnitExpr >> not) |> Lowering.mapList (valueOf env)
                // The result is an integer, never a heap reference the collector could move.
                let call =
                    HL.RuntimeCall(bridge, values |> List.map (fun v -> coerceIntExpr W64 v.Expr v.Shape))
                    |> statedAs ValueKind.Int
                return if isUnitType e.Type then HL.Seq(call, unitLit) else call
          | Some builtin when builtin.StartsWith("rbo_import:", StringComparison.Ordinal) ->
                let sym = builtin.Substring("rbo_import:".Length)
                if sym.Length = 0 then
                    failwithf "typed-lower: %s(%d): rbo_import requires a non-empty symbol name" e.Range.FileName e.Range.StartLine
                let! values =
                    args
                    |> List.filter (fun a -> not (isUnitExpr a))
                    |> Lowering.mapList (valueOf env)
                let call =
                    HL.RuntimeCall(HL.Intrinsic(SymbolAddress sym, []), values |> List.map (fun v -> v.Expr))
                    |> statedAs (shapeValueKind (shapeOfIn env e.Type))
                if isUnitType e.Type then return HL.Seq(call, unitLit)
                else return call
          | Some builtin -> return! lowerIntrinsicCall env e builtin (Option.toList objOpt @ args)
          | None ->
            match tryUnicodeUcdBuiltin mfv with
            | Some builtin ->
                let! codePoints =
                    Lowering.mapList
                        (fun a -> Lowering.map (fun v -> coerceIntExpr W64 v.Expr v.Shape) (valueOf env a))
                        args
                match shapeOfIn env e.Type, codePoints with
                | ValueOptionValue elemShape, [ _; _ ] ->
                    let resultId = freshIdent "ucd_compose"
                    return HL.Let(
                        [ resultId ],
                        call builtin codePoints,
                        HL.IfRawBool(
                            HL.Op(ICmp(W64, Lt), [ HL.Var resultId; intLit 0L ]),
                            lowerOptionNone (),
                            lowerOptionSome elemShape (HL.Var resultId)))
                | (IntValue _ | EnumValue _), [ cp ] when builtin = "fsharp_ucd_general_category" ->
                    return generalCategoryExpr cp
                | (IntValue _ | EnumValue _ | ArrayValue(IntValue(W32, Signed))), [ _ ] ->
                    return call builtin codePoints
                | shape, _ ->
                    return unsupported (sprintf "Rbt.Unicode.Ucd.%s with result shape %A and %d argument(s)" mfv.CompiledName shape args.Length) e
            | None ->
                match tryDocumentWorldNative mfv with
                | Some name -> return! lowerDocumentWorldNative env e name args
                | None ->
                    match mfv.DeclaringEntity with
                    | Some ent when ent.IsFSharpModule && jsInteropModuleNames.Contains (try ent.FullName with _ -> "") ->
                        jsInteropUsed <- true
                        return! lowerJsInterop env e mfv args
                    | _ ->
                        match env.TopValues.TryGetValue(topKey mfv) with
                        | true, slot when args.IsEmpty && objOpt.IsNone ->
                            return! topValueRead env mfv slot
                        | _ when env.TopFunctions.ContainsKey(topKey mfv) ->
                            let typeArgs =
                                match stripDebugPoints e with
                                | Call(_, _, typeArgs1, typeArgs2, _) -> typeArgs1 @ typeArgs2
                                | CallWithWitnesses(_, _, typeArgs1, typeArgs2, _, _) -> typeArgs1 @ typeArgs2
                                | _ -> []
                            match! tryInlineCombinatorCall env e objOpt mfv typeArgs args with
                            | Some inlined -> return inlined
                            | None ->
                            let id = specializationIdent env e mfv typeArgs
                            let ps, _ = env.TopFunctions[topKey mfv]
                            let! callArgs = corpusCallArgs env e mfv (List.concat ps) (Option.toList objOpt @ args)
                            let callArgs =
                                if mfv.IsConstructor then
                                    match env.This with
                                    | Some thisId -> HL.Var thisId :: callArgs
                                    | None -> failwithf "typed-lower: constructor chain call to '%s' outside a constructor body" mfv.FullName
                                else callArgs
                            let callArgs =
                                match heapEntryHidden.TryGetValue(topKey mfv) with
                                | true, idx -> callArgs @ (idx |> List.map (hiddenSlotArg mfv (List.concat ps) (Option.toList objOpt @ args)))
                                | _ -> callArgs
                            return HL.PlainClosureCall(HL.Var id, callArgs)
                        | _ ->
                            let entity =
                                try
                                    match mfv.DeclaringEntity with
                                    | Some ent -> ent.FullName
                                    | None -> ""
                                with _ -> ""
                            let name = mfv.CompiledName
                            let isCoreOperators =
                                entity = "Microsoft.FSharp.Core.Operators"
                                || entity = "Microsoft.FSharp.Core.LanguagePrimitives"
                                || entity = "Microsoft.FSharp.Core.Operators.Checked"
                                || entity = "Microsoft.FSharp.Core.ExtraTopLevelOperators"
                            let argShapes = args |> List.map (shapeOf env)
                            let allSameWidthInts =
                                match argShapes with
                                | IntValue(w, s) :: rest -> rest |> List.forall (fun sh -> sh = IntValue(w, s))
                                | _ -> false
                            let allIntish =
                                argShapes
                                |> List.forall (function IntValue _ | CharValue | EnumValue _ -> true | _ -> false)
                                && (match argShapes with
                                    | first :: rest -> rest |> List.forall (fun sh -> sh = first)
                                    | [] -> false)
                            let argShape = match argShapes with a :: _ -> a | [] -> UnknownValue
                            let isShift = (name = "op_LeftShift" || name = "op_RightShift")
                            let isBitwise = (name = "op_BitwiseAnd" || name = "op_BitwiseOr" || name = "op_ExclusiveOr")
                            let bothSameEnum =
                                match argShapes with
                                | [ EnumValue a; EnumValue b ] -> a = b
                                | _ -> false
                            if isCoreOperators && isBitwise && bothSameEnum then
                                let! operands = Lowering.mapList (lower env) args
                                return Ops.op(Ops.FSharpIntBinary(W32, false, intBinaryOps[name]), operands)
                            elif isCoreOperators && isShift && not allSameWidthInts then
                                let! operands = Lowering.mapList (valueOf env) args
                                match operands with
                                | [ value; count ] ->
                                    match value.Shape, count.Shape with
                                    | IntValue _, IntValue _ ->
                                        return intBinaryForShape value.Shape intBinaryOps[name] value.Expr (coerceIntExpr W64 count.Expr count.Shape)
                                    | _ -> return unsupported (sprintf "shift of a value of shape %A" value.Shape) e
                                | _ -> return unsupported "shift expects two arguments" e
                            elif isCoreOperators && intBinaryOps.ContainsKey name && (allSameWidthInts || (allIntish && argShape = CharValue)) then
                                let! operands = Lowering.mapList (lower env) args
                                let widthShape = if argShape = CharValue then IntValue(W16, Unsigned) else argShape
                                match operands with
                                | [ left; right ] -> return intBinaryForShape widthShape intBinaryOps[name] left right
                                | _ -> return unsupported (sprintf "operator '%s' expects two arguments" name) e
                            elif isCoreOperators && name = "op_LogicalNot" then
                                let! operands = Lowering.mapList (valueOf env) args
                                match operands with
                                | [ value ] ->
                                    match value.Shape with
                                    | IntValue _ -> return intBinaryForShape value.Shape Ops.IntXor value.Expr (intLit -1L)
                                    | other -> return unsupported (sprintf "'~~~' on a value of shape %A" other) e
                                | _ -> return unsupported "'~~~' expects one argument" e
                            elif isCoreOperators && compareOps.ContainsKey name && allIntish then
                                let! operands = Lowering.mapList (lower env) args
                                return Ops.op(Ops.FSharpIntCompare(widthOf argShape, isUnsignedShape argShape, compareOps[name]), operands)
                            elif isCoreOperators && name = "op_Addition" && argShapes |> List.contains StringValue then
                                let! operands = Lowering.mapList (valueOf env) args
                                match operands with
                                | [ left; right ] when left.Shape = StringValue && right.Shape = StringValue ->
                                    return strConcat left.Expr right.Expr
                                | _ -> return unsupported "string '+' with a non-string operand" e
                            elif isCoreOperators && numericBinaryOps.ContainsKey name then
                                for shape in argShapes do
                                    match shape with
                                    | IntValue _ | CharValue | EnumValue _ | FloatValue | RawFloat64Value -> ()
                                    | other -> unsupported (sprintf "operator '%s' on an operand of shape %A" name other) e |> ignore
                                let intOp, floatCode = numericBinaryOps[name]
                                let! operands = Lowering.mapList (valueOf env) args
                                return (numericBinary intOp floatCode operands).Expr
                            elif isCoreOperators && (name = "op_Equality" || name = "op_Inequality") then
                                let! operands = Lowering.mapList (valueOf env) args
                                match operands with
                                | [ left; right ] -> return if name = "op_Equality" then eqExpr left right else neqExpr left right
                                | _ -> return unsupported (sprintf "'%s' expects two arguments" name) e
                            elif isCoreOperators && compareOps.ContainsKey name then
                                let floatCode =
                                    match compareOps[name] with
                                    | Lt -> 0L | Le -> 1L | Gt -> 2L | Ge -> 3L
                                    | _ -> failwithf "typed-lower: '%s' is not an ordering comparison" name
                                let! operands = Lowering.mapList (valueOf env) args
                                match operands with
                                | [ left; right ] ->
                                    return (numericCompare (ICmp(W64, compareOps[name])) floatCode [ left; right ]).Expr
                                | _ -> return unsupported (sprintf "'%s' expects two arguments" name) e
                            elif isCoreOperators && scalarConversions.ContainsKey name then
                                let! operands = Lowering.mapList (lower env) args
                                match operands with
                                | [ arg ] -> return convertScalar argShape scalarConversions[name] arg
                                | _ -> return unsupported (sprintf "conversion '%s' expects one argument" name) e
                            else
                                match SymbolKeys.tryFind entity name with
                                | Some op ->
                                    let! lowered = lowerIntrinsic env e op objOpt args
                                    return conformToResultShape (shapeOfIn env e.Type) lowered
                                | None ->
                                    match objOpt with
                                    | Some receiverExpr when entity = "System.Collections.Generic.EqualityComparer`1" && name = "Equals" ->
                                        match stripDebugPoints receiverExpr, args with
                                        | Call(None, getter, _, _, []), [ a; b ] when getter.CompiledName = "get_Default"
                                            && (getter.DeclaringEntity |> Option.exists (fun ent -> entityName ent = entity)) ->
                                            let shape = shapeOf env a
                                            let left, right = freshOfShape "left" shape, freshOfShape "right" shape
                                            let! x = lower env a
                                            let! y = lower env b
                                            let eq =
                                                match shape with
                                                | ArrayValue _ -> rawSame (HL.Var left) (HL.Var right)
                                                | _ -> tableKeyEq shape (HL.Var left) (HL.Var right)
                                            return HL.Let([ left ], x, HL.Let([ right ], y, eq))
                                        | _ -> return unsupported "non-default equality comparer" e
                                    | Some receiverExpr when mfv.DeclaringEntity |> Option.exists (fun ent -> ent.IsInterface && ent.IsFSharp) ->
                                        let ty = instantiate env receiverExpr.Type
                                        let key = typeKey ty
                                        let realArgs = args |> List.filter (isUnitExpr >> not)
                                        let slot =
                                            match env.InterfaceCalls.TryGetValue((topKey mfv, key)) with
                                            | true, slot -> slot
                                            | _ ->
                                                let slot =
                                                    { Method = mfv; Interface = key
                                                      ParamTypes = realArgs |> List.map (fun a -> typeKey (instantiate env a.Type))
                                                      Args = (receiverExpr :: realArgs) |> List.map (fun a -> freshOfShape "arg" (shapeOf env a))
                                                      Name = freshOfShape ("dispatch_" + name) (shapeOf env e)
                                                      Targets = ResizeArray(); Visited = 0 }
                                                env.InterfaceCalls.Add((topKey mfv, key), slot)
                                                slot
                                        let! values = Lowering.mapList (lower env) (receiverExpr :: realArgs)
                                        return HL.PlainClosureCall(HL.Var slot.Name, values)
                                    | Some receiverExpr when name = "get_Value" && (match shapeOf env receiverExpr with LazyValue _ -> true | _ -> false) ->
                                        let! receiver = valueOf env receiverExpr
                                        return (lowerLazyForce receiver).Expr
                                    | Some receiverExpr when name = "Dispose" && entity = "System.IDisposable" ->
                                        let rec underlying (x: FSharpExpr) =
                                            match stripWrappers x with
                                            | Call(None, m, _, _, [ inner ]) when (try m.CompiledName = "UnboxGeneric" with _ -> false) -> underlying inner
                                            | other -> other
                                        match shapeOf env (underlying receiverExpr) with
                                        | ResizeArrayValue _ | DictionaryValue _ | HashSetValue _ | StackValue _
                                        | StringBuilderValue | MemoryStreamValue | CompressionStreamValue | ResourceStreamValue ->
                                            let! receiver = lower env receiverExpr
                                            return HL.Seq(receiver, unitLit)
                                        | other -> return unsupported (sprintf "Dispose on a value of shape %A" other) e
                                    | Some receiverExpr when name = "get_Value" && isRefCellType (stripWrappers receiverExpr).Type ->
                                        let! receiver = lower env receiverExpr
                                        return cellGet [ shapeOfIn env e.Type ] 0 receiver
                                    | Some receiverExpr when name = "set_Value" && isRefCellType (stripWrappers receiverExpr).Type ->
                                        match args |> List.filter (isUnitExpr >> not) with
                                        | [ value ] ->
                                            let! v = valueOf env value
                                            let! receiver = lower env receiverExpr
                                            let valueId = freshIdent "ref_value"
                                            return HL.Let([ valueId ], v.Expr, HL.Seq(cellSet [ v.Shape ] 0 receiver (HL.Var valueId), unitLit))
                                        | _ -> return unsupported "ref cell assignment" e
                                    | Some receiverExpr when name = "get_Message" && isExceptionType (stripWrappers receiverExpr).Type ->
                                        let! receiver = lower env receiverExpr
                                        return cellGet exnShapes 1 receiver
                                    | Some receiverExpr ->
                                        let! receiver = valueOf env receiverExpr
                                        let realArgs = args |> List.filter (isUnitExpr >> not)
                                        let! loweredArgs =
                                            if name = "AddRange" then Lowering.mapList (immediateSequenceValue env) realArgs
                                            else Lowering.mapList (valueOf env) realArgs
                                        let parameterTypes = parameterTypeNames mfv |> List.filter (fun t -> t <> "Microsoft.FSharp.Core.Unit")
                                        let! instanceResult = tryLowerTypedInstanceMethod env receiver name parameterTypes loweredArgs realArgs
                                        match instanceResult with
                                        | Some lowered -> return lowered.Expr
                                        | None when name.StartsWith "get_" ->
                                            match tryLowerTypedFSharpPropertyGet receiver (name.Substring 4) with
                                            | Some lowered -> return lowered.Expr
                                            | None -> return unsupported (sprintf "property '%s.%s'" entity name) e
                                        | None -> return unsupported (sprintf "instance member '%s.%s'" entity name) e
                                    | None ->
                                        let! numeric = tryLowerTypedNumericTryParse env e name args
                                        match numeric with
                                        | Some lowered -> return lowered.Expr
                                        | None ->
                                            let! staticResult = tryLowerTypedStaticMethod env entity name (shapeOfIn env e.Type) args
                                            match staticResult with
                                            | Some lowered -> return lowered.Expr
                                            | None -> return unsupported (sprintf "static call to '%s.%s' (no symbol-table entry)" entity name) e
    }

/// An intrinsic's result, in the representation its TYPE says it has. Everything downstream reads
/// a value's shape off the checker's type, but a shared emitter returns whatever collection it
/// happened to build: an emitter may hand back the resize array it accumulated into, and
/// reading that as the cons list its type promises is reading garbage. The emitter's own shape
/// says what was built; convert when the two disagree about the collection kind.
and private conformToResultShape (resultShape: ValueShape) (lowered: LoweredExpr) : HL.Expr =
    match resultShape, lowered.Shape with
    | ListValue _, (ResizeArrayValue _ | ArrayValue _ | ArrayBackedListValue _ | StackValue _) ->
        lowerArrayToListValue lowered
    | ListValue _, (HashSetValue _ | DictionaryValue _ | TypedMapValue _ | TypedSetValue _) -> lowerToListValue lowered
    | ArrayValue _, (ListValue elemShape) -> lowerListToArrayValue elemShape lowered.Expr
    | ArrayValue _, (ResizeArrayValue _ | ArrayBackedListValue _ | HashSetValue _ | StackValue _) -> lowerToArrayValue lowered
    | _ -> lowered.Expr

// ---------------------------------------------------------------------------
// The intrinsic router. Every arm hands off to an emitter that lives in the SHARED
// LayoutIntrinsics - there are no bodies here, only the argument marshalling that the exact
// checker types make possible. Anything unmapped is a LOUD failure, never a guess.
// ---------------------------------------------------------------------------

and private lowerIntrinsic env (e: FSharpExpr) (op: SymbolKeys.Intrinsic) (objOpt: FSharpExpr option) (args: FSharpExpr list) : Lowering<LoweredExpr> =
    let bad what =
        failwithf
            "typed-lower: %s for %A with %d args at %s(%d,%d)"
            what op args.Length e.Range.FileName e.Range.StartLine e.Range.StartColumn
    let unit_ = { Expr = unitLit; Shape = int32Shape }
    let resultShape = shapeOfIn env e.Type
    let idx (v: LoweredExpr) = coerceIntExpr W64 v.Expr v.Shape
    let one x f = Lowering.map f (valueOf env x)
    let pair x y f =
        lowering {
            let! left = valueOf env x
            let! right = valueOf env y
            return f left right
        }
    let pure x = Lowering.result x

    match op, args with
    // --- pipes and composition: pure applications, no runtime object at all ------------------
    // `x |> f`. When `f` is an under-applied FSharp.Core intrinsic (`List.iteri g`, `Map.change k g`),
    // re-dispatch through the intrinsic router with the piped argument appended, so the function
    // argument `g` is INLINED into the loop rather than materialised into a closure. A materialised
    // closure that captures the surrounding `let mutable` (checksum / i) forces that var to be boxed,
    // and the outer bare reads then trip ClosureConvert's stale-boxed-var invariant.
    | SymbolKeys.OpPipeRight, [ x; f ] ->
        lowering {
            let! dispatched = tryPipeIntoIntrinsic env e f [ x ]
            match dispatched with
            | Some lowered -> return lowered
            | None ->
                match! tryPipeLambdaIntoCombinator env true x f with
                | Some lowered -> return lowered
                | None ->
                    let! argument = valueOf env x
                    return! applierOf env f resultShape [ argument ]
        }
    | SymbolKeys.OpPipeLeft, [ f; x ] ->
        lowering {
            let! dispatched = tryPipeIntoIntrinsic env e f [ x ]
            match dispatched with
            | Some lowered -> return lowered
            | None ->
                match! tryPipeLambdaIntoCombinator env false x f with
                | Some lowered -> return lowered
                | None ->
                    let! argument = valueOf env x
                    return! applierOf env f resultShape [ argument ]
        }
    | SymbolKeys.OpPipeLeft2, [ f; x; y ]
    | SymbolKeys.OpPipeRight2, [ x; y; f ] ->
        lowering {
            let! dispatched = tryPipeIntoIntrinsic env e f [ x; y ]
            match dispatched with
            | Some lowered -> return lowered
            | None ->
                let! arguments = Lowering.mapList (valueOf env) [ x; y ]
                return! applierOf env f resultShape arguments
        }
    | SymbolKeys.OpComposeRight, [ f; g ]
    | SymbolKeys.OpComposeLeft, [ g; f ] ->
        lowering {
            let argShapes, _ = calledShapes 1 resultShape
            let argId = freshOfShape "compose_arg" (List.head argShapes)
            let arg = { Expr = HL.Var argId; Shape = UnknownValue }
            let! first = applierOf env f UnknownValue [ arg ]
            let! applied = applierOf env g UnknownValue [ first ]
            let fnId = freshIdent "compose_fn"
            return { Expr = materialiseClosure env fnId [ argId ] applied.Shape applied.Expr (HL.Var fnId); Shape = resultShape }
        }
    | SymbolKeys.OpIdentity, [ x ] -> valueOf env x
    | SymbolKeys.OpIgnore, [ x ] ->
        one x (fun v -> { Expr = HL.Seq(v.Expr, unitLit); Shape = int32Shape })
    // `box x`: at our tagged representation an already-boxed/tagged value IS an obj, so the value's
    // HL expression is unchanged and only its static shape widens to obj. This mirrors the legacy
    // front-end's box (Program.fs: `{ value with Shape = UnknownValue }`) exactly.
    // A raw scalar becomes something an `obj` slot may hold - every such slot is scanned by the
    // collector (see CAPTURES): a reference to a one-field cell.
    | SymbolKeys.OpBox, [ x ] ->
        one x (fun v ->
            { Expr = (if isRawScalarShape v.Shape then scalarCellNew v.Shape v.Expr else v.Expr); Shape = UnknownValue })
    | SymbolKeys.OpUnbox, [ x ] ->
        one x (fun v ->
            let isObj =
                match v.Shape with
                | UnknownValue
                | ClassValue("System.Object", _) -> true
                | _ -> false
            if isObj && isRawScalarShape resultShape then
                { Expr = cellGetWith false [ resultShape ] 0 v.Expr; Shape = resultShape }
            else { v with Shape = resultShape })
    | SymbolKeys.OpDefaultOf, [] ->
        pure { Expr = zeroValueForType (instantiate env e.Type) resultShape; Shape = resultShape }
    // `isNull x`: compare against the tagged JS null, exactly as the legacy FSharpCoreIsNull does.
    | SymbolKeys.OpIsNull, [ x ] ->
        one x (fun v -> { Expr = HL.Op(ICmp(W64, Eq), [ v.Expr; dwJsNullLit ]); Shape = int32Shape })
    | SymbolKeys.CheckThis, [ x ] ->
        one x (fun lowered ->
            let valueId = freshIdent "initialized_this"
            let value = HL.Var valueId
            { Expr =
                HL.Let([ valueId ], lowered.Expr,
                    HL.IfRawBool(
                        HL.Op(ICmp(W64, Eq), [ value; dwJsNullLit ]),
                        throwExn InvalidOperationExceptionChain
                            (stringLit "The initialization of an object or value resulted in an object or value being accessed recursively before it was fully initialized."),
                        value))
              Shape = resultShape })
    // The typed HL node, as the legacy front-end emits it: HLToCore lowers it to the very same
    // `ICmp(W64, Eq) [value; 0]`, but the HighLang keeps saying "F# bool negation", which is what
    // --check-fsharp-condition-semantics asserts.
    | SymbolKeys.OpNot, [ x ] ->
        one x (fun v -> { Expr = Ops.op(Ops.FSharpBoolUnary Ops.BoolNot, [ v.Expr ]); Shape = int32Shape })
    | SymbolKeys.OpFst, [ x ] ->
        one x (fun v ->
            let elemShapes =
                match v.Shape with
                | TupleValue elems -> elems
                | _ -> [ resultShape; UnknownValue ]
            { Expr = slottedTupleGet elemShapes v.Expr 0; Shape = resultShape })
    | SymbolKeys.OpSnd, [ x ] ->
        one x (fun v ->
            let elemShapes =
                match v.Shape with
                | TupleValue elems -> elems
                | _ -> [ UnknownValue; resultShape ]
            { Expr = slottedTupleGet elemShapes v.Expr 1; Shape = resultShape })
    | SymbolKeys.OpAppend, [ left; right ] ->
        pair left right (fun l r ->
            match tryLowerListAppendValues l r with
            | Some lowered -> lowered
            | None -> bad "(@) on a non-list")
    | SymbolKeys.ListIndexed, [ source ] ->
        Lowering.map lowerListIndexedValue (immediateSequenceValue env source)

    // The empty collections. F# Set and Map are cons lists here, so both are the immediate 0 -
    // exactly what the legacy front-end emits for Set.empty / Map.empty.
    | SymbolKeys.CollectionEmpty SymbolKeys.ListModule, [] -> pure { Expr = listNilValue; Shape = resultShape }
    | SymbolKeys.SetEmpty, [] -> pure { Expr = listNilValue; Shape = resultShape }
    | SymbolKeys.MapEmpty, [] -> pure { Expr = listNilValue; Shape = resultShape }
    | SymbolKeys.CollectionEmpty SymbolKeys.ArrayModule, [] ->
        pure { Expr = call "fsharp_array_alloc_root" [ tagInt64ForHiddenSlot (intLit 0L) ]; Shape = resultShape }
    | SymbolKeys.CollectionEmpty SymbolKeys.SeqModule, [] -> pure { Expr = listNilValue; Shape = resultShape }

    // `start .. end`. The result type is `seq<'T>`, which is a cons list here (see shapeOfFSharpType),
    // so the counted range is materialised straight into one - matching the legacy front-end's
    // `tryLowerIndexRangeArrayOrList` result (a list), and letting the enclosing Seq.toList of a
    // comprehension be a no-op. Built back-to-front (i from `end` downTo `start`, consing) so the
    // list reads `[start; start+1; ...; end]`; an empty range (start > end) yields nil.
    | SymbolKeys.OpRange, [ startE; endE ] ->
        lowering {
            let! startV = valueOf env startE
            let! endV = valueOf env endE
            let elemShape = arrayElementShape resultShape
            let resultId = freshIdent "range_result"
            let iId = freshIdent "range_i"
            let startId = freshIdent "range_start"
            let i = HL.Var iId
            let result = HL.Var resultId
            return
                { Expr =
                    HL.Let(
                        [ startId ],
                        coerceIntExpr W64 startV.Expr startV.Shape,
                        HL.Let(
                            [ resultId ],
                            listNilValue,
                            HL.Let(
                                [ iId ],
                                coerceIntExpr W64 endV.Expr endV.Shape,
                                HL.Seq(
                                    HL.rawBoolWhileLoop
                                        (HL.Op(ICmp(W64, Ge), [ i; HL.Var startId ]))
                                        (HL.Seq(
                                            HL.Set(resultId, listConsWithHeadShape i result elemShape),
                                            HL.Set(iId, HL.Op(ISub W64, [ i; intLit 1L ])))),
                                    result))))
                  Shape = ListValue elemShape }
        }

    // `Seq.delay (fun () -> body)`: eager seqs, so force the thunk now by applying it to unit. The
    // applier inlines the literal lambda's body (binding its unit parameter), so no closure is built.
    | SymbolKeys.SeqDelay, [ thunk ] -> applierOf env thunk resultShape [ unit_ ]

    | SymbolKeys.OpUnaryNegation, [ x ] ->
        one x (fun v ->
            match v.Shape with
            | FloatValue
            | RawFloat64Value -> numericUnaryNeg v
            | IntValue _ -> { Expr = intBinaryForShape v.Shape Ops.IntSub (intLit 0L) v.Expr; Shape = v.Shape }
            | _ -> bad "unary negation on a non-numeric shape")
    | SymbolKeys.OpCharIs p, [ x ] -> one x (lowerResolvedFSharpCharPredicateValue p)
    | SymbolKeys.OpCharCase c, [ x ] -> one x (lowerResolvedFSharpCharCaseConversionValue c)
    | SymbolKeys.OpUnaryFloatMath m, [ x ] -> one x (lowerUnaryFloatMathValue m)
    | SymbolKeys.OpBinaryFloatMath m, [ x; y ] -> pair x y (lowerBinaryFloatMathValue m)
    | SymbolKeys.OpSqrt, [ x ] -> one x (lowerUnaryFloatMathValue Ops.FloatMathSqrt)
    | SymbolKeys.OpFloor, [ x ] -> one x (lowerUnaryFloatMathValue Ops.FloatMathFloor)
    | SymbolKeys.OpCeiling, [ x ] -> one x (lowerUnaryFloatMathValue Ops.FloatMathCeil)
    | SymbolKeys.OpRound, [ x ] -> one x lowerMathRoundValue
    // `Math.Round(x, digits)` / `(x, mode)` / `(x, digits, mode)` on a double. The overload is the
    // one the checker resolved, told apart by its parameter types (an int digits argument and a
    // MidpointRounding constant are both small integers). As .NET's Math.Round(double, int,
    // MidpointRounding): below 1e16 in magnitude, scale by 10^digits, round by the mode, scale back.
    | SymbolKeys.OpRound, x :: more when not more.IsEmpty ->
        let parameterTypes =
            match stripWrappers e with
            | Call(_, mfv, _, _, callArgs) when callArgs.Length = args.Length -> parameterTypeNames mfv
            | _ -> args |> List.map (fun a -> typeDefinitionName a.Type)
        let digitsOf (d: FSharpExpr) =
            match stripWrappers d with
            | Const((:? int as n), _) when n >= 0 && n <= 15 -> n
            | _ -> bad "Math.Round with a digits argument that is not a constant 0..15"
        let digits, modeExpr =
            match parameterTypes, more with
            | [ "System.Double"; "System.Int32" ], [ d ] -> digitsOf d, None
            | [ "System.Double"; "System.MidpointRounding" ], [ m ] -> 0, Some m
            | [ "System.Double"; "System.Int32"; "System.MidpointRounding" ], [ d; m ] -> digitsOf d, Some m
            | _ -> bad (sprintf "Math.Round overload (%s)" (String.concat ", " parameterTypes))
        lowering {
            let! v = valueOf env x
            let! mode =
                match modeExpr with
                | Some m -> Lowering.map (fun value -> value.Expr) (valueOf env m)
                | None -> Lowering.result (intLit 0L)
            return lowerMathRoundModeValue v digits mode
        }
    | SymbolKeys.OpFloatIsNaN, [ x ] -> one x lowerFloatIsNaNValue
    | SymbolKeys.OpFloatIsInfinity, [ x ] -> one x lowerFloatIsInfinityValue
    | SymbolKeys.OpTruncate, [ x ] -> one x lowerMathTruncateValue
    | SymbolKeys.OpAbs, [ x ] ->
        one x (fun v -> if isFloatShape v.Shape then lowerUnaryFloatMathValue Ops.FloatMathAbs v else numericAbs v)

    // `failwith message`: throw the message. (The legacy front-end lowers failwith to the
    // constant 0 without evaluating the message, i.e. it carries on with a wrong value; a
    // `try .. with` around it could then never fire.)
    | SymbolKeys.OpFailWith, [ message ] ->
        one message (fun value ->
            let messageId = freshIdent "failwith_message"
            { Expr = HL.Let([ messageId ], value.Expr, throwExn PlainExceptionChain (HL.Var messageId))
              Shape = resultShape })
    | SymbolKeys.OpFailWithFormat, [ format ] ->
        let message =
            match formatLiteralOf format |> Option.bind (fun text -> formatPrintf false text []) with
            | Some text -> throwExn PlainExceptionChain text
            | None -> throwFormatted format
        pure { Expr = message; Shape = resultShape }
    | SymbolKeys.OpPrintLine, [ _ ] -> pure unit_
    | SymbolKeys.OpHash, [ x ] ->
        Lowering.map (fun lowered ->
            { Expr = structuralHash (shapeOfIn env (stripWrappers x).Type) lowered; Shape = int32Shape }) (lower env x)
    | SymbolKeys.OpPhysicalHash, [ x ] ->
        Lowering.map (fun lowered ->
            { Expr = HL.PlainClosureCall(HL.Var(physicalHashFn ()), [ lowered ]); Shape = int32Shape }) (lower env x)
    // `lock obj (fun () -> body)`: compiled code is single-threaded, so this is the body.
    | SymbolKeys.OpLock, [ _; body ] -> applierOf env body resultShape [ unit_ ]
    // `invalidArg name message`: an ArgumentException whose Message is .NET's
    // "<message> (Parameter '<name>')".
    | SymbolKeys.OpInvalidArg, [ name; message ] ->
        pair name message (fun n m ->
            let text =
                strConcat
                    (strConcat m.Expr (stringLit " (Parameter '"))
                    (strConcat n.Expr (stringLit "')"))
            let messageId = freshIdent "invalid_arg_message"
            { Expr = HL.Let([ messageId ], text, throwExn ArgumentExceptionChain (HL.Var messageId)); Shape = resultShape })
    | SymbolKeys.OpInvalidOp, [ message ] ->
        one message (fun value ->
            let messageId = freshIdent "invalid_operation_message"
            { Expr = HL.Let([ messageId ], value.Expr,
                           throwExn InvalidOperationExceptionChain (HL.Var messageId))
              Shape = resultShape })
    | SymbolKeys.OpRaise, [ exn ] ->
        one exn (fun value -> { Expr = HL.Throw(0, [ value.Expr ]); Shape = resultShape })
    | SymbolKeys.OpEnumConvert, [ x ] ->
        one x (fun v ->
            match v.Shape, resultShape with
            | (IntValue _ | CharValue | EnumValue _), EnumValue _ -> { Expr = coerceIntExpr W64 v.Expr v.Shape; Shape = resultShape }
            | EnumValue _, IntValue _ ->
                { Expr = convertIntegerRawToShape resultShape (coerceIntExpr W64 v.Expr v.Shape); Shape = resultShape }
            | _ -> bad (sprintf "enum conversion %A -> %A" v.Shape resultShape))

    // `start .. step .. finish`: a cons list, like op_Range. Empty when the step points away from
    // `finish`; otherwise built back to front from the last element reached.
    | SymbolKeys.OpRangeStep, [ startE; stepE; endE ] ->
        lowering {
            let! startV = valueOf env startE
            let! stepV = valueOf env stepE
            let! endV = valueOf env endE
            let elemShape = arrayElementShape resultShape
            let startId = freshIdent "range_start"
            let stepId = freshIdent "range_step"
            let endId = freshIdent "range_end"
            let countId = freshIdent "range_count"
            let iId = freshIdent "range_i"
            let resultId = freshIdent "range_result"
            let start, step, finish = HL.Var startId, HL.Var stepId, HL.Var endId
            let count, i, result = HL.Var countId, HL.Var iId, HL.Var resultId
            let cmp op a b = HL.Op(ICmp(W64, op), [ a; b ])
            let nonEmpty =
                HL.Op(
                    IOr W64,
                    [ rawBoolAnd (cmp Gt step (intLit 0L)) (cmp Le start finish)
                      rawBoolAnd (cmp Lt step (intLit 0L)) (cmp Ge start finish) ])
            let fill =
                HL.Let(
                    [ countId ],
                    HL.Op(IDiv W64, [ HL.Op(ISub W64, [ finish; start ]); step ]),
                    HL.Let(
                        [ iId ],
                        HL.Op(IAdd W64, [ start; HL.Op(IMul W64, [ count; step ]) ]),
                        HL.rawBoolWhileLoop
                            (cmp Ge count (intLit 0L))
                            (HL.Seq(
                                HL.Set(resultId, listConsWithHeadShape i result elemShape),
                                HL.Seq(
                                    HL.Set(iId, HL.Op(ISub W64, [ i; step ])),
                                    HL.Set(countId, HL.Op(ISub W64, [ count; intLit 1L ])))))))
            let bind id (v: LoweredExpr) body = HL.Let([ id ], coerceIntExpr W64 v.Expr v.Shape, body)
            return
                { Expr =
                    bind startId startV
                        (bind stepId stepV
                            (bind endId endV
                                (HL.Let(
                                    [ resultId ],
                                    listNilValue,
                                    HL.Seq(HL.IfRawBool(nonEmpty, HL.Seq(fill, unitLit), unitLit), result)))))
                  Shape = ListValue elemShape }
        }
    | SymbolKeys.ArrayBlit, [ source; sourceIndex; target; targetIndex; count ] ->
        lowering {
            let! src = valueOf env source
            let! srcIndex = valueOf env sourceIndex
            let! dst = valueOf env target
            let! dstIndex = valueOf env targetIndex
            let! size = valueOf env count
            return
                { Expr = HL.Seq(lowerArrayBlitValue src (idx srcIndex) dst (idx dstIndex) (idx size), unitLit)
                  Shape = int32Shape }
        }

    | SymbolKeys.CollectionSortByDescending m, [ key; source ] ->
        // Unlike sortBy, FSharp.Core's descending operation projects inside
        // the comparer. Swap operands rather than reversing equal-key groups.
        let project = applierOf env key
        let compare : Applier =
            fun _ pair -> lowering {
                match pair with
                | [ left; right ] ->
                    let! a = project UnknownValue [ right ]
                    let! b = project UnknownValue [ left ]
                    return { Expr = structuralCompare a.Shape a.Expr b.Expr; Shape = int32Shape }
                | _ -> return bad "sortByDescending comparison"
            }
        Lowering.bind (lowerSortWith (WithComparer compare) (m = SymbolKeys.ArrayModule)) (immediateSequenceValue env source)
    | SymbolKeys.CollectionSortDescending m, [ source ] ->
        Lowering.bind (lowerSortWith Descending (m = SymbolKeys.ArrayModule)) (immediateSequenceValue env source)
    | SymbolKeys.SetOp FSharpSetUnion, [ left; right ] ->
        let add : Applier =
            fun _ args ->
                match args with
                | [ acc; item ] -> pure (setAddValue item acc)
                | _ -> pure (bad "Set.union step")
        lowering {
            let! l = valueOf env left
            let! r = valueOf env right
            let! folded = lowerCollectionFoldValue add l r
            return { folded with Shape = l.Shape }
        }
    | SymbolKeys.OpReraise, _ -> pure { Expr = rethrowCurrent env e; Shape = resultShape }
    | SymbolKeys.OpRef, [ x ] ->
        one x (fun v ->
            let initId = freshIdent "ref_init"
            { Expr = HL.Let([ initId ], v.Expr, cellNew "__FSharpRef" [ v.Shape ] [ HL.Var initId ]); Shape = resultShape })
    | SymbolKeys.OpDeref, [ cell ] ->
        Lowering.map (fun c -> { Expr = cellGet [ resultShape ] 0 c; Shape = resultShape }) (lower env cell)
    | SymbolKeys.OpRefAssign, [ cell; value ] ->
        lowering {
            let! c = lower env cell
            let! v = valueOf env value
            let valueId = freshIdent "ref_value"
            return { Expr = HL.Let([ valueId ], v.Expr, HL.Seq(cellSet [ v.Shape ] 0 c (HL.Var valueId), unitLit))
                     Shape = int32Shape }
        }
    | SymbolKeys.LazyCreate, [ thunk ] ->
        let valueShape =
            match resultShape with
            | LazyValue inner -> inner
            | other -> bad (sprintf "lazy whose type has shape %A" other)
        Lowering.map (fun loweredThunk ->
            let thunkId = freshIdent "lazy_thunk"
            { Expr =
                HL.Let(
                    [ thunkId ],
                    loweredThunk,
                    cellNew
                        "__FSharpLazy"
                        (lazyCellShapes valueShape)
                        [ intLit 0L; zeroValueForShape valueShape; HL.Var thunkId ])
              Shape = resultShape }) (lower env thunk)
    | SymbolKeys.LazyForce, _ ->
        match Option.toList objOpt @ args |> List.filter (isUnitExpr >> not) with
        | [ cell ] -> one cell lowerLazyForce
        | _ -> pure (bad "Lazy.Force")
    | SymbolKeys.CollectionInit m, [ length; f ] ->
        lowering {
            let elem = arrayElementShape resultShape
            let! len = valueOf env length
            let! array = lowerArrayInitValue (applierOf env f) elem len
            return match m with
                   | SymbolKeys.ArrayModule -> { array with Shape = resultShape }
                   | _ -> { Expr = lowerArrayToListValue array; Shape = resultShape }
        }
    | SymbolKeys.OpGenericMax, [ a; b ] ->
        pair a b (fun l r -> numericMinMax (ICmp(W64, Gt)) 2L [ l; r ])
    | SymbolKeys.OpGenericMin, [ a; b ] ->
        pair a b (fun l r -> numericMinMax (ICmp(W64, Lt)) 0L [ l; r ])
    | SymbolKeys.OpGenericCompare, [ a; b ] ->
        pair a b (fun l r -> numericCompare3Way [ l; r ])
    | SymbolKeys.OpToString, [ x ] ->
        one x (fun v ->
            let ty = (stripWrappers x).Type.StripAbbreviations()
            let isBool = ty.HasTypeDefinition && (try ty.TypeDefinition.FullName = "System.Boolean" with _ -> false)
            match v.Shape with
            | StringValue -> v
            | _ when isBool -> { Expr = HL.IfRawBool(rawNonZero v.Expr, stringLit "True", stringLit "False"); Shape = StringValue }
            | _ ->
                match tryFSharpStringOfValue v with
                | Some expr -> { Expr = expr; Shape = StringValue }
                | None -> bad "string conversion")
    | SymbolKeys.OpDefaultArg, [ opt; fallback ] ->
        pair opt fallback (fun o f -> lowerOptionDefaultValue f o)

    // --- LanguagePrimitives.IntrinsicFunctions ------------------------------------------------
    | SymbolKeys.GetArray, [ array; index ] ->
        pair array index (fun a i ->
            { Expr = withArrayBoundsCheck a.Shape a.Expr (idx i) [] (arrayGetForShape a.Shape)
              Shape = arrayElementShape a.Shape })
    | SymbolKeys.SetArray, [ array; index; value ] ->
        lowering {
            let! a = valueOf env array
            let! i = valueOf env index
            let! v = valueOf env value
            let valueId = freshIdent "bounds_value"
            let checked =
                match a.Shape with
                | ArrayValue _ ->
                    withArrayBoundsCheck a.Shape a.Expr (idx i) [ valueId, v.Expr ] (fun arr n ->
                        arraySetForShape a.Shape arr n { v with Expr = HL.Var valueId })
                | _ -> arraySetForShape a.Shape a.Expr (idx i) v
            return { Expr = HL.Seq(checked, unitLit); Shape = int32Shape }
        }
    | SymbolKeys.GetString, [ str; index ] ->
        pair str index (fun s i -> { Expr = stringCharChecked s.Expr (idx i); Shape = CharValue })

    // --- Operators.OperatorIntrinsics ----------------------------------------------------------
    // `a.[i..j]` desugars to GetArraySlice(a, start: int option, finish: int option). The bounds
    // are built by the desugaring itself, so they are always a literal Some/None right here; the
    // shared slice emitter takes an INCLUSIVE end and encodes an open upper bound as Int64.MaxValue.
    | SymbolKeys.GetArraySlice, [ array; startOpt; finishOpt ] ->
        let bound openEnd boundExpr =
            match stripDebugPoints boundExpr with
            | NewUnionCase(optionTy, case, caseArgs) ->
                match entityName (unionEntityOf boundExpr optionTy), case.Name, caseArgs with
                | (OptionEntity | ValueOptionEntity), ("None" | "ValueNone"), [] -> Lowering.result (intLit openEnd)
                | (OptionEntity | ValueOptionEntity), ("Some" | "ValueSome"), [ inner ] ->
                    Lowering.map idx (valueOf env inner)
                | _ -> pure (bad "array slice bound that is not a literal option")
            | _ -> pure (bad "array slice bound that is not a literal option")
        lowering {
            let! a = valueOf env array
            let! start = bound 0L startOpt
            let! finish = bound Int64.MaxValue finishOpt
            return lowerArraySliceValue a start finish
        }

    // --- set ----------------------------------------------------------------------------------
    // An F# Set is a cons list in this runtime (see shapeOfFSharpType), so `set xs` is the
    // seq->list conversion and Set.contains is the list scan. Both emitters are shared.
    // Building a Set from a sequence adds its elements one by one (see SETS AND MAPS).
    | SymbolKeys.CreateSet, [ source ]
    | SymbolKeys.SetOp FSharpSetOfList, [ source ]
    | SymbolKeys.SetOfSeq, [ source ] ->
        Lowering.map (setOfSequence resultShape) (immediateSequenceValue env source)
    | SymbolKeys.SetToList, [ source ] ->
        one source (fun v -> { treeToList v with Shape = resultShape })
    | SymbolKeys.SetToArray, [ source ] ->
        one source (fun v ->
            match tryLowerSeqToArrayConversionValue v with
            | Some expr -> { Expr = expr; Shape = resultShape }
            | None -> bad "Set.toArray")
    | SymbolKeys.SetCount, [ source ] ->
        one source (fun v -> { Expr = lowerLengthValue v; Shape = int32Shape })
    | SymbolKeys.SetIsEmpty, [ source ] ->
        one source (fun v -> { Expr = lowerIsEmptyValue v; Shape = int32Shape })
    | SymbolKeys.SetSingleton, [ item ] ->
        one item (fun v -> setAddValue v { Expr = listNilValue; Shape = resultShape })
    | SymbolKeys.SetMinElement, [ source ] ->
        one source (fun v ->
            match tryLowerCollectionHeadValue (treeToList v) with
            | Some lowered -> lowered
            | None -> bad "Set.minElement")
    | SymbolKeys.SetMaxElement, [ source ] ->
        one source (fun v ->
            match tryLowerCollectionTryLastValue (treeToList v) with
            | Some last -> { Expr = slottedOptionGet resultShape last.Expr; Shape = resultShape }
            | None -> bad "Set.maxElement")
    | SymbolKeys.SetRemove, [ item; source ] ->
        pair item source (fun x src -> { setRemoveValue x src with Shape = resultShape })
    | SymbolKeys.SetFilter, [ f; source ] ->
        lowering {
            let! src = valueOf env source
            let! filtered = lowerListFilterValue (applierOf env f) (treeToList src) false
            return setOfSequence resultShape filtered
        }
    | SymbolKeys.SetMap, [ f; source ] ->
        let apply = applierOf env f
        let elemShape = arrayElementShape resultShape
        let add : Applier =
            fun _ args ->
                lowering {
                    match args with
                    | [ acc; item ] ->
                        let! mapped = apply elemShape [ item ]
                        return setAddValue mapped acc
                    | _ -> return bad "Set.map step"
                }
        lowering {
            let! src = valueOf env source
            let! folded = lowerCollectionFoldValue add { Expr = listNilValue; Shape = resultShape } src
            return { folded with Shape = resultShape }
        }
    | SymbolKeys.SetFold, [ f; state; source ] ->
        lowering {
            let! initial = valueOf env state
            let! src = valueOf env source
            match src.Shape with
            | TypedSetValue elemShape ->
                let apply = applierOf env f
                return! lowerTreeFoldValue elemShape TreeSetValueShape initial src.Expr (fun acc cur ->
                    let kExpr, _ = treeKeyValueExprs elemShape TreeSetValueShape cur
                    apply UnknownValue [ acc; { Expr = kExpr; Shape = elemShape } ])
            | _ -> return! lowerCollectionFoldValue (applierOf env f) initial src
        }
    | SymbolKeys.SetIter, [ f; source ] ->
        lowering {
            let! src = valueOf env source
            match src.Shape with
            | TypedSetValue elemShape ->
                let apply = applierOf env f
                return! lowerTreeIterValue elemShape TreeSetValueShape src.Expr (fun cur ->
                    let kExpr, _ = treeKeyValueExprs elemShape TreeSetValueShape cur
                    Lowering.map (fun r -> r.Expr) (apply UnknownValue [ { Expr = kExpr; Shape = elemShape } ]))
            | _ -> return! lowerCollectionIterValue (applierOf env f) src
        }
    | (SymbolKeys.SetDifference | SymbolKeys.SetIntersect | SymbolKeys.SetIsSubset), [ left; right ] ->
        lowering {
            let! l = valueOf env left
            let! r = valueOf env right
            let rightId = freshIdent "set_other"
            let inRight (x: LoweredExpr) = setContainsValue x { r with Expr = HL.Var rightId }
            let test : Applier =
                fun _ args ->
                    match args with
                    | [ x ] when op = SymbolKeys.SetDifference ->
                        pure { Expr = Ops.op(Ops.FSharpBoolUnary Ops.BoolNot, [ (inRight x).Expr ]); Shape = int32Shape }
                    | [ x ] -> pure (inRight x)
                    | _ -> pure (bad "set operation step")
            let entries = treeToList l
            let! lowered =
                if op = SymbolKeys.SetIsSubset then lowerListPredicateFoldValue test entries false
                else Lowering.map (setOfSequence resultShape) (lowerListFilterValue test entries false)
            return { lowered with Expr = HL.Let([ rightId ], r.Expr, lowered.Expr) }
        }
    | SymbolKeys.SetOp FSharpSetContains, [ item; source ] ->
        pair item source setContainsValue
    | SymbolKeys.SetOp FSharpSetAdd, [ item; source ] ->
        pair item source setAddValue
    | SymbolKeys.SetOp FSharpSetExists, [ f; source ] ->
        Lowering.bind (fun v -> lowerListPredicateFoldValue (applierOf env f) (treeToList v) true) (valueOf env source)
    | SymbolKeys.SetOp FSharpSetForall, [ f; source ] ->
        Lowering.bind (fun v -> lowerListPredicateFoldValue (applierOf env f) (treeToList v) false) (valueOf env source)

    // --- option -------------------------------------------------------------------------------
    | SymbolKeys.OptionOp FSharpOptionIsSome, [ x ] ->
        lowering {
            match! tryFuseOptionPipeline env resultShape x (OptionIsSomeConsumer true) with
            | Some lowered -> return lowered
            | None ->
                let! v = valueOf env x
                return { Expr = privateOptionSomeTest v.Expr; Shape = int32Shape }
        }
    | SymbolKeys.OptionOp FSharpOptionIsNone, [ x ] ->
        lowering {
            match! tryFuseOptionPipeline env resultShape x (OptionIsSomeConsumer false) with
            | Some lowered -> return lowered
            | None ->
                let! v = valueOf env x
                return { Expr = HL.Op(ICmp(W64, Eq), [ privateOptionSomeTest v.Expr; intLit 0L ]); Shape = int32Shape }
        }
    | SymbolKeys.OptionOp FSharpOptionGet, [ x ] ->
        one x (fun v ->
            let elem = optionElementShape v.Shape
            { Expr = slottedOptionGet elem v.Expr; Shape = elem })
    | SymbolKeys.OptionDefaultValue, [ fallback; x ] ->
        lowering {
            match! tryFuseOptionPipeline env resultShape x (OptionDefaultValueConsumer fallback) with
            | Some lowered -> return lowered
            | None -> return! pair fallback x lowerOptionDefaultValue
        }
    | (SymbolKeys.OptionForAll | SymbolKeys.OptionExists | SymbolKeys.OptionIter | SymbolKeys.OptionFilter | SymbolKeys.OptionCount), _ ->
        lowering {
            let f, x =
                match args with
                | [ x ] -> None, x
                | [ f; x ] -> Some f, x
                | _ -> bad "Option operation"
            let! opt = valueOf env x
            let elemShape =
                match opt.Shape with
                | OptionValue elemShape
                | ValueOptionValue elemShape -> elemShape
                | other -> bad (sprintf "Option operation over a value of shape %A" other)
            let optId = freshIdent "option_op"
            let o = HL.Var optId
            let payload = { Expr = optionPayload elemShape o; Shape = elemShape }
            let! applied =
                if op = SymbolKeys.OptionCount then pure unit_
                else (applierOf env f.Value) int32Shape [ payload ]
            let body =
                match op with
                | SymbolKeys.OptionForAll -> HL.IfRawBool(privateOptionSomeTest o, applied.Expr, intLit 1L)
                | SymbolKeys.OptionExists -> HL.IfRawBool(privateOptionSomeTest o, applied.Expr, intLit 0L)
                | SymbolKeys.OptionIter -> HL.IfRawBool(privateOptionSomeTest o, HL.Seq(applied.Expr, unitLit), unitLit)
                | SymbolKeys.OptionCount -> HL.IfRawBool(privateOptionSomeTest o, intLit 1L, intLit 0L)
                | _ -> HL.IfRawBool(privateOptionSomeTest o, HL.IfRawBool(applied.Expr, o, lowerOptionNone ()), lowerOptionNone ())
            return { Expr = HL.Let([ optId ], opt.Expr, body)
                     Shape = (match op with SymbolKeys.OptionFilter -> opt.Shape | _ -> int32Shape) }
        }
    // `String.replicate n s`: a negative count throws, as in .NET.
    | SymbolKeys.StringReplicate, [ count; text ] ->
        pair count text (fun n t ->
            let nId, tId, accId, iId = freshIdent "replicate_n", freshIdent "replicate_s", freshIdent "replicate_acc", freshIdent "replicate_i"
            let nv, i = HL.Var nId, HL.Var iId
            { Expr =
                HL.Let(
                    [ nId ], coerceIntExpr W64 n.Expr n.Shape,
                    HL.Let(
                        [ tId ], t.Expr,
                        HL.IfRawBool(
                            rawLt nv (intLit 0L),
                            throwExn ArgumentChain (stringLit "The input must be non-negative. (Parameter 'count')"),
                            HL.Let(
                                [ accId ], fsharpResizeArrayNew (),
                                HL.Let(
                                    [ iId ], intLit 0L,
                                    HL.Seq(
                                        HL.rawBoolWhileLoop
                                            (rawLt i nv)
                                            (HL.Seq(
                                                fsharpResizeArrayPush (HL.Var accId) (HL.Var tId),
                                                HL.Set(iId, rawAdd i (intLit 1L)))),
                                        call "fsharp_string_builder_to_string" [ HL.Var accId ]))))))
              Shape = StringValue })
    | SymbolKeys.HashIdentityReference, _ -> pure { Expr = intLit 0L; Shape = UnknownValue }
    | SymbolKeys.OptionOp FSharpOptionDefaultWith, [ f; x ] ->
        lowering {
            match! tryFuseOptionPipeline env resultShape x (OptionDefaultWithConsumer f) with
            | Some lowered -> return lowered
            | None ->
                let! v = valueOf env x
                let elem = optionElementShape v.Shape
                let! fallback = applierOf env f elem [ unit_ ]
                let optionId = freshIdent "option_default_with"
                return
                    { Expr =
                        HL.Let(
                            [ optionId ],
                            v.Expr,
                            HL.IfRawBool(
                                privateOptionSomeTest (HL.Var optionId),
                                slottedOptionGet elem (HL.Var optionId),
                                fallback.Expr))
                      Shape = elem }
        }
    | SymbolKeys.OptionOp FSharpOptionOrElse, [ fallback; x ] ->
        pair fallback x lowerOptionOrElseValue
    | SymbolKeys.OptionOp FSharpOptionOrElseWith, [ f; x ] ->
        lowering {
            let! src = valueOf env x
            let! fallback = applierOf env f src.Shape [ unit_ ]
            let optionId = freshIdent "option_or_else_with"
            return
                { Expr =
                    HL.Let(
                        [ optionId ],
                        src.Expr,
                        HL.IfRawBool(
                            privateOptionSomeTest (HL.Var optionId),
                            HL.Var optionId,
                            fallback.Expr))
                  Shape = mergeBranchValueShape src.Shape fallback.Shape }
        }
    | SymbolKeys.OptionOp FSharpOptionFlatten, [ x ] -> one x lowerOptionFlattenValue
    | SymbolKeys.OptionOp FSharpOptionToList, [ x ] -> one x lowerOptionToListValue
    | SymbolKeys.OptionOp FSharpOptionMap, [ f; x ] ->
        lowering {
            match! tryFuseOptionPipeline env resultShape x (OptionMapConsumer f) with
            | Some lowered -> return lowered
            | None -> return! Lowering.bind (lowerOptionMapValue (applierOf env f)) (valueOf env x)
        }
    | SymbolKeys.OptionOp FSharpOptionBind, [ f; x ] ->
        lowering {
            match! tryFuseOptionPipeline env resultShape x (OptionBindConsumer f) with
            | Some lowered -> return lowered
            | None -> return! Lowering.bind (lowerOptionBindValue (applierOf env f)) (valueOf env x)
        }

    // --- map ----------------------------------------------------------------------------------
    | SymbolKeys.MapOp FSharpMapTryFind, [ key; source ] -> pair key source mapTryFindValue
    | SymbolKeys.MapOp FSharpMapFind, [ key; source ] -> pair key source mapFindValue
    | SymbolKeys.MapOp FSharpMapContainsKey, [ key; source ] ->
        pair key source (fun k src -> { Expr = rawNonZero (mapFindNode k src); Shape = int32Shape })
    | SymbolKeys.MapOp FSharpMapAdd, [ key; value; source ] ->
        lowering {
            let! k = valueOf env key
            let! v = valueOf env value
            let! src = valueOf env source
            return mapAddValue k v src
        }
    | SymbolKeys.MapOp FSharpMapRemove, [ key; source ] -> pair key source mapRemoveValue
    | SymbolKeys.MapOp FSharpMapIsEmpty, [ source ] ->
        one source (fun v -> { Expr = lowerIsEmptyValue v; Shape = int32Shape })
    | SymbolKeys.MapOp FSharpMapOfList, [ source ]
    | SymbolKeys.MapOfSeq, [ source ] ->
        Lowering.map (mapOfSequence resultShape) (immediateSequenceValue env source)
    | SymbolKeys.MapCount, [ source ] ->
        one source (fun v -> { Expr = lowerLengthValue v; Shape = int32Shape })
    | SymbolKeys.MapToList, [ source ] ->
        one source (fun v -> { mapAsEntryList v with Shape = resultShape })
    | SymbolKeys.MapToArray, [ source ] ->
        one source (fun v ->
            match tryLowerSeqToArrayConversionValue (mapAsEntryList v) with
            | Some expr -> { Expr = expr; Shape = resultShape }
            | None -> bad "Map.toArray")
    | (SymbolKeys.MapIter | SymbolKeys.MapFilter | SymbolKeys.MapExists | SymbolKeys.MapForAll), [ f; source ] ->
        let apply = applierOf env f
        let onEntry : Applier =
            fun expected args ->
                match args with
                | [ entry ] ->
                    let key, value = mapEntryParts entry
                    apply expected [ key; value ]
                | _ -> pure (bad "map operation step")
        lowering {
            let! src = valueOf env source
            match op, src.Shape with
            | SymbolKeys.MapIter, TypedMapValue(keyShape, valueShape) ->
                return! lowerTreeIterValue keyShape valueShape src.Expr (fun cur ->
                    let kExpr, vExpr = treeKeyValueExprs keyShape valueShape cur
                    Lowering.map (fun r -> r.Expr) (apply UnknownValue [ { Expr = kExpr; Shape = keyShape }; { Expr = vExpr; Shape = valueShape } ]))
            | SymbolKeys.MapFilter, TypedMapValue(keyShape, valueShape) ->
                let! folded = lowerTreeFoldValue keyShape valueShape { Expr = listNilValue; Shape = resultShape } src.Expr (fun acc cur ->
                    lowering {
                        let kExpr, vExpr = treeKeyValueExprs keyShape valueShape cur
                        let kId = freshOfShape "mfilt_k" keyShape
                        let vId = freshOfShape "mfilt_v" valueShape
                        let k = { Expr = HL.Var kId; Shape = keyShape }
                        let v = { Expr = HL.Var vId; Shape = valueShape }
                        let! keep = apply int32Shape [ k; v ]
                        return
                            { Expr =
                                HL.Let([ kId ], kExpr,
                                    HL.Let([ vId ], vExpr,
                                        HL.IfRawBool(rawNonZero keep.Expr, (mapAddValue k v acc).Expr, acc.Expr)))
                              Shape = resultShape }
                    })
                return { folded with Shape = resultShape }
            | _ ->
                let entries = mapAsEntryList src
                match op with
                | SymbolKeys.MapIter -> return! lowerCollectionIterValue onEntry entries
                | SymbolKeys.MapFilter ->
                    let! filtered = lowerListFilterValue onEntry entries false
                    return mapOfEntryList resultShape filtered
                | SymbolKeys.MapExists -> return! lowerListPredicateFoldValue onEntry entries true
                | _ -> return! lowerListPredicateFoldValue onEntry entries false
        }
    | SymbolKeys.KeyValuePattern, [ entry ] ->
        one entry (fun v -> { v with Shape = resultShape })
    | SymbolKeys.MapOp FSharpMapToSeq, [ source ] ->
        one source (fun v -> { mapAsEntryList v with Shape = resultShape })
    | SymbolKeys.MapOp FSharpMapMap, [ f; source ] ->
        let apply = applierOf env f
        let resultValueShape = snd (mapShapesOf resultShape)
        let add : Applier =
            fun _ args ->
                lowering {
                    match args with
                    | [ acc; entry ] ->
                        let key, value = mapEntryParts entry
                        let! mapped = apply resultValueShape [ key; value ]
                        return mapAddValue key mapped acc
                    | _ -> return bad "Map.map step"
                }
        lowering {
            let! src = valueOf env source
            let! folded = lowerCollectionFoldValue add { Expr = listNilValue; Shape = resultShape } (mapAsEntryList src)
            return { folded with Shape = resultShape }
        }
    | SymbolKeys.MapOp FSharpMapFold, [ f; state; source ] ->
        lowering {
            let! initial = valueOf env state
            let! src = valueOf env source
            match src.Shape with
            | TypedMapValue(keyShape, valueShape) ->
                let apply = applierOf env f
                return! lowerTreeFoldValue keyShape valueShape initial src.Expr (fun acc cur ->
                    let kExpr, vExpr = treeKeyValueExprs keyShape valueShape cur
                    apply UnknownValue [ acc; { Expr = kExpr; Shape = keyShape }; { Expr = vExpr; Shape = valueShape } ])
            | _ -> return! lowerMapFoldValue (applierOf env f) initial (mapAsEntryList src)
        }
    | SymbolKeys.MapOp FSharpMapChange, [ key; f; source ] ->
        lowering {
            let! k = valueOf env key
            let! src = valueOf env source
            return! lowerMapChangeApplier env k f src
        }
    | SymbolKeys.StringModuleOp FSharpStringConcat, [ sep; source ] ->
        lowering {
            let! s = valueOf env sep
            let! src = immediateSequenceValue env source
            return match tryLowerStringConcatValue s src with
                   | Some lowered -> lowered
                   | None -> bad "String.concat"
        }
    | SymbolKeys.StringMap, [ f; source ] ->
        lowering {
            let! src = valueOf env source
            let apply = applierOf env f
            let sId, partsId, iId, lenId = freshIdent "strmap_s", freshIdent "strmap_parts", freshIdent "strmap_i", freshIdent "strmap_len"
            let sv, i = HL.Var sId, HL.Var iId
            let! mapped = apply CharValue [ { Expr = lowerStringCharCodeAtValue sv i; Shape = CharValue } ]
            return
                { Expr =
                    HL.Let(
                        [ sId ], src.Expr,
                        HL.Let(
                            [ partsId ], fsharpResizeArrayNew (),
                            HL.Let(
                                [ lenId ], fsharpStringLengthValue sv,
                                HL.Let(
                                    [ iId ], intLit 0L,
                                    HL.Seq(
                                        HL.rawBoolWhileLoop
                                            (rawLt i (HL.Var lenId))
                                            (HL.Seq(
                                                fsharpResizeArrayPush
                                                    (HL.Var partsId)
                                                    (strFromCharCode (dwTaggedInt (coerceIntExpr W64 mapped.Expr mapped.Shape))),
                                                HL.Set(iId, rawAdd i (intLit 1L)))),
                                        call "fsharp_string_builder_to_string" [ HL.Var partsId ])))))
                  Shape = StringValue }
        }
    | SymbolKeys.StringModuleOp FSharpStringFilter, [ f; source ] ->
        Lowering.bind (lowerStringFilterValue (applierOf env f)) (valueOf env source)

    // --- collection modules -------------------------------------------------------------------
    | SymbolKeys.CollectionToList _, [ source ]
    | SymbolKeys.CollectionOfSeq SymbolKeys.ListModule, [ source ]
    | SymbolKeys.CollectionOfArray SymbolKeys.ListModule, [ source ]
    | SymbolKeys.CollectionOfList SymbolKeys.SeqModule, [ source ]
    | SymbolKeys.CollectionOfArray SymbolKeys.SeqModule, [ source ]
    | SymbolKeys.CollectionOfSeq SymbolKeys.SeqModule, [ source ] ->
        Lowering.map (fun src ->
            match tryLowerSeqToListConversionValue src with
            | Some lowered -> lowered
            | None -> bad "toList") (immediateSequenceValue env source)
    | SymbolKeys.CollectionToArray _, [ source ]
    | SymbolKeys.CollectionOfSeq SymbolKeys.ArrayModule, [ source ]
    | SymbolKeys.CollectionOfList SymbolKeys.ArrayModule, [ source ] ->
        lowering {
            match! tryFuseListPipeline env [] source (ListToArrayConsumer resultShape) with
            | Some lowered -> return lowered
            | None ->
                let! src = immediateSequenceValue env source
                return
                    match tryLowerSeqToArrayConversionValue src with
                    | Some expr -> { Expr = expr; Shape = resultShape }
                    | None -> bad "toArray"
        }
    | SymbolKeys.CollectionOfList SymbolKeys.ListModule, [ source ]
    | SymbolKeys.CollectionOfArray SymbolKeys.ArrayModule, [ source ] -> valueOf env source
    | SymbolKeys.ListItem, [ index; source ] ->
        pair index source (fun i src ->
            { Expr = lowerListItemValue (arrayElementShape src.Shape) src.Expr (idx i); Shape = arrayElementShape src.Shape })
    | SymbolKeys.ListTryItem, [ index; source ] ->
        pair index source (fun i src -> lowerListTryItemValue (idx i) src)
    | SymbolKeys.ListTail, [ source ] ->
        one source (fun src -> { Expr = listNonEmptyOrThrow EmptyListModuleFunction src.Expr listTailUnchecked; Shape = src.Shape })
    | SymbolKeys.ListSingleton, [ item ] ->
        one item (fun v -> { Expr = listConsWithHeadShape v.Expr listNilValue v.Shape; Shape = ListValue v.Shape })
    | SymbolKeys.ArrayZeroCreate, [ length ] ->
        lowering {
            let! n = valueOf env length
            let elemShape = arrayElementShape resultShape
            let elemTy = (instantiate env e.Type).StripAbbreviations().GenericArguments[0]
            match tryStructRecordDefault elemTy elemShape with
            | None ->
                return lowerArrayCreateValue elemShape n { Expr = intLit 0L; Shape = elemShape }
            | Some(value, true) ->
                // A field update to one element must not change any other element's default.
                return! lowerArrayInitValue (fun _ _ -> pure { Expr = value; Shape = elemShape }) elemShape n
            | Some(value, false) ->
                // Immutable defaults can share one record. Don't allocate it for an empty array.
                let lenId = freshIdent "array_zero_create_len"
                let len = HL.Var lenId
                let fill = HL.IfRawBool(HL.Op(ICmp(W32, Gt), [ len; intLit 0L ]), value, dwJsNullLit)
                let result = lowerArrayCreateValue elemShape { n with Expr = len } { Expr = fill; Shape = elemShape }
                return { result with Expr = HL.Let([ lenId ], n.Expr, result.Expr) }
        }
    | SymbolKeys.ArraySub, [ source; start; count ] ->
        lowering {
            let! src = valueOf env source
            let! startValue = valueOf env start
            let! countValue = valueOf env count
            let sourceId = freshIdent "array_sub_source"
            let startId = freshIdent "array_sub_start"
            let s = HL.Var startId
            let sliced =
                lowerArraySliceValue
                    { src with Expr = HL.Var sourceId }
                    s
                    (HL.Op(ISub W64, [ HL.Op(IAdd W64, [ s; idx countValue ]); intLit 1L ]))
            return
                { sliced with
                    Expr = HL.Let([ sourceId ], src.Expr, HL.Let([ startId ], idx startValue, sliced.Expr)) }
        }
    | SymbolKeys.ArrayCreate, [ length; value ] ->
        pair length value (lowerArrayCreateValue (arrayElementShape resultShape))
    | SymbolKeys.CollectionConcat _, [ source ] ->
        Lowering.map (fun src ->
            match resultShape with
            | ArrayValue _ ->
                match tryLowerArrayConcatValue src with
                | Some lowered -> lowered
                | None -> bad "Array.concat"
            | _ -> lowerListConcatValue src) (immediateSequenceValue env source)

    // `List.truncate n xs` / `Array.truncate n a`: at most n elements; never throws.
    | SymbolKeys.CollectionTruncate SymbolKeys.ArrayModule, [ count; source ] ->
        pair count source lowerArrayTruncateValue
    | SymbolKeys.CollectionTruncate SymbolKeys.ListModule, [ count; source ] ->
        pair count source (fun c src ->
            let sourceId = freshIdent "list_truncate_source"
            let countId = freshIdent "list_truncate_count"
            let lenId = freshIdent "list_truncate_len"
            let srcVar = { src with Expr = HL.Var sourceId }
            let taken = lowerListTakeValue { Expr = HL.Var countId; Shape = int32Shape } srcVar
            { taken with
                Expr =
                    HL.Let(
                        [ sourceId ],
                        src.Expr,
                        HL.Let(
                            [ countId ],
                            idx c,
                            HL.Let(
                                [ lenId ],
                                lowerLengthValue srcVar,
                                HL.Seq(
                                    HL.IfRawBool(
                                        HL.Op(ICmp(W64, Gt), [ HL.Var countId; HL.Var lenId ]),
                                        HL.Set(countId, HL.Var lenId),
                                        HL.IfRawBool(HL.Op(ICmp(W64, Lt), [ HL.Var countId; intLit 0L ]), HL.Set(countId, intLit 0L), unitLit)),
                                    taken.Expr)))) })
    | SymbolKeys.ListPartition, [ predicate; source ] ->
        lowering {
            let! src = valueOf env source
            let! partition = lowerListPartitionValue (applierOf env predicate) src
            return { partition with Shape = resultShape }
        }
    | SymbolKeys.ArrayCopy, [ source ] ->
        one source (fun src -> { Expr = lowerArrayCopyValue src; Shape = resultShape })
    | SymbolKeys.ArrayToSeq, [ source ] ->
        one source (fun src ->
            match tryLowerSeqToListConversionValue src with
            | Some lowered -> { lowered with Shape = resultShape }
            | None -> bad "Array.toSeq")
    | SymbolKeys.SeqCast, [ source ] ->
        one source (fun src ->
            if equalValueShapes (arrayElementShape src.Shape) (arrayElementShape resultShape) then { src with Shape = resultShape }
            else bad (sprintf "Seq.cast from %A to %A (a representation change)" src.Shape resultShape))
    | SymbolKeys.Array2DCreate, [ rows; cols; value ] ->
        lowering {
            let! r = valueOf env rows
            let! c = valueOf env cols
            let! v = valueOf env value
            return lowerArray2DCreateValue (match resultShape with Array2DValue elem -> elem | _ -> UnknownValue) r c v
        }
    | SymbolKeys.GetArray2D, [ array; row; col ] ->
        lowering {
            let! a = valueOf env array
            let! r = valueOf env row
            let! c = valueOf env col
            let elem = match a.Shape with Array2DValue elem -> elem | _ -> UnknownValue
            let arrayId = freshIdent "array2d_get"
            return { Expr = HL.Let([ arrayId ], a.Expr, lowerArray2DGet elem (HL.Var arrayId) r c); Shape = elem }
        }
    | SymbolKeys.SetArray2D, [ array; row; col; value ] ->
        lowering {
            let! a = valueOf env array
            let! r = valueOf env row
            let! c = valueOf env col
            let! v = valueOf env value
            let elem = match a.Shape with Array2DValue elem -> elem | _ -> UnknownValue
            let arrayId = freshIdent "array2d_set"
            return { Expr = HL.Let([ arrayId ], a.Expr, HL.Seq(lowerArray2DSet elem (HL.Var arrayId) r c v, unitLit))
                     Shape = int32Shape }
        }
    | SymbolKeys.Array2DLength dimension, [ array ] ->
        one array (fun a ->
            let elem = match a.Shape with Array2DValue elem -> elem | _ -> UnknownValue
            let arrayId = freshIdent "array2d_len"
            let arr = HL.Var arrayId
            let cols = fsharpPackedFieldGetSmi arr 0L
            let body =
                if dimension = 2 then cols
                else
                    let colsId = freshIdent "array2d_cols"
                    HL.Let(
                        [ colsId ],
                        cols,
                        HL.IfRawBool(
                            rawEq (HL.Var colsId) (intLit 0L),
                            intLit 0L,
                            HL.Op(IDiv W64, [ arrayLengthForShape (ArrayValue elem) (array2DDataExpr elem arr); HL.Var colsId ])))
            { Expr = HL.Let([ arrayId ], a.Expr, body); Shape = int32Shape })
    | SymbolKeys.CreateDictionary, [ pairs ] ->
        Lowering.map (fun src ->
            match resultShape, tryLowerSeqToListConversionValue src with
            | DictionaryValue(keyShape, valueShape), Some entries ->
                let pairShape = TupleValue [ keyShape; valueShape ]
                let dictId = freshIdent "dict_result"
                let curId = freshIdent "dict_cur"
                let pairId = freshIdent "dict_pair"
                let cur = HL.Var curId
                let pair = HL.Var pairId
                let elemShapes = [ keyShape; valueShape ]
                let store =
                    hashSet keyShape valueShape (HL.Var dictId) (tupleSlotValue elemShapes pair 0) (tupleSlotValue elemShapes pair 1)
                let loop =
                    HL.rawBoolWhileLoop
                        (listIsConsRaw cur)
                        (HL.Let(
                            [ pairId ],
                            listHeadValueForShape pairShape cur,
                            HL.Seq(store, HL.Set(curId, listTailUnchecked cur))))
                { Expr = HL.Let([ dictId ], flatHashTableNew keyShape valueShape true, HL.Let([ curId ], entries.Expr, HL.Seq(loop, HL.Var dictId))); Shape = resultShape }
            | _ -> bad "dict") (immediateSequenceValue env pairs)
    | SymbolKeys.CollectionOp(colMod, collOp), _ -> lowerCollectionOp env e colMod collOp resultShape args
    | _ -> pure (bad "no lowering")
/// Force a `lazy` cell (see LazyCreate): run the thunk on the first force, read the slot after.
and private lowerLazyForce (cell: LoweredExpr) : LoweredExpr =
    let valueShape =
        match cell.Shape with
        | LazyValue inner -> inner
        | other -> failwithf "typed-lower: forcing a value of shape %A, not a lazy" other
    let shapes = lazyCellShapes valueShape
    let cellId = freshIdent "lazy_cell"
    // What the thunk returns.
    let valueId = freshOfShape "lazy_value" valueShape
    let c = HL.Var cellId
    { Expr =
        HL.Let(
            [ cellId ],
            cell.Expr,
            HL.IfRawBool(
                HL.Op(ICmp(W64, Ne), [ cellGet shapes 0 c; intLit 0L ]),
                cellGet shapes 1 c,
                HL.Let(
                    [ valueId ],
                    HL.PlainClosureCall(cellGet shapes 2 c, [ unitLit ]),
                    HL.Seq(
                        cellSet shapes 1 c (HL.Var valueId),
                        HL.Seq(cellSet shapes 0 c (intLit 1L), HL.Var valueId)))))
      Shape = valueShape }

/// Throw the exception bound by the innermost enclosing `with` handler again.
and private rethrowCurrent env (e: FSharpExpr) : HL.Expr =
    match env.Handlers with
    | exnId :: _ -> HL.Throw(0, [ HL.Var exnId ])
    | [] -> unsupported "rethrow outside a `with` handler" e

/// The List/Array/Seq module operations. The SOURCE module is not consulted: the checker gives
/// the exact argument shape (cons list vs array vs seq) and the exact result type, and every
/// emitter below dispatches on those - which is precisely what the legacy front-end had to guess.
and private lowerCollectionOp env (e: FSharpExpr) (colMod: SymbolKeys.CollectionModule) (op: FSharpCollectionOperation) (resultShape: ValueShape) (args: FSharpExpr list) : Lowering<LoweredExpr> =
    let bad what =
        failwithf
            "typed-lower: %s for %A with %d args at %s(%d,%d)"
            what op args.Length e.Range.FileName e.Range.StartLine e.Range.StartColumn
    let expect (o: LoweredExpr option) what =
        match o with
        | Some lowered -> lowered
        | None -> bad what
    let wantsArray = match resultShape with ArrayValue _ -> true | _ -> false
    let resultElem = arrayElementShape resultShape
    let immediate f source = Lowering.map f (immediateSequenceValue env source)
    let withSource f source = Lowering.bind f (immediateSequenceValue env source)
    let withApplier f fn source =
        withSource (f (applierOf env fn)) source

    lowering {
        let fusedRequest =
            if colMod = SymbolKeys.ListModule && not wantsArray then
                match op, args with
                | FSharpCollectionMap, [ f; source ] ->
                    Some([ { Kind = ListMapStage(f, resultElem); StageLambdas = [] } ], source, ListTailConsConsumer)
                | FSharpCollectionMapi, [ f; source ] ->
                    Some([ { Kind = ListMapiStage(f, resultElem); StageLambdas = [] } ], source, ListTailConsConsumer)
                | FSharpCollectionFilter, [ f; source ] ->
                    Some([ { Kind = ListFilterStage f; StageLambdas = [] } ], source, ListTailConsConsumer)
                | FSharpCollectionChoose, [ f; source ] ->
                    Some([ { Kind = ListChooseStage f; StageLambdas = [] } ], source, ListTailConsConsumer)
                | FSharpCollectionFold, [ f; state; source ] ->
                    Some([], source, ListFoldConsumer(f, state))
                | FSharpCollectionSum, [ source ] ->
                    Some([], source, ListSumConsumer)
                | FSharpCollectionSumBy, [ f; source ] ->
                    Some([], source, ListSumByConsumer f)
                | FSharpCollectionExists, [ f; source ] ->
                    Some([], source, ListExistsConsumer(f, true))
                | FSharpCollectionForall, [ f; source ] ->
                    Some([], source, ListExistsConsumer(f, false))
                | FSharpCollectionIter, [ f; source ] ->
                    Some([], source, ListIterConsumer f)
                | FSharpCollectionTryPick, [ f; source ] ->
                    Some([], source, ListTryPickConsumer f)
                | FSharpCollectionTryFind, [ f; source ] ->
                    Some([], source, ListTryFindConsumer f)
                | _ -> None
            else
                None
        let runStandard () = lowering {
            match op, args with
            | FSharpCollectionLength, [ source ] ->
                return! immediate (fun src -> { Expr = lowerLengthValue src; Shape = int32Shape }) source
            | FSharpCollectionIsEmpty, [ source ] ->
                return! immediate (fun src -> { Expr = lowerIsEmptyValue src; Shape = int32Shape }) source
            | FSharpCollectionHead, [ source ] ->
                return! immediate (fun src -> expect (tryLowerCollectionHeadValue src) "head") source
            | FSharpCollectionTryHead, [ source ] ->
                return! immediate (fun src -> expect (tryLowerCollectionTryHeadValue src) "tryHead") source
            | FSharpCollectionTryLast, [ source ] ->
                return! immediate (fun src -> expect (tryLowerCollectionTryLastValue src) "tryLast") source
            | FSharpCollectionRev, [ source ] ->
                return! immediate (fun src -> expect (tryLowerCollectionRevValue src) "rev") source
            | FSharpCollectionDistinct, [ source ] ->
                return! withSource (lowerOrderedKeys None wantsArray) source
            | FSharpCollectionContains, [ item; source ] ->
                let! itemValue = valueOf env item
                let! src = immediateSequenceValue env source
                return expect (tryLowerCollectionContainsValue false false itemValue src) "contains"
            | FSharpCollectionAppend, [ left; right ] ->
                let! l = immediateSequenceValue env left
                let! r = immediateSequenceValue env right
                return if wantsArray then expect (tryLowerArrayAppendValue l r) "Array.append" else lowerListAppendValues l r
            | FSharpCollectionSum, [ source ] ->
                return! immediate (fun src -> expect (tryLowerCollectionSumValue src) "sum") source
            | FSharpCollectionMax, [ source ] ->
                return! immediate (fun src -> expect (tryLowerCollectionMinMaxValue (ICmp(W64, Gt)) 2L src) "max") source
            | FSharpCollectionMin, [ source ] ->
                return! immediate (fun src -> expect (tryLowerCollectionMinMaxValue (ICmp(W64, Lt)) (floatCompareCodeForIntCmp (ICmp(W64, Lt))) src) "min") source
            | FSharpCollectionTake, [ count; source ] ->
                let! c = valueOf env count
                let! src = immediateSequenceValue env source
                return if wantsArray then expect (tryLowerArrayTruncateValue c src) "truncate" else expect (tryLowerListTakeValue c src) "take"
            | FSharpCollectionSkip, [ count; source ] ->
                let! c = valueOf env count
                let! src = immediateSequenceValue env source
                return expect (tryLowerListSkipValue c src) "skip"
            | FSharpCollectionSort, [ source ] ->
                return! withSource (lowerSortWith Ascending wantsArray) source
            | FSharpCollectionMap, [ f; source ] ->
                return! withApplier (fun apply src ->
                    if wantsArray then lowerArrayMapValueWithResultShape apply resultElem src
                    else lowerListMapValueWithResultShape apply resultElem src) f source
            | FSharpCollectionMapi, [ f; source ] ->
                return! withApplier (fun apply src ->
                    if wantsArray then lowerArrayMapiValueWithResultShape apply resultElem src
                    else lowerListMapiValueWithResultShape apply resultElem src) f source
            | FSharpCollectionMap2, [ f; left; right ] ->
                let! l = immediateSequenceValue env left
                let! r = immediateSequenceValue env right
                return! lowerListMap2Value (applierOf env f) l r
            | FSharpCollectionFilter, [ f; source ] ->
                return! withApplier (fun apply src ->
                    if wantsArray then lowerArrayFilterValue apply src
                    else lowerListFilterValue apply src false) f source
            | FSharpCollectionChoose, [ f; source ] ->
                return! withApplier (fun apply src ->
                    if wantsArray then lowerArrayFilterToListValue apply src true
                    else lowerListFilterValue apply src true) f source
            | FSharpCollectionFold, [ f; state; source ] ->
                let! initial = valueOf env state
                let! src = immediateSequenceValue env source
                return! lowerCollectionFoldValue (applierOf env f) initial src
            | FSharpCollectionIter, [ f; source ] ->
                return! withApplier lowerCollectionIterValue f source
            | FSharpCollectionIteri, [ f; source ] ->
                return! withApplier lowerCollectionIteriValue f source
            | FSharpCollectionExists, [ f; source ] ->
                return! withApplier (fun apply src -> lowerListPredicateFoldValue apply src true) f source
            | FSharpCollectionForall, [ f; source ] ->
                return! withApplier (fun apply src -> lowerListPredicateFoldValue apply src false) f source
            | FSharpCollectionCollect, [ f; source ] ->
                return! withApplier lowerListCollectValue f source
            | FSharpCollectionCountBy, [ f; source ] ->
                return! withSource (lowerOrderedKeys (Some(applierOf env f)) wantsArray) source
            | FSharpCollectionSortBy, [ f; source ] ->
                return! withSource (lowerSortWith (ByKey(applierOf env f)) wantsArray) source
            | FSharpCollectionSortWith, [ f; source ] ->
                return! withSource (lowerSortWith (WithComparer(applierOf env f)) wantsArray) source
            | FSharpCollectionFind, [ f; source ] ->
                return! withApplier (fun apply src -> lowerListFindValue apply src false) f source
            | FSharpCollectionTryFind, [ f; source ] ->
                return! withApplier (fun apply src -> lowerListFindValue apply src true) f source
            | FSharpCollectionTryFindBack, [ f; source ] ->
                return! withApplier lowerListTryFindBackValue f source
            | FSharpCollectionTryFindIndex, [ f; source ] ->
                return! withApplier lowerListTryFindIndexValue f source
            | FSharpCollectionTryPick, [ f; source ] ->
                return! withApplier lowerListTryPickValue f source
            | FSharpCollectionSkipWhile, [ f; source ] ->
                return! withApplier lowerListSkipWhileValue f source
            | FSharpCollectionSumBy, [ f; source ] ->
                return! withApplier (fun apply src ->
                    match src.Shape with
                    | ListValue _ -> lowerListSumByValue apply src
                    | _ -> lowerIndexedCollectionSumByValue apply src) f source
            | FSharpCollectionMinBy, [ f; source ] ->
                return! withApplier (fun apply src ->
                    match src.Shape with
                    | ListValue _ -> lowerListMinMaxByValue apply (ICmp(W64, Lt)) (floatCompareCodeForIntCmp (ICmp(W64, Lt))) src
                    | _ -> lowerIndexedCollectionMinMaxByValue apply (ICmp(W64, Lt)) (floatCompareCodeForIntCmp (ICmp(W64, Lt))) src) f source
            | FSharpCollectionMaxBy, [ f; source ] ->
                return! withApplier (fun apply src ->
                    match src.Shape with
                    | ListValue _ -> lowerListMinMaxByValue apply (ICmp(W64, Gt)) 2L src
                    | _ -> lowerIndexedCollectionMinMaxByValue apply (ICmp(W64, Gt)) 2L src) f source
            | _ -> return bad "no lowering"
        }
        match fusedRequest with
        | Some(trailingStages, source, consumer) ->
            match! tryFuseListPipeline env trailingStages source consumer with
            | Some lowered -> return lowered
            | None -> return! runStandard ()
        | None -> return! runStandard ()
    }

/// Distinct and countBy never delete: the table's entries are dense, in first-seen order.
/// Keep the original key on a hit. Once counting stops, entries are immutable (key,count)
/// tuples and can be returned directly, without copying the keys or rebuilding prefixes.
and private lowerOrderedKeys (projection: Applier option) wantsArray (source: LoweredExpr) : Lowering<LoweredExpr> =
    let srcId, curId = freshIdent "keys_source", freshIdent "keys_cursor"
    let cursor = sourceCursor source srcId curId
    let itemId, keyId = freshIdent "keys_item", freshIdent "keys_key"
    let tableId = freshIdent "keys_table" |> Ident.withKind ValueKind.Value
    let hashId, foundId = freshOfShape "keys_hash" int64Shape, freshOfShape "keys_found" int64Shape
    let item = { Expr = HL.Var itemId; Shape = arrayElementShape source.Shape }
    let table, key, hash, found = HL.Var tableId, HL.Var keyId, HL.Var hashId, HL.Var foundId
    let hasValues = projection.IsSome
    lowering {
        let! projected =
            match projection with
            | Some apply -> apply UnknownValue [ item ]
            | None -> Lowering.result item
        let shape = projected.Shape
        let fns = if hasValues then hashTableFnsOf shape int32Shape else hashSetFnsOf shape
        let find = HL.PlainClosureCall(HL.Var fns.FindHashed, [ table; key; hash ])
        let lookup =
            match shape with
            | FloatValue | RawFloat64Value ->
                // F# structural equality, unlike Dictionary's default comparer, separates NaNs.
                HL.IfRawBool(structuralEq shape key key, find, intLit -1L)
            | _ -> find
        let hit =
            match projection with
            | None -> intLit 0L
            | Some _ ->
                let valsId = freshIdent "keys_vals" |> Ident.withKind ValueKind.Value
                let vals = HL.Var valsId
                HL.Let(
                    [ valsId ],
                    cellGet flatHashTableShapes 5 table,
                    emitIgnored (fsharpArraySetScalar vals found (rawAdd (flatHashArrayGet int32Shape vals found) (intLit 1L))) (intLit 0L))
        let add = HL.PlainClosureCall(HL.Var fns.AddNew, [ table; key; intLit 1L; hash ])
        let step =
            HL.Let([ itemId ], cursor.Item,
                HL.Let([ keyId ], projected.Expr,
                    HL.Let([ hashId ], tableKeyHash shape key,
                        HL.Let([ foundId ], lookup,
                            HL.Seq(HL.IfRawBool(rawGe found (intLit 0L), hit, emitIgnored add (intLit 0L)), cursor.Advance)))))
        let output =
            if wantsArray then
                let outElemShape = if hasValues then TupleValue [ shape; int32Shape ] else shape
                let outArrId = freshIdent "keys_out_arr" |> Ident.withKind ValueKind.Value
                let keysArrId = freshIdent "keys_out_keys" |> Ident.withKind ValueKind.Value
                let valsArrId = freshIdent "keys_out_vals" |> Ident.withKind ValueKind.Value
                let hashesArrId = freshIdent "keys_out_hashes" |> Ident.withKind ValueKind.Value
                let lenId = freshOfShape "keys_out_len" int64Shape
                let iId = freshOfShape "keys_out_i" int64Shape
                let outIdxId = freshOfShape "keys_out_pos" int64Shape
                let outArr, keysArr, valsArr, hashesArr =
                    HL.Var outArrId, HL.Var keysArrId, HL.Var valsArrId, HL.Var hashesArrId
                let len, i, outIdx = HL.Var lenId, HL.Var iId, HL.Var outIdxId
                let outItem =
                    if hasValues then
                        slottedTupleNew [ shape; int32Shape ] [ flatHashArrayGet shape keysArr i; flatHashArrayGet int32Shape valsArr i ]
                    else
                        flatHashArrayGet shape keysArr i
                let fillLoop =
                    HL.Let(
                        [ lenId ],
                        flatHashTableEntryLen table,
                        HL.Let(
                            [ iId ],
                            intLit 0L,
                            HL.Let(
                                [ outIdxId ],
                                intLit 0L,
                                HL.Seq(
                                    HL.rawBoolWhileLoop
                                        (rawLt i len)
                                        (HL.Seq(
                                            HL.IfRawBool(
                                                rawNonZero (arrayGetForShape flatHashIntArrayShape hashesArr i),
                                                HL.Seq(
                                                    flatArraySet outElemShape outArr outIdx outItem,
                                                    HL.Set(outIdxId, rawAdd outIdx (intLit 1L))),
                                                intLit 0L),
                                            HL.Set(iId, rawAdd i (intLit 1L)))),
                                    outArr))))
                let withArrs =
                    if hasValues then HL.Let([ valsArrId ], flatHashTableValues table, fillLoop) else fillLoop
                { Expr =
                    HL.Let(
                        [ outArrId ],
                        fsharpFixedArrayAlloc outElemShape (hashTableCount table),
                        HL.Let(
                            [ keysArrId ],
                            flatHashTableKeys table,
                            HL.Let(
                                [ hashesArrId ],
                                flatHashTableHashes table,
                                withArrs)))
                  Shape = ArrayValue outElemShape }
            else
                let kind = if hasValues then DictionaryValue(shape, int32Shape) else HashSetValue shape
                hashTableToListValue { Expr = table; Shape = kind }
        let body =
            HL.Let([ srcId ], cursor.Source,
                HL.Let([ tableId ], flatHashTableNew shape int32Shape hasValues,
                    HL.Let([ curId ], cursor.Start,
                        HL.Seq(HL.rawBoolWhileLoop cursor.HasMore step, output.Expr))))
        return { output with Expr = body }
    }

/// Stable bottom-up mergesort. Insertion sort small runs, then merge backwards using a
/// single half-size buffer for right runs. A projection is a second column, evaluated in
/// source order before sorting. Move stored slots, not decoded values (notably int64/float).
and private lowerSortWith order returnArray (source: LoweredExpr) : Lowering<LoweredExpr> =
    let elem = arrayElementShape source.Shape
    let arrayShape = ArrayValue elem
    let runLength = 16L
    let zero, one, run = intLit 0L, intLit 1L, intLit runLength
    let bind id value body = HL.Let([ id ], value, body)
    let inc id = HL.Set(id, rawAdd (HL.Var id) one)
    let dec id = HL.Set(id, rawSub (HL.Var id) one)
    let arrayId, lenId = freshIdent "sort_items", freshIdent "sort_length"
    let items, len = HL.Var arrayId, HL.Var lenId
    let bounded endExpr = HL.IfRawBool(rawLt endExpr len, endExpr, len)
    let keyId, pId = freshIdent "sort_keys", freshIdent "sort_project"
    let p = HL.Var pId
    lowering {
        let! projected =
            match order with
            | ByKey apply ->
                apply UnknownValue [ { Expr = arrayGetForShape arrayShape items p; Shape = elem } ]
                |> Lowering.map Some
            | _ -> Lowering.result None
        let column shape id =
            shape, id, freshIdent "sort_buffer", Ident.withKind (aggregateSlotBitsKind shape) (freshIdent "sort_saved")
        let values = column elem arrayId
        let columns =
            match projected with
            | None -> [ values ]
            | Some key -> [ column key.Shape keyId; values ]
        let shape, keysId, tempId, savedId = List.head columns
        let read id i = arrayGetForShape (ArrayValue shape) (HL.Var id) i
        let cmpId = freshOfShape "sort_compare" int32Shape
        let! wrap =
            match order with
            | WithComparer apply ->
                let a, b = freshOfShape "sort_a" shape, freshOfShape "sort_b" shape
                apply int32Shape [ { Expr = HL.Var a; Shape = shape }; { Expr = HL.Var b; Shape = shape } ]
                |> Lowering.map (fun cmp body ->
                    HL.LetRec([ cmpId, HL.Params.plain [ a; b ], None, coerceIntExpr W64 cmp.Expr cmp.Shape ], body))
            | _ -> Lowering.result id
        let after left right =
            let a, b = match order with Descending -> right, left | _ -> left, right
            match order, shape with
            | WithComparer _, _ -> rawLt zero (HL.PlainClosureCall(HL.Var cmpId, [ a; b ]))
            | _, (IntValue _ | CharValue | EnumValue _) -> intCompareFor shape Gt a b
            | _ -> rawLt zero (structuralCompare shape a b)
        let write shape id i value =
            if isFSharpByteArrayElementShape shape then fsharpArraySetRawForShape shape (HL.Var id) i value
            else fsharpArraySetForElementShape shape (HL.Var id) i value
        let move fromBuffer src toBuffer dst =
            columns |> List.map (fun (s, data, buffer, _) ->
                let value = fsharpArrayGetRaw s (HL.Var(if fromBuffer then buffer else data)) src
                write s (if toBuffer then buffer else data) dst value) |> HL.seqList
        let startId, stopId = freshIdent "sort_start", freshIdent "sort_stop"
        let start, stop = HL.Var startId, HL.Var stopId
        let iId, jId = freshIdent "sort_i", freshIdent "sort_j"
        let i, j = HL.Var iId, HL.Var jId
        let insert =
            let prev = rawSub j one
            let prevId = freshIdent "sort_prev" |> Ident.withKind (aggregateSlotBitsKind shape)
            let load id = aggregateSlotLoadExprForShape shape (HL.Var id)
            let shift =
                let copy (s, data, _, _) =
                    let value = if data = keysId then HL.Var prevId else fsharpArrayGetRaw s (HL.Var data) prev
                    write s data j value
                bind prevId (fsharpArrayGetRaw shape (HL.Var keysId) prev)
                    (HL.IfRawBool(after (load prevId) (load savedId),
                        HL.Seq(HL.seqList (List.map copy columns), dec jId), HL.Break(0, [])))
            let restore = columns |> List.map (fun (s, data, _, saved) -> write s data j (HL.Var saved)) |> HL.seqList
            let body =
                bind jId i (HL.Seq(HL.rawBoolWhileLoop (rawLt start j) shift,
                                    HL.IfRawBool(rawLt j i, restore, zero)))
            List.foldBack (fun (s, data, _, saved) rest ->
                bind saved (fsharpArrayGetRaw s (HL.Var data) i) rest) columns body
        // Round i down to the beginning of its power-of-two run.
        let makeRuns =
            bind iId one (HL.rawBoolWhileLoop (rawLt i len)
                (HL.seqList [ HL.Set(startId, rawAnd i (intLit -runLength)); insert; inc iId ]))
        let widthId, midId = freshIdent "sort_width", freshIdent "sort_mid"
        let width, mid = HL.Var widthId, HL.Var midId
        let leftId, rightId, dstId = freshIdent "sort_left", freshIdent "sort_right", freshIdent "sort_dst"
        let left, right, dst = HL.Var leftId, HL.Var rightId, HL.Var dstId
        // The larger element goes last. On equal keys take the right one, retaining
        // the left one earlier. When the buffer empties the left prefix is in place.
        let merge =
            let takeLeft = HL.Seq(move false left false dst, dec leftId)
            let takeRight = HL.Seq(move true right false dst, dec rightId)
            let choose = HL.IfRawBool(rawLt left start, zero, after (read keysId left) (read tempId right))
            bind rightId zero (
                HL.seqList [
                    HL.rawBoolWhileLoop (rawLt (rawAdd mid right) stop)
                        (HL.Seq(move false (rawAdd mid right) true right, inc rightId))
                    dec rightId
                    bind leftId (rawSub mid one) (
                        bind dstId (rawSub stop one) (
                            HL.rawBoolWhileLoop (rawGe right zero)
                                (HL.Seq(HL.IfRawBool(choose, takeLeft, takeRight), dec dstId)))) ])
        let pass =
            HL.rawBoolWhileLoop (rawLt (rawAdd start width) len)
                (bind midId (rawAdd start width)
                    (bind stopId (bounded (rawAdd mid width))
                        (HL.Seq(HL.IfRawBool(after (read keysId (rawSub mid one)) (read keysId mid), merge, zero),
                            HL.Set(startId, stop)))))
        let mergeRuns =
            let loop = bind widthId run (HL.rawBoolWhileLoop (rawLt width len)
                                            (HL.seqList [ HL.Set(startId, zero); pass; HL.Set(widthId, rawAdd width width) ]))
            let half = HL.Op(IShrU W64, [ len; one ])
            List.foldBack (fun (s, _, buffer, _) rest -> bind buffer (fsharpFixedArrayAlloc s half) rest) columns loop
        let sort = wrap (bind startId zero (HL.Seq(makeRuns, HL.IfRawBool(rawLt run len, mergeRuns, zero))))
        let work =
            match projected with
            | None -> sort
            | Some key ->
                let store = fsharpArraySetValueForShape key.Shape (HL.Var keyId) p key
                // The private key column need only have enough capacity. Use the
                // inline allocator for short inputs instead of calling the runtime.
                let small = intLit 8L
                let alloc = HL.IfRawBool(rawLt small len, fsharpFixedArrayAlloc key.Shape len, fsharpFixedArrayAlloc key.Shape small)
                bind keyId alloc
                    (HL.Seq(bind pId zero (HL.rawBoolWhileLoop (rawLt p len) (HL.Seq(store, inc pId))), sort))
        // Conversion of a list already produces fresh storage. Array.sort* must not
        // mutate its argument, even when the projection or comparer raises.
        let copy =
            match source.Shape with
            | ArrayValue _ | JsArrayValue _ -> lowerArrayCopyValue source
            | _ -> lowerToArrayValue source
        let result = if returnArray then items else lowerArrayToListValue { Expr = items; Shape = arrayShape }
        return
            { Expr = bind arrayId copy (bind lenId (arrayLengthForShape arrayShape items)
                                           (HL.Seq(HL.IfRawBool(rawLt one len, work, zero), result)))
              Shape = if returnArray then arrayShape else ListValue elem }
    }

// ---------------------------------------------------------------------------
// INSTANCE MEMBERS on .NET / BCL objects (Dictionary, ResizeArray, HashSet, Stack,
// StringBuilder, F# Map instance members, and the System.String methods). Dispatch is by the
// checker-resolved (method compiled name, receiver ValueShape) - the receiver's static type IS
// its resolved identity, so this is the same symbol discipline as the intrinsic table above and
// mirrors the legacy front-end's `tryTypedFSharpInstanceMemberSemantic`. Every arm hands off to a
// SHARED LayoutIntrinsics emitter; there are no bodies here, only argument marshalling.
// ---------------------------------------------------------------------------

/// `Map.change key f m` - a direct port of the legacy `lowerMapChangeValue`, with the changer
/// function `f: 'v option -> 'v option` inlined through the Applier. Every step reuses a shared
/// map emitter.
and private lowerMapChangeApplier env (key: LoweredExpr) (fnExpr: FSharpExpr) (source: LoweredExpr) : Lowering<LoweredExpr> =
    let apply = applierOf env fnExpr
    let sourceId = freshIdent "map_change_source"
    let keyId = freshIdent "map_change_key"
    let currentId = freshIdent "map_change_current"
    let changedId = freshIdent "map_change_changed"
    let baseId = freshIdent "map_change_base"
    let keyShape, valueShape = mapKeyValueShapes source.Shape
    let entryShape = TupleValue [ keyShape; valueShape ]
    let keyValue = { key with Expr = HL.Var keyId }
    let sourceValue = { source with Expr = HL.Var sourceId }
    let current = mapTryFindValue keyValue sourceValue
    lowering {
        let! changed = apply (OptionValue valueShape) [ { Expr = HL.Var currentId; Shape = OptionValue valueShape } ]
        let withoutKey = mapRemoveValue keyValue sourceValue
        let newValue =
            { Expr = slottedOptionGet valueShape (HL.Var changedId); Shape = valueShape }
        let baseMap = { Expr = HL.Var baseId; Shape = TypedMapValue(keyShape, valueShape) }
        let added = mapAddValue keyValue newValue baseMap
        let body = HL.IfRawBool(privateOptionSomeTest (HL.Var changedId), added.Expr, HL.Var baseId)
        return
            { Expr =
                HL.Let(
                    [ sourceId ], source.Expr,
                    HL.Let(
                        [ keyId ], key.Expr,
                        HL.Let(
                            [ currentId ], current.Expr,
                            HL.Let(
                                [ changedId ], changed.Expr,
                                HL.Let([ baseId ], withoutKey.Expr, body)))))
              Shape = TypedMapValue(keyShape, valueShape) }
    }

/// `x |> f` / `f <| x` where `f` is an under-applied FSharp.Core intrinsic. Re-dispatch through the
/// intrinsic router with the piped arguments appended. `e` is the PIPE expression, so its type is the
/// application's result type - which is exactly what lowerIntrinsic needs for `resultShape`.
and private tryPipeIntoIntrinsic env (e: FSharpExpr) (f: FSharpExpr) (pipedArgs: FSharpExpr list) : Lowering<LoweredExpr option> =
    let symbolOf (mfv: FSharpMemberOrFunctionOrValue) =
        let entity =
            try match mfv.DeclaringEntity with Some ent -> ent.FullName | None -> ""
            with _ -> ""
        SymbolKeys.tryFind entity mfv.CompiledName
    // Gather the under-applied intrinsic's arguments without lowering the function to a closure.
    let rec resolveHead (headExpr: FSharpExpr) (gathered: FSharpExpr list) (remainingPiped: FSharpExpr list) : Lowering<LoweredExpr option> =
        match stripWrappers headExpr with
        | Application(h, _, appArgs) -> resolveHead h (appArgs @ gathered) remainingPiped
        | Call(objOpt, mfv, _, _, callArgs) ->
            match symbolOf mfv with
            | Some op -> Lowering.map Some (lowerIntrinsic env e op objOpt (callArgs @ gathered @ remainingPiped))
            | None -> Lowering.result None
        | Value mfv ->
            match symbolOf mfv with
            | Some op -> Lowering.map Some (lowerIntrinsic env e op None (gathered @ remainingPiped))
            | None -> Lowering.result None
        | _ -> Lowering.result None
    // Peel lambda bindings and eta-expansions without entering a second lowering driver.
    let rec go (g: FSharpExpr) (remainingPiped: FSharpExpr list) : Lowering<LoweredExpr option> =
        lowering {
            match resolveIntrinsicPipe [] g remainingPiped with
            | Some m ->
                registerMatchedLambdas env m.MatchedLambdas
                return! Lowering.map Some (lowerIntrinsic env e m.Op m.ObjOpt m.Args)
            | None ->
                match stripWrappers g with
                | Let((v, bind, _), body) when (match stripWrappers bind with Lambda _ -> true | _ -> false) ->
                    let id = freshIdent v.CompiledName
                    env.Lambdas[v] <- (stripWrappers bind, id)
                    env.LambdaUsedAsValue.Remove v |> ignore
                    return! go body remainingPiped
                | Let((v, bind, _), body) ->
                    let! bound = lower env bind
                    let id = bindSourceValue env v
                    let! lowered = go body remainingPiped
                    return lowered |> Option.map (fun value -> { value with Expr = HL.Let([ id ], bound, value.Expr) })
                | Lambda(p, lambdaBody) when not remainingPiped.IsEmpty ->
                    let! arg = valueOf env remainingPiped.Head
                    let id = bindSourceValue env p
                    let! lowered = go lambdaBody remainingPiped.Tail
                    return lowered |> Option.map (fun value -> { value with Expr = HL.Let([ id ], arg.Expr, value.Expr) })
                | other -> return! resolveHead other [] remainingPiped
        }
    go f pipedArgs

and private registerMatchedLambdas (env: Env) (lambdas: (FSharpMemberOrFunctionOrValue * FSharpExpr) list) =
    for v, body in lambdas do
        let id = freshIdent v.CompiledName
        env.Lambdas[v] <- (body, id)
        env.LambdaUsedAsValue.Remove v |> ignore

/// Fuse Option.map / Option.bind producer chains into their consumer in a single branch with
/// zero intermediate Some allocations, preserving evaluation order and lazy defaultWith thunks.
and private tryFuseOptionPipeline env (resultShape: ValueShape) (sourceExpr: FSharpExpr) (consumer: OptionPipelineConsumer) : Lowering<LoweredExpr option> =
    let stages, pendingLets, baseSrc = peelOptionProducers env sourceExpr
    if stages.IsEmpty then
        Lowering.result None
    else
        let hasBindStage = stages |> List.exists (function OptionBindStage _ -> true | _ -> false)
        let canFuse =
            match consumer with
            | OptionDefaultValueConsumer _ -> true
            | _ -> not hasBindStage
        if not canFuse then
            Lowering.result None
        else
            let unit_ = { Expr = unitLit; Shape = int32Shape }
            let registerStageLambdas () =
                for stage in stages do
                    match stage with
                    | OptionMapStage(_, ls)
                    | OptionBindStage(_, ls) -> registerMatchedLambdas env ls
            let lowerPendingLets () = lowering {
                let acc = ResizeArray<Ident.Ident * HL.Expr>()
                for v, b in pendingLets do
                    let! bound = lower env b
                    let id = bindSourceValue env v
                    acc.Add(id, bound)
                return List.ofSeq acc
            }
            let wrapPendingLets lets inner =
                List.foldBack (fun (id, bound) acc -> HL.Let([ id ], bound, acc)) lets inner
            lowering {
                match consumer with
                | OptionDefaultValueConsumer fallback when hasBindStage ->
                    let! fallbackVal = valueOf env fallback
                    let! loweredLets = lowerPendingLets ()
                    let! baseVal = valueOf env baseSrc
                    registerStageLambdas ()
                    let baseId = freshOfShape "option_fused_src" baseVal.Shape
                    let dId = freshIdent "option_fused_default"
                    let dVar = HL.Var dId
                    let baseElemShape = optionElementShape baseVal.Shape
                    let baseItem =
                        { Expr = slottedOptionGet baseElemShape (HL.Var baseId)
                          Shape = baseElemShape }
                    let rec buildBindOrMap (curItem: LoweredExpr) (remaining: OptionPipelineStage list) = lowering {
                        match remaining with
                        | [] ->
                            let valueShape = mergeValueShape fallbackVal.Shape curItem.Shape
                            return adaptCallArgumentForParamShape valueShape curItem, valueShape
                        | OptionMapStage(f, _) :: rest ->
                            let! mapped = (applierOf env f) UnknownValue [ curItem ]
                            let mappedId = freshOfShape "option_fused_map" mapped.Shape
                            let nextItem = { Expr = HL.Var mappedId; Shape = mapped.Shape }
                            let! restExpr, outShape = buildBindOrMap nextItem rest
                            return HL.Let([ mappedId ], mapped.Expr, restExpr), outShape
                        | OptionBindStage(f, _) :: rest ->
                            let! bound = (applierOf env f) UnknownValue [ curItem ]
                            let boundId = freshOfShape "option_fused_bind" bound.Shape
                            let boundElemShape = optionElementShape bound.Shape
                            let nextItem =
                                { Expr = slottedOptionGet boundElemShape (HL.Var boundId)
                                  Shape = boundElemShape }
                            let! restExpr, outShape = buildBindOrMap nextItem rest
                            let expr =
                                HL.Let(
                                    [ boundId ],
                                    bound.Expr,
                                    HL.IfRawBool(privateOptionSomeTest (HL.Var boundId), restExpr, dVar))
                            return expr, outShape
                    }
                    let! someBody, outShape = buildBindOrMap baseItem stages
                    let defaultExpr = adaptCallArgumentForParamShape outShape fallbackVal
                    return Some {
                        Expr =
                            HL.Let(
                                [ dId ],
                                defaultExpr,
                                wrapPendingLets loweredLets (
                                    HL.Let(
                                        [ baseId ],
                                        baseVal.Expr,
                                        HL.IfRawBool(privateOptionSomeTest (HL.Var baseId), someBody, dVar))))
                        Shape = outShape
                    }
                | _ ->
                    let! fallbackValOpt =
                        match consumer with
                        | OptionDefaultValueConsumer fallback -> Lowering.map Some (valueOf env fallback)
                        | _ -> Lowering.result None
                    let! loweredLets = lowerPendingLets ()
                    let! baseVal = valueOf env baseSrc
                    registerStageLambdas ()
                    let baseId = freshOfShape "option_fused_src" baseVal.Shape
                    let baseElemShape = optionElementShape baseVal.Shape
                    let baseItem =
                        { Expr = slottedOptionGet baseElemShape (HL.Var baseId)
                          Shape = baseElemShape }
                    let rec applyMapStages (curItem: LoweredExpr) (remaining: OptionPipelineStage list) = lowering {
                        match remaining with
                        | [] ->
                            match consumer with
                            | OptionDefaultValueConsumer _ ->
                                let fallbackVal = fallbackValOpt.Value
                                let valueShape = mergeValueShape fallbackVal.Shape curItem.Shape
                                return adaptCallArgumentForParamShape valueShape curItem, intLit 0L, valueShape
                            | OptionDefaultWithConsumer thunk ->
                                let! fallback = (applierOf env thunk) curItem.Shape [ unit_ ]
                                let valueShape = mergeValueShape fallback.Shape curItem.Shape
                                return
                                    adaptCallArgumentForParamShape valueShape curItem,
                                    adaptCallArgumentForParamShape valueShape fallback,
                                    valueShape
                            | OptionIsSomeConsumer wantSome ->
                                return
                                    intLit (if wantSome then 1L else 0L),
                                    intLit (if wantSome then 0L else 1L),
                                    int32Shape
                            | OptionBindConsumer g ->
                                let! bound = (applierOf env g) resultShape [ curItem ]
                                let outShape =
                                    match bound.Shape with
                                    | OptionValue _ -> bound.Shape
                                    | _ -> OptionValue UnknownValue
                                return bound.Expr, lowerOptionNone (), outShape
                            | OptionMapConsumer g ->
                                let! mapped = (applierOf env g) UnknownValue [ curItem ]
                                let mappedId = freshOfShape "option_fused_map" mapped.Shape
                                let someExpr =
                                    HL.Let(
                                        [ mappedId ],
                                        mapped.Expr,
                                        lowerOptionSomeValue { Expr = HL.Var mappedId; Shape = mapped.Shape })
                                return someExpr, lowerOptionNone (), OptionValue mapped.Shape
                        | OptionMapStage(f, _) :: rest ->
                            let! mapped = (applierOf env f) UnknownValue [ curItem ]
                            let mappedId = freshOfShape "option_fused_map" mapped.Shape
                            let nextItem = { Expr = HL.Var mappedId; Shape = mapped.Shape }
                            let! someRest, noneExpr, outShape = applyMapStages nextItem rest
                            return HL.Let([ mappedId ], mapped.Expr, someRest), noneExpr, outShape
                        | OptionBindStage _ :: _ -> return failwith "unreachable"
                    }
                    let! someBody, noneBody, outShape = applyMapStages baseItem stages
                    match fallbackValOpt with
                    | Some fallbackVal ->
                        let dId = freshIdent "option_fused_default"
                        let defaultExpr = adaptCallArgumentForParamShape outShape fallbackVal
                        return Some {
                            Expr =
                                HL.Let(
                                    [ dId ],
                                    defaultExpr,
                                    wrapPendingLets loweredLets (
                                        HL.Let(
                                            [ baseId ],
                                            baseVal.Expr,
                                            HL.IfRawBool(privateOptionSomeTest (HL.Var baseId), someBody, HL.Var dId))))
                            Shape = outShape
                        }
                    | None ->
                        return Some {
                            Expr =
                                wrapPendingLets loweredLets (
                                    HL.Let(
                                        [ baseId ],
                                        baseVal.Expr,
                                        HL.IfRawBool(privateOptionSomeTest (HL.Var baseId), someBody, noneBody)))
                            Shape = outShape
                        }
            }

and private peelListProducers (env: Env) (e: FSharpExpr) : ListPipelineStage list * (FSharpMemberOrFunctionOrValue * FSharpExpr) list * FSharpExpr =
    match stripWrappers e with
    | Value v when env.PipelineDefs.ContainsKey v ->
        peelListProducers env env.PipelineDefs[v]
    | Let((v, bind, _), body) when not v.IsMutable && not (env.Cells.Contains v) ->
        match stripWrappers bind with
        | Lambda _ as lam ->
            let stages, lets, baseSrc = peelListProducers env body
            match stages with
            | first :: rest -> { first with StageLambdas = (v, lam) :: first.StageLambdas } :: rest, lets, baseSrc
            | [] -> [], (v, bind) :: lets, baseSrc
        | _ ->
            let stages, lets, baseSrc = peelListProducers env body
            if stages.IsEmpty then [], [], e
            else stages, (v, bind) :: lets, baseSrc
    | _ ->
        match tryMatchIntrinsicExpr e with
        | Some { MatchedLambdas = lambdas; Op = SymbolKeys.CollectionOp(SymbolKeys.ListModule, FSharpCollectionMap); ObjOpt = None; Args = [ f; src ] } ->
            let earlier, lets, baseSrc = peelListProducers env src
            let expectedElem = shapeOfIn env e.Type |> arrayElementShape
            earlier @ [ { Kind = ListMapStage(f, expectedElem); StageLambdas = lambdas } ], lets, baseSrc
        | Some { MatchedLambdas = lambdas; Op = SymbolKeys.CollectionOp(SymbolKeys.ListModule, FSharpCollectionMapi); ObjOpt = None; Args = [ f; src ] } ->
            let earlier, lets, baseSrc = peelListProducers env src
            let expectedElem = shapeOfIn env e.Type |> arrayElementShape
            earlier @ [ { Kind = ListMapiStage(f, expectedElem); StageLambdas = lambdas } ], lets, baseSrc
        | Some { MatchedLambdas = lambdas; Op = SymbolKeys.CollectionOp(SymbolKeys.ListModule, FSharpCollectionFilter); ObjOpt = None; Args = [ f; src ] } ->
            let earlier, lets, baseSrc = peelListProducers env src
            earlier @ [ { Kind = ListFilterStage f; StageLambdas = lambdas } ], lets, baseSrc
        | Some { MatchedLambdas = lambdas; Op = SymbolKeys.CollectionOp(SymbolKeys.ListModule, FSharpCollectionChoose); ObjOpt = None; Args = [ f; src ] } ->
            let earlier, lets, baseSrc = peelListProducers env src
            earlier @ [ { Kind = ListChooseStage f; StageLambdas = lambdas } ], lets, baseSrc
        | _ -> [], [], e

/// Fuse one or more List.{map,mapi,filter,choose} producers into their List consumer in a single
/// loop with zero intermediate list allocations, preserving left-to-right order and early exit.
and private tryFuseListPipeline env (trailingStages: ListPipelineStage list) (sourceExpr: FSharpExpr) (consumer: ListPipelineConsumer) : Lowering<LoweredExpr option> =
    let leadingStages, pendingLets, baseSrc = peelListProducers env sourceExpr
    if leadingStages.IsEmpty then
        Lowering.result None
    else
        let stages = leadingStages @ trailingStages
        lowering {
            let! foldInitialOpt =
                match consumer with
                | ListFoldConsumer(_, stateExpr) -> Lowering.map Some (valueOf env stateExpr)
                | _ -> Lowering.result None
            let loweredLets = ResizeArray<Ident.Ident * HL.Expr>()
            for v, b in pendingLets do
                let! bound = lower env b
                let id = bindSourceValue env v
                loweredLets.Add(id, bound)
            let! src = immediateSequenceValue env baseSrc
            for stage in stages do
                registerMatchedLambdas env stage.StageLambdas
            let baseElemShape = arrayElementShape src.Shape
            let sourceId = freshOfShape "list_fused_source" (ListValue baseElemShape)
            let curId = freshOfShape "list_fused_cur" (ListValue baseElemShape)
            let itemId = freshOfShape "list_fused_item" baseElemShape
            let cur = HL.Var curId
            let stageWithIdx =
                stages |> List.map (fun s ->
                    match s.Kind with
                    | ListMapiStage _ -> s, Some(freshIdent "list_fused_mapi_idx")
                    | _ -> s, None)
            let mutable foldAccBind : (Ident.Ident * HL.Expr) option = None
            let mutable extraCond : HL.Expr option = None
            let mutable wrapLoop : (HL.Expr -> HL.Expr) = id
            let mutable outShape : ValueShape = UnknownValue

            let consume (finalItem: LoweredExpr) : Lowering<HL.Expr> = lowering {
                match consumer with
                | ListTailConsConsumer ->
                    outShape <- ListValue finalItem.Shape
                    let headId = freshOfShape "list_fused_head" (ListValue finalItem.Shape)
                    let tailId = freshOfShape "list_fused_tail" (ListValue finalItem.Shape)
                    let cellId = freshOfShape "list_fused_cell" (ListValue finalItem.Shape)
                    let cell = listConsWithHeadShape finalItem.Expr listNilValue finalItem.Shape
                    let sentinel = fsharpListConsWithMask (intLit 0L) listNilValue false
                    wrapLoop <- (fun loopExpr ->
                        HL.Let(
                            [ headId ],
                            sentinel,
                            HL.Let(
                                [ tailId ],
                                HL.Var headId,
                                HL.Seq(loopExpr, listTailUnchecked (HL.Var headId)))))
                    return
                        HL.Let(
                            [ cellId ],
                            cell,
                            HL.Seq(
                                fsharpPackedFieldSet (HL.Var tailId) 1L (HL.Var cellId),
                                HL.Set(tailId, HL.Var cellId)))
                | ListFoldConsumer(f, _) ->
                    let initial = foldInitialOpt.Value
                    let accId = freshOfShape "list_fused_fold_acc" initial.Shape
                    let acc = { Expr = HL.Var accId; Shape = initial.Shape }
                    let! applied = (applierOf env f) UnknownValue [ acc; finalItem ]
                    outShape <- mergeValueShape initial.Shape applied.Shape
                    foldAccBind <- Some(accId, initial.Expr)
                    wrapLoop <- (fun loopExpr -> HL.Seq(loopExpr, HL.Var accId))
                    return HL.Set(accId, applied.Expr)
                | ListSumConsumer ->
                    let accShape = numericAccumulatorShape finalItem.Shape
                    let resultId = freshOfShape "list_fused_sum" accShape
                    let valueId = freshOfShape "list_fused_sum_val" finalItem.Shape
                    let current = { Expr = HL.Var resultId; Shape = accShape }
                    let selected = { Expr = HL.Var valueId; Shape = finalItem.Shape }
                    let sum = numericBinary (IAdd W64) 0L [ current; selected ]
                    outShape <- sum.Shape
                    wrapLoop <- (fun loopExpr ->
                        HL.Let([ resultId ], numericZeroExprForShape accShape, HL.Seq(loopExpr, HL.Var resultId)))
                    return HL.Let([ valueId ], finalItem.Expr, HL.Set(resultId, sum.Expr))
                | ListSumByConsumer f ->
                    let! selected = (applierOf env f) UnknownValue [ finalItem ]
                    let accShape = numericAccumulatorShape selected.Shape
                    let resultId = freshOfShape "list_fused_sumby" accShape
                    let valueId = freshOfShape "list_fused_sumby_val" selected.Shape
                    let current = { Expr = HL.Var resultId; Shape = accShape }
                    let selectedVal = { Expr = HL.Var valueId; Shape = selected.Shape }
                    let sum = numericBinary (IAdd W64) 0L [ current; selectedVal ]
                    outShape <- sum.Shape
                    wrapLoop <- (fun loopExpr ->
                        HL.Let([ resultId ], numericZeroExprForShape accShape, HL.Seq(loopExpr, HL.Var resultId)))
                    return HL.Let([ valueId ], selected.Expr, HL.Set(resultId, sum.Expr))
                | ListExistsConsumer(f, wantExists) ->
                    let resultId = freshIdent "list_fused_pred"
                    let! pred = (applierOf env f) int32Shape [ finalItem ]
                    outShape <- int32Shape
                    extraCond <-
                        if wantExists then Some(HL.Op(ICmp(W64, Eq), [ HL.Var resultId; intLit 0L ]))
                        else Some(HL.Var resultId)
                    wrapLoop <- (fun loopExpr ->
                        HL.Let([ resultId ], intLit (if wantExists then 0L else 1L), HL.Seq(loopExpr, HL.Var resultId)))
                    return
                        if wantExists then
                            HL.IfRawBool(pred.Expr, HL.Set(resultId, intLit 1L), intLit 0L)
                        else
                            HL.IfRawBool(pred.Expr, intLit 0L, HL.Set(resultId, intLit 0L))
                | ListIterConsumer f ->
                    let! applied = (applierOf env f) UnknownValue [ finalItem ]
                    outShape <- int32Shape
                    wrapLoop <- (fun loopExpr -> HL.Seq(loopExpr, intLit 0L))
                    return HL.Seq(applied.Expr, intLit 0L)
                | ListTryPickConsumer f ->
                    let foundId = freshIdent "list_fused_trypick_found"
                    let! picked = (applierOf env f) UnknownValue [ finalItem ]
                    let resElemShape = optionElementShape picked.Shape
                    let resOptShape =
                        match picked.Shape with
                        | OptionValue _ -> picked.Shape
                        | _ -> OptionValue resElemShape
                    let resultId = freshOfShape "list_fused_trypick_res" resOptShape
                    let pickedId = freshOfShape "list_fused_trypick_picked" resOptShape
                    outShape <- resOptShape
                    extraCond <- Some(HL.Op(ICmp(W64, Eq), [ HL.Var foundId; intLit 0L ]))
                    wrapLoop <- (fun loopExpr ->
                        HL.Let(
                            [ foundId ],
                            intLit 0L,
                            HL.Let(
                                [ resultId ],
                                statedAs ValueKind.Value (lowerOptionNone ()),
                                HL.Seq(loopExpr, HL.Var resultId))))
                    return
                        HL.Let(
                            [ pickedId ],
                            picked.Expr,
                            HL.IfRawBool(
                                privateOptionSomeTest (HL.Var pickedId),
                                HL.Seq(HL.Set(foundId, intLit 1L), HL.Set(resultId, HL.Var pickedId)),
                                intLit 0L))
                | ListTryFindConsumer f ->
                    let foundId = freshIdent "list_fused_tryfind_found"
                    let resOptShape = OptionValue finalItem.Shape
                    let resultId = freshOfShape "list_fused_tryfind_res" resOptShape
                    let copyId = freshOfShape "list_fused_tryfind_item" finalItem.Shape
                    let! pred = (applierOf env f) int32Shape [ finalItem ]
                    let itemCopy = { Expr = HL.Var copyId; Shape = finalItem.Shape }
                    outShape <- resOptShape
                    extraCond <- Some(HL.Op(ICmp(W64, Eq), [ HL.Var foundId; intLit 0L ]))
                    wrapLoop <- (fun loopExpr ->
                        HL.Let(
                            [ foundId ],
                            intLit 0L,
                            HL.Let(
                                [ resultId ],
                                statedAs ValueKind.Value (lowerOptionNone ()),
                                HL.Seq(loopExpr, HL.Var resultId))))
                    return
                        HL.Let(
                            [ copyId ],
                            finalItem.Expr,
                            HL.IfRawBool(
                                pred.Expr,
                                HL.Seq(HL.Set(foundId, intLit 1L), HL.Set(resultId, lowerOptionSomeValue itemCopy)),
                                intLit 0L))
                | ListToArrayConsumer resultShape ->
                    let targetElemShape =
                        let expectedElem = arrayElementShape resultShape
                        if expectedElem <> UnknownValue then expectedElem else finalItem.Shape
                    let storedExpr = adaptCallArgumentForParamShape targetElemShape finalItem
                    outShape <- ArrayValue targetElemShape
                    let hasFilter =
                        stages |> List.exists (fun s ->
                            match s.Kind with ListFilterStage _ | ListChooseStage _ -> true | _ -> false)
                    if hasFilter then
                        let bufId = freshOfShape "list_fused_arr_buf" (ResizeArrayValue targetElemShape)
                        wrapLoop <- (fun loopExpr ->
                            HL.Let(
                                [ bufId ],
                                fsharpResizeArrayNew (),
                                HL.Seq(
                                    loopExpr,
                                    lowerArrayCopyValue { Expr = HL.Var bufId; Shape = ResizeArrayValue targetElemShape })))
                        return resizeArrayPushValue targetElemShape (HL.Var bufId) storedExpr
                    else
                        let lenId = freshIdent "list_fused_arr_len"
                        let arrId = freshOfShape "list_fused_arr" (ArrayValue targetElemShape)
                        let arrIdxId = freshIdent "list_fused_arr_i"
                        wrapLoop <- (fun loopExpr ->
                            HL.Let(
                                [ lenId ],
                                lowerListLengthValue (HL.Var sourceId),
                                HL.Let(
                                    [ arrId ],
                                    fsharpFixedArrayAlloc targetElemShape (HL.Var lenId),
                                    HL.Let(
                                        [ arrIdxId ],
                                        intLit 0L,
                                        HL.Seq(loopExpr, HL.Var arrId)))))
                        return
                            HL.Seq(
                                emitIgnored
                                    (fsharpArraySetRawForShape targetElemShape (HL.Var arrId) (HL.Var arrIdxId) storedExpr)
                                    (HL.Set(arrIdxId, HL.Op(IAdd W64, [ HL.Var arrIdxId; intLit 1L ]))),
                                intLit 0L)
            }

            let rec buildStageChain (curItem: LoweredExpr) (remaining: (ListPipelineStage * Ident.Ident option) list) = lowering {
                match remaining with
                | [] -> return! consume curItem
                | (stage, idxOpt) :: rest ->
                    match stage.Kind with
                    | ListMapStage(f, expectedElem) ->
                        let! mapped = (applierOf env f) expectedElem [ curItem ]
                        let mappedId = freshOfShape "list_fused_map" mapped.Shape
                        let nextItem = { Expr = HL.Var mappedId; Shape = mapped.Shape }
                        let! restExpr = buildStageChain nextItem rest
                        return HL.Let([ mappedId ], mapped.Expr, restExpr)
                    | ListMapiStage(f, expectedElem) ->
                        let idxId = idxOpt.Value
                        let idxItem = { Expr = HL.Var idxId; Shape = int32Shape }
                        let! mapped = (applierOf env f) expectedElem [ idxItem; curItem ]
                        let mappedId = freshOfShape "list_fused_mapi" mapped.Shape
                        let nextItem = { Expr = HL.Var mappedId; Shape = mapped.Shape }
                        let! restExpr = buildStageChain nextItem rest
                        return
                            HL.Let(
                                [ mappedId ],
                                mapped.Expr,
                                HL.Seq(
                                    HL.Set(idxId, HL.Op(IAdd W64, [ HL.Var idxId; intLit 1L ])),
                                    restExpr))
                    | ListFilterStage f ->
                        let! pred = (applierOf env f) int32Shape [ curItem ]
                        let! restExpr = buildStageChain curItem rest
                        return HL.IfRawBool(pred.Expr, restExpr, intLit 0L)
                    | ListChooseStage f ->
                        let! applied = (applierOf env f) UnknownValue [ curItem ]
                        let chosenId = freshOfShape "list_fused_choose" applied.Shape
                        let elemShape = optionElementShape applied.Shape
                        let nextItem =
                            { Expr = slottedOptionGet elemShape (HL.Var chosenId)
                              Shape = elemShape }
                        let! restExpr = buildStageChain nextItem rest
                        return
                            HL.Let(
                                [ chosenId ],
                                applied.Expr,
                                HL.IfRawBool(
                                    privateOptionSomeTest (HL.Var chosenId),
                                    restExpr,
                                    intLit 0L))
            }

            let baseItem = { Expr = HL.Var itemId; Shape = baseElemShape }
            let! stageBodyExpr = buildStageChain baseItem stageWithIdx
            let loopCond =
                match extraCond with
                | Some cond -> HL.Op(IAnd W64, [ listIsConsRaw cur; cond ])
                | None -> listIsConsRaw cur
            let loopBody =
                HL.Let(
                    [ itemId ],
                    listHeadValueForShape baseElemShape cur,
                    HL.Seq(
                        stageBodyExpr,
                        HL.Set(curId, listTailUnchecked cur)))
            let loopExpr = HL.rawBoolWhileLoop loopCond loopBody
            let withMapiIndices =
                List.foldBack
                    (fun (_, idxOpt) acc ->
                        match idxOpt with
                        | Some idxId -> HL.Let([ idxId ], intLit 0L, acc)
                        | None -> acc)
                    stageWithIdx
                    loopExpr
            let wrappedLoop = wrapLoop withMapiIndices
            let bodyWithSource =
                List.foldBack
                    (fun (id, bound) acc -> HL.Let([ id ], bound, acc))
                    (List.ofSeq loweredLets)
                    (HL.Let(
                        [ sourceId ],
                        lowerToListValue src,
                        HL.Let(
                            [ curId ],
                            HL.Var sourceId,
                            wrappedLoop)))
            let finalExpr =
                match foldAccBind with
                | Some(accId, initExpr) -> HL.Let([ accId ], initExpr, bodyWithSource)
                | None -> bodyWithSource
            return Some {
                Expr = finalExpr
                Shape = outShape
            }
        }

/// A call whose out-parameter has been desugared to `AddressOf`: `Int32.TryParse(s, &out)` and
/// `dict.TryGetValue(k, &out)`. FCS lowers the tuple-pattern idiom to a mutable temp + this call,
/// so in the TYPED tree there is no clean tuple - the out value is written through the byref. We
/// model a byref as the target local's own ident: the parse/lookup result is bound, the value slot
/// written into that ident, and the boolean returned.
and private tryLowerByrefOutParamCall env (objOpt: FSharpExpr option) (name: string) (args: FSharpExpr list) : Lowering<LoweredExpr option> =
    lowering {
        let outIdentAndShape =
            args
            |> List.tryPick (fun a ->
                match stripWrappers a with
                | AddressOf(Value v) when env.Cells.Contains v ->
                    failwithf "typed-lower: address of '%s', a mutable local captured by a closure (ref cell), is not supported" v.CompiledName
                | AddressOf(Value v) ->
                    match env.Vars.TryGetValue v with
                    | true, id -> Some(id, shapeOfIn env v.FullType)
                    | _ -> None
                | _ -> None)
        match outIdentAndShape with
        | None -> return None
        | Some(outId, outShape) ->
            let plainArgs =
                args
                |> List.filter (fun a ->
                    match stripWrappers a with
                    | AddressOf _ -> false
                    | _ -> not (isUnitExpr a))
            match name, objOpt, plainArgs with
            | "TryGetValue", Some dictExpr, [ keyExpr ] ->
                let! dict = valueOf env dictExpr
                match dict.Shape with
                | DictionaryValue(keyShape, valueShape) ->
                    let! key = valueOf env keyExpr
                    let dictId = freshIdent "tryget_dict" |> Ident.withKind ValueKind.Value
                    let idxId = freshOfShape "tryget_idx" int64Shape
                    let idx = HL.Var idxId
                    return Some
                        { Expr =
                            HL.Let(
                                [ dictId ], dict.Expr,
                                HL.Let(
                                    [ idxId ], hashFind keyShape valueShape (HL.Var dictId) key.Expr,
                                    HL.IfRawBool(
                                        rawGe idx (intLit 0L),
                                        HL.Seq(HL.Set(outId, flatHashArrayGet valueShape (cellGet flatHashTableShapes 5 (HL.Var dictId)) idx), intLit 1L),
                                        HL.Seq(HL.Set(outId, zeroValueForShape valueShape), intLit 0L))))
                          Shape = int32Shape }
                | _ -> return None
            | "TryParse", None, (strExpr :: rest) ->
                let! strArg = valueOf env strExpr
                let! styles = Lowering.mapList (valueOf env) (rest |> List.filter isNumberStylesExpr)
                return Some
                    { Expr = lowerNumericTryParse strArg.Expr styles outShape (fun ok value ->
                          HL.Seq(HL.Set(outId, value), ok))
                      Shape = int32Shape }
            | _ -> return None
    }

/// Static BCL methods that reuse existing shared emitters. `String.Join(sep, values)` is exactly
/// `String.concat`, so it routes to the same emitter.
and private tryLowerTypedStaticMethod env (entity: string) (name: string) (resultShape: ValueShape) (args: FSharpExpr list) : Lowering<LoweredExpr option> =
    let lowerSpanIndexOf (span: LoweredExpr) (needle: LoweredExpr) : HL.Expr =
        let elemShape = arrayElementShape span.Shape
        let spanId = freshIdent "span_idx_src"
        let arrId = freshIdent "span_idx_arr"
        let offId = freshIdent "span_idx_off"
        let lenId = freshIdent "span_idx_len"
        let needleId = freshIdent "span_idx_needle"
        let iId = freshIdent "span_idx_i"
        let foundId = freshIdent "span_idx_found"
        let s, a, off, n, nv, i, found =
            HL.Var spanId, HL.Var arrId, HL.Var offId, HL.Var lenId, HL.Var needleId, HL.Var iId, HL.Var foundId
        let elemExpr = arrayGetForShape (ArrayValue elemShape) a (HL.Op(IAdd W64, [ off; i ]))
        let isMatch =
            if isFSharpByteArrayElementShape elemShape then
                HL.Op(ICmp(W64, Eq), [ HL.Op(IAnd W64, [ elemExpr; intLit 0xFFL ]); HL.Op(IAnd W64, [ nv; intLit 0xFFL ]) ])
            else
                eqExpr { Expr = elemExpr; Shape = elemShape } { needle with Expr = nv }
        HL.Let(
            [ spanId ],
            span.Expr,
            HL.Let(
                [ lenId ],
                spanTripleLength s,
                HL.Let(
                    [ foundId ],
                    intLit -1L,
                    HL.IfRawBool(
                        HL.Op(ICmp(W64, Eq), [ n; intLit 0L ]),
                        found,
                        HL.Let(
                            [ arrId ],
                            spanTripleArray elemShape s,
                            HL.Let(
                                [ offId ],
                                spanTripleOffset s,
                                HL.Let(
                                    [ needleId ],
                                    (if isFSharpByteArrayElementShape elemShape then byteArrayElementExpr needle else needle.Expr),
                                    HL.Let(
                                        [ iId ],
                                        intLit 0L,
                                        HL.Seq(
                                            HL.rawBoolWhileLoop
                                                (HL.Op(IAnd W64, [ HL.Op(ICmp(W64, Lt), [ i; n ]); HL.Op(ICmp(W64, Lt), [ found; intLit 0L ]) ]))
                                                (HL.IfRawBool(
                                                    isMatch,
                                                    HL.Set(foundId, i),
                                                    HL.Set(iId, HL.Op(IAdd W64, [ i; intLit 1L ])))),
                                            found)))))))))
    // NOTE: System.Text.RegularExpressions.Regex.* is deliberately NOT routed here. It would lower
    // to JAVASCRIPT-domain builtins (regex_compile, regex_match_all), which the layout-entry
    // semantic validator rejects (DisallowedSemanticDomain/javascript). Anything
    // reachable-through-Regex (e.g. cascade-value-style's valueToStyle) cannot be brought up in
    // this harness at all; it fails loudly instead of miscompiling.
    let evaluate loweredArgs =
        match entity, name, loweredArgs with
        | ("System.Span`1" | "System.ReadOnlySpan`1" | "System.Memory`1" | "System.ReadOnlyMemory`1"), "get_Empty", [] ->
            Some { Expr = spanEmptyValue (); Shape = resultShape }
        | ("System.Span`1" | "System.ReadOnlySpan`1" | "System.Memory`1" | "System.ReadOnlyMemory`1"), "op_Implicit", [ src ] ->
            match src.Shape, resultShape with
            | ArrayValue elemShape, dst when isSpanLikeShape dst ->
                Some { Expr = lowerSpanFromArray elemShape src; Shape = dst }
            | SpanValue _, ReadOnlySpanValue _ ->
                Some { Expr = src.Expr; Shape = resultShape }
            | MemoryValue _, ReadOnlyMemoryValue _ ->
                Some { Expr = src.Expr; Shape = resultShape }
            | StringValue, (ReadOnlySpanValue CharValue | ReadOnlyMemoryValue CharValue) ->
                Some { Expr = lowerSpanFromStringRange src None None; Shape = resultShape }
            | _ -> None
        | "System.MemoryExtensions", "AsSpan", [ src ] ->
            match src.Shape with
            | ArrayValue elemShape -> Some { Expr = lowerSpanFromArray elemShape src; Shape = SpanValue elemShape }
            | StringValue -> Some { Expr = lowerSpanFromStringRange src None None; Shape = ReadOnlySpanValue CharValue }
            | _ -> None
        | "System.MemoryExtensions", "AsSpan", [ src; startVal ] ->
            match src.Shape with
            | ArrayValue elemShape -> Some { Expr = lowerSpanFromArrayStart elemShape src startVal; Shape = SpanValue elemShape }
            | StringValue -> Some { Expr = lowerSpanFromStringRange src (Some startVal) None; Shape = ReadOnlySpanValue CharValue }
            | _ -> None
        | "System.MemoryExtensions", "AsSpan", [ src; startVal; lenVal ] ->
            match src.Shape with
            | ArrayValue elemShape -> Some { Expr = lowerSpanFromArrayRange elemShape src startVal lenVal; Shape = SpanValue elemShape }
            | StringValue -> Some { Expr = lowerSpanFromStringRange src (Some startVal) (Some lenVal); Shape = ReadOnlySpanValue CharValue }
            | _ -> None
        | "System.MemoryExtensions", "AsMemory", [ src ] ->
            match src.Shape with
            | ArrayValue elemShape -> Some { Expr = lowerSpanFromArray elemShape src; Shape = MemoryValue elemShape }
            | StringValue -> Some { Expr = lowerSpanFromStringRange src None None; Shape = ReadOnlyMemoryValue CharValue }
            | _ -> None
        | "System.MemoryExtensions", "AsMemory", [ src; startVal ] ->
            match src.Shape with
            | ArrayValue elemShape -> Some { Expr = lowerSpanFromArrayStart elemShape src startVal; Shape = MemoryValue elemShape }
            | StringValue -> Some { Expr = lowerSpanFromStringRange src (Some startVal) None; Shape = ReadOnlyMemoryValue CharValue }
            | _ -> None
        | "System.MemoryExtensions", "AsMemory", [ src; startVal; lenVal ] ->
            match src.Shape with
            | ArrayValue elemShape -> Some { Expr = lowerSpanFromArrayRange elemShape src startVal lenVal; Shape = MemoryValue elemShape }
            | StringValue -> Some { Expr = lowerSpanFromStringRange src (Some startVal) (Some lenVal); Shape = ReadOnlyMemoryValue CharValue }
            | _ -> None
        | "System.MemoryExtensions", "IndexOf", [ span; needle ] when (match span.Shape with SpanValue _ | ReadOnlySpanValue _ -> true | _ -> false) ->
            Some { Expr = lowerSpanIndexOf span needle; Shape = int32Shape }
        | "System.Buffers.ArrayPool`1", "get_Shared", [] ->
            Some { Expr = dwJsNullLit; Shape = resultShape }
        | "System.BitConverter", "DoubleToInt64Bits", [ value ] ->
            Some { Expr = rawFloat64BitsExprForShape value.Shape value.Expr; Shape = IntValue(W64, Signed) }
        | "System.BitConverter", "Int64BitsToDouble", [ value ] ->
            Some { Expr = coerceIntExpr W64 value.Expr value.Shape; Shape = RawFloat64Value }
        | "System.Reflection.Assembly", "GetExecutingAssembly", [] ->
            Some { Expr = intLit 0L; Shape = AssemblyValue }
        | "System.Char", "ConvertFromUtf32", [ codePoint ] ->
            Some { Expr = strFromCharCode (dwTaggedInt (coerceIntExpr W64 codePoint.Expr codePoint.Shape)); Shape = StringValue }
        | "System.Net.WebUtility", "HtmlDecode", [ text ] ->
            Some(lowerHtmlDecodeValue { text with Shape = StringValue })
        | ("System.Byte" | "System.Int32" | "System.Int64" | "System.UInt16" | "System.UInt32" | "System.Int16" | "System.SByte" | "System.UInt64"), "Parse",
          (text :: styleArgs)
            when text.Shape = StringValue
                 && (match styleArgs with
                     | [] -> true
                     | [ { Expr = HL.Lit(HL.LInt _); Shape = EnumValue "System.Globalization.NumberStyles" } ] -> true
                     | _ -> false) ->
            let target =
                match entity with
                | "System.Byte" -> IntValue(W8, Unsigned)
                | "System.SByte" -> IntValue(W8, Signed)
                | "System.Int16" -> IntValue(W16, Signed)
                | "System.UInt16" -> IntValue(W16, Unsigned)
                | "System.UInt32" -> IntValue(W32, Unsigned)
                | "System.Int64" -> IntValue(W64, Signed)
                | "System.UInt64" -> IntValue(W64, Unsigned)
                | _ -> int32Shape
            let radix = integerParseRadix styleArgs
            Some { Expr = lowerIntegerParseValue target text.Expr radix; Shape = target }
        | "System.Int32", "Parse", [ text ] when text.Shape = StringValue ->
            Some { Expr = lowerIntegerParseValue int32Shape text.Expr None; Shape = int32Shape }
        | "System.Convert", ("ToInt32" | "ToInt64" | "ToUInt32" | "ToUInt64" | "ToInt16" | "ToUInt16" | "ToByte" | "ToSByte"), [ text; radix ]
            when text.Shape = StringValue ->
            let target =
                match name with
                | "ToInt32" -> int32Shape
                | "ToInt64" -> IntValue(W64, Signed)
                | "ToUInt32" -> IntValue(W32, Unsigned)
                | "ToUInt64" -> IntValue(W64, Unsigned)
                | "ToInt16" -> IntValue(W16, Signed)
                | "ToUInt16" -> IntValue(W16, Unsigned)
                | "ToByte" -> IntValue(W8, Unsigned)
                | _ -> IntValue(W8, Signed)
            Some { Expr = lowerIntegerParseValue target text.Expr (Some(coerceIntExpr W64 radix.Expr radix.Shape)); Shape = target }
        | "System.String", "Equals", [ left; right ] when left.Shape = StringValue && right.Shape = StringValue ->
            Some { Expr = eqExpr left right; Shape = int32Shape }
        | "System.String", "Equals", [ left; right; comparison ] when left.Shape = StringValue && right.Shape = StringValue ->
            match comparison.Shape, comparison.Expr with
            | EnumValue "System.StringComparison", HL.Lit(HL.LInt mode) when mode &&& 1L = 0L ->
                Some { Expr = eqExpr left right; Shape = int32Shape }
            | EnumValue "System.StringComparison", HL.Lit(HL.LInt mode) ->
                let folded (v: LoweredExpr) = { v with Expr = ignoreCaseFold mode v.Expr }
                Some { Expr = eqExpr (folded left) (folded right); Shape = int32Shape }
            | _ -> None
        | "System.Object", "ReferenceEquals", [ left; right ] ->
            Some { Expr = HL.Op(ICmp(W64, Eq), [ left.Expr; right.Expr ]); Shape = int32Shape }
        | "System.Globalization.CultureInfo", "get_InvariantCulture", [] ->
            Some { Expr = intLit 0L; Shape = UnknownValue }
        | "Microsoft.FSharp.Core.Operators", ("get_NaN" | "NaN"), [] ->
            Some { Expr = floatLit nan; Shape = RawFloat64Value }
        | "Microsoft.FSharp.Core.Operators", ("get_Infinity" | "Infinity"), [] ->
            Some { Expr = floatLit infinity; Shape = RawFloat64Value }
        | "System.Double", "Parse", (text :: rest) when text.Shape = StringValue ->
            Some { Expr = lowerFloatParseValue text.Expr (floatParseStylesOf rest); Shape = RawFloat64Value }
        | "System.Array", "Copy", [ source; target; count ] ->
            let n = coerceIntExpr W64 count.Expr count.Shape
            Some { Expr = HL.Seq(lowerArrayBlitValue source (intLit 0L) target (intLit 0L) n, unitLit); Shape = int32Shape }
        | "System.Array", "Copy", [ source; sourceIndex; target; targetIndex; count ] ->
            let raw (v: LoweredExpr) = coerceIntExpr W64 v.Expr v.Shape
            Some { Expr = HL.Seq(lowerArrayBlitValue source (raw sourceIndex) target (raw targetIndex) (raw count), unitLit); Shape = int32Shape }
        | "System.Environment", "GetEnvironmentVariable", [ name ] ->
            Some { Expr = HL.Seq(name.Expr, dwJsNullLit); Shape = StringValue }
        | "System.Diagnostics.Stopwatch", "StartNew", [] ->
            Some { Expr = stopwatchNew true; Shape = ClassValue("System.Diagnostics.Stopwatch", []) }
        | "System.Diagnostics.Stopwatch", "GetTimestamp", [] ->
            Some { Expr = HL.Op(IMul W64, [ clockMs (); intLit 1000000L ]); Shape = IntValue(W64, Signed) }
        | "System.String", "Join", [ sep; values ] -> tryLowerStringConcatValue sep values
        | "System.HashCode", "Combine", parts when not parts.IsEmpty ->
            Some { Expr = parts |> List.fold (fun acc p -> hashCombine acc (structuralHash p.Shape p.Expr)) (intLit 41L); Shape = int32Shape }
        | "System.Runtime.CompilerServices.RuntimeHelpers", "GetHashCode", [ x ] ->
            Some { Expr = HL.PlainClosureCall(HL.Var(physicalHashFn ()), [ x.Expr ]); Shape = int32Shape }
        | "System.String", "IsNullOrEmpty", [ s ] ->
            Some { Expr = lowerStringIsNullOrEmptyValue { s with Shape = StringValue }; Shape = int32Shape }
        | "System.String", "IsNullOrWhiteSpace", [ s ] ->
            Some { Expr = lowerStringIsNullOrWhiteSpaceValue { s with Shape = StringValue }; Shape = int32Shape }
        | _ -> None
    match entity, name, args with
    | "System.Collections.Generic.CollectionExtensions", "AddRange", [ targetExpr; sourceExpr ] ->
        let unwrappedSource =
            match stripWrappers sourceExpr with
            | Call(None, op, _, _, [ inner ])
                when op.CompiledName = "op_Implicit"
                     && (match op.DeclaringEntity with
                         | Some ent -> (try ent.FullName with _ -> "") = "System.ReadOnlySpan`1"
                         | None -> false) ->
                inner
            | _ -> sourceExpr
        lowering {
            let! target = valueOf env targetExpr
            let! source = immediateSequenceValue env unwrappedSource
            return
                match target.Shape with
                | ResizeArrayValue elemShape -> tryLowerResizeArrayAddRangeValue elemShape target source
                | _ -> None
        }
    | "Microsoft.FSharp.Core.CompilerServices.RuntimeHelpers", "EnumerateWhile", [ guardExpr; bodySeqExpr ] ->
        lowering {
            let! guardVal = applierOf env guardExpr int32Shape [ { Expr = unitLit; Shape = int32Shape } ]
            let! chunkVal = immediateSequenceValue env bodySeqExpr
            let elemShape =
                match shapeOf env bodySeqExpr with
                | ListValue s | ArrayValue s | ResizeArrayValue s -> s
                | _ ->
                    match chunkVal.Shape with
                    | ListValue s | ArrayValue s | ResizeArrayValue s -> s
                    | _ -> UnknownValue
            let accId = freshIdent "enum_while_acc"
            let accExpr = { Expr = HL.Var accId; Shape = ResizeArrayValue elemShape }
            match tryLowerResizeArrayAddRangeValue elemShape accExpr chunkVal with
            | Some appendChunk ->
                let loopExpr =
                    HL.Let(
                        [ accId ],
                        fsharpResizeArrayNew (),
                        HL.Seq(
                            fsharpBoolWhile guardVal.Expr appendChunk.Expr,
                            lowerArrayToListValue accExpr))
                return Some { Expr = loopExpr; Shape = ListValue elemShape }
            | None -> return None
        }
    | _ ->
        Lowering.map evaluate (Lowering.mapList (valueOf env) (args |> List.filter (isUnitExpr >> not)))

/// `parameterTypes`: the resolved method's parameter types (typeDefinitionName), which tell its
/// overloads apart.
and private tryLowerTypedInstanceMethod env (receiver: LoweredExpr) (name: string) (parameterTypes: string list) (args: LoweredExpr list) (rawArgExprs: FSharpExpr list) : Lowering<LoweredExpr option> =
    match name, receiver.Shape, args with
    | "get_Values", DictionaryValue(_, valueShape), [] ->
        let tableId = freshIdent "dict_vals_table" |> Ident.withKind ValueKind.Value
        let valuesId = freshIdent "dict_vals_arr" |> Ident.withKind ValueKind.Value
        let hashesId = freshIdent "dict_vals_hashes" |> Ident.withKind ValueKind.Value
        let idxId = freshOfShape "dict_vals_i" int64Shape
        let resultId = freshIdent "dict_vals_result" |> Ident.withKind ValueKind.Value
        let tbl, values, hashes, i, result =
            HL.Var tableId, HL.Var valuesId, HL.Var hashesId, HL.Var idxId, HL.Var resultId
        Lowering.result
            (Some
                { Expr =
                    HL.Let(
                        [ tableId ],
                        receiver.Expr,
                        HL.Let(
                            [ valuesId ],
                            flatHashTableValues tbl,
                            HL.Let(
                                [ hashesId ],
                                flatHashTableHashes tbl,
                                HL.Let(
                                    [ idxId ],
                                    HL.Op(ISub W64, [ flatHashTableEntryLen tbl; intLit 1L ]),
                                    HL.Let(
                                        [ resultId ],
                                        listNilValue,
                                        HL.Seq(
                                            HL.rawBoolWhileLoop
                                                (HL.Op(ICmp(W64, Ge), [ i; intLit 0L ]))
                                                (HL.Seq(
                                                    HL.IfRawBool(
                                                        rawNonZero (arrayGetForShape flatHashIntArrayShape hashes i),
                                                        HL.Set(resultId, listConsWithHeadShape (flatHashArrayGet valueShape values i) result valueShape),
                                                        intLit 0L),
                                                    HL.Set(idxId, rawSub i (intLit 1L)))),
                                            result))))))
                  Shape = ListValue valueShape })
    | _ ->
        Lowering.result (tryLowerTypedInstanceMethodDirect env receiver name parameterTypes args rawArgExprs)

and private tryLowerTypedInstanceMethodDirect env (receiver: LoweredExpr) (name: string) (parameterTypes: string list) (args: LoweredExpr list) (rawArgExprs: FSharpExpr list) : LoweredExpr option =
    let idx (v: LoweredExpr) = coerceIntExpr W64 v.Expr v.Shape
    // char -> string coercion for the methods that accept "char or string" (Split / Replace /
    // Contains / IndexOf), exactly as the legacy front-end's local `charOrString`.
    let charOrString (v: LoweredExpr) =
        match v.Shape with
        | CharValue -> strFromCharCode (dwTaggedInt v.Expr)
        | _ -> v.Expr
    // The `char[]`/`char` separator codes of a String.Split, read straight off the TYPED args.
    let tryCharSeparatorCodes (e: FSharpExpr) =
        match stripWrappers e with
        | NewArray(_, elems) ->
            let codes =
                elems
                |> List.choose (fun el ->
                    match stripWrappers el with
                    | Const((:? char as c), _) -> Some(int64 (uint16 c))
                    | _ -> None)
            if not elems.IsEmpty && codes.Length = elems.Length then Some codes else None
        | Const((:? char as c), _) -> Some [ int64 (uint16 c) ]
        | _ -> None
    let stringBuilderAppendPart (v: LoweredExpr) =
        match v.Shape with
        | StringValue -> v.Expr
        | CharValue -> charOrString v
        | _ -> fsharpStringOfValue v
    match name, receiver.Shape, args with
    // --- Span / ReadOnlySpan / Memory / ReadOnlyMemory ------------------------------------------
    | ("get_Length" | "Length"), shape, [] when isSpanLikeShape shape ->
        Some { Expr = spanTripleLength receiver.Expr; Shape = int32Shape }
    | ("get_IsEmpty" | "IsEmpty"), shape, [] when isSpanLikeShape shape ->
        Some { Expr = HL.Op(ICmp(W64, Eq), [ spanTripleLength receiver.Expr; intLit 0L ]); Shape = int32Shape }
    | ("get_Span" | "Span"), MemoryValue elemShape, [] ->
        Some { Expr = receiver.Expr; Shape = SpanValue elemShape }
    | ("get_Span" | "Span"), ReadOnlyMemoryValue elemShape, [] ->
        Some { Expr = receiver.Expr; Shape = ReadOnlySpanValue elemShape }
    | ("get_Item" | "Item"), (SpanValue elemShape | ReadOnlySpanValue elemShape), [ index ] ->
        Some { Expr = lowerSpanGet receiver index; Shape = elemShape }
    | "set_Item", SpanValue _, [ index; value ] ->
        Some { Expr = lowerSpanSet receiver index value; Shape = int32Shape }
    | "Slice", shape, [ startVal ] when isSpanLikeShape shape ->
        Some { Expr = lowerSpanSlice receiver startVal None; Shape = shape }
    | "Slice", shape, [ startVal; lenVal ] when isSpanLikeShape shape ->
        Some { Expr = lowerSpanSlice receiver startVal (Some lenVal); Shape = shape }
    | "CopyTo", shape, [ dest ] when isSpanLikeShape shape && isSpanLikeShape dest.Shape ->
        Some { Expr = lowerSpanCopyTo receiver dest; Shape = int32Shape }
    | "ToArray", shape, [] when isSpanLikeShape shape ->
        Some { Expr = lowerSpanToArray receiver; Shape = ArrayValue (arrayElementShape shape) }
    // --- ArrayPool<T> ---------------------------------------------------------------------------
    | "Rent", ClassValue("System.Buffers.ArrayPool`1", [ elemShape ]), [ minLen ] ->
        let lenId = freshIdent "pool_rent_len"
        let n = HL.Var lenId
        Some {
            Expr =
                HL.Let(
                    [ lenId ],
                    coerceIntExpr W64 minLen.Expr minLen.Shape,
                    HL.IfRawBool(
                        HL.Op(ICmp(W64, Lt), [ n; intLit 0L ]),
                        throwExn ArgumentOutOfRangeChain (stringLit "Specified argument was out of the range of valid values."),
                        fsharpFixedArrayAlloc elemShape n))
            Shape = ArrayValue elemShape }
    | "Return", ClassValue("System.Buffers.ArrayPool`1", [ _ ]), [ arr ] ->
        Some { Expr = HL.Seq(receiver.Expr, HL.Seq(arr.Expr, unitLit)); Shape = int32Shape }
    | "Return", ClassValue("System.Buffers.ArrayPool`1", [ elemShape ]), [ arr; clearFlag ] ->
        let arrId = freshIdent "pool_ret_arr"
        let clearId = freshIdent "pool_ret_clear"
        let a, c = HL.Var arrId, HL.Var clearId
        Some {
            Expr =
                HL.Seq(
                    receiver.Expr,
                    HL.Let(
                        [ arrId ],
                        arr.Expr,
                        HL.Let(
                            [ clearId ],
                            coerceIntExpr W64 clearFlag.Expr clearFlag.Shape,
                            HL.Seq(
                                HL.IfRawBool(
                                    HL.Op(IAnd W64, [ rawNonZero c; HL.Op(ICmp(W64, Eq), [ isNullManagedRef a; intLit 0L ]) ]),
                                    lowerArrayClear elemShape a (arrayLengthForShape (ArrayValue elemShape) a),
                                    intLit 0L),
                                unitLit))))
            Shape = int32Shape }
    // --- ArrayBufferWriter<T> -------------------------------------------------------------------
    | _, ClassValue("System.Buffers.ArrayBufferWriter`1", [ elemShape ]), _ ->
        let shapes = abwShapes elemShape
        let arrShape = ArrayValue elemShape
        match name, args with
        | ("get_WrittenCount" | "WrittenCount"), [] ->
            Some { Expr = cellGet shapes 1 receiver.Expr; Shape = int32Shape }
        | ("get_Capacity" | "Capacity"), [] ->
            Some { Expr = arrayLengthForShape arrShape (cellGet shapes 0 receiver.Expr); Shape = int32Shape }
        | ("get_FreeCapacity" | "FreeCapacity"), [] ->
            let wId = freshIdent "abw_free_w"
            let w = HL.Var wId
            Some {
                Expr = HL.Let([ wId ], receiver.Expr, HL.Op(ISub W64, [ arrayLengthForShape arrShape (cellGet shapes 0 w); cellGet shapes 1 w ]))
                Shape = int32Shape }
        | ("get_WrittenSpan" | "WrittenSpan"), [] ->
            let wId = freshIdent "abw_ws_w"
            let w = HL.Var wId
            Some {
                Expr = HL.Let([ wId ], receiver.Expr, spanTripleNew (cellGet shapes 0 w) (intLit 0L) (cellGet shapes 1 w))
                Shape = ReadOnlySpanValue elemShape }
        | ("get_WrittenMemory" | "WrittenMemory"), [] ->
            let wId = freshIdent "abw_wm_w"
            let w = HL.Var wId
            Some {
                Expr = HL.Let([ wId ], receiver.Expr, spanTripleNew (cellGet shapes 0 w) (intLit 0L) (cellGet shapes 1 w))
                Shape = ReadOnlyMemoryValue elemShape }
        | "GetSpan", [] ->
            Some { Expr = abwEnsureAndGetSpan elemShape receiver None; Shape = SpanValue elemShape }
        | "GetSpan", [ sizeHint ] ->
            Some { Expr = abwEnsureAndGetSpan elemShape receiver (Some sizeHint); Shape = SpanValue elemShape }
        | "GetMemory", [] ->
            Some { Expr = abwEnsureAndGetSpan elemShape receiver None; Shape = MemoryValue elemShape }
        | "GetMemory", [ sizeHint ] ->
            Some { Expr = abwEnsureAndGetSpan elemShape receiver (Some sizeHint); Shape = MemoryValue elemShape }
        | "Advance", [ count ] ->
            let wId = freshIdent "abw_adv_w"
            let cId = freshIdent "abw_adv_c"
            let curId = freshIdent "abw_adv_cur"
            let capId = freshIdent "abw_adv_cap"
            let w, c, cur, cap = HL.Var wId, HL.Var cId, HL.Var curId, HL.Var capId
            let bad =
                HL.Op(IOr W64, [
                    HL.Op(ICmp(W64, Lt), [ c; intLit 0L ])
                    HL.Op(ICmp(W64, Gt), [ c; HL.Op(ISub W64, [ cap; cur ]) ])
                ])
            Some {
                Expr =
                    HL.Let(
                        [ wId ],
                        receiver.Expr,
                        HL.Let(
                            [ cId ],
                            coerceIntExpr W64 count.Expr count.Shape,
                            HL.Let(
                                [ curId ],
                                cellGet shapes 1 w,
                                HL.Let(
                                    [ capId ],
                                    arrayLengthForShape arrShape (cellGet shapes 0 w),
                                    HL.IfRawBool(
                                        bad,
                                        throwExn InvalidOperationExceptionChain (stringLit "Cannot advance past the end of the buffer."),
                                        HL.Seq(cellSet shapes 1 w (HL.Op(IAdd W64, [ cur; c ])), unitLit))))))
                Shape = int32Shape }
        | "Clear", [] ->
            let wId = freshIdent "abw_clr_w"
            let w = HL.Var wId
            Some {
                Expr =
                    HL.Let(
                        [ wId ],
                        receiver.Expr,
                        HL.Seq(
                            lowerArrayClear elemShape (cellGet shapes 0 w) (cellGet shapes 1 w),
                            HL.Seq(cellSet shapes 1 w (intLit 0L), unitLit)))
                Shape = int32Shape }
        | "ResetWrittenCount", [] ->
            Some { Expr = HL.Seq(cellSet shapes 1 receiver.Expr (intLit 0L), unitLit); Shape = int32Shape }
        | _ -> None
    // --- embedded resources ---------------------------------------------------------------------
    // The one resource this runtime carries is the Unicode character database; its stream is a
    // one-slot cell holding the read position. Any other name is "not found", i.e. null.
    | "GetManifestResourceStream", AssemblyValue, [ resourceName ] ->
        match tryStringLiteral resourceName.Expr with
        | Some "ucd.dat" -> Some { Expr = fsharpTupleNewWithMask [ intLit 0L ] [ false ]; Shape = ResourceStreamValue }
        | Some _ -> Some { Expr = dwJsNullLit; Shape = ResourceStreamValue }
        | None -> None
    | "Read", ResourceStreamValue, [ target; offset; count ] ->
        Some(lowerUcdResourceStreamRead receiver target offset count)
    // --- SortedSet: a cell holding a Set's tree ----------------------------------------------------
    | _, ClassValue("System.Collections.Generic.SortedSet`1", [ elem ]), _ ->
        let setId = freshIdent "sorted_set"
        let set = { receiver with Expr = HL.Var setId }
        let tree () = sortedSetTree set
        let bound (body: HL.Expr) = HL.Let([ setId ], receiver.Expr, body)
        match name, args with
        | "Add", [ item ] ->
            // Adds unless present, and answers whether it did.
            let beforeId = freshIdent "sorted_set_count"
            Some
                { Expr =
                    bound (
                        HL.Let(
                            [ beforeId ], lowerLengthValue (tree ()),
                            HL.Seq(
                                cellSet [ TypedSetValue elem ] 0 set.Expr (setAddValue item (tree ())).Expr,
                                rawNe (lowerLengthValue (tree ())) (HL.Var beforeId))))
                  Shape = int32Shape }
        | "Remove", [ item ] ->
            let beforeId = freshIdent "sorted_set_count"
            Some
                { Expr =
                    bound (
                        HL.Let(
                            [ beforeId ], lowerLengthValue (tree ()),
                            HL.Seq(
                                cellSet [ TypedSetValue elem ] 0 set.Expr (setRemoveValue item (tree ())).Expr,
                                rawNe (lowerLengthValue (tree ())) (HL.Var beforeId))))
                  Shape = int32Shape }
        | "Contains", [ item ] -> Some { setContainsValue item (tree ()) with Expr = bound (setContainsValue item (tree ())).Expr }
        | "get_Count", [] -> Some { Expr = bound (lowerLengthValue (tree ())); Shape = int32Shape }
        | "Clear", [] -> Some { Expr = bound (HL.Seq(cellSet [ TypedSetValue elem ] 0 set.Expr listNilValue, unitLit)); Shape = int32Shape }
        | _ -> None
    // --- Stopwatch (see STOPWATCH) -----------------------------------------------------------------
    | _, ClassValue("System.Diagnostics.Stopwatch", _), _ ->
        let watchId = freshIdent "stopwatch"
        let watch = HL.Var watchId
        let bound (body: HL.Expr) = HL.Let([ watchId ], receiver.Expr, body)
        let unitOf (body: HL.Expr) = Some { Expr = bound (HL.Seq(body, unitLit)); Shape = int32Shape }
        let int64Shape = IntValue(W64, Signed)
        let stop = cellSet stopwatchShapes 1 watch (stopwatchElapsedMs watch)
        let restart running =
            let startId = freshIdent "stopwatch_now"
            HL.Let(
                [ startId ],
                clockMs (),
                HL.Seq(
                    cellSet stopwatchShapes 0 watch (HL.Var startId),
                    HL.Seq(cellSet stopwatchShapes 1 watch (intLit 0L), cellSet stopwatchShapes 2 watch (intLit running))))
        match name, args with
        | "get_ElapsedMilliseconds", [] -> Some { Expr = bound (stopwatchElapsedMs watch); Shape = int64Shape }
        | "get_ElapsedTicks", [] ->
            Some { Expr = bound (HL.Op(IMul W64, [ stopwatchElapsedMs watch; intLit 1000000L ])); Shape = int64Shape }
        | "get_IsRunning", [] -> Some { Expr = bound (cellGet stopwatchShapes 2 watch); Shape = int32Shape }
        | "Start", [] ->
            unitOf (
                HL.IfRawBool(
                    rawNonZero (cellGet stopwatchShapes 2 watch),
                    intLit 0L,
                    HL.Seq(cellSet stopwatchShapes 0 watch (clockMs ()), HL.Seq(cellSet stopwatchShapes 2 watch (intLit 1L), intLit 0L))))
        | "Stop", [] -> unitOf (HL.Seq(stop, cellSet stopwatchShapes 2 watch (intLit 0L)))
        | "Reset", [] -> unitOf (restart 0L)
        | "Restart", [] -> unitOf (restart 1L)
        | _ -> None
    // --- Dictionary -----------------------------------------------------------------------------
    | "TryGetValue", DictionaryValue(keyShape, valueShape), [ key ] ->
        Some { Expr = dictionaryTryGetTuple keyShape valueShape receiver.Expr key.Expr; Shape = TupleValue [ int32Shape; valueShape ] }
    | "ContainsKey", DictionaryValue(keyShape, valueShape), [ key ] ->
        Some { Expr = rawGe (hashFind keyShape valueShape receiver.Expr key.Expr) (intLit 0L); Shape = int32Shape }
    | "Add", DictionaryValue(keyShape, valueShape), [ key; value ] ->
        Some { Expr = dictionaryAdd keyShape valueShape receiver.Expr key value.Expr; Shape = int32Shape }
    | ("get_Item" | "Item"), DictionaryValue(keyShape, valueShape), [ key ] ->
        Some { Expr = dictionaryGet keyShape valueShape receiver.Expr key; Shape = valueShape }
    | "set_Item", DictionaryValue(keyShape, valueShape), [ key; value ] ->
        Some { Expr = hashSet keyShape valueShape receiver.Expr key.Expr value.Expr; Shape = int32Shape }
    | "Remove", DictionaryValue(keyShape, valueShape), [ key ] ->
        Some { Expr = HL.PlainClosureCall(HL.Var (hashTableFnsOf keyShape valueShape).Remove, [ receiver.Expr; key.Expr ]); Shape = int32Shape }
    | "get_Keys", DictionaryValue(keyShape, _), [] ->
        Some(hashTableToListValue { receiver with Shape = HashSetValue keyShape })
    // --- HashSet ----------------------------------------------------------------------------------
    // `HashSet.Add` adds an element at most once and answers whether it did.
    | "Add", HashSetValue elemShape, [ value ] -> Some { Expr = hashSetAdd elemShape receiver.Expr value.Expr; Shape = int32Shape }
    | "Contains", HashSetValue elemShape, [ item ] ->
        Some { Expr = rawGe (hashSetFind elemShape receiver.Expr item.Expr) (intLit 0L); Shape = int32Shape }
    | "Remove", HashSetValue elemShape, [ item ] ->
        Some { Expr = HL.PlainClosureCall(HL.Var (hashSetFnsOf elemShape).Remove, [ receiver.Expr; item.Expr ]); Shape = int32Shape }
    | "Clear", DictionaryValue(keyShape, valueShape), [] ->
        Some { Expr = flatHashTableClear keyShape valueShape true receiver.Expr; Shape = int32Shape }
    | "Clear", HashSetValue elemShape, [] ->
        Some { Expr = flatHashTableClear elemShape int32Shape false receiver.Expr; Shape = int32Shape }
    // --- ResizeArray / Stack (array-backed) --------------------------------------------------------
    | "Add", (ResizeArrayValue elemShape | StackValue elemShape), [ value ] ->
        Some { Expr = resizeArrayPushValue elemShape receiver.Expr value.Expr; Shape = int32Shape }
    // F# Map / Set instance members (the receiver is the sorted list).
    | "Add", TypedMapValue _, [ key; value ] -> Some(mapAddValue key value receiver)
    | "Add", TypedSetValue _, [ item ] -> Some(setAddValue item receiver)
    | "Remove", TypedMapValue _, [ key ] -> Some(mapRemoveValue key receiver)
    | "Remove", TypedSetValue _, [ item ] -> Some(setRemoveValue item receiver)
    | "Contains", TypedSetValue _, [ item ] -> Some(setContainsValue item receiver)
    | ("get_Count" | "Count"), (TypedMapValue _ | TypedSetValue _), [] -> Some { Expr = lowerLengthValue receiver; Shape = int32Shape }
    | "get_IsEmpty", (TypedMapValue _ | TypedSetValue _), [] -> Some { Expr = lowerIsEmptyValue receiver; Shape = int32Shape }
    // A map entry (`KeyValuePair`) is the (key, value) tuple.
    | "get_Key", ClassValue("System.Collections.Generic.KeyValuePair`2", [ keyShape; valueShape ]), [] ->
        Some { Expr = tupleSlotValue [ keyShape; valueShape ] receiver.Expr 0; Shape = keyShape }
    | "get_Value", ClassValue("System.Collections.Generic.KeyValuePair`2", [ keyShape; valueShape ]), [] ->
        Some { Expr = tupleSlotValue [ keyShape; valueShape ] receiver.Expr 1; Shape = valueShape }
    | ("Push"), (ResizeArrayValue elemShape | StackValue elemShape), [ value ] ->
        Some { Expr = resizeArrayPushValue elemShape receiver.Expr value.Expr; Shape = int32Shape }
    | ("get_Item" | "Item"), (ResizeArrayValue elemShape), [ index ] ->
        Some { Expr = arrayGetForShape receiver.Shape receiver.Expr (idx index); Shape = elemShape }
    | "set_Item", (ResizeArrayValue _), [ index; value ] ->
        Some { Expr = HL.Seq(arraySetForShape receiver.Shape receiver.Expr (idx index) value, unitLit); Shape = int32Shape }
    | "Pop", (ResizeArrayValue elemShape | StackValue elemShape), [] ->
        Some { Expr = jsArrayLoadValue elemShape (fsharpArrayBackedPop receiver.Expr); Shape = elemShape }
    | "Peek", (ResizeArrayValue elemShape | StackValue elemShape), [] ->
        let len = arrayLengthForShape receiver.Shape receiver.Expr
        Some { Expr = arrayGetForShape receiver.Shape receiver.Expr (HL.Op(ISub W64, [ len; intLit 1L ])); Shape = elemShape }
    | "RemoveAt", (ResizeArrayValue _ | StackValue _), [ index ] ->
        Some { Expr = emitIgnored (fsharpResizeArraySplice receiver.Expr (dwTaggedInt (idx index)) (dwTaggedInt (intLit 1L))) (intLit 0L)
               Shape = int32Shape }
    | "RemoveRange", (ResizeArrayValue _ | StackValue _), [ index; count ] ->
        Some { Expr = emitIgnored (fsharpResizeArraySplice receiver.Expr (dwTaggedInt (idx index)) (dwTaggedInt (idx count))) (intLit 0L)
               Shape = int32Shape }
    | "Insert", (ResizeArrayValue elemShape), [ index; value ] ->
        Some(lowerResizeArrayInsertValue elemShape receiver index value)
    | "AddRange", (ResizeArrayValue elemShape), [ source ] ->
        tryLowerResizeArrayAddRangeValue elemShape receiver source
    | "GetRange", (ResizeArrayValue elemShape), [ index; count ] ->
        Some(lowerResizeArrayGetRangeValue elemShape receiver index count)
    | "ToArray", MemoryStreamValue, [] ->
        let bytes = IntValue(W8, Unsigned)
        Some { Expr = lowerArrayCopyValue { receiver with Shape = ResizeArrayValue bytes }; Shape = ArrayValue bytes }
    // `stream.CopyTo(target)` from a decompression stream. Constructing one throws (see
    // `lowerNewObject`), so this is never reached with a live stream; it evaluates its operands.
    | "CopyTo", CompressionStreamValue, [ target ] ->
        Some { Expr = HL.Seq(receiver.Expr, HL.Seq(target.Expr, unitLit)); Shape = int32Shape }
    // `flags.HasFlag flag`
    | "HasFlag", EnumValue _, [ flag ] ->
        let receiverRaw = coerceIntExpr W64 receiver.Expr receiver.Shape
        let flagId = freshIdent "has_flag"
        Some { Expr =
                HL.Let(
                    [ flagId ],
                    coerceIntExpr W64 flag.Expr flag.Shape,
                    HL.Op(ICmp(W64, Eq), [ HL.Op(IAnd W64, [ receiverRaw; HL.Var flagId ]); HL.Var flagId ]))
               Shape = int32Shape }
    // `xs.[i]` / `xs.Item i` on an F# list.
    | ("get_Item" | "Item"), ListValue elemShape, [ index ] ->
        Some { Expr = lowerListItemValue elemShape receiver.Expr (idx index); Shape = elemShape }
    | "ToArray", HashSetValue elemShape, [] -> Some { Expr = lowerToArrayValue receiver; Shape = ArrayValue elemShape }
    | "ToArray", (ResizeArrayValue elemShape | StackValue elemShape), [] ->
        Some { Expr = lowerArrayCopyValue { receiver with Shape = ResizeArrayValue elemShape }; Shape = ArrayValue elemShape }
    | "Contains", ResizeArrayValue _, [ item ] ->
        Some(lowerArrayContainsValue receiver.Shape receiver.Expr item)
    | "Contains", ListValue _, [ item ] -> Some(lowerListContainsValue item receiver)
    // --- StringBuilder --------------------------------------------------------------------------
    // The receiver is evaluated once: in `sb.Append(a).Append(b)` it is the inner Append.
    | "Append", StringBuilderValue, [ value ] ->
        let sbId = freshIdent "sb_append"
        Some { Expr = HL.Let([ sbId ], receiver.Expr, emitIgnored (fsharpResizeArrayPush (HL.Var sbId) (stringBuilderAppendPart value)) (HL.Var sbId)); Shape = StringBuilderValue }
    // `sb.[i]`: the unit at i of the parts (a builder is a list of parts here), read without
    // joining them; out of range throws as for a string.
    | ("get_Chars" | "get_Item"), StringBuilderValue, [ index ] ->
        let sbId, iId = freshIdent "sb_chars", freshIdent "sb_chars_index"
        let sb, i = HL.Var sbId, HL.Var iId
        Some
            { Expr =
                HL.Let(
                    [ sbId ], receiver.Expr,
                    HL.Let(
                        [ iId ], idx index,
                        HL.IfRawBool(
                            HL.Op(ICmp(W64, Ge), [ HL.Op(IAnd W64, [ i; intLit 0xFFFFFFFFL ]); call "fsharp_string_builder_length" [ sb ] ]),
                            throwExn IndexOutOfRangeChain (stringLit "Index was outside the bounds of the array."),
                            call "fsharp_string_builder_char_at" [ sb; i ])))
              Shape = CharValue }
    | "get_Length", StringBuilderValue, [] ->
        Some { Expr = call "fsharp_string_builder_length" [ receiver.Expr ]; Shape = int32Shape }
    // `sb.Append(s, start, count)`: that part of s.
    | "Append", StringBuilderValue, [ text; start; count ] when text.Shape = StringValue ->
        let sbId, startId = freshIdent "sb_append_part", freshIdent "sb_append_start"
        Some
            { Expr =
                HL.Let(
                    [ sbId ], receiver.Expr,
                    HL.Let(
                        [ startId ], idx start,
                        HL.Seq(
                            fsharpResizeArrayPush
                                (HL.Var sbId)
                                (call "fsharp_string_substring" [ text.Expr; dwTaggedInt (HL.Var startId); dwTaggedInt (rawAdd (HL.Var startId) (idx count)) ]),
                            HL.Var sbId)))
              Shape = StringBuilderValue }
    // `sb.Append(c, n)`: the character n times.
    | "Append", StringBuilderValue, [ value; count ] when value.Shape = CharValue ->
        let sbId, iId, nId, cId = freshIdent "sb_append_n", freshIdent "sb_append_i", freshIdent "sb_append_count", freshIdent "sb_append_c"
        Some
            { Expr =
                HL.Let(
                    [ sbId ], receiver.Expr,
                    HL.Let(
                        [ cId ], charOrString value,
                        HL.Let(
                            [ nId ], idx count,
                            HL.Let(
                                [ iId ], intLit 0L,
                                HL.Seq(
                                    HL.rawBoolWhileLoop
                                        (rawLt (HL.Var iId) (HL.Var nId))
                                        (HL.Seq(fsharpResizeArrayPush (HL.Var sbId) (HL.Var cId), HL.Set(iId, rawAdd (HL.Var iId) (intLit 1L)))),
                                    HL.Var sbId)))))
              Shape = StringBuilderValue }
    | "ToString", StringBuilderValue, [] ->
        Some { Expr = call "fsharp_string_builder_to_string" [ receiver.Expr ]; Shape = StringValue }
    | "Clear", StringBuilderValue, [] ->
        let sbId = freshIdent "sb_clear"
        let sb = HL.Var sbId
        Some { Expr = HL.Let([ sbId ], receiver.Expr, emitIgnored (fsharpResizeArraySplice sb (dwTaggedInt (intLit 0L)) (call "fsharp_resize_array_len_smi" [ sb ])) sb); Shape = StringBuilderValue }
    | "Clear", (ResizeArrayValue _ | StackValue _), [] ->
        let arrId = freshIdent "collection_clear"
        let arr = HL.Var arrId
        Some { Expr = HL.Let([ arrId ], receiver.Expr, emitIgnored (fsharpResizeArraySplice arr (dwTaggedInt (intLit 0L)) (call "fsharp_resize_array_len_smi" [ arr ])) (intLit 0L)); Shape = int32Shape }
    // --- F# Map instance members ----------------------------------------------------------------
    | "TryFind", TypedMapValue _, [ key ] -> Some(mapTryFindValue key receiver)
    | "ContainsKey", TypedMapValue _, [ key ] ->
        Some { Expr = rawNonZero (mapFindNode key receiver); Shape = int32Shape }
    | ("Find" | "get_Item" | "Item"), TypedMapValue _, [ key ] -> Some(mapFindValue key receiver)
    // --- System.String methods ------------------------------------------------------------------
    // `s.TrimEnd()` arrives with its (empty) params array: white space, as with no argument.
    | ("Trim" | "TrimStart" | "TrimEnd"), StringValue, [ _ ]
        when (match rawArgExprs |> List.map stripWrappers with [ NewArray(_, []) ] -> true | _ -> false) ->
        let builtin = match name with "Trim" -> "fsharp_string_trim" | "TrimStart" -> "fsharp_string_trim_start" | _ -> "fsharp_string_trim_end"
        Some { Expr = call builtin [ receiver.Expr ]; Shape = StringValue }
    // Trim / TrimStart / TrimEnd with characters (a char or a constant char array).
    | ("Trim" | "TrimStart" | "TrimEnd"), StringValue, (_ :: _) when (rawArgExprs |> List.tryHead |> Option.bind tryCharSeparatorCodes).IsSome ->
        let codes = (tryCharSeparatorCodes rawArgExprs.Head).Value
        let front, back = (name <> "TrimEnd"), (name <> "TrimStart")
        let sId, lenId, iId, jId = freshIdent "trim_s", freshIdent "trim_len", freshIdent "trim_i", freshIdent "trim_j"
        let sv, len, i, j = HL.Var sId, HL.Var lenId, HL.Var iId, HL.Var jId
        let isIn (c: HL.Expr) =
            codes |> List.map (fun code -> rawSame c (intLit code)) |> List.reduce (fun x y -> HL.Op(IOr W64, [ x; y ]))
        let unitAt (k: HL.Expr) = lowerStringCharCodeAtValue sv k
        Some
            { Expr =
                HL.Let(
                    [ sId ], receiver.Expr,
                    HL.Let(
                        [ lenId ], fsharpStringLengthValue sv,
                        HL.Let(
                            [ iId ], intLit 0L,
                            HL.Let(
                                [ jId ], len,
                                HL.Seq(
                                    (if front then
                                        HL.rawBoolWhileLoop
                                            (HL.IfRawBool(rawLt i len, isIn (unitAt i), intLit 0L))
                                            (HL.Set(iId, rawAdd i (intLit 1L)))
                                     else unitLit),
                                    HL.Seq(
                                        (if back then
                                            HL.rawBoolWhileLoop
                                                (HL.IfRawBool(HL.Op(ICmp(W64, Gt), [ j; i ]), isIn (unitAt (rawSub j (intLit 1L))), intLit 0L))
                                                (HL.Set(jId, rawSub j (intLit 1L)))
                                         else unitLit),
                                        call "fsharp_string_substring" [ sv; dwTaggedInt i; dwTaggedInt j ]))))))
              Shape = StringValue }
    // `a.Equals(b)` / `a.Equals(b, comparison)`: as String.Equals.
    | "Equals", StringValue, [ other ] when other.Shape = StringValue -> Some { Expr = eqExpr receiver other; Shape = int32Shape }
    | "Equals", StringValue, [ other; { Expr = HL.Lit(HL.LInt mode); Shape = EnumValue "System.StringComparison" } ] when other.Shape = StringValue ->
        if mode &&& 1L = 0L then Some { Expr = eqExpr receiver other; Shape = int32Shape }
        else
            let lower (v: LoweredExpr) = { v with Expr = ignoreCaseFold mode v.Expr }
            Some { Expr = eqExpr (lower receiver) (lower other); Shape = int32Shape }
    // StartsWith / EndsWith / IndexOf with a StringComparison: the ordinal ones are the plain
    // calls; the IgnoreCase ones (odd values) compare lower-cased.
    | ("StartsWith" | "EndsWith" | "IndexOf"), StringValue, [ needle; { Expr = HL.Lit(HL.LInt mode); Shape = EnumValue "System.StringComparison" } ] ->
        let lower (e: HL.Expr) = if mode &&& 1L = 1L then ignoreCaseFold mode e else e
        let r, n = lower receiver.Expr, lower (charOrString needle)
        match name with
        | "StartsWith" -> Some { Expr = call "fsharp_string_starts_with" [ r; n ]; Shape = int32Shape }
        | "EndsWith" -> Some { Expr = call "fsharp_string_ends_with" [ r; n ]; Shape = int32Shape }
        | _ -> Some { Expr = untagFromHiddenSlot "int64" (call "fsharp_string_index_of" [ r; n; dwTaggedInt (intLit 0L) ]); Shape = int32Shape }
    | "IndexOf", StringValue, [ needle; start; { Expr = HL.Lit(HL.LInt mode); Shape = EnumValue "System.StringComparison" } ] ->
        let lower (e: HL.Expr) = if mode &&& 1L = 1L then ignoreCaseFold mode e else e
        Some
            { Expr = untagFromHiddenSlot "int64" (call "fsharp_string_index_of" [ lower receiver.Expr; lower (charOrString needle); dwTaggedInt (idx start) ])
              Shape = int32Shape }
    // Insert / Remove: an index outside the string throws, as in .NET.
    | ("Insert" | "Remove"), StringValue, (first :: rest)
        when (match name, rest with
              | "Insert", [ t ] -> t.Shape = StringValue
              | "Remove", ([] | [ _ ]) -> true
              | _ -> false) ->
        let sId, aId, bId = freshIdent "edit_s", freshIdent "edit_a", freshIdent "edit_b"
        let sv, a, b = HL.Var sId, HL.Var aId, HL.Var bId
        let len = fsharpStringLengthValue sv
        let sub x y = call "fsharp_string_substring" [ sv; dwTaggedInt x; dwTaggedInt y ]
        let outOfRange = throwExn ArgumentOutOfRangeChain (stringLit "Index and count must refer to a location within the string.")
        let body, test =
            match name, rest with
            | "Insert", _ ->
                strConcat (strConcat (sub (intLit 0L) a) b) (sub a len), HL.Op(ICmp(W64, Gt), [ a; len ])
            | _, [] -> sub (intLit 0L) a, HL.Op(ICmp(W64, Ge), [ a; len ])
            | _ -> strConcat (sub (intLit 0L) a) (sub (rawAdd a b) len), HL.Op(ICmp(W64, Gt), [ rawAdd a b; len ])
        let second =
            match name, rest with
            | "Insert", [ text ] -> text.Expr
            | _, [ count ] -> idx count
            | _ -> intLit 0L
        Some
            { Expr =
                HL.Let(
                    [ sId ], receiver.Expr,
                    HL.Let(
                        [ aId ], idx first,
                        HL.Let(
                            [ bId ], second,
                            HL.IfRawBool(
                                HL.Op(IOr W64, [ rawLt a (intLit 0L); HL.Op(IOr W64, [ (if name = "Remove" && not rest.IsEmpty then rawLt b (intLit 0L) else intLit 0L); test ]) ]),
                                outOfRange,
                                body))))
              Shape = StringValue }
    | "Substring", StringValue, [ start ] ->
        Some { Expr = call "fsharp_string_substring" [ receiver.Expr; dwTaggedInt start.Expr; dwTaggedInt (fsharpStringLengthValue receiver.Expr) ]; Shape = StringValue }
    | "Substring", StringValue, [ start; len ] ->
        let endIndex = HL.Op(IAdd W64, [ start.Expr; len.Expr ])
        Some { Expr = call "fsharp_string_substring" [ receiver.Expr; dwTaggedInt start.Expr; dwTaggedInt endIndex ]; Shape = StringValue }
    | "ToCharArray", StringValue, [] -> Some { Expr = lowerStringToArrayValue receiver; Shape = ArrayValue CharValue }
    | ("ToLower" | "ToLowerInvariant"), StringValue, [] ->
        Some { Expr = invariantStringCase StringOps.FSharpStringToLower receiver.Expr; Shape = StringValue }
    | ("ToUpper" | "ToUpperInvariant"), StringValue, [] ->
        Some { Expr = invariantStringCase StringOps.FSharpStringToUpper receiver.Expr; Shape = StringValue }
    | "Trim", StringValue, [] -> Some { Expr = call "fsharp_string_trim" [ receiver.Expr ]; Shape = StringValue }
    | "TrimStart", StringValue, [] -> Some { Expr = call "fsharp_string_trim_start" [ receiver.Expr ]; Shape = StringValue }
    | "TrimEnd", StringValue, [] -> Some { Expr = call "fsharp_string_trim_end" [ receiver.Expr ]; Shape = StringValue }
    | "StartsWith", StringValue, [ prefix ] ->
        Some { Expr = call "fsharp_string_starts_with" [ receiver.Expr; charOrString prefix ]; Shape = int32Shape }
    | "EndsWith", StringValue, [ suffix ] ->
        Some { Expr = call "fsharp_string_ends_with" [ receiver.Expr; charOrString suffix ]; Shape = int32Shape }
    | "Contains", StringValue, [ needle ] ->
        Some { Expr = jsBoolToRaw (call "fsharp_string_contains" [ receiver.Expr; charOrString needle ]); Shape = int32Shape }
    | "Replace", StringValue, [ search; replacement ] when search.Shape = StringValue ->
        // Evaluate both arguments before reporting an invalid oldValue. A null
        // newValue means removal, not a string the runtime can open.
        let sId, aId, bId = freshIdent "replace_s", freshIdent "replace_old", freshIdent "replace_new"
        let a, b = HL.Var aId, HL.Var bId
        let nullArg = "|System.ArgumentNullException|System.ArgumentException|System.SystemException|System.Exception|"
        let replace =
            call "fsharp_string_replace" [ HL.Var sId; a; HL.IfRawBool(rawEq b dwJsNullLit, stringLit "", b) ]
        let body =
            HL.IfRawBool(
                rawEq a dwJsNullLit,
                throwExn nullArg (stringLit "Value cannot be null. (Parameter 'oldValue')"),
                HL.IfRawBool(
                    rawEq (fsharpStringLengthValue a) (intLit 0L),
                    throwExn ArgumentChain (stringLit "The value cannot be an empty string. (Parameter 'oldValue')"),
                    replace))
        Some { Expr = HL.Let([ sId ], receiver.Expr, HL.Let([ aId ], search.Expr, HL.Let([ bId ], replacement.Expr, body)))
               Shape = StringValue }
    | "Replace", StringValue, [ search; replacement ] ->
        Some { Expr = call "fsharp_string_replace" [ receiver.Expr; charOrString search; charOrString replacement ]; Shape = StringValue }
    | "IndexOf", StringValue, [ needle ] ->
        Some { Expr = untagFromHiddenSlot "int64" (call "fsharp_string_index_of" [ receiver.Expr; charOrString needle; dwTaggedInt (intLit 0L) ]); Shape = int32Shape }
    | "IndexOf", StringValue, [ needle; start ] ->
        Some { Expr = untagFromHiddenSlot "int64" (call "fsharp_string_index_of" [ receiver.Expr; charOrString needle; dwTaggedInt start.Expr ]); Shape = int32Shape }
    | "ToString", StringValue, [] -> Some receiver
    // `x.ToString(CultureInfo.InvariantCulture)` on a float is the same text as F#'s `string x`
    // (both are .NET's shortest round-trip "G" in the invariant culture).
    | "ToString", (FloatValue | RawFloat64Value), [ _ ]
        when (match rawArgExprs |> List.map stripWrappers with
              | [ Call(None, m, _, _, []) ] ->
                  m.CompiledName = "get_InvariantCulture"
                  && (m.DeclaringEntity |> Option.exists (fun e -> e.FullName = "System.Globalization.CultureInfo"))
              | _ -> false) ->
        match tryFSharpStringOfValue receiver with
        | Some expr -> Some { Expr = expr; Shape = StringValue }
        | None -> None
    | "ToString", _, [] ->
        match tryFSharpStringOfValue receiver with
        | Some expr -> Some { Expr = expr; Shape = StringValue }
        | None -> None
    // String.Split, every overload: the separator is a char, a char[], a string or a string[]
    // (the resolved overload's first parameter), then an optional count and StringSplitOptions.
    // fsharp_string_split_dotnet does what .NET does; a constant char set with neither a count nor
    // TrimEntries keeps the inline loop of lowerStringSplitCharsValue.
    | "Split", StringValue, _ when not rawArgExprs.IsEmpty ->
        let types =
            if parameterTypes.Length = args.Length then parameterTypes
            else rawArgExprs |> List.map (fun a -> typeDefinitionName a.Type)
        let typed = List.zip types (List.zip args rawArgExprs)
        let argOf (typeName: string) = typed |> List.tryPick (fun (t, a) -> if t = typeName then Some a else None)
        let count = argOf "System.Int32" |> Option.map fst
        let options = argOf "System.StringSplitOptions" |> Option.map fst
        let optionsLit =
            match options with
            | None -> Some 0L
            | Some { Expr = HL.Lit(HL.LInt n) } -> Some n
            | Some _ -> None
        let separator =
            match types, rawArgExprs with
            | ("System.Char[]" | "System.Char") :: _, sepExpr :: _ ->
                match tryCharSeparatorCodes sepExpr with
                | Some codes when count.IsNone && (optionsLit = Some 0L || optionsLit = Some 1L) -> Choice1Of2 codes
                | Some codes ->
                    let text = String(codes |> List.map (fun c -> char c) |> Array.ofList)
                    Choice2Of2(Some(2L, stringLit text))
                | None when types.Head = "System.Char" -> Choice2Of2(Some(2L, charOrString args.Head))
                | None -> Choice2Of2(Some(2L, call "fsharp_string_from_char_array" [ args.Head.Expr ]))
            | "System.String" :: _, _ -> Choice2Of2(Some(0L, args.Head.Expr))
            | "System.String[]" :: _, _ when args.Head.Shape = ArrayValue StringValue -> Choice2Of2(Some(1L, args.Head.Expr))
            | _ -> Choice2Of2 None
        match separator with
        | Choice1Of2 codes -> Some(lowerStringSplitCharsValue receiver codes (optionsLit = Some 1L))
        | Choice2Of2 None -> None
        | Choice2Of2(Some(mode, sepExpr)) ->
            let countId, optionsId = freshIdent "split_count", freshIdent "split_options"
            let countExpr = count |> Option.map idx |> Option.defaultValue (intLit (int64 Int32.MaxValue))
            let optionsExpr = options |> Option.map (fun o -> o.Expr) |> Option.defaultValue (intLit 0L)
            let split =
                copyStringArrayResultToFSharpArrayValue
                    (call "fsharp_string_split_dotnet"
                        [ receiver.Expr
                          sepExpr
                          HL.Op(IOr W64, [ intLit (mode <<< 4); HL.Var optionsId ])
                          HL.Var countId ])
                    (JsArrayValue StringValue)
            // .NET's argument checks: a negative count, options other than None /
            // RemoveEmptyEntries / TrimEntries.
            let checkedSplit =
                HL.IfRawBool(
                    rawLt (HL.Var countId) (intLit 0L),
                    throwExn ArgumentOutOfRangeChain (stringLit "Count cannot be less than zero. (Parameter 'count')"),
                    HL.IfRawBool(
                        HL.Op(ICmp(W64, Ne), [ HL.Op(IAnd W64, [ HL.Var optionsId; intLit -4L ]); intLit 0L ]),
                        throwExn ArgumentChain (stringLit "Value of flags is invalid. (Parameter 'options')"),
                        split.Expr))
            Some
                { Expr = HL.Let([ countId ], countExpr, HL.Let([ optionsId ], optionsExpr, checkedSplit))
                  Shape = split.Shape }
    | _ -> None

/// `System.{Int32,Int64,Double,...}.TryParse s` used in a tuple context. F#'s auto-tupling of the
/// out parameter makes the call's TYPE `bool * T`, which is exactly how the checker reports it -
/// so the recovery is entirely type-driven, and it hands off to the SAME shared parse emitters the
/// legacy front-end's `tryLowerTryParseParts` uses.
and private tryLowerTypedNumericTryParse env (e: FSharpExpr) (name: string) (args: FSharpExpr list) : Lowering<LoweredExpr option> =
    lowering {
        if name <> "TryParse" then return None
        else
            match shapeOf env e with
            | TupleValue [ okShape; valueShape ] when okShape = int32Shape ->
                match args |> List.filter (isUnitExpr >> not) with
                | strExpr :: rest ->
                    let! strArg = valueOf env strExpr
                    let! styles = Lowering.mapList (valueOf env) (rest |> List.filter isNumberStylesExpr)
                    return Some
                        { Expr = lowerNumericTryParse strArg.Expr styles valueShape (fun ok value ->
                              slottedTupleNew [ int32Shape; valueShape ] [ ok; value ])
                          Shape = TupleValue [ int32Shape; valueShape ] }
                | [] -> return None
            | _ -> return None
    }

// ---------------------------------------------------------------------------
// AGGREGATES - the conventions the code above implements.
//
// Every ordinary record and every ordinary DU is a COMPACT, INDEX-addressed packed aggregate
// (hidden slots are only for the one shared DOM record, which this front-end refuses).
// Allocation always goes through a GC-root-MASKED constructor. Bit i of the mask tells the
// collector to trace slot i; a wrong mask is not a wrong answer, it is heap corruption that
// surfaces much later. The mask is DERIVED, once, in LayoutEmit:
//     shapeIsGcRoot -> aggregateSlotIsGcRoot / compactRecordFieldSlotRoots -> aggregateSlotOrder
//       -> fsharpAggregateRootMask -> ...CtorWithMask
//
//   record : fsharp_record_new:<Name>:gc=<mask>   slots in `recordLayoutOfType` order
//   union  : fsharp_union_new:<U>:<C>:gc=<mask>   (smi tag :: slots); slot 0 is the tag and is
//            NEVER a root; the case's fields follow in `unionCaseLayoutOf` order
//   tuple  : fsharp_tuple_new:gc=<mask>           elems
//   list   : fsharp_list_cons:gc=<mask>           [head; tail]; nil is the immediate 0
//   array  : fsharp_array_new:gc=<mask>           elems (byte arrays have their own ctor)
//
// SLOT REPRESENTATION (LayoutEmit: EXACT INTEGERS states the invariant behind it):
//   record / union / class field, and the cells this front-end introduces
//       int / enum / char / bool up to 32 bits   one RAW slot (not a root)
//       int64 / uint64, raw float                two RAW slots, low half first (not roots)
//       tagged float                             a boxed number (a root)
//       reference                                as it is (a root)
//     a record too wide for the 32-bit mask is laid out references first, or - with more than
//     31 references - with every slot scanned and its scalars in scanned-slot form
//   tuple / list / option / result / array element
//       int up to 32 bits   RAW slot;   int64 -> `scannedSlotInt`, raw float -> boxed (roots)
//   ResizeArray / Dictionary / HashSet / Stack element (a JS array: every slot scanned)
//       any integer -> `scannedSlotInt`; raw float -> boxed
//   closure capture, module-level value, `obj`   see CAPTURES
//
// F# `list` and `option` are NOT generic unions - `x :: xs` / `[]` / `Some` / `None` have
// dedicated representations (with an immediate-nullary fast path), and NewUnionCase on those
// entities is routed away from fsharpUnionNewNamed.
//
// ---------------------------------------------------------------------------

// ---------------------------------------------------------------------------
// Entry assembly
//
// Two jobs the legacy front-end also does, and which the typed front-end must not skip:
//
//  1. SOURCE DCE. Only the bindings reachable from the entry are lowered. Without this the
//     whole compilation unit has to lower, so one unimplemented node anywhere in the file
//     fails a row that never touches it.
//  2. TOP-LEVEL VALUES vs FUNCTIONS. A `let xs = set [...]` is a value: it is evaluated ONCE
//     and Let-bound, not turned into a nullary function. Functions that read a top value must
//     therefore be bound after it, and a value whose initialiser calls such a function after
//     THAT - so the bindings are emitted in alternating function/value layers (see LAYERING in
//     `buildEntryMain`).
// ---------------------------------------------------------------------------

/// Every top-level binding referenced (as a value or as a call target) anywhere under `expr`.
let private referencedTops (implementations: Dictionary<string * string, ResizeArray<TopKey>>) (tops: HashSet<TopKey>) (expr: FSharpExpr) =
    let found = HashSet<TopKey>()
    let note (mfv: FSharpMemberOrFunctionOrValue) =
        let key = topKey mfv
        if tops.Contains key then found.Add key |> ignore
        elif implementations.Count <> 0 && mfv.IsDispatchSlot then
            match mfv.DeclaringEntity with
            | Some ent when ent.IsInterface ->
                match implementations.TryGetValue((entityName ent, mfv.CompiledName)) with
                | true, keys -> found.UnionWith keys
                | _ -> ()
            | _ -> ()
    let noteExpr (e: FSharpExpr) =
        match e with
        | Value v -> note v
        // A write keeps the value too: a `do` (or a function) may be all that assigns it, and the
        // assignment needs its slot even where nothing reachable reads it.
        | ValueSet(v, _) -> note v
        | NewObject(ctor, _, _) -> note ctor
        | Call(_, mfv, _, _, _) -> note mfv
        | CallWithWitnesses(_, mfv, _, _, _, _) -> note mfv
        | _ -> ()
        None
    tryPickExpr id noteExpr expr |> ignore
    found

/// One step of a file's static initialisation, in source order: a module-level value binding
/// (its initialiser is the binding's body) or a `do`.
type private ModuleInitItem =
    | InitValue of FSharpMemberOrFunctionOrValue
    | InitDo of FSharpExpr

/// Can evaluating this module-level initialiser have an effect besides allocating its result?
/// Conservative: constants, reads, lambdas (their bodies do not run) and constructors of such
/// are pure; any call, application, object construction or assignment may not be.
let private initialiserIsPure (e: FSharpExpr) : bool =
    let work = Stack<FSharpExpr>()
    work.Push e
    let mutable pure = true
    while pure && work.Count <> 0 do
        match work.Pop() with
        | DebugPoint(_, inner) | Coerce(_, inner) -> work.Push inner
        | Const _ | Value _ | Lambda _ | TypeLambda _ | DefaultValue _ | BaseValue _ | ThisValue _ -> ()
        | NewTuple(_, args) | NewRecord(_, args) | NewUnionCase(_, _, args) | NewArray(_, args)
        | NewAnonRecord(_, args) -> for arg in List.rev args do work.Push arg
        | Let((_, bound, _), body) -> work.Push body; work.Push bound
        | _ -> pure <- false
    pure

let private newEntryEnv () : Env =
    { Vars = Dictionary<_, _>(symbolIdentity)
      SourceValues = Dictionary<_, _>()
      Snapshots = []
      LocalGenerics = []
      TopValues = Dictionary<_, _>(HashIdentity.Structural)
      // The module record: a heap record (built here or kept in the world).
      Globals = freshIdent "module_values" |> Ident.withKind ValueKind.Value
      NativeCallbacks = None
      TopFunctions = Dictionary<_, _>(HashIdentity.Structural)
      Specializations = Dictionary<_, _>(HashIdentity.Structural)
      Pending = Queue<_>()
      ClassTags = Dictionary()
      TaggedClasses = ResizeArray()
      InterfaceCalls = Dictionary(HashIdentity.Structural)
      TypeInst = []
      Lambdas = Dictionary<_, _>(symbolIdentity)
      LambdaUsedAsValue = HashSet<_>(symbolIdentity)
      InlineLambdas = Dictionary<_, _>(symbolIdentity)
      InlineStack = Set.empty
      InlineDepth = 0
      SpanItemRefs = Dictionary<_, _>(symbolIdentity)
      Arities = Dictionary<_, _>(symbolIdentity)
      AdjacentArguments = None
      Targets = [||]
      TargetWork = Stack<HL.Expr>()
      CurrentFunction = None
      This = None
      ThisCell = None
      Handlers = []
      SpecNames = HashSet<string>()
      CaptureShapes = Dictionary<_, _>()
      Cells = HashSet<_>(symbolIdentity)
      PipelineDefs = Dictionary<_, _>(symbolIdentity)
      CellRequests = HashSet<_>(symbolIdentity)
      KnownTypes = Dictionary<_, _>(symbolIdentity) }

/// Exercise the real applier/typed-leaf lowerer with an already-checked pair of
/// lambda bodies. The synthetic links have no parsing or inference depth.
let checkComposedApplier (depth: int) first second =
    let env = newEntryEnv ()
    // Positive n denotes a prefix of n functions; -n is its rightmost leaf.
    let split n = if n > 1 then Some(n - 1, -n) else None
    let leaf n = applierOf env (if abs n % 2 = 1 then first else second)
    let value = composedApplier split leaf depth int32Shape [{ Expr = intLit 0L; Shape = int32Shape }] |> Lowering.run
    if value.Shape <> int32Shape then failwith "composed applier changed its result type"
    value.Expr

/// Close over just the instantiated classes and called slots. A class that implements
/// the interface but is never constructed must not bring in unreachable method bodies.
let private expandInterfaceCalls (env: Env) (methods: Dictionary<string, ResizeArray<FSharpMemberOrFunctionOrValue>>) =
    for slot in env.InterfaceCalls.Values do
        while slot.Visited < env.TaggedClasses.Count do
            let ty = env.TaggedClasses[slot.Visited]
            slot.Visited <- slot.Visited + 1
            let implements (m: FSharpMemberOrFunctionOrValue) =
                m.IsOverrideOrExplicitInterfaceImplementation
                && (m.ImplementedAbstractSignatures |> Seq.exists (fun s ->
                    s.Name = slot.Method.CompiledName
                    && typeKey (instantiatedFieldType ty s.DeclaringType) = slot.Interface))
            // Take symbols from implementation declarations, not the entity's
            // signature: only the former include the enclosing generic parameters.
            let candidates =
                match methods.TryGetValue(entityName ty.TypeDefinition) with
                | true, ms -> Seq.filter implements ms
                | _ -> Seq.empty
            let before = slot.Targets.Count
            for m in candidates do
                let ps, body = env.TopFunctions[topKey m]
                let flat = List.concat ps
                let typeArgs = List.ofSeq ty.GenericArguments
                let inst = List.zip (List.ofSeq m.GenericParameters) typeArgs
                let parameters =
                    flat.Tail |> List.filter (fun p -> not (isUnitType p.FullType))
                    |> List.map (fun p -> typeKey (p.FullType.Instantiate inst))
                if parameters = slot.ParamTypes then
                    let target = specializationIdent env body m typeArgs
                    let mutable remaining = slot.Args
                    let values =
                        flat |> List.map (fun p ->
                            if isUnitType p.FullType then unitLit
                            else
                                let arg = remaining.Head
                                remaining <- remaining.Tail
                                HL.Var arg)
                    slot.Targets.Add(smi (int64 slot.Visited), HL.PlainClosureCall(HL.Var target, values))
            if slot.Targets.Count = before && (ty.AllInterfaces |> Seq.exists (fun t -> typeKey t = slot.Interface)) then
                failwithf "typed-lower: unable to resolve '%s' on '%s'" slot.Method.FullName (typeKey ty)

/// Wave 31F: When enabled (`--whole-program`), emit single-target interface dispatch wrappers
/// directly without the tag load/compare/throw check.
let mutable wholeProgramDevirt = false

let private interfaceDispatch (slot: InterfaceCall) =
    let body =
        if wholeProgramDevirt && slot.Targets.Count = 1 then
            snd slot.Targets.[0]
        else
            let tag = compactRecordFieldGet UnknownValue false (HL.Var slot.Args.Head) 0L
            let invalid = throwExn NotSupportedChain (stringLit "Invalid interface receiver")
            (List.ofSeq slot.Targets, invalid)
            ||> List.foldBack (fun (key, invoke) next -> HL.IfRawBool(rawEq tag (intLit key), invoke, next))
    slot.Name, HL.Params.plain slot.Args, None, body

let private buildEntryMainCore shared stateless (persistentModule: bool) (entryName: string) (args: HL.Expr list) : HL.Expr =
    let results, adjacent = TypedFrontend.parseAndCheckWithApplications (getSourcePaths ())
    setSharedRecordTypes results
    // Entry-local shape metadata and generated functions are owned by buildEntryMain.
    let env =
        { newEntryEnv () with
            AdjacentArguments = Some adjacent
            NativeCallbacks = if shared then Some(Dictionary(HashIdentity.Structural)) else None }
    noAllocNames.Clear()
    noPreemptNames.Clear()
    spinLockAcquireNames.Clear()
    spinLockReleaseNames.Clear()
    spinLockForbidNames.Clear()
    sharedContinuations.Clear()
    exportInternalNames.Clear()
    noAllocSysVSpecs.Clear()
    // [<NoAlloc>] / [<NoPreempt>] / [<SpinLockAcquire>] / [<SpinLockRelease>] / [<SpinLockForbid>]
    // functions stay out of line, so IR verification passes see each body and every lock transition.
    let keepOutOfLinePred (id: Ident.Ident) =
        noAllocNames.Contains id.Name || noPreemptNames.Contains id.Name
        || spinLockAcquireNames.Contains id.Name || spinLockReleaseNames.Contains id.Name || spinLockForbidNames.Contains id.Name
        || sharedContinuations.Contains id.Name
        || ((shared || emitFSharpMeta) && exportInternalNames.Contains id.Name)
    let keepLivePred (id: Ident.Ident) = exportInternalNames.Contains id.Name
    HighLangOptimize.keepOutOfLine <- keepOutOfLinePred
    HighLangOptimize.keepLive <- keepLivePred
    CpsOptimize.keepOutOfLine <- keepOutOfLinePred
    CpsOptimize.keepLive <- keepLivePred
    Js.IR.LowIROptimize.keepOutOfLine <- fun name ->
        isNoAllocLabel name || isNoPreemptLabel name
        || isSpinLockAcquireLabel name || isSpinLockReleaseLabel name || isSpinLockForbidLabel name
    noAllocActive <- false
    noPreemptActive <- false
    noAllocLambdas.Clear()
    // USER-DEFINED EQUALITY: the type's own Equals / GetHashCode, called as corpus members. In the
    // Equals call the argument is known to be of the type itself (KNOWN ARGUMENT TYPES), which is
    // how its `match other with :? T as o` is decided.
    let userMember (ty: FSharpType) (name: string) (argCount: int) =
        let ent = ty.TypeDefinition
        let candidates =
            ent.MembersFunctionsAndValues
            |> Seq.filter (fun m ->
                (try m.CompiledName = name && m.IsOverrideOrExplicitInterfaceImplementation && m.IsInstanceMember with _ -> false)
                && (m.CurriedParameterGroups |> Seq.sumBy (fun g -> g |> Seq.filter (fun p -> not (isUnitType p.Type)) |> Seq.length)) = argCount)
            |> List.ofSeq
        match candidates with
        | [ m ] when env.TopFunctions.ContainsKey(topKey m) -> m, env.TopFunctions[topKey m]
        | [ _ ] -> failwithf "typed-lower: %s.%s has no body this lowering can see" (entityName ent) name
        | _ -> failwithf "typed-lower: %s defines its own equality, but no single %s override to call" (entityName ent) name
    let userCall (ty: FSharpType) (m: FSharpMemberOrFunctionOrValue) (ps: FSharpMemberOrFunctionOrValue list list, body: FSharpExpr) (values: HL.Expr list) (known: (int * FSharpType) list) =
        let typeArgs = if m.GenericParameters.Count = ty.GenericArguments.Count then List.ofSeq ty.GenericArguments else []
        let spec = specializationIdentKnown env body m typeArgs known
        let mutable remaining = values
        let args =
            ps |> List.collect id |> List.map (fun p ->
                if isUnitType p.FullType then unitLit
                else
                    let v = remaining.Head
                    remaining <- remaining.Tail
                    v)
        HL.PlainClosureCall(HL.Var spec, args)
    customEqualityCall <- fun ty a b ->
        let m, decl = userMember ty "Equals" 1
        let flat = fst decl |> List.collect id
        let otherIndex = flat |> List.findIndexBack (fun p -> not (isUnitType p.FullType))
        userCall ty m decl [ a; b ] [ (otherIndex, ty) ]
    customHashCall <- fun ty v ->
        let m, decl = userMember ty "GetHashCode" 0
        HL.Op(IAnd W64, [ userCall ty m decl [ v ] []; intLit 0x7FFFFFFFL ])

    // Collect every top-level binding by SYMBOL, and the module's initialisation in FILE order:
    // each value binding and each `do` (an InitAction) with the index of the file it is in.
    let tops = ResizeArray<FSharpMemberOrFunctionOrValue * FSharpMemberOrFunctionOrValue list list * FSharpExpr>()
    let initOrder = ResizeArray<int * ModuleInitItem>()
    let fileOfTop = Dictionary<TopKey, int>(HashIdentity.Structural)
    let isClassLocalLet (mfv: FSharpMemberOrFunctionOrValue) (ps: FSharpMemberOrFunctionOrValue list list) =
        mfv.IsCompilerGenerated
        && not mfv.IsConstructor
        && not mfv.IsTypeFunction
        && not mfv.IsPropertyGetterMethod
        && not mfv.IsPropertySetterMethod
        && not (ps |> List.collect id |> List.isEmpty)
        && (match mfv.DeclaringEntity with
            | Some ent -> ent.IsFSharp && ent.IsClass && not ent.IsFSharpRecord && not ent.IsFSharpUnion
            | None -> false)
        && (match mfv.CompiledName with
            | "Equals" | "GetHashCode" | "CompareTo" | "ToString" -> false
            | _ -> true)
    let collect (fileIndex: int) (d: FSharpImplementationFileDeclaration) =
        match d with
        | FSharpImplementationFileDeclaration.Entity _ -> ()
        | FSharpImplementationFileDeclaration.MemberOrFunctionOrValue(mfv, ps, body) ->
            if not mfv.IsCompilerGenerated then
                tops.Add(mfv, ps, body)
                fileOfTop[topKey mfv] <- fileIndex
                initOrder.Add(fileIndex, InitValue mfv)
            elif isClassLocalLet mfv ps then
                tops.Add(mfv, ps, body)
                fileOfTop[topKey mfv] <- fileIndex
        | FSharpImplementationFileDeclaration.InitAction e -> initOrder.Add(fileIndex, InitDo e)

    let declaredEntities = ResizeArray<FSharpEntity>()
    let rec collectEntities (d: FSharpImplementationFileDeclaration) =
        match d with
        | FSharpImplementationFileDeclaration.Entity(ent, children) ->
            if ent.IsFSharpRecord || ent.IsFSharpUnion || (ent.IsClass && ent.IsFSharp) then
                declaredEntities.Add ent
            for c in children do collectEntities c
        | _ -> ()

    results.AssemblyContents.ImplementationFiles
    |> Seq.iteri (fun fileIndex file ->
        for d in file.Declarations do collectEntities d
        TypedFrontend.iterLeafDeclarations (collect fileIndex) file.Declarations)

    let entry =
        tops
        |> Seq.filter (fun (mfv, _, _) -> mfv.CompiledName = entryName || mfv.DisplayName = entryName)
        |> Seq.tryHead

    let entryOpt =
        match entry with
        | None when emitFSharpMeta -> None
        | None -> failwithf "typed-lower: no top-level binding named '%s' in the typed corpus" entryName
        | Some(entryMfv, entryParams, entryBody) ->
            if entryParams |> List.collect id |> List.isEmpty then
                failwithf "typed-lower: entry '%s' is a value, not a function" entryName
            Some(entryMfv, entryParams, entryBody)

    // A VALUE has no parameters. It cannot be generic (the F# value restriction), so it is
    // Let-bound once, not specialized.
    //    // A module-level `let x = ..` with no parameters. A parameterless MEMBER (a static property)
    // is not one: it is re-evaluated at every use, so it stays a (nullary) function.
    let isValueBinding (mfv: FSharpMemberOrFunctionOrValue, ps: FSharpMemberOrFunctionOrValue list list, _) =
        (ps |> List.collect id |> List.isEmpty) && not mfv.IsMember
    let valueBindings, functionBindings = tops |> List.ofSeq |> List.partition isValueBinding
    for (mfv, ps, body) in functionBindings do
        env.TopFunctions[topKey mfv] <- (ps, body)

    // The dependency graph, at SYMBOL level. It is used for two things that do not care about
    // instantiations: which top-level VALUES are live, and where each binding has to be bound.
    let topSymbols = HashSet<TopKey>()
    for (mfv, _, _) in tops do topSymbols.Add(topKey mfv) |> ignore

    // Interface calls name an abstract symbol, not their concrete implementations.
    // Account for the latter's module globals and heap-entry roots as well.
    let implementations = Dictionary<string * string, ResizeArray<TopKey>>()
    let methods = Dictionary<string, ResizeArray<FSharpMemberOrFunctionOrValue>>()
    for (mfv, _, _) in functionBindings do
        if mfv.IsOverrideOrExplicitInterfaceImplementation then
            let owner = entityName mfv.DeclaringEntity.Value
            match methods.TryGetValue owner with
            | true, ms -> ms.Add mfv
            | _ -> methods.Add(owner, ResizeArray([ mfv ]))
            for s in mfv.ImplementedAbstractSignatures do
                if sourceInterface s.DeclaringType then
                    let key = entityName s.DeclaringType.TypeDefinition, s.Name
                    match implementations.TryGetValue key with
                    | true, keys -> keys.Add(topKey mfv)
                    | _ -> implementations.Add(key, ResizeArray([ topKey mfv ]))
    let referencedTops = referencedTops implementations

    let deps = Dictionary<TopKey, HashSet<TopKey>>()
    for (mfv, _, body) in tops do
        // A function that is lowered as a runtime builtin has no body as far as this
        // compilation is concerned, so nothing it mentions is kept alive by it.
        deps[topKey mfv] <-
            if (tryUnicodeUcdBuiltin mfv).IsSome || (tryIntrinsicBuiltin mfv).IsSome then HashSet<TopKey>()
            else referencedTops topSymbols body

    let live = HashSet<TopKey>()
    let visit key =
        let work = Stack<TopKey>()
        work.Push key
        while work.Count <> 0 do
            let next = work.Pop()
            if live.Add next then
                match deps.TryGetValue next with
                | true, ds -> for d in Seq.rev ds do work.Push d
                | _ -> ()
    match entryOpt with
    | Some(entryMfv, _, _) -> visit (topKey entryMfv)
    | None -> ()

    // FSM1 metadata export discovery: root every exported module function (and public instance
    // methods/properties of classes referenced by them) BEFORE file-trigger analysis so module
    // initialisers (e.g. Wisp.Reactive.state) are properly initialised by `<main>`.
    let objFSharpTypeOpt =
        if not emitFSharpMeta then None
        else
            results.ProjectContext.GetReferencedAssemblies()
            |> Seq.tryPick (fun a ->
                a.Contents.Entities
                |> Seq.tryFind (fun e -> (try e.FullName = "System.Object" with _ -> false))
                |> Option.map (fun e -> e.AsType()))
    let hasDinahExportAttr (mfv: FSharpMemberOrFunctionOrValue) =
        try mfv.Attributes |> Seq.exists (fun a ->
            let n = try a.AttributeType.CompiledName with _ -> ""
            n = "DinahExportAttribute" || n = "DinahExport")
        with _ -> false
    let hasSrtpOrInterfaceConstraint (mfv: FSharpMemberOrFunctionOrValue) =
        mfv.GenericParameters
        |> Seq.exists (fun gp ->
            gp.Constraints
            |> Seq.exists (fun c -> c.IsMemberConstraint || c.IsCoercesToConstraint || c.IsSupportsNullConstraint || c.IsReferenceTypeConstraint || c.IsNonNullableValueTypeConstraint))
    let metaFuncRoots = ResizeArray<FSharpMemberOrFunctionOrValue * FSharpMemberOrFunctionOrValue list list * FSharpExpr * FSharpType list * bool>()
    let metaFuncAdded = HashSet<TopKey>(HashIdentity.Structural)
    if emitFSharpMeta then
        let filterSet = Set.ofList fsharpMetaExports
        let matchesFilter (mfv: FSharpMemberOrFunctionOrValue) =
            if filterSet.IsEmpty then
                mfv.Accessibility.IsPublic
                && not mfv.IsInstanceMember
                && not mfv.IsConstructor
                && not mfv.IsExtensionMember
                && (mfv.CompiledName <> "main" || hasDinahExportAttr mfv)
                && (match mfv.DeclaringEntity with
                    | Some ent -> ent.IsFSharpModule || ent.IsNamespace
                    | None -> true)
            else
                not mfv.IsInstanceMember
                && not mfv.IsConstructor
                && (filterSet.Contains mfv.DisplayName
                    || filterSet.Contains mfv.CompiledName
                    || filterSet.Contains mfv.FullName)
        let tryInstArgs (mfv: FSharpMemberOrFunctionOrValue) (explicitRequest: bool) : FSharpType list option =
            if mfv.GenericParameters.Count = 0 then Some []
            elif hasSrtpOrInterfaceConstraint mfv then
                if explicitRequest then
                    failwithf "emit-fsharp-meta: '%s' has SRTP/interface/structural generic constraints and cannot be exported dynamically; export a concrete wrapper instead" mfv.FullName
                else None
            else
                match objFSharpTypeOpt with
                | Some objTy -> Some(List.replicate mfv.GenericParameters.Count objTy)
                | None ->
                    if explicitRequest then
                        failwithf "emit-fsharp-meta: unable to resolve System.Object for generic export '%s'" mfv.FullName
                    else None
        let referencedClasses = HashSet<string>(StringComparer.Ordinal)
        let rec scanTypeForClasses (visited: HashSet<string>) (ty: FSharpType) =
            let t = ty.StripAbbreviations()
            let tk = typeKey t
            if visited.Add tk then
                if t.IsFunctionType || t.IsTupleType || t.IsStructTupleType || t.IsAnonRecordType then
                    for ga in t.GenericArguments do scanTypeForClasses visited ga
                elif t.HasTypeDefinition then
                    let ent = t.TypeDefinition
                    for ga in t.GenericArguments do scanTypeForClasses visited ga
                    if ent.IsFSharp && ent.IsClass && not ent.IsFSharpRecord && not ent.IsFSharpUnion && not ent.IsInterface then
                        referencedClasses.Add (entityName ent) |> ignore
                    elif ent.IsFSharpRecord then
                        for f in ent.FSharpFields do
                            if not f.IsStatic then scanTypeForClasses visited (instantiatedFieldType t f.FieldType)
                    elif ent.IsFSharpUnion then
                        for c in ent.UnionCases do
                            for f in c.Fields do scanTypeForClasses visited (instantiatedFieldType t f.FieldType)
        let visitedTypes = HashSet<string>(StringComparer.Ordinal)
        for (mfv, ps, body) in functionBindings do
            let explicitReq = hasDinahExportAttr mfv || (not filterSet.IsEmpty && matchesFilter mfv)
            if (matchesFilter mfv || hasDinahExportAttr mfv)
               && (tryIntrinsicBuiltin mfv).IsNone
               && (tryUnicodeUcdBuiltin mfv).IsNone
               && not (tryGetNoAllocSysVName mfv).IsSome then
                match tryInstArgs mfv explicitReq with
                | Some tArgs ->
                    let k = topKey mfv
                    if metaFuncAdded.Add k then
                        metaFuncRoots.Add(mfv, ps, body, tArgs, false)
                        visit k
                        let instMap = List.zip (List.ofSeq mfv.GenericParameters) tArgs
                        let applyInst (t: FSharpType) = if instMap.IsEmpty then t else t.Instantiate instMap
                        for p in ps |> List.collect id do scanTypeForClasses visitedTypes (applyInst p.FullType)
                        scanTypeForClasses visitedTypes (applyInst body.Type)
                | None -> ()
        // Also export public instance methods & property getters/setters of referenced F# classes
        // (e.g. Wisp.Reactive.Signal<'T>.Value / Peek / Update, Wisp.Layout.Element.Layout / Paint).
        if referencedClasses.Count > 0 then
            let mutable prevCount = -1
            while prevCount <> referencedClasses.Count do
                prevCount <- referencedClasses.Count
                for (mfv, ps, body) in functionBindings do
                    if mfv.IsInstanceMember && not mfv.IsConstructor && mfv.Accessibility.IsPublic
                       && not mfv.IsOverrideOrExplicitInterfaceImplementation
                       && (match mfv.CompiledName with "Equals" | "GetHashCode" | "CompareTo" | "ToString" -> false | _ -> true) then
                        match mfv.DeclaringEntity with
                        | Some ent when referencedClasses.Contains (entityName ent) ->
                            match tryInstArgs mfv false with
                            | Some tArgs ->
                                let k = topKey mfv
                                if metaFuncAdded.Add k then
                                    metaFuncRoots.Add(mfv, ps, body, tArgs, true)
                                    visit k
                                    let instMap = List.zip (List.ofSeq mfv.GenericParameters) tArgs
                                    let applyInst (t: FSharpType) = if instMap.IsEmpty then t else t.Instantiate instMap
                                    for p in ps |> List.collect id do scanTypeForClasses visitedTypes (applyInst p.FullType)
                                    scanTypeForClasses visitedTypes (applyInst body.Type)
                            | None -> ()
                        | _ -> ()

    // Collect and root all `[<NoAllocSysV>]` functions so they are lowered, verified
    // heap-independent, and emitted with System V AMD64 entry stubs even if unused by entry.
    let sysVByKey = Dictionary<TopKey, string * Js.Asm.AotObject.SysVScalarKind list * Js.Asm.AotObject.SysVScalarKind>(HashIdentity.Structural)
    let sysVExportNames = HashSet<string>(StringComparer.Ordinal)
    let sysVRoots = ResizeArray<FSharpMemberOrFunctionOrValue * FSharpExpr>()
    for (mfv, ps, body) in functionBindings do
        match tryGetNoAllocSysVName mfv with
        | Some exportName ->
            if not (sysVExportNames.Add exportName) then
                failwithf "typed-lower: duplicate [<NoAllocSysV>] export name '%s'" exportName
            if mfv.GenericParameters.Count <> 0 then
                failwithf "typed-lower: [<NoAllocSysV>] function '%s' cannot be generic" mfv.DisplayName
            let flat = ps |> List.collect id
            if flat.Length > 6 then
                failwithf "typed-lower: [<NoAllocSysV>] function '%s' has %d parameters (max 6)" mfv.DisplayName flat.Length
            let paramKinds =
                flat |> List.mapi (fun idx p ->
                    classifySysVScalar (sprintf "'%s' param %d ('%s')" exportName idx p.DisplayName) false p.FullType)
            let retKind = classifySysVScalar (sprintf "'%s' return" exportName) true body.Type
            sysVByKey[topKey mfv] <- (exportName, paramKinds, retKind)
            sysVRoots.Add(mfv, body)
            visit (topKey mfv)
        | None -> ()

    // Root exports before file-trigger analysis: their dependencies may be the only
    // uses of a module's initialisers. Unlike NoAllocSysV, these can use the heap.
    let nativeRoots = ResizeArray<FSharpMemberOrFunctionOrValue * FSharpExpr * string * bool * string * string list * string>()
    if shared then
        let callbacks = env.NativeCallbacks.Value
        for (mfv, ps, body) in tops do
            match nativeAttribute mfv with
            | None -> ()
            | Some(name, abi) ->
                let key = topKey mfv
                if mfv.IsInstanceMember || mfv.IsConstructor || isValueBinding (mfv, ps, body) || mfv.IsPropertyGetterMethod || mfv.IsPropertySetterMethod then
                    failwithf "typed-lower: native entry '%s' must be a module function or static method" mfv.DisplayName
                if mfv.GenericParameters.Count <> 0 then
                    failwithf "typed-lower: native entry '%s' cannot be generic" mfv.DisplayName
                if sysVByKey.ContainsKey key || (tryIntrinsicBuiltin mfv).IsSome then
                    failwithf "typed-lower: native entry '%s' cannot also be NoAllocSysV or an intrinsic" mfv.DisplayName
                let label =
                    match name with
                    | Some label ->
                        if not (sysVExportNames.Add label) then failwithf "typed-lower: duplicate native export name '%s'" label
                        label
                    | None ->
                        let label = "__rbt_callback_" + string callbacks.Count
                        callbacks.Add(key, label)
                        label
                let kinds = ps |> List.collect id |> List.map (fun p -> nativeKind mfv.DisplayName p.FullType)
                if kinds.Length > 1 && List.contains "unit" kinds then
                    failwithf "typed-lower: native entry '%s' may use unit only as its sole parameter" mfv.DisplayName
                nativeRoots.Add(mfv, body, label, name.IsSome, abi, kinds, nativeKind mfv.DisplayName body.Type)
                visit key

    // MODULE INITIALISATION (FILE TRIGGERS). The corpus is a library, and .NET initialises a
    // library file as a whole - every value binding and every `do` of the file, in source order -
    // the first time one of the file's values is read. Calling one of its functions does not.
    // So a file whose values the entry reaches is TRIGGERED: its `do` bindings run, and so does
    // every value initialiser of it that can have an effect, whether or not anything reads the
    // value (a `do` that fills a mutable function slot, as Paint.fs does for SVG rendering, is
    // the case that matters). What they reach is live in turn and may trigger further files, so
    // this runs to a fixed point. A value initialiser that cannot have an effect (constants,
    // lambdas, constructors of such) is still left out when nothing reads it.
    let isStoredValue (mfv: FSharpMemberOrFunctionOrValue, _, body: FSharpExpr) =
        not (not mfv.IsMutable
             && (match stripWrappers body with
                 | Const(value, ty) -> not (isNull value) && isRawIntegerShape (shapeOfFSharpType ty)
                 | _ -> false))
    let valueByKey = Dictionary<TopKey, _>(HashIdentity.Structural)
    for (mfv, _, _) as b in valueBindings do valueByKey[topKey mfv] <- b
    let liveFromEntry = HashSet<TopKey>(live, HashIdentity.Structural)
    let triggered = HashSet<int>()
    let mutable changed = true
    while changed do
        changed <- false
        let newlyTriggered =
            valueBindings
            |> List.choose (fun ((mfv, _, _) as b) ->
                let key = topKey mfv
                if live.Contains key && isStoredValue b then
                    match fileOfTop.TryGetValue key with
                    | true, f when not (triggered.Contains f) -> Some f
                    | _ -> None
                else None)
            |> List.distinct
        for f in newlyTriggered do
            triggered.Add f |> ignore
            changed <- true
            for (fileIndex, item) in initOrder do
                if fileIndex = f then
                    match item with
                    | InitDo e -> for d in referencedTops topSymbols e do visit d
                    | InitValue mfv ->
                        match valueByKey.TryGetValue(topKey mfv) with
                        | true, (_, _, body) when not (initialiserIsPure body) -> visit (topKey mfv)
                        | _ -> ()
    if Environment.GetEnvironmentVariable "JS_FSHARP_TYPED_INIT_REPORT" = "1" then
        let files = results.AssemblyContents.ImplementationFiles |> Seq.map (fun f -> f.FileName) |> Array.ofSeq
        let where (r: FSharp.Compiler.Text.range) = sprintf "%s:%d" (System.IO.Path.GetFileName r.FileName) r.StartLine
        for (fileIndex, item) in initOrder do
            let state = if triggered.Contains fileIndex then "triggered" else "not-triggered"
            match item with
            | InitDo e -> eprintfn "[typed-init] do %s file=%s %s" (where e.Range) (System.IO.Path.GetFileName files[fileIndex]) state
            | InitValue mfv ->
                match valueByKey.TryGetValue(topKey mfv) with
                | true, (_, _, body) ->
                    eprintfn "[typed-init] value %s %s file=%s %s live=%b read-from-entry=%b pure=%b mutable=%b"
                        mfv.FullName (where mfv.DeclarationLocation) (System.IO.Path.GetFileName files[fileIndex]) state
                        (live.Contains(topKey mfv)) (liveFromEntry.Contains(topKey mfv)) (initialiserIsPure body) mfv.IsMutable
                | _ -> ()

    // `tops` is in FILE order (ImplementationFiles and their declarations both are), and file
    // order is the order F# initialises module-level values in.
    let liveValues = valueBindings |> List.filter (fun (mfv, _, _) -> live.Contains(topKey mfv))

    // MODULE-LEVEL VALUES. Every live value has a slot in ONE record, the module record, which is
    // built empty before anything else; the corpus functions - all of them one LetRec group - read
    // a value from its slot; and the values are initialised by statements that run after the
    // functions are bound, in FILE order, which is the order F# initialises a module in (`tops`
    // is in file order: ImplementationFiles and their declarations both are).
    //
    //     let module_values = record of N empty slots
    //     let rec <every corpus function, every generated function>
    //     module_values.[0] <- <initialiser 0>      // may call any function
    //     module_values.[1] <- <initialiser 1>      // may read value 0
    //     ...
    //     <entry call>
    //
    // This replaces alternating function / value LAYERS (a function's layer was the highest
    // layer of any value it read). Layers put functions in nested LetRec groups, and a closure
    // inside a function of an inner group that referred to a function of an outer group could
    // not be closure-converted ("..._closbox used but not defined"): the four shaper rows. With
    // one group there is no inner and outer; a function captures one variable, the record,
    // whatever it reads; and a mutable module-level value is a slot write, not a boxed variable.
    //
    // An immutable value whose initialiser is an integer literal is not stored at all: every read
    // is the literal. (Code with only such values - a display-list `render` - then needs no module
    // record, and therefore no allocation and no runtime: the artifact path runs it bare.)
    let isLiteralConstant (mfv: FSharpMemberOrFunctionOrValue, _, body: FSharpExpr) =
        not mfv.IsMutable
        && (match stripWrappers body with
            | Const(value, ty) -> not (isNull value) && isRawIntegerShape (shapeOfFSharpType ty)
            | _ -> false)
    let constantValues, liveValues = liveValues |> List.partition isLiteralConstant
    // A library without a heap has no module record and never runs initialisers. Report every one with
    // an effect, even in a file nothing triggers, instead of leaving it out.
    if stateless then
        let at (r: FSharp.Compiler.Text.range) = sprintf "%s:%d" (System.IO.Path.GetFileName r.FileName) r.StartLine
        let stored = HashSet<TopKey>(liveValues |> Seq.map (fun (mfv, _, _) -> topKey mfv), HashIdentity.Structural)
        let errors =
            initOrder
            |> Seq.choose (fun (_, item) ->
                match item with
                | InitDo e when initialiserIsPure e -> None
                | InitDo e -> Some(sprintf "  module initialiser 'do' at %s" (at e.Range))
                | InitValue mfv ->
                    match valueByKey.TryGetValue(topKey mfv) with
                    | true, (_, _, body) when stored.Contains(topKey mfv) || not (initialiserIsPure body) ->
                        Some(sprintf "  module value '%s' at %s" mfv.DisplayName (at mfv.DeclarationLocation))
                    | _ -> None)
            |> List.ofSeq
        if not errors.IsEmpty then
            failwithf "typed-lower: --no-heap: module state and initialisers need a heap; use a function, or [<Literal>] for a constant:\n%s"
                (String.concat "\n" errors)
    // The slot-to-body map is reset at the entry boundary, including after a failed lowering.
    constantValues
    |> List.iteri (fun i (mfv, _, body) ->
        env.TopValues[topKey mfv] <- -1 - i
        topConstantBodies[-1 - i] <- body)
    // STATIC SCALAR GLOBALS: integer scalars go to the static area instead of the record.
    let staticValues, liveValues =
        if staticScalarGlobals then
            liveValues |> List.partition (fun (mfv, _, _) -> isRawIntegerShape (shapeOfFSharpType mfv.FullType))
        else [], liveValues
    let staticInitial (body: FSharpExpr) =
        match stripWrappers body with
        | Const(value, ty) when not (isNull value) && isRawIntegerShape (shapeOfFSharpType ty) ->
            (match value with
             | :? int64 as x -> Some x | :? int32 as x -> Some(int64 x) | :? int16 as x -> Some(int64 x)
             | :? sbyte as x -> Some(int64 x) | :? byte as x -> Some(int64 x) | :? uint16 as x -> Some(int64 x)
             | :? uint32 as x -> Some(int64 x) | :? uint64 as x -> Some(int64 x) | :? bool as x -> Some(if x then 1L else 0L)
             | :? char as x -> Some(int64 x) | :? nativeint as x -> Some(int64 x) | _ -> None)
        | _ -> None
    lastStatics <-
        { Slots =
            staticValues
            |> List.mapi (fun i (mfv, _, body) ->
                env.TopValues[topKey mfv] <- staticSlotBase + i
                { Name = mfv.FullName; Offset = 8 * i; Initial = defaultArg (staticInitial body) 0L }) }
    let staticWithLiteral =
        HashSet<TopKey>(staticValues |> Seq.filter (fun (_, _, body) -> (staticInitial body).IsSome) |> Seq.map (fun (mfv, _, _) -> topKey mfv), HashIdentity.Structural)
    liveValues |> List.iteri (fun i (mfv, _, _) -> env.TopValues[topKey mfv] <- i)

    // NOALLOC ARGUMENTS (see `noAllocArgAttributeNames`).
    do
        let attrNamed (names: Set<string>) (attrs: seq<FSharpAttribute>) =
            attrs |> Seq.exists (fun a -> names.Contains(try a.AttributeType.CompiledName with _ -> ""))
        let isFnType (t: FSharpType) = try t.StripAbbreviations().IsFunctionType with _ -> false
        let paramsOf (ps: FSharpMemberOrFunctionOrValue list list) = ps |> List.collect id
        let argParams = Dictionary<TopKey, HashSet<int>>(HashIdentity.Structural)
        let mark (k: TopKey) (i: int) =
            if not (argParams.ContainsKey k) then argParams[k] <- HashSet<int>()
            argParams[k].Add i
        for (mfv, ps, _) in functionBindings do
            let groups = try mfv.CurriedParameterGroups |> Seq.collect id |> Array.ofSeq with _ -> [||]
            paramsOf ps |> List.iteri (fun i p ->
                if isFnType p.FullType && i < groups.Length && attrNamed noAllocArgAttributeNames groups[i].Attributes then
                    mark (topKey mfv) i |> ignore)
        if argParams.Count <> 0 then
            let argCalls (body: FSharpExpr) =
                let found = ResizeArray<FSharpMemberOrFunctionOrValue * int * FSharpExpr>()
                tryPickExpr id (fun e ->
                    match e with
                    | Call(_, m, _, _, args) ->
                        match argParams.TryGetValue(topKey m) with
                        | true, idx -> args |> List.iteri (fun i a -> if idx.Contains i then found.Add(m, i, a))
                        | _ -> ()
                        None
                    | _ -> None) body |> ignore
                found
            // pass-through: a function handing its own parameter on to a NoAllocArg parameter
            let mutable grew = true
            while grew do
                grew <- false
                for (mfv, ps, body) in functionBindings do
                    let pars = paramsOf ps
                    for (_, _, a) in argCalls body do
                        match stripWrappers a with
                        | Value v ->
                            match pars |> List.tryFindIndex (fun p -> p = v) with
                            | Some i -> if mark (topKey mfv) i then grew <- true
                            | None -> ()
                        | _ -> ()
            let errors = ResizeArray<string>()
            let check (owner: string) (ownerParams: FSharpMemberOrFunctionOrValue list) (body: FSharpExpr) =
                for (callee, i, a) in argCalls body do
                    match stripWrappers a with
                    | Value v when ownerParams |> List.contains v -> ()
                    | Lambda _ as l -> noAllocLambdas.Add(noAllocRangeKey l.Range) |> ignore
                    | Value v when isNoAllocMember v -> ()
                    | _ ->
                        let r = a.Range
                        errors.Add(
                            sprintf "  %s(%d): argument %d of %s (in %s) is a [<NoAllocArg>] parameter: pass a lambda or a [<NoAlloc>] function"
                                (IO.Path.GetFileName r.FileName) r.StartLine (i + 1) callee.DisplayName owner)
            for (mfv, ps, body) in tops do check mfv.DisplayName (paramsOf ps) body
            for (_, item) in initOrder do
                match item with
                | InitDo e -> check "a module do" [] e
                | _ -> ()
            if errors.Count <> 0 then
                failwithf "typed-lower: %d [<NoAllocArg>] violation(s):\n%s" errors.Count (String.concat "\n" errors)

    // HEAP-ENTRY ROOTS (see `heapEntryCheck`).
    if heapEntryCheck <> "off" then
        let attrNamed (names: Set<string>) (attrs: seq<FSharpAttribute>) =
            attrs |> Seq.exists (fun a -> names.Contains(try a.AttributeType.CompiledName with _ -> ""))
        let isFnType (t: FSharpType) = try t.StripAbbreviations().IsFunctionType with _ -> false
        let paramsOf (mfv: FSharpMemberOrFunctionOrValue, ps: FSharpMemberOrFunctionOrValue list list, _) = ps |> List.collect id
        // heap-entry parameter indices (flattened curried parameters) per function
        let entryParams = Dictionary<TopKey, HashSet<int>>(HashIdentity.Structural)
        let mark (k: TopKey) (i: int) =
            if not (entryParams.ContainsKey k) then entryParams[k] <- HashSet<int>()
            entryParams[k].Add i
        for ((mfv, _, _) as b) in functionBindings do
            let named = heapEntryFunctions.Contains mfv.DisplayName || heapEntryFunctions.Contains mfv.CompiledName
            let groups = try mfv.CurriedParameterGroups |> Seq.collect id |> Array.ofSeq with _ -> [||]
            paramsOf b |> List.iteri (fun i p ->
                let attributed = i < groups.Length && attrNamed heapEntryAttributeNames groups[i].Attributes
                if isFnType p.FullType && (named || attributed) then mark (topKey mfv) i |> ignore)
        // the calls in `body` that pass something to a heap-entry parameter
        let entryCalls (body: FSharpExpr) =
            let found = ResizeArray<FSharpMemberOrFunctionOrValue * int * FSharpExpr>()
            tryPickExpr id (fun e ->
                match e with
                | Call(_, m, _, _, args) ->
                    match entryParams.TryGetValue(topKey m) with
                    | true, idx -> args |> List.iteri (fun i a -> if idx.Contains i then found.Add(m, i, a))
                    | _ -> ()
                    None
                | _ -> None) body |> ignore
            found
        // pass-through: a function handing its own parameter to a heap-entry parameter
        let mutable grew = true
        while grew do
            grew <- false
            for ((mfv, _, body) as b) in functionBindings do
                let ps = paramsOf b
                for (_, _, a) in entryCalls body do
                    match stripWrappers a with
                    | Value v ->
                        match ps |> List.tryFindIndex (fun p -> p = v) with
                        | Some i -> if mark (topKey mfv) i then grew <- true
                        | None -> ()
                    | _ -> ()
        let isParam (owner: FSharpMemberOrFunctionOrValue list) (a: FSharpExpr) =
            match stripWrappers a with
            | Value v -> owner |> List.contains v
            | _ -> false
        // what a root runs: the tops its expression names, closed over function bodies and
        // values that may carry closures (functions, tuples, records, unions, classes, interfaces)
        let rec typeContainsFn (visiting: HashSet<string>) (t: FSharpType) : bool =
            let t = try t.StripAbbreviations() with _ -> t
            if isFnType t then true
            elif t.IsTupleType || t.IsAnonRecordType then
                t.GenericArguments |> Seq.exists (typeContainsFn visiting)
            elif t.HasTypeDefinition then
                let ent = t.TypeDefinition
                let name = try ent.FullName with _ -> ""
                if visiting.Contains name then false
                elif t.GenericArguments |> Seq.exists (typeContainsFn visiting) then true
                elif ent.IsInterface then true
                elif ent.IsFSharpRecord then
                    visiting.Add name |> ignore
                    ent.FSharpFields |> Seq.exists (fun f -> typeContainsFn visiting f.FieldType)
                elif ent.IsFSharpUnion then
                    visiting.Add name |> ignore
                    ent.UnionCases |> Seq.exists (fun uc -> uc.Fields |> Seq.exists (fun f -> typeContainsFn visiting f.FieldType))
                elif ent.IsClass && ent.IsFSharp then
                    visiting.Add name |> ignore
                    ent.FSharpFields |> Seq.exists (fun f -> typeContainsFn visiting f.FieldType)
                else false
            else false
        let reachFrom (start: seq<TopKey>) =
            let seen = HashSet<TopKey>(HashIdentity.Structural)
            let work = Stack<TopKey>(start)
            while work.Count <> 0 do
                let k = work.Pop()
                if seen.Add k then
                    let follow =
                        env.TopFunctions.ContainsKey k
                        || (match valueByKey.TryGetValue k with
                            | true, (v, _, _) -> typeContainsFn (HashSet<string>()) v.FullType
                            | _ -> false)
                    if follow then
                        match deps.TryGetValue k with
                        | true, ds -> for d in ds do work.Push d
                        | _ -> ()
            seen
        let isMutableHeapValue (mfv: FSharpMemberOrFunctionOrValue) =
            let t = mfv.FullType.StripAbbreviations()
            let shape = shapeOfFSharpType mfv.FullType
            if isRawScalarShape shape || isFnType t && not mfv.IsMutable then false
            elif mfv.IsMutable then true
            elif t.HasTypeDefinition then
                let e = t.TypeDefinition
                e.IsArrayType
                || (e.IsFSharpRecord && (e.FSharpFields |> Seq.exists (fun f -> f.IsMutable)))
                || (try e.FullName.StartsWith "System.Collections.Generic." with _ -> false)
            else false
        let roots = ResizeArray<HeapEntryRoot>()
        let fileNames = results.AssemblyContents.ImplementationFiles |> Seq.map (fun f -> f.FileName) |> Array.ofSeq
        // The local bindings of a body (`let f () = ...`, `let rec`), so a root that names a local
        // closure reaches what the closure's definition reaches.
        let localBindings (body: FSharpExpr) =
            let binds = Dictionary<FSharpMemberOrFunctionOrValue, FSharpExpr>(HashIdentity.Structural)
            tryPickExpr id (fun e ->
                match e with
                | Let((v, bind, _), _) -> binds[v] <- bind; None
                | LetRec(bs, _) -> (for (v, bind, _) in bs do binds[v] <- bind); None
                | _ -> None) body |> ignore
            binds
        // The tops an expression names, through the local bindings it names, transitively.
        let rootTops (binds: Dictionary<FSharpMemberOrFunctionOrValue, FSharpExpr>) (a: FSharpExpr) =
            let tops = HashSet<TopKey>(HashIdentity.Structural)
            let seenLocals = HashSet<FSharpMemberOrFunctionOrValue>(HashIdentity.Structural)
            let work = Stack<FSharpExpr>([ a ])
            while work.Count <> 0 do
                let e = work.Pop()
                for k in referencedTops topSymbols e do tops.Add k |> ignore
                tryPickExpr id (fun n ->
                    match n with
                    | Value v | ValueSet(v, _) ->
                        match binds.TryGetValue v with
                        | true, bind when seenLocals.Add v -> work.Push bind
                        | _ -> ()
                        None
                    | _ -> None) e |> ignore
            tops
        let scan (ownerName: string) (ownerParams: FSharpMemberOrFunctionOrValue list) (body: FSharpExpr) =
            let binds = lazy (localBindings body)
            for (callee, argIndex, a) in entryCalls body do
                if not (isParam ownerParams a) then
                    let reach = reachFrom (rootTops binds.Value a)
                    let r = a.Range
                    let site = sprintf "%s:%d (%s, argument of %s)" (IO.Path.GetFileName r.FileName) r.StartLine ownerName callee.DisplayName
                    let reachedValues = reach |> Seq.filter valueByKey.ContainsKey |> Seq.map (fun k -> valueByKey[k]) |> List.ofSeq
                    let violations =
                        reachedValues
                        |> List.filter (fun (v, _, _) ->
                            isMutableHeapValue v && not (attrNamed perProcAttributeNames v.Attributes) && not (attrNamed immutableAttributeNames v.Attributes))
                        |> List.map (fun (v, _, _) ->
                            let d = v.DeclarationLocation
                            sprintf "%s (%s:%d)" v.FullName (IO.Path.GetFileName d.FileName) d.StartLine)
                    let slots =
                        reachedValues
                        |> List.choose (fun (v, _, _) ->
                            match env.TopValues.TryGetValue(topKey v) with
                            | true, slot when slot >= 0 && not (isStaticSlot slot) -> Some slot
                            | _ -> None)
                        |> List.sort
                    rootSiteIndex[siteKey callee argIndex a] <- roots.Count
                    roots.Add { Site = site; Owner = ownerName; Slots = slots; Violations = violations }
        for ((mfv, _, body) as b) in tops do scan mfv.DisplayName (paramsOf b) body
        for (fileIndex, item) in initOrder do
            match item with
            | InitDo e -> scan (sprintf "do in %s" (IO.Path.GetFileName fileNames[fileIndex])) [] e
            | _ -> ()
        lastRoots <- List.ofSeq roots
        for KeyValue(k, idx) in entryParams do heapEntryHidden[k] <- List.sort (List.ofSeq idx)
        // A heap-entry API takes hidden arguments, so it can only be called, never passed as a value.
        for (mfv, _, body) in tops do
            tryPickExpr id (fun e ->
                match e with
                | Value v when entryParams.ContainsKey(topKey v) ->
                    failwithf "typed-lower: %s(%d): heap-entry function %s is used as a value; only direct calls can pass its hidden slot-set argument"
                        e.Range.FileName e.Range.StartLine v.DisplayName
                | _ -> None) body |> ignore
        if heapEntryCheck = "error" then
            let bad = roots |> Seq.filter (fun r -> not r.Violations.IsEmpty) |> List.ofSeq
            if not bad.IsEmpty then
                let lines =
                    bad |> List.collect (fun r ->
                        r.Violations |> List.map (fun v ->
                            sprintf "  heap-entry root %s reaches mutable module value %s: mark it [<PerProc>] or [<Immutable>], or keep it in raw memory" r.Site v))
                failwithf "typed-lower: %d heap-entry root violation(s):\n%s" lines.Length (String.concat "\n" (List.truncate 50 lines))

    // The values are lowered under the empty instantiation (they are monomorphic by
    // construction). Lowering them may reach generic functions, which queues specializations.
    // Lower one body. If the pass finds a mutable local captured by a closure value, the local
    // has to be a ref cell from its `let` onwards, so the whole body is lowered again with it
    // marked (`Env.Cells` only grows, so this terminates). Re-lowering is what every generic
    // function already goes through, once per instantiation.
    let rec lowerWithCells (body: FSharpExpr) =
        env.CellRequests.Clear()
        let lowered = lower env body |> Lowering.run
        if env.CellRequests.Count = 0 then lowered
        else
            for v in List.ofSeq env.CellRequests do
                env.Cells.Add v |> ignore
            lowerWithCells body

    env.TypeInst <- []
    // The initialisation statements in FILE order: a stored value's slot write, or a `do` of a
    // triggered file, which runs for its effect (it may write any slot, read any earlier value
    // and call any function).
    let storedValues = HashSet<TopKey>(liveValues |> Seq.map (fun (mfv, _, _) -> topKey mfv), HashIdentity.Structural)
    let initStatements =
        initOrder
        |> Seq.choose (fun (fileIndex, item) ->
            match item with
            // A static scalar with a literal initialiser starts with it in the area; any other
            // static scalar is written by its initialiser, in file order.
            | InitValue mfv when env.TopValues.ContainsKey(topKey mfv) && isStaticSlot env.TopValues[topKey mfv] ->
                if staticWithLiteral.Contains(topKey mfv) then None
                else
                    let (_, _, body) = valueByKey[topKey mfv]
                    Some(HL.Seq(HL.Store(W64, staticAddress env.TopValues[topKey mfv], lowerWithCells body), unitLit))
            | InitValue mfv when storedValues.Contains(topKey mfv) ->
                let (_, _, body) = valueByKey[topKey mfv]
                let shape = shapeOfIn env mfv.FullType
                let lowered = lowerWithCells body
                // The variable is captured by every function that reads the value (see CAPTURES).
                let stored = if isRawScalarShape shape then scalarCellNew shape lowered else lowered
                Some(moduleSlotSet env env.TopValues[topKey mfv] stored)
            | InitDo e when triggered.Contains fileIndex -> Some(HL.Seq(lowerWithCells e, unitLit))
            | _ -> None)
        |> List.ofSeq

    // Seed the worklist with the entry, then drain it. DCE is now a CONSEQUENCE of the worklist:
    // a function that is never called at any instantiation is never lowered.
    let entryIdentOpt =
        match entryOpt with
        | Some(entryMfv, _, entryBody) -> Some(specializationIdent env entryBody entryMfv [])
        | None -> None
    let metaSpecEntries = ResizeArray<FSharpMemberOrFunctionOrValue * FSharpMemberOrFunctionOrValue list list * FSharpExpr * FSharpType list * bool * Ident.Ident>()
    for (mfv, ps, body, tArgs, isInstMethod) in metaFuncRoots do
        let id = specializationIdent env body mfv tArgs
        exportInternalNames.Add id.Name |> ignore
        metaSpecEntries.Add(mfv, ps, body, tArgs, isInstMethod, id)
    for (mfv, body) in sysVRoots do
        let id = specializationIdent env body mfv []
        let exportName, paramKinds, retKind = sysVByKey[topKey mfv]
        noAllocNames.Add id.Name |> ignore
        exportInternalNames.Add id.Name |> ignore
        noAllocSysVSpecs.Add
            { InternalLabel = id.Name
              ExportName = exportName
              ParamKinds = paramKinds
              RetKind = retKind }

    for (mfv, body, label, isPublic, abi, kinds, result) in nativeRoots do
        let id = specializationIdent env body mfv []
        exportInternalNames.Add id.Name |> ignore
        nativeSpecs.Add
            { InternalLabel = id.Name
              ExportName = label
              Public = isPublic
              Abi = abi
              ParamKinds = kinds
              RetKind = result }

    let loweredFns = ResizeArray<Specialization * (Ident.Ident * HL.Params * 'a option * HL.Expr)>()
    while env.Pending.Count > 0 do
        let spec = env.Pending.Dequeue()
        if Environment.GetEnvironmentVariable "JS_FSHARP_TYPED_TRACE_SPECS" = "1" then
            eprintfn "[typed-lower-spec] %s" (Ident.toLabel spec.Ident)
        env.TypeInst <- spec.Inst
        env.CurrentFunction <- Some spec.Ident
        // Curried groups are flattened; the `unit` parameter is kept (call sites are lined up
        // with the declaration by `corpusCallArgs`).
        let flatParams = spec.Params |> List.collect id
        let paramIds = flatParams |> List.map (bindSourceValue env)
        // A constructor body runs against the object `lowerNewObject` allocated, which it
        // receives as an extra leading parameter and sees as FCS's `ThisValue`.
        let paramIds =
            if spec.Mfv.IsConstructor then
                let thisId = freshOfShape "this" (ClassValue("", []))
                env.This <- Some thisId
                thisId :: paramIds
            else
                env.This <-
                    match flatParams, paramIds with
                    | p :: _, id :: _ when p.IsConstructorThisValue -> Some id
                    | _ -> None
                paramIds
        // HIDDEN SLOT-SET ARGUMENTS: one extra parameter per heap-entry parameter, last.
        let paramIds =
            match heapEntryHidden.TryGetValue(topKey spec.Mfv) with
            | true, idx ->
                let flat = spec.Params |> List.collect id
                paramIds @ (idx |> List.map (fun i ->
                    let h = freshIdent "heap_entry_slots" |> Ident.withKind ValueKind.Int
                    hiddenOfParam[flat[i]] <- h
                    h))
            | _ -> paramIds
        env.KnownTypes.Clear()
        for (i, t) in spec.KnownParams do env.KnownTypes[flatParams[i]] <- t
        noAllocActive <- isNoAllocMember spec.Mfv || sysVByKey.ContainsKey(topKey spec.Mfv)
        noPreemptActive <- isNoPreemptMember spec.Mfv
        if noAllocActive then noAllocNames.Add spec.Ident.Name |> ignore
        if noPreemptActive then noPreemptNames.Add spec.Ident.Name |> ignore
        if isSpinLockAcquireMember spec.Mfv then spinLockAcquireNames.Add spec.Ident.Name |> ignore
        if isSpinLockReleaseMember spec.Mfv then spinLockReleaseNames.Add spec.Ident.Name |> ignore
        if isSpinLockForbidMember spec.Mfv then spinLockForbidNames.Add spec.Ident.Name |> ignore
        let body =
            try lowerWithCells spec.Body
            finally
                noAllocActive <- false
                noPreemptActive <- false
        env.This <- None
        env.KnownTypes.Clear()
        loweredFns.Add(spec, (returning (shapeOfIn env spec.Body.Type) spec.Ident, HL.Params.plain paramIds, None, body))
        if env.Pending.Count = 0 then
            env.TypeInst <- []
            expandInterfaceCalls env methods
    for slot in env.InterfaceCalls.Values do structural.Defs.Add(interfaceDispatch slot)
    env.TypeInst <- []

    if gaps.Count > 0 then
        let distinct = gaps |> Seq.distinct |> List.ofSeq
        eprintfn "[typed-gaps] %d unsupported construct(s) reachable from '%s':" distinct.Length entryName
        for g in distinct do
            eprintfn "[typed-gaps]   %s" g
        failwithf "typed-lower: %d unsupported construct(s) (JS_FSHARP_TYPED_COLLECT_GAPS=1)" distinct.Length

    // Build FSM1 binary metadata from exact FCS types + TypedLower record/union layouts.
    if emitFSharpMeta then
        let moduleStrs = ResizeArray<string>()
        let strMap = Dictionary<string, uint16>(StringComparer.Ordinal)
        let internStr (s: string) : uint16 =
            match strMap.TryGetValue s with
            | true, idx -> idx
            | _ ->
                let idx = uint16 moduleStrs.Count
                moduleStrs.Add s
                strMap[s] <- idx
                idx
        let typeDescs = ResizeArray<Js.FSharpBackend.MetaEmit.TypeDesc>()
        let typeMap = Dictionary<string, uint16>(StringComparer.Ordinal)
        let addPrimType (key: string) (td: Js.FSharpBackend.MetaEmit.TypeDesc) : uint16 =
            match typeMap.TryGetValue key with
            | true, idx -> idx
            | _ ->
                let idx = uint16 typeDescs.Count
                typeDescs.Add td
                typeMap[key] <- idx
                idx
        let shortEntityName (ent: FSharpEntity) =
            let n = ent.DisplayName
            if String.IsNullOrEmpty n then ent.CompiledName else n
        let rec emitTypeDesc (rawTy: FSharpType) : uint16 =
            let ty = rawTy.StripAbbreviations()
            if ty.IsGenericParameter then
                addPrimType "$dynval" Js.FSharpBackend.MetaEmit.TypeDesc.DynVal
            elif ty.IsFunctionType then
                let mutable domains = []
                let mutable cur = ty
                while cur.IsFunctionType do
                    let parts = cur.GenericArguments
                    domains <- parts[0] :: domains
                    cur <- parts[1].StripAbbreviations()
                let paramTys = List.rev domains
                let retTy = cur
                let key = "fn:" + typeKey ty
                match typeMap.TryGetValue key with
                | true, idx -> idx
                | _ ->
                    let pIds = paramTys |> List.map emitTypeDesc |> Array.ofList
                    let rId = emitTypeDesc retTy
                    let retIsFloat = (typeDescs.[int rId] = Js.FSharpBackend.MetaEmit.TypeDesc.Float64)
                    let cFlags = if retIsFloat then Js.FSharpBackend.MetaEmit.CallFlagRetIsFloat else 0us
                    let idx = uint16 typeDescs.Count
                    typeDescs.Add(Js.FSharpBackend.MetaEmit.TypeDesc.Closure(pIds, rId, cFlags))
                    typeMap[key] <- idx
                    idx
            elif not ty.HasTypeDefinition then
                addPrimType "$dynval" Js.FSharpBackend.MetaEmit.TypeDesc.DynVal
            else
                let ent = ty.TypeDefinition
                let fullName =
                    let raw = try ent.FullName with _ -> ent.CompiledName
                    measureAnnotatedPrimitive raw |> Option.defaultValue raw
                match fullName with
                | "System.Void" | "Microsoft.FSharp.Core.Unit" ->
                    addPrimType "$unit" Js.FSharpBackend.MetaEmit.TypeDesc.Unit
                | "System.Boolean" ->
                    addPrimType "$bool" Js.FSharpBackend.MetaEmit.TypeDesc.Bool
                | "System.SByte" | "System.Int16" | "System.Int32" | "System.Char" ->
                    addPrimType "$i32" Js.FSharpBackend.MetaEmit.TypeDesc.Int32
                | "System.Byte" | "System.UInt16" | "System.UInt32" ->
                    addPrimType "$u32" Js.FSharpBackend.MetaEmit.TypeDesc.UInt32
                | "System.Int64" | "System.IntPtr" ->
                    addPrimType "$i64" Js.FSharpBackend.MetaEmit.TypeDesc.Int64
                | "System.UInt64" | "System.UIntPtr" ->
                    addPrimType "$u64" Js.FSharpBackend.MetaEmit.TypeDesc.UInt64
                | "System.Double" | "System.Single" ->
                    addPrimType "$f64" Js.FSharpBackend.MetaEmit.TypeDesc.Float64
                | "System.String" ->
                    addPrimType "$str" Js.FSharpBackend.MetaEmit.TypeDesc.String
                | "System.Object" ->
                    addPrimType "$dynval" Js.FSharpBackend.MetaEmit.TypeDesc.DynVal
                | _ when ent.IsEnum ->
                    addPrimType "$i32" Js.FSharpBackend.MetaEmit.TypeDesc.Int32
                | _ when ent.IsArrayType && ent.ArrayRank = 1 ->
                    let elemTy = ty.GenericArguments[0].StripAbbreviations()
                    let elemName = if elemTy.HasTypeDefinition then (try elemTy.TypeDefinition.FullName with _ -> "") else ""
                    if elemName = "System.Byte" then
                        addPrimType "$bytes" Js.FSharpBackend.MetaEmit.TypeDesc.Bytes
                    else
                        let key = "arr:" + typeKey ty
                        match typeMap.TryGetValue key with
                        | true, idx -> idx
                        | _ ->
                            let elemId = emitTypeDesc elemTy
                            let elemShape = shapeOfFSharpType elemTy
                            let isRef = if aggregateSlotIsGcRoot elemShape then 1uy else 0uy
                            let idx = uint16 typeDescs.Count
                            typeDescs.Add(Js.FSharpBackend.MetaEmit.TypeDesc.Array(elemId, 4us, isRef))
                            typeMap[key] <- idx
                            idx
                | OptionEntity | ValueOptionEntity ->
                    let key = "opt:" + typeKey ty
                    match typeMap.TryGetValue key with
                    | true, idx -> idx
                    | _ ->
                        let innerTy = ty.GenericArguments[0]
                        let innerId = emitTypeDesc innerTy
                        let idx = uint16 typeDescs.Count
                        typeDescs.Add(Js.FSharpBackend.MetaEmit.TypeDesc.Option innerId)
                        typeMap[key] <- idx
                        idx
                | ResultEntity ->
                    let key = "res:" + typeKey ty
                    match typeMap.TryGetValue key with
                    | true, idx -> idx
                    | _ ->
                        let idx = uint16 typeDescs.Count
                        typeDescs.Add Js.FSharpBackend.MetaEmit.TypeDesc.DynVal
                        typeMap[key] <- idx
                        let okTy = ty.GenericArguments[0]
                        let errTy = ty.GenericArguments[1]
                        let okId = emitTypeDesc okTy
                        let errId = emitTypeDesc errTy
                        let okShape = shapeOfFSharpType okTy
                        let errShape = shapeOfFSharpType errTy
                        let okMask = if aggregateSlotIsGcRoot okShape then 2u else 0u
                        let errMask = if aggregateSlotIsGcRoot errShape then 2u else 0u
                        let okHdr, okBytes = Js.FSharpBackend.MetaEmit.computeRecordHeaderAndSize 2 okMask
                        let errHdr, errBytes = Js.FSharpBackend.MetaEmit.computeRecordHeaderAndSize 2 errMask
                        let okScanned = if compactRecordFieldIsTwoSlot okShape then Js.FSharpBackend.MetaEmit.FieldFlagScannedSlot else 0uy
                        let errScanned = if compactRecordFieldIsTwoSlot errShape then Js.FSharpBackend.MetaEmit.FieldFlagScannedSlot else 0uy
                        let okCase : Js.FSharpBackend.MetaEmit.CaseDesc =
                            { NameStr = internStr "Ok"
                              Tag = 0us
                              IsSingleton = 0uy
                              SingletonSymIdx = Js.FSharpBackend.MetaEmit.NoSingletonSym
                              GcHeader = okHdr
                              AllocBytes = okBytes
                              Fields = [| { NameStr = internStr "ResultValue"; ByteOff = 12us; TypeId = okId; Flags = okScanned } |] }
                        let errCase : Js.FSharpBackend.MetaEmit.CaseDesc =
                            { NameStr = internStr "Error"
                              Tag = 1us
                              IsSingleton = 0uy
                              SingletonSymIdx = Js.FSharpBackend.MetaEmit.NoSingletonSym
                              GcHeader = errHdr
                              AllocBytes = errBytes
                              Fields = [| { NameStr = internStr "ErrorValue"; ByteOff = 12us; TypeId = errId; Flags = errScanned } |] }
                        let nameStr = internStr (sprintf "Result<%s,%s>" (typeKey okTy) (typeKey errTy))
                        typeDescs.[int idx] <- Js.FSharpBackend.MetaEmit.TypeDesc.Union(nameStr, Array.zeroCreate 32, 8us, [| okCase; errCase |])
                        idx
                | _ when ent.IsFSharpRecord ->
                    let key = "rec:" + typeKey ty
                    match typeMap.TryGetValue key with
                    | true, idx -> idx
                    | _ ->
                        let idx = uint16 typeDescs.Count
                        typeDescs.Add Js.FSharpBackend.MetaEmit.TypeDesc.DynVal
                        typeMap[key] <- idx
                        let _, withSlots, slotRoots, scanned = recordLayoutOfType ty
                        let slotCount = slotRoots.Length
                        let rootMask32 = uint32 (fsharpAggregateRootMask slotRoots)
                        let gcHdr, allocBytes = Js.FSharpBackend.MetaEmit.computeRecordHeaderAndSize slotCount rootMask32
                        let rFlags =
                            (if ent.IsValueType then Js.FSharpBackend.MetaEmit.RecordFlagStruct else 0uy)
                            ||| (if scanned then Js.FSharpBackend.MetaEmit.RecordFlagEverySlotScanned else 0uy)
                        let fields =
                            withSlots
                            |> List.map (fun (slot, f, _) ->
                                let fTy = instantiatedFieldType ty f.FieldType
                                let fId = emitTypeDesc fTy
                                let fFlags =
                                    (if f.IsMutable then Js.FSharpBackend.MetaEmit.FieldFlagMutable else 0uy)
                                    ||| (if scanned then Js.FSharpBackend.MetaEmit.FieldFlagScannedSlot else 0uy)
                                Js.FSharpBackend.MetaEmit.mkField (internStr f.Name) (uint16 (8 + slot * 4)) fId fFlags)
                            |> Array.ofList
                        let nameStr = internStr (shortEntityName ent)
                        typeDescs.[int idx] <- Js.FSharpBackend.MetaEmit.TypeDesc.Record(nameStr, Array.zeroCreate 32, gcHdr, allocBytes, rFlags, fields)
                        idx
                | _ when ent.IsFSharpUnion && fullName <> ListEntity ->
                    let key = "du:" + typeKey ty
                    match typeMap.TryGetValue key with
                    | true, idx -> idx
                    | _ ->
                        let idx = uint16 typeDescs.Count
                        typeDescs.Add Js.FSharpBackend.MetaEmit.TypeDesc.DynVal
                        typeMap[key] <- idx
                        let cases =
                            ent.UnionCases
                            |> Seq.map (fun c ->
                                let tag = uint16 (unionCaseTag ent c)
                                let cFields = c.Fields |> List.ofSeq
                                if cFields.IsEmpty then
                                    Js.FSharpBackend.MetaEmit.mkCase (internStr c.Name) tag 1uy Js.FSharpBackend.MetaEmit.NoSingletonSym 0UL 0u [||]
                                else
                                    let withSlots, fieldSlotRoots, scanned = unionCaseLayoutOf ty c
                                    let allSlotRoots = false :: fieldSlotRoots
                                    let rootMask32 = uint32 (fsharpAggregateRootMask allSlotRoots)
                                    let gcHdr, allocBytes = Js.FSharpBackend.MetaEmit.computeRecordHeaderAndSize allSlotRoots.Length rootMask32
                                    let fDescs =
                                        withSlots
                                        |> List.map (fun (slot, f, _) ->
                                            let fTy = instantiatedFieldType ty f.FieldType
                                            let fId = emitTypeDesc fTy
                                            let fFlags = if scanned then Js.FSharpBackend.MetaEmit.FieldFlagScannedSlot else 0uy
                                            Js.FSharpBackend.MetaEmit.mkField (internStr f.Name) (uint16 (8 + slot * 4)) fId fFlags)
                                        |> Array.ofList
                                    Js.FSharpBackend.MetaEmit.mkCase (internStr c.Name) tag 0uy Js.FSharpBackend.MetaEmit.NoSingletonSym gcHdr allocBytes fDescs)
                            |> Array.ofSeq
                        let nameStr = internStr (shortEntityName ent)
                        typeDescs.[int idx] <- Js.FSharpBackend.MetaEmit.TypeDesc.Union(nameStr, Array.zeroCreate 32, 8us, cases)
                        idx
                | _ when ent.IsClass && ent.IsFSharp && not ent.IsInterface ->
                    let key = "cls:" + typeKey ty
                    match typeMap.TryGetValue key with
                    | true, idx -> idx
                    | _ ->
                        let idx = uint16 typeDescs.Count
                        typeDescs.Add Js.FSharpBackend.MetaEmit.TypeDesc.DynVal
                        typeMap[key] <- idx
                        let _, withSlots, slotRoots, scanned = recordLayoutOfType ty
                        let classTagSlots = if needsClassTag ent then 1 else 0
                        let fullSlotRoots = (List.replicate classTagSlots false) @ slotRoots
                        let rootMask32 = uint32 (fsharpAggregateRootMask fullSlotRoots)
                        let gcHdr, allocBytes = Js.FSharpBackend.MetaEmit.computeRecordHeaderAndSize fullSlotRoots.Length rootMask32
                        let rFlags =
                            Js.FSharpBackend.MetaEmit.RecordFlagClass
                            ||| (if scanned then Js.FSharpBackend.MetaEmit.RecordFlagEverySlotScanned else 0uy)
                        let fields =
                            withSlots
                            |> List.filter (fun (_, f, _) -> f.Accessibility.IsPublic && not f.IsCompilerGenerated)
                            |> List.map (fun (slot, f, _) ->
                                let fTy = instantiatedFieldType ty f.FieldType
                                let fId = emitTypeDesc fTy
                                let fFlags =
                                    (if f.IsMutable then Js.FSharpBackend.MetaEmit.FieldFlagMutable else 0uy)
                                    ||| (if scanned then Js.FSharpBackend.MetaEmit.FieldFlagScannedSlot else 0uy)
                                Js.FSharpBackend.MetaEmit.mkField (internStr f.Name) (uint16 (8 + slot * 4)) fId fFlags)
                            |> Array.ofList
                        let nameStr = internStr (shortEntityName ent)
                        typeDescs.[int idx] <- Js.FSharpBackend.MetaEmit.TypeDesc.Record(nameStr, Array.zeroCreate 32, gcHdr, allocBytes, rFlags, fields)
                        idx
                | _ ->
                    addPrimType "$dynval" Js.FSharpBackend.MetaEmit.TypeDesc.DynVal

        // Emit all non-generic public Records & Unions declared in the compiled sources so
        // their constructors (e.g. `pkg.Rect(...)`, `pkg.Hit.Inside(...)`) are always hydrated.
        for ent in declaredEntities do
            if ent.Accessibility.IsPublic && ent.GenericParameters.Count = 0 && (ent.IsFSharpRecord || ent.IsFSharpUnion) then
                try emitTypeDesc (ent.AsType()) |> ignore with _ -> ()

        let funcDescs = ResizeArray<Js.FSharpBackend.MetaEmit.FuncDesc>()
        let exportedLabels = ResizeArray<string>()
        for (mfv, ps, body, tArgs, isInstMethod, specId) in metaSpecEntries do
            let instMap = List.zip (List.ofSeq mfv.GenericParameters) tArgs
            let applyInst (t: FSharpType) = if instMap.IsEmpty then t else t.Instantiate instMap
            let flatParams = ps |> List.collect id
            let paramTypeIds = flatParams |> List.map (fun p -> emitTypeDesc (applyInst p.FullType)) |> Array.ofList
            let retTypeId = emitTypeDesc (applyInst body.Type)
            let modName =
                match mfv.DeclaringEntity with
                | Some ent -> shortEntityName ent
                | None -> ""
            let exactName, propFlags =
                if mfv.IsPropertyGetterMethod && mfv.CompiledName.StartsWith("get_", StringComparison.Ordinal) then
                    mfv.CompiledName.Substring(4), Js.FSharpBackend.MetaEmit.CallFlagPropertyGetter
                elif mfv.IsPropertySetterMethod && mfv.CompiledName.StartsWith("set_", StringComparison.Ordinal) then
                    mfv.CompiledName.Substring(4), Js.FSharpBackend.MetaEmit.CallFlagPropertySetter
                else
                    mfv.DisplayName, 0us
            let retIsFloat = (typeDescs.[int retTypeId] = Js.FSharpBackend.MetaEmit.TypeDesc.Float64)
            let hasUnitParam =
                flatParams.Length > 0 && isUnitType (applyInst (List.last flatParams).FullType)
            let callFlags =
                propFlags
                ||| (if retIsFloat then Js.FSharpBackend.MetaEmit.CallFlagRetIsFloat else 0us)
                ||| (if isInstMethod then Js.FSharpBackend.MetaEmit.CallFlagInstanceMethod else 0us)
                ||| (if hasUnitParam then Js.FSharpBackend.MetaEmit.CallFlagHasUnitParam else 0us)
            let symLabel = Ident.toLabel specId
            exportedLabels.Add symLabel
            funcDescs.Add
                { Js.FSharpBackend.MetaEmit.ModNameStr = internStr modName
                  NameStr = internStr exactName
                  SymNameStr = internStr symLabel
                  SymIdx = Js.FSharpBackend.MetaEmit.NoFuncSymIdx
                  ParamTypes = paramTypeIds
                  RetType = retTypeId
                  CallFlags = callFlags }

        let rawMeta : Js.FSharpBackend.MetaEmit.MetaModule =
            { Flags = Js.FSharpBackend.MetaEmit.FlagExactCaseSelectors
              AbiHash = Array.zeroCreate 32
              Strings = moduleStrs.ToArray()
              Types = typeDescs.ToArray()
              Funcs = funcDescs.ToArray() }
        lastFSharpMetaModule <- Some (Js.FSharpBackend.MetaEmit.finalizeHashes rawMeta)
        lastFSharpMetaLabelsList <- List.ofSeq exportedLabels

    // The entry call, after the module's values have been initialised in file order.
    let mutable slotCount = liveValues.Length
    let initialiseThen (rest: HL.Expr) =
        List.foldBack (fun statement acc -> HL.Seq(statement, acc)) initStatements rest
    let entryCall =
        match entryIdentOpt with
        | Some entryIdent -> HL.PlainClosureCall(HL.Var entryIdent, args)
        | None -> intLit 0L
    // What the entry returns, as its definition's name states it.
    let entryResultKind =
        match entryIdentOpt with
        | Some entryIdent ->
            loweredFns
            |> Seq.tryPick (fun (spec, (name, _, _, _)) -> if spec.Ident = entryIdent then Some (Ident.kind name) else None)
            |> Option.defaultValue ValueNone
        | None -> ValueNone
    // `PhysicalHash`: the identity table is one more slot of the module record, its lookup one
    // more function of the group.
    let tableInit =
        match structural.PhysicalHashFn with
        | None -> id
        | Some fnId ->
            let tableSlot = slotCount
            slotCount <- slotCount + 1
            // This compiler-generated module value has no source symbol for
            // heap-entry reachability. A copied graph can contain identity keys.
            lastRoots <- lastRoots |> List.map (fun root -> { root with Slots = root.Slots @ [ tableSlot ] })
            let objId, cellId = freshOfShape "physical_hash_obj" UnknownValue, freshIdent "physical_hash_cell"
            let lookup = HL.Let([ cellId ], moduleSlotGet env tableSlot, physicalHashBody (HL.Var cellId) objId)
            structural.Defs.Add(fnId, HL.Params.plain [ objId ], None, lookup)
            fun (rest: HL.Expr) -> HL.Seq(moduleSlotSet env tableSlot (physicalHashCellNew ()), rest)
    // ONE group: the corpus functions, and the generated hash / equality / comparison / Set /
    // Map functions (which read nothing but their arguments).
    let fns = (loweredFns |> Seq.map snd |> List.ofSeq) @ List.ofSeq structural.Defs
    // Every slot of the module record is a reference (a scalar's slot holds its cell). With no
    // slot nothing reads the record, and it is not built.
    if slotCount = 0 && not persistentModule then HL.LetRec(fns, initialiseThen entryCall) else
    if not persistentModule then
        // `publishModuleRecord`: the record goes to the context root as soon as it exists, so
        // the runtime finds it (rt_copy_graph's moduleRec 0) and the collector traces it.
        let body = HL.LetRec(fns, tableInit (initialiseThen entryCall))
        let body =
            match dynamicModuleRootSymbol with
            | Some sym ->
                let ptrId = freshIdent "dyn_mod_pub_p" |> Ident.withKind ValueKind.RawAddr
                let addrId = freshIdent "dyn_mod_pub_a" |> Ident.withKind ValueKind.RawAddr
                let fallback = HL.Op(IAdd W64, [ runtimeBuiltin "CtxPtr" []; intLit Js.IR.RuntimeContextLayout.EmbedderModuleRoot ])
                HL.Let([ ptrId ], HL.Intrinsic(SymbolAddress sym, []),
                    HL.Let([ addrId ], HL.Load(W64, LoadKind.stated ValueKind.RawAddr, HL.Var ptrId),
                        HL.Seq(
                            HL.IfRawBool(
                                HL.Op(ICmp(W64, Ne), [ HL.Var addrId; intLit 0L ]),
                                HL.Store(W64, HL.Var addrId, HL.Var env.Globals),
                                HL.Store(W64, fallback, HL.Var env.Globals)),
                            body)))
            | None ->
                if shared || publishModuleRecord then
                    let rootSlot = HL.Op(IAdd W64, [ runtimeBuiltin "CtxPtr" []; intLit Js.IR.RuntimeContextLayout.EmbedderModuleRoot ])
                    HL.Seq(HL.Store(W64, rootSlot, HL.Var env.Globals), body)
                else body
        HL.Let(
            [ env.Globals ],
            fsharpRecordNewNamed "__FSharpModule" (List.replicate slotCount (intLit 0L)) (List.replicate slotCount true),
            body)
    else
    // PERSISTENT MODULE STATE. As in .NET, where a module's values live for the process, the
    // module record lives for the WORLD: it is kept in a context root (`EmbedderModuleRoot`, traced
    // by the collector and carried by world checkpoints), and the initialisers run at the world's
    // first call only. Later calls bind the same record; their mutable module values keep what
    // earlier calls wrote. The record is published only after every initialiser has run, so a
    // call whose initialisation throws leaves the world uninitialised and the next call starts
    // over. Its last slot holds a stamp of this entry (its name and its values): a record that
    // another compiled entry left in the same world is not this entry's, and is replaced.
    //
    // The functions live in the world too. The group's closures (one per function that is used
    // as a value, with what each captures: the module record, the others) are built at the first
    // call, and the entry's closure, which reaches all of them, is kept in the slot before the
    // stamp. A later call calls that closure and builds nothing; rebuilding the group was most of
    // what a call cost before its first statement.
    //
    //     let saved = ctx[EmbedderModuleRoot]
    //     let fresh = saved = 0 || saved.[stamp] <> STAMP
    //     if fresh then
    //         let module_values = <record of N + 1 empty slots + STAMP>
    //         let rec <every function>
    //         <initialisers>; module_values.[N] <- entry; ctx[EmbedderModuleRoot] <- module_values
    //         <entry call>
    //     else saved.[N] <args>
    let entrySlot = slotCount
    let slotCount = slotCount + 1
    let stampSlot = slotCount
    let stamp =
        let text =
            String.concat "\n"
                (entryName :: string slotCount
                 :: (liveValues |> List.map (fun (mfv, _, _) ->
                        let r = mfv.DeclarationLocation
                        sprintf "%s@%s:%d" mfv.FullName (System.IO.Path.GetFileName r.FileName) r.StartLine)))
        let mutable h = 2166136261u
        for c in text do
            h <- (h ^^^ uint32 c) * 16777619u
        int64 (h &&& 0x0FFFFFFFu) ||| 1L
    let stampValue = intLit (smi stamp)
    let rootSlot () = HL.Op(IAdd W64, [ runtimeBuiltin "CtxPtr" []; intLit Js.IR.RuntimeContextLayout.EmbedderModuleRoot ])
    let savedId = freshIdent "module_values_saved"
    let freshId = freshIdent "module_values_fresh"
    let saved = HL.Var savedId
    let isFresh =
        HL.IfRawBool(
            rawEq saved (intLit 0L),
            intLit 1L,
            HL.IfRawBool(
                rawEq (FieldOps.fieldGet FieldOps.FSharpCompactFieldGet saved (intLit (int64 stampSlot))) stampValue,
                intLit 0L,
                intLit 1L))
    let record =
        fsharpRecordNewNamed "__FSharpModule"
            (List.replicate slotCount (intLit 0L) @ [ stampValue ])
            (List.replicate (slotCount + 1) true)
    let publish =
        match entryIdentOpt with
        | Some entryIdent ->
            HL.Seq(
                moduleSlotSet env entrySlot (HL.Var entryIdent),
                HL.Seq(HL.Store(W64, rootSlot (), HL.Var env.Globals), intLit 0L))
        | None ->
            HL.Seq(HL.Store(W64, rootSlot (), HL.Var env.Globals), intLit 0L)
    let savedEntryId = freshIdent "module_entry_saved"
    HL.Let(
        [ savedId ], HL.Load(W32, LoadKind.stated ValueKind.Value, rootSlot ()),
        HL.Let(
            [ freshId ], isFresh,
            HL.IfRawBool(
                rawEq (HL.Var freshId) (intLit 1L),
                HL.Let(
                    [ env.Globals ],
                    record,
                    HL.LetRec(fns, HL.Seq(tableInit (initialiseThen publish), entryCall))),
                HL.Let(
                    [ savedEntryId ],
                    FieldOps.fieldGet FieldOps.FSharpCompactFieldGet saved (intLit (int64 entrySlot)),
                    // A call of the entry's closure as a value: its result is what the entry's
                    // definition states it returns.
                    match entryResultKind with
                    | ValueSome kind -> statedAs kind (HL.PlainClosureCall(HL.Var savedEntryId, args))
                    | ValueNone -> HL.PlainClosureCall(HL.Var savedEntryId, args)))))

/// Generated functions, FCS type metadata, and custom-method dispatch are only
/// needed while building the returned HL tree.
let private buildEntry shared stateless persistentModule entryName args =
    nativeSpecs.Clear()
    jsInteropUsed <- false
    nominalTypes.Clear()
    topConstantBodies.Clear()
    lastStatics <- { Slots = [] }
    lastRoots <- []
    lastFSharpMetaModule <- None
    lastFSharpMetaLabelsList <- []
    heapEntryHidden.Clear()
    rootSiteIndex.Clear()
    hiddenOfParam.Clear()
    gaps.Clear()
    structural <- newStructuralState ()
    customEqualityCall <- equalityOutsideLowering
    customHashCall <- hashOutsideLowering
    try withStructuralHooks (fun () -> buildEntryMainCore shared stateless persistentModule entryName args)
    finally
        customEqualityCall <- equalityOutsideLowering
        customHashCall <- hashOutsideLowering
        nominalTypes.Clear()
        topConstantBodies.Clear()
        gaps.Clear()
        structural <- newStructuralState ()

// ---------------------------------------------------------------------------
/// Entry point used by Program.fs `buildHighLangEntry`.
let buildEntryMain entryName args = buildEntry false false false entryName args

/// Keep the module's values in the world across calls when `persistentModule`.
let buildEntryMainWith persistentModule entryName args = buildEntry false false persistentModule entryName args

/// Shared-library initializer plus independently callable ABI roots.
let buildSharedEntryMain entryName args = buildEntry true false false entryName args

/// `buildSharedEntryMain` for a library without a heap: module state and initialisers are errors.
let buildStatelessSharedEntryMain entryName args = buildEntry true true false entryName args

// The whole-file harness (Program.fs WHOLE-FILE PATHS) needs two facts about the corpus besides
// the entry's code: which entry a file has, and its display-list constants.
// ---------------------------------------------------------------------------

let private topLevelDeclarations () =
    let results = TypedFrontend.parseAndCheckFSharpMany (getSourcePaths ())
    let found = ResizeArray<FSharpMemberOrFunctionOrValue * FSharpMemberOrFunctionOrValue list list * FSharpExpr>()
    let collect (d: FSharpImplementationFileDeclaration) =
        match d with
        | FSharpImplementationFileDeclaration.Entity _ -> ()
        | FSharpImplementationFileDeclaration.MemberOrFunctionOrValue(mfv, ps, body) ->
            if not mfv.IsCompilerGenerated then found.Add(mfv, ps, body)
        | FSharpImplementationFileDeclaration.InitAction _ -> ()
    for file in results.AssemblyContents.ImplementationFiles do
        TypedFrontend.iterLeafDeclarations collect file.Declarations
    List.ofSeq found

/// Is there a top-level function (a binding with parameters) of this name?
let hasTopLevelFunction (name: string) =
    topLevelDeclarations ()
    |> List.exists (fun (mfv, ps, _) -> (mfv.CompiledName = name || mfv.DisplayName = name) && not (ps |> List.collect id |> List.isEmpty))

/// The value of a top-level `let name = <int64 literal>`, if the corpus has one.
let topLevelInt64Constant (name: string) : int64 option =
    topLevelDeclarations ()
    |> List.tryPick (fun (mfv, ps, body) ->
        if mfv.DisplayName = name && (ps |> List.collect id |> List.isEmpty) then
            match stripWrappers body with
            | Const((:? int64 as value), _) -> Some value
            | _ -> None
        else None)
