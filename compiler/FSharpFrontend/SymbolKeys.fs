/// ONE table: (declaring entity's FullName, member's CompiledName) -> the intrinsic operation.
///
/// This replaces the legacy front-end's hand-rolled, shadow-aware "identity gates"
/// (classifyFSharpCallableReference + the ~60 shouldLowerResolvedXxx predicates), which exist to
/// reconstruct, from source names and open-declarations, the answer the type checker already has.
///
/// The pair here is a CHECKER-RESOLVED SYMBOL IDENTITY, not a name: FCS has already done name
/// resolution, so a local binding called `map` or `sprintf` is simply a different symbol and
/// never reaches this table. The whole shadow-gate test family passes by construction.
/// (This is emphatically NOT the name matching CLAUDE.md forbids: that rule governs the JS
/// compiler, where a name is an opaque runtime value the compiler must not interpret.)
///
/// Nested modules resolve here for free: `module Ascii` inside `module OpenType.Binary` has
/// DeclaringEntity.FullName = "OpenType.Binary.Ascii". The legacy classifier cannot see that -
/// it only ever gets the source text `Ascii.stringFromBytes`, which is why opentype-binary-reader
/// fails to compile at all on the legacy front-end.
module Rbt.Compiler.FSharpFrontend.SymbolKeys

open System.Collections.Generic
open Js.IR
open Rbt.Compiler.FSharpFrontend.LayoutIntrinsics

module HL = Js.IR.HighLang
module Ops = Js.FSharpBackend.Ops

/// Which FSharp.Core collection module a call came from. The emitters need this because the
/// SOURCE module decides the result representation (List.map gives a cons list, Array.map an
/// array) even when the argument shapes coincide.
type CollectionModule =
    | ListModule
    | ArrayModule
    | SeqModule

/// The operation a resolved FSharp.Core symbol denotes. Cases carry only what the emitter needs;
/// everything else is read off the checker's types at the call site.
type Intrinsic =
    // --- FSharp.Core.Operators. Arithmetic / comparison / numeric conversion are NOT here: they
    //     go through TypedLower's primitive tables, which have the exact widths and signs. ---
    | OpPipeRight
    | OpPipeRight2
    | OpPipeLeft
    | OpComposeRight
    | OpComposeLeft
    | OpNot
    | OpFst
    | OpSnd
    | OpIgnore
    | OpIdentity
    | OpBox                          // box: identity at our tagged representation, result shape obj
    | OpUnbox                        // unbox / UnboxGeneric: the same value at the RESULT type's shape
    | OpDefaultOf                    // Unchecked.defaultof<'T>: the zero of the RESULT type's shape
    | OpRef                          // ref v
    | OpDeref                        // !cell
    | OpRefAssign                    // cell := v
    | OpIsNull                       // isNull x: compare against the tagged JS null
    | OpAppend                       // (@) on lists
    | OpGenericCompare
    | OpGenericMax
    | OpGenericMin
    | OpToString
    | OpAbs
    | OpFailWith
    | OpInvalidArg
    | OpInvalidOp
    | OpRaise
    // `reraise ()`: throw the exception the enclosing `with` handler caught.
    | OpReraise
    // `failwithf fmt args`: throws. (ExtraTopLevelOperators.PrintFormatToStringThenFail)
    | OpFailWithFormat
    | OpPrintLine                    // printfn / printf: no console; arguments evaluated, text dropped
    | OpLock                         // lock obj f: single-threaded, so f ()
    | OpHash                         // hash x: structural
    | OpPhysicalHash                 // LanguagePrimitives.PhysicalHash x: object identity
    // int <-> enum: `enum<'T> n`, `LanguagePrimitives.EnumOfValue n`, `EnumToValue e`.
    | OpEnumConvert
    // `start .. step .. finish`
    | OpRangeStep
    | OpDefaultArg
    // `lazy e` (LazyExtensions.Create over a thunk) and `l.Force()`. `l.Value` is a BCL property
    // of System.Lazy and is routed by TypedLower's instance-member path to the same force.
    | LazyCreate
    | LazyForce
    // `start .. end` (Operators.op_Range). On ints it is a counted range; its result type is
    // `seq<'T>`, which is a cons list in this compiler (see shapeOfFSharpType), so it materialises
    // one. The list/array comprehension `[a..b]` / `[ for i in a..b -> e ]` desugars (in the CHECKED
    // tree) to
    //   Seq.toList (seq (Seq.delay (fun () -> Seq.map (fun i -> e) (a..b))))
    // so op_Range, Seq.delay and the `seq` coercion below are exactly the pieces that idiom needs.
    | OpRange
    // `Seq.delay (fun () -> body)`: our seqs are eager, so this forces the thunk immediately.
    | SeqDelay
    | OpUnaryFloatMath of Ops.FSharpFloatUnaryMathOp
    | OpBinaryFloatMath of Ops.FSharpFloatBinaryMathOp
    | OpFloor
    | OpCeiling
    | OpRound
    | OpTruncate
    | OpSqrt
    | OpUnaryNegation
    | OpCharIs of FSharpCharPredicateOperation
    | OpCharCase of FSharpCharCaseConversionOperation

    // --- LanguagePrimitives.IntrinsicFunctions: the array/string primitives ---
    | GetArray
    | SetArray
    | GetString
    | CheckThis

    // --- Operators.OperatorIntrinsics: `a.[i..j]` desugars to a call carrying `int option`
    //     bounds (None = open end). ---
    | GetArraySlice

    // --- collection modules ---
    | CollectionOp of CollectionModule * FSharpCollectionOperation
    | CollectionConcat of CollectionModule
    | CollectionEmpty of CollectionModule
    | MapEmpty
    | SetEmpty
    | ListItem
    | ListIndexed
    | ListTryItem
    | ListTail
    | ListSingleton
    | ArrayZeroCreate
    | ArrayCreate
    | ArraySub                       // Array.sub (compiled name GetSubArray)
    | ArrayBlit                      // Array.blit (compiled name CopyTo)
    | CollectionSortByDescending of CollectionModule
    | CollectionSortDescending of CollectionModule
    // `Array.init n f` / `List.init n f` (compiled name `Initialize`).
    | CollectionInit of CollectionModule
    | CollectionToList of CollectionModule
    | CollectionToArray of CollectionModule
    | CollectionOfList of CollectionModule
    | CollectionOfArray of CollectionModule
    | CollectionOfSeq of CollectionModule

    // --- option ---
    | OptionOp of FSharpOptionOperation
    | OptionDefaultValue
    | OptionForAll                   // Option.forall
    | OptionExists                   // Option.exists
    | OptionIter                     // Option.iter
    | OptionFilter                   // Option.filter
    | OptionCount                    // Option.count
    | StringReplicate                // String.replicate
    | StringMap                      // String.map
    | HashIdentityReference          // HashIdentity.Reference: a comparer argument

    // --- map / set ---
    | MapOp of FSharpMapOperation
    | SetOp of FSharpSetOperation
    | CreateSet                      // ExtraTopLevelOperators.set
    | SetToList
    // Set / Map operations only the typed front-end lowers. A Set is a cons list kept strictly
    // ascending in its element order, a Map a cons list of (key, value) kept ascending by key
    // (TypedLower: SETS AND MAPS), so most of these are list operations.
    | SetOfSeq                       // Set.ofSeq / Set.ofArray
    | SetCount
    | SetIsEmpty
    | SetMinElement
    | SetMaxElement
    | SetRemove
    | SetToArray
    | SetFilter
    | SetMap
    | SetFold
    | SetIter
    | SetDifference
    | SetIntersect
    | SetSingleton
    | SetIsSubset
    | MapOfSeq                       // Map.ofSeq / Map.ofArray
    | MapCount
    | MapToList
    | MapToArray
    | MapIter
    | MapFilter
    | MapExists
    | MapForAll
    // The `KeyValue` active pattern: a map entry is already the (key, value) tuple.
    | KeyValuePattern

    // --- string module ---
    | StringModuleOp of FSharpStringModuleOperation

    // --- added with the libops sweep rows (the operations the retired legacy check suites named)
    | OpPipeLeft2                    // f <|| (a, b)
    | OpFloatIsNaN                   // Double.IsNaN
    | OpFloatIsInfinity              // Double.IsInfinity
    | CollectionTruncate of CollectionModule
    | ListPartition
    | ArrayCopy
    | ArrayToSeq
    | Array2DCreate
    | Array2DLength of dimension: int
    | GetArray2D
    | SetArray2D
    | CreateDictionary               // ExtraTopLevelOperators.dict
    | SeqCast

// ---------------------------------------------------------------------------
// Entity names, exactly as FCS reports DeclaringEntity.FullName
// ---------------------------------------------------------------------------

let [<Literal>] private Operators = "Microsoft.FSharp.Core.Operators"
let [<Literal>] private OperatorsChecked = "Microsoft.FSharp.Core.Operators.Checked"
let [<Literal>] private OperatorsUnchecked = "Microsoft.FSharp.Core.Operators.Unchecked"
let [<Literal>] private ExtraTopLevel = "Microsoft.FSharp.Core.ExtraTopLevelOperators"
let [<Literal>] private IntrinsicFunctions = "Microsoft.FSharp.Core.LanguagePrimitives.IntrinsicFunctions"
let [<Literal>] private OperatorIntrinsics = "Microsoft.FSharp.Core.Operators.OperatorIntrinsics"
let [<Literal>] private ListModuleName = "Microsoft.FSharp.Collections.ListModule"
let [<Literal>] private ArrayModuleName = "Microsoft.FSharp.Collections.ArrayModule"
let [<Literal>] private SeqModuleName = "Microsoft.FSharp.Collections.SeqModule"
let [<Literal>] private MapModuleName = "Microsoft.FSharp.Collections.MapModule"
let [<Literal>] private SetModuleName = "Microsoft.FSharp.Collections.SetModule"
let [<Literal>] private OptionModuleName = "Microsoft.FSharp.Core.OptionModule"
let [<Literal>] private StringModuleName = "Microsoft.FSharp.Core.StringModule"
let [<Literal>] private CharModuleName = "Microsoft.FSharp.Core.CharModule"
let [<Literal>] private SystemChar = "System.Char"
let [<Literal>] private LazyExtensions = "Microsoft.FSharp.Control.LazyExtensions"

/// FSharp.Core's compiled member names for the collection modules. List/Array/Seq share the
/// naming convention, so one table serves all three; the emitter is then selected by the SOURCE
/// module plus the checker's element types.
let private collectionOps : (string * FSharpCollectionOperation) list =
    [ "Append", FSharpCollectionAppend
      "AverageBy", FSharpCollectionAverageBy
      "Choose", FSharpCollectionChoose
      "Collect", FSharpCollectionCollect
      "Contains", FSharpCollectionContains
      "CountBy", FSharpCollectionCountBy
      "Distinct", FSharpCollectionDistinct
      "Exists", FSharpCollectionExists
      "Filter", FSharpCollectionFilter
      "Find", FSharpCollectionFind
      "Fold", FSharpCollectionFold
      "ForAll", FSharpCollectionForall
      "Head", FSharpCollectionHead
      "IsEmpty", FSharpCollectionIsEmpty
      "Iterate", FSharpCollectionIter
      "IterateIndexed", FSharpCollectionIteri
      "Length", FSharpCollectionLength
      "Map", FSharpCollectionMap
      "Map2", FSharpCollectionMap2
      "MapIndexed", FSharpCollectionMapi
      "Max", FSharpCollectionMax
      "MaxBy", FSharpCollectionMaxBy
      "Min", FSharpCollectionMin
      "MinBy", FSharpCollectionMinBy
      "Reverse", FSharpCollectionRev
      "Skip", FSharpCollectionSkip
      "SkipWhile", FSharpCollectionSkipWhile
      "Sort", FSharpCollectionSort
      "SortBy", FSharpCollectionSortBy
      "SortWith", FSharpCollectionSortWith
      "Sum", FSharpCollectionSum
      "SumBy", FSharpCollectionSumBy
      "Take", FSharpCollectionTake
      "TryFind", FSharpCollectionTryFind
      "TryFindBack", FSharpCollectionTryFindBack
      "TryFindIndex", FSharpCollectionTryFindIndex
      "TryHead", FSharpCollectionTryHead
      "TryLast", FSharpCollectionTryLast
      "TryPick", FSharpCollectionTryPick ]

let private optionOps : (string * Intrinsic) list =
    [ "Bind", OptionOp FSharpOptionBind
      "DefaultWith", OptionOp FSharpOptionDefaultWith
      "Flatten", OptionOp FSharpOptionFlatten
      "GetValue", OptionOp FSharpOptionGet
      "IsNone", OptionOp FSharpOptionIsNone
      "IsSome", OptionOp FSharpOptionIsSome
      "Map", OptionOp FSharpOptionMap
      "OrElse", OptionOp FSharpOptionOrElse
      "OrElseWith", OptionOp FSharpOptionOrElseWith
      "ToList", OptionOp FSharpOptionToList
      "DefaultValue", OptionDefaultValue
      "ForAll", OptionForAll
      "Exists", OptionExists
      "Iterate", OptionIter
      "Filter", OptionFilter
      "Count", OptionCount ]

let private mapOps : (string * FSharpMapOperation) list =
    [ "Add", FSharpMapAdd
      "Change", FSharpMapChange
      "ContainsKey", FSharpMapContainsKey
      "Find", FSharpMapFind
      "Fold", FSharpMapFold
      "IsEmpty", FSharpMapIsEmpty
      "Map", FSharpMapMap
      "OfList", FSharpMapOfList
      "Remove", FSharpMapRemove
      "ToSeq", FSharpMapToSeq
      "TryFind", FSharpMapTryFind ]

let private setOps : (string * FSharpSetOperation) list =
    [ "Add", FSharpSetAdd
      "Contains", FSharpSetContains
      "Exists", FSharpSetExists
      "ForAll", FSharpSetForall
      "OfList", FSharpSetOfList
      "Union", FSharpSetUnion ]

let private operatorOps : (string * Intrinsic) list =
    [ "op_PipeRight", OpPipeRight
      "op_PipeRight2", OpPipeRight2
      "op_PipeLeft", OpPipeLeft
      "op_ComposeRight", OpComposeRight
      "op_ComposeLeft", OpComposeLeft
      "Not", OpNot
      "Fst", OpFst
      "Snd", OpSnd
      "Ignore", OpIgnore
      "Identity", OpIdentity
      "Box", OpBox
      "Unbox", OpUnbox
      "Ref", OpRef
      "op_Dereference", OpDeref
      "op_ColonEquals", OpRefAssign
      "IsNull", OpIsNull
      "op_Append", OpAppend
      "Compare", OpGenericCompare
      "Max", OpGenericMax
      "Min", OpGenericMin
      "ToString", OpToString
      "Abs", OpAbs
      "FailWith", OpFailWith
      "InvalidArg", OpInvalidArg
      "InvalidOp", OpInvalidOp
      "Raise", OpRaise
      "Reraise", OpReraise
      "DefaultArg", OpDefaultArg
      "Floor", OpFloor
      "Ceiling", OpCeiling
      "Round", OpRound
      "Truncate", OpTruncate
      "Sqrt", OpSqrt
      "op_Range", OpRange
      "op_RangeStep", OpRangeStep
      "ToEnum", OpEnumConvert
      // `seq expr`: the identity coercion the F# `seq { }` / comprehension desugaring inserts.
      "CreateSequence", OpIdentity
      "op_UnaryNegation", OpUnaryNegation
      "Sin", OpUnaryFloatMath Ops.FloatMathSin
      "Cos", OpUnaryFloatMath Ops.FloatMathCos
      "Tan", OpUnaryFloatMath Ops.FloatMathTan
      "Asin", OpUnaryFloatMath Ops.FloatMathAsin
      "Acos", OpUnaryFloatMath Ops.FloatMathAcos
      "Atan", OpUnaryFloatMath Ops.FloatMathAtan
      "Log", OpUnaryFloatMath Ops.FloatMathLog
      "Log10", OpUnaryFloatMath Ops.FloatMathLog10
      "Exp", OpUnaryFloatMath Ops.FloatMathExp
      "Atan2", OpBinaryFloatMath Ops.FloatMathAtan2
      "PowInteger", OpBinaryFloatMath Ops.FloatMathPow
      "op_Exponentiation", OpBinaryFloatMath Ops.FloatMathPow ]

let private charOps : (string * Intrinsic) list =
    [ "IsDigit", OpCharIs FSharpCharIsDigit
      "IsLetter", OpCharIs FSharpCharIsLetter
      "IsLetterOrDigit", OpCharIs FSharpCharIsLetterOrDigit
      "IsWhiteSpace", OpCharIs FSharpCharIsWhiteSpace
      "IsUpper", OpCharIs FSharpCharIsUpper
      "IsLower", OpCharIs FSharpCharIsLower
      "IsNumber", OpCharIs FSharpCharIsNumber
      "IsPunctuation", OpCharIs FSharpCharIsPunctuation
      "IsSeparator", OpCharIs FSharpCharIsSeparator
      "IsSymbol", OpCharIs FSharpCharIsSymbol
      "IsControl", OpCharIs FSharpCharIsControl
      "IsHighSurrogate", OpCharIs FSharpCharIsHighSurrogate
      "IsLowSurrogate", OpCharIs FSharpCharIsLowSurrogate
      "ToLower", OpCharCase FSharpCharToLower
      "ToLowerInvariant", OpCharCase FSharpCharToLowerInvariant
      "ToUpper", OpCharCase FSharpCharToUpper
      "ToUpperInvariant", OpCharCase FSharpCharToUpperInvariant ]

// ---------------------------------------------------------------------------
// The table. Built once.
// ---------------------------------------------------------------------------

let private table : Dictionary<struct (string * string), Intrinsic> =
    let d = Dictionary<struct (string * string), Intrinsic>()
    let add entity name op = d[struct (entity, name)] <- op

    for name, op in operatorOps do
        add Operators name op
        // Operators.Checked shares the compiled names. We do not emit overflow checks, which is
        // what the legacy front-end does too.
        add OperatorsChecked name op

    // Char.IsDigit & co resolve to the BCL System.Char, not to FSharp.Core's Char module - the
    // checker tells us which, and both denote the same operation.
    for name, op in charOps do
        add CharModuleName name op
        add SystemChar name op

    for entity, m in [ ListModuleName, ListModule; ArrayModuleName, ArrayModule; SeqModuleName, SeqModule ] do
        for name, op in collectionOps do
            add entity name (CollectionOp(m, op))
        add entity "ToList" (CollectionToList m)
        add entity "ToArray" (CollectionToArray m)
        add entity "OfList" (CollectionOfList m)
        add entity "OfArray" (CollectionOfArray m)
        add entity "OfSeq" (CollectionOfSeq m)

    for entity, m in [ ListModuleName, ListModule; ArrayModuleName, ArrayModule; SeqModuleName, SeqModule ] do
        add entity "Empty" (CollectionEmpty m)
    add MapModuleName "Empty" MapEmpty
    add SetModuleName "Empty" SetEmpty

    add ListModuleName "Item" ListItem
    add ListModuleName "Indexed" ListIndexed
    add ArrayModuleName "Indexed" ListIndexed
    add SeqModuleName "Indexed" ListIndexed
    add ListModuleName "TryItem" ListTryItem
    add ListModuleName "Tail" ListTail
    add ListModuleName "Singleton" ListSingleton
    add SeqModuleName "Singleton" ListSingleton
    for entity, m in [ ListModuleName, ListModule; ArrayModuleName, ArrayModule; SeqModuleName, SeqModule ] do
        add entity "SortByDescending" (CollectionSortByDescending m)
        add entity "SortDescending" (CollectionSortDescending m)
    add ArrayModuleName "CopyTo" ArrayBlit
    add ExtraTopLevel "PrintFormatToStringThenFail" OpFailWithFormat
    add ExtraTopLevel "PrintFormatLine" OpPrintLine
    add ExtraTopLevel "PrintFormat" OpPrintLine
    add ExtraTopLevel "PrintFormatLineToError" OpPrintLine
    add ExtraTopLevel "PrintFormatToError" OpPrintLine
    add Operators "Lock" OpLock
    add Operators "Hash" OpHash
    add "Microsoft.FSharp.Core.LanguagePrimitives" "PhysicalHash" OpPhysicalHash
    add SetModuleName "ToList" SetToList
    add "Microsoft.FSharp.Core.LanguagePrimitives" "EnumOfValue" OpEnumConvert
    add "Microsoft.FSharp.Core.LanguagePrimitives" "EnumToValue" OpEnumConvert
    for entity, m in [ ListModuleName, ListModule; ArrayModuleName, ArrayModule; SeqModuleName, SeqModule ] do
        add entity "Concat" (CollectionConcat m)

    add ArrayModuleName "ZeroCreate" ArrayZeroCreate
    add ArrayModuleName "Create" ArrayCreate
    add ArrayModuleName "GetSubArray" ArraySub
    add ArrayModuleName "Initialize" (CollectionInit ArrayModule)
    add ListModuleName "Initialize" (CollectionInit ListModule)

    add LazyExtensions "Create" LazyCreate
    add Operators "op_PipeLeft2" OpPipeLeft2
    add ListModuleName "Truncate" (CollectionTruncate ListModule)
    add ArrayModuleName "Truncate" (CollectionTruncate ArrayModule)
    add ListModuleName "Partition" ListPartition
    add ArrayModuleName "Copy" ArrayCopy
    add ArrayModuleName "ToSeq" ArrayToSeq
    add "Microsoft.FSharp.Collections.Array2DModule" "Create" Array2DCreate
    add "Microsoft.FSharp.Collections.Array2DModule" "Length1" (Array2DLength 1)
    add "Microsoft.FSharp.Collections.Array2DModule" "Length2" (Array2DLength 2)
    add IntrinsicFunctions "GetArray2D" GetArray2D
    add IntrinsicFunctions "SetArray2D" SetArray2D
    add ExtraTopLevel "CreateDictionary" CreateDictionary
    add SeqModuleName "Cast" SeqCast
    // System.Math / System.Double: the same operations as the F# operators. `Math.Round` with a
    // digits argument is told apart by its arity at the call site.
    for name, op in
        [ "Pow", OpBinaryFloatMath Ops.FloatMathPow
          "Atan2", OpBinaryFloatMath Ops.FloatMathAtan2
          "Log2", OpUnaryFloatMath Ops.FloatMathLog2
          "Cbrt", OpUnaryFloatMath Ops.FloatMathCbrt
          "Sin", OpUnaryFloatMath Ops.FloatMathSin
          "Cos", OpUnaryFloatMath Ops.FloatMathCos
          "Tan", OpUnaryFloatMath Ops.FloatMathTan
          "Asin", OpUnaryFloatMath Ops.FloatMathAsin
          "Acos", OpUnaryFloatMath Ops.FloatMathAcos
          "Atan", OpUnaryFloatMath Ops.FloatMathAtan
          "Exp", OpUnaryFloatMath Ops.FloatMathExp
          "Log10", OpUnaryFloatMath Ops.FloatMathLog10
          "Log", OpUnaryFloatMath Ops.FloatMathLog
          "Sqrt", OpSqrt
          "Floor", OpFloor
          "Ceiling", OpCeiling
          "Round", OpRound
          "Truncate", OpTruncate
          "Abs", OpAbs
          "Max", OpGenericMax
          "Min", OpGenericMin ] do
        add "System.Math" name op
    add "System.Double" "IsNaN" OpFloatIsNaN
    add "System.Double" "IsInfinity" OpFloatIsInfinity
    add LazyExtensions "Force" LazyForce

    add SeqModuleName "Delay" SeqDelay

    for name, op in optionOps do
        add OptionModuleName name op
    for name, op in mapOps do
        add MapModuleName name (MapOp op)
    for name, op in setOps do
        add SetModuleName name (SetOp op)

    for name, op in
        [ "OfSeq", SetOfSeq; "OfArray", SetOfSeq; "Count", SetCount; "IsEmpty", SetIsEmpty
          "MinElement", SetMinElement; "MaxElement", SetMaxElement; "Remove", SetRemove
          "ToSeq", SetToList; "ToArray", SetToArray; "Filter", SetFilter; "Map", SetMap
          "Fold", SetFold; "Iterate", SetIter; "Difference", SetDifference
          "Intersect", SetIntersect; "Singleton", SetSingleton; "IsSubset", SetIsSubset ] do
        add SetModuleName name op
    for name, op in
        [ "OfSeq", MapOfSeq; "OfArray", MapOfSeq; "Count", MapCount; "ToList", MapToList
          "ToArray", MapToArray; "Iterate", MapIter; "Filter", MapFilter; "Exists", MapExists
          "ForAll", MapForAll ] do
        add MapModuleName name op
    add Operators "KeyValuePattern" KeyValuePattern

    add StringModuleName "Concat" (StringModuleOp FSharpStringConcat)
    add StringModuleName "Replicate" StringReplicate
    add StringModuleName "Map" StringMap
    add "Microsoft.FSharp.Collections.HashIdentity" "Reference" HashIdentityReference
    add StringModuleName "Filter" (StringModuleOp FSharpStringFilter)

    // `Unchecked.defaultof<'T>` resolves to Operators.Unchecked, a different entity from Operators.
    add OperatorsUnchecked "DefaultOf" OpDefaultOf

    add ExtraTopLevel "CreateSet" CreateSet

    add IntrinsicFunctions "GetArray" GetArray
    add IntrinsicFunctions "SetArray" SetArray
    add IntrinsicFunctions "GetString" GetString
    add IntrinsicFunctions "CheckThis" CheckThis
    add IntrinsicFunctions "UnboxGeneric" OpUnbox
    add IntrinsicFunctions "UnboxFast" OpUnbox

    add OperatorIntrinsics "GetArraySlice" GetArraySlice

    d

/// The whole identity question, answered by one dictionary lookup on a resolved symbol.
let tryFind (entityFullName: string) (compiledName: string) : Intrinsic option =
    match table.TryGetValue(struct (entityFullName, compiledName)) with
    | true, op -> Some op
    | _ -> None
