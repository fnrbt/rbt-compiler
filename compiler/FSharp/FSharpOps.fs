/// The F# front-end's arithmetic: integer and float operations after type and shape resolution,
/// with their width, signedness and F# meaning (division by zero, NaN comparisons, abs of the
/// minimum value). They are SemanticBuiltins of the F# domain at HighLang - the shared IR has no
/// node for them - and lower to machine ops and intrinsics in HLToCore, through the pack's
/// `CoreLowering` (`coreLowering` below). The operations, their builtin names and the lowering are here.
module Js.FSharpBackend.Ops

open System.Collections.Generic
open Microsoft.FSharp.Reflection
open Js.IR
open Js.IR.Types
open Js.IR.SemanticDomains

module HL = Js.IR.HighLang
module C = Js.IR.Core

type FSharpIntBinaryOp =
    | IntAdd
    | IntSub
    | IntMul
    | IntDiv
    | IntRem
    | IntAnd
    | IntOr
    | IntXor
    | IntShl
    | IntShr

type FSharpIntUnaryOp =
    | IntNeg
    | IntAbs

type FSharpIntMinMaxOp =
    | IntMin
    | IntMax

type FSharpBoolUnaryOp =
    | BoolNot

type FSharpFloatBinaryOp =
    | FloatAdd
    | FloatSub
    | FloatMul
    | FloatDiv

type FSharpFloatUnaryOp =
    | FloatNeg

type FSharpFloatUnaryMathOp =
    | FloatMathAbs
    | FloatMathSqrt
    | FloatMathSin
    | FloatMathCos
    | FloatMathTan
    | FloatMathAsin
    | FloatMathAcos
    | FloatMathAtan
    | FloatMathLog
    | FloatMathLog2
    | FloatMathLog10
    | FloatMathExp
    | FloatMathCbrt
    | FloatMathFloor
    | FloatMathCeil
    | FloatMathRound
    | FloatMathTrunc

type FSharpFloatBinaryMathOp =
    | FloatMathPow
    | FloatMathAtan2

type FSharpFloatPredicateOp =
    | FloatIsNaN
    | FloatIsInfinity

type FSharpOp =
    | FSharpIntCompare of Width * isUnsigned:bool * CmpOp
    | FSharpIntBinary of Width * isUnsigned:bool * FSharpIntBinaryOp
    | FSharpIntUnary of Width * isUnsigned:bool * FSharpIntUnaryOp
    | FSharpIntMinMax of Width * isUnsigned:bool * FSharpIntMinMaxOp
    | FSharpBoolUnary of FSharpBoolUnaryOp
    | FSharpIntToFloat64 of Width * isUnsigned:bool
    | FSharpFloatUnary of FSharpFloatUnaryOp
    | FSharpFloatBinary of FSharpFloatBinaryOp
    | FSharpFloatCompare of CmpOp
    | FSharpFloatToInt64
    | FSharpFloatUnaryMath of FSharpFloatUnaryMathOp
    | FSharpFloatBinaryMath of FSharpFloatBinaryMathOp
    | FSharpFloatPredicate of FSharpFloatPredicateOp

type FSharpStringLiteralTestOp =
    | FSharpStringEqLit
    | FSharpStringEqLitValue
    | FSharpStringStartsWithLit
    | FSharpStringEndsWithLit

// ============================================================================
// Builtin names: one per operation, "fsharp_op_..."
// ============================================================================

let private cases<'T> () : 'T list =
    FSharpType.GetUnionCases(typeof<'T>)
    |> Array.map (fun case -> FSharpValue.MakeUnion(case, [||]) :?> 'T)
    |> List.ofArray

let private caseName (value: 'T) =
    let case, _ = FSharpValue.GetUnionFields(value, typeof<'T>)
    case.Name.ToLowerInvariant()

let private widths = [ W8; W16; W32; W64 ]

let private widthName = function
    | W8 -> "w8"
    | W16 -> "w16"
    | W32 -> "w32"
    | W64 -> "w64"

let private signName isUnsigned = if isUnsigned then "u" else "s"

let private nameOf op =
    let int kind width isUnsigned = sprintf "fsharp_op_%s_%s_%s" kind (widthName width) (signName isUnsigned)
    match op with
    | FSharpIntCompare(w, u, cmp) -> int "int_compare" w u + "_" + caseName cmp
    | FSharpIntBinary(w, u, o) -> int "int" w u + "_" + caseName o
    | FSharpIntUnary(w, u, o) -> int "int" w u + "_" + caseName o
    | FSharpIntMinMax(w, u, o) -> int "int" w u + "_" + caseName o
    | FSharpBoolUnary o -> "fsharp_op_" + caseName o
    | FSharpIntToFloat64(w, u) -> int "int_to_float64" w u
    | FSharpFloatUnary o -> "fsharp_op_" + caseName o
    | FSharpFloatBinary o -> "fsharp_op_" + caseName o
    | FSharpFloatCompare cmp -> "fsharp_op_float_compare_" + caseName cmp
    | FSharpFloatToInt64 -> "fsharp_op_float_to_int64"
    | FSharpFloatUnaryMath o -> "fsharp_op_" + caseName o
    | FSharpFloatBinaryMath o -> "fsharp_op_" + caseName o
    | FSharpFloatPredicate o -> "fsharp_op_" + caseName o

/// Every operation.
let all : FSharpOp list =
    let signed = [ false; true ]
    [ for w in widths do
          for u in signed do
              for cmp in cases<CmpOp> () do FSharpIntCompare(w, u, cmp)
              for o in cases<FSharpIntBinaryOp> () do FSharpIntBinary(w, u, o)
              for o in cases<FSharpIntUnaryOp> () do FSharpIntUnary(w, u, o)
              for o in cases<FSharpIntMinMaxOp> () do FSharpIntMinMax(w, u, o)
              FSharpIntToFloat64(w, u)
      for o in cases<FSharpBoolUnaryOp> () do FSharpBoolUnary o
      for o in cases<FSharpFloatUnaryOp> () do FSharpFloatUnary o
      for o in cases<FSharpFloatBinaryOp> () do FSharpFloatBinary o
      for cmp in cases<CmpOp> () do FSharpFloatCompare cmp
      FSharpFloatToInt64
      for o in cases<FSharpFloatUnaryMathOp> () do FSharpFloatUnaryMath o
      for o in cases<FSharpFloatBinaryMathOp> () do FSharpFloatBinaryMath o
      for o in cases<FSharpFloatPredicateOp> () do FSharpFloatPredicate o ]

let private refByOp = Dictionary<FSharpOp, SemanticBuiltinRef>(HashIdentity.Structural)
let private opByName = Dictionary<string, FSharpOp>(System.StringComparer.Ordinal)

do
    for op in all do
        let name = nameOf op
        if opByName.ContainsKey name then failwithf "F# op builtin name '%s' is not unique" name
        opByName.[name] <- op
        refByOp.[op] <- semanticBuiltinRef FSharpSemantics name

/// The SemanticBuiltin of an operation.
let builtinRef (op: FSharpOp) : SemanticBuiltinRef = refByOp.[op]

/// The operation a SemanticBuiltin stands for, if it is one of these.
let tryOfBuiltin (builtin: SemanticBuiltinRef) : FSharpOp option =
    if builtin.Domain <> FSharpSemantics then
        None
    else
        match opByName.TryGetValue builtin.Name with
        | true, op -> Some op
        | false, _ -> None

/// `op` applied to `args`.
let op (op: FSharpOp, args: HL.Expr list) : HL.Expr =
    HL.SemanticBuiltin(builtinRef op, args)

/// An operation built by `op`: the operation and its operands.
let (|FSharpOp|_|) (expr: HL.Expr) =
    match expr with
    | HL.SemanticBuiltin(builtin, args) -> tryOfBuiltin builtin |> Option.map (fun op -> op, args)
    | _ -> None

// ============================================================================
// Lowering to Core
// ============================================================================

let private coreInt n =
    C.ELit n

let private corePrim op args =
    C.EPrim(op, args)

let private coreRawFloatIsNaN bits =
    let exponent =
        corePrim
            (IAnd W64)
            [
                corePrim (IShrU W64) [bits; coreInt 52L]
                coreInt 0x7FFL
            ]
    let mantissa =
        corePrim
            (IAnd W64)
            [
                bits
                coreInt 0x000FFFFFFFFFFFFFL
            ]
    corePrim
        (IAnd W64)
        [
            corePrim (ICmp(W64, Eq)) [exponent; coreInt 0x7FFL]
            corePrim (ICmp(W64, Ne)) [mantissa; coreInt 0L]
        ]

let private coreRawFloatIsInfinity bits =
    let absBits =
        corePrim (IAnd W64) [bits; coreInt 0x7FFFFFFFFFFFFFFFL]
    corePrim (ICmp(W64, Eq)) [absBits; coreInt 0x7FF0000000000000L]

let private fsharpFloatCompareToCore cmp left right =
    let nan =
        corePrim (IOr W64) [coreRawFloatIsNaN left; coreRawFloatIsNaN right]
    let rawCmp =
        C.EIntrinsic(FloatCmp, [left; right])
    let cmpTest =
        match cmp with
        | Lt -> corePrim (ICmp(W64, Lt)) [rawCmp; coreInt 0L]
        | Le -> corePrim (ICmp(W64, Le)) [rawCmp; coreInt 0L]
        | Gt -> corePrim (ICmp(W64, Gt)) [rawCmp; coreInt 0L]
        | Ge -> corePrim (ICmp(W64, Ge)) [rawCmp; coreInt 0L]
        | Eq -> corePrim (ICmp(W64, Eq)) [rawCmp; coreInt 0L]
        | Ne -> corePrim (ICmp(W64, Ne)) [rawCmp; coreInt 0L]
    match cmp with
    | Ne -> corePrim (IOr W64) [nan; cmpTest]
    | _ ->
        let notNan = corePrim (ICmp(W64, Eq)) [nan; coreInt 0L]
        corePrim (IAnd W64) [notNan; cmpTest]

let private fsharpFloatUnaryMathIntrinsic = function
    | FloatMathAbs -> None
    | FloatMathSqrt -> Some FloatSqrt
    | FloatMathSin -> Some FloatSin
    | FloatMathCos -> Some FloatCos
    | FloatMathTan -> Some FloatTan
    | FloatMathAsin -> Some FloatAsin
    | FloatMathAcos -> Some FloatAcos
    | FloatMathAtan -> Some FloatAtan
    | FloatMathLog -> Some FloatLog
    | FloatMathLog2 -> Some FloatLog2
    | FloatMathLog10 -> Some FloatLog10
    | FloatMathExp -> Some FloatExp
    | FloatMathCbrt -> Some FloatCbrt
    | FloatMathFloor -> Some FloatFloor
    | FloatMathCeil -> Some FloatCeil
    | FloatMathRound -> Some FloatNearest
    | FloatMathTrunc -> Some FloatTrunc

let toCore op (args: C.Expr list) : C.Expr =
    match op, args with
    | FSharpIntCompare(width, isUnsigned, cmp), [left; right] ->
        let prim =
            if isUnsigned then ICmpU(width, cmp)
            else ICmp(width, cmp)
        C.EPrim(prim, [left; right])
    | FSharpIntBinary(width, isUnsigned, op), [left; right] ->
        let prim =
            match op with
            | IntAdd -> IAdd width
            | IntSub -> ISub width
            | IntMul -> IMul width
            | IntDiv -> if isUnsigned then IDivU width else IDiv width
            | IntRem -> if isUnsigned then IRemU width else IRem width
            | IntAnd -> IAnd width
            | IntOr -> IOr width
            | IntXor -> IXor width
            | IntShl -> IShl width
            | IntShr -> if isUnsigned then IShrU width else IShr width
        C.EPrim(prim, [left; right])
    | FSharpIntUnary(width, _, op), [value] ->
        match op with
        | IntNeg ->
            corePrim (ISub width) [coreInt 0L; value]
        | IntAbs ->
            let shift =
                match width with
                | W8 -> 7L
                | W16 -> 15L
                | W32 -> 31L
                | W64 -> 63L
            let mask = corePrim (IShr width) [value; coreInt shift]
            corePrim (ISub width) [corePrim (IXor width) [value; mask]; mask]
    | FSharpIntMinMax(width, isUnsigned, op), [left; right] ->
        let cmp =
            match op with
            | IntMin -> Lt
            | IntMax -> Gt
        let comparePrim =
            if isUnsigned then ICmpU(width, cmp)
            else ICmp(width, cmp)
        let cond = corePrim comparePrim [left; right]
        let mask = corePrim (ISub width) [coreInt 0L; cond]
        let inverseMask = corePrim (IXor width) [mask; coreInt -1L]
        corePrim
            (IOr width)
            [
                corePrim (IAnd width) [mask; left]
                corePrim (IAnd width) [inverseMask; right]
            ]
    | FSharpBoolUnary op, [value] ->
        match op with
        | BoolNot ->
            corePrim (ICmp(W64, Eq)) [value; coreInt 0L]
    | FSharpIntToFloat64(_, _), [value] ->
        C.EIntrinsic(FloatFromInt, [value])
    | FSharpFloatUnary op, [value] ->
        match op with
        | FloatNeg ->
            let signBit = corePrim (IShl W64) [coreInt 1L; coreInt 63L]
            corePrim (IXor W64) [value; signBit]
    | FSharpFloatBinary op, [left; right] ->
        let intrinsic =
            match op with
            | FloatAdd -> Intrinsic.FloatAdd
            | FloatSub -> Intrinsic.FloatSub
            | FloatMul -> Intrinsic.FloatMul
            | FloatDiv -> Intrinsic.FloatDiv
        C.EIntrinsic(intrinsic, [left; right])
    | FSharpFloatCompare cmp, [left; right] ->
        fsharpFloatCompareToCore cmp left right
    | FSharpFloatToInt64, [value] ->
        C.EIntrinsic(FloatToInt, [value])
    | FSharpFloatUnaryMath op, [value] ->
        match fsharpFloatUnaryMathIntrinsic op with
        | Some intrinsic -> C.EIntrinsic(intrinsic, [value])
        | None -> corePrim (IAnd W64) [value; coreInt 0x7FFFFFFFFFFFFFFFL]
    | FSharpFloatBinaryMath op, [left; right] ->
        let intrinsic =
            match op with
            | FloatMathPow -> FloatPow
            | FloatMathAtan2 -> FloatAtan2
        C.EIntrinsic(intrinsic, [left; right])
    | FSharpFloatPredicate op, [value] ->
        match op with
        | FloatIsNaN -> coreRawFloatIsNaN value
        | FloatIsInfinity -> coreRawFloatIsInfinity value
    | _ ->
        failwithf "Unsupported HighLang FSharpOp lowering: %A with %d args" op args.Length

/// HLToCore's lowering of these builtins: machine ops and intrinsics over the converted operands.
let coreLowering (builtin: SemanticBuiltinRef) (args: C.Expr list) : C.Expr option =
    tryOfBuiltin builtin |> Option.map (fun op -> toCore op args)
