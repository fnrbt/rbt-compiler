/// Nesting-aware syntactic optimization passes over hierarchical CPS (`CpsExpr`).
///
/// Exploits lexical nesting directly — no CFG reconstruction or dominator trees:
///   1. `sccpGvnPass`: constant folding, algebraic identities, scoped GVN/CSE,
///      lexical relational/range tracking, BCE, and branch folding.
///   2. `licmPass`: hoists loop-invariant pure ops and unaliased loads directly
///      into the lexical preheader above recursive `CpsLetCont` loops.
///   3. `lsrPass`: adds derived integer induction parameters to recursive
///      `CpsLetCont` loops to replace `i * stride` / `i << shift` with `off + step*stride`.
///   4. `sinkPass`: sinks pure total bindings used in only one arm of an adjacent
///      `CpsIf*` into that arm (syntactic live-range splitting).
///
/// All passes are stack-safe over arbitrarily deep linear `CpsLet*` spines.
module Js.IR.CpsPasses

open System.Collections.Generic
open Js.IR.Ident
open Js.IR.Types
open Js.IR.CpsConvert

// ============================================================================
// Stats
// ============================================================================

type GvnStats = {
    ConstantsFolded: int64
    ExprsSimplified: int64
    GvnHits: int64
    MemGvnHits: int64
    BceFolded: int64
    BranchesFolded: int64
}

type LicmStats = {
    Hoisted: int64
    LoopsTransformed: int64
}

type LsrStats = {
    Reduced: int64
    LoopsTransformed: int64
}

type SinkStats = {
    Sunk: int64
}

let emptyGvnStats =
    { ConstantsFolded = 0L; ExprsSimplified = 0L; GvnHits = 0L; MemGvnHits = 0L; BceFolded = 0L; BranchesFolded = 0L }

let emptyLicmStats = { Hoisted = 0L; LoopsTransformed = 0L }
let emptyLsrStats = { Reduced = 0L; LoopsTransformed = 0L }
let emptySinkStats = { Sunk = 0L }

// ============================================================================
// Purity, kind compatibility, and value helpers
// ============================================================================

let private kindsCompatibleForAlias (binder: Ident) (rhs: Ident) : bool =
    match binder.Kind, rhs.Kind with
    | ValueSome a, ValueSome b -> a = b
    | ValueNone, ValueNone -> true
    | _ -> false

let private isImmutableLengthBuiltin (name: string) : bool =
    match name with
    | "fsharp_string_length"
    | "fsharp_array_length"
    | "fsharp_bytes_length"
    | "str_len"
    | "arr_len_smi" -> true
    | _ -> false

let isPureTotalPrim (prim: CpsPrim) : bool =
    match prim with
    | CpsOp op -> Op.isTotal op
    | CpsIntrinsic intr ->
        match intr with
        | FloatAdd | FloatSub | FloatMul | FloatFromInt
        | Float32Add | Float32Sub | Float32Mul | Float32FromInt
        | Float32ToFloat64 | Float64ToFloat32
        | FloatCeil | FloatFloor | FloatTrunc | FloatNearest
        | FloatMin | FloatMax
        | Float32Ceil | Float32Floor | Float32Trunc | Float32Nearest
        | Float32Min | Float32Max
        | FloatCmp | Float32Cmp
        | IClz _ | ICtz _ | IPopcnt _ | IRotl _ | IRotr _
        | SymbolAddress _ -> true
        | _ -> false
    | CpsJsOp _
    | CpsBuiltin _
    | CpsSemanticBuiltin _ -> false

let isPureValueCsePrim (prim: CpsPrim) : bool =
    if isPureTotalPrim prim then true
    else
        match prim with
        | CpsSemanticBuiltin { Name = "HeapBase" }
        | CpsBuiltin "HeapBase" -> true
        | CpsOp (IDiv _ | IDivU _ | IRem _ | IRemU _) -> true
        | CpsIntrinsic (FloatDiv | FloatSqrt | Float32Div | Float32Sqrt | FloatToInt | Float32ToInt) -> true
        | CpsSemanticBuiltin b -> isImmutableLengthBuiltin b.Name
        | CpsBuiltin name -> isImmutableLengthBuiltin name
        | _ -> false

let isCsePurePrim (prim: CpsPrim) : bool =
    if isPureValueCsePrim prim then true
    else
        match prim with
        | CpsSemanticBuiltin b -> BuiltinMetadata.isLinearCseBuiltinName b.Name
        | CpsBuiltin name -> BuiltinMetadata.isLinearCseBuiltinName name
        | _ -> false

let private isMemReadCsePrim (prim: CpsPrim) : bool =
    not (isPureValueCsePrim prim) && isCsePurePrim prim

let private primName (prim: CpsPrim) : string option =
    match prim with
    | CpsSemanticBuiltin b -> Some b.Name
    | CpsBuiltin name -> Some name
    | _ -> None

let private isRawAddrIdent (id: Ident) : bool =
    match id.Kind with
    | ValueSome ValueKind.RawAddr -> true
    | _ -> false

let private isSafeIntIdent (id: Ident) : bool =
    match id.Kind with
    | ValueSome ValueKind.Int | ValueNone -> true
    | _ -> false

let private iterValVar (f: Ident -> unit) (v: CpsValue) =
    match v with
    | CpsVar id -> f id
    | CpsConst _ -> ()

let private iterValsVars (f: Ident -> unit) (vs: CpsValue list) =
    for v in vs do iterValVar f v

let private mapVals (f: CpsValue -> CpsValue) (vs: CpsValue list) : CpsValue list * bool =
    let mutable changed = false
    let acc = ResizeArray<CpsValue>(vs.Length)
    for v in vs do
        let v' = f v
        if not (obj.ReferenceEquals(v', v)) && v' <> v then changed <- true
        acc.Add v'
    if changed then List.ofSeq acc, true else vs, false

let private sameValue (a: CpsValue) (b: CpsValue) : bool =
    match a, b with
    | CpsConst x, CpsConst y -> x = y
    | CpsVar x, CpsVar y -> x = y
    | _ -> false

// ============================================================================
// Width-aware integer constant folding & algebraic identities
// ============================================================================

let private maskUnsigned (w: Width) (x: int64) : uint64 =
    match w with
    | W8 -> uint64 (byte x)
    | W16 -> uint64 (uint16 x)
    | W32 -> uint64 (uint32 x)
    | W64 -> uint64 x

let private maskSigned (w: Width) (x: int64) : int64 =
    match w with
    | W8 -> int64 (sbyte x)
    | W16 -> int64 (int16 x)
    | W32 -> int64 (int32 x)
    | W64 -> x

let private normalizeInt (w: Width) (x: int64) : int64 =
    match w with
    | W8 -> int64 (sbyte x)
    | W16 -> int64 (int16 x)
    | W32 -> int64 (int32 x)
    | W64 -> x

let private shiftMask (w: Width) : int =
    match w with
    | W8 -> 7
    | W16 -> 15
    | W32 -> 31
    | W64 -> 63

let private evalCmp (cmp: CmpOp) (a: int64) (b: int64) : int64 =
    let ok =
        match cmp with
        | Eq -> a = b
        | Ne -> a <> b
        | Lt -> a < b
        | Le -> a <= b
        | Gt -> a > b
        | Ge -> a >= b
    if ok then 1L else 0L

let private evalCmpU (cmp: CmpOp) (a: uint64) (b: uint64) : int64 =
    let ok =
        match cmp with
        | Eq -> a = b
        | Ne -> a <> b
        | Lt -> a < b
        | Le -> a <= b
        | Gt -> a > b
        | Ge -> a >= b
    if ok then 1L else 0L

let private tryFoldOp (op: Op) (a: int64) (b: int64) : int64 option =
    match op with
    | IAdd w -> Some (normalizeInt w (a + b))
    | ISub w -> Some (normalizeInt w (a - b))
    | IMul w -> Some (normalizeInt w (a * b))
    | IAnd w -> Some (int64 (maskUnsigned w a &&& maskUnsigned w b) |> normalizeInt w)
    | IOr w -> Some (int64 (maskUnsigned w a ||| maskUnsigned w b) |> normalizeInt w)
    | IXor w -> Some (int64 (maskUnsigned w a ^^^ maskUnsigned w b) |> normalizeInt w)
    | IShl w ->
        let sh = int b &&& shiftMask w
        Some (normalizeInt w (a <<< sh))
    | IShr w ->
        let sh = int b &&& shiftMask w
        Some (normalizeInt w (maskSigned w a >>> sh))
    | IShrU w ->
        let sh = int b &&& shiftMask w
        Some (normalizeInt w (int64 (maskUnsigned w a >>> sh)))
    | IDiv w ->
        let bs = maskSigned w b
        let as' = maskSigned w a
        if bs = 0L then None
        elif w = W64 && as' = System.Int64.MinValue && bs = -1L then None
        elif w = W32 && as' = int64 System.Int32.MinValue && bs = -1L then None
        elif w = W16 && as' = int64 System.Int16.MinValue && bs = -1L then None
        elif w = W8 && as' = int64 System.SByte.MinValue && bs = -1L then None
        else Some (normalizeInt w (as' / bs))
    | IRem w ->
        let bs = maskSigned w b
        let as' = maskSigned w a
        if bs = 0L then None
        elif w = W64 && as' = System.Int64.MinValue && bs = -1L then None
        elif w = W32 && as' = int64 System.Int32.MinValue && bs = -1L then None
        elif w = W16 && as' = int64 System.Int16.MinValue && bs = -1L then None
        elif w = W8 && as' = int64 System.SByte.MinValue && bs = -1L then None
        else Some (normalizeInt w (as' % bs))
    | IDivU w ->
        let bu = maskUnsigned w b
        if bu = 0UL then None
        else Some (normalizeInt w (int64 (maskUnsigned w a / bu)))
    | IRemU w ->
        let bu = maskUnsigned w b
        if bu = 0UL then None
        else Some (normalizeInt w (int64 (maskUnsigned w a % bu)))
    | ICmp (w, cmp) -> Some (evalCmp cmp (maskSigned w a) (maskSigned w b))
    | ICmpU (w, cmp) -> Some (evalCmpU cmp (maskUnsigned w a) (maskUnsigned w b))

let private trySimplifyOp (op: Op) (a: CpsValue) (b: CpsValue) : CpsValue option =
    match op, a, b with
    // Width-universal identities
    | ISub _, x, y when sameValue x y -> Some (CpsConst 0L)
    | IXor _, x, y when sameValue x y -> Some (CpsConst 0L)
    | IMul _, _, CpsConst 0L -> Some (CpsConst 0L)
    | IMul _, CpsConst 0L, _ -> Some (CpsConst 0L)
    | IAnd _, _, CpsConst 0L -> Some (CpsConst 0L)
    | IAnd _, CpsConst 0L, _ -> Some (CpsConst 0L)
    | ICmp (_, Eq), x, y when sameValue x y -> Some (CpsConst 1L)
    | ICmp (_, Ne), x, y when sameValue x y -> Some (CpsConst 0L)
    | ICmp (_, Lt), x, y when sameValue x y -> Some (CpsConst 0L)
    | ICmp (_, Le), x, y when sameValue x y -> Some (CpsConst 1L)
    | ICmp (_, Gt), x, y when sameValue x y -> Some (CpsConst 0L)
    | ICmp (_, Ge), x, y when sameValue x y -> Some (CpsConst 1L)
    | ICmpU (_, Eq), x, y when sameValue x y -> Some (CpsConst 1L)
    | ICmpU (_, Ne), x, y when sameValue x y -> Some (CpsConst 0L)
    | ICmpU (_, Lt), x, y when sameValue x y -> Some (CpsConst 0L)
    | ICmpU (_, Le), x, y when sameValue x y -> Some (CpsConst 1L)
    | ICmpU (_, Gt), x, y when sameValue x y -> Some (CpsConst 0L)
    | ICmpU (_, Ge), x, y when sameValue x y -> Some (CpsConst 1L)
    // Full-width W64 neutral identities (avoid dropping narrowing on W8/W16/W32)
    | IAdd W64, x, CpsConst 0L -> Some x
    | IAdd W64, CpsConst 0L, x -> Some x
    | ISub W64, x, CpsConst 0L -> Some x
    | IMul W64, x, CpsConst 1L -> Some x
    | IMul W64, CpsConst 1L, x -> Some x
    | IOr W64, x, CpsConst 0L -> Some x
    | IOr W64, CpsConst 0L, x -> Some x
    | IXor W64, x, CpsConst 0L -> Some x
    | IXor W64, CpsConst 0L, x -> Some x
    | IAnd W64, x, CpsConst -1L -> Some x
    | IAnd W64, CpsConst -1L, x -> Some x
    | IShl W64, x, CpsConst 0L -> Some x
    | IShr W64, x, CpsConst 0L -> Some x
    | IShrU W64, x, CpsConst 0L -> Some x
    | IDiv W64, x, CpsConst 1L -> Some x
    | IDivU W64, x, CpsConst 1L -> Some x
    | _ -> None

let private isCommutativeOp = function
    | IAdd _ | IMul _ | IAnd _ | IOr _ | IXor _
    | ICmp (_, (Eq | Ne)) | ICmpU (_, (Eq | Ne)) -> true
    | _ -> false

let private canonicalPair (a: CpsValue) (b: CpsValue) : CpsValue * CpsValue =
    match a, b with
    | CpsConst _, CpsVar _ -> b, a
    | CpsVar x, CpsVar y when compare x y > 0 -> b, a
    | _ -> a, b

// ============================================================================
// Pass 1: Scoped GVN + Constant Folding + Lexical Range/BCE + Branch Folding
// ============================================================================

[<StructuralEquality; StructuralComparison>]
type private GvnValue =
    | GConst of int64
    | GVar of Ident

let private toGvnValue = function
    | CpsConst c -> GConst c
    | CpsVar v -> GVar v

type private PureGvnKey =
    | KOp of Op * GvnValue * GvnValue
    | KIntr of Intrinsic * GvnValue list
    | KBuiltin of string * GvnValue list

type private MemGvnKey =
    | KLoad of Width * LoadKind * GvnValue
    | KLoadBox of GvnValue
    | KMemBuiltin of string * GvnValue list

type private CmpFact = {
    Width: Width
    Unsigned: bool
    Cmp: CmpOp
    Lhs: CpsValue
    Rhs: CpsValue
}

let private negateCmp = function
    | Eq -> Ne
    | Ne -> Eq
    | Lt -> Ge
    | Le -> Gt
    | Gt -> Le
    | Ge -> Lt

[<Struct; StructuralEquality; StructuralComparison>]
type private RelFact =
    | RNonNeg of wNonNeg: Width * vNonNeg: Ident
    | RLt of wLt: Width * aLt: GvnValue * bLt: GvnValue
    | RLe of wLe: Width * aLe: GvnValue * bLe: GvnValue
    | RULt of wULt: Width * aULt: GvnValue * bULt: GvnValue
    | RULe of wULe: Width * aULe: GvnValue * bULe: GvnValue
    | REq of wEq: Width * aEq: GvnValue * bEq: GvnValue
    | RNe of wNe: Width * aNe: GvnValue * bNe: GvnValue

type private GvnEnv = {
    Aliases: Map<Ident, CpsValue>
    PureGvn: Map<PureGvnKey, Ident>
    MemGvn: Map<MemGvnKey, Ident>
    CmpDefs: Map<Ident, CmpFact>
    Facts: Set<RelFact>
    TrueGuards: Set<Ident>
}

let private emptyGvnEnv =
    { Aliases = Map.empty
      PureGvn = Map.empty
      MemGvn = Map.empty
      CmpDefs = Map.empty
      Facts = Set.empty
      TrueGuards = Set.empty }

let private clearMemGvn (env: GvnEnv) =
    if env.MemGvn.IsEmpty then env else { env with MemGvn = Map.empty }

let private resolveValue (aliases: Map<Ident, CpsValue>) (v: CpsValue) : CpsValue =
    match v with
    | CpsConst _ -> v
    | CpsVar id ->
        let mutable cur = id
        let mutable result = v
        let mutable steps = 0
        let mutable keepGoing = true
        while keepGoing && steps < 16 do
            match Map.tryFind cur aliases with
            | Some (CpsConst _ as c) ->
                result <- c
                keepGoing <- false
            | Some (CpsVar next) when next <> cur ->
                cur <- next
                result <- CpsVar next
                steps <- steps + 1
            | _ -> keepGoing <- false
        result

let private isNonNeg (facts: Set<RelFact>) (w: Width) (v: CpsValue) : bool =
    match v with
    | CpsConst c -> maskSigned w c >= 0L
    | CpsVar x -> Set.contains (RNonNeg(w, x)) facts

let private recordCmpFact (facts: Set<RelFact>) (fact: CmpFact) : Set<RelFact> =
    let ga = toGvnValue fact.Lhs
    let gb = toGvnValue fact.Rhs
    let w = fact.Width
    let mutable s = facts
    if not fact.Unsigned then
        match fact.Cmp with
        | Lt ->
            s <- Set.add (RLt(w, ga, gb)) s
            if isNonNeg facts w fact.Lhs then
                match fact.Rhs with
                | CpsVar bVar -> s <- Set.add (RNonNeg(w, bVar)) s
                | _ -> ()
        | Le ->
            s <- Set.add (RLe(w, ga, gb)) s
            if isNonNeg facts w fact.Lhs then
                match fact.Rhs with
                | CpsVar bVar -> s <- Set.add (RNonNeg(w, bVar)) s
                | _ -> ()
        | Gt ->
            s <- Set.add (RLt(w, gb, ga)) s
            if isNonNeg facts w fact.Rhs then
                match fact.Lhs with
                | CpsVar aVar -> s <- Set.add (RNonNeg(w, aVar)) s
                | _ -> ()
        | Ge ->
            s <- Set.add (RLe(w, gb, ga)) s
            match fact.Lhs, fact.Rhs with
            | CpsVar x, CpsConst 0L -> s <- Set.add (RNonNeg(w, x)) s
            | CpsVar aVar, _ when isNonNeg facts w fact.Rhs -> s <- Set.add (RNonNeg(w, aVar)) s
            | _ -> ()
        | Eq ->
            s <- Set.add (REq(w, ga, gb)) s
            match fact.Lhs, fact.Rhs with
            | CpsVar x, CpsConst c when maskSigned w c >= 0L -> s <- Set.add (RNonNeg(w, x)) s
            | CpsConst c, CpsVar x when maskSigned w c >= 0L -> s <- Set.add (RNonNeg(w, x)) s
            | _ -> ()
        | Ne ->
            s <- Set.add (RNe(w, ga, gb)) s
    else
        match fact.Cmp with
        | Lt -> s <- Set.add (RULt(w, ga, gb)) s
        | Le -> s <- Set.add (RULe(w, ga, gb)) s
        | Gt -> s <- Set.add (RULt(w, gb, ga)) s
        | Ge -> s <- Set.add (RULe(w, gb, ga)) s
        | Eq -> s <- Set.add (REq(w, ga, gb)) s
        | Ne -> s <- Set.add (RNe(w, ga, gb)) s
    s

let private tryFoldCmpWithFacts (facts: Set<RelFact>) (op: Op) (a: CpsValue) (b: CpsValue) : int64 option =
    if facts.IsEmpty then None
    else
        let ga = toGvnValue a
        let gb = toGvnValue b
        match op with
        | ICmp (w, cmp) ->
            let ltAB = Set.contains (RLt(w, ga, gb)) facts
            let ltBA = Set.contains (RLt(w, gb, ga)) facts
            let leAB = Set.contains (RLe(w, ga, gb)) facts
            let leBA = Set.contains (RLe(w, gb, ga)) facts
            let eqAB = Set.contains (REq(w, ga, gb)) facts || Set.contains (REq(w, gb, ga)) facts
            let neAB = Set.contains (RNe(w, ga, gb)) facts || Set.contains (RNe(w, gb, ga)) facts
            let nonNegA = isNonNeg facts w a
            match cmp with
            | Lt ->
                if ltAB then Some 1L
                elif leBA || eqAB || (b = CpsConst 0L && nonNegA) then Some 0L
                else None
            | Le ->
                if ltAB || leAB || eqAB then Some 1L
                elif ltBA then Some 0L
                else None
            | Gt ->
                if ltBA then Some 1L
                elif leAB || eqAB then Some 0L
                else None
            | Ge ->
                if ltBA || leBA || eqAB || (b = CpsConst 0L && nonNegA) then Some 1L
                elif ltAB then Some 0L
                else None
            | Eq ->
                if eqAB then Some 1L
                elif ltAB || ltBA || neAB then Some 0L
                else None
            | Ne ->
                if ltAB || ltBA || neAB then Some 1L
                elif eqAB then Some 0L
                else None
        | ICmpU (w, cmp) ->
            let nonNegA = isNonNeg facts w a
            let nonNegB = isNonNeg facts w b
            let sLtAB = Set.contains (RLt(w, ga, gb)) facts
            let sLeAB = Set.contains (RLe(w, ga, gb)) facts
            let uLtAB = Set.contains (RULt(w, ga, gb)) facts || (nonNegA && sLtAB)
            let uLeAB = Set.contains (RULe(w, ga, gb)) facts || (nonNegA && sLeAB)
            let uLtBA = Set.contains (RULt(w, gb, ga)) facts || (nonNegA && nonNegB && Set.contains (RLt(w, gb, ga)) facts)
            let eqAB = Set.contains (REq(w, ga, gb)) facts || Set.contains (REq(w, gb, ga)) facts
            let neAB = Set.contains (RNe(w, ga, gb)) facts || Set.contains (RNe(w, gb, ga)) facts
            match cmp with
            | Lt ->
                if uLtAB then Some 1L
                elif eqAB then Some 0L
                else None
            | Le ->
                if uLtAB || uLeAB || eqAB then Some 1L
                elif uLtBA then Some 0L
                else None
            | Gt ->
                if uLtBA then Some 1L
                elif uLeAB || eqAB then Some 0L
                else None
            | Ge ->
                if uLtBA || eqAB then Some 1L
                elif uLtAB then Some 0L
                else None
            | Eq ->
                if eqAB then Some 1L
                elif uLtAB || uLtBA || neAB then Some 0L
                else None
            | Ne ->
                if uLtAB || uLtBA || neAB then Some 1L
                elif eqAB then Some 0L
                else None
        | _ -> None

type private SpineFrame =
    | FLetVal of orig: CpsExpr * v: Ident * rhs: CpsValue
    | FLetPrim of orig: CpsExpr * v: Ident * prim: CpsPrim * args: CpsValue list
    | FLetLoad of orig: CpsExpr * v: Ident * width: Width * kind: LoadKind * ptr: CpsValue
    | FStore of orig: CpsExpr * width: Width * ptr: CpsValue * value: CpsValue
    | FLetAllocBox of orig: CpsExpr * v: Ident * init: CpsValue
    | FLetLoadBox of orig: CpsExpr * v: Ident * box: CpsValue
    | FStoreBox of orig: CpsExpr * box: CpsValue * value: CpsValue
    | FLetMakeClosure of orig: CpsExpr * v: Ident * fn: Ident * caps: CpsValue list
    | FLetEnvGet of orig: CpsExpr * v: Ident * slot: int
    | FLetJsPropGet of orig: CpsExpr * v: Ident * obj: CpsValue * prop: string
    | FJsPropSet of orig: CpsExpr * obj: CpsValue * prop: string * value: CpsValue
    | FLetJsPropGetDyn of orig: CpsExpr * v: Ident * obj: CpsValue * key: CpsValue
    | FJsPropSetDyn of orig: CpsExpr * obj: CpsValue * key: CpsValue * value: CpsValue
    | FLetJsNewArray of orig: CpsExpr * v: Ident * elems: CpsValue list
    | FLetFuncAddr of orig: CpsExpr * v: Ident * fn: Ident
    | FLetICGet of orig: CpsExpr * v: Ident * obj: CpsValue * propHash: int64 * icDataAddr: int64
    | FPushCatch of orig: CpsExpr * handler: Ident
    | FPopCatch of orig: CpsExpr
    | FGuard of orig: CpsExpr * cond: CpsValue * siteId: int * liveArgs: CpsValue list

let private rebuildSpineFlag (frames: ResizeArray<struct (SpineFrame * bool)>) (tail: CpsExpr) (tailChanged: bool) : CpsExpr * bool =
    let mutable acc = tail
    let mutable anyChanged = tailChanged
    let mutable i = frames.Count - 1
    while i >= 0 do
        let struct (fr, selfChanged) = frames.[i]
        i <- i - 1
        if selfChanged then anyChanged <- true
        if not anyChanged then
            match fr with
            | FLetVal (orig, _, _)
            | FLetPrim (orig, _, _, _)
            | FLetLoad (orig, _, _, _, _)
            | FStore (orig, _, _, _)
            | FLetAllocBox (orig, _, _)
            | FLetLoadBox (orig, _, _)
            | FStoreBox (orig, _, _)
            | FLetMakeClosure (orig, _, _, _)
            | FLetEnvGet (orig, _, _)
            | FLetJsPropGet (orig, _, _, _)
            | FJsPropSet (orig, _, _, _)
            | FLetJsPropGetDyn (orig, _, _, _)
            | FJsPropSetDyn (orig, _, _, _)
            | FLetJsNewArray (orig, _, _)
            | FLetFuncAddr (orig, _, _)
            | FLetICGet (orig, _, _, _, _)
            | FPushCatch (orig, _)
            | FPopCatch orig
            | FGuard (orig, _, _, _) -> acc <- orig
        else
            match fr with
            | FLetVal (_, v, rhs) -> acc <- CpsLetVal(v, rhs, acc)
            | FLetPrim (_, v, prim, args) -> acc <- CpsLetPrim(v, prim, args, acc)
            | FLetLoad (_, v, w, k, ptr) -> acc <- CpsLetLoad(v, w, k, ptr, acc)
            | FStore (_, w, ptr, value) -> acc <- CpsStore(w, ptr, value, acc)
            | FLetAllocBox (_, v, init) -> acc <- CpsLetAllocBox(v, init, acc)
            | FLetLoadBox (_, v, box) -> acc <- CpsLetLoadBox(v, box, acc)
            | FStoreBox (_, box, value) -> acc <- CpsStoreBox(box, value, acc)
            | FLetMakeClosure (_, v, fn, caps) -> acc <- CpsLetMakeClosure(v, fn, caps, acc)
            | FLetEnvGet (_, v, slot) -> acc <- CpsLetEnvGet(v, slot, acc)
            | FLetJsPropGet (_, v, obj, prop) -> acc <- CpsLetJsPropGet(v, obj, prop, acc)
            | FJsPropSet (_, obj, prop, value) -> acc <- CpsJsPropSet(obj, prop, value, acc)
            | FLetJsPropGetDyn (_, v, obj, key) -> acc <- CpsLetJsPropGetDyn(v, obj, key, acc)
            | FJsPropSetDyn (_, obj, key, value) -> acc <- CpsJsPropSetDyn(obj, key, value, acc)
            | FLetJsNewArray (_, v, elems) -> acc <- CpsLetJsNewArray(v, elems, acc)
            | FLetFuncAddr (_, v, fn) -> acc <- CpsLetFuncAddr(v, fn, acc)
            | FLetICGet (_, v, obj, ph, addr) -> acc <- CpsLetICGet(v, obj, ph, addr, acc)
            | FPushCatch (_, h) -> acc <- CpsPushCatch(h, acc)
            | FPopCatch _ -> acc <- CpsPopCatch acc
            | FGuard (_, cond, siteId, liveArgs) -> acc <- CpsGuard(cond, siteId, liveArgs, acc)
    acc, anyChanged

let sccpGvnPass (program: CpsProgram) : CpsProgram * GvnStats =
    let mutable constantsFolded = 0L
    let mutable exprsSimplified = 0L
    let mutable gvnHits = 0L
    let mutable memGvnHits = 0L
    let mutable bceFolded = 0L
    let mutable branchesFolded = 0L

    let rec walk (env0: GvnEnv) (root: CpsExpr) : CpsExpr * bool =
        let frames = ResizeArray<struct (SpineFrame * bool)>()
        let mutable env = env0
        let mutable cur = root
        let mutable spinning = true

        let resV (v: CpsValue) = resolveValue env.Aliases v
        let resVs (vs: CpsValue list) = mapVals resV vs

        while spinning do
            match cur with
            | CpsLetVal (v, rhs, body) ->
                let rhs' = resV rhs
                let changed = not (sameValue rhs' rhs)
                frames.Add(struct (FLetVal(cur, v, rhs'), changed))
                match rhs' with
                | CpsConst _ ->
                    env <- { env with Aliases = Map.add v rhs' env.Aliases }
                | CpsVar u when u <> v && kindsCompatibleForAlias v u ->
                    env <- { env with Aliases = Map.add v rhs' env.Aliases }
                | _ -> ()
                cur <- body

            | CpsLetPrim (v, prim, args, body) ->
                let args', argsChanged = resVs args
                match prim, args' with
                | CpsOp op, [a; b] ->
                    let foldedConst =
                        match a, b with
                        | CpsConst ca, CpsConst cb -> tryFoldOp op ca cb
                        | _ -> None
                    match foldedConst with
                    | Some c ->
                        constantsFolded <- constantsFolded + 1L
                        frames.Add(struct (FLetVal(cur, v, CpsConst c), true))
                        env <- { env with Aliases = Map.add v (CpsConst c) env.Aliases }
                        cur <- body
                    | None ->
                        match tryFoldCmpWithFacts env.Facts op a b with
                        | Some c ->
                            bceFolded <- bceFolded + 1L
                            frames.Add(struct (FLetVal(cur, v, CpsConst c), true))
                            env <- { env with Aliases = Map.add v (CpsConst c) env.Aliases }
                            cur <- body
                        | None ->
                            match trySimplifyOp op a b with
                            | Some simp ->
                                exprsSimplified <- exprsSimplified + 1L
                                frames.Add(struct (FLetVal(cur, v, simp), true))
                                match simp with
                                | CpsConst _ ->
                                    env <- { env with Aliases = Map.add v simp env.Aliases }
                                | CpsVar u when u <> v && kindsCompatibleForAlias v u ->
                                    env <- { env with Aliases = Map.add v simp env.Aliases }
                                | _ -> ()
                                cur <- body
                            | None ->
                                let ka, kb = if isCommutativeOp op then canonicalPair a b else a, b
                                let key = KOp(op, toGvnValue ka, toGvnValue kb)
                                match Map.tryFind key env.PureGvn with
                                | Some existing when kindsCompatibleForAlias v existing ->
                                    gvnHits <- gvnHits + 1L
                                    frames.Add(struct (FLetVal(cur, v, CpsVar existing), true))
                                    env <- { env with Aliases = Map.add v (CpsVar existing) env.Aliases }
                                    cur <- body
                                | _ ->
                                    frames.Add(struct (FLetPrim(cur, v, prim, args'), argsChanged))
                                    let pure' = Map.add key v env.PureGvn
                                    let cmp' =
                                        match op with
                                        | ICmp (w, cmp) ->
                                            Map.add v { Width = w; Unsigned = false; Cmp = cmp; Lhs = a; Rhs = b } env.CmpDefs
                                        | ICmpU (w, cmp) ->
                                            Map.add v { Width = w; Unsigned = true; Cmp = cmp; Lhs = a; Rhs = b } env.CmpDefs
                                        | _ -> env.CmpDefs
                                    env <- { env with PureGvn = pure'; CmpDefs = cmp' }
                                    cur <- body
                | CpsIntrinsic intr, _ when isPureValueCsePrim prim ->
                    let gargs = args' |> List.map toGvnValue
                    let key = KIntr(intr, gargs)
                    match Map.tryFind key env.PureGvn with
                    | Some existing when kindsCompatibleForAlias v existing ->
                        gvnHits <- gvnHits + 1L
                        frames.Add(struct (FLetVal(cur, v, CpsVar existing), true))
                        env <- { env with Aliases = Map.add v (CpsVar existing) env.Aliases }
                        cur <- body
                    | _ ->
                        frames.Add(struct (FLetPrim(cur, v, prim, args'), argsChanged))
                        env <- { env with PureGvn = Map.add key v env.PureGvn }
                        cur <- body
                | _ when isPureValueCsePrim prim ->
                    match primName prim with
                    | Some name ->
                        let key = KBuiltin(name, args' |> List.map toGvnValue)
                        match Map.tryFind key env.PureGvn with
                        | Some existing when kindsCompatibleForAlias v existing ->
                            gvnHits <- gvnHits + 1L
                            frames.Add(struct (FLetVal(cur, v, CpsVar existing), true))
                            env <- { env with Aliases = Map.add v (CpsVar existing) env.Aliases }
                            cur <- body
                        | _ ->
                            frames.Add(struct (FLetPrim(cur, v, prim, args'), argsChanged))
                            let facts' =
                                match BuiltinMetadata.tryIntegerResultRange name with
                                | Some (BuiltinMetadata.UnsignedIntegerResult _) ->
                                    Set.add (RNonNeg(W64, v)) (Set.add (RNonNeg(W32, v)) env.Facts)
                                | None -> env.Facts
                            env <- { env with PureGvn = Map.add key v env.PureGvn; Facts = facts' }
                            cur <- body
                    | None ->
                        frames.Add(struct (FLetPrim(cur, v, prim, args'), argsChanged))
                        cur <- body
                | _ when isMemReadCsePrim prim ->
                    match primName prim with
                    | Some name ->
                        let key = KMemBuiltin(name, args' |> List.map toGvnValue)
                        match Map.tryFind key env.MemGvn with
                        | Some existing when kindsCompatibleForAlias v existing ->
                            memGvnHits <- memGvnHits + 1L
                            frames.Add(struct (FLetVal(cur, v, CpsVar existing), true))
                            env <- { env with Aliases = Map.add v (CpsVar existing) env.Aliases }
                            cur <- body
                        | _ ->
                            frames.Add(struct (FLetPrim(cur, v, prim, args'), argsChanged))
                            let facts' =
                                match BuiltinMetadata.tryIntegerResultRange name with
                                | Some (BuiltinMetadata.UnsignedIntegerResult _) ->
                                    Set.add (RNonNeg(W64, v)) (Set.add (RNonNeg(W32, v)) env.Facts)
                                | None -> env.Facts
                            env <- { env with MemGvn = Map.add key v env.MemGvn; Facts = facts' }
                            cur <- body
                    | None ->
                        frames.Add(struct (FLetPrim(cur, v, prim, args'), argsChanged))
                        env <- clearMemGvn env
                        cur <- body
                | _ ->
                    // Impure / unknown primitive: invalidate memory GVN (keep pure GVN).
                    frames.Add(struct (FLetPrim(cur, v, prim, args'), argsChanged))
                    let env' = clearMemGvn env
                    let env'' =
                        match primName prim with
                        | Some name ->
                            match BuiltinMetadata.tryIntegerResultRange name with
                            | Some (BuiltinMetadata.UnsignedIntegerResult _) ->
                                { env' with Facts = Set.add (RNonNeg(W64, v)) (Set.add (RNonNeg(W32, v)) env'.Facts) }
                            | None -> env'
                        | None -> env'
                    env <- env''
                    cur <- body

            | CpsLetLoad (v, w, kind, ptr, body) ->
                let ptr' = resV ptr
                let changed = not (sameValue ptr' ptr)
                let key = KLoad(w, kind, toGvnValue ptr')
                match Map.tryFind key env.MemGvn with
                | Some existing when kindsCompatibleForAlias v existing ->
                    memGvnHits <- memGvnHits + 1L
                    frames.Add(struct (FLetVal(cur, v, CpsVar existing), true))
                    env <- { env with Aliases = Map.add v (CpsVar existing) env.Aliases }
                | _ ->
                    frames.Add(struct (FLetLoad(cur, v, w, kind, ptr'), changed))
                    // Do not cache RawAddr loads across anything risky, though MemGvn clears on calls/stores.
                    env <- { env with MemGvn = Map.add key v env.MemGvn }
                cur <- body

            | CpsStore (w, ptr, value, body) ->
                let ptr' = resV ptr
                let value' = resV value
                let changed = not (sameValue ptr' ptr) || not (sameValue value' value)
                frames.Add(struct (FStore(cur, w, ptr', value'), changed))
                env <- clearMemGvn env
                cur <- body

            | CpsLetAllocBox (v, init, body) ->
                let init' = resV init
                frames.Add(struct (FLetAllocBox(cur, v, init'), not (sameValue init' init)))
                env <- clearMemGvn env
                cur <- body

            | CpsLetLoadBox (v, box, body) ->
                let box' = resV box
                let changed = not (sameValue box' box)
                let key = KLoadBox(toGvnValue box')
                match Map.tryFind key env.MemGvn with
                | Some existing when kindsCompatibleForAlias v existing ->
                    memGvnHits <- memGvnHits + 1L
                    frames.Add(struct (FLetVal(cur, v, CpsVar existing), true))
                    env <- { env with Aliases = Map.add v (CpsVar existing) env.Aliases }
                | _ ->
                    frames.Add(struct (FLetLoadBox(cur, v, box'), changed))
                    env <- { env with MemGvn = Map.add key v env.MemGvn }
                cur <- body

            | CpsStoreBox (box, value, body) ->
                let box' = resV box
                let value' = resV value
                let changed = not (sameValue box' box) || not (sameValue value' value)
                frames.Add(struct (FStoreBox(cur, box', value'), changed))
                env <- clearMemGvn env
                cur <- body

            | CpsLetMakeClosure (v, fn, caps, body) ->
                let caps', changed = resVs caps
                frames.Add(struct (FLetMakeClosure(cur, v, fn, caps'), changed))
                env <- clearMemGvn env
                cur <- body

            | CpsLetEnvGet (v, slot, body) ->
                frames.Add(struct (FLetEnvGet(cur, v, slot), false))
                cur <- body

            | CpsLetJsPropGet (v, obj, prop, body) ->
                let obj' = resV obj
                frames.Add(struct (FLetJsPropGet(cur, v, obj', prop), not (sameValue obj' obj)))
                env <- clearMemGvn env
                cur <- body

            | CpsJsPropSet (obj, prop, value, body) ->
                let obj' = resV obj
                let value' = resV value
                let changed = not (sameValue obj' obj) || not (sameValue value' value)
                frames.Add(struct (FJsPropSet(cur, obj', prop, value'), changed))
                env <- clearMemGvn env
                cur <- body

            | CpsLetJsPropGetDyn (v, obj, key, body) ->
                let obj' = resV obj
                let key' = resV key
                let changed = not (sameValue obj' obj) || not (sameValue key' key)
                frames.Add(struct (FLetJsPropGetDyn(cur, v, obj', key'), changed))
                env <- clearMemGvn env
                cur <- body

            | CpsJsPropSetDyn (obj, key, value, body) ->
                let obj' = resV obj
                let key' = resV key
                let value' = resV value
                let changed = not (sameValue obj' obj) || not (sameValue key' key) || not (sameValue value' value)
                frames.Add(struct (FJsPropSetDyn(cur, obj', key', value'), changed))
                env <- clearMemGvn env
                cur <- body

            | CpsLetJsNewArray (v, elems, body) ->
                let elems', changed = resVs elems
                frames.Add(struct (FLetJsNewArray(cur, v, elems'), changed))
                env <- clearMemGvn env
                cur <- body

            | CpsLetFuncAddr (v, fn, body) ->
                frames.Add(struct (FLetFuncAddr(cur, v, fn), false))
                cur <- body

            | CpsLetICGet (v, obj, ph, addr, body) ->
                let obj' = resV obj
                frames.Add(struct (FLetICGet(cur, v, obj', ph, addr), not (sameValue obj' obj)))
                env <- clearMemGvn env
                cur <- body

            | CpsPushCatch (h, body) ->
                frames.Add(struct (FPushCatch(cur, h), false))
                env <- clearMemGvn env
                cur <- body

            | CpsPopCatch body ->
                frames.Add(struct (FPopCatch cur, false))
                env <- clearMemGvn env
                cur <- body

            | CpsGuard (cond, siteId, liveArgs, body) ->
                let cond' = resV cond
                let liveArgs', argsCh = resVs liveArgs
                match cond' with
                | CpsConst _ ->
                    // Handled in the tail match so constant guards fold with tailChanged=true
                    // and their remaining body is still walked under env.
                    spinning <- false
                | CpsVar c when env.TrueGuards.Contains c ->
                    // Guard condition already proven true by a dominating CpsGuard — drop it!
                    branchesFolded <- branchesFolded + 1L
                    spinning <- false
                | _ ->
                    let changed = not (sameValue cond' cond) || argsCh
                    frames.Add(struct (FGuard(cur, cond', siteId, liveArgs'), changed))
                    match cond' with
                    | CpsVar c ->
                        let trueGuards' = Set.add c env.TrueGuards
                        match Map.tryFind c env.CmpDefs with
                        | Some cf ->
                            let tAliases = Map.add c (CpsConst 1L) env.Aliases
                            let tFacts = recordCmpFact env.Facts cf
                            env <- { env with Aliases = tAliases; Facts = tFacts; TrueGuards = trueGuards' }
                        | None ->
                            let tFacts = Set.add (RNe(W64, GVar c, GConst 0L)) env.Facts
                            env <- { env with Facts = tFacts; TrueGuards = trueGuards' }
                    | CpsConst _ -> ()
                    cur <- body

            | _ ->
                spinning <- false

        let tail, tailChanged =
            match cur with
            | CpsLetCont (name, pars, kind, contBody, body) ->
                // Lexical nesting IS dominance: PureGvn, Aliases, CmpDefs, Facts flow into contBody.
                // MemGvn is cleared because contBody may be reached after writes or via backedge.
                let contEnv = clearMemGvn env
                let contBody', cChanged = walk contEnv contBody
                let body', bChanged = walk env body
                if not cChanged && not bChanged then cur, false
                else CpsLetCont(name, pars, kind, contBody', body'), true

            | CpsIfRawBool (cond, thn, els) ->
                let cond' = resV cond
                match cond' with
                | CpsConst 0L ->
                    branchesFolded <- branchesFolded + 1L
                    let els', _ = walk env els
                    els', true
                | CpsConst _ ->
                    branchesFolded <- branchesFolded + 1L
                    let thn', _ = walk env thn
                    thn', true
                | _ ->
                    let thnEnv, elsEnv =
                        match cond' with
                        | CpsVar c ->
                            // CpsIfRawBool branches on cond <> 0 (any non-zero int64 is truthy),
                            // so only alias c -> 1L when c is a known 0/1 comparison result.
                            let eAliases = Map.add c (CpsConst 0L) env.Aliases
                            match Map.tryFind c env.CmpDefs with
                            | Some cf ->
                                let tAliases = Map.add c (CpsConst 1L) env.Aliases
                                let tFacts = recordCmpFact env.Facts cf
                                let eFacts = recordCmpFact env.Facts { cf with Cmp = negateCmp cf.Cmp }
                                { env with Aliases = tAliases; Facts = tFacts },
                                { env with Aliases = eAliases; Facts = eFacts }
                            | None ->
                                let tFacts = Set.add (RNe(W64, GVar c, GConst 0L)) env.Facts
                                { env with Facts = tFacts },
                                { env with Aliases = eAliases }
                        | CpsConst _ -> env, env
                    let thn', tc = walk thnEnv thn
                    let els', ec = walk elsEnv els
                    if not tc && not ec && sameValue cond' cond then cur, false
                    else CpsIfRawBool(cond', thn', els'), true

            | CpsIfTaggedBool (cond, thn, els) ->
                let cond' = resV cond
                match cond' with
                | CpsConst c when c = Tag.True ->
                    branchesFolded <- branchesFolded + 1L
                    let thn', _ = walk env thn
                    thn', true
                | CpsConst c when c = Tag.False ->
                    branchesFolded <- branchesFolded + 1L
                    let els', _ = walk env els
                    els', true
                | _ ->
                    let thnEnv, elsEnv =
                        match cond' with
                        | CpsVar c ->
                            { env with Aliases = Map.add c (CpsConst Tag.True) env.Aliases },
                            { env with Aliases = Map.add c (CpsConst Tag.False) env.Aliases }
                        | CpsConst _ -> env, env
                    let thn', tc = walk thnEnv thn
                    let els', ec = walk elsEnv els
                    if not tc && not ec && sameValue cond' cond then cur, false
                    else CpsIfTaggedBool(cond', thn', els'), true

            | CpsAppCont (k, args) ->
                let args', ch = resVs args
                if ch then CpsAppCont(k, args'), true else cur, false
            | CpsAppFun (fn, args, k) ->
                let args', ch = resVs args
                if ch then CpsAppFun(fn, args', k), true else cur, false
            | CpsAppFunIndirect (addr, args, k) ->
                let addr' = resV addr
                let args', ch = resVs args
                if ch || not (sameValue addr' addr) then CpsAppFunIndirect(addr', args', k), true else cur, false
            | CpsAppJsFun (fn, args, k) ->
                let args', ch = resVs args
                if ch then CpsAppJsFun(fn, args', k), true else cur, false
            | CpsAppJsFunIndirect (addr, args, k) ->
                let addr' = resV addr
                let args', ch = resVs args
                if ch || not (sameValue addr' addr) then CpsAppJsFunIndirect(addr', args', k), true else cur, false
            | CpsAppJsClosure (cl, args, k) ->
                let cl' = resV cl
                let args', ch = resVs args
                if ch || not (sameValue cl' cl) then CpsAppJsClosure(cl', args', k), true else cur, false
            | CpsAppInternalClosure (cl, args, k) ->
                let cl' = resV cl
                let args', ch = resVs args
                if ch || not (sameValue cl' cl) then CpsAppInternalClosure(cl', args', k), true else cur, false
            | CpsTry (body, catches, catchAll) ->
                let body', bc = walk (clearMemGvn env) body
                let mutable cc = false
                let catches' =
                    catches |> List.map (fun (tag, ps, cbody) ->
                        let cbody', ch = walk (clearMemGvn env) cbody
                        if ch then cc <- true
                        tag, ps, cbody')
                let catchAll', ac =
                    match catchAll with
                    | None -> None, false
                    | Some ca ->
                        let ca', ch = walk (clearMemGvn env) ca
                        if ch then Some ca', true else catchAll, false
                if bc || cc || ac then CpsTry(body', catches', catchAll'), true else cur, false
            | CpsGuard (cond, siteId, liveArgs, body) ->
                let cond' = resV cond
                let liveArgs', _ = resVs liveArgs
                match cond' with
                | CpsConst 0L ->
                    branchesFolded <- branchesFolded + 1L
                    CpsTransfer(siteId, liveArgs'), true
                | CpsConst _ ->
                    branchesFolded <- branchesFolded + 1L
                    let body', _ = walk env body
                    body', true
                | CpsVar c when env.TrueGuards.Contains c ->
                    branchesFolded <- branchesFolded + 1L
                    let body', _ = walk env body
                    body', true
                | _ ->
                    cur, false
            | CpsThrow (tag, payload) ->
                let payload', ch = resVs payload
                if ch then CpsThrow(tag, payload'), true else cur, false
            | CpsTransfer (siteId, liveArgs) ->
                let liveArgs', ch = resVs liveArgs
                if ch then CpsTransfer(siteId, liveArgs'), true else cur, false
            | CpsLetRec (funs, body) ->
                let mutable fc = false
                let funs' =
                    funs |> List.map (fun f ->
                        let fb', ch = walk emptyGvnEnv f.Body
                        if ch then fc <- true; { f with Body = fb' } else f)
                let body', bc = walk (clearMemGvn env) body
                if fc || bc then CpsLetRec(funs', body'), true else cur, false
            | CpsHalt v ->
                let v' = resV v
                if sameValue v' v then cur, false else CpsHalt v', true
            | _ -> cur, false

        rebuildSpineFlag frames tail tailChanged

    let mutable anyFunChanged = false
    let funs' =
        program.Functions |> List.map (fun f ->
            let body', ch = walk emptyGvnEnv f.Body
            if ch then anyFunChanged <- true; { f with Body = body' } else f)
    let main', mainChanged = walk emptyGvnEnv program.Main
    let result =
        if not anyFunChanged && not mainChanged then program
        else { Functions = (if anyFunChanged then funs' else program.Functions); Main = main' }
    result,
    { ConstantsFolded = constantsFolded
      ExprsSimplified = exprsSimplified
      GvnHits = gvnHits
      MemGvnHits = memGvnHits
      BceFolded = bceFolded
      BranchesFolded = branchesFolded }

// ============================================================================
// Pass 2: Lexical LICM over recursive `CpsLetCont` loops
// ============================================================================

[<Literal>]
let private maxHoistedPerLoop = 32

let private rebuildHoistedPrefix (hoisted: ResizeArray<CpsExpr>) (inner: CpsExpr) : CpsExpr =
    let mutable acc = inner
    for i = hoisted.Count - 1 downto 0 do
        match hoisted.[i] with
        | CpsLetVal (v, rhs, _) -> acc <- CpsLetVal(v, rhs, acc)
        | CpsLetPrim (v, prim, args, _) -> acc <- CpsLetPrim(v, prim, args, acc)
        | CpsLetLoad (v, w, k, ptr, _) -> acc <- CpsLetLoad(v, w, k, ptr, acc)
        | CpsLetLoadBox (v, box, _) -> acc <- CpsLetLoadBox(v, box, acc)
        | CpsGuard (cond, siteId, liveArgs, _) -> acc <- CpsGuard(cond, siteId, liveArgs, acc)
        | _ -> ()
    acc

let private hasSafepointOrAlloc (e: CpsExpr) : bool =
    let stack = Stack<CpsExpr>()
    stack.Push e
    let mutable found = false
    while not found && stack.Count > 0 do
        match stack.Pop() with
        | CpsLetVal (_, _, b)
        | CpsLetLoad (_, _, _, _, b)
        | CpsStore (_, _, _, b)
        | CpsLetLoadBox (_, _, b)
        | CpsStoreBox (_, _, b)
        | CpsLetEnvGet (_, _, b)
        | CpsLetFuncAddr (_, _, b)
        | CpsPopCatch b -> stack.Push b
        | CpsLetPrim (_, (CpsOp _ | CpsIntrinsic _), _, b) -> stack.Push b
        | CpsLetPrim _
        | CpsLetAllocBox _
        | CpsLetMakeClosure _
        | CpsLetJsPropGet _
        | CpsJsPropSet _
        | CpsLetJsPropGetDyn _
        | CpsJsPropSetDyn _
        | CpsLetJsNewArray _
        | CpsLetICGet _
        | CpsPushCatch _
        | CpsAppFun _
        | CpsAppFunIndirect _
        | CpsAppJsFun _
        | CpsAppJsFunIndirect _
        | CpsAppJsClosure _
        | CpsAppInternalClosure _
        | CpsThrow _
        | CpsTransfer _
        | CpsTry _ -> found <- true
        | CpsGuard (_, _, _, b) -> stack.Push b
        | CpsIfRawBool (_, t, f)
        | CpsIfTaggedBool (_, t, f) ->
            stack.Push f; stack.Push t
        | CpsLetCont (_, _, _, cb, b) ->
            stack.Push b; stack.Push cb
        | CpsLetRec (fs, b) ->
            stack.Push b
            for f in fs do stack.Push f.Body
        | CpsAppCont _
        | CpsHalt _ -> ()
    found

let private scanLoopBody (loopK: Ident) (pars: Ident list) (body: CpsExpr) =
    let locals = HashSet<Ident>()
    for p in pars do locals.Add p |> ignore
    let mutable callsLoop = false
    let mutable hasMemWrite = false
    let stack = Stack<CpsExpr>()
    stack.Push body
    while stack.Count > 0 do
        match stack.Pop() with
        | CpsLetVal (v, _, b) -> locals.Add v |> ignore; stack.Push b
        | CpsLetPrim (v, prim, _, b) ->
            locals.Add v |> ignore
            if not (isCsePurePrim prim) then hasMemWrite <- true
            stack.Push b
        | CpsLetLoad (v, _, _, _, b) -> locals.Add v |> ignore; stack.Push b
        | CpsStore (_, _, _, b) -> hasMemWrite <- true; stack.Push b
        | CpsLetAllocBox (v, _, b) -> locals.Add v |> ignore; hasMemWrite <- true; stack.Push b
        | CpsLetLoadBox (v, _, b) -> locals.Add v |> ignore; stack.Push b
        | CpsStoreBox (_, _, b) -> hasMemWrite <- true; stack.Push b
        | CpsLetMakeClosure (v, _, _, b) -> locals.Add v |> ignore; hasMemWrite <- true; stack.Push b
        | CpsLetEnvGet (v, _, b) -> locals.Add v |> ignore; stack.Push b
        | CpsLetJsPropGet (v, _, _, b) -> locals.Add v |> ignore; hasMemWrite <- true; stack.Push b
        | CpsJsPropSet (_, _, _, b) -> hasMemWrite <- true; stack.Push b
        | CpsLetJsPropGetDyn (v, _, _, b) -> locals.Add v |> ignore; hasMemWrite <- true; stack.Push b
        | CpsJsPropSetDyn (_, _, _, b) -> hasMemWrite <- true; stack.Push b
        | CpsLetJsNewArray (v, _, b) -> locals.Add v |> ignore; hasMemWrite <- true; stack.Push b
        | CpsLetFuncAddr (v, _, b) -> locals.Add v |> ignore; stack.Push b
        | CpsLetICGet (v, _, _, _, b) -> locals.Add v |> ignore; hasMemWrite <- true; stack.Push b
        | CpsPushCatch (_, b) -> hasMemWrite <- true; stack.Push b
        | CpsPopCatch b -> hasMemWrite <- true; stack.Push b
        | CpsLetCont (k, ps, _, cb, b) ->
            locals.Add k |> ignore
            for p in ps do locals.Add p |> ignore
            stack.Push b; stack.Push cb
        | CpsAppCont (k, _) ->
            if k = loopK then callsLoop <- true
        | CpsIfRawBool (_, t, f)
        | CpsIfTaggedBool (_, t, f) ->
            stack.Push f; stack.Push t
        | CpsAppFun _
        | CpsAppFunIndirect _
        | CpsAppJsFun _
        | CpsAppJsFunIndirect _
        | CpsAppJsClosure _
        | CpsAppInternalClosure _
        | CpsThrow _
        | CpsTransfer _ -> hasMemWrite <- true
        | CpsGuard (_, _, _, b) ->
            // A passing guard does no memory write; a failing guard exits the loop via TailJump.
            stack.Push b
        | CpsTry (b, cs, ca) ->
            hasMemWrite <- true
            stack.Push b
            for (_, ps, cb) in cs do
                for p in ps do locals.Add p |> ignore
                stack.Push cb
            match ca with Some e -> stack.Push e | None -> ()
        | CpsLetRec (fs, b) ->
            stack.Push b
            for f in fs do
                locals.Add f.Name |> ignore
                for p in f.Params do locals.Add p |> ignore
                stack.Push f.Body
        | CpsHalt _ -> ()
    callsLoop, hasMemWrite, locals

let private alwaysEntersLoop (loopK: Ident) (rest: CpsExpr) : bool =
    let mutable cur = rest
    let mutable keepGoing = true
    let mutable result = false
    while keepGoing do
        match cur with
        | CpsAppCont (k, _) ->
            result <- (k = loopK)
            keepGoing <- false
        | CpsLetVal (_, _, b)
        | CpsLetEnvGet (_, _, b)
        | CpsLetFuncAddr (_, _, b)
        | CpsLetLoad (_, _, _, _, b)
        | CpsLetLoadBox (_, _, b) -> cur <- b
        | CpsLetPrim (_, prim, _, b) when isPureTotalPrim prim -> cur <- b
        | CpsLetCont (_, _, _, _, b) -> cur <- b
        | _ -> keepGoing <- false
    result

let private tryGetLoopEntryArgs (loopK: Ident) (expectedArity: int) (rest: CpsExpr) : CpsValue list option =
    let mutable cur = rest
    let mutable keepGoing = true
    let mutable result : CpsValue list option = None
    while keepGoing do
        match cur with
        | CpsAppCont (k, args) ->
            if k = loopK && args.Length = expectedArity then result <- Some args
            keepGoing <- false
        | CpsLetVal (_, _, b)
        | CpsLetEnvGet (_, _, b)
        | CpsLetFuncAddr (_, _, b)
        | CpsLetLoad (_, _, _, _, b)
        | CpsLetLoadBox (_, _, b) -> cur <- b
        | CpsLetPrim (_, prim, _, b) when isPureTotalPrim prim -> cur <- b
        | CpsLetCont (_, _, _, _, b) -> cur <- b
        | _ -> keepGoing <- false
    result

let private hoistFromLoop (loopK: Ident) (pars: Ident list) (contBody: CpsExpr) (rest: CpsExpr) : ResizeArray<CpsExpr> * CpsExpr =
    let hoisted = ResizeArray<CpsExpr>()
    let callsLoop, hasMemWrite, loopLocals = scanLoopBody loopK pars contBody
    if not callsLoop then hoisted, contBody
    else
        let entryArgsOpt = tryGetLoopEntryArgs loopK pars.Length rest
        let enters = entryArgsOpt.IsSome || alwaysEntersLoop loopK rest
        let paramToEntry =
            match entryArgsOpt with
            | Some args -> List.fold2 (fun m p a -> Map.add p a m) Map.empty pars args
            | None -> Map.empty
        let hasSafept = lazy (hasSafepointOrAlloc contBody)
        let hoistedVars = HashSet<Ident>()
        let isInvVal = function
            | CpsConst _ -> true
            | CpsVar id -> not (loopLocals.Contains id) || hoistedVars.Contains id
        let isInvVals (vs: CpsValue list) = vs |> List.forall isInvVal
        let isSafeHoistVar (v: Ident) =
            not (isRawAddrIdent v) || not hasSafept.Value
        let canHoistGuardArg = function
            | CpsConst _ -> true
            | CpsVar id -> not (loopLocals.Contains id) || hoistedVars.Contains id || Map.containsKey id paramToEntry
        let remapGuardArg = function
            | CpsVar id ->
                match Map.tryFind id paramToEntry with
                | Some initV -> initV
                | None -> CpsVar id
            | c -> c

        let kept = ResizeArray<struct (SpineFrame * bool)>()
        let mutable cur = contBody
        let mutable spinning = true
        while spinning && hoisted.Count < maxHoistedPerLoop do
            match cur with
            | CpsLetVal (v, rhs, b) ->
                if isInvVal rhs && isSafeHoistVar v then
                    hoisted.Add cur
                    hoistedVars.Add v |> ignore
                else
                    kept.Add(struct (FLetVal(cur, v, rhs), false))
                cur <- b
            | CpsLetPrim (v, prim, args, b) ->
                let isLen =
                    match primName prim with
                    | Some n -> isImmutableLengthBuiltin n
                    | None -> false
                let okPure = isPureTotalPrim prim
                let okMem = enters && not hasMemWrite && isCsePurePrim prim
                let okLen = enters && isLen
                if (okPure || okMem || okLen) && isInvVals args && isSafeHoistVar v then
                    hoisted.Add cur
                    hoistedVars.Add v |> ignore
                else
                    kept.Add(struct (FLetPrim(cur, v, prim, args), false))
                cur <- b
            | CpsLetLoad (v, w, kind, ptr, b) ->
                if enters && not hasMemWrite && isInvVal ptr && isSafeHoistVar v then
                    hoisted.Add cur
                    hoistedVars.Add v |> ignore
                else
                    kept.Add(struct (FLetLoad(cur, v, w, kind, ptr), false))
                cur <- b
            | CpsLetLoadBox (v, box, b) ->
                if enters && not hasMemWrite && isInvVal box && isSafeHoistVar v then
                    hoisted.Add cur
                    hoistedVars.Add v |> ignore
                else
                    kept.Add(struct (FLetLoadBox(cur, v, box), false))
                cur <- b
            | CpsGuard (cond, siteId, liveArgs, b) ->
                if enters && not hasMemWrite && isInvVal cond && entryArgsOpt.IsSome && List.forall canHoistGuardArg liveArgs then
                    let liveArgs' = List.map remapGuardArg liveArgs
                    hoisted.Add(CpsGuard(cond, siteId, liveArgs', CpsHalt(CpsConst 0L)))
                else
                    kept.Add(struct (FGuard(cur, cond, siteId, liveArgs), false))
                cur <- b
            | _ -> spinning <- false

        if hoisted.Count = 0 then hoisted, contBody
        else
            let rebuilt, _ = rebuildSpineFlag kept cur true
            hoisted, rebuilt

let licmPass (program: CpsProgram) : CpsProgram * LicmStats =
    let mutable totalHoisted = 0L
    let mutable loopsTransformed = 0L

    let rec walk (root: CpsExpr) : CpsExpr * bool =
        let frames = ResizeArray<struct (SpineFrame * bool)>()
        let mutable cur = root
        let mutable spinning = true
        while spinning do
            match cur with
            | CpsLetVal (v, rhs, b) -> frames.Add(struct (FLetVal(cur, v, rhs), false)); cur <- b
            | CpsLetPrim (v, p, args, b) -> frames.Add(struct (FLetPrim(cur, v, p, args), false)); cur <- b
            | CpsLetLoad (v, w, k, ptr, b) -> frames.Add(struct (FLetLoad(cur, v, w, k, ptr), false)); cur <- b
            | CpsStore (w, ptr, value, b) -> frames.Add(struct (FStore(cur, w, ptr, value), false)); cur <- b
            | CpsLetAllocBox (v, init, b) -> frames.Add(struct (FLetAllocBox(cur, v, init), false)); cur <- b
            | CpsLetLoadBox (v, box, b) -> frames.Add(struct (FLetLoadBox(cur, v, box), false)); cur <- b
            | CpsStoreBox (box, value, b) -> frames.Add(struct (FStoreBox(cur, box, value), false)); cur <- b
            | CpsLetMakeClosure (v, fn, caps, b) -> frames.Add(struct (FLetMakeClosure(cur, v, fn, caps), false)); cur <- b
            | CpsLetEnvGet (v, slot, b) -> frames.Add(struct (FLetEnvGet(cur, v, slot), false)); cur <- b
            | CpsLetJsPropGet (v, o, p, b) -> frames.Add(struct (FLetJsPropGet(cur, v, o, p), false)); cur <- b
            | CpsJsPropSet (o, p, val', b) -> frames.Add(struct (FJsPropSet(cur, o, p, val'), false)); cur <- b
            | CpsLetJsPropGetDyn (v, o, k, b) -> frames.Add(struct (FLetJsPropGetDyn(cur, v, o, k), false)); cur <- b
            | CpsJsPropSetDyn (o, k, val', b) -> frames.Add(struct (FJsPropSetDyn(cur, o, k, val'), false)); cur <- b
            | CpsLetJsNewArray (v, es, b) -> frames.Add(struct (FLetJsNewArray(cur, v, es), false)); cur <- b
            | CpsLetFuncAddr (v, fn, b) -> frames.Add(struct (FLetFuncAddr(cur, v, fn), false)); cur <- b
            | CpsLetICGet (v, o, ph, addr, b) -> frames.Add(struct (FLetICGet(cur, v, o, ph, addr), false)); cur <- b
            | CpsPushCatch (h, b) -> frames.Add(struct (FPushCatch(cur, h), false)); cur <- b
            | CpsPopCatch b -> frames.Add(struct (FPopCatch cur, false)); cur <- b
            | CpsGuard (c, sid, la, b) -> frames.Add(struct (FGuard(cur, c, sid, la), false)); cur <- b
            | _ -> spinning <- false

        let tail, tailChanged =
            match cur with
            | CpsLetCont (name, pars, kind, contBody, body) ->
                // Bottom-up: optimize nested loops first so doubly-invariant ops float outward.
                let contBody', cChanged = walk contBody
                let body', bChanged = walk body
                if kind = OneShot then
                    let hoisted, contBody'' = hoistFromLoop name pars contBody' body'
                    if hoisted.Count > 0 then
                        totalHoisted <- totalHoisted + int64 hoisted.Count
                        loopsTransformed <- loopsTransformed + 1L
                        let letNode = CpsLetCont(name, pars, kind, contBody'', body')
                        rebuildHoistedPrefix hoisted letNode, true
                    elif cChanged || bChanged then
                        CpsLetCont(name, pars, kind, contBody', body'), true
                    else cur, false
                elif cChanged || bChanged then
                    CpsLetCont(name, pars, kind, contBody', body'), true
                else cur, false
            | CpsIfRawBool (c, t, f) ->
                let t', tc = walk t
                let f', fc = walk f
                if tc || fc then CpsIfRawBool(c, t', f'), true else cur, false
            | CpsIfTaggedBool (c, t, f) ->
                let t', tc = walk t
                let f', fc = walk f
                if tc || fc then CpsIfTaggedBool(c, t', f'), true else cur, false
            | CpsTry (b, cs, ca) ->
                let b', bc = walk b
                let mutable cc = false
                let cs' = cs |> List.map (fun (t, ps, cb) -> let cb', ch = walk cb in if ch then cc <- true; (t, ps, cb') else (t, ps, cb))
                let ca', ac =
                    match ca with
                    | None -> None, false
                    | Some e -> let e', ch = walk e in if ch then Some e', true else ca, false
                if bc || cc || ac then CpsTry(b', cs', ca'), true else cur, false
            | CpsLetRec (fs, b) ->
                let mutable fc = false
                let fs' = fs |> List.map (fun f -> let fb', ch = walk f.Body in if ch then fc <- true; { f with Body = fb' } else f)
                let b', bc = walk b
                if fc || bc then CpsLetRec(fs', b'), true else cur, false
            | _ -> cur, false

        rebuildSpineFlag frames tail tailChanged

    let mutable anyFunChanged = false
    let funs' =
        program.Functions |> List.map (fun f ->
            let body', ch = walk f.Body
            if ch then anyFunChanged <- true; { f with Body = body' } else f)
    let main', mainChanged = walk program.Main
    let result =
        if not anyFunChanged && not mainChanged then program
        else { Functions = (if anyFunChanged then funs' else program.Functions); Main = main' }
    result, { Hoisted = totalHoisted; LoopsTransformed = loopsTransformed }

// ============================================================================
// Pass 3: Syntactic Loop Strength Reduction (LSR) on recursive `CpsLetCont`
// ============================================================================

let private lsrCounter = ref 0

let private freshLsrIdent (prefix: string) : Ident =
    let id = System.Threading.Interlocked.Increment(lsrCounter)
    Ident.genStated (prefix + "_" + string id) ValueKind.Int

let private isLsrWidth = function W32 | W64 -> true | W8 | W16 -> false

let private tryMatchScaled (iv: Ident) (w: Width) (prim: CpsPrim) (args: CpsValue list) : int64 option =
    match prim, args with
    | CpsOp (IMul pw), [CpsVar x; CpsConst stride] when pw = w && x = iv && stride > 1L -> Some stride
    | CpsOp (IMul pw), [CpsConst stride; CpsVar x] when pw = w && x = iv && stride > 1L -> Some stride
    | CpsOp (IShl pw), [CpsVar x; CpsConst sh] when pw = w && x = iv && sh >= 1L && sh <= 3L -> Some (1L <<< int sh)
    | _ -> None

let private tryMatchStep (iv: Ident) (w: Width) (prim: CpsPrim) (args: CpsValue list) : int64 option =
    match prim, args with
    | CpsOp (IAdd pw), [CpsVar x; CpsConst s] when pw = w && x = iv && s <> 0L -> Some s
    | CpsOp (IAdd pw), [CpsConst s; CpsVar x] when pw = w && x = iv && s <> 0L -> Some s
    | CpsOp (ISub pw), [CpsVar x; CpsConst s] when pw = w && x = iv && s <> 0L -> Some (normalizeInt w (-s))
    | _ -> None

let private tryFindLsrCandidate (loopK: Ident) (pars: Ident list) (contBody: CpsExpr) (rest: CpsExpr) =
    // Collect single entry call in `rest` (must be unconditional straight-line spine to loopK,
    // and loopK must not be referenced elsewhere in rest).
    let mutable entryArgs : CpsValue list option = None
    let mutable restOk = true
    let mutable rcur = rest
    let restStack = Stack<CpsExpr>()
    while restOk && entryArgs.IsNone do
        match rcur with
        | CpsAppCont (k, args) when k = loopK && args.Length = pars.Length ->
            entryArgs <- Some args
        | CpsLetVal (_, _, b)
        | CpsLetEnvGet (_, _, b)
        | CpsLetFuncAddr (_, _, b)
        | CpsLetLoad (_, _, _, _, b)
        | CpsLetLoadBox (_, _, b) -> rcur <- b
        | CpsLetPrim (_, prim, _, b) when isPureTotalPrim prim -> rcur <- b
        | CpsLetCont (_, _, _, cb, b) ->
            restStack.Push cb
            rcur <- b
        | _ -> restOk <- false
    while restOk && restStack.Count > 0 do
        match restStack.Pop() with
        | CpsAppCont (k, _) when k = loopK -> restOk <- false
        | CpsLetVal (_, _, b) | CpsLetPrim (_, _, _, b) | CpsLetLoad (_, _, _, _, b)
        | CpsStore (_, _, _, b) | CpsLetAllocBox (_, _, b) | CpsLetLoadBox (_, _, b)
        | CpsStoreBox (_, _, b) | CpsLetMakeClosure (_, _, _, b) | CpsLetEnvGet (_, _, b)
        | CpsLetJsPropGet (_, _, _, b) | CpsJsPropSet (_, _, _, b)
        | CpsLetJsPropGetDyn (_, _, _, b) | CpsJsPropSetDyn (_, _, _, b)
        | CpsLetJsNewArray (_, _, b) | CpsLetFuncAddr (_, _, b) | CpsLetICGet (_, _, _, _, b)
        | CpsPushCatch (_, b) | CpsPopCatch b | CpsGuard (_, _, _, b) -> restStack.Push b
        | CpsIfRawBool (_, t, f) | CpsIfTaggedBool (_, t, f) -> restStack.Push f; restStack.Push t
        | CpsLetCont (_, _, _, cb, b) -> restStack.Push b; restStack.Push cb
        | CpsTry (b, cs, ca) ->
            restStack.Push b
            for (_, _, cb) in cs do restStack.Push cb
            match ca with Some e -> restStack.Push e | None -> ()
        | CpsLetRec (fs, b) ->
            restStack.Push b
            for f in fs do restStack.Push f.Body
        | CpsAppCont _ | CpsAppFun _ | CpsAppFunIndirect _ | CpsAppJsFun _
        | CpsAppJsFunIndirect _ | CpsAppJsClosure _ | CpsAppInternalClosure _
        | CpsThrow _ | CpsTransfer _ | CpsHalt _ -> ()

    match restOk, entryArgs with
    | false, _ | _, None -> None
    | true, Some eArgs ->
        // Collect all prim defs and backedge calls in `contBody`.
        let primDefs = Dictionary<Ident, CpsPrim * CpsValue list>()
        let backEdges = ResizeArray<CpsValue list>()
        let mutable bodyOk = true
        let stack = Stack<CpsExpr>()
        stack.Push contBody
        while bodyOk && stack.Count > 0 do
            match stack.Pop() with
            | CpsLetPrim (v, prim, args, b) ->
                primDefs.[v] <- (prim, args)
                stack.Push b
            | CpsAppCont (k, args) when k = loopK ->
                if args.Length <> pars.Length then bodyOk <- false
                else backEdges.Add args
            | CpsLetVal (_, _, b) | CpsLetLoad (_, _, _, _, b) | CpsStore (_, _, _, b)
            | CpsLetAllocBox (_, _, b) | CpsLetLoadBox (_, _, b) | CpsStoreBox (_, _, b)
            | CpsLetMakeClosure (_, _, _, b) | CpsLetEnvGet (_, _, b)
            | CpsLetJsPropGet (_, _, _, b) | CpsJsPropSet (_, _, _, b)
            | CpsLetJsPropGetDyn (_, _, _, b) | CpsJsPropSetDyn (_, _, _, b)
            | CpsLetJsNewArray (_, _, b) | CpsLetFuncAddr (_, _, b) | CpsLetICGet (_, _, _, _, b)
            | CpsPushCatch (_, b) | CpsPopCatch b | CpsGuard (_, _, _, b) -> stack.Push b
            | CpsIfRawBool (_, t, f) | CpsIfTaggedBool (_, t, f) -> stack.Push f; stack.Push t
            | CpsLetCont (_, _, _, cb, b) -> stack.Push b; stack.Push cb
            | CpsTry (b, cs, ca) ->
                stack.Push b
                for (_, _, cb) in cs do stack.Push cb
                match ca with Some e -> stack.Push e | None -> ()
            | CpsLetRec (fs, b) ->
                stack.Push b
                for f in fs do stack.Push f.Body
            | CpsAppCont _ | CpsAppFun _ | CpsAppFunIndirect _ | CpsAppJsFun _
            | CpsAppJsFunIndirect _ | CpsAppJsClosure _ | CpsAppInternalClosure _
            | CpsThrow _ | CpsTransfer _ | CpsHalt _ -> ()

        if not bodyOk || backEdges.Count = 0 then None
        else
            let mutable found : (int * Ident * Width * int64 * int64 * Ident) option = None
            let mutable idx = 0
            for p in pars do
                if found.IsNone && isSafeIntIdent p then
                    let initArg = eArgs.[idx]
                    // Check consistent (w, step) across all backedges.
                    let mutable stepSpec : (Width * int64) option = None
                    let mutable allMatch = true
                    for be in backEdges do
                        if allMatch then
                            match be.[idx] with
                            | CpsVar nextId ->
                                match primDefs.TryGetValue nextId with
                                | true, (prim, args) ->
                                    match stepSpec with
                                    | None ->
                                        let m32 = tryMatchStep p W32 prim args |> Option.map (fun s -> W32, s)
                                        let m64 = if m32.IsSome then m32 else tryMatchStep p W64 prim args |> Option.map (fun s -> W64, s)
                                        match m64 with
                                        | Some spec -> stepSpec <- Some spec
                                        | None -> allMatch <- false
                                    | Some (w, s) ->
                                        if tryMatchStep p w prim args <> Some s then allMatch <- false
                                | false, _ -> allMatch <- false
                            | CpsConst _ -> allMatch <- false
                    match allMatch, stepSpec with
                    | true, Some (w, step) when isLsrWidth w ->
                        // Ensure initArg is int-typed or const.
                        let initOk =
                            match initArg with
                            | CpsConst _ -> true
                            | CpsVar iv -> isSafeIntIdent iv
                        if initOk then
                            for kv in primDefs do
                                if found.IsNone && isSafeIntIdent kv.Key then
                                    let (prim, args) = kv.Value
                                    match tryMatchScaled p w prim args with
                                    | Some stride -> found <- Some (idx, p, w, step, stride, kv.Key)
                                    | None -> ()
                    | _ -> ()
                idx <- idx + 1
            found

let lsrPass (program: CpsProgram) : CpsProgram * LsrStats =
    let mutable reduced = 0L
    let mutable loopsTransformed = 0L

    let rewriteExprWithLsr (loopK: Ident) (w: Width) (ivIdx: int) (step: int64) (stride: int64) (targetVar: Ident) (derived: Ident) (isRest: bool) (root: CpsExpr) : CpsExpr * bool =
        let delta = normalizeInt w (step * stride)
        let rec rw (e0: CpsExpr) : CpsExpr * bool =
            let frames = ResizeArray<struct (SpineFrame * bool)>()
            let mutable cur = e0
            let mutable spinning = true
            while spinning do
                match cur with
                | CpsLetPrim (v, p, args, b) when not isRest && v = targetVar ->
                    frames.Add(struct (FLetVal(cur, v, CpsVar derived), true))
                    cur <- b
                | CpsLetVal (v, rhs, b) -> frames.Add(struct (FLetVal(cur, v, rhs), false)); cur <- b
                | CpsLetPrim (v, p, args, b) -> frames.Add(struct (FLetPrim(cur, v, p, args), false)); cur <- b
                | CpsLetLoad (v, ww, k, ptr, b) -> frames.Add(struct (FLetLoad(cur, v, ww, k, ptr), false)); cur <- b
                | CpsStore (ww, ptr, value, b) -> frames.Add(struct (FStore(cur, ww, ptr, value), false)); cur <- b
                | CpsLetAllocBox (v, init, b) -> frames.Add(struct (FLetAllocBox(cur, v, init), false)); cur <- b
                | CpsLetLoadBox (v, box, b) -> frames.Add(struct (FLetLoadBox(cur, v, box), false)); cur <- b
                | CpsStoreBox (box, value, b) -> frames.Add(struct (FStoreBox(cur, box, value), false)); cur <- b
                | CpsLetMakeClosure (v, fn, caps, b) -> frames.Add(struct (FLetMakeClosure(cur, v, fn, caps), false)); cur <- b
                | CpsLetEnvGet (v, slot, b) -> frames.Add(struct (FLetEnvGet(cur, v, slot), false)); cur <- b
                | CpsLetJsPropGet (v, o, p, b) -> frames.Add(struct (FLetJsPropGet(cur, v, o, p), false)); cur <- b
                | CpsJsPropSet (o, p, val', b) -> frames.Add(struct (FJsPropSet(cur, o, p, val'), false)); cur <- b
                | CpsLetJsPropGetDyn (v, o, k, b) -> frames.Add(struct (FLetJsPropGetDyn(cur, v, o, k), false)); cur <- b
                | CpsJsPropSetDyn (o, k, val', b) -> frames.Add(struct (FJsPropSetDyn(cur, o, k, val'), false)); cur <- b
                | CpsLetJsNewArray (v, es, b) -> frames.Add(struct (FLetJsNewArray(cur, v, es), false)); cur <- b
                | CpsLetFuncAddr (v, fn, b) -> frames.Add(struct (FLetFuncAddr(cur, v, fn), false)); cur <- b
                | CpsLetICGet (v, o, ph, addr, b) -> frames.Add(struct (FLetICGet(cur, v, o, ph, addr), false)); cur <- b
                | CpsPushCatch (h, b) -> frames.Add(struct (FPushCatch(cur, h), false)); cur <- b
                | CpsPopCatch b -> frames.Add(struct (FPopCatch cur, false)); cur <- b
                | _ -> spinning <- false

            let tail, tc =
                match cur with
                | CpsAppCont (k, args) when k = loopK ->
                    if isRest then
                        match args.[ivIdx] with
                        | CpsConst c ->
                            CpsAppCont(k, args @ [CpsConst (normalizeInt w (c * stride))]), true
                        | initV ->
                            let initD = freshLsrIdent "lsr_init"
                            CpsLetPrim(initD, CpsOp (IMul w), [initV; CpsConst stride], CpsAppCont(k, args @ [CpsVar initD])), true
                    else
                        let nextD = freshLsrIdent "lsr_next"
                        CpsLetPrim(nextD, CpsOp (IAdd w), [CpsVar derived; CpsConst delta], CpsAppCont(k, args @ [CpsVar nextD])), true
                | CpsLetCont (name, pars, kind, cb, b) ->
                    let cb', cc = rw cb
                    let b', bc = rw b
                    if cc || bc then CpsLetCont(name, pars, kind, cb', b'), true else cur, false
                | CpsIfRawBool (c, t, f) ->
                    let t', tc1 = rw t
                    let f', fc1 = rw f
                    if tc1 || fc1 then CpsIfRawBool(c, t', f'), true else cur, false
                | CpsIfTaggedBool (c, t, f) ->
                    let t', tc1 = rw t
                    let f', fc1 = rw f
                    if tc1 || fc1 then CpsIfTaggedBool(c, t', f'), true else cur, false
                | CpsTry (b, cs, ca) ->
                    let b', bc = rw b
                    let mutable cc = false
                    let cs' = cs |> List.map (fun (t, ps, cb) -> let cb', ch = rw cb in if ch then cc <- true; (t, ps, cb') else (t, ps, cb))
                    let ca', ac =
                        match ca with
                        | None -> None, false
                        | Some e -> let e', ch = rw e in if ch then Some e', true else ca, false
                    if bc || cc || ac then CpsTry(b', cs', ca'), true else cur, false
                | CpsLetRec (fs, b) ->
                    let mutable fc = false
                    let fs' = fs |> List.map (fun f -> let fb', ch = rw f.Body in if ch then fc <- true; { f with Body = fb' } else f)
                    let b', bc = rw b
                    if fc || bc then CpsLetRec(fs', b'), true else cur, false
                | _ -> cur, false

            rebuildSpineFlag frames tail tc
        rw root

    let rec walk (root: CpsExpr) : CpsExpr * bool =
        let frames = ResizeArray<struct (SpineFrame * bool)>()
        let mutable cur = root
        let mutable spinning = true
        while spinning do
            match cur with
            | CpsLetVal (v, rhs, b) -> frames.Add(struct (FLetVal(cur, v, rhs), false)); cur <- b
            | CpsLetPrim (v, p, args, b) -> frames.Add(struct (FLetPrim(cur, v, p, args), false)); cur <- b
            | CpsLetLoad (v, w, k, ptr, b) -> frames.Add(struct (FLetLoad(cur, v, w, k, ptr), false)); cur <- b
            | CpsStore (w, ptr, value, b) -> frames.Add(struct (FStore(cur, w, ptr, value), false)); cur <- b
            | CpsLetAllocBox (v, init, b) -> frames.Add(struct (FLetAllocBox(cur, v, init), false)); cur <- b
            | CpsLetLoadBox (v, box, b) -> frames.Add(struct (FLetLoadBox(cur, v, box), false)); cur <- b
            | CpsStoreBox (box, value, b) -> frames.Add(struct (FStoreBox(cur, box, value), false)); cur <- b
            | CpsLetMakeClosure (v, fn, caps, b) -> frames.Add(struct (FLetMakeClosure(cur, v, fn, caps), false)); cur <- b
            | CpsLetEnvGet (v, slot, b) -> frames.Add(struct (FLetEnvGet(cur, v, slot), false)); cur <- b
            | CpsLetJsPropGet (v, o, p, b) -> frames.Add(struct (FLetJsPropGet(cur, v, o, p), false)); cur <- b
            | CpsJsPropSet (o, p, val', b) -> frames.Add(struct (FJsPropSet(cur, o, p, val'), false)); cur <- b
            | CpsLetJsPropGetDyn (v, o, k, b) -> frames.Add(struct (FLetJsPropGetDyn(cur, v, o, k), false)); cur <- b
            | CpsJsPropSetDyn (o, k, val', b) -> frames.Add(struct (FJsPropSetDyn(cur, o, k, val'), false)); cur <- b
            | CpsLetJsNewArray (v, es, b) -> frames.Add(struct (FLetJsNewArray(cur, v, es), false)); cur <- b
            | CpsLetFuncAddr (v, fn, b) -> frames.Add(struct (FLetFuncAddr(cur, v, fn), false)); cur <- b
            | CpsLetICGet (v, o, ph, addr, b) -> frames.Add(struct (FLetICGet(cur, v, o, ph, addr), false)); cur <- b
            | CpsPushCatch (h, b) -> frames.Add(struct (FPushCatch(cur, h), false)); cur <- b
            | CpsPopCatch b -> frames.Add(struct (FPopCatch cur, false)); cur <- b
            | CpsGuard (c, sid, la, b) -> frames.Add(struct (FGuard(cur, c, sid, la), false)); cur <- b
            | _ -> spinning <- false

        let tail, tc =
            match cur with
            | CpsLetCont (name, pars, kind, cb, b) ->
                let cb', cc = walk cb
                let b', bc = walk b
                let baseCb = if cc then cb' else cb
                let baseB = if bc then b' else b
                if kind = OneShot then
                    match tryFindLsrCandidate name pars baseCb baseB with
                    | Some (ivIdx, _iv, w, step, stride, targetVar) ->
                        let derived = freshLsrIdent "lsr_off"
                        let cb2, _ = rewriteExprWithLsr name w ivIdx step stride targetVar derived false baseCb
                        let b2, _ = rewriteExprWithLsr name w ivIdx step stride targetVar derived true baseB
                        reduced <- reduced + 1L
                        loopsTransformed <- loopsTransformed + 1L
                        CpsLetCont(name, pars @ [derived], kind, cb2, b2), true
                    | None ->
                        if cc || bc then CpsLetCont(name, pars, kind, baseCb, baseB), true else cur, false
                elif cc || bc then CpsLetCont(name, pars, kind, baseCb, baseB), true
                else cur, false
            | CpsIfRawBool (c, t, f) ->
                let t', tc1 = walk t
                let f', fc1 = walk f
                if tc1 || fc1 then CpsIfRawBool(c, t', f'), true else cur, false
            | CpsIfTaggedBool (c, t, f) ->
                let t', tc1 = walk t
                let f', fc1 = walk f
                if tc1 || fc1 then CpsIfTaggedBool(c, t', f'), true else cur, false
            | CpsTry (b, cs, ca) ->
                let b', bc = walk b
                let mutable cc = false
                let cs' = cs |> List.map (fun (t, ps, cb) -> let cb', ch = walk cb in if ch then cc <- true; (t, ps, cb') else (t, ps, cb))
                let ca', ac =
                    match ca with
                    | None -> None, false
                    | Some e -> let e', ch = walk e in if ch then Some e', true else ca, false
                if bc || cc || ac then CpsTry(b', cs', ca'), true else cur, false
            | CpsLetRec (fs, b) ->
                let mutable fc = false
                let fs' = fs |> List.map (fun f -> let fb', ch = walk f.Body in if ch then fc <- true; { f with Body = fb' } else f)
                let b', bc = walk b
                if fc || bc then CpsLetRec(fs', b'), true else cur, false
            | _ -> cur, false

        rebuildSpineFlag frames tail tc

    let mutable anyFunChanged = false
    let funs' =
        program.Functions |> List.map (fun f ->
            let body', ch = walk f.Body
            if ch then anyFunChanged <- true; { f with Body = body' } else f)
    let main', mainChanged = walk program.Main
    let result =
        if not anyFunChanged && not mainChanged then program
        else { Functions = (if anyFunChanged then funs' else program.Functions); Main = main' }
    result, { Reduced = reduced; LoopsTransformed = loopsTransformed }

// ============================================================================
// Pass 4: Lexical cold-branch sinking into adjacent `CpsIf*`
// ============================================================================

let private tryCollectFreeVarsBudget (budget: int) (root: CpsExpr) : HashSet<Ident> option =
    let used = HashSet<Ident>()
    let stack = Stack<CpsExpr>()
    stack.Push root
    let mutable visited = 0
    let mutable ok = true
    let addV = iterValVar (fun id -> used.Add id |> ignore)
    let addVs = iterValsVars (fun id -> used.Add id |> ignore)
    while ok && stack.Count > 0 do
        visited <- visited + 1
        if visited > budget then ok <- false
        else
            match stack.Pop() with
            | CpsLetVal (_, v, b) -> addV v; stack.Push b
            | CpsLetPrim (_, _, args, b) -> addVs args; stack.Push b
            | CpsLetLoad (_, _, _, ptr, b) -> addV ptr; stack.Push b
            | CpsStore (_, ptr, v, b) -> addV ptr; addV v; stack.Push b
            | CpsLetAllocBox (_, init, b) -> addV init; stack.Push b
            | CpsLetLoadBox (_, box, b) -> addV box; stack.Push b
            | CpsStoreBox (box, v, b) -> addV box; addV v; stack.Push b
            | CpsLetMakeClosure (_, _, caps, b) -> addVs caps; stack.Push b
            | CpsLetEnvGet (_, _, b) -> stack.Push b
            | CpsLetJsPropGet (_, o, _, b) -> addV o; stack.Push b
            | CpsJsPropSet (o, _, v, b) -> addV o; addV v; stack.Push b
            | CpsLetJsPropGetDyn (_, o, k, b) -> addV o; addV k; stack.Push b
            | CpsJsPropSetDyn (o, k, v, b) -> addV o; addV k; addV v; stack.Push b
            | CpsLetJsNewArray (_, es, b) -> addVs es; stack.Push b
            | CpsLetFuncAddr (_, _, b) -> stack.Push b
            | CpsLetICGet (_, o, _, _, b) -> addV o; stack.Push b
            | CpsPushCatch (_, b) | CpsPopCatch b | CpsGuard (_, _, _, b) -> stack.Push b
            | CpsLetCont (_, _, _, cb, b) -> stack.Push b; stack.Push cb
            | CpsAppCont (_, args) -> addVs args
            | CpsIfRawBool (c, t, f) | CpsIfTaggedBool (c, t, f) -> addV c; stack.Push f; stack.Push t
            | CpsAppFun (_, args, _) | CpsAppJsFun (_, args, _) -> addVs args
            | CpsAppFunIndirect (a, args, _) | CpsAppJsFunIndirect (a, args, _) -> addV a; addVs args
            | CpsAppJsClosure (cl, args, _) | CpsAppInternalClosure (cl, args, _) -> addV cl; addVs args
            | CpsTry (b, cs, ca) ->
                stack.Push b
                for (_, _, cb) in cs do stack.Push cb
                match ca with Some e -> stack.Push e | None -> ()
            | CpsThrow (_, payload) -> addVs payload
            | CpsGuard (c, _, la, b) -> addV c; addVs la; stack.Push b
            | CpsTransfer (_, la) -> addVs la
            | CpsLetRec (fs, b) ->
                stack.Push b
                for f in fs do stack.Push f.Body
            | CpsHalt v -> addV v
    if ok then Some used else None

let private frameDefAndUses (fr: SpineFrame) : (Ident * bool * ((Ident -> unit) -> unit)) option =
    match fr with
    | FLetVal (_, v, rhs) ->
        Some (v, not (isRawAddrIdent v), fun f -> iterValVar f rhs)
    | FLetPrim (_, v, prim, args) when isPureTotalPrim prim ->
        Some (v, not (isRawAddrIdent v), fun f -> iterValsVars f args)
    | _ -> None

let private wrapFrame (fr: SpineFrame) (body: CpsExpr) : CpsExpr =
    match fr with
    | FLetVal (_, v, rhs) -> CpsLetVal(v, rhs, body)
    | FLetPrim (_, v, prim, args) -> CpsLetPrim(v, prim, args, body)
    | _ -> body

let sinkPass (program: CpsProgram) : CpsProgram * SinkStats =
    let mutable sunk = 0L

    let rec walk (root: CpsExpr) : CpsExpr * bool =
        let frames = ResizeArray<struct (SpineFrame * bool)>()
        let mutable cur = root
        let mutable spinning = true
        while spinning do
            match cur with
            | CpsLetVal (v, rhs, b) -> frames.Add(struct (FLetVal(cur, v, rhs), false)); cur <- b
            | CpsLetPrim (v, p, args, b) -> frames.Add(struct (FLetPrim(cur, v, p, args), false)); cur <- b
            | CpsLetLoad (v, w, k, ptr, b) -> frames.Add(struct (FLetLoad(cur, v, w, k, ptr), false)); cur <- b
            | CpsStore (w, ptr, value, b) -> frames.Add(struct (FStore(cur, w, ptr, value), false)); cur <- b
            | CpsLetAllocBox (v, init, b) -> frames.Add(struct (FLetAllocBox(cur, v, init), false)); cur <- b
            | CpsLetLoadBox (v, box, b) -> frames.Add(struct (FLetLoadBox(cur, v, box), false)); cur <- b
            | CpsStoreBox (box, value, b) -> frames.Add(struct (FStoreBox(cur, box, value), false)); cur <- b
            | CpsLetMakeClosure (v, fn, caps, b) -> frames.Add(struct (FLetMakeClosure(cur, v, fn, caps), false)); cur <- b
            | CpsLetEnvGet (v, slot, b) -> frames.Add(struct (FLetEnvGet(cur, v, slot), false)); cur <- b
            | CpsLetJsPropGet (v, o, p, b) -> frames.Add(struct (FLetJsPropGet(cur, v, o, p), false)); cur <- b
            | CpsJsPropSet (o, p, val', b) -> frames.Add(struct (FJsPropSet(cur, o, p, val'), false)); cur <- b
            | CpsLetJsPropGetDyn (v, o, k, b) -> frames.Add(struct (FLetJsPropGetDyn(cur, v, o, k), false)); cur <- b
            | CpsJsPropSetDyn (o, k, val', b) -> frames.Add(struct (FJsPropSetDyn(cur, o, k, val'), false)); cur <- b
            | CpsLetJsNewArray (v, es, b) -> frames.Add(struct (FLetJsNewArray(cur, v, es), false)); cur <- b
            | CpsLetFuncAddr (v, fn, b) -> frames.Add(struct (FLetFuncAddr(cur, v, fn), false)); cur <- b
            | CpsLetICGet (v, o, ph, addr, b) -> frames.Add(struct (FLetICGet(cur, v, o, ph, addr), false)); cur <- b
            | CpsPushCatch (h, b) -> frames.Add(struct (FPushCatch(cur, h), false)); cur <- b
            | CpsPopCatch b -> frames.Add(struct (FPopCatch cur, false)); cur <- b
            | _ -> spinning <- false

        let sinkIntoBranch (cond: CpsValue) (thn0: CpsExpr) (els0: CpsExpr) (mkIf: CpsExpr -> CpsExpr -> CpsExpr) =
            let thn1, tc = walk thn0
            let els1, fc = walk els0
            let mutable thn = thn1
            let mutable els = els1
            let mutable sankAny = false
            if frames.Count > 0 then
                match tryCollectFreeVarsBudget 256 thn, tryCollectFreeVarsBudget 256 els with
                | Some thnUsed, Some elsUsed ->
                    let stayUsed = HashSet<Ident>()
                    iterValVar (fun id -> stayUsed.Add id |> ignore) cond
                    let mutable scanned = 0
                    let mutable idx = frames.Count - 1
                    while idx >= 0 && scanned < 16 do
                        let struct (fr, _) = frames.[idx]
                        match frameDefAndUses fr with
                        | Some (v, canSink, iterUses) when canSink ->
                            scanned <- scanned + 1
                            let inStay = stayUsed.Contains v
                            let inT = thnUsed.Contains v
                            let inE = elsUsed.Contains v
                            if not inStay && inT && not inE then
                                thn <- wrapFrame fr thn
                                iterUses (fun id -> thnUsed.Add id |> ignore)
                                frames.RemoveAt idx
                                sankAny <- true
                                sunk <- sunk + 1L
                            elif not inStay && inE && not inT then
                                els <- wrapFrame fr els
                                iterUses (fun id -> elsUsed.Add id |> ignore)
                                frames.RemoveAt idx
                                sankAny <- true
                                sunk <- sunk + 1L
                            else
                                iterUses (fun id -> stayUsed.Add id |> ignore)
                        | _ ->
                            // Stop sinking past impure/effectful barriers to keep order intact.
                            idx <- -1
                        idx <- idx - 1
                | _ -> ()
            if sankAny || tc || fc then mkIf thn els, true
            else cur, false

        let tail, tc =
            match cur with
            | CpsIfRawBool (c, t, f) -> sinkIntoBranch c t f (fun t' f' -> CpsIfRawBool(c, t', f'))
            | CpsIfTaggedBool (c, t, f) -> sinkIntoBranch c t f (fun t' f' -> CpsIfTaggedBool(c, t', f'))
            | CpsLetCont (name, pars, kind, cb, b) ->
                let cb', cc = walk cb
                let b', bc = walk b
                if cc || bc then CpsLetCont(name, pars, kind, cb', b'), true else cur, false
            | CpsTry (b, cs, ca) ->
                let b', bc = walk b
                let mutable cc = false
                let cs' = cs |> List.map (fun (t, ps, cb) -> let cb', ch = walk cb in if ch then cc <- true; (t, ps, cb') else (t, ps, cb))
                let ca', ac =
                    match ca with
                    | None -> None, false
                    | Some e -> let e', ch = walk e in if ch then Some e', true else ca, false
                if bc || cc || ac then CpsTry(b', cs', ca'), true else cur, false
            | CpsLetRec (fs, b) ->
                let mutable fc = false
                let fs' = fs |> List.map (fun f -> let fb', ch = walk f.Body in if ch then fc <- true; { f with Body = fb' } else f)
                let b', bc = walk b
                if fc || bc then CpsLetRec(fs', b'), true else cur, false
            | _ -> cur, false

        rebuildSpineFlag frames tail tc

    let mutable anyFunChanged = false
    let funs' =
        program.Functions |> List.map (fun f ->
            let body', ch = walk f.Body
            if ch then anyFunChanged <- true; { f with Body = body' } else f)
    let main', mainChanged = walk program.Main
    let result =
        if not anyFunChanged && not mainChanged then program
        else { Functions = (if anyFunChanged then funs' else program.Functions); Main = main' }
    result, { Sunk = sunk }
