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
    MemForwarded: int64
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

type DseStats = {
    StoresRemoved: int64
}

type SinkStats = {
    Sunk: int64
}

let emptyGvnStats =
    { ConstantsFolded = 0L; ExprsSimplified = 0L; GvnHits = 0L; MemGvnHits = 0L; MemForwarded = 0L; BceFolded = 0L; BranchesFolded = 0L }

let emptyLicmStats = { Hoisted = 0L; LoopsTransformed = 0L }
let emptyLsrStats = { Reduced = 0L; LoopsTransformed = 0L }
let emptyDseStats = { StoresRemoved = 0L }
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

let private widthBytes = function
    | W8 -> 1L
    | W16 -> 2L
    | W32 -> 4L
    | W64 -> 8L

let private widthBits = function
    | W8 -> 8L
    | W16 -> 16L
    | W32 -> 32L
    | W64 -> 64L

let private tryLog2Pow2 (k: int64) : int64 option =
    if k > 1L && (k &&& (k - 1L)) = 0L then
        let mutable s = 0L
        let mutable v = k
        while v > 1L do
            v <- v >>> 1
            s <- s + 1L
        Some s
    else None

let private tryFoldFloatIntrinsic (intr: Intrinsic) (args: CpsValue list) : int64 option =
    match intr, args with
    | FloatFromInt, [CpsConst a] ->
        Some (System.BitConverter.DoubleToInt64Bits(float a))
    | FloatAdd, [CpsConst a; CpsConst b] ->
        Some (System.BitConverter.DoubleToInt64Bits(System.BitConverter.Int64BitsToDouble a + System.BitConverter.Int64BitsToDouble b))
    | FloatSub, [CpsConst a; CpsConst b] ->
        Some (System.BitConverter.DoubleToInt64Bits(System.BitConverter.Int64BitsToDouble a - System.BitConverter.Int64BitsToDouble b))
    | FloatMul, [CpsConst a; CpsConst b] ->
        Some (System.BitConverter.DoubleToInt64Bits(System.BitConverter.Int64BitsToDouble a * System.BitConverter.Int64BitsToDouble b))
    | FloatDiv, [CpsConst a; CpsConst b] ->
        Some (System.BitConverter.DoubleToInt64Bits(System.BitConverter.Int64BitsToDouble a / System.BitConverter.Int64BitsToDouble b))
    | _ -> None

let private resolveOrigin (origins: Map<Ident, Ident * int64>) (id: Ident) : Ident * int64 =
    match Map.tryFind id origins with
    | Some pair -> pair
    | None -> id, 0L

/// Lightweight BasicAA: returns true when two accesses of widths `w1`/`w2` at `p1`/`p2`
/// are guaranteed not to alias (disjoint offsets from same root OR distinct roots with at least one fresh).
let private pointersNoAlias
    (origins: Map<Ident, Ident * int64>)
    (fresh: Set<Ident>)
    (p1: CpsValue)
    (w1: Width)
    (p2: CpsValue)
    (w2: Width)
    : bool =
    match p1, p2 with
    | CpsVar v1, CpsVar v2 ->
        let r1, o1 = resolveOrigin origins v1
        let r2, o2 = resolveOrigin origins v2
        if r1 = r2 then
            let b1 = widthBytes w1
            let b2 = widthBytes w2
            // Guard against signed int64 overflow around huge offsets
            (o1 >= System.Int64.MinValue / 2L && o1 <= System.Int64.MaxValue / 2L
             && o2 >= System.Int64.MinValue / 2L && o2 <= System.Int64.MaxValue / 2L)
            && (o1 + b1 <= o2 || o2 + b2 <= o1)
        else
            fresh.Contains r1 || fresh.Contains r2
    | _ -> false

type private PureGvnKey =
    | KOp of Op * GvnValue * GvnValue
    | KIntr of Intrinsic * GvnValue list
    | KBuiltin of string * GvnValue list

type private MemGvnKey =
    | KLoad of Width * GvnValue
    | KLoadBox of GvnValue
    | KMemBuiltin of string * GvnValue list

type private MemEntry = {
    Value: CpsValue
    IsStore: bool
    FromWidth: Width
}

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
    PureDef: Map<Ident, CpsPrim * CpsValue list>
    MemGvn: Map<MemGvnKey, MemEntry>
    PtrOrigin: Map<Ident, Ident * int64>
    FreshAllocs: Set<Ident>
    ZeroExt32: Set<Ident>
    CmpDefs: Map<Ident, CmpFact>
    Facts: Set<RelFact>
    TrueGuards: Set<Ident>
    SmiProven: Set<Ident>
    IntBounds: Map<Ident, int64 * int64>
}

let private emptyGvnEnv =
    { Aliases = Map.empty
      PureGvn = Map.empty
      PureDef = Map.empty
      MemGvn = Map.empty
      PtrOrigin = Map.empty
      FreshAllocs = Set.empty
      ZeroExt32 = Set.empty
      CmpDefs = Map.empty
      Facts = Set.empty
      TrueGuards = Set.empty
      SmiProven = Set.empty
      IntBounds = Map.empty }

let private intersectBound (bounds: Map<Ident, int64 * int64>) (id: Ident) (lo: int64) (hi: int64) : Map<Ident, int64 * int64> =
    if lo > hi then bounds
    else
        match Map.tryFind id bounds with
        | Some (oldLo, oldHi) ->
            let nlo = max oldLo lo
            let nhi = min oldHi hi
            if nlo <= nhi then Map.add id (nlo, nhi) bounds else bounds
        | None -> Map.add id (lo, hi) bounds

let private tryGetBound (bounds: Map<Ident, int64 * int64>) (v: CpsValue) : (int64 * int64) option =
    match v with
    | CpsConst c -> Some (c, c)
    | CpsVar id -> Map.tryFind id bounds

let private boundAddSafe (lo1: int64, hi1: int64) (lo2: int64, hi2: int64) : (int64 * int64) option =
    let halfMax = System.Int64.MaxValue / 2L
    let halfMin = System.Int64.MinValue / 2L
    if lo1 >= halfMin && hi1 <= halfMax && lo2 >= halfMin && hi2 <= halfMax then
        Some (lo1 + lo2, hi1 + hi2)
    else None

let private boundSubSafe (lo1: int64, hi1: int64) (lo2: int64, hi2: int64) : (int64 * int64) option =
    let halfMax = System.Int64.MaxValue / 2L
    let halfMin = System.Int64.MinValue / 2L
    if lo1 >= halfMin && hi1 <= halfMax && lo2 >= halfMin && hi2 <= halfMax then
        Some (lo1 - hi2, hi1 - lo2)
    else None

let private recordBoundsFromCmp (bounds: Map<Ident, int64 * int64>) (cf: CmpFact) : Map<Ident, int64 * int64> =
    let mutable b = bounds
    let lhsB = tryGetBound b cf.Lhs
    let rhsB = tryGetBound b cf.Rhs
    let w = cf.Width
    if w = W64 || w = W32 then
        if not cf.Unsigned then
            match cf.Lhs, cf.Cmp, rhsB with
            | CpsVar x, Lt, Some (_, rhi) when rhi > System.Int64.MinValue -> b <- intersectBound b x System.Int64.MinValue (rhi - 1L)
            | CpsVar x, Le, Some (_, rhi) -> b <- intersectBound b x System.Int64.MinValue rhi
            | CpsVar x, Gt, Some (rlo, _) when rlo < System.Int64.MaxValue -> b <- intersectBound b x (rlo + 1L) System.Int64.MaxValue
            | CpsVar x, Ge, Some (rlo, _) -> b <- intersectBound b x rlo System.Int64.MaxValue
            | CpsVar x, Eq, Some (rlo, rhi) -> b <- intersectBound b x rlo rhi
            | CpsVar x, Ne, Some (rlo, rhi) when rlo = rhi ->
                match Map.tryFind x b with
                | Some (xlo, xhi) when xhi = rhi && xlo < xhi -> b <- Map.add x (xlo, xhi - 1L) b
                | Some (xlo, xhi) when xlo = rlo && xlo < xhi -> b <- Map.add x (xlo + 1L, xhi) b
                | _ -> ()
            | _ -> ()
            match cf.Rhs, cf.Cmp, lhsB with
            | CpsVar y, Lt, Some (llo, _) when llo < System.Int64.MaxValue -> b <- intersectBound b y (llo + 1L) System.Int64.MaxValue
            | CpsVar y, Le, Some (llo, _) -> b <- intersectBound b y llo System.Int64.MaxValue
            | CpsVar y, Gt, Some (_, lhi) when lhi > System.Int64.MinValue -> b <- intersectBound b y System.Int64.MinValue (lhi - 1L)
            | CpsVar y, Ge, Some (_, lhi) -> b <- intersectBound b y System.Int64.MinValue lhi
            | CpsVar y, Eq, Some (llo, lhi) -> b <- intersectBound b y llo lhi
            | _ -> ()
        else
            match cf.Lhs, cf.Cmp, rhsB with
            | CpsVar x, Lt, Some (_, rhi) when rhi >= 0L && rhi > 0L -> b <- intersectBound b x 0L (rhi - 1L)
            | CpsVar x, Le, Some (_, rhi) when rhi >= 0L -> b <- intersectBound b x 0L rhi
            | CpsVar x, Eq, Some (rlo, rhi) when rlo >= 0L -> b <- intersectBound b x rlo rhi
            | CpsVar x, Ne, Some (rlo, rhi) when rlo = rhi ->
                match Map.tryFind x b with
                | Some (xlo, xhi) when xhi = rhi && xlo < xhi -> b <- Map.add x (xlo, xhi - 1L) b
                | Some (xlo, xhi) when xlo = rlo && xlo < xhi -> b <- Map.add x (xlo + 1L, xhi) b
                | _ -> ()
            | _ -> ()
    b

let private tryFoldCmpWithBounds (bounds: Map<Ident, int64 * int64>) (op: Op) (a: CpsValue) (b: CpsValue) : int64 option =
    if bounds.IsEmpty then None
    else
        match tryGetBound bounds a, tryGetBound bounds b with
        | Some (alo, ahi), Some (blo, bhi) ->
            match op with
            | ICmp (W64, cmp) ->
                match cmp with
                | Lt -> if ahi < blo then Some 1L elif alo >= bhi then Some 0L else None
                | Le -> if ahi <= blo then Some 1L elif alo > bhi then Some 0L else None
                | Gt -> if alo > bhi then Some 1L elif ahi <= blo then Some 0L else None
                | Ge -> if alo >= bhi then Some 1L elif ahi < blo then Some 0L else None
                | Eq -> if alo = ahi && blo = bhi && alo = blo then Some 1L elif ahi < blo || bhi < alo then Some 0L else None
                | Ne -> if ahi < blo || bhi < alo then Some 1L elif alo = ahi && blo = bhi && alo = blo then Some 0L else None
            | ICmpU (W64, cmp) when alo >= 0L && blo >= 0L ->
                match cmp with
                | Lt -> if ahi < blo then Some 1L elif alo >= bhi then Some 0L else None
                | Le -> if ahi <= blo then Some 1L elif alo > bhi then Some 0L else None
                | Gt -> if alo > bhi then Some 1L elif ahi <= blo then Some 0L else None
                | Ge -> if alo >= bhi then Some 1L elif ahi < blo then Some 0L else None
                | Eq -> if alo = ahi && blo = bhi && alo = blo then Some 1L elif ahi < blo || bhi < alo then Some 0L else None
                | Ne -> if ahi < blo || bhi < alo then Some 1L elif alo = ahi && blo = bhi && alo = blo then Some 0L else None
            | _ -> None
        | _ -> None

let private clearMemGvn (env: GvnEnv) =
    if env.MemGvn.IsEmpty then env else { env with MemGvn = Map.empty }

let private fromGvnValue = function
    | GConst c -> CpsConst c
    | GVar v -> CpsVar v

let private isAllocBytesPrim = function
    | CpsSemanticBuiltin { Name = "AllocBytes" }
    | CpsBuiltin "AllocBytes" -> true
    | _ -> false

let private recordPtrOrigin (env: GvnEnv) (v: Ident) (op: Op) (args: CpsValue list) : Map<Ident, Ident * int64> =
    match op, args with
    | IAdd W64, [CpsVar b; CpsConst off] ->
        let r, bo = resolveOrigin env.PtrOrigin b
        Map.add v (r, bo + off) env.PtrOrigin
    | IAdd W64, [CpsConst off; CpsVar b] ->
        let r, bo = resolveOrigin env.PtrOrigin b
        Map.add v (r, bo + off) env.PtrOrigin
    | ISub W64, [CpsVar b; CpsConst off] ->
        let r, bo = resolveOrigin env.PtrOrigin b
        Map.add v (r, bo - off) env.PtrOrigin
    | _ -> env.PtrOrigin

let private isProvenInSmiRange (env: GvnEnv) (v: CpsValue) : bool =
    match v with
    | CpsConst c -> c >= -268435456L && c <= 268435455L
    | CpsVar id ->
        if env.SmiProven.Contains id then true
        else
            match Map.tryFind id env.IntBounds with
            | Some (lo, hi) when lo >= -268435456L && hi <= 268435455L -> true
            | _ ->
                let checkVarBounded (x: Ident) (delta: int64) =
                    match Map.tryFind x env.IntBounds with
                    | Some (lo, hi) when lo + delta >= -268435456L && hi + delta <= 268435455L && delta >= -268435456L && delta <= 268435455L -> true
                    | _ ->
                        if not (Set.contains (RNonNeg(W64, x)) env.Facts) then false
                        else
                            env.Facts |> Set.exists (function
                                | RLt(W64, GVar y, GConst hi) when y = x && hi <= 268435455L && delta >= 0L && delta <= (268435455L - hi) -> true
                                | RLe(W64, GVar y, GConst hi) when y = x && hi <= 268435455L && delta >= 0L && delta <= (268435455L - hi) -> true
                                | _ -> false)
                if checkVarBounded id 0L then true
                else
                    match Map.tryFind id env.PureDef with
                    | Some (CpsOp (IAdd W64), [CpsVar x; CpsConst c]) -> checkVarBounded x c
                    | Some (CpsOp (IAdd W64), [CpsConst c; CpsVar x]) -> checkVarBounded x c
                    | _ -> false

/// Multi-instruction syntactic InstCombine: constant reassociation, shift chains,
/// Smi/mask/zero-extension cleanup, impossible masked equality, and pow2 strength reduction.
let private tryInstCombine (env: GvnEnv) (op: Op) (a: CpsValue) (b: CpsValue) : Choice<CpsValue, Op * CpsValue * CpsValue> option =
    let lookupOp id =
        match Map.tryFind id env.PureDef with
        | Some (CpsOp innerOp, [ia; ib]) -> Some (innerOp, ia, ib)
        | _ -> None
    match op, a, b with
    // Zero-extension mask elimination: (w32_load & 0xFFFFFFFF) -> w32_load
    | IAnd W64, CpsVar x, CpsConst 0xFFFFFFFFL when env.ZeroExt32.Contains x -> Some (Choice1Of2 (CpsVar x))
    | IAnd W64, CpsConst 0xFFFFFFFFL, CpsVar x when env.ZeroExt32.Contains x -> Some (Choice1Of2 (CpsVar x))
    // Idempotent bitwise identities
    | IAnd _, x, y when sameValue x y -> Some (Choice1Of2 x)
    | IOr _, x, y when sameValue x y -> Some (Choice1Of2 x)
    // Smi tag extraction on freshly tagged Smi: (((r << 3) | 1) & 7) -> 1
    | IAnd _, CpsVar v, CpsConst 7L ->
        match lookupOp v with
        | Some (IOr _, CpsVar sh, CpsConst 1L) ->
            match lookupOp sh with
            | Some (IShl _, _, CpsConst 3L) -> Some (Choice1Of2 (CpsConst 1L))
            | _ -> None
        | _ -> None
    // Smi box-then-unbox cancellation when proven in Smi range
    | IShr W64, CpsVar v, CpsConst 35L ->
        match lookupOp v with
        | Some (IShl W64, CpsVar boxed, CpsConst 32L) ->
            match lookupOp boxed with
            | Some (IOr W32, CpsVar sh, CpsConst 1L) ->
                match lookupOp sh with
                | Some (IShl W32, raw, CpsConst 3L) when isProvenInSmiRange env raw ->
                    Some (Choice1Of2 raw)
                | _ -> None
            | _ -> None
        | _ -> None
    // Impossible masked equality: ((x & m) == c) -> 0 when (c & ~m) != 0
    | ICmp (_, Eq), CpsVar m, CpsConst c ->
        match lookupOp m with
        | Some (IAnd _, _, CpsConst mask) when (c &&& ~~~mask) <> 0L -> Some (Choice1Of2 (CpsConst 0L))
        | _ -> None
    | ICmp (_, Ne), CpsVar m, CpsConst c ->
        match lookupOp m with
        | Some (IAnd _, _, CpsConst mask) when (c &&& ~~~mask) <> 0L -> Some (Choice1Of2 (CpsConst 1L))
        | _ -> None
    // Bounded-int Smi overflow guard folding: (v - (-2^28)) <=u (2^29 - 1) -> 1
    | ICmpU (W64, Le), CpsVar biased, CpsConst 536870911L ->
        match lookupOp biased with
        | Some (ISub W64, v, CpsConst -268435456L) when isProvenInSmiRange env v ->
            Some (Choice1Of2 (CpsConst 1L))
        | _ -> None
    // Constant reassociation: (x op1 c1) op2 c2
    | IAdd w, CpsVar t, CpsConst c2 ->
        match lookupOp t with
        | Some (IAdd w1, x, CpsConst c1) when w1 = w -> Some (Choice2Of2 (IAdd w, x, CpsConst (normalizeInt w (c1 + c2))))
        | Some (ISub w1, x, CpsConst c1) when w1 = w -> Some (Choice2Of2 (IAdd w, x, CpsConst (normalizeInt w (c2 - c1))))
        | _ -> None
    | ISub w, CpsVar t, CpsConst c2 ->
        match lookupOp t with
        | Some (IAdd w1, x, CpsConst c1) when w1 = w -> Some (Choice2Of2 (IAdd w, x, CpsConst (normalizeInt w (c1 - c2))))
        | Some (ISub w1, x, CpsConst c1) when w1 = w -> Some (Choice2Of2 (ISub w, x, CpsConst (normalizeInt w (c1 + c2))))
        | _ -> None
    | IMul w, CpsVar t, CpsConst c2 ->
        match lookupOp t with
        | Some (IMul w1, x, CpsConst c1) when w1 = w -> Some (Choice2Of2 (IMul w, x, CpsConst (normalizeInt w (c1 * c2))))
        | _ ->
            if w = W32 || w = W64 then
                tryLog2Pow2 c2 |> Option.map (fun sh -> Choice2Of2 (IShl w, CpsVar t, CpsConst sh))
            else None
    | IAnd w, CpsVar t, CpsConst c2 ->
        match lookupOp t with
        | Some (IAnd w1, x, CpsConst c1) when w1 = w -> Some (Choice2Of2 (IAnd w, x, CpsConst (normalizeInt w (c1 &&& c2))))
        | _ -> None
    | IOr w, CpsVar t, CpsConst c2 ->
        match lookupOp t with
        | Some (IOr w1, x, CpsConst c1) when w1 = w -> Some (Choice2Of2 (IOr w, x, CpsConst (normalizeInt w (c1 ||| c2))))
        | _ -> None
    | IXor w, CpsVar t, CpsConst c2 ->
        match lookupOp t with
        | Some (IXor w1, x, CpsConst c1) when w1 = w -> Some (Choice2Of2 (IXor w, x, CpsConst (normalizeInt w (c1 ^^^ c2))))
        | _ -> None
    // Shift chain merging: (x sh c1) sh c2 -> x sh (c1 + c2)
    | (IShl w | IShr w | IShrU w), CpsVar t, CpsConst c2 when c2 >= 0L ->
        match lookupOp t with
        | Some (innerOp, x, CpsConst c1) when innerOp = op && c1 >= 0L && (c1 + c2) < widthBits w ->
            Some (Choice2Of2 (op, x, CpsConst (c1 + c2)))
        | _ -> None
    // Power-of-2 strength reduction
    | IMul w, x, CpsConst k when w = W32 || w = W64 ->
        tryLog2Pow2 k |> Option.map (fun sh -> Choice2Of2 (IShl w, x, CpsConst sh))
    | IMul w, CpsConst k, x when w = W32 || w = W64 ->
        tryLog2Pow2 k |> Option.map (fun sh -> Choice2Of2 (IShl w, x, CpsConst sh))
    | IDivU w, x, CpsConst k when w = W32 || w = W64 ->
        tryLog2Pow2 k |> Option.map (fun sh -> Choice2Of2 (IShrU w, x, CpsConst sh))
    | IRemU w, x, CpsConst k when w = W32 || w = W64 ->
        tryLog2Pow2 k |> Option.map (fun _ -> Choice2Of2 (IAnd w, x, CpsConst (k - 1L)))
    | _ -> None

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

let private isBoolDef (env: GvnEnv) (id: Ident) : bool =
    if Map.containsKey id env.CmpDefs then true
    else
        match Map.tryFind id env.PureDef with
        | Some (CpsOp (IAnd (W32 | W64)), [CpsVar a; CpsVar b]) ->
            Map.containsKey a env.CmpDefs && Map.containsKey b env.CmpDefs
        | _ -> false

let rec private recordTrueCondition (env: GvnEnv) (v: Ident) : GvnEnv =
    if env.TrueGuards.Contains v then env
    else
        let env1 = { env with TrueGuards = Set.add v env.TrueGuards }
        match Map.tryFind v env1.CmpDefs with
        | Some cf ->
            let tAliases = Map.add v (CpsConst 1L) env1.Aliases
            let tFacts = recordCmpFact env1.Facts cf
            let tBounds = recordBoundsFromCmp env1.IntBounds cf
            let smiProven' =
                match cf.Cmp, cf.Unsigned, cf.Rhs, cf.Lhs with
                | Le, true, CpsConst 536870911L, CpsVar biased ->
                    match Map.tryFind biased env1.PureDef with
                    | Some (CpsOp (ISub W64), [CpsVar rawV; CpsConst -268435456L]) -> Set.add rawV env1.SmiProven
                    | _ -> env1.SmiProven
                | _ -> env1.SmiProven
            { env1 with Aliases = tAliases; Facts = tFacts; IntBounds = tBounds; SmiProven = smiProven' }
        | None ->
            match Map.tryFind v env1.PureDef with
            | Some (CpsOp (IAnd (W32 | W64)), [CpsVar a; CpsVar b]) when isBoolDef env1 a && isBoolDef env1 b ->
                let env2 = { env1 with Aliases = Map.add v (CpsConst 1L) env1.Aliases }
                let env3 = recordTrueCondition env2 a
                recordTrueCondition env3 b
            | _ ->
                let tFacts = Set.add (RNe(W64, GVar v, GConst 0L)) env1.Facts
                { env1 with Facts = tFacts }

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
    let mutable memForwarded = 0L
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
                        match tryFoldCmpWithFacts env.Facts op a b |> Option.orElseWith (fun () -> tryFoldCmpWithBounds env.IntBounds op a b) with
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
                                let mutable curOp = op
                                let mutable curA = a
                                let mutable curB = b
                                let mutable combinedDirect : CpsValue option = None
                                let mutable rewrote = false
                                match tryInstCombine env op a b with
                                | Some (Choice1Of2 directVal) ->
                                    exprsSimplified <- exprsSimplified + 1L
                                    combinedDirect <- Some directVal
                                | Some (Choice2Of2 (newOp, newA, newB)) ->
                                    exprsSimplified <- exprsSimplified + 1L
                                    curOp <- newOp
                                    curA <- newA
                                    curB <- newB
                                    rewrote <- true
                                | None -> ()
                                match combinedDirect with
                                | Some simp ->
                                    frames.Add(struct (FLetVal(cur, v, simp), true))
                                    match simp with
                                    | CpsConst _ ->
                                        env <- { env with Aliases = Map.add v simp env.Aliases }
                                    | CpsVar u when u <> v && kindsCompatibleForAlias v u ->
                                        env <- { env with Aliases = Map.add v simp env.Aliases }
                                    | _ -> ()
                                    cur <- body
                                | None ->
                                    let ka, kb = if isCommutativeOp curOp then canonicalPair curA curB else curA, curB
                                    let key = KOp(curOp, toGvnValue ka, toGvnValue kb)
                                    let newArgs = [curA; curB]
                                    let newPrim = CpsOp curOp
                                    match Map.tryFind key env.PureGvn with
                                    | Some existing when kindsCompatibleForAlias v existing ->
                                        gvnHits <- gvnHits + 1L
                                        frames.Add(struct (FLetVal(cur, v, CpsVar existing), true))
                                        env <- { env with Aliases = Map.add v (CpsVar existing) env.Aliases }
                                        cur <- body
                                    | _ ->
                                        frames.Add(struct (FLetPrim(cur, v, newPrim, newArgs), argsChanged || rewrote))
                                        let pure' = Map.add key v env.PureGvn
                                        let pureDef' = Map.add v (newPrim, newArgs) env.PureDef
                                        let ptrOrigin' = recordPtrOrigin env v curOp newArgs
                                        let zeroExt' =
                                            match curOp, newArgs with
                                            | IAnd W64, [_; CpsConst m] when m >= 0L && m <= 0xFFFFFFFFL -> Set.add v env.ZeroExt32
                                            | IAnd W64, [CpsConst m; _] when m >= 0L && m <= 0xFFFFFFFFL -> Set.add v env.ZeroExt32
                                            | _ -> env.ZeroExt32
                                        let cmp' =
                                            match curOp with
                                            | ICmp (w, cmp) ->
                                                Map.add v { Width = w; Unsigned = false; Cmp = cmp; Lhs = curA; Rhs = curB } env.CmpDefs
                                            | ICmpU (w, cmp) ->
                                                Map.add v { Width = w; Unsigned = true; Cmp = cmp; Lhs = curA; Rhs = curB } env.CmpDefs
                                            | _ -> env.CmpDefs
                                        let isSmiUnbox =
                                            match curOp, newArgs with
                                            | IShr W64, [CpsVar shl; CpsConst 35L] ->
                                                match Map.tryFind shl env.PureDef with
                                                | Some (CpsOp (IShl W64), [_; CpsConst 32L]) -> true
                                                | _ -> false
                                            | _ -> false
                                        let smiProven' = if isSmiUnbox then Set.add v env.SmiProven else env.SmiProven
                                        let intBounds' =
                                            if isSmiUnbox then
                                                intersectBound env.IntBounds v -268435456L 268435455L
                                            else
                                                match curOp, newArgs with
                                                | IAnd (W32 | W64), [_; CpsConst m] when m >= 0L ->
                                                    Map.add v (0L, m) env.IntBounds
                                                | IAnd (W32 | W64), [CpsConst m; _] when m >= 0L ->
                                                    Map.add v (0L, m) env.IntBounds
                                                | IShrU W32, [_; CpsConst sh] when sh >= 0L && sh < 32L ->
                                                    Map.add v (0L, int64 (0xFFFFFFFFUL >>> int sh)) env.IntBounds
                                                | IAdd W64, [la; lb] ->
                                                    match tryGetBound env.IntBounds la, tryGetBound env.IntBounds lb with
                                                    | Some ba, Some bb ->
                                                        match boundAddSafe ba bb with
                                                        | Some r -> Map.add v r env.IntBounds
                                                        | None -> env.IntBounds
                                                    | _ -> env.IntBounds
                                                | ISub W64, [la; lb] ->
                                                    match tryGetBound env.IntBounds la, tryGetBound env.IntBounds lb with
                                                    | Some ba, Some bb ->
                                                        match boundSubSafe ba bb with
                                                        | Some r -> Map.add v r env.IntBounds
                                                        | None -> env.IntBounds
                                                    | _ -> env.IntBounds
                                                | _ -> env.IntBounds
                                        env <- { env with PureGvn = pure'; PureDef = pureDef'; PtrOrigin = ptrOrigin'; ZeroExt32 = zeroExt'; CmpDefs = cmp'; IntBounds = intBounds'; SmiProven = smiProven' }
                                        cur <- body
                | CpsIntrinsic intr, _ when isPureValueCsePrim prim ->
                    match tryFoldFloatIntrinsic intr args' with
                    | Some fbits ->
                        constantsFolded <- constantsFolded + 1L
                        frames.Add(struct (FLetVal(cur, v, CpsConst fbits), true))
                        env <- { env with Aliases = Map.add v (CpsConst fbits) env.Aliases }
                        cur <- body
                    | None ->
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
                            env <- { env with PureGvn = Map.add key v env.PureGvn; PureDef = Map.add v (prim, args') env.PureDef }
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
                        | Some { Value = CpsVar existing } when kindsCompatibleForAlias v existing ->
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
                            env <- { env with MemGvn = Map.add key { Value = CpsVar v; IsStore = false; FromWidth = W64 } env.MemGvn; Facts = facts' }
                            cur <- body
                    | None ->
                        frames.Add(struct (FLetPrim(cur, v, prim, args'), argsChanged))
                        env <- clearMemGvn env
                        cur <- body
                | _ ->
                    // Impure / unknown primitive: invalidate memory GVN (keep pure GVN).
                    frames.Add(struct (FLetPrim(cur, v, prim, args'), argsChanged))
                    let env' = clearMemGvn env
                    let fresh' = if isAllocBytesPrim prim then Set.add v env'.FreshAllocs else env'.FreshAllocs
                    let env'' =
                        match primName prim with
                        | Some name ->
                            match BuiltinMetadata.tryIntegerResultRange name with
                            | Some (BuiltinMetadata.UnsignedIntegerResult _) ->
                                { env' with FreshAllocs = fresh'; Facts = Set.add (RNonNeg(W64, v)) (Set.add (RNonNeg(W32, v)) env'.Facts) }
                            | None -> { env' with FreshAllocs = fresh' }
                        | None -> { env' with FreshAllocs = fresh' }
                    env <- env''
                    cur <- body

            | CpsLetLoad (v, w, kind, ptr, body) ->
                let ptr' = resV ptr
                let changed = not (sameValue ptr' ptr)
                let key = KLoad(w, toGvnValue ptr')
                let canForward (entry: MemEntry) =
                    match entry.Value with
                    | CpsConst c ->
                        match v.Kind with
                        | ValueSome ValueKind.RawAddr | ValueSome ValueKind.Ref -> None
                        | _ -> Some (CpsConst (int64 (maskUnsigned w c)))
                    | CpsVar existing ->
                        if kindsCompatibleForAlias v existing then
                            if not entry.IsStore || w = W64 || (w = W32 && env.ZeroExt32.Contains existing) then
                                Some (CpsVar existing)
                            else None
                        else None
                match Map.tryFind key env.MemGvn |> Option.bind canForward with
                | Some fwd ->
                    if (Map.find key env.MemGvn).IsStore then memForwarded <- memForwarded + 1L
                    else memGvnHits <- memGvnHits + 1L
                    frames.Add(struct (FLetVal(cur, v, fwd), true))
                    env <- { env with Aliases = Map.add v fwd env.Aliases }
                | _ ->
                    frames.Add(struct (FLetLoad(cur, v, w, kind, ptr'), changed))
                    let zeroExt' = if w = W32 || w = W16 || w = W8 then Set.add v env.ZeroExt32 else env.ZeroExt32
                    let bounds' =
                        match w with
                        | W8 -> Map.add v (0L, 255L) env.IntBounds
                        | W16 -> Map.add v (0L, 65535L) env.IntBounds
                        | _ -> env.IntBounds
                    env <- { env with MemGvn = Map.add key { Value = CpsVar v; IsStore = false; FromWidth = w } env.MemGvn; ZeroExt32 = zeroExt'; IntBounds = bounds' }
                cur <- body

            | CpsStore (w, ptr, value, body) ->
                let ptr' = resV ptr
                let value' = resV value
                let changed = not (sameValue ptr' ptr) || not (sameValue value' value)
                frames.Add(struct (FStore(cur, w, ptr', value'), changed))
                // CpsStore does NOT allocate or trigger GC: preserve BasicAA-disjoint loads & all boxes!
                let mem' =
                    env.MemGvn
                    |> Map.filter (fun k _ ->
                        match k with
                        | KLoad (lw, lptr) -> pointersNoAlias env.PtrOrigin env.FreshAllocs ptr' w (fromGvnValue lptr) lw
                        | KLoadBox _ -> true
                        | KMemBuiltin _ -> false)
                    |> Map.add (KLoad(w, toGvnValue ptr')) { Value = value'; IsStore = true; FromWidth = w }
                env <- { env with MemGvn = mem' }
                cur <- body

            | CpsLetAllocBox (v, init, body) ->
                let init' = resV init
                frames.Add(struct (FLetAllocBox(cur, v, init'), not (sameValue init' init)))
                // Allocation can trigger GC -> clearMemGvn FIRST, then seed fresh box value!
                let cleared = clearMemGvn env
                let fresh' = Set.add v cleared.FreshAllocs
                env <- { cleared with FreshAllocs = fresh'; MemGvn = Map.add (KLoadBox(GVar v)) { Value = init'; IsStore = true; FromWidth = W64 } cleared.MemGvn }
                cur <- body

            | CpsLetLoadBox (v, box, body) ->
                let box' = resV box
                let changed = not (sameValue box' box)
                let key = KLoadBox(toGvnValue box')
                let canFwd =
                    match Map.tryFind key env.MemGvn with
                    | Some { Value = CpsConst c } ->
                        match v.Kind with
                        | ValueSome ValueKind.RawAddr -> None
                        | _ -> Some (CpsConst c)
                    | Some { Value = CpsVar existing } when kindsCompatibleForAlias v existing -> Some (CpsVar existing)
                    | _ -> None
                match canFwd with
                | Some fwd ->
                    if (Map.find key env.MemGvn).IsStore then memForwarded <- memForwarded + 1L
                    else memGvnHits <- memGvnHits + 1L
                    frames.Add(struct (FLetVal(cur, v, fwd), true))
                    env <- { env with Aliases = Map.add v fwd env.Aliases }
                | _ ->
                    frames.Add(struct (FLetLoadBox(cur, v, box'), changed))
                    env <- { env with MemGvn = Map.add key { Value = CpsVar v; IsStore = false; FromWidth = W64 } env.MemGvn }
                cur <- body

            | CpsStoreBox (box, value, body) ->
                let box' = resV box
                let value' = resV value
                let changed = not (sameValue box' box) || not (sameValue value' value)
                frames.Add(struct (FStoreBox(cur, box', value'), changed))
                let gbox = toGvnValue box'
                let boxIsFresh =
                    match gbox with
                    | GVar bid -> env.FreshAllocs.Contains bid
                    | GConst _ -> false
                let mem' =
                    env.MemGvn
                    |> Map.filter (fun k _ ->
                        match k with
                        | KLoad _ -> true
                        | KLoadBox other ->
                            if other = gbox then false
                            else
                                match other with
                                | GVar oid -> boxIsFresh || env.FreshAllocs.Contains oid
                                | GConst _ -> false
                        | KMemBuiltin _ -> false)
                    |> Map.add (KLoadBox gbox) { Value = value'; IsStore = true; FromWidth = W64 }
                env <- { env with MemGvn = mem' }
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
                        env <- recordTrueCondition env c
                    | CpsConst _ -> ()
                    cur <- body

            | _ ->
                spinning <- false

        let tail, tailChanged =
            match cur with
            | CpsLetCont (name, pars, kind, contBody, body) ->
                // Lexical nesting IS dominance: PureGvn, Aliases, CmpDefs, Facts flow into contBody.
                // MemGvn is cleared because contBody may be reached after writes or via backedge.
                let contEnv0 = clearMemGvn env
                let contEnv =
                    if kind <> OneShot || pars.IsEmpty then contEnv0
                    else
                        // Monotone non-negative loop induction seeding for OneShot `CpsLetCont`:
                        // If every entry arg >= 0 and every backedge is `p`, `c >= 0`, or `p + step`
                        // (0 <= step <= 16) guarded by a dominating `p < bound` (bound <= Int64.MaxValue - 16),
                        // then `p >= 0` holds on every iteration.
                        let arity = pars.Length
                        let entries = ResizeArray<CpsValue list>()
                        let backedges = ResizeArray<CpsValue list>()
                        let mutable safeTarget = true
                        let scanApps (dest: ResizeArray<CpsValue list>) (root: CpsExpr) (checkCmp: bool) =
                            let stepDefs = Dictionary<Ident, Ident * int64>()
                            let cmpDefs = Dictionary<Ident, Ident * CpsValue>()
                            let st = Stack<CpsExpr * Set<Ident>>()
                            st.Push(root, Set.empty)
                            while safeTarget && st.Count > 0 do
                                let expr, guardedP = st.Pop()
                                match expr with
                                | CpsAppCont (k, args) ->
                                    if k = name then
                                        if args.Length <> arity then safeTarget <- false
                                        else dest.Add args
                                | CpsAppFun (_, _, k) | CpsAppFunIndirect (_, _, k)
                                | CpsAppJsFun (_, _, k) | CpsAppJsFunIndirect (_, _, k)
                                | CpsAppJsClosure (_, _, k) | CpsAppInternalClosure (_, _, k) ->
                                    if k = name then safeTarget <- false
                                | CpsPushCatch (h, b) ->
                                    if h = name then safeTarget <- false
                                    st.Push(b, guardedP)
                                | CpsLetPrim (v, CpsOp (IAdd W64), [CpsVar x; CpsConst step], b) when checkCmp && step >= 0L && step <= 16L ->
                                    stepDefs.[v] <- (x, step)
                                    st.Push(b, guardedP)
                                | CpsLetPrim (v, CpsOp (IAdd W64), [CpsConst step; CpsVar x], b) when checkCmp && step >= 0L && step <= 16L ->
                                    stepDefs.[v] <- (x, step)
                                    st.Push(b, guardedP)
                                | CpsLetPrim (v, CpsOp (ICmp (W64, (Lt | Le))), [CpsVar x; bound], b) when checkCmp ->
                                    let boundOk =
                                        match tryGetBound env.IntBounds bound with
                                        | Some (_, hi) -> hi <= System.Int64.MaxValue - 16L
                                        | None ->
                                            match bound with
                                            | CpsVar bid -> env.SmiProven.Contains bid
                                            | _ -> false
                                    if boundOk then cmpDefs.[v] <- (x, bound)
                                    st.Push(b, guardedP)
                                | CpsIfRawBool (CpsVar c, t, f) ->
                                    let tGuarded =
                                        if checkCmp then
                                            match cmpDefs.TryGetValue c with
                                            | true, (x, _) -> Set.add x guardedP
                                            | false, _ -> guardedP
                                        else guardedP
                                    st.Push(f, guardedP)
                                    st.Push(t, tGuarded)
                                | CpsLetVal (_, _, b) | CpsLetPrim (_, _, _, b) | CpsLetLoad (_, _, _, _, b)
                                | CpsStore (_, _, _, b) | CpsLetAllocBox (_, _, b) | CpsLetLoadBox (_, _, b)
                                | CpsStoreBox (_, _, b) | CpsLetMakeClosure (_, _, _, b) | CpsLetEnvGet (_, _, b)
                                | CpsLetJsPropGet (_, _, _, b) | CpsJsPropSet (_, _, _, b)
                                | CpsLetJsPropGetDyn (_, _, _, b) | CpsJsPropSetDyn (_, _, _, b)
                                | CpsLetJsNewArray (_, _, b) | CpsLetFuncAddr (_, _, b) | CpsLetICGet (_, _, _, _, b)
                                | CpsPopCatch b | CpsGuard (_, _, _, b) -> st.Push(b, guardedP)
                                | CpsLetCont (_, _, _, cb, b) -> st.Push(b, guardedP); st.Push(cb, guardedP)
                                | CpsIfRawBool (_, t, f) | CpsIfTaggedBool (_, t, f) -> st.Push(f, guardedP); st.Push(t, guardedP)
                                | CpsTry (b, cs, ca) ->
                                    st.Push(b, guardedP)
                                    for _, _, cb in cs do st.Push(cb, guardedP)
                                    ca |> Option.iter (fun h -> st.Push(h, guardedP))
                                | CpsLetRec (fs, b) ->
                                    st.Push(b, guardedP)
                                    for f in fs do st.Push(f.Body, Set.empty)
                                | _ -> ()
                            stepDefs, cmpDefs
                        let _, _ = scanApps entries body false
                        if not safeTarget || entries.Count = 0 then contEnv0
                        else
                            let stepDefs, _ = scanApps backedges contBody true
                            if not safeTarget || backedges.Count = 0 then contEnv0
                            else
                                // Also record which backedge CpsAppCont sites are strictly dominated by `p < bound`
                                let backGuarded = HashSet<int * int>() // (backIdx, paramIdx)
                                let mutable bi = 0
                                let cmpDefs2 = Dictionary<Ident, Ident>()
                                let st2 = Stack<CpsExpr * Set<Ident>>()
                                st2.Push(contBody, Set.empty)
                                while st2.Count > 0 do
                                    let expr, guardedP = st2.Pop()
                                    match expr with
                                    | CpsAppCont (k, _) when k = name ->
                                        pars |> List.iteri (fun pi p ->
                                            if guardedP.Contains p then backGuarded.Add(bi, pi) |> ignore)
                                        bi <- bi + 1
                                    | CpsLetPrim (v, CpsOp (ICmp (W64, (Lt | Le))), [CpsVar x; bound], b) ->
                                        let boundOk =
                                            match tryGetBound env.IntBounds bound with
                                            | Some (_, hi) -> hi <= System.Int64.MaxValue - 16L
                                            | None ->
                                                match bound with
                                                | CpsVar bid -> env.SmiProven.Contains bid
                                                | _ -> false
                                        if boundOk then cmpDefs2.[v] <- x
                                        st2.Push(b, guardedP)
                                    | CpsIfRawBool (CpsVar c, t, f) ->
                                        let tG =
                                            match cmpDefs2.TryGetValue c with
                                            | true, x -> Set.add x guardedP
                                            | false, _ -> guardedP
                                        st2.Push(f, guardedP)
                                        st2.Push(t, tG)
                                    | CpsLetVal (_, _, b) | CpsLetPrim (_, _, _, b) | CpsLetLoad (_, _, _, _, b)
                                    | CpsStore (_, _, _, b) | CpsLetAllocBox (_, _, b) | CpsLetLoadBox (_, _, b)
                                    | CpsStoreBox (_, _, b) | CpsLetMakeClosure (_, _, _, b) | CpsLetEnvGet (_, _, b)
                                    | CpsLetJsPropGet (_, _, _, b) | CpsJsPropSet (_, _, _, b)
                                    | CpsLetJsPropGetDyn (_, _, _, b) | CpsJsPropSetDyn (_, _, _, b)
                                    | CpsLetJsNewArray (_, _, b) | CpsLetFuncAddr (_, _, b) | CpsLetICGet (_, _, _, _, b)
                                    | CpsPushCatch (_, b) | CpsPopCatch b | CpsGuard (_, _, _, b) -> st2.Push(b, guardedP)
                                    | CpsLetCont (_, _, _, cb, b) -> st2.Push(b, guardedP); st2.Push(cb, guardedP)
                                    | CpsIfRawBool (_, t, f) | CpsIfTaggedBool (_, t, f) -> st2.Push(f, guardedP); st2.Push(t, guardedP)
                                    | CpsTry (b, cs, ca) ->
                                        st2.Push(b, guardedP)
                                        for _, _, cb in cs do st2.Push(cb, guardedP)
                                        ca |> Option.iter (fun h -> st2.Push(h, guardedP))
                                    | CpsLetRec (fs, b) ->
                                        st2.Push(b, guardedP)
                                        for f in fs do st2.Push(f.Body, Set.empty)
                                    | _ -> ()
                                let mutable facts' = contEnv0.Facts
                                let mutable bounds' = contEnv0.IntBounds
                                pars |> List.iteri (fun pi p ->
                                    let entriesNonNeg =
                                        entries |> Seq.forall (fun args ->
                                            match tryGetBound env.IntBounds args.[pi] with
                                            | Some (lo, _) -> lo >= 0L
                                            | None -> false)
                                    if entriesNonNeg then
                                        let backsOk =
                                            backedges |> Seq.mapi (fun bIdx args -> bIdx, args.[pi]) |> Seq.forall (fun (bIdx, arg) ->
                                                match arg with
                                                | CpsConst c -> c >= 0L
                                                | CpsVar vid when vid = p -> true
                                                | CpsVar vid ->
                                                    match stepDefs.TryGetValue vid with
                                                    | true, (baseV, _step) -> baseV = p && backGuarded.Contains(bIdx, pi)
                                                    | false, _ -> false)
                                        if backsOk then
                                            facts' <- Set.add (RNonNeg(W64, p)) facts'
                                            bounds' <- intersectBound bounds' p 0L System.Int64.MaxValue)
                                { contEnv0 with Facts = facts'; IntBounds = bounds' }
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
                                let tEnv = recordTrueCondition env c
                                let eFacts = recordCmpFact env.Facts { cf with Cmp = negateCmp cf.Cmp }
                                let eBounds = recordBoundsFromCmp env.IntBounds { cf with Cmp = negateCmp cf.Cmp }
                                tEnv,
                                { env with Aliases = eAliases; Facts = eFacts; IntBounds = eBounds }
                            | None ->
                                recordTrueCondition env c,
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
      MemForwarded = memForwarded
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

let private licmCounter = ref 0

let private freshLicmIdent (prefix: string) : Ident =
    let n = System.Threading.Interlocked.Increment(licmCounter)
    Ident.gen (sprintf "__licm_%s_%d" prefix n)

let private countContApps (target: Ident) (root: CpsExpr) : int =
    let mutable count = 0
    let st = Stack<CpsExpr>()
    st.Push root
    while st.Count > 0 do
        match st.Pop() with
        | CpsAppCont (k, _) -> if k = target then count <- count + 1
        | CpsAppFun (_, _, k) | CpsAppFunIndirect (_, _, k)
        | CpsAppJsFun (_, _, k) | CpsAppJsFunIndirect (_, _, k)
        | CpsAppJsClosure (_, _, k) | CpsAppInternalClosure (_, _, k) -> if k = target then count <- count + 1
        | CpsPushCatch (h, b) -> if h = target then count <- count + 1; st.Push b
        | CpsLetVal (_, _, b) | CpsLetPrim (_, _, _, b) | CpsLetLoad (_, _, _, _, b)
        | CpsStore (_, _, _, b) | CpsLetAllocBox (_, _, b) | CpsLetLoadBox (_, _, b)
        | CpsStoreBox (_, _, b) | CpsLetMakeClosure (_, _, _, b) | CpsLetEnvGet (_, _, b)
        | CpsLetJsPropGet (_, _, _, b) | CpsJsPropSet (_, _, _, b)
        | CpsLetJsPropGetDyn (_, _, _, b) | CpsJsPropSetDyn (_, _, _, b)
        | CpsLetJsNewArray (_, _, b) | CpsLetFuncAddr (_, _, b) | CpsLetICGet (_, _, _, _, b)
        | CpsPopCatch b | CpsGuard (_, _, _, b) -> st.Push b
        | CpsLetCont (_, _, _, cb, b) -> st.Push b; st.Push cb
        | CpsIfRawBool (_, t, f) | CpsIfTaggedBool (_, t, f) -> st.Push f; st.Push t
        | CpsTry (b, cs, ca) ->
            st.Push b
            for _, _, cb in cs do st.Push cb
            ca |> Option.iter st.Push
        | CpsLetRec (fs, b) ->
            st.Push b
            for f in fs do st.Push f.Body
        | CpsThrow _ | CpsTransfer _ | CpsHalt _ -> ()
    count

let private exprCallsCont (target: Ident) (root: CpsExpr) : bool =
    countContApps target root > 0

let private collectUsedVarsInExpr (root: CpsExpr) : HashSet<Ident> =
    let used = HashSet<Ident>()
    let addV = iterValVar (fun id -> used.Add id |> ignore)
    let addVs = iterValsVars (fun id -> used.Add id |> ignore)
    let st = Stack<CpsExpr>()
    st.Push root
    while st.Count > 0 do
        match st.Pop() with
        | CpsLetVal (_, v, b) -> addV v; st.Push b
        | CpsLetPrim (_, _, args, b) -> addVs args; st.Push b
        | CpsLetLoad (_, _, _, ptr, b) -> addV ptr; st.Push b
        | CpsStore (_, ptr, v, b) -> addV ptr; addV v; st.Push b
        | CpsLetAllocBox (_, init, b) -> addV init; st.Push b
        | CpsLetLoadBox (_, box, b) -> addV box; st.Push b
        | CpsStoreBox (box, v, b) -> addV box; addV v; st.Push b
        | CpsLetMakeClosure (_, _, caps, b) -> addVs caps; st.Push b
        | CpsLetEnvGet (_, _, b) -> st.Push b
        | CpsLetJsPropGet (_, o, _, b) -> addV o; st.Push b
        | CpsJsPropSet (o, _, v, b) -> addV o; addV v; st.Push b
        | CpsLetJsPropGetDyn (_, o, k, b) -> addV o; addV k; st.Push b
        | CpsJsPropSetDyn (o, k, v, b) -> addV o; addV k; addV v; st.Push b
        | CpsLetJsNewArray (_, es, b) -> addVs es; st.Push b
        | CpsLetFuncAddr (_, _, b) -> st.Push b
        | CpsLetICGet (_, o, _, _, b) -> addV o; st.Push b
        | CpsPushCatch (_, b) | CpsPopCatch b -> st.Push b
        | CpsGuard (c, _, la, b) -> addV c; addVs la; st.Push b
        | CpsLetCont (_, _, _, cb, b) -> st.Push b; st.Push cb
        | CpsAppCont (_, args) -> addVs args
        | CpsIfRawBool (c, t, f) | CpsIfTaggedBool (c, t, f) -> addV c; st.Push f; st.Push t
        | CpsAppFun (_, args, _) | CpsAppJsFun (_, args, _) -> addVs args
        | CpsAppFunIndirect (a, args, _) | CpsAppJsFunIndirect (a, args, _) -> addV a; addVs args
        | CpsAppJsClosure (cl, args, _) | CpsAppInternalClosure (cl, args, _) -> addV cl; addVs args
        | CpsTry (b, cs, ca) ->
            st.Push b
            for _, _, cb in cs do st.Push cb
            ca |> Option.iter st.Push
        | CpsThrow (_, payload) -> addVs payload
        | CpsTransfer (_, la) -> addVs la
        | CpsLetRec (fs, b) ->
            st.Push b
            for f in fs do st.Push f.Body
        | CpsHalt v -> addV v
    used

/// Try guarded-preheader LICM for `while (cond)`-shaped loops:
///   let cont K_loop(pars) = <pure prefix>; if cond then <loopArm> else <exitArm>
///   in <rest with single call K_loop(entryArgs)>
/// Rewrites into:
///   let cont K_exit(exitPars) = exitArm in
///   <peeled pure prefix with pars->entryArgs & fresh temps>
///   if cond_entry then
///     <hoisted invariant loads/guards remapped to entryArgs>
///     let cont K_loop(pars) = <pure prefix>; if cond then <loopArm - hoisted> else K_exit(exitLoopArgs)
///     in <rest>
///   else K_exit(exitEntryArgs)
let private tryGuardedPreheaderLicm
    (loopK: Ident)
    (pars: Ident list)
    (contBody: CpsExpr)
    (rest: CpsExpr)
    (hasMemWrite: bool)
    (loopLocals: HashSet<Ident>)
    (entryArgsOpt: CpsValue list option)
    : (CpsExpr * int) option =
    if hasMemWrite then None
    else
        match entryArgsOpt with
        | None -> None
        | Some entryArgs when countContApps loopK rest <> 1 -> None
        | Some entryArgs ->
            // Scan pure prefix before CpsIfRawBool
            let headerPrefix = ResizeArray<CpsExpr>()
            let headerDefs = HashSet<Ident>()
            let mutable cur = contBody
            let mutable ok = true
            while ok do
                match cur with
                | CpsLetVal (v, _, b) ->
                    headerPrefix.Add cur
                    headerDefs.Add v |> ignore
                    cur <- b
                | CpsLetPrim (v, prim, _, b) when isPureTotalPrim prim ->
                    headerPrefix.Add cur
                    headerDefs.Add v |> ignore
                    cur <- b
                | _ -> ok <- false
            match cur with
            | CpsIfRawBool (cond, armA, armB) ->
                let aLoops = exprCallsCont loopK armA
                let bLoops = exprCallsCont loopK armB
                if aLoops = bLoops then None
                else
                    let loopOnTrue = aLoops
                    let loopArm = if loopOnTrue then armA else armB
                    let exitArm = if loopOnTrue then armB else armA
                    let paramToEntry = List.fold2 (fun m p a -> Map.add p a m) Map.empty pars entryArgs
                    let hasSafept = lazy (hasSafepointOrAlloc contBody)
                    let hoisted = ResizeArray<CpsExpr>()
                    let hoistedVars = HashSet<Ident>()
                    let isInvVal = function
                        | CpsConst _ -> true
                        | CpsVar id -> not (loopLocals.Contains id) || hoistedVars.Contains id
                    let isInvVals (vs: CpsValue list) = vs |> List.forall isInvVal
                    let isSafeHoistVar (v: Ident) = not (isRawAddrIdent v) || not hasSafept.Value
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
                    let mutable lc = loopArm
                    let mutable spinning = true
                    while spinning && hoisted.Count < maxHoistedPerLoop do
                        match lc with
                        | CpsLetVal (v, rhs, b) ->
                            if isInvVal rhs && isSafeHoistVar v then
                                hoisted.Add lc
                                hoistedVars.Add v |> ignore
                            else
                                kept.Add(struct (FLetVal(lc, v, rhs), false))
                            lc <- b
                        | CpsLetPrim (v, prim, args, b) ->
                            let isLen = match primName prim with Some n -> isImmutableLengthBuiltin n | None -> false
                            if (isPureTotalPrim prim || isCsePurePrim prim || isLen) && isInvVals args && isSafeHoistVar v then
                                hoisted.Add lc
                                hoistedVars.Add v |> ignore
                            else
                                kept.Add(struct (FLetPrim(lc, v, prim, args), false))
                            lc <- b
                        | CpsLetLoad (v, w, kind, ptr, b) ->
                            if isInvVal ptr && isSafeHoistVar v then
                                hoisted.Add lc
                                hoistedVars.Add v |> ignore
                            else
                                kept.Add(struct (FLetLoad(lc, v, w, kind, ptr), false))
                            lc <- b
                        | CpsLetLoadBox (v, box, b) ->
                            if isInvVal box && isSafeHoistVar v then
                                hoisted.Add lc
                                hoistedVars.Add v |> ignore
                            else
                                kept.Add(struct (FLetLoadBox(lc, v, box), false))
                            lc <- b
                        | CpsGuard (gcond, siteId, liveArgs, b) ->
                            if isInvVal gcond && List.forall canHoistGuardArg liveArgs then
                                let liveArgs' = List.map remapGuardArg liveArgs
                                hoisted.Add(CpsGuard(gcond, siteId, liveArgs', CpsHalt(CpsConst 0L)))
                            else
                                kept.Add(struct (FGuard(lc, gcond, siteId, liveArgs), false))
                            lc <- b
                        | _ -> spinning <- false
                    if hoisted.Count = 0 then None
                    else
                        let newLoopArm, _ = rebuildSpineFlag kept lc true
                        // Share exitArm via a single continuation K_exit(exitPars) so exit code is never duplicated.
                        let exitUsed = collectUsedVarsInExpr exitArm
                        let exitPairs =
                            List.zip pars entryArgs
                            |> List.filter (fun (p, _) -> exitUsed.Contains p)
                        let exitPars = exitPairs |> List.map fst
                        let exitEntryArgs = exitPairs |> List.map snd
                        let exitLoopArgs = exitPars |> List.map CpsVar
                        let kExit = freshLicmIdent "exit"
                        // Safety: bail if exitArm references any variable bound inside the header prefix (other than loop pars).
                        if headerDefs |> Seq.exists (fun hd -> exitUsed.Contains hd) then None
                        else
                            let exitApp = CpsAppCont(kExit, exitLoopArgs)
                            let innerIf =
                                if loopOnTrue then CpsIfRawBool(cond, newLoopArm, exitApp)
                                else CpsIfRawBool(cond, exitApp, newLoopArm)
                            let mutable newContBody = innerIf
                            for i = headerPrefix.Count - 1 downto 0 do
                                match headerPrefix.[i] with
                                | CpsLetVal (v, rhs, _) -> newContBody <- CpsLetVal(v, rhs, newContBody)
                                | CpsLetPrim (v, prim, args, _) -> newContBody <- CpsLetPrim(v, prim, args, newContBody)
                                | _ -> ()
                            // Peel pure header prefix with pars -> entryArgs and fresh temp binders
                            let subst = Dictionary<Ident, CpsValue>()
                            for (p, ea) in List.zip pars entryArgs do subst.[p] <- ea
                            let substV = function
                                | CpsVar id -> match subst.TryGetValue id with true, r -> r | _ -> CpsVar id
                                | c -> c
                            let peeledPrefix = ResizeArray<CpsExpr>()
                            for i = 0 to headerPrefix.Count - 1 do
                                match headerPrefix.[i] with
                                | CpsLetVal (v, rhs, _) ->
                                    let fv = Ident.renamed v (Ident.name v + "_ph") Ident.Gen
                                    subst.[v] <- CpsVar fv
                                    peeledPrefix.Add(CpsLetVal(fv, substV rhs, CpsHalt(CpsConst 0L)))
                                | CpsLetPrim (v, prim, args, _) ->
                                    let fv = Ident.renamed v (Ident.name v + "_ph") Ident.Gen
                                    subst.[v] <- CpsVar fv
                                    peeledPrefix.Add(CpsLetPrim(fv, prim, List.map substV args, CpsHalt(CpsConst 0L)))
                                | _ -> ()
                            let condEntry = substV cond
                            let loopContNode = CpsLetCont(loopK, pars, OneShot, newContBody, rest)
                            let hoistedLoop = rebuildHoistedPrefix hoisted loopContNode
                            let exitEntryApp = CpsAppCont(kExit, exitEntryArgs)
                            let guardedIf =
                                if loopOnTrue then CpsIfRawBool(condEntry, hoistedLoop, exitEntryApp)
                                else CpsIfRawBool(condEntry, exitEntryApp, hoistedLoop)
                            let withPeeled = rebuildHoistedPrefix peeledPrefix guardedIf
                            // Bind K_exit(exitPars) OUTSIDE the peeled check with fresh param idents so scopes are disjoint.
                            let kExitPars = exitPars |> List.map (fun p -> Ident.renamed p (Ident.name p + "_ex") Ident.Gen)
                            let exitSubst =
                                List.zip exitPars kExitPars |> Map.ofList
                            let rec renameExit e =
                                let subV = function
                                    | CpsVar id -> match Map.tryFind id exitSubst with Some np -> CpsVar np | None -> CpsVar id
                                    | c -> c
                                let subVs = List.map subV
                                match e with
                                | CpsLetVal (v, rhs, b) -> CpsLetVal(v, subV rhs, renameExit b)
                                | CpsLetPrim (v, p, args, b) -> CpsLetPrim(v, p, subVs args, renameExit b)
                                | CpsLetLoad (v, w, k, ptr, b) -> CpsLetLoad(v, w, k, subV ptr, renameExit b)
                                | CpsStore (w, ptr, v, b) -> CpsStore(w, subV ptr, subV v, renameExit b)
                                | CpsLetLoadBox (v, bx, b) -> CpsLetLoadBox(v, subV bx, renameExit b)
                                | CpsStoreBox (bx, v, b) -> CpsStoreBox(subV bx, subV v, renameExit b)
                                | CpsAppCont (k, args) -> CpsAppCont(k, subVs args)
                                | CpsGuard (c, sid, la, b) -> CpsGuard(subV c, sid, subVs la, renameExit b)
                                | CpsTransfer (sid, la) -> CpsTransfer(sid, subVs la)
                                | CpsIfRawBool (c, t, f) -> CpsIfRawBool(subV c, renameExit t, renameExit f)
                                | CpsIfTaggedBool (c, t, f) -> CpsIfTaggedBool(subV c, renameExit t, renameExit f)
                                | CpsHalt v -> CpsHalt(subV v)
                                | CpsThrow (t, ps) -> CpsThrow(t, subVs ps)
                                | CpsLetCont (k, ps, kd, cb, b) -> CpsLetCont(k, ps, kd, renameExit cb, renameExit b)
                                | other -> other
                            // Only run guarded-preheader LICM when exitArm is simple & won't capture shadowed binders.
                            let safeExit =
                                not (exitUsed |> Seq.exists (fun id -> id = loopK))
                            if not safeExit then None
                            else
                                let wrapped = CpsLetCont(kExit, kExitPars, OneShot, renameExit exitArm, withPeeled)
                                Some (wrapped, hoisted.Count)
            | _ -> None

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
                    else
                        let callsLoop, hasMemWrite, loopLocals = scanLoopBody name pars contBody'
                        let entryArgsOpt = if callsLoop then tryGetLoopEntryArgs name pars.Length body' else None
                        match (if callsLoop then tryGuardedPreheaderLicm name pars contBody' body' hasMemWrite loopLocals entryArgsOpt else None) with
                        | Some (rewritten, nHoisted) ->
                            totalHoisted <- totalHoisted + int64 nHoisted
                            loopsTransformed <- loopsTransformed + 1L
                            rewritten, true
                        | None ->
                            if cChanged || bChanged then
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
                | CpsGuard (c, sid, la, b) -> frames.Add(struct (FGuard(cur, c, sid, la), false)); cur <- b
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
// Pass 4: Backward Dead Store Elimination (`dsePass`)
// ============================================================================

[<Struct; StructuralEquality; StructuralComparison>]
type private StoreKey =
    | SMem of width: Width * ptr: GvnValue
    | SBox of box: GvnValue

/// Stack-safe bottom-up dead store elimination respecting BasicAA (`pointersNoAlias`).
/// Conservatively clears must-overwrite sets at guards, calls, returns, throws, catches,
/// allocations, and continuation boundaries so no observable store is ever dropped.
let dsePass (program: CpsProgram) : CpsProgram * DseStats =
    let mutable storesRemoved = 0L

    let rec walk (origins0: Map<Ident, Ident * int64>) (fresh0: Set<Ident>) (root: CpsExpr) : CpsExpr * bool * Set<StoreKey> =
        let frames = ResizeArray<struct (SpineFrame * bool)>()
        let frameMeta = ResizeArray<struct (Map<Ident, Ident * int64> * Set<Ident>)>()
        let mutable origins = origins0
        let mutable fresh = fresh0
        let mutable cur = root
        let mutable spinning = true
        while spinning do
            match cur with
            | CpsLetVal (v, rhs, b) ->
                frameMeta.Add(struct (origins, fresh))
                frames.Add(struct (FLetVal(cur, v, rhs), false))
                cur <- b
            | CpsLetPrim (v, prim, args, b) ->
                frameMeta.Add(struct (origins, fresh))
                frames.Add(struct (FLetPrim(cur, v, prim, args), false))
                match prim with
                | CpsOp op ->
                    match op, args with
                    | IAdd W64, [CpsVar baseId; CpsConst off]
                    | IAdd W64, [CpsConst off; CpsVar baseId] ->
                        let r, bo = resolveOrigin origins baseId
                        origins <- Map.add v (r, bo + off) origins
                    | ISub W64, [CpsVar baseId; CpsConst off] ->
                        let r, bo = resolveOrigin origins baseId
                        origins <- Map.add v (r, bo - off) origins
                    | _ -> ()
                | _ when isAllocBytesPrim prim ->
                    fresh <- Set.add v fresh
                | _ -> ()
                cur <- b
            | CpsLetLoad (v, w, k, ptr, b) ->
                frameMeta.Add(struct (origins, fresh))
                frames.Add(struct (FLetLoad(cur, v, w, k, ptr), false))
                cur <- b
            | CpsStore (w, ptr, value, b) ->
                frameMeta.Add(struct (origins, fresh))
                frames.Add(struct (FStore(cur, w, ptr, value), false))
                cur <- b
            | CpsLetAllocBox (v, init, b) ->
                frameMeta.Add(struct (origins, fresh))
                frames.Add(struct (FLetAllocBox(cur, v, init), false))
                fresh <- Set.add v fresh
                cur <- b
            | CpsLetLoadBox (v, box, b) ->
                frameMeta.Add(struct (origins, fresh))
                frames.Add(struct (FLetLoadBox(cur, v, box), false))
                cur <- b
            | CpsStoreBox (box, value, b) ->
                frameMeta.Add(struct (origins, fresh))
                frames.Add(struct (FStoreBox(cur, box, value), false))
                cur <- b
            | CpsLetEnvGet (v, slot, b) ->
                frameMeta.Add(struct (origins, fresh))
                frames.Add(struct (FLetEnvGet(cur, v, slot), false))
                cur <- b
            | CpsLetFuncAddr (v, fn, b) ->
                frameMeta.Add(struct (origins, fresh))
                frames.Add(struct (FLetFuncAddr(cur, v, fn), false))
                cur <- b
            | CpsGuard (c, sid, la, b) ->
                frameMeta.Add(struct (origins, fresh))
                frames.Add(struct (FGuard(cur, c, sid, la), false))
                cur <- b
            | _ -> spinning <- false

        let mutable tailChanged = false
        let mutable mustAfter = Set.empty
        let tail =
            match cur with
            | CpsIfRawBool (c, t, f) ->
                let t', tc, mt = walk origins fresh t
                let f', fc, mf = walk origins fresh f
                mustAfter <- Set.intersect mt mf
                if tc || fc then tailChanged <- true; CpsIfRawBool(c, t', f') else cur
            | CpsIfTaggedBool (c, t, f) ->
                let t', tc, mt = walk origins fresh t
                let f', fc, mf = walk origins fresh f
                mustAfter <- Set.intersect mt mf
                if tc || fc then tailChanged <- true; CpsIfTaggedBool(c, t', f') else cur
            | CpsLetCont (name, pars, kind, cb, b) ->
                let cb', cc, _ = walk origins fresh cb
                let b', bc, _ = walk origins fresh b
                mustAfter <- Set.empty
                if cc || bc then tailChanged <- true; CpsLetCont(name, pars, kind, cb', b') else cur
            | CpsTry (b, cs, ca) ->
                let b', bc, _ = walk origins fresh b
                let mutable cc = false
                let cs' = cs |> List.map (fun (t, ps, cb) -> let cb', ch, _ = walk origins fresh cb in if ch then cc <- true; (t, ps, cb') else (t, ps, cb))
                let ca', ac =
                    match ca with
                    | None -> None, false
                    | Some e -> let e', ch, _ = walk origins fresh e in if ch then Some e', true else ca, false
                mustAfter <- Set.empty
                if bc || cc || ac then tailChanged <- true; CpsTry(b', cs', ca') else cur
            | CpsLetRec (fs, b) ->
                let mutable fc = false
                let fs' = fs |> List.map (fun f -> let fb', ch, _ = walk Map.empty Set.empty f.Body in if ch then fc <- true; { f with Body = fb' } else f)
                let b', bc, _ = walk origins fresh b
                mustAfter <- Set.empty
                if fc || bc then tailChanged <- true; CpsLetRec(fs', b') else cur
            | CpsLetMakeClosure (v, fn, caps, b) ->
                let b', bc, _ = walk origins fresh b
                mustAfter <- Set.empty
                if bc then tailChanged <- true; CpsLetMakeClosure(v, fn, caps, b') else cur
            | CpsLetJsPropGet (v, o, p, b) ->
                let b', bc, _ = walk origins fresh b
                mustAfter <- Set.empty
                if bc then tailChanged <- true; CpsLetJsPropGet(v, o, p, b') else cur
            | CpsJsPropSet (o, p, v, b) ->
                let b', bc, _ = walk origins fresh b
                mustAfter <- Set.empty
                if bc then tailChanged <- true; CpsJsPropSet(o, p, v, b') else cur
            | CpsLetJsPropGetDyn (v, o, k, b) ->
                let b', bc, _ = walk origins fresh b
                mustAfter <- Set.empty
                if bc then tailChanged <- true; CpsLetJsPropGetDyn(v, o, k, b') else cur
            | CpsJsPropSetDyn (o, k, v, b) ->
                let b', bc, _ = walk origins fresh b
                mustAfter <- Set.empty
                if bc then tailChanged <- true; CpsJsPropSetDyn(o, k, v, b') else cur
            | CpsLetJsNewArray (v, es, b) ->
                let b', bc, _ = walk origins fresh b
                mustAfter <- Set.empty
                if bc then tailChanged <- true; CpsLetJsNewArray(v, es, b') else cur
            | CpsLetICGet (v, o, ph, addr, b) ->
                let b', bc, _ = walk origins fresh b
                mustAfter <- Set.empty
                if bc then tailChanged <- true; CpsLetICGet(v, o, ph, addr, b') else cur
            | CpsPushCatch (h, b) ->
                let b', bc, _ = walk origins fresh b
                mustAfter <- Set.empty
                if bc then tailChanged <- true; CpsPushCatch(h, b') else cur
            | CpsPopCatch b ->
                let b', bc, _ = walk origins fresh b
                mustAfter <- Set.empty
                if bc then tailChanged <- true; CpsPopCatch b' else cur
            | _ -> cur

        // Rebuild backward while applying DSE
        let mutable acc = tail
        let mutable anyChanged = tailChanged
        let mutable i = frames.Count - 1
        while i >= 0 do
            let struct (fr, _) = frames.[i]
            let struct (origAt, freshAt) = frameMeta.[i]
            i <- i - 1
            match fr with
            | FStore (orig, w, ptr, value) ->
                let sk = SMem(w, toGvnValue ptr)
                if mustAfter.Contains sk then
                    storesRemoved <- storesRemoved + 1L
                    anyChanged <- true
                else
                    mustAfter <- Set.add sk mustAfter
                    acc <- if anyChanged then CpsStore(w, ptr, value, acc) else orig
            | FStoreBox (orig, box, value) ->
                let sk = SBox(toGvnValue box)
                if mustAfter.Contains sk then
                    storesRemoved <- storesRemoved + 1L
                    anyChanged <- true
                else
                    mustAfter <- Set.add sk mustAfter
                    acc <- if anyChanged then CpsStoreBox(box, value, acc) else orig
            | FLetLoad (orig, v, w, k, ptr) ->
                if not mustAfter.IsEmpty then
                    mustAfter <-
                        mustAfter |> Set.filter (function
                            | SMem (sw, sptr) -> pointersNoAlias origAt freshAt (fromGvnValue sptr) sw ptr w
                            | SBox _ -> true)
                acc <- if anyChanged then CpsLetLoad(v, w, k, ptr, acc) else orig
            | FLetLoadBox (orig, v, box) ->
                if not mustAfter.IsEmpty then
                    let gb = toGvnValue box
                    let bFresh = match gb with GVar id -> freshAt.Contains id | GConst _ -> false
                    mustAfter <-
                        mustAfter |> Set.filter (function
                            | SMem _ -> true
                            | SBox sb ->
                                sb <> gb && (bFresh || (match sb with GVar sid -> freshAt.Contains sid | GConst _ -> false)))
                acc <- if anyChanged then CpsLetLoadBox(v, box, acc) else orig
            | FLetPrim (orig, v, prim, args) ->
                if not (isPureTotalPrim prim || isPureValueCsePrim prim) then
                    mustAfter <- Set.empty
                acc <- if anyChanged then CpsLetPrim(v, prim, args, acc) else orig
            | FLetAllocBox (orig, v, init) ->
                mustAfter <- Set.empty
                acc <- if anyChanged then CpsLetAllocBox(v, init, acc) else orig
            | FGuard (orig, c, sid, la) ->
                mustAfter <- Set.empty
                acc <- if anyChanged then CpsGuard(c, sid, la, acc) else orig
            | FLetVal (orig, v, rhs) ->
                acc <- if anyChanged then CpsLetVal(v, rhs, acc) else orig
            | FLetEnvGet (orig, v, slot) ->
                acc <- if anyChanged then CpsLetEnvGet(v, slot, acc) else orig
            | FLetFuncAddr (orig, v, fn) ->
                acc <- if anyChanged then CpsLetFuncAddr(v, fn, acc) else orig
            | _ -> ()
        acc, anyChanged, mustAfter

    let mutable anyFunChanged = false
    let funs' =
        program.Functions |> List.map (fun f ->
            let body', ch, _ = walk Map.empty Set.empty f.Body
            if ch then anyFunChanged <- true; { f with Body = body' } else f)
    let main', mainChanged, _ = walk Map.empty Set.empty program.Main
    let result =
        if not anyFunChanged && not mainChanged then program
        else { Functions = (if anyFunChanged then funs' else program.Functions); Main = main' }
    result, { StoresRemoved = storesRemoved }

// ============================================================================
// Pass 5: Lexical cold-branch sinking into adjacent `CpsIf*`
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
