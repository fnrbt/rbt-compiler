/// JavaScript-front-end LowIR passes.
///
/// These are whole-function passes over JS-specific LowIR nodes and builtins
/// (tagged JS ops, known-Smi / known-bool identities, immutable string length,
/// invariant loads and overwritten stores). They are supplied to the
/// generic optimizer through the JavaScript language pack (JavaScriptPack.fs).
module Js.JavaScriptBackend.LowIRPasses

open System.Collections.Generic
open Js.IR.Types
open Js.IR.LowIR
open Js.IR.LowIROptimize

let private jsFoldEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_JS_FOLD") <> "0"

let private jsLicmEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_JS_LICM") <> "0"

// ============================================================================
// Tagged JS value helpers (uses Js.IR.Types.Tag — no raw tag magic numbers)
// ============================================================================

[<Literal>]
let private smiShift = 3

[<Literal>]
let private smiMin = -268435456L // -(1L <<< 28)

[<Literal>]
let private smiMax = 268435455L  //  (1L <<< 28) - 1L

let private isCanonicalTagged32 (v: int64) =
    v = int64 (int32 v) || v = int64 (uint32 v)

let private tryDecodeSmi (v: int64) : int64 voption =
    if (v &&& Tag.Mask) = Tag.Smi && isCanonicalTagged32 v then
        ValueSome(int64 (int32 v >>> smiShift))
    else
        ValueNone

let private tryEncodeSmi (n: int64) : int64 voption =
    if n >= smiMin && n <= smiMax then
        ValueSome(int64 ((int32 n <<< smiShift) ||| int32 Tag.Smi))
    else
        ValueNone

let private isTaggedBoolLit (v: int64) =
    v = Tag.False || v = Tag.True

let private isKnownImmLit (v: int64) =
    (tryDecodeSmi v).IsSome
    || isTaggedBoolLit v
    || v = Tag.Null
    || v = Tag.Undefined

let private boolLit (b: bool) =
    if b then Tag.True else Tag.False

/// Convert a known immediate literal to its ECMAScript ToNumber integer value
/// when that value is an exact integer (Smi, bool, null). Returns ValueNone for
/// undefined (NaN) and any non-immediate literal.
let private tryToExactNumber (v: int64) : int64 voption =
    match tryDecodeSmi v with
    | ValueSome n -> ValueSome n
    | ValueNone ->
        if v = Tag.True then ValueSome 1L
        elif v = Tag.False || v = Tag.Null then ValueSome 0L
        else ValueNone

/// Convert a known immediate literal to its ECMAScript ToBoolean result.
let private tryToBoolean (v: int64) : bool voption =
    if v = Tag.True then ValueSome true
    elif v = Tag.False || v = Tag.Null || v = Tag.Undefined then ValueSome false
    else
        match tryDecodeSmi v with
        | ValueSome n -> ValueSome(n <> 0L)
        | ValueNone -> ValueNone

// ============================================================================
// Scoped mutable fact map (rollback on branches, O(writes) per arm)
// ============================================================================

[<Struct>]
type private ScopedEntry<'K, 'V when 'K: equality> =
    | Entry of key: 'K * prev: 'V voption
    | Reset of data: Dictionary<'K, 'V>

type private ScopedMap<'K, 'V when 'K: equality>() =
    let mutable data = Dictionary<'K, 'V>()
    let log = ResizeArray<ScopedEntry<'K, 'V>>()
    let mutable depth = 0

    member _.TryGet(key: 'K) : 'V voption =
        match data.TryGetValue key with
        | true, v -> ValueSome v
        | false, _ -> ValueNone

    member _.Set(key: 'K, value: 'V) =
        if depth > 0 then
            let prev =
                match data.TryGetValue key with
                | true, old -> ValueSome old
                | false, _ -> ValueNone
            log.Add(Entry(key, prev))
        data.[key] <- value

    member _.Remove(key: 'K) =
        match data.TryGetValue key with
        | true, old ->
            if depth > 0 then log.Add(Entry(key, ValueSome old))
            data.Remove key |> ignore
        | false, _ -> ()

    member _.Clear() =
        if data.Count > 0 then
            if depth > 0 then
                log.Add(Reset data)
                data <- Dictionary<'K, 'V>()
            else
                data.Clear()

    member _.RemoveWhere(pred: KeyValuePair<'K, 'V> -> bool) =
        let mutable toRemove : ResizeArray<'K> = null
        for kv in data do
            if pred kv then
                if isNull toRemove then toRemove <- ResizeArray()
                toRemove.Add kv.Key
        if not (isNull toRemove) then
            for k in toRemove do
                if depth > 0 then
                    log.Add(Entry(k, ValueSome data.[k]))
                data.Remove k |> ignore

    member _.Checkpoint() =
        depth <- depth + 1
        log.Count

    member _.Rollback(mark: int) =
        for i = log.Count - 1 downto mark do
            match log.[i] with
            | Entry(k, ValueSome v) -> data.[k] <- v
            | Entry(k, ValueNone) -> data.Remove k |> ignore
            | Reset old -> data <- old
        log.RemoveRange(mark, log.Count - mark)
        depth <- depth - 1

    member _.Snapshot() =
        Dictionary<'K, 'V>(data)

    member _.LoadFrom(snapshot: Dictionary<'K, 'V>) =
        if depth > 0 then
            log.Add(Reset data)
        data <- Dictionary<'K, 'V>(snapshot)

// ============================================================================
// Common CFG / binder helpers (iterative, stack-safe on deep Expr chains)
// ============================================================================

let private collectMultiLabelBinders (blocks: (string * VReg list * Expr) list) : Dictionary<int, int> =
    let counts = Dictionary<int, int>()
    let bump (id: int) =
        match counts.TryGetValue id with
        | true, c -> counts.[id] <- c + 1
        | false, _ -> counts.[id] <- 1
    let work = Stack<Expr>()
    for (_, pars, body) in blocks do
        for p in pars do bump p.Id
        work.Push body
    while work.Count > 0 do
        let e = work.Pop()
        match exprBinder e with
        | ValueSome v -> bump v.Id
        | ValueNone -> ()
        match e with
        | MultiLabel nested ->
            for (_, pars, body) in nested do
                for p in pars do bump p.Id
                work.Push body
        | Loop(vars, _, _, body, after) ->
            for v in vars do bump v.Id
            work.Push after
            work.Push body
        | _ ->
            iterExprSteps (fun c -> work.Push c) e
    counts

let private hasMultiLabelCycle (blocks: (string * VReg list * Expr) list) : bool =
    let labelSet = HashSet<string>(System.StringComparer.Ordinal)
    for (name, _, _) in blocks do labelSet.Add name |> ignore
    if labelSet.Count = 0 then false
    else
        let adj = Dictionary<string, List<string>>(System.StringComparer.Ordinal)
        for (name, _, body) in blocks do
            let targets = List<string>()
            let seenTargets = HashSet<string>(System.StringComparer.Ordinal)
            let work = Stack<Expr>()
            work.Push body
            while work.Count > 0 do
                let e = work.Pop()
                match e with
                | Goto target | GotoArgs(target, _) ->
                    if labelSet.Contains target && seenTargets.Add target then
                        targets.Add target
                | _ ->
                    iterExprSteps (fun c -> work.Push c) e
            adj.[name] <- targets
        // 3-color DFS: 0 = unvisited, 1 = on stack, 2 = done
        let color = Dictionary<string, int>(System.StringComparer.Ordinal)
        for (name, _, _) in blocks do color.[name] <- 0
        let mutable foundCycle = false
        let dfsStack = Stack<struct (string * int)>()
        for (startName, _, _) in blocks do
            if not foundCycle && color.[startName] = 0 then
                color.[startName] <- 1
                dfsStack.Push(struct (startName, 0))
                while not foundCycle && dfsStack.Count > 0 do
                    let struct (node, idx) = dfsStack.Pop()
                    let nbrs = adj.[node]
                    if idx < nbrs.Count then
                        dfsStack.Push(struct (node, idx + 1))
                        let next = nbrs.[idx]
                        match color.[next] with
                        | 1 -> foundCycle <- true
                        | 0 ->
                            color.[next] <- 1
                            dfsStack.Push(struct (next, 0))
                        | _ -> ()
                    else
                        color.[node] <- 2
        foundCycle

/// True when rebuilding a binding `LetPrim(v, ..., body)` as `LetAtom(v, atom, body)`
/// keeps exact VReg kind consistency (so later alias forwarding never causes a
/// `verifyKinds` mismatch).
let private atomKindCompatibleWith (dst: VReg) (atom: Atom) =
    match atom with
    | Lit _ -> true
    | Vreg src -> src.Kind = dst.Kind

// ============================================================================
// Pass 1: JS constant folding & known-Smi / known-bool simplification
// ============================================================================

[<Struct>]
type private ValFact =
    | ConstVal of lit: int64
    | KnownSmi
    | KnownBool
    | NonNullish

let private factOfAtom (facts: ScopedMap<int, ValFact>) (atom: Atom) : ValFact voption =
    match atom with
    | Lit v ->
        if isKnownImmLit v then ValueSome(ConstVal v) else ValueNone
    | Vreg v ->
        facts.TryGet v.Id

let private resolveConstLit (facts: ScopedMap<int, ValFact>) (atom: Atom) : int64 voption =
    match atom with
    | Lit v -> ValueSome v
    | Vreg v ->
        match facts.TryGet v.Id with
        | ValueSome(ConstVal lit) -> ValueSome lit
        | _ -> ValueNone

let private isKnownSmiAtom (facts: ScopedMap<int, ValFact>) (atom: Atom) =
    match factOfAtom facts atom with
    | ValueSome KnownSmi -> true
    | ValueSome(ConstVal v) -> (tryDecodeSmi v).IsSome
    | _ -> false

let private isKnownBoolAtom (facts: ScopedMap<int, ValFact>) (atom: Atom) =
    match factOfAtom facts atom with
    | ValueSome KnownBool -> true
    | ValueSome(ConstVal v) -> isTaggedBoolLit v
    | _ -> false

let private isKnownNonNaNAtom (facts: ScopedMap<int, ValFact>) (atom: Atom) =
    match factOfAtom facts atom with
    | ValueSome KnownSmi
    | ValueSome KnownBool -> true
    | ValueSome(ConstVal v) -> isKnownImmLit v
    | _ -> false

let private canonicalVReg (aliases: ScopedMap<int, VReg>) (v: VReg) : VReg =
    let mutable cur = v
    let mutable hops = 0
    let mutable more = true
    while more && hops < 32 do
        match aliases.TryGet cur.Id with
        | ValueSome next when next.Id <> cur.Id ->
            cur <- next
            hops <- hops + 1
        | _ -> more <- false
    cur

let private sameVRegAtom (aliases: ScopedMap<int, VReg>) (a: Atom) (b: Atom) =
    match a, b with
    | Vreg va, Vreg vb -> (canonicalVReg aliases va).Id = (canonicalVReg aliases vb).Id
    | _ -> false

let private tryFoldJsArith op aLit bLit =
    match tryToExactNumber aLit, tryToExactNumber bLit with
    | ValueSome x, ValueSome y ->
        match op with
        | JsAdd -> tryEncodeSmi (x + y)
        | JsSub -> tryEncodeSmi (x - y)
        | JsMul ->
            let p = x * y
            // A zero product with a negative factor yields -0, which no Smi holds.
            if p = 0L && (x < 0L || y < 0L) then ValueNone
            else tryEncodeSmi p
        | JsDiv when y <> 0L && x % y = 0L && not (x = 0L && y < 0L) ->
            tryEncodeSmi (x / y)
        | JsMod when y <> 0L ->
            // Remainder takes its sign from the dividend, even for zero.
            let r = x % y
            if r = 0L && x < 0L then ValueNone else tryEncodeSmi r
        | _ -> ValueNone
    | _ -> ValueNone

let private tryFoldJsRel op aLit bLit =
    if aLit = Tag.Undefined || bLit = Tag.Undefined then
        if isKnownImmLit aLit && isKnownImmLit bLit then
            ValueSome(boolLit false)
        else
            ValueNone
    else
        match tryToExactNumber aLit, tryToExactNumber bLit with
        | ValueSome x, ValueSome y ->
            let res =
                match op with
                | JsLt -> x < y
                | JsLe -> x <= y
                | JsGt -> x > y
                | JsGe -> x >= y
                | _ -> false
            ValueSome(boolLit res)
        | _ -> ValueNone

let private tryFoldStrictEq (facts: ScopedMap<int, ValFact>) (aliases: ScopedMap<int, VReg>) isNe a b =
    let wrap eq = ValueSome(boolLit (if isNe then not eq else eq))
    match factOfAtom facts a, factOfAtom facts b with
    | ValueSome(ConstVal al), ValueSome(ConstVal bl) ->
        // Neither operand can be NaN or -0 (both are Smi/bool/null/undefined).
        let eq =
            match tryDecodeSmi al, tryDecodeSmi bl with
            | ValueSome x, ValueSome y -> x = y
            | _ -> al = bl
        wrap eq
    | ValueSome KnownSmi, ValueSome(ConstVal bl) when not (tryDecodeSmi bl).IsSome ->
        wrap false
    | ValueSome(ConstVal al), ValueSome KnownSmi when not (tryDecodeSmi al).IsSome ->
        wrap false
    | ValueSome KnownBool, ValueSome(ConstVal bl) when not (isTaggedBoolLit bl) ->
        wrap false
    | ValueSome(ConstVal al), ValueSome KnownBool when not (isTaggedBoolLit al) ->
        wrap false
    | _ ->
        // Same VReg is strictly equal to itself ONLY if it cannot be NaN.
        if sameVRegAtom aliases a b && isKnownNonNaNAtom facts a then
            wrap true
        else
            ValueNone

let private tryFoldJsPrim
    (facts: ScopedMap<int, ValFact>)
    (aliases: ScopedMap<int, VReg>)
    (dst: VReg)
    (prim: Primop)
    (args: Atom list)
    : (Atom * ValFact voption) voption =
    match prim, args with
    | LowJsOp((JsAdd | JsSub | JsMul | JsDiv | JsMod) as op), [a; b] ->
        // Only discard coercion when the *other* operand is already a Smi.
        // In particular x + 0 can concatenate, and x * 0 can produce -0.
        let identity operand lit =
            match op, tryDecodeSmi lit with
            | (JsAdd | JsSub), ValueSome 0L
            | (JsMul | JsDiv), ValueSome 1L
                when isKnownSmiAtom facts operand && atomKindCompatibleWith dst operand ->
                ValueSome(operand, ValueSome KnownSmi)
            | _ -> ValueNone
        match resolveConstLit facts a, resolveConstLit facts b with
        | ValueSome al, ValueSome bl ->
            match tryFoldJsArith op al bl with
            | ValueSome resLit -> ValueSome(Lit resLit, ValueSome(ConstVal resLit))
            | ValueNone -> ValueNone
        | _, ValueSome bl -> identity a bl
        | ValueSome al, _ when op = JsAdd || op = JsMul -> identity b al
        | _ when op = JsSub && isKnownSmiAtom facts a && sameVRegAtom aliases a b ->
            ValueSome(Lit Tag.Smi, ValueSome(ConstVal Tag.Smi))
        | _ -> ValueNone

    | LowJsOp JsNeg, [a] ->
        match resolveConstLit facts a with
        | ValueSome lit ->
            match tryToExactNumber lit with
            | ValueSome x when x <> 0L ->
                match tryEncodeSmi (-x) with
                | ValueSome n -> ValueSome(Lit n, ValueSome(ConstVal n))
                | ValueNone -> ValueNone
            | _ -> ValueNone
        | _ -> ValueNone

    | LowJsOp((JsLt | JsLe | JsGt | JsGe) as op), [a; b] ->
        match resolveConstLit facts a, resolveConstLit facts b with
        | ValueSome al, ValueSome bl ->
            match tryFoldJsRel op al bl with
            | ValueSome resLit -> ValueSome(Lit resLit, ValueSome(ConstVal resLit))
            | ValueNone -> ValueNone
        | _ -> ValueNone

    | LowJsOp JsStrictEq, [a; b] ->
        match tryFoldStrictEq facts aliases false a b with
        | ValueSome resLit -> ValueSome(Lit resLit, ValueSome(ConstVal resLit))
        | ValueNone -> ValueNone

    | LowJsOp JsStrictNe, [a; b] ->
        match tryFoldStrictEq facts aliases true a b with
        | ValueSome resLit -> ValueSome(Lit resLit, ValueSome(ConstVal resLit))
        | ValueNone -> ValueNone

    // JsTypeOf returns runtime-allocated permanent string offsets stored privately
    // in LowCodeGen.typeofStrings, so it cannot be folded here without a hook.
    | LowJsOp JsTypeOf, _ -> ValueNone

    | _, _ ->
        match primopBuiltinName prim, args with
        // js_bitor(x, mkSmi 0) -> x (when x is known Smi); also constant-fold two Smi lits.
        | Some "js_bitor", [a; b] ->
            match factOfAtom facts a, factOfAtom facts b with
            | ValueSome(ConstVal al), ValueSome(ConstVal bl) ->
                match tryDecodeSmi al, tryDecodeSmi bl with
                | ValueSome x, ValueSome y ->
                    match tryEncodeSmi (int64 (int32 x ||| int32 y)) with
                    | ValueSome res -> ValueSome(Lit res, ValueSome(ConstVal res))
                    | ValueNone -> ValueNone
                | _ -> ValueNone
            | _, ValueSome(ConstVal bl) when tryDecodeSmi bl = ValueSome 0L && isKnownSmiAtom facts a && atomKindCompatibleWith dst a ->
                ValueSome(a, ValueSome KnownSmi)
            | ValueSome(ConstVal al), _ when tryDecodeSmi al = ValueSome 0L && isKnownSmiAtom facts b && atomKindCompatibleWith dst b ->
                ValueSome(b, ValueSome KnownSmi)
            | _ -> ValueNone

        // js_bitand(x, mkSmi -1) -> x (when x is known Smi); also constant-fold two Smi lits.
        | Some "js_bitand", [a; b] ->
            match factOfAtom facts a, factOfAtom facts b with
            | ValueSome(ConstVal al), ValueSome(ConstVal bl) ->
                match tryDecodeSmi al, tryDecodeSmi bl with
                | ValueSome x, ValueSome y ->
                    match tryEncodeSmi (int64 (int32 x &&& int32 y)) with
                    | ValueSome res -> ValueSome(Lit res, ValueSome(ConstVal res))
                    | ValueNone -> ValueNone
                | _ -> ValueNone
            | _, ValueSome(ConstVal bl) when tryDecodeSmi bl = ValueSome -1L && isKnownSmiAtom facts a && atomKindCompatibleWith dst a ->
                ValueSome(a, ValueSome KnownSmi)
            | ValueSome(ConstVal al), _ when tryDecodeSmi al = ValueSome -1L && isKnownSmiAtom facts b && atomKindCompatibleWith dst b ->
                ValueSome(b, ValueSome KnownSmi)
            | _ -> ValueNone

        | Some "js_bitxor", [a; b] ->
            match factOfAtom facts a, factOfAtom facts b with
            | ValueSome(ConstVal al), ValueSome(ConstVal bl) ->
                match tryDecodeSmi al, tryDecodeSmi bl with
                | ValueSome x, ValueSome y ->
                    match tryEncodeSmi (int64 (int32 x ^^^ int32 y)) with
                    | ValueSome res -> ValueSome(Lit res, ValueSome(ConstVal res))
                    | ValueNone -> ValueNone
                | _ -> ValueNone
            | _, ValueSome(ConstVal bl) when tryDecodeSmi bl = ValueSome 0L && isKnownSmiAtom facts a && atomKindCompatibleWith dst a ->
                ValueSome(a, ValueSome KnownSmi)
            | ValueSome(ConstVal al), _ when tryDecodeSmi al = ValueSome 0L && isKnownSmiAtom facts b && atomKindCompatibleWith dst b ->
                ValueSome(b, ValueSome KnownSmi)
            | _ -> ValueNone

        | Some "js_bitnot", [a] ->
            match factOfAtom facts a with
            | ValueSome(ConstVal al) ->
                match tryDecodeSmi al with
                | ValueSome x ->
                    match tryEncodeSmi (int64 (~~~(int32 x))) with
                    | ValueSome res -> ValueSome(Lit res, ValueSome(ConstVal res))
                    | ValueNone -> ValueNone
                | ValueNone -> ValueNone
            | _ -> ValueNone

        | Some "js_shr", [a; b] ->
            match factOfAtom facts a, factOfAtom facts b with
            | ValueSome(ConstVal al), ValueSome(ConstVal bl) ->
                match tryDecodeSmi al, tryDecodeSmi bl with
                | ValueSome x, ValueSome y ->
                    let shift = int (int32 y &&& 31)
                    match tryEncodeSmi (int64 (int32 x >>> shift)) with
                    | ValueSome res -> ValueSome(Lit res, ValueSome(ConstVal res))
                    | ValueNone -> ValueNone
                | _ -> ValueNone
            | _ -> ValueNone

        | Some "js_shl", [a; b] ->
            match factOfAtom facts a, factOfAtom facts b with
            | ValueSome(ConstVal al), ValueSome(ConstVal bl) ->
                match tryDecodeSmi al, tryDecodeSmi bl with
                | ValueSome x, ValueSome y ->
                    let shift = int (int32 y &&& 31)
                    match tryEncodeSmi (int64 (int32 x <<< shift)) with
                    | ValueSome res -> ValueSome(Lit res, ValueSome(ConstVal res))
                    | ValueNone -> ValueNone
                | _ -> ValueNone
            | _ -> ValueNone

        | Some ("to_numeric" | "to_number_runtime"), [a] ->
            if isKnownSmiAtom facts a && atomKindCompatibleWith dst a then
                ValueSome(a, factOfAtom facts a)
            else
                ValueNone

        | Some "toBoolean", [a] ->
            match factOfAtom facts a with
            | ValueSome(ConstVal al) ->
                match tryToBoolean al with
                | ValueSome b ->
                    let res = boolLit b
                    ValueSome(Lit res, ValueSome(ConstVal res))
                | ValueNone -> ValueNone
            | ValueSome KnownBool when atomKindCompatibleWith dst a ->
                ValueSome(a, ValueSome KnownBool)
            | _ -> ValueNone

        | _ -> ValueNone

let private inferJsPrimResultFact (facts: ScopedMap<int, ValFact>) (prim: Primop) (args: Atom list) : ValFact voption =
    match prim, args with
    | LowJsOp(JsLt | JsLe | JsGt | JsGe | JsStrictEq | JsStrictNe | JsEq | JsNe | JsNot), _ ->
        ValueSome KnownBool
    | _, _ ->
        match primopBuiltinName prim, args with
        // Keep the potentially coercing/throwing operation itself. On a
        // normal return a numeric mask can force the result into 29 bits.
        | Some (("js_bitand" | "js_bitor") as name), [a; b] ->
            let fits atom =
                match resolveConstLit facts atom with
                | ValueSome lit ->
                    match tryDecodeSmi lit with
                    | ValueSome mask -> if name = "js_bitand" then mask >= 0L else mask < 0L
                    | ValueNone -> false
                | _ -> false
            if fits a || fits b || (isKnownSmiAtom facts a && isKnownSmiAtom facts b) then ValueSome KnownSmi
            else ValueNone
        | Some ("js_bitxor" | "js_shr"), [a; b]
            when isKnownSmiAtom facts a && isKnownSmiAtom facts b ->
            // 29-bit two's-complement &, |, ^, and arithmetic >> never escape [-2^28, 2^28-1].
            ValueSome KnownSmi
        | Some "js_bitnot", [a] when isKnownSmiAtom facts a ->
            ValueSome KnownSmi
        // Note: js_shl and js_ushr can overflow 29-bit signed Smi range -> NOT marked KnownSmi.
        // These operations return the realm's global object or a boxed
        // receiver. The binding survives calls, not its shape or fields.
        | Some "load_global_this", [] | Some "js_sloppy_this", [_] -> ValueSome NonNullish
        | Some "toBoolean", _ ->
            ValueSome KnownBool
        | _ ->
            ValueNone

let private recordFact (facts: ScopedMap<int, ValFact>) (aliases: ScopedMap<int, VReg>) (v: VReg) (fact: ValFact voption) =
    aliases.Remove v.Id
    match fact with
    | ValueSome f -> facts.Set(v.Id, f)
    | ValueNone -> facts.Remove v.Id

[<NoEquality; NoComparison>]
type private FoldFrame =
    | FoldVisit of expr: Expr
    | FoldPopScope of fMark: int * aMark: int
    | FoldRebuild of orig: Expr * childCount: int * beforePrim: int64 * beforeBranch: int64
    | FoldEnterBranch of expr: Expr * condVReg: int * condFact: ValFact voption
    | FoldEnterPlain of expr: Expr
    | FoldRestoreMap of factsSnap: Dictionary<int, ValFact> * aliasesSnap: Dictionary<int, VReg>

let private foldJsExpr (expr: Expr) : Expr * OptimizeStats =
    let facts = ScopedMap<int, ValFact>()
    let aliases = ScopedMap<int, VReg>()
    let work = Stack<FoldFrame>()
    let results = ResizeArray<Expr>()
    let mutable primFolds = 0L
    let mutable seedsForwarded = 0L
    let mutable branchFolds = 0L

    let pushChildren e count =
        work.Push(FoldRebuild(e, count, primFolds + seedsForwarded, branchFolds))

    let bindReset (v: VReg) =
        aliases.Remove v.Id
        facts.Remove v.Id

    let removeAliasesPointingTo (id: int) =
        aliases.RemoveWhere(fun kv -> kv.Value.Id = id)

    work.Push(FoldVisit expr)
    while work.Count > 0 do
        match work.Pop() with
        | FoldPopScope(fm, am) ->
            facts.Rollback fm
            aliases.Rollback am

        | FoldRestoreMap(fs, als) ->
            facts.LoadFrom fs
            aliases.LoadFrom als

        | FoldEnterBranch(arm, condId, condFact) ->
            let fm = facts.Checkpoint()
            let am = aliases.Checkpoint()
            work.Push(FoldPopScope(fm, am))
            match condFact with
            | ValueSome f -> facts.Set(condId, f)
            | ValueNone -> ()
            work.Push(FoldVisit arm)

        | FoldEnterPlain arm ->
            let fm = facts.Checkpoint()
            let am = aliases.Checkpoint()
            work.Push(FoldPopScope(fm, am))
            work.Push(FoldVisit arm)

        | FoldRebuild(orig, count, bp, bb) ->
            if count = 0 then
                results.Add orig
            elif bp = primFolds + seedsForwarded && bb = branchFolds then
                results.RemoveRange(results.Count - count, count)
                results.Add orig
            else
                let start = results.Count - count
                let mutable i = start
                let next _ =
                    let c = results.[i]
                    i <- i + 1
                    c
                let rebuilt = mapChildren next orig
                results.RemoveRange(start, count)
                results.Add rebuilt

        | FoldVisit e ->
            match e with
            | LetAtom(v, atom, body) ->
                let fm = facts.Checkpoint()
                let am = aliases.Checkpoint()
                work.Push(FoldPopScope(fm, am))
                removeAliasesPointingTo v.Id
                match atom with
                | Lit lit when isKnownImmLit lit ->
                    aliases.Remove v.Id
                    facts.Set(v.Id, ConstVal lit)
                | Lit _ ->
                    bindReset v
                | Vreg src ->
                    let fact = facts.TryGet src.Id
                    recordFact facts aliases v fact
                    if src.Kind = v.Kind then
                        aliases.Set(v.Id, canonicalVReg aliases src)
                pushChildren e 1
                work.Push(FoldVisit body)

            // RequireObjectCoercible tests the tag, not the object's shape.
            // On the false edge the same value stays non-nullish even across
            // user calls. Never reuse the result of a getter or a shape test.
            | LetPrim(mask, LowOp(IAnd W64), [Vreg obj; Lit 6L],
                      (LetPrim(test, LowOp(ICmp(W64, Eq)), [Vreg m; Lit tag],
                               (CaseRawBool(Vreg cond, bad, good) as branch)) as compare))
                when tag = Tag.Null && m = mask && test = cond && obj.Kind = ValueKind.Value
                     && mask <> obj && test <> obj && mask <> test ->
                let fm = facts.Checkpoint()
                let am = aliases.Checkpoint()
                work.Push(FoldPopScope(fm, am))
                removeAliasesPointingTo mask.Id
                removeAliasesPointingTo test.Id
                bindReset mask
                bindReset test
                // Keep both definitions until DCE: either may have other users.
                pushChildren e 1
                pushChildren compare 1
                match facts.TryGet obj.Id with
                | ValueSome NonNullish | ValueSome KnownSmi | ValueSome KnownBool ->
                    branchFolds <- branchFolds + 1L
                    work.Push(FoldVisit good)
                | fact ->
                    pushChildren branch 2
                    let refined = if fact.IsNone then ValueSome NonNullish else fact
                    work.Push(FoldEnterBranch(good, obj.Id, refined))
                    work.Push(FoldEnterPlain bad)

            | LetPrim(v, prim, args, body) ->
                let fm = facts.Checkpoint()
                let am = aliases.Checkpoint()
                work.Push(FoldPopScope(fm, am))
                removeAliasesPointingTo v.Id
                match tryFoldJsPrim facts aliases v prim args with
                | ValueSome(replacement, resFact) ->
                    primFolds <- primFolds + 1L
                    recordFact facts aliases v resFact
                    match replacement with
                    | Vreg src when src.Kind = v.Kind -> aliases.Set(v.Id, canonicalVReg aliases src)
                    | _ -> ()
                    let rewritten = LetAtom(v, replacement, body)
                    pushChildren rewritten 1
                    work.Push(FoldVisit body)
                | ValueNone ->
                    let resFact = inferJsPrimResultFact facts prim args
                    recordFact facts aliases v resFact
                    pushChildren e 1
                    work.Push(FoldVisit body)

            | CaseTaggedBool(cond, thn, els) ->
                let canFoldBranch =
                    System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_FOLD_BRANCHES") <> "0"
                    && match cond with
                       | Lit _ -> true
                       | Vreg _ -> System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_LITERAL_ATOMS") <> "0"
                match (if canFoldBranch then resolveConstLit facts cond else ValueNone) with
                | ValueSome lit when lit = Tag.True ->
                    branchFolds <- branchFolds + 1L
                    work.Push(FoldVisit thn)
                | ValueSome lit when lit = Tag.False ->
                    branchFolds <- branchFolds + 1L
                    work.Push(FoldVisit els)
                | _ ->
                    // LowCodeGen branches to `els` iff cond == Tag.False (4).
                    // Non-boolean constants (null, undefined, Smi 0) take `thn`!
                    pushChildren e 2
                    match cond with
                    | Vreg cv ->
                        work.Push(FoldEnterBranch(els, cv.Id, ValueSome(ConstVal Tag.False)))
                        let thnFact = if isKnownBoolAtom facts cond then ValueSome(ConstVal Tag.True) else ValueNone
                        work.Push(FoldEnterBranch(thn, cv.Id, thnFact))
                    | Lit _ ->
                        work.Push(FoldEnterPlain els)
                        work.Push(FoldEnterPlain thn)

            | CaseRawBool(_, thn, els) ->
                pushChildren e 2
                work.Push(FoldEnterPlain els)
                work.Push(FoldEnterPlain thn)

            | MultiLabel blocks ->
                // A backedge can reassign a register in any block, not just
                // via a label parameter. Do not import its pre-loop value.
                let binders = collectMultiLabelBinders blocks
                let outerFacts = facts.Snapshot()
                let outerAliases = aliases.Snapshot()
                let cleanedFacts = Dictionary<int, ValFact>(outerFacts)
                let cleanedAliases = Dictionary<int, VReg>(outerAliases)
                for pid in binders.Keys do
                    cleanedFacts.Remove pid |> ignore
                    cleanedAliases.Remove pid |> ignore
                let badAliasTargets = ResizeArray<int>()
                for kv in cleanedAliases do
                    if binders.ContainsKey kv.Value.Id then badAliasTargets.Add kv.Key
                for k in badAliasTargets do cleanedAliases.Remove k |> ignore
                pushChildren e blocks.Length
                // Expose literal reduction seeds before the IV pass chooses
                // a guarded loop. Use only facts surviving the binder check.
                let blocks =
                    match blocks with
                    | [(entry, [], GotoArgs(dst, [a; b])); ((header, _, _) as loop)] when dst = header ->
                        let seed = function
                            | Vreg v as arg when v.Kind = ValueKind.Value ->
                                match cleanedFacts.TryGetValue v.Id with
                                | true, ConstVal n when (tryDecodeSmi n).IsSome -> Lit n
                                | _ -> arg
                            | arg -> arg
                        let x, y = seed a, seed b
                        if x = a && y = b then blocks
                        else
                            seedsForwarded <- seedsForwarded + (if x = a || y = b then 1L else 2L)
                            [entry, [], GotoArgs(dst, [x; y]); loop]
                    | _ -> blocks
                work.Push(FoldRestoreMap(outerFacts, outerAliases))
                for (_, _, body) in List.rev blocks do
                    work.Push(FoldVisit body)
                    work.Push(FoldRestoreMap(cleanedFacts, cleanedAliases))

            | Loop(vars, _, _, body, after) ->
                pushChildren e 2
                let outerFacts = facts.Snapshot()
                let outerAliases = aliases.Snapshot()
                work.Push(FoldRestoreMap(outerFacts, outerAliases))
                let loopFacts = Dictionary<int, ValFact>(outerFacts)
                let loopAliases = Dictionary<int, VReg>(outerAliases)
                for v in vars do
                    loopFacts.Remove v.Id |> ignore
                    loopAliases.Remove v.Id |> ignore
                let badAliasTargets = ResizeArray<int>()
                for kv in loopAliases do
                    if vars |> List.exists (fun v -> v.Id = kv.Value.Id) then
                        badAliasTargets.Add kv.Key
                for k in badAliasTargets do loopAliases.Remove k |> ignore
                work.Push(FoldVisit after)
                work.Push(FoldRestoreMap(loopFacts, loopAliases))
                work.Push(FoldVisit body)
                work.Push(FoldRestoreMap(loopFacts, loopAliases))

            | Label(_, body) ->
                let fm = facts.Checkpoint()
                let am = aliases.Checkpoint()
                work.Push(FoldPopScope(fm, am))
                facts.Clear()
                aliases.Clear()
                pushChildren e 1
                work.Push(FoldVisit body)

            | PushCatchFrame(_, _, body, afterBody) ->
                pushChildren e 2
                work.Push(FoldEnterPlain afterBody)
                work.Push(FoldEnterPlain body)

            | Return _ | Goto _ | GotoArgs _ | Throw _ | ThrowWithUnwind _ ->
                results.Add e

            | _ ->
                match exprBinder e with
                | ValueSome v ->
                    let fm = facts.Checkpoint()
                    let am = aliases.Checkpoint()
                    work.Push(FoldPopScope(fm, am))
                    removeAliasesPointingTo v.Id
                    bindReset v
                | ValueNone -> ()
                match exprSingleStep e with
                | ValueSome body ->
                    pushChildren e 1
                    work.Push(FoldVisit body)
                | ValueNone ->
                    results.Add e

    results.[0],
    { emptyStats with
        PrimitiveBindingsRemoved = primFolds
        LiteralBindingsForwarded = seedsForwarded
        BranchesFolded = branchFolds }

// ============================================================================
// Pass 2: Load forwarding, loop-invariant loads and overwritten stores
// ============================================================================

[<Struct>]
type private AtomKey =
    | LitKey of value: int64
    | VregKey of id: int

let private atomKey (a: Atom) =
    match a with
    | Lit v -> LitKey v
    | Vreg v -> VregKey v.Id

let private atomKeyUsesId (id: int) (k: AtomKey) =
    match k with
    | LitKey _ -> false
    | VregKey kid -> kid = id

[<CustomEquality; NoComparison>]
type private EnvGetKey =
    | EnvGetKey of args: AtomKey list
    override this.Equals(other: obj) =
        match other with
        | :? EnvGetKey as o ->
            let (EnvGetKey a) = this
            let (EnvGetKey b) = o
            a = b
        | _ -> false
    override this.GetHashCode() =
        let (EnvGetKey a) = this
        hash a

let private envKeyUsesId (id: int) (EnvGetKey args) =
    args |> List.exists (atomKeyUsesId id)

let private isNonTrappingPureLowOp = function
    | IAdd _ | ISub _ | IMul _
    | IAnd _ | IOr _ | IXor _
    | IShl _ | IShr _ | IShrU _
    | ICmp _ | ICmpU _ -> true
    | IDiv _ | IDivU _ | IRem _ | IRemU _ -> false

/// Strictly conservative allowlist of primops that cannot mutate a captured
/// baseline env slot, cannot run arbitrary JS (getters/setters/proxies/coercions),
/// cannot allocate, and cannot throw/trap.
let private isEnvSafePrim = function
    | LowOp op -> isNonTrappingPureLowOp op
    | LowBuiltin name ->
        name = "js_string_length_value"
        || name = "js_string_char_code_at"
        || name = "baseline_env_slot_get"
    | LowSemanticBuiltin b ->
        b.Name = "js_string_length_value"
        || b.Name = "js_string_char_code_at"
        || b.Name = "baseline_env_slot_get"
    | LowIntrinsic _
    | LowJsOp _ -> false

// Only the static slots emitted by the tier frontend are known not to
// overlap an environment header or parent link. Different closures (and
// different depths) can share an environment; never use that as no-alias.
let private validSlot depth slot =
    depth >= 0L && depth <= int64 System.Int32.MaxValue
    && slot >= 0L && slot <= int64 System.Int32.MaxValue

let private staticSlot (EnvGetKey args) =
    match args with
    | [LitKey 0L; LitKey depth; LitKey index] when validSlot depth index -> ValueSome index
    | _ -> ValueNone

let private slotUnchanged writes key =
    match writes with
    | ValueNone -> false
    | ValueSome slots when Set.isEmpty slots -> true
    | ValueSome slots ->
        match staticSlot key with
        | ValueSome slot -> not (Set.contains slot slots)
        | ValueNone -> false

/// ValueNone means arbitrary effects. Otherwise the only writes are to
/// these static environment slot indices. Heap loads require an empty set.
let private envWrites (expr: Expr) =
    let work = Stack<Expr>()
    work.Push expr
    let mutable safe = true
    let mutable slots = Set.empty
    while safe && work.Count > 0 do
        let e = work.Pop()
        match e with
        | LetAtom(_, _, body)
        | LetLoad(_, _, _, body)
        | LetHeapLoad(_, _, _, _, body)
        | LetPtrAdd(_, _, _, body)
        | LetFuncAddr(_, _, body)
        | LetArgCount(_, body)
        | LetArgsBase(_, body)
        | Label(_, body) ->
            work.Push body
        | LetPrim(_, prim, [Lit 0L; Lit depth; Lit slot; _], body)
            when primopBuiltinName prim = Some "baseline_env_slot_set" && validSlot depth slot ->
            slots <- Set.add slot slots
            work.Push body
        | LetPrim(_, prim, _, body) ->
            if isEnvSafePrim prim then work.Push body
            else safe <- false
        | CaseTaggedBool(_, thn, els)
        | CaseRawBool(_, thn, els) ->
            work.Push els
            work.Push thn
        | Loop(_, _, _, body, after) ->
            work.Push after
            work.Push body
        | MultiLabel blocks ->
            for (_, _, body) in blocks do work.Push body
        | Return _ | Goto _ | GotoArgs _ -> ()
        // Calls, ICs, other stores, allocs, and catch/throw are barriers.
        | Call _ | CallIndirect _ | CallDirect _
        | JsCall _ | JsCallIndirect _
        | LetICGet _ | LetICSet _
        | Store _ | HeapStore _
        | LetAllocPtr _ | SetAllocPtr _
        | LetJsNewArray _ | LetHeapRecord _
        | PushCatch _ | PushCatchFrame _ | PopCatch _
        | Throw _ | ThrowWithUnwind _ ->
            safe <- false
    if safe then ValueSome slots else ValueNone

// Look only up to the next memory operation. Even reads, trapping integer
// operations, joins, and allocation checks end the window. A repeated store
// must address the exact same cell; never elide native/context writes.
let rec private nextEffect baseReg expr =
    match expr with
    | LetAtom(v, _, rest) | LetPtrAdd(v, _, _, rest) when ValueSome v <> baseReg ->
        nextEffect baseReg rest
    | LetPrim(v, LowOp op, _, rest) when ValueSome v <> baseReg && isNonTrappingPureLowOp op ->
        nextEffect baseReg rest
    | _ -> expr

let private overwritesHeap width (ptr: VReg) offset body =
    match nextEffect (ValueSome ptr) body with
    | HeapStore(w, Vreg p, off, _, _) -> p = ptr && w = width && off = offset
    | _ -> false

let private overwritesSlot depth slot body =
    match nextEffect ValueNone body with
    | LetPrim(_, prim, [Lit 0L; Lit d; Lit s; _], _) ->
        d = depth && s = slot && primopBuiltinName prim = Some "baseline_env_slot_set"
    | _ -> false

type private HoistKey =
    | StringLength of AtomKey
    | EnvSlot of EnvGetKey
    | HeapField

type private HoistCandidate = {
    Binder: VReg
    Node: Expr
    Key: HoistKey
}

let private findHoistCandidates
    (blocks: (string * VReg list * Expr) list)
    (writes: Set<int64> voption)
    (groupBinders: Dictionary<int, int>)
    (outerStrLen: Dictionary<AtomKey, VReg>)
    (outerEnvGet: Dictionary<EnvGetKey, VReg>)
    (outerBinders: HashSet<int>)
    (outerFreeRefs: HashSet<int>)
    : HoistCandidate list =
    let hoisted = ResizeArray<HoistCandidate>()
    let seenStr = HashSet<AtomKey>()
    let seenEnv = HashSet<EnvGetKey>()
    let hoistedBinderIds = HashSet<int>()
    let isInvariant atom =
        match atom with
        | Lit _ -> true
        | Vreg v -> not (groupBinders.ContainsKey v.Id)
    let isSafeBinder (v: VReg) =
        not (outerBinders.Contains v.Id)
        && not (outerFreeRefs.Contains v.Id)
        && not (hoistedBinderIds.Contains v.Id)
        && match groupBinders.TryGetValue v.Id with
           | true, 1 -> true
           | _ -> false
    let hoist (v: VReg) node key =
        hoistedBinderIds.Add v.Id |> ignore
        hoisted.Add { Binder = v; Node = node; Key = key }

    // A heap read may fault. Move only the mandatory prefix of the first
    // header reached by an unconditional entry jump, preserving load order.
    // No writes (including through box aliases), calls or GC in the group.
    match writes, blocks with
    | ValueSome slots, [entry, [], (GotoArgs(dst, args) as jump); header, pars, first]
        when slots.IsEmpty && dst = header && entry <> header && args.Length = pars.Length ->
        let note (v: VReg) = outerFreeRefs.Add v.Id |> ignore
        nodeRegisters jump note
        let rec prefix node =
            match node with
            | LetHeapLoad(v, _, (Vreg p as ptr), _, rest)
                when (p.Kind = ValueKind.Ref || p.Kind = ValueKind.Value)
                     && isInvariant ptr && isSafeBinder v ->
                hoist v node HeapField
                prefix rest
            | LetAtom(_, _, rest) | LetPtrAdd(_, _, _, rest) ->
                nodeRegisters node note
                prefix rest
            | LetPrim(_, LowOp op, _, rest) when isNonTrappingPureLowOp op ->
                nodeRegisters node note
                prefix rest
            | _ -> ()
        prefix first
    | _ -> ()

    let work = Stack<Expr>()
    for (_, _, body) in blocks do work.Push body
    while work.Count > 0 do
        let e = work.Pop()
        match e with
        | LetPrim(v, prim, args, body) ->
            match primopBuiltinName prim, args with
            | Some "js_string_length_value", [s] when isInvariant s ->
                let sk = atomKey s
                if not (outerStrLen.ContainsKey sk) && seenStr.Add sk && isSafeBinder v then
                    hoist v e (StringLength sk)
            | Some "baseline_env_slot_get", [Lit 0L; Lit depth; Lit slot] when validSlot depth slot ->
                let ek = EnvGetKey(List.map atomKey args)
                if slotUnchanged writes ek && not (outerEnvGet.ContainsKey ek) && seenEnv.Add ek && isSafeBinder v then
                    hoist v e (EnvSlot ek)
            | _ -> ()
            work.Push body
        | _ -> iterExprSteps work.Push e
    List.ofSeq hoisted

[<NoEquality; NoComparison>]
type private LicmFrame =
    | LicmVisit of expr: Expr
    | LicmPopScope of sMark: int * eMark: int * boundId: int
    | LicmEnterBranch of expr: Expr
    | LicmRestore of strSnap: Dictionary<AtomKey, VReg> * envSnap: Dictionary<EnvGetKey, VReg>
    | LicmRebuild of orig: Expr * childCount: int * beforeReuses: int64 * wrapHoisted: HoistCandidate list

let private licmJsExpr (expr: Expr) : Expr * OptimizeStats =
    let strLen = ScopedMap<AtomKey, VReg>()
    let envGet = ScopedMap<EnvGetKey, VReg>()
    let outerBinders = HashSet<int>()
    let outerBinderDepth = Dictionary<int, int>()
    let work = Stack<LicmFrame>()
    let results = ResizeArray<Expr>()
    let hoistedToDrop = HashSet<int>()
    let mutable cseReuses = 0L
    let mutable deadStores = 0L
    let mutable removedSets = 0L

    let invalidateId (id: int) =
        strLen.RemoveWhere(fun kv -> atomKeyUsesId id kv.Key || kv.Value.Id = id)
        envGet.RemoveWhere(fun kv -> envKeyUsesId id kv.Key || kv.Value.Id = id)

    let pushOuterBinder (id: int) =
        outerBinders.Add id |> ignore
        match outerBinderDepth.TryGetValue id with
        | true, c -> outerBinderDepth.[id] <- c + 1
        | false, _ -> outerBinderDepth.[id] <- 1

    let popOuterBinder (id: int) =
        if id >= 0 then
            match outerBinderDepth.TryGetValue id with
            | true, 1 ->
                outerBinderDepth.Remove id |> ignore
                outerBinders.Remove id |> ignore
            | true, c ->
                outerBinderDepth.[id] <- c - 1
            | false, _ -> ()

    let pushChildren e count wrap =
        work.Push(LicmRebuild(e, count, cseReuses + deadStores, wrap))

    let wrapWithHoisted (hoisted: HoistCandidate list) (inner: Expr) =
        (hoisted, inner)
        ||> List.foldBack (fun h acc -> mapChildren (fun _ -> acc) h.Node)

    let cacheHoist (strings: Dictionary<AtomKey, VReg>) (slots: Dictionary<EnvGetKey, VReg>) h =
        match h.Key with
        | StringLength key -> strings.[key] <- h.Binder
        | EnvSlot key -> slots.[key] <- h.Binder
        | HeapField -> ()

    work.Push(LicmVisit expr)
    while work.Count > 0 do
        match work.Pop() with
        | LicmPopScope(sm, em, boundId) ->
            strLen.Rollback sm
            envGet.Rollback em
            popOuterBinder boundId

        | LicmRestore(ss, es) ->
            strLen.LoadFrom ss
            envGet.LoadFrom es

        | LicmEnterBranch arm ->
            let sm = strLen.Checkpoint()
            let em = envGet.Checkpoint()
            work.Push(LicmPopScope(sm, em, -1))
            work.Push(LicmVisit arm)

        | LicmRebuild(orig, count, br, wrap) ->
            if count = 0 then
                results.Add(wrapWithHoisted wrap orig)
            elif br = cseReuses + deadStores && List.isEmpty wrap then
                results.RemoveRange(results.Count - count, count)
                results.Add orig
            else
                let start = results.Count - count
                let mutable i = start
                let next _ =
                    let c = results.[i]
                    i <- i + 1
                    c
                let rebuilt = mapChildren next orig
                results.RemoveRange(start, count)
                results.Add(wrapWithHoisted wrap rebuilt)

        | LicmVisit e ->
            match e with
            | LetPrim(v, prim, args, body) ->
                if hoistedToDrop.Remove v.Id then
                    // This exact binding was hoisted above its enclosing MultiLabel loop.
                    cseReuses <- cseReuses + 1L
                    work.Push(LicmVisit body)
                else
                    match primopBuiltinName prim, args with
                    | Some "js_string_length_value", [s] ->
                        let sk = atomKey s
                        match strLen.TryGet sk with
                        | ValueSome cached when cached.Kind = v.Kind ->
                            cseReuses <- cseReuses + 1L
                            let sm = strLen.Checkpoint()
                            let em = envGet.Checkpoint()
                            work.Push(LicmPopScope(sm, em, v.Id))
                            pushOuterBinder v.Id
                            invalidateId v.Id
                            let rewritten = LetAtom(v, Vreg cached, body)
                            pushChildren rewritten 1 []
                            work.Push(LicmVisit body)
                        | _ ->
                            let sm = strLen.Checkpoint()
                            let em = envGet.Checkpoint()
                            work.Push(LicmPopScope(sm, em, v.Id))
                            pushOuterBinder v.Id
                            invalidateId v.Id
                            if not (atomKeyUsesId v.Id sk) then
                                strLen.Set(sk, v)
                            pushChildren e 1 []
                            work.Push(LicmVisit body)

                    | Some "baseline_env_slot_set", [Lit 0L; Lit depth; Lit slot; value] when validSlot depth slot ->
                        if atomKindCompatibleWith v value && overwritesSlot depth slot body then
                            // The setter returns newVal. Keep that binding and
                            // its operands' evaluation; the last barrier remains.
                            deadStores <- deadStores + 1L
                            removedSets <- removedSets + 1L
                            work.Push(LicmVisit(LetAtom(v, value, body)))
                        else
                            let sm = strLen.Checkpoint()
                            let em = envGet.Checkpoint()
                            work.Push(LicmPopScope(sm, em, v.Id))
                            pushOuterBinder v.Id
                            invalidateId v.Id
                            envGet.RemoveWhere(fun kv ->
                                match staticSlot kv.Key with
                                | ValueSome index -> index = slot
                                | ValueNone -> true)
                            pushChildren e 1 []
                            work.Push(LicmVisit body)

                    | Some "baseline_env_slot_get", (_ :: _ as envArgs) ->
                        let ek = EnvGetKey(envArgs |> List.map atomKey)
                        match envGet.TryGet ek with
                        | ValueSome cached when cached.Kind = v.Kind ->
                            cseReuses <- cseReuses + 1L
                            let sm = strLen.Checkpoint()
                            let em = envGet.Checkpoint()
                            work.Push(LicmPopScope(sm, em, v.Id))
                            pushOuterBinder v.Id
                            invalidateId v.Id
                            let rewritten = LetAtom(v, Vreg cached, body)
                            pushChildren rewritten 1 []
                            work.Push(LicmVisit body)
                        | _ ->
                            let sm = strLen.Checkpoint()
                            let em = envGet.Checkpoint()
                            work.Push(LicmPopScope(sm, em, v.Id))
                            pushOuterBinder v.Id
                            invalidateId v.Id
                            if not (envKeyUsesId v.Id ek) then
                                envGet.Set(ek, v)
                            pushChildren e 1 []
                            work.Push(LicmVisit body)

                    | _ ->
                        let sm = strLen.Checkpoint()
                        let em = envGet.Checkpoint()
                        work.Push(LicmPopScope(sm, em, v.Id))
                        pushOuterBinder v.Id
                        invalidateId v.Id
                        if not (isEnvSafePrim prim) then
                            envGet.Clear()
                        pushChildren e 1 []
                        work.Push(LicmVisit body)

            | LetHeapLoad(v, _, _, _, body) when hoistedToDrop.Remove v.Id ->
                cseReuses <- cseReuses + 1L
                work.Push(LicmVisit body)

            | HeapStore(width, Vreg ptr, offset, _, body)
                when (ptr.Kind = ValueKind.Ref || ptr.Kind = ValueKind.Value)
                     && overwritesHeap width ptr offset body ->
                deadStores <- deadStores + 1L
                work.Push(LicmVisit body)

            | LetAtom(v, _, body)
            | LetLoad(v, _, _, body)
            | LetHeapLoad(v, _, _, _, body)
            | LetPtrAdd(v, _, _, body)
            | LetFuncAddr(v, _, body)
            | LetArgCount(v, body)
            | LetArgsBase(v, body) ->
                let sm = strLen.Checkpoint()
                let em = envGet.Checkpoint()
                work.Push(LicmPopScope(sm, em, v.Id))
                pushOuterBinder v.Id
                invalidateId v.Id
                pushChildren e 1 []
                work.Push(LicmVisit body)

            | Label(_, body) ->
                let sm = strLen.Checkpoint()
                let em = envGet.Checkpoint()
                work.Push(LicmPopScope(sm, em, -1))
                strLen.Clear()
                envGet.Clear()
                pushChildren e 1 []
                work.Push(LicmVisit body)

            | Call(v, _, _, body)
            | CallIndirect(v, _, _, body)
            | CallDirect(v, _, _, body)
            | JsCall(v, _, _, _, body)
            | JsCallIndirect(v, _, _, _, body)
            | LetICGet(v, _, _, _, body)
            | LetICSet(v, _, _, _, _, _, _, body)
            | LetAllocPtr(v, body)
            | LetJsNewArray(v, _, body)
            | LetHeapRecord(v, _, _, body) ->
                let sm = strLen.Checkpoint()
                let em = envGet.Checkpoint()
                work.Push(LicmPopScope(sm, em, v.Id))
                pushOuterBinder v.Id
                invalidateId v.Id
                envGet.Clear()
                pushChildren e 1 []
                work.Push(LicmVisit body)

            | Store(_, _, _, body)
            | HeapStore(_, _, _, _, body)
            | SetAllocPtr(_, body)
            | PushCatch(_, body)
            | PopCatch body ->
                let sm = strLen.Checkpoint()
                let em = envGet.Checkpoint()
                work.Push(LicmPopScope(sm, em, -1))
                envGet.Clear()
                pushChildren e 1 []
                work.Push(LicmVisit body)

            | CaseTaggedBool(_, thn, els)
            | CaseRawBool(_, thn, els) ->
                pushChildren e 2 []
                work.Push(LicmEnterBranch els)
                work.Push(LicmEnterBranch thn)

            | PushCatchFrame(_, _, body, afterBody) ->
                let outerStr = strLen.Snapshot()
                let outerEnv = envGet.Snapshot()
                pushChildren e 2 []
                work.Push(LicmRestore(outerStr, outerEnv))
                let clearedEnv = Dictionary<EnvGetKey, VReg>()
                work.Push(LicmVisit afterBody)
                work.Push(LicmRestore(outerStr, clearedEnv))
                work.Push(LicmVisit body)
                work.Push(LicmRestore(outerStr, clearedEnv))

            | Loop(vars, _, _, body, after) ->
                let outerStr = strLen.Snapshot()
                let outerEnv = envGet.Snapshot()
                let loopStr = Dictionary<AtomKey, VReg>(outerStr)
                for v in vars do
                    let bad = ResizeArray<AtomKey>()
                    for kv in loopStr do
                        if atomKeyUsesId v.Id kv.Key || kv.Value.Id = v.Id then bad.Add kv.Key
                    for k in bad do loopStr.Remove k |> ignore
                let loopEnv = Dictionary<EnvGetKey, VReg>()
                if outerEnv.Count > 0 then
                    let writes = envWrites body
                    for kv in outerEnv do
                        if slotUnchanged writes kv.Key
                           && not (vars |> List.exists (fun v -> envKeyUsesId v.Id kv.Key || kv.Value.Id = v.Id)) then
                            loopEnv.[kv.Key] <- kv.Value
                pushChildren e 2 []
                work.Push(LicmRestore(outerStr, outerEnv))
                work.Push(LicmVisit after)
                work.Push(LicmRestore(loopStr, loopEnv))
                work.Push(LicmVisit body)
                work.Push(LicmRestore(loopStr, loopEnv))

            | MultiLabel blocks ->
                let outerStr = strLen.Snapshot()
                let outerEnv = envGet.Snapshot()
                let isLoop = hasMultiLabelCycle blocks
                let groupBinders = collectMultiLabelBinders blocks
                let writes = if isLoop || outerEnv.Count > 0 then envWrites e else ValueNone
                let hoisted =
                    if isLoop then
                        // Avoid hoisting over any VReg already referenced in outer scope.
                        let outerRefs = HashSet<int>()
                        for kv in outerStr do
                            match kv.Key with VregKey id -> outerRefs.Add id |> ignore | LitKey _ -> ()
                            outerRefs.Add kv.Value.Id |> ignore
                        for kv in outerEnv do
                            let (EnvGetKey args) = kv.Key
                            for a in args do
                                match a with VregKey id -> outerRefs.Add id |> ignore | LitKey _ -> ()
                            outerRefs.Add kv.Value.Id |> ignore
                        let cs = findHoistCandidates blocks writes groupBinders outerStr outerEnv outerBinders outerRefs
                        for h in cs do hoistedToDrop.Add h.Binder.Id |> ignore
                        cs
                    else
                        []

                // Filter facts to entries invariant across the entire MultiLabel.
                let invStr = Dictionary<AtomKey, VReg>()
                for kv in outerStr do
                    let keyOk = match kv.Key with LitKey _ -> true | VregKey id -> not (groupBinders.ContainsKey id)
                    if keyOk && not (groupBinders.ContainsKey kv.Value.Id) then
                        invStr.[kv.Key] <- kv.Value
                let invEnv = Dictionary<EnvGetKey, VReg>()
                for kv in outerEnv do
                    let (EnvGetKey args) = kv.Key
                    let keyOk = args |> List.forall (function LitKey _ -> true | VregKey id -> not (groupBinders.ContainsKey id))
                    if keyOk && not (groupBinders.ContainsKey kv.Value.Id) && slotUnchanged writes kv.Key then
                        invEnv.[kv.Key] <- kv.Value
                for h in hoisted do cacheHoist invStr invEnv h

                // An entry reached by a backedge must not reuse pre-loop reads.
                pushChildren e blocks.Length hoisted
                work.Push(LicmRestore(outerStr, outerEnv))
                let revBlocks = List.rev blocks
                let lastIdx = blocks.Length - 1
                revBlocks
                |> List.iteri (fun revIdx (_, pars, body) ->
                    let isEntry = not isLoop && revIdx = lastIdx && List.isEmpty pars
                    work.Push(LicmVisit body)
                    if isEntry then
                        work.Push(LicmRestore(outerStr, outerEnv))
                    else
                        work.Push(LicmRestore(invStr, invEnv)))

            | Return _ | Goto _ | GotoArgs _ | Throw _ | ThrowWithUnwind _ ->
                results.Add e

    results.[0], { emptyStats with PrimitiveCseReuses = cseReuses; PrimitiveBindingsRemoved = removedSets }

// ============================================================================
// Pass 3: specialize a counted Smi induction variable
// ============================================================================

/// Normalize the test to iv <op> limit. The frontend also branches on !!test.
let private counterTest pars op args body =
    let relation cmp reversed a b =
        match a, b with
        | Vreg i, Lit n ->
            match tryDecodeSmi n with
            | ValueSome limit -> ValueSome(i, cmp, Lit limit)
            | _ -> ValueNone
        | Lit n, Vreg i ->
            match tryDecodeSmi n with
            | ValueSome limit -> ValueSome(i, reversed, Lit limit)
            | _ -> ValueNone
        | Vreg l, Vreg r when l.Kind = ValueKind.Value && r.Kind = ValueKind.Value ->
            // Only one input may be loop-carried. Check for writes to the
            // other input anywhere in the loop before guarding it at entry.
            match List.contains l pars, List.contains r pars with
            | true, false -> ValueSome(l, cmp, b)
            | false, true -> ValueSome(r, reversed, a)
            | _ -> ValueNone
        | _ -> ValueNone
    let rel =
        match op, args with
        | JsLt, [a; b] -> relation Lt Gt a b
        | JsLe, [a; b] -> relation Le Ge a b
        | JsGt, [a; b] -> relation Gt Lt a b
        | JsGe, [a; b] -> relation Ge Le a b
        | _ -> ValueNone
    let isNot p = p = LowJsOp JsNot || primopBuiltinName p = Some "js_not"
    match rel with
    | ValueSome(i, cmp, limit) when i.Kind = ValueKind.Value ->
        match body with
        | CaseTaggedBool(Vreg c, yes, no) ->
            ValueSome(i, cmp, limit, c, [], yes, no)
        | LetPrim(a, p, [Vreg c], CaseTaggedBool(Vreg x, no, yes)) when isNot p && x = a ->
            ValueSome(i, cmp, limit, c, [a], yes, no)
        | LetPrim(a, p, [Vreg c], LetPrim(b, q, [Vreg x], CaseTaggedBool(Vreg y, yes, no)))
            when isNot p && isNot q && x = a && y = b ->
            ValueSome(i, cmp, limit, c, [a; b], yes, no)
        | _ -> ValueNone
    | _ -> ValueNone

/// On the taken arm the guard bounds one end of the interval, and monotonicity
/// preserves the other. Include the *last update*, not just the last body value.
/// Smi addition/subtraction cannot produce -0; never infer this for multiplication.
let private safeCounterStep cmp limit delta =
    match cmp, limit with
    | Lt, Lit n -> delta > 0L && n - 1L + delta <= smiMax
    | Le, Lit n -> delta > 0L && n + delta <= smiMax
    | Gt, Lit n -> delta < 0L && n + 1L + delta >= smiMin
    | Ge, Lit n -> delta < 0L && n + delta >= smiMin
    // A strict unit step can reach, but never cross, any guarded Smi limit.
    | Lt, Vreg _ -> delta = 1L
    | Gt, Vreg _ -> delta = -1L
    | _ -> false

/// For ++/-- the frontend tests the Smi tag, then merges fast/slow results
/// at a join (or jumps from both arms directly to the loop header). Under
/// the induction hypothesis only the fast arm can reach that join.
let private counterLatch (iv: VReg) header slot arity singleUse allowPrefix body =
    let mutable prefix = []
    let copies = HashSet<VReg>()
    copies.Add iv |> ignore
    let mutable mask = ValueNone
    let mutable guard = ValueNone
    let mutable guarded = false
    let mutable merge = ValueNone
    let mutable removed = 0L
    let rec walk e =
        match e with
        | MultiLabel [entry, [], first; join, [p], GotoArgs(dst, args)]
            when merge.IsNone && entry <> join && join <> header && entry <> header
                 && dst = header && args.Length = arity && args.[slot] = Vreg p && singleUse p ->
            merge <- ValueSome(join, args)
            walk first
        | LetPrim(next, LowJsOp op, args, GotoArgs(dst, passed))
            when mask.IsNone && guard.IsNone && singleUse next ->
            let backedge =
                match merge with
                | ValueNone when dst = header && passed.Length = arity && passed.[slot] = Vreg next ->
                    ValueSome passed
                | ValueSome(join, outer) when dst = join && passed = [Vreg next] ->
                    ValueSome outer
                | _ -> ValueNone
            match backedge, op, args with
            | ValueSome edge, JsAdd, [Vreg src; Lit k]
            | ValueSome edge, JsAdd, [Lit k; Vreg src]
            | ValueSome edge, JsSub, [Vreg src; Lit k] when copies.Contains src ->
                match tryDecodeSmi k with
                | ValueSome n -> ValueSome(prefix, edge, (if op = JsAdd then n else -n), copies, removed, guarded)
                | _ -> ValueNone
            | _ -> ValueNone
        | LetPrim(v, op, [Vreg src], rest)
            when primopBuiltinName op = Some "to_numeric" && copies.Contains src && v.Kind = ValueKind.Value ->
            copies.Add v |> ignore
            removed <- removed + 1L
            walk rest
        | LetPrim(v, LowOp(IAnd W64), [Vreg src; Lit m], rest)
            when mask.IsNone && guard.IsNone && not guarded && copies.Contains src && m = Tag.Mask && singleUse v ->
            mask <- ValueSome v
            removed <- removed + 1L
            walk rest
        | LetPrim(v, LowOp(ICmp(W64, Eq)), [Vreg src; Lit tag], rest)
            when mask = ValueSome src && tag = Tag.Smi && singleUse v ->
            mask <- ValueNone
            guard <- ValueSome v
            removed <- removed + 1L
            walk rest
        | CaseRawBool(Vreg c, fast, _) when guard = ValueSome c ->
            guard <- ValueNone
            guarded <- true
            walk fast
        | Label _ | MultiLabel _ | PushCatch _ | PopCatch _ -> ValueNone
        | _ when allowPrefix ->
            match exprSingleStep e with
            | ValueSome rest ->
                prefix <- e :: prefix
                walk rest
            | ValueNone -> ValueNone
        | _ -> ValueNone
    walk body

/// A computed read or IC can have throwing arms, and the callee can
/// itself be a join. Keep all of that control flow *outside* the update.
/// Every edge back must be accounted for by the same recognized latch.
let private findCounterLatch iv entry header slot arity singleUse needsGuard body =
    let work = Stack<Expr>()
    let mutable valid = true
    let mutable found = ValueNone
    work.Push body
    while valid && work.Count > 0 do
        let node = work.Pop()
        let candidate =
            match node with
            // Try the straight-line form only once. A shared dynamic body
            // splits immediately before the update, never before its effects.
            | _ when not needsGuard && obj.ReferenceEquals(node, body) ->
                counterLatch iv header slot arity singleUse true node
            | LetPrim(_, LowJsOp (JsAdd | JsSub), [Vreg src; Lit _], GotoArgs _)
            | LetPrim(_, LowJsOp JsAdd, [Lit _; Vreg src], GotoArgs _)
            | LetPrim(_, LowOp(IAnd W64), [Vreg src; Lit Tag.Mask], _) when src = iv ->
                counterLatch iv header slot arity singleUse false node
            | LetPrim(_, op, [Vreg src], _) when src = iv && primopBuiltinName op = Some "to_numeric" ->
                counterLatch iv header slot arity singleUse false node
            | MultiLabel [_, [], _; _, [_], GotoArgs(dst, _)] when dst = header ->
                counterLatch iv header slot arity singleUse false node
            | _ -> ValueNone
        match candidate with
        | ValueSome latch ->
            if found.IsSome then valid <- false
            else found <- ValueSome(node, latch)
        | ValueNone ->
            match node with
            | Goto t | GotoArgs(t, _) | Throw(t, _) when t = header || t = entry -> valid <- false
            | Label _ | PushCatch _ | PopCatch _ | PushCatchFrame _ | Loop _ -> valid <- false
            | _ -> iterExprSteps work.Push node
    if valid then found else ValueNone

/// Keep a straight-line reduction and its counter in raw 32-bit registers.
/// The entry seeds and every carried result must fit a Smi. Interior integer
/// operations need only fit int32: an explicit mask may narrow them again.
let private tryUnboxReduction freshInt freshLike guardSmi (entry, header, (pars: VReg list), (initial: Atom list))
                              (slot, cmp, bound, delta) (prefix, (edge: Atom list), exit) fallback =
    let decode = function Lit v -> tryDecodeSmi v | _ -> ValueNone
    let fits lo hi = lo >= smiMin && hi <= smiMax
    let other = 1 - slot
    match pars, prefix with
    | [_; _], LetPrim(result, _, _, _) :: _ when edge.[other] = Vreg result ->
        let acc, iv = pars.[other], pars.[slot]
        match decode initial.[other], decode initial.[slot] with
        | ValueSome seed, ValueSome start when acc.Kind = ValueKind.Value ->
            // A strict comparison against a guarded input can take at most
            // as many iterations as the corresponding extreme Smi limit.
            let limit =
                match bound with
                | Lit n -> n
                | Vreg _ -> if delta > 0L then smiMax else smiMin
            let distance =
                match cmp with
                | Lt -> limit - start
                | Le -> limit - start + 1L
                | Gt -> start - limit
                | _ -> start - limit + 1L
            let count = (max 0L distance + abs delta - 1L) / abs delta
            let last = start + max 0L (count - 1L) * delta
            let rawIv, rawAcc = freshInt(), freshInt()
            let facts = Dictionary<VReg, struct (Atom * int64 * int64)>()
            facts.[iv] <- struct (Vreg rawIv, min start last, max start last)
            facts.[acc] <- struct (Vreg rawAcc, smiMin, smiMax)
            let lookup a =
                match a with
                | Vreg v -> match facts.TryGetValue v with true, f -> ValueSome f | _ -> ValueNone
                | Lit _ -> decode a |> ValueOption.map (fun n -> struct (Lit n, n, n))
            // For acc +/- x, bound every partial sum by the sum of the
            // absolute increments. For the IV use the trapezoid bound
            // (abs is convex). Smi trip counts times int32 fit int64.
            let safeSum x lo hi =
                let span =
                    if x = Vreg iv then count * (abs start + abs last) / 2L
                    else count * max (abs lo) (abs hi)
                fits (seed - span) (seed + span)
            let mutable valid = true
            let mutable checkCarry = false
            let mutable ops = []
            for node in List.rev prefix do
                match node with
                | LetPrim(v, prim, [a; b], _) when valid && v.Kind = ValueKind.Value ->
                    match lookup a, lookup b with
                    | ValueSome(struct (x, xl, xh)), ValueSome(struct (y, yl, yh)) ->
                        let emit op lo hi =
                            if lo < int64 System.Int32.MinValue || hi > int64 System.Int32.MaxValue then valid <- false
                            else
                                if v = result && not (fits lo hi)
                                   && not ((op = IAdd W32 || op = ISub W32) && a = Vreg acc && safeSum b yl yh) then
                                    if ValueOption.isSome fallback then checkCarry <- true
                                    else valid <- false
                                let raw = freshInt()
                                facts.[v] <- struct (Vreg raw, lo, hi)
                                ops <- (raw, op, [x; y]) :: ops
                        match normalizeSemanticPrimop prim with
                        | LowJsOp JsAdd -> emit (IAdd W32) (xl + yl) (xh + yh)
                        | LowJsOp JsSub -> emit (ISub W32) (xl - yh) (xh - yl)
                        | LowBuiltin "js_bitor" when yl = 0L && yh = 0L -> emit (IOr W32) xl xh
                        | LowBuiltin "js_bitand" when yl >= 0L -> emit (IAnd W32) 0L yh
                        | LowBuiltin "js_bitand" when xl >= 0L -> emit (IAnd W32) 0L xh
                        | LowBuiltin (("js_bitand" | "js_bitor" | "js_bitxor") as name)
                            when fits xl xh && fits yl yh ->
                            let op = if name = "js_bitand" then IAnd elif name = "js_bitor" then IOr else IXor
                            emit (op W32) smiMin smiMax
                        | _ -> valid <- false
                    | _ -> valid <- false
                | _ -> valid <- false
            if not valid then ValueNone
            else
                let order i a = if slot = 0 then [i; a] else [a; i]
                let cond, step = freshInt(), freshInt()
                let struct (next, _, _) = facts.[result]
                let tag v raw body =
                    let shifted = freshInt()
                    LetPrim(shifted, LowOp(IShl W32), [Vreg raw; Lit(int64 smiShift)],
                        LetPrim(v, LowOp(IOr W32), [Vreg shifted; Lit Tag.Smi], body))
                // On a failed carry check replay the *current* iteration in
                // the original loop. The prefix is pure, all its inputs are
                // integers and no intermediate left int32. Normal completion
                // reuses that same header for its final (pure) false test.
                let resume () =
                    match fallback with
                    | ValueNone -> tag iv rawIv (tag acc rawAcc exit)
                    | ValueSome(slow, _) ->
                        let i, a = freshLike iv, freshLike acc
                        tag i rawIv (tag a rawAcc (GotoArgs(slow, order (Vreg i) (Vreg a))))
                let mutable taken =
                    LetPrim(step, LowOp(IAdd W32), [Vreg rawIv; Lit delta],
                        GotoArgs(header, order (Vreg step) next))
                if checkCarry then
                    let biased, ok = freshInt(), freshInt()
                    taken <-
                        LetPrim(biased, LowOp(ISub W32), [next; Lit smiMin],
                            LetPrim(ok, LowOp(ICmpU(W32, Le)), [Vreg biased; Lit(smiMax - smiMin)],
                                CaseRawBool(Vreg ok, taken, resume())))
                for v, op, args in ops do taken <- LetPrim(v, LowOp op, args, taken)
                let test n =
                    LetPrim(cond, LowOp(ICmp(W32, cmp)), [Vreg rawIv; n],
                        CaseRawBool(Vreg cond, taken, resume()))
                let enter = GotoArgs(header, order (Lit start) (Lit seed))
                match fallback with
                | ValueNone ->
                    ValueSome(MultiLabel [entry, [], enter; header, order rawIv rawAcc, test bound])
                | ValueSome(slow, original) ->
                    let n = freshInt()
                    ValueSome(MultiLabel [
                        entry, [], guardSmi bound enter (GotoArgs(slow, initial))
                        header, order rawIv rawAcc,
                            LetPrim(n, LowOp(IShr W32), [bound; Lit(int64 smiShift)], test (Vreg n))
                        slow, pars, original
                    ])
        | _ -> ValueNone
    | _ -> ValueNone

let private specializeJsCounters expr =
    let mutable nextId = -1
    let freshId () =
        if nextId < 0 then nextId <- exprMaxVReg expr + 1
        let id = nextId
        nextId <- nextId + 1
        id
    let freshInt () = VReg.stated (freshId()) ValueKind.Int
    let freshLike v = VReg.like (freshId()) v
    let labels = lazy (
        let names = HashSet<string>(System.StringComparer.Ordinal)
        let work = Stack<Expr>()
        work.Push expr
        while work.Count > 0 do
            let node = work.Pop()
            match node with
            | Label(n, _) | Goto n | GotoArgs(n, _) | Throw(n, _) | PushCatch(n, _)
            | PushCatchFrame(_, n, _, _) | Call(_, n, _, _) | JsCall(_, n, _, _, _) | LetFuncAddr(_, n, _) ->
                names.Add n |> ignore
            | MultiLabel blocks -> for n, _, _ in blocks do names.Add n |> ignore
            | _ -> ()
            iterExprSteps work.Push node
        names)
    let freshLabel header =
        let mutable label = header + "$iv"
        while not (labels.Value.Add label) do label <- label + "$"
        label
    // Backedge entry receives ordinary JS values. Accept both signed and
    // zero-extended tagged words, just as tryDecodeSmi does.
    let guardSmi value enter fallback =
        let mask, tagOk, biased, fits, ok = freshInt(), freshInt(), freshInt(), freshInt(), freshInt()
        let lo = int64 System.Int32.MinValue
        let hi = int64 System.UInt32.MaxValue
        LetPrim(mask, LowOp(IAnd W64), [value; Lit Tag.Mask],
            LetPrim(tagOk, LowOp(ICmp(W64, Eq)), [Vreg mask; Lit Tag.Smi],
                LetPrim(biased, LowOp(ISub W64), [value; Lit lo],
                    LetPrim(fits, LowOp(ICmpU(W64, Le)), [Vreg biased; Lit(hi - lo)],
                        LetPrim(ok, LowOp(IAnd W64), [Vreg tagOk; Vreg fits],
                            CaseRawBool(Vreg ok, enter, fallback))))))
    let guardInputs start bound initial fast slow =
        let fallback = GotoArgs(slow, initial)
        let enter = GotoArgs(fast, initial)
        let checkStart =
            match start with
            | Lit _ -> enter
            | Vreg _ -> guardSmi start enter fallback
        match bound with
        | Lit _ -> checkStart
        | Vreg _ -> guardSmi bound checkStart fallback
    let mutable removed = 0L
    let mutable branches = 0L
    let rec seed iv slot pars args =
        match pars, args with
        | p :: _, (Lit n as a) :: _ when p = iv && (tryDecodeSmi n).IsSome -> ValueSome(slot, a)
        | p :: _, (Vreg v as a) :: _ when p = iv && v.Kind = ValueKind.Value ->
            ValueSome(slot, a)
        | _ :: ps, _ :: rest -> seed iv (slot + 1) ps rest
        | _ -> ValueNone
    let rewrite e =
        match e with
        | MultiLabel ([entry, [], GotoArgs(dst, initial); header, pars, (LetPrim(test, LowJsOp op, args, body) as original)] as blocks)
            when dst = header && entry <> header && initial.Length = pars.Length ->
            let candidate =
                match counterTest pars op args body with
                | ValueSome(iv, cmp, bound, c, nots, yes, no) when c = test ->
                    match seed iv 0 pars initial with
                    | ValueSome(slot, start) -> ValueSome(iv, slot, start, cmp, bound, nots, yes, no)
                    | _ -> ValueNone
                | _ -> ValueNone
            match candidate with
            | ValueSome(iv, slot, start, cmp, bound, nots, yes, no) ->
                // Do not change a live comparison result or reason through a
                // reassignment. An exit that jumps back is another input.
                let counts = Dictionary<int, int>()
                iterRegisters (fun v ->
                    match counts.TryGetValue v.Id with
                    | true, n -> counts.[v.Id] <- n + 1
                    | _ -> counts.[v.Id] <- 1) e
                let singleUse (v: VReg) = counts.[v.Id] = 2
                let mutable exits = true
                let work = Stack<Expr>()
                work.Push no
                while exits && work.Count > 0 do
                    let node = work.Pop()
                    match node with
                    | Goto t | GotoArgs(t, _) | Throw(t, _) | PushCatch(t, _) | PushCatchFrame(_, t, _, _)
                        when t = header || t = entry -> exits <- false
                    | _ -> iterExprSteps work.Push node
                let invalidBindings () =
                    let binders = collectMultiLabelBinders blocks
                    (match bound with Vreg v -> binders.ContainsKey v.Id | Lit _ -> false)
                    || (binders.Values |> Seq.exists ((<>) 1))
                if not exits || not (singleUse test && List.forall singleUse nots) || invalidBindings () then e
                else
                    let needsGuard = match start, bound with Lit _, Lit _ -> false | _ -> true
                    match findCounterLatch iv entry header slot pars.Length singleUse needsGuard yes with
                    | ValueSome(target, (prefix, edge, delta, copies, dropped, guarded)) when safeCounterStep cmp bound delta ->
                        // A signed 32-bit comparison orders tagged Smis exactly as
                        // their payloads. The step proof includes the final update,
                        // so adding a scaled delta preserves the tag and stays in
                        // range. Keep one tagged IV for the test, body and exit.
                        let taggedBound =
                            match bound with
                            | Lit n -> Lit((n <<< smiShift) ||| Tag.Smi)
                            | Vreg _ -> bound
                        let cond, step = freshInt(), freshLike iv
                        let fast = if needsGuard then freshLabel header else header
                        // A postfix update may carry its ToNumeric result to
                        // another slot. On the Smi path this is just the old iv.
                        let passed =
                            edge |> List.mapi (fun i a ->
                                if i = slot then Vreg step
                                else match a with Vreg v when copies.Contains v -> Vreg iv | _ -> a)
                        let latch = LetPrim(step, LowOp(IAdd W32), [Vreg iv; Lit(delta <<< smiShift)], GotoArgs(fast, passed))
                        let replaceLatch replacement =
                            if obj.ReferenceEquals(yes, target) then replacement
                            else
                                rewriteBottomUp (fun changed child node ->
                                    if obj.ReferenceEquals(node, target) then replacement
                                    elif changed then mapChildren child node
                                    else node) yes
                        removed <- removed + int64 nots.Length
                        match start, bound with
                        | Lit _, Lit limit ->
                            removed <- removed + dropped
                            if guarded then branches <- branches + 1L
                            let reduction =
                                if not prefix.IsEmpty && obj.ReferenceEquals(yes, target) then
                                    tryUnboxReduction freshInt freshLike guardSmi (entry, header, pars, initial)
                                        (slot, cmp, bound, delta) (prefix, edge, no) ValueNone
                                else ValueNone
                            match reduction with
                            | ValueSome raw -> raw
                            | ValueNone ->
                                let mutable taken = latch
                                if not prefix.IsEmpty then
                                    for node in prefix do
                                        taken <- mapChildren (fun _ -> taken) node
                                    iterRegisters (fun v ->
                                        if copies.Remove v && v <> iv then taken <- LetAtom(v, Vreg iv, taken)) taken
                                let taken = replaceLatch taken
                                let branch =
                                    LetPrim(cond, LowOp(ICmp(W32, cmp)), [Vreg iv; taggedBound], CaseRawBool(Vreg cond, taken, no))
                                if traceEnabled() then eprintfn "[js-iv] tagged %A %d step=%d" cmp limit delta
                                MultiLabel [
                                    entry, [], GotoArgs(header, initial)
                                    header, pars, branch
                                ]
                        | _ ->
                            let rec reductionPrefix rev node =
                                if obj.ReferenceEquals(node, target) then
                                    tryUnboxReduction freshInt freshLike guardSmi (entry, fast, pars, initial)
                                        (slot, cmp, bound, delta) (rev, edge, no) (ValueSome(header, original))
                                else
                                    match node with
                                    | LetPrim(_, _, [_; _], rest) -> reductionPrefix (node :: rev) rest
                                    | _ -> ValueNone
                            let reduction =
                                match start, bound, pars with
                                | Lit _, Vreg _, [_; _] -> reductionPrefix [] yes
                                | _ -> ValueNone
                            match reduction with
                            | ValueSome raw -> raw
                            | ValueNone ->
                                // Version only the test and update, not calls, ICs, throwing
                                // branches or the exit. The common body sees the original
                                // tagged parameters plus a mode bit. A generic update goes
                                // back to the original JS test, even if its type changes.
                                let shared = freshLabel header
                                let fastPars = List.map freshLike pars
                                let slowPars = List.map freshLike pars
                                let fastIv, slowIv = fastPars.[slot], slowPars.[slot]
                                let fastTest, slowTest, isFast = freshInt(), freshInt(), freshInt()
                                let fastBody =
                                    LetPrim(fastTest, LowOp(ICmp(W32, cmp)), [Vreg fastIv; taggedBound],
                                        GotoArgs(shared, Lit 1L :: Vreg fastTest :: List.map Vreg fastPars))
                                let slowBody =
                                    let operands = args |> List.map (function Vreg v when v = iv -> Vreg slowIv | a -> a)
                                    LetPrim(test, LowJsOp op, operands,
                                        LetPrim(slowTest, LowOp(ICmp(W64, Eq)), [Vreg test; Lit Tag.True],
                                            GotoArgs(shared, Lit 0L :: Vreg slowTest :: List.map Vreg slowPars)))
                                let update = CaseRawBool(Vreg isFast, latch, target)
                                if traceEnabled() then eprintfn "[js-iv] guarded %A %A step=%d" cmp bound delta
                                MultiLabel [
                                    entry, [], guardInputs start bound initial fast header
                                    fast, fastPars, fastBody
                                    header, slowPars, slowBody
                                    shared, isFast :: cond :: pars, CaseRawBool(Vreg cond, replaceLatch update, no)
                                ]
                    | _ -> e
            | _ -> e
        | _ -> e
    let result = rewriteBottomUp (fun changed child e ->
        rewrite (if changed then mapChildren child e else e)) expr
    result, { emptyStats with PrimitiveBindingsRemoved = removed; BranchesFolded = branches }

// ============================================================================
// Pack registration
// ============================================================================

/// Run before the generic CSE, in this order.
let beforeCse : FunctionPass list =
    [ { Name = "js-fold"
        Run = fun body -> if jsFoldEnabled() then foldJsExpr body else body, emptyStats } ]

/// Run right after the generic CSE.
let afterCse : FunctionPass list =
    [ { Name = "js-licm"
        Run = fun body -> if jsLicmEnabled() then licmJsExpr body else body, emptyStats }
      { Name = "js-iv"
        Run = fun body ->
            if System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_JS_IV") <> "0" then specializeJsCounters body
            else body, emptyStats } ]
