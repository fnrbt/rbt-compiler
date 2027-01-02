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

    member _.Entries = data :> IReadOnlyDictionary<'K, 'V>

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

let private isJsNot prim =
    prim = LowJsOp JsNot || primopBuiltinName prim = Some "js_not"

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
        | Some ("toBoolean" | "js_not"), _ ->
            ValueSome KnownBool
        | _ ->
            ValueNone

let private recordFact (facts: ScopedMap<int, ValFact>) (aliases: ScopedMap<int, VReg>) (v: VReg) (fact: ValFact voption) =
    aliases.Remove v.Id
    match fact with
    | ValueSome f -> facts.Set(v.Id, f)
    | ValueNone -> facts.Remove v.Id

/// The part of an atom's fact that says it is exactly Tag.True or Tag.False.
let private taggedBoolFact (facts: ScopedMap<int, ValFact>) (atom: Atom) : ValFact voption =
    match factOfAtom facts atom with
    | ValueSome KnownBool as fact -> fact
    | ValueSome(ConstVal v) as fact when isTaggedBoolLit v -> fact
    | _ -> ValueNone

/// What holds on both of two edges, given their taggedBoolFacts.
let private joinTaggedBoolFacts (a: ValFact voption) (b: ValFact voption) : ValFact voption =
    match a, b with
    | ValueSome(ConstVal x), ValueSome(ConstVal y) when x = y -> a
    | ValueSome _, ValueSome _ -> ValueSome KnownBool
    | _ -> ValueNone

/// Parameterized blocks entered only by GotoArgs edges that all precede the
/// block in source order. foldJsExpr visits in that order, so it has seen every
/// edge it keeps by the time it enters such a block. Excluded: loop headers,
/// group entries (implicit edge), handlers, targets of an argument-less jump,
/// and labels defined twice.
let private collectForwardJoins (expr: Expr) : HashSet<string> =
    let labelSet () = HashSet<string>(System.StringComparer.Ordinal)
    let joins, defined, entered, excluded = labelSet (), labelSet (), labelSet (), labelSet ()
    let exclude label = excluded.Add label |> ignore
    let work = Stack<struct (string voption * Expr)>()
    let push e = work.Push(struct (ValueNone, e))
    push expr
    while work.Count > 0 do
        let struct (block, e) = work.Pop()
        match block with
        | ValueSome name -> entered.Add name |> ignore
        | ValueNone -> ()
        match e with
        | MultiLabel blocks ->
            blocks |> List.iteri (fun i (name, pars, _) ->
                if not (defined.Add name) || i = 0 then exclude name
                if not (List.isEmpty pars) then joins.Add name |> ignore)
            for name, _, body in List.rev blocks do
                work.Push(struct (ValueSome name, body))
        | GotoArgs(label, _) ->
            if entered.Contains label then exclude label
        | Goto label | Throw(label, _) -> exclude label
        | Label(label, body) ->
            exclude label
            push body
        | PushCatch(handler, body) ->
            exclude handler
            push body
        | PushCatchFrame(_, handler, first, second) ->
            exclude handler
            push second
            push first
        | CaseTaggedBool(_, first, second) | CaseRawBool(_, first, second)
        | Loop(_, _, _, first, second) ->
            push second
            push first
        | _ ->
            match exprSingleStep e with
            | ValueSome body -> push body
            | ValueNone -> ()
    joins.ExceptWith excluded
    joins

/// Given that `neg` is the negation of the tagged boolean `src`, the body with
/// its first branch testing `src` and the edges swapped. The branch may sit in
/// the entry of nested label groups. A group that binds `src` could re-enter
/// that entry with another value, so it is left alone.
let private tryBranchOnOperand (src: VReg) (neg: VReg) body : Expr voption =
    let rec go groups e =
        match e with
        | CaseTaggedBool(Vreg cond, yes, no) when cond.Id = neg.Id ->
            let branch = CaseTaggedBool(Vreg src, no, yes)
            ValueSome(groups |> List.fold (fun inner (label, rest) ->
                MultiLabel((label, [], inner) :: rest)) branch)
        | MultiLabel((label, [], entry) :: rest) -> go ((label, rest) :: groups) entry
        | _ -> ValueNone
    match go [] body, body with
    | ValueSome _, MultiLabel blocks when (collectMultiLabelBinders blocks).ContainsKey src.Id -> ValueNone
    | rewritten, _ -> rewritten

[<NoEquality; NoComparison>]
type private FoldFrame =
    | FoldDropNegation of neg: VReg * src: VReg
    | FoldVisit of expr: Expr
    | FoldEnterBlock of label: string * pars: VReg list * body: Expr
    | FoldPopScope of fMark: int * aMark: int
    | FoldRebuild of orig: Expr * childCount: int * beforePrim: int64 * beforeBranch: int64
    | FoldEnterBranch of expr: Expr * condVReg: int * condFact: ValFact voption
    | FoldEnterPlain of expr: Expr

let private foldJsExpr (expr: Expr) : Expr * OptimizeStats =
    let facts = ScopedMap<int, ValFact>()
    let aliases = ScopedMap<int, VReg>()
    let work = Stack<FoldFrame>()
    let results = ResizeArray<Expr>()
    let mutable primFolds = 0L
    let mutable seedsForwarded = 0L
    let mutable branchFolds = 0L

    // Per forward join, what the edges visited so far prove of each argument.
    // An edge in an arm folded away is never visited, and never emitted.
    // The shared empty array marks a label with nothing left to prove. The
    // first edge decides that without the prepass if it proves no argument,
    // so an unknown edge still counts when a proven one follows it.
    let forwardJoins = lazy (collectForwardJoins expr)
    let unproven: ValFact voption[] = Array.empty
    let incoming = Dictionary<string, ValFact voption[]>(System.StringComparer.Ordinal)
    let isTaggedBool atom = (taggedBoolFact facts atom).IsSome
    let recordEdge label (args: Atom list) =
        if not args.IsEmpty then
            match incoming.TryGetValue label with
            | true, known when known.Length = args.Length ->
                let mutable i = 0
                for arg in args do
                    if known.[i].IsSome then
                        known.[i] <- joinTaggedBoolFacts known.[i] (taggedBoolFact facts arg)
                    i <- i + 1
            | true, known ->
                if known.Length > 0 then incoming.[label] <- unproven
            | false, _ ->
                if List.exists isTaggedBool args && forwardJoins.Value.Contains label then
                    let known = Array.create args.Length ValueNone
                    let mutable i = 0
                    for arg in args do
                        known.[i] <- taggedBoolFact facts arg
                        i <- i + 1
                    incoming.[label] <- known
                else
                    incoming.[label] <- unproven

    // Occurrences of each register in the input, binders included. The fold
    // never adds one for a negation, so a count of two is its binder and one use.
    let occurrences = lazy (
        let counts = Dictionary<int, int>()
        iterRegisters (fun v ->
            match counts.TryGetValue v.Id with
            | true, n -> counts.[v.Id] <- n + 1
            | false, _ -> counts.[v.Id] <- 1) expr
        counts)

    let pushChildren e count =
        work.Push(FoldRebuild(e, count, primFolds + seedsForwarded, branchFolds))

    let bindReset (v: VReg) =
        aliases.Remove v.Id
        facts.Remove v.Id

    let removeAliasesPointingTo (id: int) =
        aliases.RemoveWhere(fun kv -> kv.Value.Id = id)

    let foldBranchesEnabled = System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_FOLD_BRANCHES") <> "0"
    let literalAtomsEnabled = System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_LITERAL_ATOMS") <> "0"

    work.Push(FoldVisit expr)
    while work.Count > 0 do
        match work.Pop() with
        | FoldPopScope(fm, am) ->
            facts.Rollback fm
            aliases.Rollback am

        // Runs on the rebuilt binding. Swapping the edges on the way down would
        // visit the arms out of the order collectForwardJoins relies on.
        | FoldDropNegation(neg, src) ->
            let last = results.Count - 1
            match results.[last] with
            | LetPrim(_, _, _, body) ->
                match tryBranchOnOperand src neg body with
                | ValueSome branch when occurrences.Value.[neg.Id] = 2 ->
                    primFolds <- primFolds + 1L
                    results.[last] <- branch
                | _ -> ()
            | _ -> ()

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

        | FoldEnterBlock(label, pars, body) ->
            let fm = facts.Checkpoint()
            let am = aliases.Checkpoint()
            work.Push(FoldPopScope(fm, am))
            match incoming.TryGetValue label with
            | true, known when known.Length = pars.Length ->
                pars |> List.iteri (fun i p ->
                    // A join of tagged literals only is an Int register.
                    if p.Kind = ValueKind.Value || p.Kind = ValueKind.Int then
                        match known.[i] with
                        | ValueSome fact -> facts.Set(p.Id, fact)
                        | ValueNone -> ())
            | _ -> ()
            work.Push(FoldVisit body)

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
                    match args with
                    | [Vreg src as operand] when isJsNot prim && src.Id <> v.Id && isKnownBoolAtom facts operand ->
                        work.Push(FoldDropNegation(v, src))
                    | _ -> ()
                    let resFact = inferJsPrimResultFact facts prim args
                    recordFact facts aliases v resFact
                    pushChildren e 1
                    work.Push(FoldVisit body)

            | CaseTaggedBool(cond, thn, els) ->
                let canFoldBranch =
                    foldBranchesEnabled
                    && match cond with
                       | Lit _ -> true
                       | Vreg _ -> literalAtomsEnabled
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

            | Switch(_, _, cases, def) ->
                pushChildren e (cases.Length + 1)
                work.Push(FoldEnterPlain def)
                for _, arm in List.rev cases do
                    work.Push(FoldEnterPlain arm)

            | MultiLabel blocks ->
                // A backedge can reassign a register in any block, not just
                // via a label parameter. Do not import its pre-loop value.
                let binders = collectMultiLabelBinders blocks
                let fm, am = facts.Checkpoint(), aliases.Checkpoint()
                facts.RemoveWhere(fun kv -> binders.ContainsKey kv.Key)
                aliases.RemoveWhere(fun kv -> binders.ContainsKey kv.Key || binders.ContainsKey kv.Value.Id)
                pushChildren e blocks.Length
                work.Push(FoldPopScope(fm, am))
                for label, pars, body in List.rev blocks do work.Push(FoldEnterBlock(label, pars, body))

            | GotoArgs(dst, args) ->
                recordEdge dst args
                // Pass exact tagged facts on any continuation edge, including
                // seeds of recursive parameters. Don't rebuild unchanged jumps.
                let literal = function
                    | Vreg v when v.Kind = ValueKind.Value ->
                        match facts.TryGet v.Id with
                        | ValueSome(ConstVal n) when (tryDecodeSmi n).IsSome -> ValueSome n
                        | _ -> ValueNone
                    | _ -> ValueNone
                if List.exists (fun a -> (literal a).IsSome) args then
                    let forward a =
                        match literal a with
                        | ValueSome n -> seedsForwarded <- seedsForwarded + 1L; Lit n
                        | _ -> a
                    results.Add(GotoArgs(dst, List.map forward args))
                else results.Add e

            | Loop(vars, _, _, body, after) ->
                let fm, am = facts.Checkpoint(), aliases.Checkpoint()
                for v in vars do bindReset v
                aliases.RemoveWhere(fun kv -> List.contains kv.Value vars)
                pushChildren e 2
                work.Push(FoldPopScope(fm, am))
                work.Push(FoldEnterPlain after)
                work.Push(FoldEnterPlain body)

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

            | Return _ | TailCall _ | TailJump _ | Goto _ | Throw _ | ThrowWithUnwind _ ->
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

/// Strictly conservative allowlist of primops that cannot mutate a captured
/// baseline env slot, cannot run arbitrary JS (getters/setters/proxies/coercions),
/// cannot allocate, and cannot throw/trap.
let private isEnvSafePrim = function
    | LowOp op -> Op.isTotal op
    // These test already evaluated operands. Even the heap paths for
    // strict equality and truthiness only inspect values, never coerce.
    | LowJsOp (JsStrictEq | JsStrictNe | JsNot | JsAnd | JsOr | JsNullCoalesce) -> true
    | LowBuiltin name
    | LowSemanticBuiltin { Name = name } ->
        name = "js_string_length_value"
        || name = "js_string_char_code_at"
        || name = "baseline_env_slot_get"
        || name = "load_global_this"
        || name = "js_not"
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
        | Switch(_, _, cases, def) ->
            work.Push def
            for _, arm in List.rev cases do work.Push arm
        | Loop(_, _, _, body, after) ->
            work.Push after
            work.Push body
        | MultiLabel blocks ->
            for (_, _, body) in blocks do work.Push body
        | Return _ | TailCall _ | TailJump _ | Goto _ | GotoArgs _ -> ()
        // Calls, ICs, other stores, allocs, and catch/throw are barriers.
        | Call _ | TailCall _ | TailJump _ | CallIndirect _ | CallDirect _
        | JsCall _ | JsCallIndirect _
        | LetICGet _ | LetICSet _
        | Store _ | HeapStore _
        | LetAllocPtr _ | SetAllocPtr _ | LetStackAlloc _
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
    | LetPrim(v, LowOp op, _, rest) when ValueSome v <> baseReg && Op.isTotal op ->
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
    | GlobalThis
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
    (outerStrLen: IReadOnlyDictionary<AtomKey, VReg>)
    (outerEnvGet: IReadOnlyDictionary<EnvGetKey, VReg>)
    (outerHasGlobal: bool)
    (outerBinders: IReadOnlyDictionary<int, unit>)
    (outerFreeRefs: HashSet<int>)
    : HoistCandidate list =
    let hoisted = ResizeArray<HoistCandidate>()
    let seenStr = HashSet<AtomKey>()
    let seenEnv = HashSet<EnvGetKey>()
    let mutable seenGlobal = outerHasGlobal
    let hoistedBinderIds = HashSet<int>()
    let isInvariant atom =
        match atom with
        | Lit _ -> true
        | Vreg v -> not (groupBinders.ContainsKey v.Id)
    let isSafeBinder (v: VReg) =
        not (outerBinders.ContainsKey v.Id)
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
            | LetPrim(_, LowOp op, _, rest) when Op.isTotal op ->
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
            | Some "load_global_this", [] when v.Kind = ValueKind.Value ->
                if not seenGlobal && isSafeBinder v then
                    seenGlobal <- true
                    hoist v e GlobalThis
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
    | LicmPopScope of sMark: int * eMark: int * gMark: int * binderMark: int
    | LicmEnterBranch of expr: Expr
    | LicmEnterGroup of excluded: Dictionary<int, int> * writes: Set<int64> voption * moved: HoistCandidate list
    | LicmRebuild of orig: Expr * childCount: int * beforeReuses: int64 * wrapHoisted: HoistCandidate list

let private licmJsExpr (expr: Expr) : Expr * OptimizeStats =
    let strLen = ScopedMap<AtomKey, VReg>()
    let envGet = ScopedMap<EnvGetKey, VReg>()
    let globalThis = ScopedMap<int, VReg>()
    let outerBinders = ScopedMap<int, unit>()
    let work = Stack<LicmFrame>()
    let results = ResizeArray<Expr>()
    let hoistedToDrop = HashSet<Expr>(HashIdentity.Reference)
    let mutable cseReuses = 0L
    let mutable deadStores = 0L
    let mutable removedSets = 0L

    let invalidateId (id: int) =
        if strLen.Entries.Count <> 0 then
            strLen.RemoveWhere(fun kv -> atomKeyUsesId id kv.Key || kv.Value.Id = id)
        if envGet.Entries.Count <> 0 then
            envGet.RemoveWhere(fun kv -> envKeyUsesId id kv.Key || kv.Value.Id = id)
        if globalThis.Entries.Count <> 0 then
            globalThis.RemoveWhere(fun kv -> kv.Value.Id = id)

    // A linear continuation has no sibling to restore facts for. Only
    // checkpoint at forks, rolling back the whole arm in one go.
    let bind id =
        outerBinders.Set(id, ())
        invalidateId id

    let pushChildren e count wrap =
        work.Push(LicmRebuild(e, count, cseReuses + deadStores, wrap))

    let wrapWithHoisted (hoisted: HoistCandidate list) (inner: Expr) =
        (hoisted, inner)
        ||> List.foldBack (fun h acc -> mapChildren (fun _ -> acc) h.Node)

    let pushScope () =
        work.Push(LicmPopScope(strLen.Checkpoint(), envGet.Checkpoint(), globalThis.Checkpoint(), outerBinders.Checkpoint()))

    work.Push(LicmVisit expr)
    while work.Count > 0 do
        match work.Pop() with
        | LicmPopScope(sm, em, gm, bm) ->
            strLen.Rollback sm
            envGet.Rollback em
            globalThis.Rollback gm
            outerBinders.Rollback bm

        | LicmEnterGroup(excluded, writes, moved) ->
            // Every continuation starts with the same lexical environment.
            // Kill values rebound by any arm and reads clobbered on any edge.
            let local = function VregKey id -> excluded.ContainsKey id | LitKey _ -> false
            strLen.RemoveWhere(fun kv -> local kv.Key || excluded.ContainsKey kv.Value.Id)
            envGet.RemoveWhere(fun kv ->
                let (EnvGetKey args) = kv.Key
                excluded.ContainsKey kv.Value.Id || List.exists local args || not (slotUnchanged writes kv.Key))
            globalThis.RemoveWhere(fun kv -> excluded.ContainsKey kv.Value.Id)
            for h in moved do
                match h.Key with
                | StringLength key -> strLen.Set(key, h.Binder)
                | EnvSlot key -> envGet.Set(key, h.Binder)
                | GlobalThis -> globalThis.Set(0, h.Binder)
                | HeapField -> ()

        | LicmEnterBranch arm ->
            pushScope ()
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
                if hoistedToDrop.Remove e then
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
                            bind v.Id
                            let rewritten = LetAtom(v, Vreg cached, body)
                            pushChildren rewritten 1 []
                            work.Push(LicmVisit body)
                        | _ ->
                            bind v.Id
                            if not (atomKeyUsesId v.Id sk) then
                                strLen.Set(sk, v)
                            pushChildren e 1 []
                            work.Push(LicmVisit body)

                    | Some "load_global_this", [] when v.Kind = ValueKind.Value ->
                        match globalThis.TryGet 0 with
                        | ValueSome cached when cached.Kind = v.Kind ->
                            cseReuses <- cseReuses + 1L
                            bind v.Id
                            let rewritten = LetAtom(v, Vreg cached, body)
                            pushChildren rewritten 1 []
                            work.Push(LicmVisit body)
                        | _ ->
                            bind v.Id
                            globalThis.Set(0, v)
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
                            bind v.Id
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
                            bind v.Id
                            let rewritten = LetAtom(v, Vreg cached, body)
                            pushChildren rewritten 1 []
                            work.Push(LicmVisit body)
                        | _ ->
                            bind v.Id
                            if not (envKeyUsesId v.Id ek) then
                                envGet.Set(ek, v)
                            pushChildren e 1 []
                            work.Push(LicmVisit body)

                    | _ ->
                        bind v.Id
                        if not (isEnvSafePrim prim) then
                            envGet.Clear()
                        pushChildren e 1 []
                        work.Push(LicmVisit body)

            | LetHeapLoad(_, _, _, _, body) when hoistedToDrop.Remove e ->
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
                bind v.Id
                pushChildren e 1 []
                work.Push(LicmVisit body)

            | Label(_, body) ->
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
            | LetStackAlloc(v, _, body)
            | LetJsNewArray(v, _, body)
            | LetHeapRecord(v, _, _, body) ->
                bind v.Id
                envGet.Clear()
                pushChildren e 1 []
                work.Push(LicmVisit body)

            | Store(_, _, _, body)
            | HeapStore(_, _, _, _, body)
            | SetAllocPtr(_, body)
            | PushCatch(_, body)
            | PopCatch body ->
                envGet.Clear()
                pushChildren e 1 []
                work.Push(LicmVisit body)

            | CaseTaggedBool(_, thn, els)
            | CaseRawBool(_, thn, els) ->
                pushChildren e 2 []
                work.Push(LicmEnterBranch els)
                work.Push(LicmEnterBranch thn)

            | Switch(_, _, cases, def) ->
                pushChildren e (cases.Length + 1) []
                work.Push(LicmEnterBranch def)
                for _, arm in List.rev cases do
                    work.Push(LicmEnterBranch arm)

            | PushCatchFrame(_, _, body, afterBody) ->
                pushChildren e 2 []
                pushScope ()
                envGet.Clear()
                work.Push(LicmEnterBranch afterBody)
                work.Push(LicmEnterBranch body)

            | Loop(vars, _, _, body, after) ->
                pushChildren e 2 []
                pushScope ()
                for v in vars do invalidateId v.Id
                if envGet.Entries.Count <> 0 then
                    let writes = envWrites body
                    envGet.RemoveWhere(fun kv -> not (slotUnchanged writes kv.Key))
                work.Push(LicmEnterBranch after)
                work.Push(LicmEnterBranch body)

            | MultiLabel blocks ->
                let outerStr, outerEnv = strLen.Entries, envGet.Entries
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
                        for kv in globalThis.Entries do
                            outerRefs.Add kv.Value.Id |> ignore
                        let cs = findHoistCandidates blocks writes groupBinders outerStr outerEnv (globalThis.Entries.Count > 0) outerBinders.Entries outerRefs
                        for h in cs do hoistedToDrop.Add h.Node |> ignore
                        cs
                    else []

                pushChildren e blocks.Length hoisted
                pushScope ()
                // Only a nonrecursive entry can see pre-group reads.
                let enter = LicmEnterGroup(groupBinders, writes, hoisted)
                match blocks with
                | (_, [], first) :: rest when not isLoop ->
                    for _, _, body in List.rev rest do work.Push(LicmEnterBranch body)
                    work.Push enter
                    work.Push(LicmEnterBranch first)
                | _ ->
                    for _, _, body in List.rev blocks do work.Push(LicmEnterBranch body)
                    work.Push enter

            | Return _ | TailCall _ | TailJump _ | Goto _ | GotoArgs _ | Throw _ | ThrowWithUnwind _ ->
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
    match rel with
    | ValueSome(i, cmp, limit) when i.Kind = ValueKind.Value ->
        match body with
        | CaseTaggedBool(Vreg c, yes, no) ->
            ValueSome(i, cmp, limit, c, [], yes, no)
        | LetPrim(a, p, [Vreg c], CaseTaggedBool(Vreg x, no, yes)) when isJsNot p && x = a ->
            ValueSome(i, cmp, limit, c, [a], yes, no)
        | LetPrim(a, p, [Vreg c], LetPrim(b, q, [Vreg x], CaseTaggedBool(Vreg y, yes, no)))
            when isJsNot p && isJsNot q && x = a && y = b ->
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

/// Interpret a pure tail call under the hypothesis that the parameter is
/// a Smi. Facts are local to this path. A local join takes its argument's
/// fact, not the union of facts on syntactically present (dead) edges.
[<Struct>]
type private ParameterFact =
    | Parameter
    | Increment of delta: int64
    | SmiTag
    | IsSmi

let private proveTail iv header slot arity singleUse root =
    let facts = Dictionary<VReg, ParameterFact>()
    facts.Add(iv, Parameter)
    let lookup = function
        | Vreg v ->
            match facts.TryGetValue v with
            | true, f -> ValueSome f
            | _ -> ValueNone
        | Lit _ -> ValueNone
    let transfer op args =
        match op, args with
        | LowOp(IAnd W64), [a; Lit Tag.Mask] when lookup a = ValueSome Parameter -> ValueSome SmiTag
        | LowOp(ICmp(W64, Eq)), [a; Lit Tag.Smi] when lookup a = ValueSome SmiTag -> ValueSome IsSmi
        | _, [a] when primopBuiltinName op = Some "to_numeric" && lookup a = ValueSome Parameter ->
            ValueSome Parameter
        | LowJsOp JsAdd, [a; Lit k]
        | LowJsOp JsAdd, [Lit k; a]
        | LowJsOp JsSub, [a; Lit k] when lookup a = ValueSome Parameter ->
            tryDecodeSmi k |> ValueOption.map (fun n -> Increment(if op = LowJsOp JsAdd then n else -n))
        | _ -> ValueNone
    let mutable removed = 0L
    let mutable folded = 0L
    let rec follow joins e =
        match e with
        | LetPrim(v, op, args, rest) ->
            match transfer op args with
            | ValueSome Parameter when v.Kind = ValueKind.Value ->
                facts.Add(v, Parameter)
                removed <- removed + 1L
                follow joins rest
            | ValueSome f when f <> Parameter && singleUse v ->
                facts.Add(v, f)
                match f with Increment _ -> () | _ -> removed <- removed + 1L
                follow joins rest
            | _ -> ValueNone
        | CaseRawBool(c, yes, _) when lookup c = ValueSome IsSmi ->
            folded <- folded + 1L
            follow joins yes
        | MultiLabel [first, [], body; join, [p], tail]
            when first <> join && first <> header && join <> header && singleUse p ->
            // Only a continuation installed on this path may be applied.
            // Pop it on application: a recursive or sibling edge fails.
            follow ((join, p, tail) :: joins) body
        | GotoArgs(dst, args) when dst = header && args.Length = arity ->
            match lookup args.[slot] with
            | ValueSome(Increment delta) ->
                let mutable escapes = false
                let actual i a =
                    match lookup a with
                    | ValueSome Parameter -> Vreg iv
                    | ValueSome _ when i <> slot -> escapes <- true; a
                    | _ -> a
                let edge = List.mapi actual args
                if escapes then ValueNone else ValueSome(edge, delta, removed, folded)
            | _ -> ValueNone
        | GotoArgs(dst, [a]) ->
            match joins, lookup a with
            | (join, p, tail) :: rest, ValueSome f when dst = join ->
                facts.Add(p, f)
                follow rest tail
            | _ -> ValueNone
        | _ -> ValueNone
    follow [] root

/// Discharge *every* recursive call, including those in nested continuations
/// and the exit. Only the taken arm has the bound. An effectful prefix stays
/// in place, outside the proof and outside the fast/slow split.
let private recursiveEdge iv entry header slot arity singleUse yes no =
    let work = Stack<struct (bool * Expr)>()
    let mutable valid = true
    let mutable found = ValueNone
    work.Push(struct (false, no))
    work.Push(struct (true, yes))
    while valid && work.Count > 0 do
        let struct (bounded, node) = work.Pop()
        let candidate =
            if not bounded || found.IsSome then ValueNone
            else
                match node with
                | LetPrim(_, LowJsOp (JsAdd | JsSub), [Vreg src; Lit _], _)
                | LetPrim(_, LowJsOp JsAdd, [Lit _; Vreg src], _)
                | LetPrim(_, LowOp(IAnd W64), [Vreg src; Lit Tag.Mask], _) when src = iv ->
                    proveTail iv header slot arity singleUse node
                | LetPrim(_, op, [Vreg src], _) when src = iv && primopBuiltinName op = Some "to_numeric" ->
                    proveTail iv header slot arity singleUse node
                | MultiLabel [_, [], _; _, [_], GotoArgs(dst, _)] when dst = header ->
                    proveTail iv header slot arity singleUse node
                | _ -> ValueNone
        match candidate with
        | ValueSome proof -> found <- ValueSome(node, proof)
        | ValueNone ->
            match node with
            | Goto t | GotoArgs(t, _) | Throw(t, _) | PushCatch(t, _) | PushCatchFrame(_, t, _, _)
                when t = header || t = entry -> valid <- false
            | Label _ | PushCatch _ | PopCatch _ | PushCatchFrame _ | Loop _ when bounded -> valid <- false
            | _ -> iterExprSteps (fun child -> work.Push(struct (bounded, child))) node
    if valid then found else ValueNone

/// Keep a straight-line reduction and its counter in raw 32-bit registers.
/// The entry seeds and every carried result must fit a Smi. Interior integer
/// operations need only fit int32: an explicit mask may narrow them again.
let private tryUnboxReduction freshInt freshLike guardSmi (entry, header, (pars: VReg list), (initial: Atom list))
                              (slot, cmp, bound, delta) (prefix, (edge: Atom list), exit) fallback
                              setup (binders: Dictionary<int, int>) =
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
            // A fact names its raw representative, interval, and whether
            // that representative is in scope outside the recursive group.
            let facts = Dictionary<VReg, struct (Atom * int64 * int64 * bool)>()
            // An external value is immutable in this loop. Guard and decode
            // it once, even when the body also uses it. A failed guard must
            // run the original test, including any observable conversions.
            let mutable inputs = []
            let lookup a =
                match a with
                | Vreg v ->
                    match facts.TryGetValue v with
                    | true, f -> ValueSome f
                    | _ when ValueOption.isSome fallback && v.Kind = ValueKind.Value && not (binders.ContainsKey v.Id) ->
                        let raw = freshInt()
                        inputs <- (a, raw) :: inputs
                        let f = struct (Vreg raw, smiMin, smiMax, true)
                        facts.[v] <- f
                        ValueSome f
                    | _ -> ValueNone
                | Lit _ -> decode a |> ValueOption.map (fun n -> struct (Lit n, n, n, true))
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
            let mutable local = []
            let mutable outer = []
            let lower node =
                match node with
                | LetPrim(v, prim, [a; b], _) when valid && v.Kind = ValueKind.Value ->
                    match lookup a, lookup b with
                    | ValueSome(struct (x, xl, xh, xo)), ValueSome(struct (y, yl, yh, yo)) ->
                        let emit op lo hi =
                            if lo < int64 System.Int32.MinValue || hi > int64 System.Int32.MaxValue then valid <- false
                            else
                                if v = result && not (fits lo hi)
                                   && not ((op = IAdd W32 || op = ISub W32) && a = Vreg acc && safeSum b yl yh) then
                                    if ValueOption.isSome fallback then checkCarry <- true
                                    else valid <- false
                                let raw = freshInt()
                                // Only exact, total integer operations below
                                // can float. A JS operation never moves.
                                facts.[v] <- struct (Vreg raw, lo, hi, xo && yo)
                                let binding = struct (raw, op, [x; y])
                                if xo && yo then outer <- binding :: outer
                                else local <- binding :: local
                        match normalizeSemanticPrimop prim with
                        | LowJsOp JsAdd -> emit (IAdd W32) (xl + yl) (xh + yh)
                        | LowJsOp JsSub -> emit (ISub W32) (xl - yh) (xh - yl)
                        | LowBuiltin "js_bitor" when yl = 0L && yh = 0L -> emit (IOr W32) xl xh
                        | LowBuiltin "js_bitand" when yl >= 0L -> emit (IAnd W32) 0L yh
                        | LowBuiltin "js_bitand" when xl >= 0L -> emit (IAnd W32) 0L xh
                        | LowBuiltin (("js_bitor" | "js_bitxor") as name) when xl >= 0L && yl >= 0L ->
                            // Neither result has bits above the highest possible input bit.
                            let limit = System.Numerics.BitOperations.RoundUpToPowerOf2(uint32 (max xh yh) + 1u)
                            emit (if name = "js_bitor" then IOr W32 else IXor W32) 0L (int64 limit - 1L)
                        | LowBuiltin (("js_shl" | "js_shr" | "js_ushr") as name) when yl = yh ->
                            let count = int yl &&& 31
                            // emit rejects a left shift that might wrap, and >>> 0
                            // on a possibly negative value (unsigned result above int32).
                            match name with
                            | "js_shl" -> emit (IShl W32) (xl <<< count) (xh <<< count)
                            | "js_shr" -> emit (IShr W32) (xl >>> count) (xh >>> count)
                            | _ when xl >= 0L -> emit (IShrU W32) (xl >>> count) (xh >>> count)
                            | _ -> emit (IShrU W32) 0L (int64 System.UInt32.MaxValue >>> count)
                        | LowBuiltin (("js_bitand" | "js_bitor" | "js_bitxor") as name)
                            when fits xl xh && fits yl yh ->
                            let op = if name = "js_bitand" then IAnd elif name = "js_bitor" then IOr else IXor
                            emit (op W32) smiMin smiMax
                        | _ -> valid <- false
                    | _ -> valid <- false
                | _ -> valid <- false
            // Lower the header before introducing the carried parameters:
            // a test depending on either one cannot be hoisted. Only a Smi
            // limit justifies the unit-step proof, even for int32 operations.
            List.iter lower setup
            let rawBound =
                match bound with
                | Lit _ -> bound
                | Vreg _ ->
                    match lookup bound with
                    | ValueSome(struct (raw, lo, hi, true)) when fits lo hi -> raw
                    | _ -> valid <- false; bound
            facts.[iv] <- struct (Vreg rawIv, min start last, max start last, false)
            facts.[acc] <- struct (Vreg rawAcc, smiMin, smiMax, false)
            for node in List.rev prefix do lower node
            if not valid then ValueNone
            else
                let order i a = if slot = 0 then [i; a] else [a; i]
                let cond, step = freshInt(), freshInt()
                let struct (next, _, _, _) = facts.[result]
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
                for struct (v, op, args) in local do taken <- LetPrim(v, LowOp op, args, taken)
                let test n =
                    LetPrim(cond, LowOp(ICmp(W32, cmp)), [Vreg rawIv; n],
                        CaseRawBool(Vreg cond, taken, resume()))
                let enter = GotoArgs(header, order (Lit start) (Lit seed))
                let mutable loop =
                    match fallback with
                    | ValueNone -> MultiLabel [entry, [], enter; header, order rawIv rawAcc, test bound]
                    | ValueSome(slow, original) ->
                        let mutable guarded = enter
                        for value, _ in inputs do
                            guarded <- guardSmi value guarded (GotoArgs(slow, initial))
                        MultiLabel [
                            entry, [], guarded
                            header, order rawIv rawAcc, test rawBound
                            slow, pars, original
                        ]
                // Speculate only nontrapping bit operations; their results
                // are consumed exclusively on the guarded path.
                for struct (v, op, args) in outer do loop <- LetPrim(v, LowOp op, args, loop)
                for value, raw in inputs do
                    loop <- LetPrim(raw, LowOp(IShr W32), [value; Lit(int64 smiShift)], loop)
                ValueSome loop
        | _ -> ValueNone
    | _ -> ValueNone

/// What is known about an exact integer result of a speculated prefix.
[<Struct>]
type private PrefixFact =
    { Magnitude: int64 // inclusive bound on the absolute value
      NonNegative: bool
      MayBeNegativeZero: bool }

/// Run the arithmetic at the start of a taken arm on raw 32-bit registers when
/// all its loop inputs are Smis. Otherwise run the original operations in
/// order, on the original values. Both paths join at the *same* tail, whose
/// live inputs keep their registers, so nothing after the prefix is copied.
///
/// Every speculated result is an integer of magnitude at most 2^53, thus an
/// exact double. Raw operations may wrap: +, - and * agree modulo 2^32, which
/// is all that a mask observes. A result can leave the prefix only if it
/// is certainly a Smi and not -0; then its raw register did not wrap either.
let private speculateIntegerPrefix freshInt freshLike freshLabel testSmi
                                   (pars: VReg list) (counts: Dictionary<int, int>) arm =
    let minOps, maxOps, maxCrossing = 5, 32, 4
    let maxExact = 1L <<< 53
    let facts = Dictionary<VReg, PrefixFact>()
    let isInput (v: VReg) = v.Kind = ValueKind.Value && List.contains v pars
    let operand = function
        | Lit n ->
            tryDecodeSmi n |> ValueOption.map (fun k ->
                { Magnitude = abs k; NonNegative = k >= 0L; MayBeNegativeZero = false })
        | Vreg v ->
            match facts.TryGetValue v with
            | true, f -> ValueSome f
            | _ when isInput v ->
                ValueSome { Magnitude = -smiMin; NonNegative = false; MayBeNegativeZero = false }
            | _ -> ValueNone
    let mask = function
        | Lit n ->
            match tryDecodeSmi n with
            | ValueSome k when k >= 0L -> ValueSome k
            | _ -> ValueNone
        | Vreg _ -> ValueNone
    let transfer prim a b =
        match operand a, operand b with
        | ValueSome x, ValueSome y ->
            let result op magnitude nonNegative negativeZero =
                if magnitude > maxExact then ValueNone
                else
                    ValueSome(struct (op, { Magnitude = magnitude
                                            NonNegative = nonNegative
                                            MayBeNegativeZero = negativeZero }))
            match normalizeSemanticPrimop prim with
            | LowJsOp JsAdd ->
                // Only -0 + -0 is -0.
                result (IAdd W32) (x.Magnitude + y.Magnitude) (x.NonNegative && y.NonNegative)
                    (x.MayBeNegativeZero && y.MayBeNegativeZero)
            | LowJsOp JsSub ->
                // Only -0 - +0 is -0.
                result (ISub W32) (x.Magnitude + y.Magnitude) false x.MayBeNegativeZero
            | LowJsOp JsMul when y.Magnitude = 0L || x.Magnitude <= maxExact / y.Magnitude ->
                let nonNegative = x.NonNegative && y.NonNegative
                result (IMul W32) (x.Magnitude * y.Magnitude) nonNegative
                    (not nonNegative || x.MayBeNegativeZero || y.MayBeNegativeZero)
            | LowBuiltin "js_bitand" ->
                match mask a, mask b with
                | ValueSome m, _
                | _, ValueSome m -> result (IAnd W32) m true false
                | _ -> ValueNone
            | _ -> ValueNone
        | _ -> ValueNone

    let ops = ResizeArray<struct (VReg * Primop * Atom * Atom * Op * Expr)>()
    let rec scan node =
        match node with
        | LetPrim(v, prim, [a; b], rest) when ops.Count < maxOps && v.Kind = ValueKind.Value ->
            match transfer prim a b with
            | ValueSome(struct (op, fact)) ->
                facts.[v] <- fact
                ops.Add(struct (v, prim, a, b, op, rest))
                scan rest
            | ValueNone -> ()
        | _ -> ()
    scan arm

    // The original occurrence counts cover the whole loop. Any occurrence
    // besides the binding and the uses inside the prefix belongs to the tail.
    let boundary length =
        let uses = Dictionary<VReg, int>()
        let useAtom = function
            | Vreg v ->
                match uses.TryGetValue v with
                | true, n -> uses.[v] <- n + 1
                | _ -> uses.[v] <- 1
            | Lit _ -> ()
        for i in 0 .. length - 1 do
            let struct (_, _, a, b, _, _) = ops.[i]
            useAtom a
            useAtom b
        let live =
            [ for i in 0 .. length - 1 do
                let struct (v, _, _, _, _, _) = ops.[i]
                let inside = match uses.TryGetValue v with | true, n -> n | _ -> 0
                if counts.[v.Id] > inside + 1 then v ]
        let inputs = pars |> List.filter (fun p -> uses.ContainsKey p)
        struct (inputs, live)
    let leavesAsSmi v =
        let fact = facts.[v]
        fact.Magnitude <= smiMax && not fact.MayBeNegativeZero
    // Drop trailing operations until all values crossing the join are safe.
    let rec choose length =
        if length < minOps then ValueNone
        else
            let struct (inputs, live) = boundary length
            if not live.IsEmpty && live.Length <= maxCrossing && List.forall leavesAsSmi live then
                ValueSome(struct (length, inputs, live))
            else choose (length - 1)
    // One mask, or arithmetic on already bounded values only, does not pay for
    // a second path: the code generator can prove the latter by itself.
    let worthwhile length (inputs: VReg list) =
        let mutable masks = 0
        let mutable onInput = false
        for i in 0 .. length - 1 do
            let struct (_, _, a, b, op, _) = ops.[i]
            if op = IAnd W32 then masks <- masks + 1
            else
                let loopInput = function Vreg v -> isInput v | Lit _ -> false
                if loopInput a || loopInput b then onInput <- true
        masks >= 2 && onInput && inputs.Length <= maxCrossing

    match choose ops.Count with
    | ValueSome(struct (length, inputs, live)) when worthwhile length inputs ->
        let raws = Dictionary<VReg, VReg>()
        for v in inputs do raws.[v] <- freshInt()
        for i in 0 .. length - 1 do
            let struct (v, _, _, _, _, _) = ops.[i]
            raws.[v] <- freshInt()
        let raw = function
            | Lit n -> Lit(int64 (int32 n >>> smiShift)) // checked by operand
            | Vreg v -> Vreg raws.[v]
        // The slow path cannot rebind the join's parameters.
        let copies = Dictionary<VReg, VReg>()
        for v in live do copies.[v] <- freshLike v
        let copy v = match copies.TryGetValue v with | true, c -> c | _ -> v
        let copyAtom = function Vreg v -> Vreg(copy v) | Lit _ as a -> a

        let dispatch, join = freshLabel(), freshLabel()
        let tagged = live |> List.map (fun v -> struct (v, freshInt(), freshLike v))
        let mutable fast = GotoArgs(join, tagged |> List.map (fun (struct (_, _, t)) -> Vreg t))
        for struct (v, shifted, t) in tagged do
            fast <-
                LetPrim(shifted, LowOp(IShl W32), [Vreg raws.[v]; Lit(int64 smiShift)],
                    LetPrim(t, LowOp(IOr W32), [Vreg shifted; Lit Tag.Smi], fast))
        let mutable slow = GotoArgs(join, live |> List.map (fun v -> Vreg copies.[v]))
        for i in length - 1 .. -1 .. 0 do
            let struct (v, prim, a, b, op, _) = ops.[i]
            fast <- LetPrim(raws.[v], LowOp op, [raw a; raw b], fast)
            slow <- LetPrim(copy v, prim, [copyAtom a; copyAtom b], slow)
        for v in inputs do
            fast <- LetPrim(raws.[v], LowOp(IShr W32), [Vreg v; Lit(int64 smiShift)], fast)

        let struct (_, _, _, _, _, tail) = ops.[length - 1]
        let fastPath, slowPath = fast, slow
        let split ok =
            MultiLabel [
                dispatch, [], CaseRawBool(Vreg ok, fastPath, slowPath)
                join, live, tail
            ]
        let rec guard ok rest =
            match rest with
            | [] -> split ok
            | v :: others ->
                testSmi (Vreg v) (fun next ->
                    let both = freshInt()
                    LetPrim(both, LowOp(IAnd W64), [Vreg ok; Vreg next], guard both others))
        if traceEnabled() then
            eprintfn "[js-iv] integer prefix ops=%d inputs=%d live=%d" length inputs.Length live.Length
        testSmi (Vreg inputs.Head) (fun ok -> guard ok inputs.Tail)
    | _ -> arm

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
    let testSmi value body =
        let mask, tagOk, biased, fits, ok = freshInt(), freshInt(), freshInt(), freshInt(), freshInt()
        let lo = int64 System.Int32.MinValue
        let hi = int64 System.UInt32.MaxValue
        LetPrim(mask, LowOp(IAnd W64), [value; Lit Tag.Mask],
            LetPrim(tagOk, LowOp(ICmp(W64, Eq)), [Vreg mask; Lit Tag.Smi],
                LetPrim(biased, LowOp(ISub W64), [value; Lit lo],
                    LetPrim(fits, LowOp(ICmpU(W64, Le)), [Vreg biased; Lit(hi - lo)],
                        LetPrim(ok, LowOp(IAnd W64), [Vreg tagOk; Vreg fits], body ok)))))
    let guardSmi value enter fallback =
        testSmi value (fun ok -> CaseRawBool(Vreg ok, enter, fallback))
    let mutable removed = 0L
    let mutable branches = 0L
    let rec seed iv slot pars args =
        match pars, args with
        | p :: _, (Lit n as a) :: _ when p = iv && (tryDecodeSmi n).IsSome -> ValueSome(slot, a)
        | p :: _, (Vreg v as a) :: _ when p = iv && v.Kind = ValueKind.Value ->
            ValueSome(slot, a)
        | _ :: ps, _ :: rest -> seed iv (slot + 1) ps rest
        | _ -> ValueNone
    let (|CounterHeader|_|) node : _ voption =
        let rec scan rev e =
            match e with
            | LetPrim(test, LowJsOp ((JsLt | JsLe | JsGt | JsGe) as op), args, body) ->
                ValueSome(List.rev rev, test, op, args, body)
            | LetPrim(_, _, [_; _], rest) -> scan (e :: rev) rest
            | _ -> ValueNone
        scan [] node
    let rewrite e =
        match e with
        | MultiLabel ([entry, [], GotoArgs(dst, initial); header, pars, (CounterHeader(setup, test, op, args, body) as original)] as blocks)
            when dst = header && entry <> header && initial.Length = pars.Length ->
            let candidate =
                match counterTest pars op args body with
                | ValueSome(iv, cmp, bound, c, nots, yes, no) when c = test ->
                    match seed iv 0 pars initial with
                    | ValueSome(slot, start) ->
                        // A computed header needs a guarded raw reduction;
                        // the tagged paths expect the test itself at entry.
                        match setup, start, bound, pars with
                        | [], _, _, _
                        | _, Lit _, Vreg _, [_; _] -> ValueSome(iv, slot, start, cmp, bound, nots, yes, no)
                        | _ -> ValueNone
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
                let binders = collectMultiLabelBinders blocks
                let invalidBindings =
                    (match bound with Vreg v -> setup.IsEmpty && binders.ContainsKey v.Id | Lit _ -> false)
                    || (binders.Values |> Seq.exists ((<>) 1))
                if not (singleUse test && List.forall singleUse nots) || invalidBindings then e
                else
                    let needsGuard = match start, bound with Lit _, Lit _ -> false | _ -> true
                    match recursiveEdge iv entry header slot pars.Length singleUse yes no with
                    | ValueSome(target, (edge, delta, dropped, folded)) when safeCounterStep cmp bound delta ->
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
                        let passed = List.updateAt slot (Vreg step) edge
                        let latch = LetPrim(step, LowOp(IAdd W32), [Vreg iv; Lit(delta <<< smiShift)], GotoArgs(header, passed))
                        let replaceLatch replacement =
                            if obj.ReferenceEquals(yes, target) then replacement
                            else
                                rewriteBottomUp (fun changed child node ->
                                    if obj.ReferenceEquals(node, target) then replacement
                                    elif changed then mapChildren child node
                                    else node) yes
                        let takenArm replacement =
                            speculateIntegerPrefix freshInt freshLike (fun () -> freshLabel header) testSmi
                                pars counts (replaceLatch replacement)
                        let rec reductionPrefix fallback rev node =
                            if obj.ReferenceEquals(node, target) then
                                tryUnboxReduction freshInt freshLike guardSmi (entry, fast, pars, initial)
                                    (slot, cmp, bound, delta) (rev, edge, no) fallback setup binders
                            else
                                match node with
                                | LetPrim(_, _, [_; _], rest) -> reductionPrefix fallback (node :: rev) rest
                                | _ -> ValueNone
                        let reduction =
                            match start, bound, pars with
                            | Lit _, Lit _, [_; _] -> reductionPrefix ValueNone [] yes
                            | Lit _, Vreg _, [_; _] -> reductionPrefix (ValueSome(header, original)) [] yes
                            | _ -> ValueNone
                        if setup.IsEmpty then removed <- removed + int64 nots.Length
                        match reduction with
                        | ValueSome raw -> raw
                        | ValueNone when not setup.IsEmpty -> e
                        | ValueNone when not needsGuard ->
                            removed <- removed + dropped
                            branches <- branches + folded
                            let branch =
                                LetPrim(cond, LowOp(ICmp(W32, cmp)), [Vreg iv; taggedBound],
                                    CaseRawBool(Vreg cond, takenArm latch, no))
                            if traceEnabled() then eprintfn "[js-iv] tagged %A %A step=%d" cmp bound delta
                            MultiLabel [entry, [], GotoArgs(header, initial); header, pars, branch]
                        | ValueNone ->
                                // Version only the test and update, not calls, ICs, throwing
                                // branches or the exit. The mode is fixed before the loop: a
                                // Smi counter stays one, and a generic update goes back to the
                                // original JS test, even if its type changes. Both modes keep
                                // the original parameters, so no edge copies them twice.
                                let dispatch, shared = freshLabel header, freshLabel header
                                let fastTest, slowTest = freshInt(), freshInt()
                                let loop isFast =
                                    let fastBody =
                                        LetPrim(fastTest, LowOp(ICmp(W32, cmp)), [Vreg iv; taggedBound],
                                            GotoArgs(shared, [Vreg fastTest]))
                                    let slowBody =
                                        LetPrim(test, LowJsOp op, args,
                                            LetPrim(slowTest, LowOp(ICmp(W64, Eq)), [Vreg test; Lit Tag.True],
                                                GotoArgs(shared, [Vreg slowTest])))
                                    let update = CaseRawBool(Vreg isFast, latch, target)
                                    MultiLabel [
                                        entry, [], GotoArgs(header, initial)
                                        header, pars,
                                            MultiLabel [
                                                dispatch, [], CaseRawBool(Vreg isFast, fastBody, slowBody)
                                                shared, [cond], CaseRawBool(Vreg cond, takenArm update, no)
                                            ]
                                    ]
                                if traceEnabled() then eprintfn "[js-iv] guarded %A %A step=%d" cmp bound delta
                                match start, bound with
                                | Vreg _, Vreg _ ->
                                    testSmi bound (fun boundOk ->
                                        testSmi start (fun startOk ->
                                            let isFast = freshInt()
                                            LetPrim(isFast, LowOp(IAnd W64), [Vreg boundOk; Vreg startOk], loop isFast)))
                                | Vreg _, _ -> testSmi start loop
                                | _ -> testSmi bound loop
                    | _ -> e
            | _ -> e
        | _ -> e
    let result = rewriteBottomUp (fun changed child e ->
        rewrite (if changed then mapChildren child e else e)) expr
    result, { emptyStats with PrimitiveBindingsRemoved = removed; BranchesFolded = branches }

// ============================================================================
// Pass 4: JS SMI strict-equality chain -> guarded Switch (PIC jump table)
// ============================================================================

/// Collapse maximal chains of >= 4 `LetPrim(c, LowJsOp (JsStrictEq|JsStrictNe), [Vreg x; Lit smiLit],
/// CaseTaggedBool(Vreg c, arm, rest))` against distinct canonical JS SMI literals
/// (`(smiLit &&& Tag.Mask) = Tag.Smi && isCanonicalTagged32 smiLit`) into a single SMI-tag
/// guard feeding `Switch(W32, Vreg x, smiCases, def)`. Non-SMI values (including `-0`,
/// HeapNumbers, strings, objects, booleans, null, undefined) fall back to the original
/// strict-equality chain via shared `MultiLabel` targets (zero arm/label duplication).
let private recognizeJsSmiSwitches (expr: Expr) : Expr * OptimizeStats =
    let useCounts = Dictionary<int, int>()
    iterRegisters (fun v ->
        match useCounts.TryGetValue v.Id with
        | true, n -> useCounts.[v.Id] <- n + 1
        | false, _ -> useCounts.[v.Id] <- 1) expr
    let tryExtractSmiEq (e: Expr) : (VReg * VReg * JsOp * int64 * int64 * Expr * Expr) option =
        match e with
        | LetPrim(c, LowJsOp((JsStrictEq | JsStrictNe) as op), [Vreg x; Lit k], CaseTaggedBool(Vreg c2, thn, els))
        | LetPrim(c, LowJsOp((JsStrictEq | JsStrictNe) as op), [Lit k; Vreg x], CaseTaggedBool(Vreg c2, thn, els))
            when c = c2 && c <> x && useCounts.[c.Id] = 2 && (tryDecodeSmi k).IsSome ->
            if op = JsStrictEq then Some(c, x, op, int64 (int32 k), k, thn, els)
            else Some(c, x, op, int64 (int32 k), k, els, thn)
        | _ -> None
    // Mark non-head links of strict-eq chains by compare VReg id so `rewriteBottomUp`
    // only collapses at the maximal chain head.
    let chainTails = HashSet<int>()
    let scanWork = Stack<Expr>()
    scanWork.Push expr
    while scanWork.Count > 0 do
        let node = scanWork.Pop()
        match tryExtractSmiEq node with
        | Some(_, x, _, _, _, _, fallthrough) ->
            match tryExtractSmiEq fallthrough with
            | Some(cNext, xNext, _, _, _, _, _) when xNext = x ->
                chainTails.Add cNext.Id |> ignore
            | _ -> ()
        | None -> ()
        iterExprSteps (fun ch -> scanWork.Push ch) node
    let mutable nextId = -1
    let freshId () =
        if nextId < 0 then nextId <- exprMaxVReg expr + 1
        let id = nextId
        nextId <- nextId + 1
        id
    let freshInt () = VReg.stated (freshId()) ValueKind.Int
    let existingLabels = lazy (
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
            iterExprSteps (fun ch -> work.Push ch) node
        names)
    let mutable labelSeq = 0
    let freshLabel prefix =
        let mutable name = sprintf "%s$jssw%d" prefix labelSeq
        labelSeq <- labelSeq + 1
        while not (existingLabels.Value.Add name) do
            name <- sprintf "%s$jssw%d" prefix labelSeq
            labelSeq <- labelSeq + 1
        name
    let mutable folded = 0L
    let result =
        expr |> rewriteBottomUp (fun changed child e ->
            let e' = if changed then mapChildren child e else e
            match tryExtractSmiEq e' with
            | Some(c0, x, _, _, _, _, _) when not (chainTails.Contains c0.Id) ->
                let seen = HashSet<int64>()
                let steps = ResizeArray<VReg * JsOp * int64 * int64 * Expr>()
                let mutable cur = e'
                let mutable collecting = true
                while collecting do
                    match tryExtractSmiEq cur with
                    | Some(c, x2, op, kNorm, kOrig, matchedArm, fallthrough) when x2 = x && seen.Add kNorm ->
                        steps.Add(c, op, kNorm, kOrig, matchedArm)
                        cur <- fallthrough
                    | _ ->
                        collecting <- false
                if steps.Count >= 4 then
                    folded <- folded + int64 (steps.Count - 1)
                    let entryLbl = freshLabel "entry"
                    let defLbl = freshLabel "def"
                    let armLbls = Array.init steps.Count (fun i -> freshLabel (sprintf "arm%d" i))
                    let switchCases =
                        [ for i = 0 to steps.Count - 1 do
                            let (_, _, kNorm, _, _) = steps.[i]
                            yield kNorm, Goto armLbls.[i] ]
                    let fallbackChain =
                        let mutable fb = Goto defLbl
                        for i = steps.Count - 1 downto 0 do
                            let (c, op, _, kOrig, _) = steps.[i]
                            let armJump = Goto armLbls.[i]
                            let condExpr =
                                if op = JsStrictEq then CaseTaggedBool(Vreg c, armJump, fb)
                                else CaseTaggedBool(Vreg c, fb, armJump)
                            fb <- LetPrim(c, LowJsOp op, [Vreg x; Lit kOrig], condExpr)
                        fb
                    let mask, tagOk, biased, fits, isSmi =
                        freshInt(), freshInt(), freshInt(), freshInt(), freshInt()
                    let lo = int64 System.Int32.MinValue
                    let hi = int64 System.UInt32.MaxValue
                    let guarded =
                        LetPrim(mask, LowOp(IAnd W64), [Vreg x; Lit Tag.Mask],
                            LetPrim(tagOk, LowOp(ICmp(W64, Eq)), [Vreg mask; Lit Tag.Smi],
                                LetPrim(biased, LowOp(ISub W64), [Vreg x; Lit lo],
                                    LetPrim(fits, LowOp(ICmpU(W64, Le)), [Vreg biased; Lit(hi - lo)],
                                        LetPrim(isSmi, LowOp(IAnd W64), [Vreg tagOk; Vreg fits],
                                            CaseRawBool(Vreg isSmi,
                                                Switch(W32, Vreg x, switchCases, Goto defLbl),
                                                fallbackChain))))))
                    let blocks =
                        [ yield entryLbl, [], guarded
                          for i = 0 to steps.Count - 1 do
                            let (_, _, _, _, arm) = steps.[i]
                            yield armLbls.[i], [], arm
                          yield defLbl, [], cur ]
                    MultiLabel blocks
                else
                    e'
            | _ -> e')
    result, { emptyStats with BranchesFolded = folded }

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
            else body, emptyStats }
      { Name = "js-switch"
        Run = fun body ->
            if System.Environment.GetEnvironmentVariable("JS_LOWIR_OPT_JS_SWITCH") <> "0" then recognizeJsSmiSwitches body
            else body, emptyStats } ]
