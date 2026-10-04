/// Small, source-independent HighLang simplifications.
module Js.IR.HighLangOptimize

open System
open System.Runtime.CompilerServices
open Js.IR
open Js.IR.Types
open Js.IR.SemanticDomains

module HL = Js.IR.HighLang

let private optimizerSemanticValidationOptions : HL.SemanticValidationOptions = {
    AllowedDomains =
        Set.ofList [
            SourceNeutralSemantics
            FSharpSemantics
            JavaScriptSemantics
            WasmSemantics
            SharedAbiSemantics
            RuntimeSemantics
            MachineSemantics
        ]
    WarnOnUnknownBuiltin = true
    WarnOnBuiltinDomainMismatch = true
    WarnOnJsBoolValueIf = false
    WarnOnRuntimeCall = false
}

let private requireOptimizerSemantics context expr =
    HL.requireSemantics optimizerSemanticValidationOptions context expr

let private tryBuiltinRefCall =
    function
    | HL.SemanticBuiltin(builtin, args) -> Some(builtin, args)
    | _ -> None

let private isNoop =
    function
    | HL.Lit(HL.LInt 0L) -> true
    | _ -> false

let private tryRawBoolOfInt =
    function
    | 0L -> Some false
    | 1L -> Some true
    | _ -> None

let private tryJsBoolOfInt =
    function
    | n when n = Tag.False -> Some false
    | n when n = Tag.True -> Some true
    | _ -> None

let private rebuildIfLike original cond thn els =
    match original with
    | HL.IfFSharpBool _ -> HL.IfFSharpBool(cond, thn, els)
    | HL.IfRawBool _ -> HL.IfRawBool(cond, thn, els)
    | HL.IfJsTruthy _ -> HL.IfJsTruthy(cond, thn, els)
    | _ -> HL.IfJsBool(cond, thn, els)

let private isFalseExpr =
    function
    | HL.Lit(HL.LBool false)
    | HL.Lit(HL.LInt 0L) -> true
    | _ -> false

let rec private branchOnShortCircuitAndWith makeBranch cond ifTrue ifFalse =
    match cond with
    | HL.IfJsBool(left, right, falseExpr) when isFalseExpr falseExpr ->
        let makeJsBool c t e = HL.IfJsBool(c, t, e)
        branchOnShortCircuitAndWith makeJsBool left (branchOnShortCircuitAndWith makeJsBool right ifTrue ifFalse) ifFalse
    | HL.IfFSharpBool(left, right, falseExpr) when isFalseExpr falseExpr ->
        let makeFSharpBool c t e = HL.IfFSharpBool(c, t, e)
        branchOnShortCircuitAndWith makeFSharpBool left (branchOnShortCircuitAndWith makeFSharpBool right ifTrue ifFalse) ifFalse
    | HL.IfRawBool(left, right, falseExpr) when isFalseExpr falseExpr ->
        let makeRawBool c t e = HL.IfRawBool(c, t, e)
        branchOnShortCircuitAndWith makeRawBool left (branchOnShortCircuitAndWith makeRawBool right ifTrue ifFalse) ifFalse
    | _ ->
        makeBranch cond ifTrue ifFalse

let private branchOnShortCircuitAnd cond ifTrue ifFalse =
    branchOnShortCircuitAndWith (fun c t e -> HL.IfRawBool(c, t, e)) cond ifTrue ifFalse

let private compactShortCircuitAndLoopBody =
    function
    | HL.IfRawBool(cond, HL.Seq(loopBody, HL.Continue 0), HL.Break(0, [])) ->
        match cond with
        | HL.IfJsBool(_, _, falseExpr)
        | HL.IfFSharpBool(_, _, falseExpr)
        | HL.IfRawBool(_, _, falseExpr) when isFalseExpr falseExpr ->
            Some(branchOnShortCircuitAnd cond (HL.Seq(loopBody, HL.Continue 0)) (HL.Break(0, [])))
        | _ ->
            None
    | _ ->
        None

let private evalCmp op a b =
    match op with
    | Eq -> a = b
    | Ne -> a <> b
    | Lt -> a < b
    | Le -> a <= b
    | Gt -> a > b
    | Ge -> a >= b

let private evalOp op args =
    match op, args with
    | IAdd W64, [a; b] -> Some(a + b)
    | ISub W64, [a; b] -> Some(a - b)
    | IMul W64, [a; b] -> Some(a * b)
    | IDiv W64, [a; b] when b <> 0L -> Some(a / b)
    | IRem W64, [a; b] when b <> 0L -> Some(a % b)
    | IAnd W64, [a; b] -> Some(a &&& b)
    | IOr W64, [a; b] -> Some(a ||| b)
    | IXor W64, [a; b] -> Some(a ^^^ b)
    | IShl W64, [a; b] -> Some(a <<< int b)
    | IShr W64, [a; b] -> Some(a >>> int b)
    | IShrU W64, [a; b] -> Some(int64 (uint64 a >>> int b))
    | ICmp(W64, cmp), [a; b] -> Some(if evalCmp cmp a b then 1L else 0L)
    | ICmpU(W64, cmp), [a; b] ->
        let a' = uint64 a
        let b' = uint64 b
        let res =
            match cmp with
            | Eq -> a' = b'
            | Ne -> a' <> b'
            | Lt -> a' < b'
            | Le -> a' <= b'
            | Gt -> a' > b'
            | Ge -> a' >= b'
        Some(if res then 1L else 0L)
    | _ -> None

type private FreeVarsCacheEntry = {
    Vars: Set<Ident.Ident>
}

let private freeVarsCache = ConditionalWeakTable<obj, FreeVarsCacheEntry>()

let rec private freeVars expr =
    match freeVarsCache.TryGetValue(expr :> obj) with
    | true, cached -> cached.Vars
    | false, _ ->
        let vars = computeFreeVars expr
        lock freeVarsCache (fun () ->
            match freeVarsCache.TryGetValue(expr :> obj) with
            | true, cached -> cached.Vars
            | false, _ ->
                freeVarsCache.Add(expr :> obj, { Vars = vars })
                vars)

and private computeFreeVars expr =
    let many xs =
        xs |> List.fold (fun acc e -> Set.union acc (freeVars e)) Set.empty

    match expr with
    | HL.Lit _ -> Set.empty
    | HL.Var v -> Set.singleton v
    | HL.Let(names, value, body) ->
        Set.union (freeVars value) (Set.difference (freeVars body) (Set.ofList names))
    | HL.Set(name, value) ->
        Set.add name (freeVars value)
    | HL.LetRec(bindings, body) ->
        let names = bindings |> List.map (fun (name, _, _, _) -> name) |> Set.ofList
        let bindingVars =
            bindings
            |> List.fold (fun acc (_, ps, rest, b) ->
                let bound = Set.ofList (HL.Params.all ps) |> fun s -> rest |> Option.map (fun r -> Set.add r s) |> Option.defaultValue s
                Set.union acc (Set.difference (freeVars b) bound)) Set.empty
        Set.difference (Set.union bindingVars (freeVars body)) names
    | HL.Lambda(ps, rest, body) ->
        let bound = Set.ofList (HL.Params.all ps) |> fun s -> rest |> Option.map (fun r -> Set.add r s) |> Option.defaultValue s
        Set.difference (freeVars body) bound
    | HL.Seq(a, b) -> Set.union (freeVars a) (freeVars b)
    | HL.IfJsBool(c, t, e)
    | HL.IfFSharpBool(c, t, e)
    | HL.IfRawBool(c, t, e)
    | HL.IfJsTruthy(c, t, e) -> Set.unionMany [freeVars c; freeVars t; freeVars e]
    | HL.Block body | HL.Loop body -> freeVars body
    | HL.Break(_, values) | HL.Return values -> many values
    | HL.Continue _ -> Set.empty
    | HL.Op(_, args)
    | HL.FSharpOp(_, args)
    | HL.JsOp(_, args)
        | HL.SemanticBuiltin(_, args)
    | HL.Intrinsic(_, args) -> many args
    | HL.FSharpFieldGet(_, receiver, slot) -> Set.union (freeVars receiver) (freeVars slot)
    | HL.FSharpFieldSet(_, receiver, slot, value) -> Set.unionMany [freeVars receiver; freeVars slot; freeVars value]
    | HL.RuntimeCall(func, args)
    | HL.JsCall(func, args)
    | HL.FSharpCall(func, args)
    | HL.WasmCall(func, args) -> Set.union (freeVars func) (many args)
    | HL.Load(_, ptr) -> freeVars ptr
    | HL.Store(_, ptr, value) -> Set.union (freeVars ptr) (freeVars value)
    | HL.JsPropGet(obj, _) -> freeVars obj
    | HL.JsPropSet(obj, _, value) -> Set.union (freeVars obj) (freeVars value)
    | HL.JsPropGetDyn(obj, key)
    | HL.JsArrayGet(obj, key) -> Set.union (freeVars obj) (freeVars key)
    | HL.JsPropSetDyn(obj, key, value)
    | HL.JsArraySet(obj, key, value) -> Set.unionMany [freeVars obj; freeVars key; freeVars value]
    | HL.JsNewArray elems -> many elems
    | HL.JsNewObject props -> props |> List.map snd |> many
    | HL.Throw(_, payload) -> many payload
    | HL.Try(body, catches, catchAll) ->
        let catchVars =
            catches
            |> List.fold (fun acc (_, names, handler) ->
                Set.union acc (Set.difference (freeVars handler) (Set.ofList names))) Set.empty
        Set.unionMany [freeVars body; catchVars; catchAll |> Option.map freeVars |> Option.defaultValue Set.empty]
    | HL.ICGet(obj, _, _) -> freeVars obj

let rec private isPure expr =
    match expr with
    | HL.Lit _ | HL.Var _ -> true
    | HL.Op(_, args)
    | HL.FSharpOp(_, args)
    | HL.JsOp(_, args)
    | HL.Intrinsic(_, args) -> List.forall isPure args
    | HL.Load(_, ptr) -> isPure ptr
    | HL.Lambda _ -> true
    | _ -> false

let private hlInlineMaxNodes () =
    match Int32.TryParse(Environment.GetEnvironmentVariable("JS_HL_INLINE_MAX_NODES")) with
    | true, n when n > 0 -> n
    | _ -> 32

let private removeMany (names: Ident.Ident list) (subst: Map<Ident.Ident, 'T>) =
    names |> List.fold (fun acc name -> Map.remove name acc) subst

let rec private nodeCount expr =
    let many xs = xs |> List.sumBy nodeCount
    match expr with
    | HL.Lit _ | HL.Var _ | HL.Continue _ -> 1
    | HL.Let(_, value, body) -> 1 + nodeCount value + nodeCount body
    | HL.Set(_, value) -> 1 + nodeCount value
    | HL.LetRec(bindings, body) ->
        1 + nodeCount body + (bindings |> List.sumBy (fun (_, _, _, b) -> nodeCount b))
    | HL.Lambda(_, _, body) -> 1 + nodeCount body
    | HL.Seq(a, b) -> 1 + nodeCount a + nodeCount b
    | HL.IfJsBool(c, t, e)
    | HL.IfFSharpBool(c, t, e)
    | HL.IfRawBool(c, t, e)
    | HL.IfJsTruthy(c, t, e) -> 1 + nodeCount c + nodeCount t + nodeCount e
    | HL.Block body | HL.Loop body -> 1 + nodeCount body
    | HL.Break(_, values) | HL.Return values -> 1 + many values
    | HL.Op(_, args)
    | HL.FSharpOp(_, args)
    | HL.JsOp(_, args)
        | HL.SemanticBuiltin(_, args)
    | HL.Intrinsic(_, args) -> 1 + many args
    | HL.FSharpFieldGet(_, receiver, slot) -> 1 + nodeCount receiver + nodeCount slot
    | HL.FSharpFieldSet(_, receiver, slot, value) -> 1 + nodeCount receiver + nodeCount slot + nodeCount value
    | HL.RuntimeCall(func, args)
    | HL.JsCall(func, args)
    | HL.FSharpCall(func, args)
    | HL.WasmCall(func, args) -> 1 + nodeCount func + many args
    | HL.Load(_, ptr) -> 1 + nodeCount ptr
    | HL.Store(_, ptr, value) -> 1 + nodeCount ptr + nodeCount value
    | HL.JsPropGet(obj, _) -> 1 + nodeCount obj
    | HL.JsPropSet(obj, _, value) -> 1 + nodeCount obj + nodeCount value
    | HL.JsPropGetDyn(obj, key)
    | HL.JsArrayGet(obj, key) -> 1 + nodeCount obj + nodeCount key
    | HL.JsPropSetDyn(obj, key, value)
    | HL.JsArraySet(obj, key, value) -> 1 + nodeCount obj + nodeCount key + nodeCount value
    | HL.JsNewArray elems -> 1 + many elems
    | HL.JsNewObject props -> 1 + (props |> List.map snd |> many)
    | HL.Throw(_, payload) -> 1 + many payload
    | HL.Try(body, catches, catchAll) ->
        1
        + nodeCount body
        + (catches |> List.sumBy (fun (_, _, h) -> nodeCount h))
        + (catchAll |> Option.map nodeCount |> Option.defaultValue 0)
    | HL.ICGet(obj, _, _) -> 1 + nodeCount obj

let rec private hasHeavyControl expr =
    match expr with
    | HL.Loop _
    | HL.Block _
    | HL.LetRec _
    | HL.Lambda _
    | HL.Throw _
    | HL.Try _
    | HL.Return _
    | HL.Break _
    | HL.Continue _ -> true
    | HL.Lit _ | HL.Var _ -> false
    | HL.Let(_, value, body) -> hasHeavyControl value || hasHeavyControl body
    | HL.Set(_, value) -> hasHeavyControl value
    | HL.Seq(a, b) -> hasHeavyControl a || hasHeavyControl b
    | HL.IfJsBool(c, t, e)
    | HL.IfFSharpBool(c, t, e)
    | HL.IfRawBool(c, t, e)
    | HL.IfJsTruthy(c, t, e) -> hasHeavyControl c || hasHeavyControl t || hasHeavyControl e
    | HL.Op(_, args)
    | HL.FSharpOp(_, args)
    | HL.JsOp(_, args)
        | HL.SemanticBuiltin(_, args)
    | HL.Intrinsic(_, args) -> args |> List.exists hasHeavyControl
    | HL.FSharpFieldGet(_, receiver, slot) -> hasHeavyControl receiver || hasHeavyControl slot
    | HL.FSharpFieldSet(_, receiver, slot, value) -> hasHeavyControl receiver || hasHeavyControl slot || hasHeavyControl value
    | HL.RuntimeCall(func, args)
    | HL.JsCall(func, args)
    | HL.FSharpCall(func, args)
    | HL.WasmCall(func, args) -> hasHeavyControl func || (args |> List.exists hasHeavyControl)
    | HL.Load(_, ptr) -> hasHeavyControl ptr
    | HL.Store(_, ptr, value) -> hasHeavyControl ptr || hasHeavyControl value
    | HL.JsPropGet(obj, _) -> hasHeavyControl obj
    | HL.JsPropSet(obj, _, value) -> hasHeavyControl obj || hasHeavyControl value
    | HL.JsPropGetDyn(obj, key)
    | HL.JsArrayGet(obj, key) -> hasHeavyControl obj || hasHeavyControl key
    | HL.JsPropSetDyn(obj, key, value)
    | HL.JsArraySet(obj, key, value) -> hasHeavyControl obj || hasHeavyControl key || hasHeavyControl value
    | HL.JsNewArray elems -> elems |> List.exists hasHeavyControl
    | HL.JsNewObject props -> props |> List.exists (snd >> hasHeavyControl)
    | HL.ICGet(obj, _, _) -> hasHeavyControl obj

let rec private modifiedVars expr =
    let many xs =
        xs |> List.fold (fun acc e -> Set.union acc (modifiedVars e)) Set.empty
    match expr with
    | HL.Lit _ | HL.Var _ | HL.Continue _ -> Set.empty
    | HL.Let(_, value, body) -> Set.union (modifiedVars value) (modifiedVars body)
    | HL.Set(name, value) -> Set.add name (modifiedVars value)
    | HL.LetRec(bindings, body) ->
        Set.union (modifiedVars body) (bindings |> List.map (fun (_, _, _, b) -> modifiedVars b) |> Set.unionMany)
    | HL.Lambda(_, _, body) -> modifiedVars body
    | HL.Seq(a, b) -> Set.union (modifiedVars a) (modifiedVars b)
    | HL.IfJsBool(c, t, e)
    | HL.IfFSharpBool(c, t, e)
    | HL.IfRawBool(c, t, e)
    | HL.IfJsTruthy(c, t, e) -> Set.unionMany [modifiedVars c; modifiedVars t; modifiedVars e]
    | HL.Block body | HL.Loop body -> modifiedVars body
    | HL.Break(_, values) | HL.Return values -> many values
    | HL.Op(_, args)
    | HL.FSharpOp(_, args)
    | HL.JsOp(_, args)
        | HL.SemanticBuiltin(_, args)
    | HL.Intrinsic(_, args) -> many args
    | HL.FSharpFieldGet(_, receiver, slot) -> Set.union (modifiedVars receiver) (modifiedVars slot)
    | HL.FSharpFieldSet(_, receiver, slot, value) -> Set.unionMany [modifiedVars receiver; modifiedVars slot; modifiedVars value]
    | HL.RuntimeCall(func, args)
    | HL.JsCall(func, args)
    | HL.FSharpCall(func, args)
    | HL.WasmCall(func, args) -> Set.union (modifiedVars func) (many args)
    | HL.Load(_, ptr) -> modifiedVars ptr
    | HL.Store(_, ptr, value) -> Set.union (modifiedVars ptr) (modifiedVars value)
    | HL.JsPropGet(obj, _) -> modifiedVars obj
    | HL.JsPropSet(obj, _, value) -> Set.union (modifiedVars obj) (modifiedVars value)
    | HL.JsPropGetDyn(obj, key)
    | HL.JsArrayGet(obj, key) -> Set.union (modifiedVars obj) (modifiedVars key)
    | HL.JsPropSetDyn(obj, key, value)
    | HL.JsArraySet(obj, key, value) -> Set.unionMany [modifiedVars obj; modifiedVars key; modifiedVars value]
    | HL.JsNewArray elems -> many elems
    | HL.JsNewObject props -> props |> List.map snd |> many
    | HL.Throw(_, payload) -> many payload
    | HL.Try(body, catches, catchAll) ->
        Set.unionMany [
            modifiedVars body
            catches |> List.map (fun (_, _, h) -> modifiedVars h) |> Set.unionMany
            catchAll |> Option.map modifiedVars |> Option.defaultValue Set.empty
        ]
    | HL.ICGet(obj, _, _) -> modifiedVars obj

let rec private boundVars expr =
    let many xs =
        xs |> List.fold (fun acc e -> Set.union acc (boundVars e)) Set.empty
    match expr with
    | HL.Lit _ | HL.Var _ | HL.Continue _ -> Set.empty
    | HL.Let(names, value, body) ->
        Set.unionMany [Set.ofList names; boundVars value; boundVars body]
    | HL.Set(_, value) -> boundVars value
    | HL.LetRec(bindings, body) ->
        let bindingNames = bindings |> List.map (fun (n, _, _, _) -> n) |> Set.ofList
        let bindingVars =
            bindings
            |> List.map (fun (_, ps, rest, b) ->
                Set.unionMany [
                    Set.ofList (HL.Params.all ps)
                    rest |> Option.map Set.singleton |> Option.defaultValue Set.empty
                    boundVars b
                ])
            |> Set.unionMany
        Set.unionMany [bindingNames; bindingVars; boundVars body]
    | HL.Lambda(ps, rest, body) ->
        Set.unionMany [
            Set.ofList (HL.Params.all ps)
            rest |> Option.map Set.singleton |> Option.defaultValue Set.empty
            boundVars body
        ]
    | HL.Seq(a, b) -> Set.union (boundVars a) (boundVars b)
    | HL.IfJsBool(c, t, e)
    | HL.IfFSharpBool(c, t, e)
    | HL.IfRawBool(c, t, e)
    | HL.IfJsTruthy(c, t, e) -> Set.unionMany [boundVars c; boundVars t; boundVars e]
    | HL.Block body | HL.Loop body -> boundVars body
    | HL.Break(_, values) | HL.Return values -> many values
    | HL.Op(_, args)
    | HL.FSharpOp(_, args)
    | HL.JsOp(_, args)
        | HL.SemanticBuiltin(_, args)
    | HL.Intrinsic(_, args) -> many args
    | HL.FSharpFieldGet(_, receiver, slot) -> Set.union (boundVars receiver) (boundVars slot)
    | HL.FSharpFieldSet(_, receiver, slot, value) -> Set.unionMany [boundVars receiver; boundVars slot; boundVars value]
    | HL.RuntimeCall(func, args)
    | HL.JsCall(func, args)
    | HL.FSharpCall(func, args)
    | HL.WasmCall(func, args) -> Set.union (boundVars func) (many args)
    | HL.Load(_, ptr) -> boundVars ptr
    | HL.Store(_, ptr, value) -> Set.union (boundVars ptr) (boundVars value)
    | HL.JsPropGet(obj, _) -> boundVars obj
    | HL.JsPropSet(obj, _, value) -> Set.union (boundVars obj) (boundVars value)
    | HL.JsPropGetDyn(obj, key)
    | HL.JsArrayGet(obj, key) -> Set.union (boundVars obj) (boundVars key)
    | HL.JsPropSetDyn(obj, key, value)
    | HL.JsArraySet(obj, key, value) -> Set.unionMany [boundVars obj; boundVars key; boundVars value]
    | HL.JsNewArray elems -> many elems
    | HL.JsNewObject props -> props |> List.map snd |> many
    | HL.Throw(_, payload) -> many payload
    | HL.Try(body, catches, catchAll) ->
        Set.unionMany [
            boundVars body
            catches
            |> List.map (fun (_, names, h) -> Set.union (Set.ofList names) (boundVars h))
            |> Set.unionMany
            catchAll |> Option.map boundVars |> Option.defaultValue Set.empty
        ]
    | HL.ICGet(obj, _, _) -> boundVars obj

let private isSimpleInlineArg =
    function
    | HL.Lit _ | HL.Var _ -> true
    | _ -> false

let private inlineCandidate maxNodes (name: Ident.Ident) (ps: Ident.Ident list) (rest: Ident.Ident option) (body: HL.Expr) =
    rest.IsNone
    && nodeCount body <= maxNodes
    && not (hasHeavyControl body)
    && Set.isEmpty (Set.intersect (modifiedVars body) (Set.ofList ps))
    && not (Set.contains name (freeVars body))

let rec private substitute (subst: Map<Ident.Ident, HL.Expr>) (expr: HL.Expr) : HL.Expr =
    if Map.isEmpty subst then
        expr
    else
        let go = substitute subst
        match expr with
        | HL.Lit _ | HL.Continue _ -> expr
        | HL.Var v ->
            Map.tryFind v subst |> Option.defaultValue expr
        | HL.Let(names, value, body) ->
            HL.Let(names, go value, substitute (removeMany names subst) body)
        | HL.Set(name, value) ->
            HL.Set(name, go value)
        | HL.LetRec(bindings, body) ->
            let names = bindings |> List.map (fun (n, _, _, _) -> n)
            let outerSubst = removeMany names subst
            let bindings' =
                bindings
                |> List.map (fun (name, ps, rest, body) ->
                    let localSubst =
                        removeMany (HL.Params.all ps) outerSubst
                        |> fun s -> rest |> Option.map (fun r -> Map.remove r s) |> Option.defaultValue s
                    name, ps, rest, substitute localSubst body)
            HL.LetRec(bindings', substitute outerSubst body)
        | HL.Lambda(ps, rest, body) ->
            let subst' =
                removeMany (HL.Params.all ps) subst
                |> fun s -> rest |> Option.map (fun r -> Map.remove r s) |> Option.defaultValue s
            HL.Lambda(ps, rest, substitute subst' body)
        | HL.Seq(a, b) -> HL.Seq(go a, go b)
        | HL.IfJsBool(c, t, e)
        | HL.IfFSharpBool(c, t, e)
        | HL.IfRawBool(c, t, e)
        | HL.IfJsTruthy(c, t, e) -> rebuildIfLike expr (go c) (go t) (go e)
        | HL.Block body -> HL.Block(go body)
        | HL.Loop body -> HL.Loop(go body)
        | HL.Break(depth, values) -> HL.Break(depth, List.map go values)
        | HL.Return values -> HL.Return(List.map go values)
        | HL.Op(op, args) -> HL.Op(op, List.map go args)
        | HL.FSharpOp(op, args) -> HL.FSharpOp(op, List.map go args)
        | HL.FSharpFieldGet(op, receiver, slot) -> HL.FSharpFieldGet(op, go receiver, go slot)
        | HL.FSharpFieldSet(op, receiver, slot, value) -> HL.FSharpFieldSet(op, go receiver, go slot, go value)
        | HL.Load(w, ptr) -> HL.Load(w, go ptr)
        | HL.Store(w, ptr, value) -> HL.Store(w, go ptr, go value)
        | HL.JsOp(op, args) -> HL.JsOp(op, List.map go args)
        | HL.JsPropGet(obj, prop) -> HL.JsPropGet(go obj, prop)
        | HL.JsPropSet(obj, prop, value) -> HL.JsPropSet(go obj, prop, go value)
        | HL.JsPropGetDyn(obj, key) -> HL.JsPropGetDyn(go obj, go key)
        | HL.JsPropSetDyn(obj, key, value) -> HL.JsPropSetDyn(go obj, go key, go value)
        | HL.JsArrayGet(arr, idx) -> HL.JsArrayGet(go arr, go idx)
        | HL.JsArraySet(arr, idx, value) -> HL.JsArraySet(go arr, go idx, go value)
        | HL.JsNewArray elems -> HL.JsNewArray(List.map go elems)
        | HL.JsNewObject props -> HL.JsNewObject(props |> List.map (fun (k, v) -> k, go v))
        | HL.RuntimeCall(func, args) -> HL.RuntimeCall(go func, List.map go args)
        | HL.JsCall(func, args) -> HL.JsCall(go func, List.map go args)
        | HL.FSharpCall(func, args) -> HL.FSharpCall(go func, List.map go args)
        | HL.WasmCall(func, args) -> HL.WasmCall(go func, List.map go args)
        | HL.SemanticBuiltin(builtin, args) -> HL.SemanticBuiltin(builtin, List.map go args)
        | HL.Intrinsic(intr, args) -> HL.Intrinsic(intr, List.map go args)
        | HL.Throw(tag, payload) -> HL.Throw(tag, List.map go payload)
        | HL.Try(body, catches, catchAll) ->
            let catches' =
                catches
                |> List.map (fun (tag, names, handler) ->
                    tag, names, substitute (removeMany names subst) handler)
            HL.Try(go body, catches', Option.map go catchAll)
        | HL.ICGet(obj, propHash, icDataAddr) -> HL.ICGet(go obj, propHash, icDataAddr)

let rec private inlineCalls (candidates: Map<Ident.Ident, Ident.Ident list * HL.Expr>) (expr: HL.Expr) : HL.Expr =
    let go = inlineCalls candidates
    match expr with
    | HL.RuntimeCall(HL.Var name, args) ->
        let args' = List.map go args
        match Map.tryFind name candidates with
        | Some(ps, body)
            when ps.Length = args'.Length
                 && List.forall isSimpleInlineArg args' ->
            let argFree =
                args'
                |> List.fold (fun acc arg -> Set.union acc (freeVars arg)) Set.empty
            if Set.isEmpty (Set.intersect argFree (boundVars body)) then
                (ps, args')
                ||> List.zip
                |> Map.ofList
                |> fun subst -> substitute subst body
            else
                HL.RuntimeCall(HL.Var name, args')
        | _ ->
            HL.RuntimeCall(HL.Var name, args')
    | HL.FSharpCall(HL.Var name, args) ->
        let args' = List.map go args
        match Map.tryFind name candidates with
        | Some(ps, body)
            when ps.Length = args'.Length
                 && List.forall isSimpleInlineArg args' ->
            let argFree =
                args'
                |> List.fold (fun acc arg -> Set.union acc (freeVars arg)) Set.empty
            if Set.isEmpty (Set.intersect argFree (boundVars body)) then
                (ps, args')
                ||> List.zip
                |> Map.ofList
                |> fun subst -> substitute subst body
            else
                HL.FSharpCall(HL.Var name, args')
        | _ ->
            HL.FSharpCall(HL.Var name, args')
    | HL.WasmCall(HL.Var name, args) ->
        let args' = List.map go args
        match Map.tryFind name candidates with
        | Some(ps, body)
            when ps.Length = args'.Length
                 && List.forall isSimpleInlineArg args' ->
            let argFree =
                args'
                |> List.fold (fun acc arg -> Set.union acc (freeVars arg)) Set.empty
            if Set.isEmpty (Set.intersect argFree (boundVars body)) then
                (ps, args')
                ||> List.zip
                |> Map.ofList
                |> fun subst -> substitute subst body
            else
                HL.WasmCall(HL.Var name, args')
        | _ ->
            HL.WasmCall(HL.Var name, args')
    | HL.Lit _ | HL.Var _ | HL.Continue _ -> expr
    | HL.Let(names, value, body) -> HL.Let(names, go value, go body)
    | HL.Set(name, value) -> HL.Set(name, go value)
    | HL.LetRec(bindings, body) ->
        HL.LetRec(bindings |> List.map (fun (n, ps, rest, b) -> n, ps, rest, go b), go body)
    | HL.Lambda(ps, rest, body) -> HL.Lambda(ps, rest, go body)
    | HL.Seq(a, b) -> HL.Seq(go a, go b)
    | HL.IfJsBool(c, t, e)
    | HL.IfFSharpBool(c, t, e)
    | HL.IfRawBool(c, t, e)
    | HL.IfJsTruthy(c, t, e) -> rebuildIfLike expr (go c) (go t) (go e)
    | HL.Block body -> HL.Block(go body)
    | HL.Loop body ->
        let body' = go body
        HL.Loop(compactShortCircuitAndLoopBody body' |> Option.defaultValue body')
    | HL.Break(depth, values) -> HL.Break(depth, List.map go values)
    | HL.Return values -> HL.Return(List.map go values)
    | HL.Op(op, args) -> HL.Op(op, List.map go args)
    | HL.FSharpOp(op, args) -> HL.FSharpOp(op, List.map go args)
    | HL.FSharpFieldGet(op, receiver, slot) -> HL.FSharpFieldGet(op, go receiver, go slot)
    | HL.FSharpFieldSet(op, receiver, slot, value) -> HL.FSharpFieldSet(op, go receiver, go slot, go value)
    | HL.Load(w, ptr) -> HL.Load(w, go ptr)
    | HL.Store(w, ptr, value) -> HL.Store(w, go ptr, go value)
    | HL.JsOp(op, args) -> HL.JsOp(op, List.map go args)
    | HL.JsPropGet(obj, prop) -> HL.JsPropGet(go obj, prop)
    | HL.JsPropSet(obj, prop, value) -> HL.JsPropSet(go obj, prop, go value)
    | HL.JsPropGetDyn(obj, key) -> HL.JsPropGetDyn(go obj, go key)
    | HL.JsPropSetDyn(obj, key, value) -> HL.JsPropSetDyn(go obj, go key, go value)
    | HL.JsArrayGet(arr, idx) -> HL.JsArrayGet(go arr, go idx)
    | HL.JsArraySet(arr, idx, value) -> HL.JsArraySet(go arr, go idx, go value)
    | HL.JsNewArray elems -> HL.JsNewArray(List.map go elems)
    | HL.JsNewObject props -> HL.JsNewObject(props |> List.map (fun (k, v) -> k, go v))
    | HL.RuntimeCall(func, args) -> HL.RuntimeCall(go func, List.map go args)
    | HL.JsCall(func, args) -> HL.JsCall(go func, List.map go args)
    | HL.FSharpCall(func, args) -> HL.FSharpCall(go func, List.map go args)
    | HL.WasmCall(func, args) -> HL.WasmCall(go func, List.map go args)
    | HL.SemanticBuiltin(builtin, args) -> HL.SemanticBuiltin(builtin, List.map go args)
    | HL.Intrinsic(intr, args) -> HL.Intrinsic(intr, List.map go args)
    | HL.Throw(tag, payload) -> HL.Throw(tag, List.map go payload)
    | HL.Try(body, catches, catchAll) ->
        HL.Try(go body, catches |> List.map (fun (tag, names, handler) -> tag, names, go handler), Option.map go catchAll)
    | HL.ICGet(obj, propHash, icDataAddr) -> HL.ICGet(go obj, propHash, icDataAddr)

let private pruneUnreferencedLetRec bindings body =
    let names = bindings |> List.map (fun (name, _, _, _) -> name) |> Set.ofList
    let refsOfBinding (_, ps, rest, b) =
        let bound =
            Set.ofList (HL.Params.all ps)
            |> fun s -> rest |> Option.map (fun r -> Set.add r s) |> Option.defaultValue s
        Set.intersect names (Set.difference (freeVars b) bound)
    let refMap =
        bindings
        |> List.map (fun (name, ps, rest, b as binding) -> name, refsOfBinding binding)
        |> Map.ofList
    let rec close seen work =
        match work with
        | [] -> seen
        | name :: rest when Set.contains name seen -> close seen rest
        | name :: rest ->
            let next = Map.tryFind name refMap |> Option.defaultValue Set.empty |> Set.toList
            close (Set.add name seen) (next @ rest)
    let roots = Set.intersect names (freeVars body) |> Set.toList
    let live = close Set.empty roots
    bindings |> List.filter (fun (name, _, _, _) -> Set.contains name live)

let private lowerCaseLiteralTestsEnabled () =
    match Environment.GetEnvironmentVariable("JS_HL_LOWERCASE_LITERAL_TESTS") with
    | "1" | "true" | "TRUE" -> true
    | _ -> false

let rec private rewriteLowercaseLiteralTests (lowered: Ident.Ident) (source: HL.Expr) (expr: HL.Expr) : HL.Expr =
    let go = rewriteLowercaseLiteralTests lowered source
    let rewriteBuiltin builtin args =
        match HL.tryFSharpStringLiteralTestBuiltin builtin, args with
        | Some op, HL.Var value :: rest when value = lowered ->
            match HL.fsharpLowercaseStringLiteralTestBuiltinRef op with
            | Some replacement ->
                HL.SemanticBuiltin(replacement, source :: rest)
            | None ->
                HL.SemanticBuiltin(builtin, args)
        | _ ->
            HL.SemanticBuiltin(builtin, args)

    match expr with
    | HL.Lit _ | HL.Var _ | HL.Continue _ -> expr
    | HL.Let([alias], HL.Var value, body)
        when value = lowered
             && not (Set.contains alias (modifiedVars body)) ->
        let body' = rewriteLowercaseLiteralTests alias source body
        if Set.contains alias (freeVars body') then
            HL.Let([alias], HL.Var value, body')
        else
            body'
    | HL.Let(names, value, body) ->
        let value' = go value
        if List.contains lowered names then
            HL.Let(names, value', body)
        else
            HL.Let(names, value', go body)
    | HL.Set(name, value) -> HL.Set(name, go value)
    | HL.LetRec(bindings, body) ->
        let bindingNames = bindings |> List.map (fun (name, _, _, _) -> name)
        let rewriteBody = not (List.contains lowered bindingNames)
        let bindings' =
            bindings
            |> List.map (fun (name, ps, rest, body) ->
                let shadows =
                    name = lowered
                    || List.contains lowered (HL.Params.all ps)
                    || (rest |> Option.exists ((=) lowered))
                name, ps, rest, if shadows then body else go body)
        HL.LetRec(bindings', if rewriteBody then go body else body)
    | HL.Lambda(ps, rest, body) ->
        if List.contains lowered (HL.Params.all ps) || (rest |> Option.exists ((=) lowered)) then
            HL.Lambda(ps, rest, body)
        else
            HL.Lambda(ps, rest, go body)
    | HL.Seq(a, b) -> HL.Seq(go a, go b)
    | HL.IfJsBool(c, t, e)
    | HL.IfFSharpBool(c, t, e)
    | HL.IfRawBool(c, t, e)
    | HL.IfJsTruthy(c, t, e) -> rebuildIfLike expr (go c) (go t) (go e)
    | HL.Block body -> HL.Block(go body)
    | HL.Loop body -> HL.Loop(go body)
    | HL.Break(depth, values) -> HL.Break(depth, List.map go values)
    | HL.Return values -> HL.Return(List.map go values)
    | HL.Op(op, args) -> HL.Op(op, List.map go args)
    | HL.FSharpOp(op, args) -> HL.FSharpOp(op, List.map go args)
    | HL.FSharpFieldGet(op, receiver, slot) -> HL.FSharpFieldGet(op, go receiver, go slot)
    | HL.FSharpFieldSet(op, receiver, slot, value) -> HL.FSharpFieldSet(op, go receiver, go slot, go value)
    | HL.Load(w, ptr) -> HL.Load(w, go ptr)
    | HL.Store(w, ptr, value) -> HL.Store(w, go ptr, go value)
    | HL.JsOp(op, args) -> HL.JsOp(op, List.map go args)
    | HL.JsPropGet(obj, prop) -> HL.JsPropGet(go obj, prop)
    | HL.JsPropSet(obj, prop, value) -> HL.JsPropSet(go obj, prop, go value)
    | HL.JsPropGetDyn(obj, key) -> HL.JsPropGetDyn(go obj, go key)
    | HL.JsPropSetDyn(obj, key, value) -> HL.JsPropSetDyn(go obj, go key, go value)
    | HL.JsArrayGet(arr, idx) -> HL.JsArrayGet(go arr, go idx)
    | HL.JsArraySet(arr, idx, value) -> HL.JsArraySet(go arr, go idx, go value)
    | HL.JsNewArray elems -> HL.JsNewArray(List.map go elems)
    | HL.JsNewObject props -> HL.JsNewObject(props |> List.map (fun (k, v) -> k, go v))
    | HL.RuntimeCall(func, args) -> HL.RuntimeCall(go func, List.map go args)
    | HL.JsCall(func, args) -> HL.JsCall(go func, List.map go args)
    | HL.FSharpCall(func, args) -> HL.FSharpCall(go func, List.map go args)
    | HL.WasmCall(func, args) -> HL.WasmCall(go func, List.map go args)
    | HL.SemanticBuiltin(builtin, args) ->
        rewriteBuiltin builtin (args |> List.map go)
    | HL.Intrinsic(intrinsic, args) -> HL.Intrinsic(intrinsic, List.map go args)
    | HL.Throw(tag, payload) -> HL.Throw(tag, List.map go payload)
    | HL.Try(body, catches, catchAll) ->
        let catches' =
            catches
            |> List.map (fun (tag, names, handler) ->
                tag, names, if List.contains lowered names then handler else go handler)
        HL.Try(go body, catches', Option.map go catchAll)
    | HL.ICGet(obj, propHash, icDataAddr) -> HL.ICGet(go obj, propHash, icDataAddr)

let private traceTiming () =
    match Environment.GetEnvironmentVariable("JS_HL_OPT_TIMING") with
    | "1" | "true" | "TRUE" -> true
    | _ -> false

let private maxOptimizePasses () =
    match Int32.TryParse(Environment.GetEnvironmentVariable("JS_HL_OPT_MAX_PASSES")) with
    | true, n when n > 0 -> n
    | _ ->
        match Environment.GetEnvironmentVariable("JS_FSHARP_FAST_ITERATION") with
        | "1" | "true" | "TRUE" -> 1
        | _ -> 4

let rec private optimizeExprPass expr =
    let go = optimizeExprPass
    match expr with
    | HL.Lit _ | HL.Var _ | HL.Continue _ -> expr
    | HL.Let(names, value, body) ->
        let value' = go value
        let body' = go body
        let expr' =
            match names, value' with
            | [lowered], value' when
                (match tryBuiltinRefCall value' with
                 | Some(lowerBuiltin, [source]) ->
                     lowerBuiltin.Domain = FSharpSemantics
                     && BuiltinMetadata.tryFSharpStringCaseConversionBuiltinName lowerBuiltin.Name = Some BuiltinMetadata.StringToLower
                     && lowerCaseLiteralTestsEnabled()
                     && not (Set.contains lowered (modifiedVars body'))
                 | _ -> false) ->
                let lowerBuiltin, source =
                    match tryBuiltinRefCall value' with
                    | Some(builtin, [source]) -> builtin, source
                    | _ -> failwith "unreachable"
                let sourceForTests, wrapSource =
                    if isSimpleInlineArg source then
                        source, id
                    else
                        let sourceId = Ident.gen (Ident.name lowered + "_source")
                        HL.Var sourceId, fun result -> HL.Let([sourceId], source, result)
                let rewrittenBody = rewriteLowercaseLiteralTests lowered sourceForTests body'
                if rewrittenBody = body' then
                    HL.Let(names, value', body')
                else
                    let lowerLive = Set.contains lowered (freeVars rewrittenBody)
                    if lowerLive then
                        wrapSource (HL.Let(names, HL.SemanticBuiltin(lowerBuiltin, [sourceForTests]), rewrittenBody))
                    else
                        wrapSource rewrittenBody
            | _ ->
                HL.Let(names, value', body')
        match expr' with
        | HL.Let(names', value'', body'') ->
            let live = freeVars body''
            if List.forall (fun n -> not (Set.contains n live)) names' && isPure value'' then
                body''
            else
                expr'
        | _ ->
            expr'
    | HL.Set(name, value) -> HL.Set(name, go value)
    | HL.LetRec(bindings, body) ->
        let timing = traceTiming() && bindings.Length >= 100
        let timed label f =
            if timing then
                let sw = Diagnostics.Stopwatch.StartNew()
                let result = f()
                sw.Stop()
                eprintfn "[hl-opt-letrec-timing] bindings=%d phase=%s ms=%d" bindings.Length label sw.ElapsedMilliseconds
                result
            else
                f()
        let bindings', body' =
            timed "children" (fun () ->
                let bindings' =
                    bindings
                    |> List.map (fun (name, ps, rest, body) -> name, ps, rest, go body)
                let body' = go body
                bindings', body')
        let maxNodes = hlInlineMaxNodes()
        let candidates =
            timed "inline-candidates" (fun () ->
                bindings'
                |> List.choose (fun (name, ps, rest, body) ->
                    // Inlining binds parameters positionally (receiver first), which is
                    // how every HighLang call supplies its arguments.
                    let positional = HL.Params.all ps
                    if inlineCandidate maxNodes name positional rest body then Some(name, (positional, body))
                    else None)
                |> Map.ofList)
        let bindings'' =
            timed "inline-bindings" (fun () ->
                bindings'
                |> List.map (fun (name, ps, rest, body) -> name, ps, rest, inlineCalls candidates body))
        let body'' =
            timed "inline-body" (fun () -> inlineCalls candidates body')
        let pruned =
            timed "prune" (fun () -> pruneUnreferencedLetRec bindings'' body'')
        HL.LetRec(pruned, body'')
    | HL.Lambda(ps, rest, body) -> HL.Lambda(ps, rest, go body)
    | HL.Seq(a, b) ->
        let a' = go a
        let b' = go b
        if isNoop a' then b'
        elif isNoop b' && isPure a' then a'
        else HL.Seq(a', b')
    | HL.IfJsBool(cond, thn, els) ->
        match go cond with
        | HL.Lit(HL.LBool true) -> go thn
        | HL.Lit(HL.LBool false) -> go els
        | HL.Lit(HL.LInt n) ->
            match tryJsBoolOfInt n with
            | Some true -> go thn
            | Some false -> go els
            | None -> HL.IfJsBool(HL.Lit(HL.LInt n), go thn, go els)
        | cond' -> HL.IfJsBool(cond', go thn, go els)
    | HL.IfFSharpBool(cond, thn, els) ->
        match go cond with
        | HL.Lit(HL.LBool true) -> go thn
        | HL.Lit(HL.LBool false) -> go els
        | HL.Lit(HL.LInt n) ->
            match tryRawBoolOfInt n with
            | Some true -> go thn
            | Some false -> go els
            | None -> HL.IfFSharpBool(HL.Lit(HL.LInt n), go thn, go els)
        | cond' -> HL.IfFSharpBool(cond', go thn, go els)
    | HL.IfRawBool(cond, thn, els) ->
        match go cond with
        | HL.Lit(HL.LBool true) -> go thn
        | HL.Lit(HL.LBool false) -> go els
        | HL.Lit(HL.LInt n) ->
            match tryRawBoolOfInt n with
            | Some true -> go thn
            | Some false -> go els
            | None -> HL.IfRawBool(HL.Lit(HL.LInt n), go thn, go els)
        | cond' -> HL.IfRawBool(cond', go thn, go els)
    | HL.IfJsTruthy(cond, thn, els) ->
        match go cond with
        | HL.Lit(HL.LBool true) -> go thn
        | HL.Lit(HL.LBool false) -> go els
        | HL.Lit(HL.LInt n) ->
            match tryJsBoolOfInt n with
            | Some true -> go thn
            | Some false -> go els
            | None -> HL.IfJsTruthy(HL.Lit(HL.LInt n), go thn, go els)
        | cond' -> HL.IfJsTruthy(cond', go thn, go els)
    | HL.Block body -> HL.Block(go body)
    | HL.Loop body ->
        let body' = go body
        HL.Loop(compactShortCircuitAndLoopBody body' |> Option.defaultValue body')
    | HL.Break(depth, values) -> HL.Break(depth, List.map go values)
    | HL.Return values -> HL.Return(List.map go values)
    | HL.Op(op, args) ->
        let args' = List.map go args
        let litArgs =
            args'
            |> List.map (function HL.Lit(HL.LInt n) -> Some n | _ -> None)
        if List.forall Option.isSome litArgs then
            let nums = litArgs |> List.map Option.get
            match evalOp op nums with
            | Some n -> HL.Lit(HL.LInt n)
            | None -> HL.Op(op, args')
        else
            match op, args' with
            | IAdd W64, [x; HL.Lit(HL.LInt 0L)]
            | IAdd W64, [HL.Lit(HL.LInt 0L); x]
            | ISub W64, [x; HL.Lit(HL.LInt 0L)] -> x
            | IAdd W64, [x; HL.Op(ISub W64, [y; z])]
            | IAdd W64, [HL.Op(ISub W64, [y; z]); x] when x = z && isPure x -> y
            | ISub W64, [HL.Op(IAdd W64, [x; y]); z]
            | ISub W64, [HL.Op(IAdd W64, [y; x]); z] when x = z && isPure x -> y
            | IMul W64, [x; HL.Lit(HL.LInt 1L)]
            | IMul W64, [HL.Lit(HL.LInt 1L); x] -> x
            | _ -> HL.Op(op, args')
    | HL.FSharpOp(op, args) -> HL.FSharpOp(op, List.map go args)
    | HL.FSharpFieldGet(op, receiver, slot) -> HL.FSharpFieldGet(op, go receiver, go slot)
    | HL.FSharpFieldSet(op, receiver, slot, value) -> HL.FSharpFieldSet(op, go receiver, go slot, go value)
    | HL.Load(w, ptr) -> HL.Load(w, go ptr)
    | HL.Store(w, ptr, value) -> HL.Store(w, go ptr, go value)
    | HL.JsOp(op, args) -> HL.JsOp(op, List.map go args)
    | HL.JsPropGet(obj, prop) -> HL.JsPropGet(go obj, prop)
    | HL.JsPropSet(obj, prop, value) -> HL.JsPropSet(go obj, prop, go value)
    | HL.JsPropGetDyn(obj, key) -> HL.JsPropGetDyn(go obj, go key)
    | HL.JsPropSetDyn(obj, key, value) -> HL.JsPropSetDyn(go obj, go key, go value)
    | HL.JsArrayGet(arr, idx) -> HL.JsArrayGet(go arr, go idx)
    | HL.JsArraySet(arr, idx, value) -> HL.JsArraySet(go arr, go idx, go value)
    | HL.JsNewArray elems -> HL.JsNewArray(List.map go elems)
    | HL.JsNewObject props -> HL.JsNewObject(props |> List.map (fun (k, v) -> k, go v))
    | HL.RuntimeCall(func, args) -> HL.RuntimeCall(go func, List.map go args)
    | HL.JsCall(func, args) -> HL.JsCall(go func, List.map go args)
    | HL.FSharpCall(func, args) -> HL.FSharpCall(go func, List.map go args)
    | HL.WasmCall(func, args) -> HL.WasmCall(go func, List.map go args)
    | HL.SemanticBuiltin(builtin, args) -> HL.SemanticBuiltin(builtin, List.map go args)
    | HL.Intrinsic(intrinsic, args) -> HL.Intrinsic(intrinsic, List.map go args)
    | HL.Throw(tag, payload) -> HL.Throw(tag, List.map go payload)
    | HL.Try(body, catches, catchAll) ->
        HL.Try(go body, catches |> List.map (fun (tag, names, handler) -> tag, names, go handler), Option.map go catchAll)
    | HL.ICGet(obj, propHash, icDataAddr) -> HL.ICGet(go obj, propHash, icDataAddr)

// ============================================================================
// Evaluation order of operands
//
// F# evaluates the operands of an operator, the arguments of a call and the
// fields of a constructor left to right. The HighLang -> Core conversion keeps
// that order only among operands of the same kind: an operand that needs
// statements (a `let`, an assignment, a sequence, anything with control flow)
// has those statements emitted BEFORE the node, while an operand that is an
// expression (a call, a field load) is evaluated AT the node - so in
//
//     (int (r.U16()) <<< 8) ||| (let b = data.[p] in p <- p + 1; b)
//
// the right operand's read-and-advance ran before the left operand's call, and
// a big-endian reader assembled its bytes in the wrong order. The second shape
// is what inlining a small method into an operand position produces.
//
// This pass restores the order: wherever an operand needs statements, every
// operand to its left that is not a literal (or a variable nothing to its right
// assigns) is bound to a temporary first, in order.
// ============================================================================

let mutable private orderCounter = 0

let private orderTemp () =
    orderCounter <- orderCounter + 1
    Ident.src (sprintf "__ordered_operand_%d" orderCounter)

/// Does converting this operand emit statements ahead of the node it belongs to?
let private operandNeedsStatements (operand: HL.Expr) = not (HLToCore.isSimple operand)

/// Bind, in order, the operands that must be evaluated before a later operand's statements.
/// Returns the operands to use at the node and a wrapper for the node.
let private sequenceOperands (operands: HL.Expr list) : HL.Expr list * (HL.Expr -> HL.Expr) =
    match operands |> List.tryFindIndexBack operandNeedsStatements with
    | None
    | Some 0 -> operands, id
    | Some last ->
        let binds = ResizeArray<Ident.Ident * HL.Expr>()
        let operands' =
            operands
            |> List.mapi (fun index operand ->
                if index >= last then operand
                else
                    match operand with
                    | HL.Lit _ -> operand
                    | HL.Var v
                        when operands
                             |> List.skip (index + 1)
                             |> List.truncate (last - index)
                             |> List.forall (fun o -> not (Set.contains v (modifiedVars o))) ->
                        operand
                    | _ ->
                        let temp = orderTemp ()
                        binds.Add(temp, operand)
                        HL.Var temp)
        operands', (fun node -> Seq.foldBack (fun (temp, value) acc -> HL.Let([temp], value, acc)) binds node)

let rec private orderOperands (expr: HL.Expr) : HL.Expr =
    let go = orderOperands
    let node (operands: HL.Expr list) (rebuild: HL.Expr list -> HL.Expr) =
        let operands', wrap = sequenceOperands (List.map go operands)
        wrap (rebuild operands')
    match expr with
    | HL.Lit _ | HL.Var _ | HL.Continue _ -> expr
    | HL.Let(names, value, body) -> HL.Let(names, go value, go body)
    | HL.Set(name, value) -> HL.Set(name, go value)
    | HL.LetRec(bindings, body) ->
        HL.LetRec(bindings |> List.map (fun (name, ps, rest, fnBody) -> name, ps, rest, go fnBody), go body)
    | HL.Lambda(ps, rest, body) -> HL.Lambda(ps, rest, go body)
    | HL.Seq(a, b) -> HL.Seq(go a, go b)
    | HL.IfJsBool(cond, thn, els) -> HL.IfJsBool(go cond, go thn, go els)
    | HL.IfFSharpBool(cond, thn, els) -> HL.IfFSharpBool(go cond, go thn, go els)
    | HL.IfRawBool(cond, thn, els) -> HL.IfRawBool(go cond, go thn, go els)
    | HL.IfJsTruthy(cond, thn, els) -> HL.IfJsTruthy(go cond, go thn, go els)
    | HL.Block body -> HL.Block(go body)
    | HL.Loop body -> HL.Loop(go body)
    | HL.Break(depth, values) -> node values (fun values' -> HL.Break(depth, values'))
    | HL.Return values -> node values HL.Return
    | HL.Op(op, args) -> node args (fun args' -> HL.Op(op, args'))
    | HL.FSharpOp(op, args) -> node args (fun args' -> HL.FSharpOp(op, args'))
    | HL.JsOp(op, args) -> node args (fun args' -> HL.JsOp(op, args'))
    | HL.FSharpFieldGet(op, receiver, slot) ->
        node [ receiver; slot ] (function [ r; s ] -> HL.FSharpFieldGet(op, r, s) | _ -> expr)
    | HL.FSharpFieldSet(op, receiver, slot, value) ->
        node [ receiver; slot; value ] (function [ r; s; v ] -> HL.FSharpFieldSet(op, r, s, v) | _ -> expr)
    | HL.Load(w, ptr) -> HL.Load(w, go ptr)
    | HL.Store(w, ptr, value) -> node [ ptr; value ] (function [ p; v ] -> HL.Store(w, p, v) | _ -> expr)
    | HL.JsPropGet(obj, prop) -> HL.JsPropGet(go obj, prop)
    | HL.JsPropSet(obj, prop, value) -> node [ obj; value ] (function [ o; v ] -> HL.JsPropSet(o, prop, v) | _ -> expr)
    | HL.JsPropGetDyn(obj, key) -> node [ obj; key ] (function [ o; k ] -> HL.JsPropGetDyn(o, k) | _ -> expr)
    | HL.JsPropSetDyn(obj, key, value) ->
        node [ obj; key; value ] (function [ o; k; v ] -> HL.JsPropSetDyn(o, k, v) | _ -> expr)
    | HL.JsArrayGet(arr, idx) -> node [ arr; idx ] (function [ a; i ] -> HL.JsArrayGet(a, i) | _ -> expr)
    | HL.JsArraySet(arr, idx, value) ->
        node [ arr; idx; value ] (function [ a; i; v ] -> HL.JsArraySet(a, i, v) | _ -> expr)
    | HL.JsNewArray elems -> node elems HL.JsNewArray
    | HL.JsNewObject props ->
        node (props |> List.map snd) (fun values -> HL.JsNewObject(List.map2 (fun (key, _) value -> key, value) props values))
    | HL.RuntimeCall(func, args) -> node (func :: args) (function f :: rest -> HL.RuntimeCall(f, rest) | [] -> expr)
    | HL.JsCall(func, args) -> node (func :: args) (function f :: rest -> HL.JsCall(f, rest) | [] -> expr)
    | HL.FSharpCall(func, args) -> node (func :: args) (function f :: rest -> HL.FSharpCall(f, rest) | [] -> expr)
    | HL.WasmCall(func, args) -> node (func :: args) (function f :: rest -> HL.WasmCall(f, rest) | [] -> expr)
    | HL.SemanticBuiltin(builtin, args) -> node args (fun args' -> HL.SemanticBuiltin(builtin, args'))
    | HL.Intrinsic(intrinsic, args) -> node args (fun args' -> HL.Intrinsic(intrinsic, args'))
    | HL.Throw(tag, payload) -> node payload (fun payload' -> HL.Throw(tag, payload'))
    | HL.Try(body, catches, catchAll) ->
        HL.Try(go body, catches |> List.map (fun (tag, names, handler) -> tag, names, go handler), Option.map go catchAll)
    | HL.ICGet(obj, propHash, icDataAddr) -> HL.ICGet(go obj, propHash, icDataAddr)

let optimizeExpr expr =
    expr
    |> requireOptimizerSemantics "HighLangOptimize input"
    |> optimizeExprPass
    |> requireOptimizerSemantics "HighLangOptimize output"

let optimizeModule (m: HL.Module) : HL.Module =
    let timing = traceTiming()
    let maxPasses = maxOptimizePasses()
    let rec fixedPoint remaining current =
        if remaining <= 0 then
            current
        else
            let pass = maxPasses - remaining + 1
            let swOptimize = Diagnostics.Stopwatch.StartNew()
            let next = optimizeExpr current
            swOptimize.Stop()
            let swCompare = Diagnostics.Stopwatch.StartNew()
            let unchanged = next = current
            swCompare.Stop()
            if timing then
                eprintfn
                    "[hl-opt-timing] pass=%d optimizeMs=%d compareMs=%d changed=%b"
                    pass
                    swOptimize.ElapsedMilliseconds
                    swCompare.ElapsedMilliseconds
                    (not unchanged)
            if unchanged then next else fixedPoint (remaining - 1) next
    // Operand order is restored once, on the optimizer's final output: inlining is what moves a
    // statement-shaped body into an operand position.
    { Main = orderOperands (fixedPoint maxPasses m.Main) }
