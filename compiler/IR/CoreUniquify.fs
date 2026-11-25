/// Core binder uniquification safety net.
/// Re-freshens any source-level binders that still reach Core after HL lowering.
module Js.IR.CoreUniquify

open Js.IR.Ident

module C = Js.IR.Core

let private legacyBuiltinError pass name =
    failwithf "%s requires explicit ESemanticBuiltin nodes; found legacy builtin '%s'" pass name

// Only the innermost binding is visible. Restore shadowed bindings at scope
// exit rather than building a persistent search tree at each declaration.
type private Env() =
    let visible = System.Collections.Generic.Dictionary<Ident, Ident>()
    let undo = ResizeArray<struct (Ident * Ident voption)>()
    member _.Mark = undo.Count
    member _.Lookup(v: Ident) =
        match visible.TryGetValue v with true, u -> u | _ -> v
    member _.Bind(v: Ident, fresh: Ident) =
        let previous = match visible.TryGetValue v with true, u -> ValueSome u | _ -> ValueNone
        undo.Add(struct (v, previous))
        visible.[v] <- fresh
    member _.Restore(mark: int) =
        for i = undo.Count - 1 downto mark do
            let struct (v, previous) = undo.[i]
            match previous with
            | ValueSome u -> visible.[v] <- u
            | ValueNone -> visible.Remove v |> ignore
        undo.RemoveRange(mark, undo.Count - mark)

type private FreshGen(startNs: int) =
    let mutable nextNs = startNs
    member _.FreshSourceLike(v: Ident) : Ident =
        let fresh = Ident.renamed v (Ident.name v) nextNs
        nextNs <- nextNs + 1
        fresh

let private lookup (env: Env) v = env.Lookup v

let private bindFresh (gen: FreshGen) (env: Env) (v: Ident) =
    let fresh = if Ident.isSource v then gen.FreshSourceLike v else v
    env.Bind(v, fresh)
    fresh

/// Ordered Core traversal primitives also used by closure conversion and extraction.
module internal Walk =
    open System.Collections.Generic

    /// The very same identifier: name (by reference), namespace and stated kind.
    /// A pass that finds every part of a node identical returns the node itself.
    let identical (a: Ident) (b: Ident) =
        obj.ReferenceEquals(a.Name, b.Name) && a.Ns = b.Ns &&
        (match a.Kind, b.Kind with
         | ValueNone, ValueNone -> true
         | ValueSome x, ValueSome y -> x = y
         | _ -> false)

    let rec sameElements (a: 'T list) (b: 'T list) =
        match a, b with
        | [], [] -> true
        | x :: xs, y :: ys -> obj.ReferenceEquals(x, y) && sameElements xs ys
        | _ -> false

    /// `f` over the list, or the list itself when every element maps to itself.
    let mapShared (f: 'T -> 'T) (xs: 'T list) =
        let ys = List.map f xs
        if sameElements xs ys then xs else ys

    let operands = function
        | C.EPrim(_, xs) | C.EJsPrim(_, xs) | C.EJsNewArray xs | C.EMakeClosure(_, xs)
        | C.EBuiltin(_, xs) | C.ESemanticBuiltin(_, xs) | C.EIntrinsic(_, xs) -> xs
        | C.ECall(f, xs) | C.ERuntimeCall(f, xs) | C.EJsCall(f, xs) | C.EJsClosureCall(f, xs)
        | C.EInternalClosureCall(f, xs, _) | C.EPlainClosureCall(f, xs, _) -> f :: xs
        | C.ELoad(_, _, x) | C.EAllocBox x | C.ELoadBox x | C.EJsPropGet(x, _) | C.EICGet(x, _, _) -> [x]
        | C.EJsPropGetDyn(x, y) -> [x; y]
        | C.ELit _ | C.EFloat _ | C.EString _ | C.EBool _ | C.ENull | C.EUndefined | C.EVar _ | C.EFuncAddr _ | C.EEnvGet _ -> []

    let pushList (work: Stack<'a>) xs =
        match xs with
        | [] -> ()
        | [x] -> work.Push x
        | [x;y] -> work.Push y; work.Push x
        | _ -> for x in List.rev xs do work.Push x

    let existsExpr children predicate root =
        if predicate root then true else
        match children root with
        | [] -> false
        | xs ->
            let work = Stack<C.Expr>()
            pushList work xs
            let mutable found = false
            while not found && work.Count > 0 do
                let e = work.Pop()
                found <- predicate e
                if not found then pushList work (children e)
            found

    // 'finish' consumes each visited child's result once, in operand order.
    // Only a nested expression needs a work stack; atom and flat-op fast paths
    // are important for the naming, closure and extraction passes.
    let mapExpr children (finish: (C.Expr -> 'a) -> C.Expr -> 'a) root =
        let noChild _ = invalidOp "Unexpected Core expression operand"
        let leaf e = finish noChild e
        match children root with
        | [] -> leaf root
        | xs when List.forall (children >> List.isEmpty) xs -> finish leaf root
        | xs ->
            let work = Stack<struct (C.Expr * int)>()
            let values = ResizeArray<'a>()
            let descend e args =
                work.Push(struct (e, values.Count))
                for x in List.rev args do work.Push(struct (x, -1))
            descend root xs
            while work.Count > 0 do
                let struct (e, start) = work.Pop()
                if start < 0 then
                    match children e with
                    | [] -> values.Add(leaf e)
                    | args -> descend e args
                else
                    let mutable i = start
                    let take _ =
                        let value = values.[i]
                        i <- i + 1
                        value
                    let rebuilt = finish take e
                    values.RemoveRange(start, values.Count - start)
                    values.Add rebuilt
            values.[0]

    let pushTerms (push: C.Term -> unit) full = function
        | C.TSeq(_, t) | C.TBlock t | C.TLoop t -> push t
        | C.TSeqTerm(a,b) | C.TTry(a,_,b) | C.TIfRawBool(_,a,b) | C.TIfTaggedBool(_,a,b) -> push b; push a
        | C.TLetRec(fs,b) ->
            push b
            if full then for f in List.rev fs do push f.Body
        | C.TBreak _ | C.TContinue _ | C.TThrow _ | C.TReturn _ | C.THalt _ -> ()

    let existsTerm full predicate root =
        let work = Stack<C.Term>()
        work.Push root
        let mutable found = false
        while not found && work.Count > 0 do
            let t = work.Pop()
            found <- predicate t
            if not found then pushTerms work.Push full t
        found

    let iterTerm full visit root =
        existsTerm full (fun t -> visit t; false) root |> ignore

    type private NameStep =
        | Visit of C.Term
        | Finish of C.Term
        | Restore of int
        | Handler of C.Var * C.Var * C.Term
        | Function of C.FunDef * C.Var
        | EndFunction of original: C.FunDef * C.FunDef * int
        | EndGroup of int * int * C.Term
        | EndSequence of int

    // The same reconstruction also serves the context-free local renamers. A
    // skipped subtree keeps its identity (and hence its cached analyses), and so
    // does a node whose every part comes back identical.
    let mapTerm flattenSequence skip expr stmt mark restore reserve reserveCatch bind (root: C.Term) =
        let work = Stack<NameStep>()
        let values = Stack<C.Term>()
        let functions = Stack<C.FunDef>()
        let visit t = work.Push(Visit t)
        let binary node a b = work.Push(Finish node); visit b; visit a
        visit root
        while work.Count > 0 do
            match work.Pop() with
            | Restore n -> restore n
            | Handler(v, fresh, t) ->
                work.Push(Restore(mark()))
                bind v fresh
                visit t
            | Function(f, fresh) ->
                let scope = mark()
                let declare p = let p' = reserve p in bind p p'; p'
                let ps = List.map declare f.Params
                let rest = Option.map declare f.Rest
                work.Push(EndFunction(f, { f with Name = fresh; Params = ps; Rest = rest }, scope))
                visit f.Body
            | EndFunction(original, f, n) ->
                restore n
                let body = values.Pop()
                let same =
                    obj.ReferenceEquals(body, original.Body) && identical f.Name original.Name &&
                    List.forall2 identical f.Params original.Params &&
                    (match f.Rest, original.Rest with
                     | None, None -> true
                     | Some a, Some b -> identical a b
                     | _ -> false)
                functions.Push(if same then original else { f with Body = body })
            | EndGroup(n, count, original) ->
                restore n
                let mutable fs = []
                for _ = 1 to count do fs <- functions.Pop() :: fs
                let body = values.Pop()
                match original with
                | C.TLetRec(originalFs, originalBody) when obj.ReferenceEquals(body, originalBody) && sameElements fs originalFs ->
                    values.Push original
                | _ -> values.Push(C.TLetRec(fs, body))
            | EndSequence count ->
                let mutable tail = values.Pop()
                for _ = 2 to count do tail <- C.TSeqTerm(values.Pop(), tail)
                values.Push tail
            | Visit t when skip t -> values.Push t
            | Visit t ->
                match t with
                | C.TSeq(ss,b) ->
                    work.Push(Restore(mark()))
                    let ss' = mapShared stmt ss
                    work.Push(Finish(if obj.ReferenceEquals(ss', ss) then t else C.TSeq(ss',b)))
                    visit b
                | C.TSeqTerm _ when flattenSequence ->
                    let parts = ResizeArray<C.Term>()
                    let pending = Stack<C.Term>()
                    pending.Push t
                    while pending.Count > 0 do
                        match pending.Pop() with
                        | C.TSeqTerm(a,b) -> pending.Push b; pending.Push a
                        | part -> parts.Add part
                    work.Push(EndSequence parts.Count)
                    for i = parts.Count - 1 downto 0 do visit parts.[i]
                | C.TSeqTerm(a,b) -> binary t a b
                | C.TIfTaggedBool(c,a,b) ->
                    let c' = expr c
                    binary (if obj.ReferenceEquals(c', c) then t else C.TIfTaggedBool(c',a,b)) a b
                | C.TIfRawBool(c,a,b) ->
                    let c' = expr c
                    binary (if obj.ReferenceEquals(c', c) then t else C.TIfRawBool(c',a,b)) a b
                | C.TBlock b | C.TLoop b -> work.Push(Finish t); visit b
                | C.TTry(a,v,b) ->
                    let fresh = reserveCatch v
                    work.Push(Finish(if identical fresh v then t else C.TTry(a,fresh,b)))
                    work.Push(Handler(v,fresh,b))
                    visit a
                | C.TLetRec(fs,b) ->
                    work.Push(EndGroup(mark(), fs.Length, t))
                    visit b
                    let mutable reversed = []
                    for f in fs do
                        let fresh = reserve f.Name
                        bind f.Name fresh
                        reversed <- Function(f, fresh) :: reversed
                    for step in reversed do work.Push step
                | C.TBreak(n,xs) ->
                    let xs' = mapShared expr xs
                    values.Push(if obj.ReferenceEquals(xs', xs) then t else C.TBreak(n,xs'))
                | C.TContinue(n,xs) ->
                    let xs' = mapShared expr xs
                    values.Push(if obj.ReferenceEquals(xs', xs) then t else C.TContinue(n,xs'))
                | C.TThrow(n,xs) ->
                    let xs' = mapShared expr xs
                    values.Push(if obj.ReferenceEquals(xs', xs) then t else C.TThrow(n,xs'))
                | C.TReturn xs ->
                    let xs' = mapShared expr xs
                    values.Push(if obj.ReferenceEquals(xs', xs) then t else C.TReturn xs')
                | C.THalt e ->
                    let e' = expr e
                    values.Push(if obj.ReferenceEquals(e', e) then t else C.THalt e')
            | Finish t ->
                // A frame's own children are the input's: when the results are
                // those, the frame node already is the result.
                let last = values.Pop()
                let inline same (a: C.Term) (b: C.Term) = obj.ReferenceEquals(a, b)
                match t with
                | C.TSeq(ss,b) -> values.Push(if same last b then t else C.TSeq(ss,last))
                | C.TBlock b -> values.Push(if same last b then t else C.TBlock last)
                | C.TLoop b -> values.Push(if same last b then t else C.TLoop last)
                | C.TSeqTerm(a,b) ->
                    let first = values.Pop()
                    values.Push(if same first a && same last b then t else C.TSeqTerm(first,last))
                | C.TIfTaggedBool(c,a,b) ->
                    let first = values.Pop()
                    values.Push(if same first a && same last b then t else C.TIfTaggedBool(c,first,last))
                | C.TIfRawBool(c,a,b) ->
                    let first = values.Pop()
                    values.Push(if same first a && same last b then t else C.TIfRawBool(c,first,last))
                | C.TTry(a,v,b) ->
                    let first = values.Pop()
                    values.Push(if same first a && same last b then t else C.TTry(first,v,last))
                | _ -> invalidOp "Unexpected Core finish frame"
        values.Pop()

    let mapFlatTerm flattenSequence skip expr stmt catchName root =
        mapTerm flattenSequence skip expr stmt (fun () -> 0) ignore id catchName (fun _ _ -> ()) root

let private maxNsExpr root =
    match root with
    | C.EVar v | C.EFuncAddr v -> Ident.ns v
    | C.ELit _ | C.EFloat _ | C.EString _ | C.EBool _ | C.ENull | C.EUndefined | C.EEnvGet _ -> 0
    | _ ->
        let mutable maximum = 0
        let work = System.Collections.Generic.Stack<C.Expr>()
        work.Push root
        while work.Count > 0 do
            match work.Pop() with
            | C.EVar v | C.EFuncAddr v -> maximum <- max maximum (Ident.ns v)
            | C.EPrim(_, xs) | C.EJsPrim(_, xs) | C.EJsNewArray xs
            | C.EBuiltin(_, xs) | C.ESemanticBuiltin(_, xs) | C.EIntrinsic(_, xs)
            | C.EMakeClosure(_, xs)
            | C.ECall(_, xs) | C.ERuntimeCall(_, xs) | C.EJsCall(_, xs) | C.EJsClosureCall(_, xs)
            | C.EInternalClosureCall(_, xs, _) | C.EPlainClosureCall(_, xs, _) ->
                // The original namespace scan reads arguments, not call targets.
                for x in xs do work.Push x
            | C.ELoad(_, _, x) | C.EAllocBox x | C.ELoadBox x
            | C.EJsPropGet(x, _) | C.EICGet(x, _, _) -> work.Push x
            | C.EJsPropGetDyn(x, y) -> work.Push x; work.Push y
            | C.ELit _ | C.EFloat _ | C.EString _ | C.EBool _ | C.ENull | C.EUndefined | C.EEnvGet _ -> ()
        maximum

let private maxNsStmt (s: C.Stmt) : int =
    match s with
    | C.SLet(v, e) | C.SSet(v, e) -> max (Ident.ns v) (maxNsExpr e)
    | C.SDo e -> maxNsExpr e
    | C.SStore(_, a, b) | C.SJsPropSet(a, _, b) | C.SStoreBox(a, b) ->
        max (maxNsExpr a) (maxNsExpr b)
    | C.SJsPropSetDyn(a, b, c) ->
        max (maxNsExpr a) (max (maxNsExpr b) (maxNsExpr c))

let private maxNsTerm t =
    let mutable maximum = 0
    let note n = maximum <- max maximum n
    Walk.iterTerm true (function
        | C.TSeq(ss,_) -> for s in ss do note (maxNsStmt s)
        | C.TIfRawBool(c,_,_) | C.TIfTaggedBool(c,_,_) | C.THalt c -> note (maxNsExpr c)
        | C.TTry(_,v,_) -> note (Ident.ns v)
        | C.TLetRec(fs,_) ->
            for f in fs do
                note (Ident.ns f.Name)
                for p in f.Params do note (Ident.ns p)
                Option.iter (Ident.ns >> note) f.Rest
        | C.TBreak(_,xs) | C.TContinue(_,xs) | C.TReturn xs | C.TThrow(_,xs) -> for e in xs do note (maxNsExpr e)
        | _ -> ()) t
    maximum

// Each rewrite returns its input when nothing in it changes: a module whose
// binders need no fresh names comes back shared, not copied.
let private rewriteExpr (env: Env) e =
    let inline name v rebuild =
        let u = lookup env v
        if Walk.identical u v then e else rebuild u
    match e with
    | C.ELit _ | C.EFloat _ | C.EString _ | C.EBool _ | C.ENull | C.EUndefined | C.EEnvGet _ -> e
    | C.EVar v -> name v C.EVar
    | C.EFuncAddr f -> name f C.EFuncAddr
    | _ ->
        let children = function C.EBuiltin _ -> [] | node -> Walk.operands node
        let rebuild re e =
            let inline one x rebuild =
                let x' = re x
                if obj.ReferenceEquals(x', x) then e else rebuild x'
            let inline many xs rebuild =
                let xs' = List.map re xs
                if Walk.sameElements xs' xs then e else rebuild xs'
            let inline call f args rebuild =
                let f' = re f
                let args' = List.map re args
                if obj.ReferenceEquals(f', f) && Walk.sameElements args' args then e else rebuild f' args'
            match e with
            | C.ELit _ | C.EFloat _ | C.EString _ | C.EBool _ | C.ENull | C.EUndefined -> e
            | C.EVar v ->
                let u = lookup env v
                if Walk.identical u v then e else C.EVar u
            | C.EPrim(op, args) -> many args (fun a -> C.EPrim(op, a))
            | C.EJsPrim(op, args) -> many args (fun a -> C.EJsPrim(op, a))
            | C.ELoad(w, k, ptr) -> one ptr (fun p -> C.ELoad(w, k, p))
            | C.EJsPropGet(target, prop) -> one target (fun o -> C.EJsPropGet(o, prop))
            | C.EJsPropGetDyn(target, key) ->
                let target' = re target
                let key' = re key
                if obj.ReferenceEquals(target', target) && obj.ReferenceEquals(key', key) then e else C.EJsPropGetDyn(target', key')
            | C.EJsNewArray elems -> many elems C.EJsNewArray
            | C.EFuncAddr f ->
                let u = lookup env f
                if Walk.identical u f then e else C.EFuncAddr u
            | C.EICGet(target, h, ic) -> one target (fun o -> C.EICGet(o, h, ic))
            | C.ECall(f, args) -> call f args (fun f a -> C.ECall(f, a))
            | C.ERuntimeCall(f, args) -> call f args (fun f a -> C.ERuntimeCall(f, a))
            | C.EJsCall(f, args) -> call f args (fun f a -> C.EJsCall(f, a))
            | C.EJsClosureCall(f, args) -> call f args (fun f a -> C.EJsClosureCall(f, a))
            | C.EInternalClosureCall(f, args, result) -> call f args (fun f a -> C.EInternalClosureCall(f, a, result))
            | C.EPlainClosureCall(f, args, result) -> call f args (fun f a -> C.EPlainClosureCall(f, a, result))
            | C.EBuiltin(name, _) -> legacyBuiltinError "CoreUniquify" name
            | C.ESemanticBuiltin(builtin, args) -> many args (fun a -> C.ESemanticBuiltin(builtin, a))
            | C.EIntrinsic(intr, args) -> many args (fun a -> C.EIntrinsic(intr, a))
            | C.EMakeClosure(f, caps) ->
                let f' = lookup env f
                let caps' = List.map re caps
                if Walk.identical f' f && Walk.sameElements caps' caps then e else C.EMakeClosure(f', caps')
            | C.EEnvGet _ -> e
            | C.EAllocBox init -> one init C.EAllocBox
            | C.ELoadBox box -> one box C.ELoadBox
        Walk.mapExpr children rebuild e

let private rewriteStmt (gen: FreshGen) (env: Env) (s: C.Stmt) : C.Stmt =
    let inline same (a: C.Expr) (b: C.Expr) = obj.ReferenceEquals(a, b)
    match s with
    | C.SLet(v, e) ->
        let e' = rewriteExpr env e
        let v' = bindFresh gen env v
        if Walk.identical v' v && same e' e then s else C.SLet(v', e')
    | C.SSet(v, e) ->
        let v' = lookup env v
        let e' = rewriteExpr env e
        if Walk.identical v' v && same e' e then s else C.SSet(v', e')
    | C.SDo e ->
        let e' = rewriteExpr env e
        if same e' e then s else C.SDo e'
    | C.SStore(w, a, b) ->
        let a' = rewriteExpr env a
        let b' = rewriteExpr env b
        if same a' a && same b' b then s else C.SStore(w, a', b')
    | C.SJsPropSet(a, p, b) ->
        let a' = rewriteExpr env a
        let b' = rewriteExpr env b
        if same a' a && same b' b then s else C.SJsPropSet(a', p, b')
    | C.SJsPropSetDyn(a, b, c) ->
        let a' = rewriteExpr env a
        let b' = rewriteExpr env b
        let c' = rewriteExpr env c
        if same a' a && same b' b && same c' c then s else C.SJsPropSetDyn(a', b', c')
    | C.SStoreBox(a, b) ->
        let a' = rewriteExpr env a
        let b' = rewriteExpr env b
        if same a' a && same b' b then s else C.SStoreBox(a', b')

let private rewriteTerm (gen: FreshGen) (env: Env) t =
    let reserve v = if Ident.isSource v then gen.FreshSourceLike v else v
    Walk.mapTerm false (fun _ -> false) (rewriteExpr env) (rewriteStmt gen env)
        (fun () -> env.Mark) env.Restore reserve reserve (fun v fresh -> env.Bind(v,fresh)) t

let convert (m: C.Module) : C.Module =
    let gen = FreshGen(maxNsTerm m.Main + 1)
    { C.Module.Main = rewriteTerm gen (Env()) m.Main }
