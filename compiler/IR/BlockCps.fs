/// Tree-shaped block/join CPS.
///
/// This is an experimental midpoint between linear CPS and LowIR: joins stay
/// nested and compositional, but jump edges carry arguments directly. Ordinary
/// value duplication is represented as repeated reads, not `dup/drop` syntax.
module Js.IR.BlockCps

open Js.IR.Ident
open Js.IR.Linearity
open Js.IR.Types

type Value = LValue
type Prim = LPrim
type JoinKind = LambdaKind

type Expr =
    | LetVal of var: Ident * value: Value * body: Expr
    | LetPrim of var: Ident * prim: Prim * args: Value list * body: Expr
    | LetLoad of var: Ident * width: Width * ptr: Value * body: Expr
    | Store of width: Width * ptr: Value * value: Value * body: Expr
    | LetAllocBox of var: Ident * initial: Value * body: Expr
    | LetLoadBox of var: Ident * box: Value * body: Expr
    | StoreBox of box: Value * value: Value * body: Expr
    | LetMakeClosure of var: Ident * funcName: Ident * captures: Value list * body: Expr
    | LetEnvGet of var: Ident * env: Ident * slot: int * body: Expr
    | LetJsPropGet of var: Ident * obj: Value * prop: string * body: Expr
    | JsPropSet of obj: Value * prop: string * value: Value * body: Expr
    | LetJsPropGetDyn of var: Ident * obj: Value * key: Value * body: Expr
    | JsPropSetDyn of obj: Value * key: Value * value: Value * body: Expr
    | LetJsArrayGet of var: Ident * arr: Value * idx: Value * body: Expr
    | JsArraySet of arr: Value * idx: Value * value: Value * body: Expr
    | LetJsNewArray of var: Ident * elems: Value list * body: Expr
    | LetJsNewObject of var: Ident * props: (string * Value) list * body: Expr
    | LetFuncAddr of var: Ident * funcName: Ident * body: Expr
    | LetICGet of var: Ident * obj: Value * propHash: int64 * icDataAddr: int64 * body: Expr
    | LetAwait of var: Ident * promise: Value * asyncPromise: Ident * resumeCont: Ident * resumeBody: Expr
    | LetJoin of name: Ident * parameters: Ident list * kind: JoinKind * joinBody: Expr * body: Expr
    | Jump of target: Ident * args: Value list
    | IfJsBool of cond: Value * thn: Expr * els: Expr
    | IfRawBool of cond: Value * thn: Expr * els: Expr
    | IfRawPrim of prim: Prim * args: Value list * thn: Expr * els: Expr
    | Call of var: Ident * func: Ident * args: Value list * body: Expr
    | CallIndirect of var: Ident * addr: Value * args: Value list * body: Expr
    | ClosureCall of var: Ident * closure: Value * args: Value list * body: Expr
    | PushCatch of handler: Ident * body: Expr
    | PopCatch of body: Expr
    | Try of body: Expr * catches: (int * Ident list * Expr) list * catchAll: Expr option
    | Throw of tag: int * payload: Value list
    | Rethrow of depth: int
    | Halt of Value

type FunDef = {
    Name: Ident
    Params: Ident list
    HasThisParam: bool
    HasEnvParam: bool
    Body: Expr
}

type Program = {
    Functions: FunDef list
    Main: Expr
}

let private removeAliases binders aliases =
    (aliases, binders) ||> List.fold (fun acc binder -> Map.remove binder acc)

let rec private resolveValue (aliases: Map<Ident, Value>) value =
    match value with
    | LVar ident ->
        match Map.tryFind ident aliases with
        | Some replacement -> resolveValue aliases replacement
        | None -> value
    | LConst _ -> value

let private resolveValues aliases values =
    values |> List.map (resolveValue aliases)

let rec private linearExprUsesValue target expr =
    let valueUses value =
        match value with
        | LVar ident -> ident = target
        | LConst _ -> false
    let valueListUses values =
        values |> List.exists valueUses

    match expr with
    | LLetVal(_, value, body) ->
        valueUses value || linearExprUsesValue target body
    | LLetPrim(_, _, args, body) ->
        valueListUses args || linearExprUsesValue target body
    | LLetDup(_, _, source, body) ->
        valueUses source || linearExprUsesValue target body
    | LDrop(_, body) ->
        linearExprUsesValue target body
    | LLetLoad(_, _, ptr, body) ->
        valueUses ptr || linearExprUsesValue target body
    | LStore(_, ptr, value, body) ->
        valueUses ptr || valueUses value || linearExprUsesValue target body
    | LLetAllocBox(_, initial, body)
    | LLetLoadBox(_, initial, body) ->
        valueUses initial || linearExprUsesValue target body
    | LStoreBox(box, value, body) ->
        valueUses box || valueUses value || linearExprUsesValue target body
    | LLetMakeClosure(_, _, captures, body) ->
        valueListUses captures || linearExprUsesValue target body
    | LLetEnvGet(_, _, _, body)
    | LLetFuncAddr(_, _, body) ->
        linearExprUsesValue target body
    | LLetJsPropGet(_, obj, _, body)
    | LLetICGet(_, obj, _, _, body) ->
        valueUses obj || linearExprUsesValue target body
    | LJsPropSet(obj, _, value, body) ->
        valueUses obj || valueUses value || linearExprUsesValue target body
    | LLetJsPropGetDyn(_, obj, key, body)
    | LLetJsArrayGet(_, obj, key, body) ->
        valueUses obj || valueUses key || linearExprUsesValue target body
    | LJsPropSetDyn(obj, key, value, body)
    | LJsArraySet(obj, key, value, body) ->
        valueUses obj || valueUses key || valueUses value || linearExprUsesValue target body
    | LLetJsNewArray(_, elems, body) ->
        valueListUses elems || linearExprUsesValue target body
    | LLetJsNewObject(_, props, body) ->
        valueListUses (props |> List.map snd) || linearExprUsesValue target body
    | LLetAwait(_, promise, _, _, resumeBody) ->
        valueUses promise || linearExprUsesValue target resumeBody
    | LLetCont(_, parameters, _, contBody, body) ->
        (not (List.contains target parameters) && linearExprUsesValue target contBody)
        || linearExprUsesValue target body
    | LAppCont(_, args) ->
        valueListUses args
    | LIfJsBool(cond, thn, els)
    | LIfRawBool(cond, thn, els) ->
        valueUses cond || linearExprUsesValue target thn || linearExprUsesValue target els
    | LCall(_, _, args, body) ->
        valueListUses args || linearExprUsesValue target body
    | LCallIndirect(_, addr, args, body) ->
        valueUses addr || valueListUses args || linearExprUsesValue target body
    | LClosureCall(_, closure, args, body) ->
        valueUses closure || valueListUses args || linearExprUsesValue target body
    | LPushCatch(_, body)
    | LPopCatch body ->
        linearExprUsesValue target body
    | LTry(body, catches, catchAll) ->
        linearExprUsesValue target body
        || (catches |> List.exists (fun (_, parameters, handler) ->
            not (List.contains target parameters) && linearExprUsesValue target handler))
        || (catchAll |> Option.exists (linearExprUsesValue target))
    | LThrow(_, payload) ->
        valueListUses payload
    | LRethrow _ ->
        false
    | LHalt value ->
        valueUses value

let rec private convertExpr aliases expr =
    let cv = resolveValue aliases
    let cvs = resolveValues aliases
    let convertBody bound body =
        convertExpr (removeAliases bound aliases) body

    match expr with
    | LLetPrim(var, prim, args, LIfRawBool(LVar cond, thn, els))
        when cond = var
             && not (linearExprUsesValue var thn)
             && not (linearExprUsesValue var els) ->
        IfRawPrim(prim, cvs args, convertExpr aliases thn, convertExpr aliases els)
    | LLetVal(var, value, body) ->
        LetVal(var, cv value, convertBody [var] body)
    | LLetPrim(var, prim, args, body) ->
        LetPrim(var, prim, cvs args, convertBody [var] body)
    | LLetDup(var1, var2, source, body) ->
        let sourceValue = cv source
        let aliases' =
            aliases
            |> Map.add var1 sourceValue
            |> Map.add var2 sourceValue
        convertExpr aliases' body
    | LDrop(var, body) ->
        convertExpr (Map.remove var aliases) body
    | LLetLoad(var, width, ptr, body) ->
        LetLoad(var, width, cv ptr, convertBody [var] body)
    | LStore(width, ptr, value, body) ->
        Store(width, cv ptr, cv value, convertExpr aliases body)
    | LLetAllocBox(var, initial, body) ->
        LetAllocBox(var, cv initial, convertBody [var] body)
    | LLetLoadBox(var, box, body) ->
        LetLoadBox(var, cv box, convertBody [var] body)
    | LStoreBox(box, value, body) ->
        StoreBox(cv box, cv value, convertExpr aliases body)
    | LLetMakeClosure(var, funcName, captures, body) ->
        LetMakeClosure(var, funcName, cvs captures, convertBody [var] body)
    | LLetEnvGet(var, env, slot, body) ->
        LetEnvGet(var, env, slot, convertBody [var] body)
    | LLetJsPropGet(var, obj, prop, body) ->
        LetJsPropGet(var, cv obj, prop, convertBody [var] body)
    | LJsPropSet(obj, prop, value, body) ->
        JsPropSet(cv obj, prop, cv value, convertExpr aliases body)
    | LLetJsPropGetDyn(var, obj, key, body) ->
        LetJsPropGetDyn(var, cv obj, cv key, convertBody [var] body)
    | LJsPropSetDyn(obj, key, value, body) ->
        JsPropSetDyn(cv obj, cv key, cv value, convertExpr aliases body)
    | LLetJsArrayGet(var, arr, idx, body) ->
        LetJsArrayGet(var, cv arr, cv idx, convertBody [var] body)
    | LJsArraySet(arr, idx, value, body) ->
        JsArraySet(cv arr, cv idx, cv value, convertExpr aliases body)
    | LLetJsNewArray(var, elems, body) ->
        LetJsNewArray(var, cvs elems, convertBody [var] body)
    | LLetJsNewObject(var, props, body) ->
        LetJsNewObject(var, props |> List.map (fun (name, value) -> name, cv value), convertBody [var] body)
    | LLetFuncAddr(var, funcName, body) ->
        LetFuncAddr(var, funcName, convertBody [var] body)
    | LLetICGet(var, obj, propHash, icDataAddr, body) ->
        LetICGet(var, cv obj, propHash, icDataAddr, convertBody [var] body)
    | LLetAwait(var, promise, asyncPromise, resumeCont, resumeBody) ->
        LetAwait(var, cv promise, asyncPromise, resumeCont, convertBody [var] resumeBody)
    | LLetCont(name, parameters, kind, contBody, body) ->
        let contAliases = removeAliases parameters aliases
        LetJoin(name, parameters, kind, convertExpr contAliases contBody, convertExpr aliases body)
    | LAppCont(cont, args) ->
        Jump(cont, cvs args)
    | LIfJsBool(cond, thn, els) ->
        IfJsBool(cv cond, convertExpr aliases thn, convertExpr aliases els)
    | LIfRawBool(cond, thn, els) ->
        IfRawBool(cv cond, convertExpr aliases thn, convertExpr aliases els)
    | LCall(var, func, args, body) ->
        Call(var, func, cvs args, convertBody [var] body)
    | LCallIndirect(var, addr, args, body) ->
        CallIndirect(var, cv addr, cvs args, convertBody [var] body)
    | LClosureCall(var, closure, args, body) ->
        ClosureCall(var, cv closure, cvs args, convertBody [var] body)
    | LPushCatch(handler, body) ->
        PushCatch(handler, convertExpr aliases body)
    | LPopCatch body ->
        PopCatch(convertExpr aliases body)
    | LTry(body, catches, catchAll) ->
        Try(
            convertExpr aliases body,
            catches |> List.map (fun (tag, parameters, handler) ->
                tag, parameters, convertExpr (removeAliases parameters aliases) handler),
            catchAll |> Option.map (convertExpr aliases))
    | LThrow(tag, payload) ->
        Throw(tag, cvs payload)
    | LRethrow depth ->
        Rethrow depth
    | LHalt value ->
        Halt(cv value)

let ofLinearExpr expr =
    convertExpr Map.empty expr

let ofLinearFunction (func: LFunDef) =
    {
        Name = func.Name
        Params = func.Params
        HasThisParam = func.HasThisParam
        HasEnvParam = func.HasEnvParam
        Body = ofLinearExpr func.Body
    }

let ofLinearProgram (program: LProgram) =
    {
        Functions = program.Functions |> List.map ofLinearFunction
        Main = ofLinearExpr program.Main
    }

let private addUse ident counts =
    counts |> Map.change ident (function Some count -> Some(count + 1) | None -> Some 1)

let private addValueUse counts value =
    match value with
    | LVar ident -> addUse ident counts
    | LConst _ -> counts

let private addValueUses counts values =
    (counts, values) ||> List.fold addValueUse

let valueUseCounts expr =
    let rec go counts expr =
        match expr with
        | LetVal(_, value, body) ->
            go (addValueUse counts value) body
        | LetPrim(_, _, args, body) ->
            go (addValueUses counts args) body
        | LetLoad(_, _, ptr, body) ->
            go (addValueUse counts ptr) body
        | Store(_, ptr, value, body) ->
            go (addValueUse (addValueUse counts ptr) value) body
        | LetAllocBox(_, initial, body)
        | LetLoadBox(_, initial, body) ->
            go (addValueUse counts initial) body
        | StoreBox(box, value, body) ->
            go (addValueUse (addValueUse counts box) value) body
        | LetMakeClosure(_, _, captures, body) ->
            go (addValueUses counts captures) body
        | LetEnvGet(_, _, _, body)
        | LetFuncAddr(_, _, body) ->
            go counts body
        | LetJsPropGet(_, obj, _, body)
        | LetICGet(_, obj, _, _, body) ->
            go (addValueUse counts obj) body
        | JsPropSet(obj, _, value, body) ->
            go (addValueUse (addValueUse counts obj) value) body
        | LetJsPropGetDyn(_, obj, key, body)
        | LetJsArrayGet(_, obj, key, body) ->
            go (addValueUse (addValueUse counts obj) key) body
        | JsPropSetDyn(obj, key, value, body)
        | JsArraySet(obj, key, value, body) ->
            go (addValueUse (addValueUse (addValueUse counts obj) key) value) body
        | LetJsNewArray(_, elems, body) ->
            go (addValueUses counts elems) body
        | LetJsNewObject(_, props, body) ->
            go (addValueUses counts (props |> List.map snd)) body
        | LetAwait(_, promise, _, _, resumeBody) ->
            go (addValueUse counts promise) resumeBody
        | LetJoin(_, _, _, joinBody, body) ->
            go (go counts joinBody) body
        | Jump(_, args) ->
            addValueUses counts args
        | IfJsBool(cond, thn, els)
        | IfRawBool(cond, thn, els) ->
            let counts = addValueUse counts cond
            go (go counts thn) els
        | IfRawPrim(_, args, thn, els) ->
            let counts = addValueUses counts args
            go (go counts thn) els
        | Call(_, _, args, body) ->
            go (addValueUses counts args) body
        | CallIndirect(_, addr, args, body) ->
            go (addValueUses (addValueUse counts addr) args) body
        | ClosureCall(_, closure, args, body) ->
            go (addValueUses (addValueUse counts closure) args) body
        | PushCatch(_, body)
        | PopCatch body ->
            go counts body
        | Try(body, catches, catchAll) ->
            let counts = go counts body
            let counts = (counts, catches) ||> List.fold (fun acc (_, _, handler) -> go acc handler)
            match catchAll with
            | Some handler -> go counts handler
            | None -> counts
        | Throw(_, payload) ->
            addValueUses counts payload
        | Rethrow _ ->
            counts
        | Halt value ->
            addValueUse counts value

    go Map.empty expr

let countJoins target expr =
    let rec go expr =
        match expr with
        | LetJoin(name, _, _, joinBody, body) ->
            (if name = target then 1 else 0) + go joinBody + go body
        | LetVal(_, _, body)
        | LetPrim(_, _, _, body)
        | LetLoad(_, _, _, body)
        | Store(_, _, _, body)
        | LetAllocBox(_, _, body)
        | LetLoadBox(_, _, body)
        | StoreBox(_, _, body)
        | LetMakeClosure(_, _, _, body)
        | LetEnvGet(_, _, _, body)
        | LetJsPropGet(_, _, _, body)
        | JsPropSet(_, _, _, body)
        | LetJsPropGetDyn(_, _, _, body)
        | JsPropSetDyn(_, _, _, body)
        | LetJsArrayGet(_, _, _, body)
        | JsArraySet(_, _, _, body)
        | LetJsNewArray(_, _, body)
        | LetJsNewObject(_, _, body)
        | LetFuncAddr(_, _, body)
        | LetICGet(_, _, _, _, body)
        | LetAwait(_, _, _, _, body)
        | Call(_, _, _, body)
        | CallIndirect(_, _, _, body)
        | ClosureCall(_, _, _, body)
        | PushCatch(_, body)
        | PopCatch body ->
            go body
        | IfJsBool(_, thn, els)
        | IfRawBool(_, thn, els)
        | IfRawPrim(_, _, thn, els) ->
            go thn + go els
        | Try(body, catches, catchAll) ->
            go body
            + (catches |> List.sumBy (fun (_, _, handler) -> go handler))
            + (catchAll |> Option.map go |> Option.defaultValue 0)
        | Jump _
        | Throw _
        | Rethrow _
        | Halt _ ->
            0

    go expr

let countJumps target expr =
    let rec go expr =
        match expr with
        | Jump(name, _) ->
            if name = target then 1 else 0
        | LetJoin(_, _, _, joinBody, body) ->
            go joinBody + go body
        | LetVal(_, _, body)
        | LetPrim(_, _, _, body)
        | LetLoad(_, _, _, body)
        | Store(_, _, _, body)
        | LetAllocBox(_, _, body)
        | LetLoadBox(_, _, body)
        | StoreBox(_, _, body)
        | LetMakeClosure(_, _, _, body)
        | LetEnvGet(_, _, _, body)
        | LetJsPropGet(_, _, _, body)
        | JsPropSet(_, _, _, body)
        | LetJsPropGetDyn(_, _, _, body)
        | JsPropSetDyn(_, _, _, body)
        | LetJsArrayGet(_, _, _, body)
        | JsArraySet(_, _, _, body)
        | LetJsNewArray(_, _, body)
        | LetJsNewObject(_, _, body)
        | LetFuncAddr(_, _, body)
        | LetICGet(_, _, _, _, body)
        | LetAwait(_, _, _, _, body)
        | Call(_, _, _, body)
        | CallIndirect(_, _, _, body)
        | ClosureCall(_, _, _, body)
        | PushCatch(_, body)
        | PopCatch body ->
            go body
        | IfJsBool(_, thn, els)
        | IfRawBool(_, thn, els)
        | IfRawPrim(_, _, thn, els) ->
            go thn + go els
        | Try(body, catches, catchAll) ->
            go body
            + (catches |> List.sumBy (fun (_, _, handler) -> go handler))
            + (catchAll |> Option.map go |> Option.defaultValue 0)
        | Throw _
        | Rethrow _
        | Halt _ ->
            0

    go expr
