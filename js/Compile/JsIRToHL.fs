module Js.Compile.JsIRToHL

open Js.Compile.JsIR
open Js.IR.Ident
module HL = Js.IR.HighLang
module FrameState = Js.IR.FrameState

exception UnsupportedJsIrToHl of string

let private unsupported fmt =
    Printf.ksprintf (UnsupportedJsIrToHl >> raise) fmt

type private LabelTarget = {
    BreakDepth: int
    ContinueDepth: int option
}

type private LowerCtx = {
    MutableLocals: Set<string>
    ScopeNames: Set<string>
    AsyncPromise: Ident option
    AsyncResolve: Ident option
    AsyncReject: Ident option
    Labels: Map<string, LabelTarget>
    FunctionNames: System.Collections.Generic.Dictionary<FuncDef, string>
}

let private emptyCtx = {
    MutableLocals = Set.empty
    ScopeNames = Set.empty
    AsyncPromise = None
    AsyncResolve = None
    AsyncReject = None
    Labels = Map.empty
    FunctionNames = System.Collections.Generic.Dictionary<FuncDef, string>(HashIdentity.Reference)
}

let private id name = src name
let private isLexical (ctx: LowerCtx) name = Set.contains name ctx.ScopeNames
let private globalRead name = HL.JsPropGet(HL.Builtin("load_global_this", []), name)

let private enterBreakable (ctx: LowerCtx) =
    let shift target = {
        BreakDepth = target.BreakDepth + 1
        ContinueDepth = target.ContinueDepth |> Option.map ((+) 1)
    }
    { ctx with Labels = ctx.Labels |> Map.map (fun _ target -> shift target) }

let private bindLabel name target (ctx: LowerCtx) =
    { ctx with Labels = Map.add name target ctx.Labels }

let mutable private asyncCapabilityCounter = 0

let resetProcessLocalStateForTesting () =
    asyncCapabilityCounter <- 0

let private freshAsyncCapabilityIdent prefix =
    let n = System.Threading.Interlocked.Increment(&asyncCapabilityCounter)
    gen (sprintf "%s_%d" prefix n)

let private lowerLiteral = function
    | LUndefined -> HL.Lit HL.LUndefined
    | LNull -> HL.Lit HL.LNull
    | LBool true -> HL.Lit(HL.LInt Js.Value.Tagged.Tag.True)
    | LBool false -> HL.Lit(HL.LInt Js.Value.Tagged.Tag.False)
    | LNumber n -> HL.Lit(HL.LFloat n)
    | LString s -> HL.Lit(HL.LString s)
    | LBigInt s -> HL.Builtin("js_bigint_from_string", [HL.Lit(HL.LString s)])

let private callThisArg = HL.Builtin("load_global_this", [])

let rec private lowerExpr (ctx: LowerCtx) (expr: Expr) : HL.Expr =
    match expr with
    | ELiteral lit -> lowerLiteral lit
    | EVar name -> if isLexical ctx name then HL.Var(id name) else globalRead name
    | EThis -> HL.Var(id "this")
    | EGlobalThis -> HL.Builtin("load_global_this", [])
    | EObject props ->
        let objId = gen "obj"
        let writes =
            props
            |> List.map (fun (k, v) ->
                match k with
                | Named name -> HL.JsPropSet(HL.Var objId, name, lowerExpr ctx v)
                | Computed key -> HL.JsPropSetDyn(HL.Var objId, lowerExpr ctx key, lowerExpr ctx v)
                | Private pid -> HL.JsPropSetDyn(HL.Var objId, HL.Lit(HL.LFloat(float pid)), lowerExpr ctx v))
        HL.Let([objId], HL.Builtin("obj_create", [HL.Lit HL.LNull]), HL.seqList (writes @ [HL.Var objId]))
    | EArray items ->
        HL.JsNewArray(items |> List.map (lowerExpr ctx))
    | EFunction fn ->
        lowerFuncDef ctx fn
    | ERead(baseExpr, Named name, _) ->
        HL.JsPropGet(lowerExpr ctx baseExpr, name)
    | ERead(baseExpr, Computed key, _) ->
        HL.JsPropGetDyn(lowerExpr ctx baseExpr, lowerExpr ctx key)
    | ERead(baseExpr, Private pid, _) ->
        HL.JsPropGetDyn(lowerExpr ctx baseExpr, HL.Lit(HL.LFloat(float pid)))
    | EWrite(baseExpr, Named name, value, _) ->
        HL.JsPropSet(lowerExpr ctx baseExpr, name, lowerExpr ctx value)
    | EWrite(baseExpr, Computed key, value, _) ->
        HL.JsPropSetDyn(lowerExpr ctx baseExpr, lowerExpr ctx key, lowerExpr ctx value)
    | EWrite(baseExpr, Private pid, value, _) ->
        HL.JsPropSetDyn(lowerExpr ctx baseExpr, HL.Lit(HL.LFloat(float pid)), lowerExpr ctx value)
    | EDelete(baseExpr, Named name) ->
        HL.Builtin("obj_delete_by_name", [lowerExpr ctx baseExpr; HL.Lit(HL.LString name)])
    | EDelete(baseExpr, Computed key) ->
        HL.Builtin("obj_delete_by_key", [lowerExpr ctx baseExpr; lowerExpr ctx key])
    | EDelete(baseExpr, Private pid) ->
        HL.Builtin("obj_delete_by_key", [lowerExpr ctx baseExpr; HL.Lit(HL.LFloat(float pid))])
    | ECall(target, thisArg, args, kind, _) ->
        lowerCall ctx target thisArg args kind
    | EBuiltinCall(name, args) ->
        HL.Builtin(name, args |> List.map (lowerExpr ctx))
    | EAwait inner ->
        match ctx.AsyncPromise with
        | Some asyncPromise -> HL.Await(lowerExpr ctx inner, asyncPromise)
        | None -> unsupported "await outside async function reached JsIRToHL"
    | EYield inner ->
        HL.Yield(inner |> Option.map (lowerExpr ctx) |> Option.defaultValue (HL.Lit HL.LUndefined), id "__generatorState")
    | EUnary(op, inner) ->
        lowerUnary ctx op inner
    | EBinary(op, a, b) ->
        lowerBinary ctx op a b
    | EConditional(c, t, e) ->
        HL.IfJsTruthy(lowerExpr ctx c, lowerExpr ctx t, lowerExpr ctx e)
    | EAssign(EVar name, rhs) when isLexical ctx name && Set.contains name ctx.MutableLocals ->
        HL.Set(id name, lowerExpr ctx rhs)
    | EAssign(EVar name, rhs) when isLexical ctx name ->
        HL.Set(id name, lowerExpr ctx rhs)
    | EAssign(EVar name, rhs) ->
        HL.JsPropSet(HL.Builtin("load_global_this", []), name, lowerExpr ctx rhs)
    | EAssign(lhs, rhs) ->
        match lhs with
        | ERead(baseExpr, key, _) -> lowerExpr ctx (EWrite(baseExpr, key, rhs, true))
        | _ -> unsupported "unsupported assignment target in JsIR->HL: %A" lhs
    | ESequence items ->
        items |> List.map (lowerExpr ctx) |> HL.seqList
    | ETypeOf inner ->
        HL.JsOp(Js.IR.Types.JsTypeOf, [lowerExpr ctx inner])
    | EInstanceOf(a, b) ->
        HL.Builtin("js_instanceof", [lowerExpr ctx a; lowerExpr ctx b])
    | EIn(a, b) ->
        HL.Builtin("js_in", [lowerExpr ctx a; lowerExpr ctx b])

and private lowerCall ctx target thisArg args kind =
    let argExprs = args |> List.map (lowerExpr ctx)
    match kind, target, thisArg with
    | CallKind.Construct, _, _ ->
        let ctorTmp = gen "ctor"
        let argsTmp = gen "ctorArgs"
        let ctorExpr = lowerExpr ctx target
        HL.Let(
            [ctorTmp],
            ctorExpr,
                HL.Let(
                    [argsTmp],
                    HL.JsNewArray argExprs,
                    HL.Builtin("js_construct_apply", [ HL.Var ctorTmp; HL.Var argsTmp; HL.Lit HL.LUndefined ])))
    | _ ->
        let calleeId = gen "callee"
        let thisId = gen "thisArg"
        let effectiveThisArg =
            match kind, target, thisArg with
            | CallKind.Method, ERead(baseExpr, _, _), None -> Some baseExpr
            | _ -> thisArg
        let calleeExpr = lowerExpr ctx target
        let thisExpr =
            match kind, effectiveThisArg with
            | CallKind.Method, Some thisExpr -> lowerExpr ctx thisExpr
            | _, Some thisExpr -> lowerExpr ctx thisExpr
            | _ -> callThisArg
        let thisIsAlreadyOperand =
            match effectiveThisArg with
            | None
            | Some(ELiteral _)
            | Some(EVar _)
            | Some EThis
            | Some EGlobalThis -> true
            | _ -> false
        HL.Let(
            [calleeId],
            calleeExpr,
            if thisIsAlreadyOperand then
                HL.Call(HL.Var calleeId, thisExpr :: argExprs)
            else
                HL.Let(
                    [thisId],
                    thisExpr,
                    HL.Call(HL.Var calleeId, HL.Var thisId :: argExprs)))

and private lowerUnary ctx op inner =
    let e = lowerExpr ctx inner
    let one = HL.Const((1L <<< 3) ||| 1L)
    let emitPrePostIncDec (isPre: bool) (isInc: bool) =
        let jsOp = if isInc then Js.IR.Types.JsAdd else Js.IR.Types.JsSub
        let oldVal = gen "old"
        let numVal = gen "num"
        let newVal = gen "new"
        let computeNew =
            [ HL.Set(numVal, HL.Builtin("to_number", [HL.Var oldVal]))
              HL.Set(newVal, HL.JsOp(jsOp, [HL.Var numVal; one])) ]
        match inner with
        | EVar name ->
            if isLexical ctx name then
                HL.Let(
                    [oldVal],
                    HL.Var(id name),
                    HL.seqList (
                        computeNew @
                        [ HL.Set(id name, HL.Var newVal)
                          if isPre then HL.Var newVal else HL.Var oldVal ]))
            else
                let objTmp = gen "global"
                HL.Let(
                    [objTmp],
                    HL.Builtin("load_global_this", []),
                    HL.Let(
                        [oldVal],
                        HL.JsPropGet(HL.Var objTmp, name),
                        HL.seqList (
                            computeNew @
                            [ HL.JsPropSet(HL.Var objTmp, name, HL.Var newVal)
                              if isPre then HL.Var newVal else HL.Var oldVal ])))
        | ERead(baseExpr, Named name, _) ->
            let objTmp = gen "obj"
            HL.Let(
                [objTmp],
                lowerExpr ctx baseExpr,
                HL.Let(
                    [oldVal],
                    HL.JsPropGet(HL.Var objTmp, name),
                    HL.seqList (
                        computeNew @
                        [ HL.JsPropSet(HL.Var objTmp, name, HL.Var newVal)
                          if isPre then HL.Var newVal else HL.Var oldVal ])))
        | ERead(baseExpr, Computed keyExpr, _) ->
            let objTmp = gen "obj"
            let keyTmp = gen "key"
            HL.Let(
                [objTmp],
                lowerExpr ctx baseExpr,
                HL.Let(
                    [keyTmp],
                    lowerExpr ctx keyExpr,
                    HL.Let(
                        [oldVal],
                        HL.JsPropGetDyn(HL.Var objTmp, HL.Var keyTmp),
                        HL.seqList (
                            computeNew @
                            [ HL.JsPropSetDyn(HL.Var objTmp, HL.Var keyTmp, HL.Var newVal)
                              if isPre then HL.Var newVal else HL.Var oldVal ]))))
        | ERead(baseExpr, Private pid, _) ->
            let objTmp = gen "obj"
            let keyExpr = HL.Lit(HL.LFloat(float pid))
            HL.Let(
                [objTmp],
                lowerExpr ctx baseExpr,
                HL.Let(
                    [oldVal],
                    HL.JsPropGetDyn(HL.Var objTmp, keyExpr),
                    HL.seqList (
                        computeNew @
                        [ HL.JsPropSetDyn(HL.Var objTmp, keyExpr, HL.Var newVal)
                          if isPre then HL.Var newVal else HL.Var oldVal ])))
        | _ ->
            HL.Let(
                [oldVal],
                e,
                HL.seqList (computeNew @ [if isPre then HL.Var newVal else HL.Var oldVal]))
    match op with
    | Js.Lang.Ast.UnaryOp.TypeOf -> HL.JsOp(Js.IR.Types.JsTypeOf, [e])
    | Js.Lang.Ast.UnaryOp.Not -> HL.JsOp(Js.IR.Types.JsNot, [e])
    | Js.Lang.Ast.UnaryOp.Neg -> HL.JsOp(Js.IR.Types.JsNeg, [e])
    | Js.Lang.Ast.UnaryOp.Pos -> HL.Builtin("to_number", [e])
    | Js.Lang.Ast.UnaryOp.BitNot -> HL.Builtin("js_bitnot", [e])
    | Js.Lang.Ast.UnaryOp.Void -> HL.seqList [e; HL.Lit HL.LUndefined]
    | Js.Lang.Ast.UnaryOp.Delete ->
        match inner with
        | ERead(baseExpr, key, _) -> lowerExpr ctx (EDelete(baseExpr, key))
        | _ -> HL.Lit(HL.LBool true)
    | Js.Lang.Ast.UnaryOp.PreInc -> emitPrePostIncDec true true
    | Js.Lang.Ast.UnaryOp.PreDec -> emitPrePostIncDec true false
    | Js.Lang.Ast.UnaryOp.PostInc -> emitPrePostIncDec false true
    | Js.Lang.Ast.UnaryOp.PostDec -> emitPrePostIncDec false false

and private lowerBinary ctx op a b =
    let l = lowerExpr ctx a
    let r = lowerExpr ctx b
    match op with
    | Js.Lang.Ast.BinOp.Add -> HL.JsOp(Js.IR.Types.JsAdd, [l; r])
    | Js.Lang.Ast.BinOp.Sub -> HL.JsOp(Js.IR.Types.JsSub, [l; r])
    | Js.Lang.Ast.BinOp.Mul -> HL.JsOp(Js.IR.Types.JsMul, [l; r])
    | Js.Lang.Ast.BinOp.Div -> HL.JsOp(Js.IR.Types.JsDiv, [l; r])
    | Js.Lang.Ast.BinOp.Mod -> HL.JsOp(Js.IR.Types.JsMod, [l; r])
    | Js.Lang.Ast.BinOp.Exp -> HL.Builtin("math_pow", [l; r])
    | Js.Lang.Ast.BinOp.Eq -> HL.JsOp(Js.IR.Types.JsEq, [l; r])
    | Js.Lang.Ast.BinOp.Ne -> HL.JsOp(Js.IR.Types.JsNe, [l; r])
    | Js.Lang.Ast.BinOp.StrictEq -> HL.JsOp(Js.IR.Types.JsStrictEq, [l; r])
    | Js.Lang.Ast.BinOp.StrictNe -> HL.JsOp(Js.IR.Types.JsStrictNe, [l; r])
    | Js.Lang.Ast.BinOp.Lt -> HL.JsOp(Js.IR.Types.JsLt, [l; r])
    | Js.Lang.Ast.BinOp.Le -> HL.JsOp(Js.IR.Types.JsLe, [l; r])
    | Js.Lang.Ast.BinOp.Gt -> HL.JsOp(Js.IR.Types.JsGt, [l; r])
    | Js.Lang.Ast.BinOp.Ge -> HL.JsOp(Js.IR.Types.JsGe, [l; r])
    | Js.Lang.Ast.BinOp.BitAnd -> HL.Builtin("js_bitand", [l; r])
    | Js.Lang.Ast.BinOp.BitOr -> HL.Builtin("js_bitor", [l; r])
    | Js.Lang.Ast.BinOp.BitXor -> HL.Builtin("js_bitxor", [l; r])
    | Js.Lang.Ast.BinOp.Shl -> HL.Builtin("js_shl", [l; r])
    | Js.Lang.Ast.BinOp.Shr -> HL.Builtin("js_shr", [l; r])
    | Js.Lang.Ast.BinOp.UShr -> HL.Builtin("js_ushr", [l; r])
    | Js.Lang.Ast.BinOp.And -> HL.JsOp(Js.IR.Types.JsAnd, [l; r])
    | Js.Lang.Ast.BinOp.Or -> HL.JsOp(Js.IR.Types.JsOr, [l; r])
    | Js.Lang.Ast.BinOp.NullCoalesce -> HL.JsOp(Js.IR.Types.JsNullCoalesce, [l; r])
    | Js.Lang.Ast.BinOp.In -> HL.Builtin("js_in", [l; r])
    | Js.Lang.Ast.BinOp.InstanceOf -> HL.Builtin("js_instanceof", [l; r])

and private lowerFuncDef (ctx: LowerCtx) (fn: FuncDef) =
    let isAsync = fn.Kind = Async
    let asyncCapability =
        if isAsync then
            let promiseId = freshAsyncCapabilityIdent "asyncPromise"
            let resolveId = freshAsyncCapabilityIdent "asyncResolve"
            let rejectId = freshAsyncCapabilityIdent "asyncReject"
            FrameState.preseed promiseId FrameState.FrameAsyncPromise
            FrameState.preseed resolveId FrameState.FrameAsyncResolve
            FrameState.preseed rejectId FrameState.FrameAsyncReject
            Some(promiseId, resolveId, rejectId)
        else
            None
    let localScope =
        collectDeclaredNames fn.Body
        |> Set.union ctx.ScopeNames
        |> Set.union (fn.Parameters |> Set.ofList)
        |> Set.add "this"
        |> fun names ->
            match fn.RestParameter with
            | Some rest -> Set.add rest names
            | None -> names
        |> fun names ->
            match fn.Name with
            | Some name -> Set.add name names
            | None -> names
    let bodyCtx = {
        MutableLocals = collectMutableLocals fn.Body
        ScopeNames = localScope
        AsyncPromise = asyncCapability |> Option.map (fun (promiseId, _, _) -> promiseId)
        AsyncResolve = asyncCapability |> Option.map (fun (_, resolveId, _) -> resolveId)
        AsyncReject = asyncCapability |> Option.map (fun (_, _, rejectId) -> rejectId)
        Labels = Map.empty
        FunctionNames = ctx.FunctionNames
    }
    let bodyExpr0 = lowerStmtList bodyCtx fn.Body
    let bodyExpr =
        match asyncCapability with
        | Some(asyncPromiseId, asyncResolveId, asyncRejectId) ->
            let capId = gen "asyncCap"
            let promiseCtor = if isLexical bodyCtx "Promise" then HL.Var(id "Promise") else globalRead "Promise"
            HL.Let(
                [capId],
                HL.Call(HL.JsPropGet(promiseCtor, "withResolvers"), [promiseCtor]),
                HL.Let(
                    [asyncPromiseId],
                    HL.JsPropGet(HL.Var capId, "promise"),
                    HL.Let(
                        [asyncResolveId],
                        HL.JsPropGet(HL.Var capId, "resolve"),
                        HL.Let(
                            [asyncRejectId],
                            HL.JsPropGet(HL.Var capId, "reject"),
                            bodyExpr0))))
        | None ->
            bodyExpr0
    let paramIds = (id "this") :: (fn.Parameters |> List.map id)
    let restId = fn.RestParameter |> Option.map id
    match fn.Name with
    | Some name ->
        HL.LetRec([id name, paramIds, restId, bodyExpr], HL.Var(id name))
    | None ->
        let anonLabel =
            match ctx.FunctionNames.TryGetValue fn with
            | true, name -> name
            | false, _ -> "anon"
        let anonName = gen anonLabel
        HL.LetRec([anonName, paramIds, restId, bodyExpr], HL.Var anonName)

and private lowerStmtListWithFallthrough (ctx: LowerCtx) (fallthrough: HL.Expr) (stmts: Stmt list) =
    stmts
    |> List.rev
    |> List.fold (fun acc stmt -> lowerStmtInto ctx stmt acc) fallthrough

and private lowerStmtList (ctx: LowerCtx) (stmts: Stmt list) =
    lowerStmtListWithFallthrough ctx (lowerImplicitFallthrough ctx) stmts

and private lowerStmtListNested (ctx: LowerCtx) (stmts: Stmt list) =
    lowerStmtListWithFallthrough ctx (HL.Lit HL.LUndefined) stmts

and private lowerImplicitFallthrough (ctx: LowerCtx) =
    match ctx.AsyncPromise, ctx.AsyncResolve with
    | Some asyncPromise, Some asyncResolve ->
        HL.Seq(
            HL.Call(HL.Var asyncResolve, [HL.Lit HL.LUndefined; HL.Lit HL.LUndefined]),
            HL.Return [HL.Var asyncPromise])
    | _ ->
        HL.Lit HL.LUndefined

and private lowerReturnValue (ctx: LowerCtx) (valueExpr: HL.Expr) =
    let valueId = gen "ret"
    match ctx.AsyncPromise, ctx.AsyncResolve with
    | Some asyncPromise, Some asyncResolve ->
        HL.Let(
            [valueId],
            valueExpr,
            HL.Seq(
                HL.Call(HL.Var asyncResolve, [HL.Lit HL.LUndefined; HL.Var valueId]),
                HL.Return [HL.Var asyncPromise]))
    | _ ->
        HL.Let([valueId], valueExpr, HL.Return([HL.Var valueId]))

and private lowerReturnExpr (ctx: LowerCtx) (expr: Expr) =
    lowerReturnValue ctx (lowerExpr ctx expr)

and private lowerReturnWithFinalizer (ctx: LowerCtx) (finalizer: HL.Expr) (value: Expr option) =
    let valueId = gen "ret_finally"
    let valueExpr = value |> Option.map (lowerExpr ctx) |> Option.defaultValue (HL.Lit HL.LUndefined)
    HL.Let([valueId], valueExpr, HL.Seq(finalizer, lowerReturnValue ctx (HL.Var valueId)))

and private lowerThrowWithFinalizer (ctx: LowerCtx) (finalizer: HL.Expr) (expr: Expr) =
    let valueId = gen "throw_finally"
    HL.Let([valueId], lowerExpr ctx expr, HL.Seq(finalizer, HL.Throw(0, [HL.Var valueId])))

and private lowerStmtListWithFinalizer (ctx: LowerCtx) (finalizer: HL.Expr) (finalizeThrows: bool) (fallthrough: HL.Expr) (stmts: Stmt list) =
    let finalFallthrough = HL.Seq(finalizer, fallthrough)
    stmts
    |> List.rev
    |> List.fold (fun acc stmt -> lowerStmtIntoWithFinalizer ctx finalizer finalizeThrows stmt acc) finalFallthrough

and private lowerStmtIntoWithFinalizer (ctx: LowerCtx) (finalizer: HL.Expr) (finalizeThrows: bool) (stmt: Stmt) (rest: HL.Expr) =
    match stmt with
    | SReturn value ->
        lowerReturnWithFinalizer ctx finalizer value
    | SThrow expr when finalizeThrows ->
        lowerThrowWithFinalizer ctx finalizer expr
    | SBlock body ->
        HL.Seq(lowerStmtListWithFinalizer ctx finalizer finalizeThrows (HL.Lit HL.LUndefined) body, rest)
    | SIf(cond, thn, els) ->
        let thnExpr = lowerStmtListWithFinalizer ctx finalizer finalizeThrows (HL.Lit HL.LUndefined) thn
        let elsExpr = els |> Option.map (lowerStmtListWithFinalizer ctx finalizer finalizeThrows (HL.Lit HL.LUndefined)) |> Option.defaultValue (HL.Lit HL.LUndefined)
        HL.Seq(HL.IfJsTruthy(lowerExpr ctx cond, thnExpr, elsExpr), rest)
    | STry(body, catchClause, Some nestedFinally) ->
        let nestedFinalizer = lowerStmtListNested ctx nestedFinally
        let combinedFinalizer = HL.Seq(nestedFinalizer, finalizer)
        let nestedTry = lowerTryStmt ctx body catchClause (Some nestedFinally) rest
        HL.Try(nestedTry, [], Some(HL.Seq(combinedFinalizer, HL.Rethrow 0)))
    | STry(body, catchClause, None) ->
        let nestedTry = lowerTryStmt ctx body catchClause None rest
        HL.Try(nestedTry, [], Some(HL.Seq(finalizer, HL.Rethrow 0)))
    | other ->
        lowerStmtInto ctx other rest

and private lowerTryStmt (ctx: LowerCtx) (body: Stmt list) (catchClause: CatchClause option) (finallyBody: Stmt list option) (rest: HL.Expr) =
    match finallyBody with
    | None ->
        let catches =
            catchClause
            |> Option.map (fun c ->
                let ids = c.Binding |> Option.map (fun b -> [id b]) |> Option.defaultValue []
                [0, ids, lowerStmtListNested ctx c.Body])
            |> Option.defaultValue []
        HL.Seq(HL.Try(lowerStmtListNested ctx body, catches, None), rest)
    | Some finalStmts ->
        let finalizer = lowerStmtListNested ctx finalStmts
        let bodyExpr =
            // Throws from the try body must reach catch first; uncaught/runtime
            // throws are finalized by the catch-all below.
            lowerStmtListWithFinalizer ctx finalizer false (HL.Lit HL.LUndefined) body
        let catches =
            catchClause
            |> Option.map (fun c ->
                let ids = c.Binding |> Option.map (fun b -> [id b]) |> Option.defaultValue []
                let handler =
                    // Once catch is running, its abrupt exits leave the whole
                    // try/finally statement and must execute the finalizer.
                    lowerStmtListWithFinalizer ctx finalizer true (HL.Lit HL.LUndefined) c.Body
                [0, ids, handler])
            |> Option.defaultValue []
        let tryExpr = HL.Try(bodyExpr, catches, Some(HL.Seq(finalizer, HL.Rethrow 0)))
        HL.Seq(tryExpr, rest)

and private lowerStmtListWithTopLevelReturn (ctx: LowerCtx) (stmts: Stmt list) =
    match List.rev stmts with
    | [] -> HL.Lit HL.LUndefined
    | lastStmt :: restRev ->
        let rest =
            restRev
            |> List.rev
            |> List.map (fun stmt -> lowerStmtInto ctx stmt (HL.Lit HL.LUndefined))
        let lastExpr =
            match lastStmt with
            | SExpr expr -> lowerReturnExpr ctx expr
            | other -> lowerStmtInto ctx other (HL.Lit HL.LUndefined)
        HL.seqList (rest @ [lastExpr])

and private lowerLoopExpr (ctx: LowerCtx) (labelName: string option) kind init cond step body =
    let one = HL.Const((1L <<< 3) ||| 1L)
    let loopCtx =
        let entered = enterBreakable ctx
        match labelName with
        | Some name -> bindLabel name { BreakDepth = 0; ContinueDepth = Some 0 } entered
        | None -> entered
    let bodyExpr = lowerStmtListNested loopCtx body
    let initExpr = init |> Option.map (fun stmt -> lowerStmtInto ctx stmt (HL.Lit HL.LUndefined)) |> Option.defaultValue (HL.Lit HL.LUndefined)
    let stepExpr = step |> Option.map (lowerExpr ctx) |> Option.defaultValue (HL.Lit HL.LUndefined)
    let branchOnLoopCond thn els =
        match cond with
        | Some condAst -> HL.IfJsTruthy(lowerExpr ctx condAst, thn, els)
        | None -> HL.IfRawBool(HL.Lit(HL.LInt 1L), thn, els)
    match kind with
    | IterationKind.While
    | IterationKind.For ->
        HL.seqList [
            initExpr
            HL.Loop(
                branchOnLoopCond
                    (HL.seqList [bodyExpr; stepExpr; HL.Continue 0])
                    (HL.Break(0, [])))
        ]
    | IterationKind.DoWhile ->
        HL.seqList [
            initExpr
            HL.Loop(
                HL.seqList [
                    bodyExpr
                    branchOnLoopCond (HL.seqList [stepExpr; HL.Continue 0]) (HL.Break(0, []))
                ])
        ]
    | IterationKind.ForIn
    | IterationKind.ForOf ->
        let loopVarNameOpt =
            match init with
            | Some (SVarDecl [{ Name = name; Value = None }]) -> Some name
            | Some (SExpr(EVar name)) -> Some name
            | _ -> None
        match loopVarNameOpt, cond with
        | Some loopVarName, Some sourceExpr ->
            let itemsTmp = gen "iterItems"
            let lenTmp = gen "iterLen"
            let idxTmp = gen "iterIdx"
            let helperName =
                match kind with
                | IterationKind.ForIn -> "forInKeysIter"
                | IterationKind.ForOf -> "forOfIter"
                | _ -> failwith "unreachable"
            let helperCall = HL.Call(HL.Var(id helperName), [lowerExpr ctx sourceExpr])
            let loopValueExpr = HL.JsPropGetDyn(HL.Var itemsTmp, HL.Var idxTmp)
            HL.Let(
                [itemsTmp],
                helperCall,
                HL.Let(
                    [lenTmp],
                    HL.JsPropGet(HL.Var itemsTmp, "length"),
                    HL.Let(
                        [idxTmp],
                        HL.Const((0L <<< 3) ||| 1L),
                        HL.Loop(
                            HL.IfJsBool(
                                HL.JsOp(Js.IR.Types.JsLt, [HL.Var idxTmp; HL.Var lenTmp]),
                                HL.seqList [
                                    HL.Set(id loopVarName, loopValueExpr)
                                    bodyExpr
                                    HL.Set(idxTmp, HL.JsOp(Js.IR.Types.JsAdd, [HL.Var idxTmp; one]))
                                    HL.Continue 0
                                ],
                                HL.Break(0, []))))))
        | _ ->
            unsupported "loops are not yet supported in JsIR->HL: kind=%A init=%A cond=%A step=%A bodyLen=%d" kind init cond step body.Length

and private lowerStmtInto (ctx: LowerCtx) (stmt: Stmt) (rest: HL.Expr) =
    match stmt with
    | SExpr expr ->
        HL.Seq(lowerExpr ctx expr, rest)
    | SBlock body ->
        HL.Seq(lowerStmtListNested ctx body, rest)
    | SVarDecl decls ->
        for decl in decls do
            FrameState.preseed (id decl.Name) (decl.FrameOrigin |> Option.defaultValue (FrameState.FrameLocal decl.Name))
        decls
        |> List.rev
        |> List.fold (fun body decl ->
            HL.Let([id decl.Name], decl.Value |> Option.map (lowerExpr ctx) |> Option.defaultValue (HL.Lit HL.LUndefined), body)) rest
    | SFunctionDecl(name, fn) ->
        FrameState.preseed (id name) (FrameState.FrameLocal name)
        HL.Let([id name], lowerFuncDef ctx fn, rest)
    | SReturn value ->
        match value with
        | Some expr -> lowerReturnExpr ctx expr
        | None -> lowerReturnValue ctx (HL.Lit HL.LUndefined)
    | SThrow expr ->
        HL.Throw(0, [lowerExpr ctx expr])
    | SIf(cond, thn, els) ->
        HL.Seq(HL.IfJsTruthy(lowerExpr ctx cond, lowerStmtListNested ctx thn, els |> Option.map (lowerStmtListNested ctx) |> Option.defaultValue (HL.Lit HL.LUndefined)), rest)
    | SBreak None ->
        HL.Seq(HL.Break(0, []), rest)
    | SBreak(Some label) ->
        match ctx.Labels |> Map.tryFind label with
        | Some target -> HL.Seq(HL.Break(target.BreakDepth, []), rest)
        | None -> unsupported "unknown labeled break target in JsIR->HL: %s" label
    | SContinue None ->
        HL.Seq(HL.Continue 0, rest)
    | SContinue(Some label) ->
        match ctx.Labels |> Map.tryFind label |> Option.bind (fun target -> target.ContinueDepth) with
        | Some depth -> HL.Seq(HL.Continue depth, rest)
        | None -> unsupported "unknown labeled continue target in JsIR->HL: %s" label
    | SLabel(name, [SLoop(kind, init, cond, step, body)]) ->
        let labelCtx =
            enterBreakable ctx
            |> bindLabel name { BreakDepth = 0; ContinueDepth = None }
        HL.Seq(HL.Block(lowerLoopExpr labelCtx (Some name) kind init cond step body), rest)
    | SLabel(name, body) ->
        let labelCtx =
            enterBreakable ctx
            |> bindLabel name { BreakDepth = 0; ContinueDepth = None }
        HL.Seq(HL.Block(lowerStmtListNested labelCtx body), rest)
    | STry(body, catchClause, finallyBody) ->
        lowerTryStmt ctx body catchClause finallyBody rest
    | SSwitch(expr, cases) ->
        let switchTmp = gen "switch"
        let matchIdx = gen "midx"
        let defaultIdx = cases |> List.tryFindIndex (fun c -> c.Test.IsNone)
        let numCases = List.length cases
        let noMatchVal = int64 numCases <<< 1 ||| 1L
        let idxChecks =
            cases
            |> List.mapi (fun i case ->
                match case.Test with
                | Some test ->
                    [ HL.IfRawBool(
                        HL.Op(Js.IR.Types.ICmp(Js.IR.Types.W64, Js.IR.Types.Eq), [HL.Var matchIdx; HL.Const noMatchVal]),
                        HL.IfJsBool(
                            HL.JsOp(Js.IR.Types.JsStrictEq, [HL.Var switchTmp; lowerExpr ctx test]),
                            HL.Set(matchIdx, HL.Const(int64 i <<< 1 ||| 1L)),
                            HL.Lit HL.LUndefined),
                        HL.Lit HL.LUndefined) ]
                | None -> [])
            |> List.concat
        let defaultFallback =
            match defaultIdx with
            | Some di ->
                [ HL.IfRawBool(
                    HL.Op(Js.IR.Types.ICmp(Js.IR.Types.W64, Js.IR.Types.Eq), [HL.Var matchIdx; HL.Const noMatchVal]),
                    HL.Set(matchIdx, HL.Const(int64 di <<< 1 ||| 1L)),
                    HL.Lit HL.LUndefined) ]
            | None -> []
        let bodyExec =
            let switchCtx = enterBreakable ctx
            cases
            |> List.mapi (fun i case ->
                let caseBody = case.Body |> List.map (fun stmt -> lowerStmtInto switchCtx stmt (HL.Lit HL.LUndefined)) |> HL.seqList
                [ HL.IfRawBool(
                    HL.Op(Js.IR.Types.ICmp(Js.IR.Types.W64, Js.IR.Types.Le), [HL.Var matchIdx; HL.Const(int64 i <<< 1 ||| 1L)]),
                    caseBody,
                    HL.Lit HL.LUndefined) ])
            |> List.concat
        let switchExpr =
            HL.Let(
                [switchTmp],
                lowerExpr ctx expr,
                HL.Let(
                    [matchIdx],
                    HL.Const noMatchVal,
                    HL.Block(HL.seqList (idxChecks @ defaultFallback @ bodyExec))))
        HL.Seq(switchExpr, rest)
    | SLoop(kind, init, cond, step, body) ->
        HL.Seq(lowerLoopExpr ctx None kind init cond step body, rest)
    | SWith _ ->
        unsupported "with is not yet supported in JsIR->HL"
    | SExportDefault expr ->
        HL.Seq(lowerExpr ctx expr, rest)
    | SExportNamed _ ->
        rest

and private collectMutableLocals (stmts: Stmt list) =
    let rec expr acc = function
        | EAssign(EVar name, rhs) -> expr (Set.add name acc) rhs
        | EAssign(lhs, rhs) -> expr (expr acc lhs) rhs
        | EWrite(baseExpr, PropertyKey.Computed key, value, _) -> expr (expr (expr acc baseExpr) key) value
        | EWrite(baseExpr, _, value, _) -> expr (expr acc baseExpr) value
        | ERead(baseExpr, PropertyKey.Computed key, _) -> expr (expr acc baseExpr) key
        | ERead(baseExpr, _, _) -> expr acc baseExpr
        | EDelete(baseExpr, PropertyKey.Computed key) -> expr (expr acc baseExpr) key
        | EDelete(baseExpr, _) -> expr acc baseExpr
        | ECall(target, thisArg, args, _, _) ->
            let acc = expr acc target
            let acc = thisArg |> Option.map (expr acc) |> Option.defaultValue acc
            args |> List.fold expr acc
        | EBuiltinCall(_, args) ->
            args |> List.fold expr acc
        | EObject props ->
            props |> List.fold (fun acc (_, v) -> expr acc v) acc
        | EArray items
        | ESequence items ->
            items |> List.fold expr acc
        | EFunction fn ->
            stmtList acc fn.Body
        | EAwait inner
        | ETypeOf inner
        | EUnary(_, inner) -> expr acc inner
        | EYield inner -> inner |> Option.map (expr acc) |> Option.defaultValue acc
        | EBinary(_, a, b)
        | EInstanceOf(a, b)
        | EIn(a, b) -> expr (expr acc a) b
        | EConditional(c, t, e) -> expr (expr (expr acc c) t) e
        | _ -> acc
    and stmt acc = function
        | SExpr e -> expr acc e
        | SBlock body
        | SLabel(_, body) -> stmtList acc body
        | SVarDecl decls ->
            decls |> List.fold (fun acc d -> d.Value |> Option.map (expr acc) |> Option.defaultValue acc) acc
        | SFunctionDecl(_, fn) -> stmtList acc fn.Body
        | SReturn value -> value |> Option.map (expr acc) |> Option.defaultValue acc
        | SThrow e -> expr acc e
        | SIf(cond, thn, els) ->
            let acc = expr acc cond
            let acc = stmtList acc thn
            els |> Option.map (stmtList acc) |> Option.defaultValue acc
        | STry(body, catchClause, finallyBody) ->
            let acc = stmtList acc body
            let acc = catchClause |> Option.map (fun c -> stmtList acc c.Body) |> Option.defaultValue acc
            finallyBody |> Option.map (stmtList acc) |> Option.defaultValue acc
        | SSwitch(test, cases) ->
            let acc = expr acc test
            cases |> List.fold (fun acc c -> stmtList acc c.Body) acc
        | SLoop(_, init, cond, step, body) ->
            let acc = init |> Option.map (stmt acc) |> Option.defaultValue acc
            let acc = cond |> Option.map (expr acc) |> Option.defaultValue acc
            let acc = step |> Option.map (expr acc) |> Option.defaultValue acc
            stmtList acc body
        | SWith(scopeExpr, body) ->
            stmtList (expr acc scopeExpr) body
        | _ -> acc
    and stmtList acc body = body |> List.fold stmt acc
    stmtList Set.empty stmts

and private collectDeclaredNames (stmts: Stmt list) =
    let rec expr acc = function
        | EFunction _ -> acc
        | EAssign(lhs, rhs) -> expr (expr acc lhs) rhs
        | EWrite(baseExpr, PropertyKey.Computed key, value, _) -> expr (expr (expr acc baseExpr) key) value
        | EWrite(baseExpr, _, value, _) -> expr (expr acc baseExpr) value
        | ERead(baseExpr, PropertyKey.Computed key, _) -> expr (expr acc baseExpr) key
        | ERead(baseExpr, _, _) -> expr acc baseExpr
        | EDelete(baseExpr, PropertyKey.Computed key) -> expr (expr acc baseExpr) key
        | EDelete(baseExpr, _) -> expr acc baseExpr
        | ECall(target, thisArg, args, _, _) ->
            let acc = expr acc target
            let acc = thisArg |> Option.map (expr acc) |> Option.defaultValue acc
            args |> List.fold expr acc
        | EBuiltinCall(_, args) ->
            args |> List.fold expr acc
        | EObject props ->
            props |> List.fold (fun acc (_, v) -> expr acc v) acc
        | EArray items
        | ESequence items ->
            items |> List.fold expr acc
        | EAwait inner
        | ETypeOf inner
        | EUnary(_, inner) -> expr acc inner
        | EYield inner -> inner |> Option.map (expr acc) |> Option.defaultValue acc
        | EBinary(_, a, b)
        | EInstanceOf(a, b)
        | EIn(a, b) -> expr (expr acc a) b
        | EConditional(c, t, e) -> expr (expr (expr acc c) t) e
        | _ -> acc
    and stmt acc = function
        | SExpr e -> expr acc e
        | SBlock body
        | SLabel(_, body) -> stmtList acc body
        | SVarDecl decls ->
            decls
            |> List.fold (fun acc d ->
                let acc = Set.add d.Name acc
                d.Value |> Option.map (expr acc) |> Option.defaultValue acc) acc
        | SFunctionDecl(name, _) -> Set.add name acc
        | SReturn value -> value |> Option.map (expr acc) |> Option.defaultValue acc
        | SThrow e -> expr acc e
        | SIf(cond, thn, els) ->
            let acc = expr acc cond
            let acc = stmtList acc thn
            els |> Option.map (stmtList acc) |> Option.defaultValue acc
        | STry(body, catchClause, finallyBody) ->
            let acc = stmtList acc body
            let acc =
                catchClause
                |> Option.map (fun c ->
                    let acc = c.Binding |> Option.map (fun b -> Set.add b acc) |> Option.defaultValue acc
                    stmtList acc c.Body)
                |> Option.defaultValue acc
            finallyBody |> Option.map (stmtList acc) |> Option.defaultValue acc
        | SSwitch(test, cases) ->
            let acc = expr acc test
            cases |> List.fold (fun acc c -> stmtList acc c.Body) acc
        | SLoop(_, init, cond, step, body) ->
            let acc = init |> Option.map (stmt acc) |> Option.defaultValue acc
            let acc = cond |> Option.map (expr acc) |> Option.defaultValue acc
            let acc = step |> Option.map (expr acc) |> Option.defaultValue acc
            stmtList acc body
        | SWith(scopeExpr, body) ->
            stmtList (expr acc scopeExpr) body
        | _ -> acc
    and stmtList acc body = body |> List.fold stmt acc
    stmtList Set.empty stmts

let compileProgram (program: Program) : HL.Module =
    let topScope =
        collectDeclaredNames program.Body
        |> Set.add "globalThis"
        |> Set.add "this"
    let ctx = {
        emptyCtx with
            MutableLocals = collectMutableLocals program.Body
            ScopeNames = topScope
            FunctionNames = Js.Compile.JsIRFrameState.buildCanonicalFunctionNameMap program
    }
    let mainBody = lowerStmtListWithTopLevelReturn ctx program.Body
    { HL.Main =
        HL.Let([id "globalThis"], HL.Builtin("load_global_this", []),
            HL.Let([id "this"], HL.Builtin("load_global_this", []), mainBody)) }
