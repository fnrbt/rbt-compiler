module Js.Compile.JsIRToHL

open Js.Compile.JsIR
open Js.IR.Ident
module HL = Js.IR.HighLang
module FrameState = Js.IR.FrameState

exception UnsupportedJsIrToHl of string

let private unsupported fmt =
    Printf.ksprintf (UnsupportedJsIrToHl >> raise) fmt

let private requireJavaScriptHighLang context expr =
    HL.requireJavaScriptSemantics context expr

let private requireJavaScriptHighLangModule context (module': HL.Module) =
    { module' with Main = requireJavaScriptHighLang context module'.Main }

type private LabelTarget = {
    BreakDepth: int
    ContinueDepth: int option
}

type private LowerCtx = {
    MutableLocals: Set<string>
    ScopeNames: Set<string>
    WithScopes: Ident list
    AsyncPromise: Ident option
    AsyncResolve: Ident option
    AsyncReject: Ident option
    Labels: Map<string, LabelTarget>
}

type CompileOptions = {
    AllowGlobalConstFold: bool
    PreferBuiltinNamedGet: bool
}

let defaultCompileOptions = {
    AllowGlobalConstFold = true
    PreferBuiltinNamedGet = false
}

let private emptyCtx = {
    MutableLocals = Set.empty
    ScopeNames = Set.empty
    WithScopes = []
    AsyncPromise = None
    AsyncResolve = None
    AsyncReject = None
    Labels = Map.empty
}

let private id name = src name

// Ident.gen does NOT mint fresh idents — it only tags (name, Gen). Two temps
// minted with the same prefix are the SAME ident, and sibling lets of one ident
// alias after linearization (e.g. [ {q:7}, {q:8} ] both reading the second
// object). Every temp in this module must go through `fresh`.
let mutable private tmpCounter = 0
let private fresh prefix =
    tmpCounter <- tmpCounter + 1
    gen (sprintf "%s%d" prefix tmpCounter)

let private isLexical (ctx: LowerCtx) name = Set.contains name ctx.ScopeNames
let private builtin name args =
    HL.javaScriptFrontendBuiltin name args

let private globalThis () =
    builtin "load_global_this" []

let private globalRead name = HL.JsPropGet(globalThis (), name)

let private withHasName withObj name =
    builtin "js_in" [HL.Lit(HL.LString name); HL.Var withObj]

let private lowerNameRead (ctx: LowerCtx) name =
    if isLexical ctx name then
        HL.Var(id name)
    else
        let rec loop = function
            | [] -> globalRead name
            | withObj :: rest ->
                HL.IfJsTruthy(
                    withHasName withObj name,
                    HL.JsPropGet(HL.Var withObj, name),
                    loop rest)
        loop ctx.WithScopes

let private lowerNameWriteValue (ctx: LowerCtx) name valueExpr =
    if isLexical ctx name then
        HL.Set(id name, valueExpr)
    else
        let rec loop = function
            | [] -> HL.JsPropSet(globalThis (), name, valueExpr)
            | withObj :: rest ->
                HL.IfJsTruthy(
                    withHasName withObj name,
                    HL.JsPropSet(HL.Var withObj, name, valueExpr),
                    loop rest)
        loop ctx.WithScopes

let private enterBreakable (ctx: LowerCtx) =
    let shift target = {
        BreakDepth = target.BreakDepth + 1
        ContinueDepth = target.ContinueDepth |> Option.map ((+) 1)
    }
    { ctx with Labels = ctx.Labels |> Map.map (fun _ target -> shift target) }

let private bindLabel name target (ctx: LowerCtx) =
    { ctx with Labels = Map.add name target ctx.Labels }

let mutable private asyncCapabilityCounter = 0

// A function this module *synthesizes* (the generator state machine's next/
// return/throw/@@iterator helpers) is a NEW function, not the source function it
// was rewritten out of, so it needs a FuncId of its own. FuncId is the function's
// identity: `canonicalFunctionName` turns it into the HL binder ident of an
// anonymous function, and two functions sharing one binder ident is a miscompile
// — CoreUniquify re-freshens only *source* binders (generated idents are assumed
// unique by construction), and ClosureConvert keys per-function state (capture
// layout, self-reference replacement, its rewrite cache) by ident.
//
// Allocated past every id the front end stamped on this program, so identity
// stays unique and deterministic across the rewrite. Same as the baseline's
// async rewrite does for the functions it synthesizes.
let mutable private nextSyntheticFuncId = ProgramFuncId

let private seedSyntheticFuncIds (program: Program) =
    let rec maxOfBody body =
        Traversal.collectChildFunctions body
        |> List.fold (fun acc fn -> max acc (max fn.FuncId (maxOfBody fn.Body))) ProgramFuncId
    nextSyntheticFuncId <- maxOfBody program.Body

let private freshSyntheticFuncId () =
    nextSyntheticFuncId <- nextSyntheticFuncId + 1
    nextSyntheticFuncId

let resetProcessLocalStateForTesting () =
    asyncCapabilityCounter <- 0
    tmpCounter <- 0
    nextSyntheticFuncId <- ProgramFuncId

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
    | LBigInt s -> builtin "js_bigint_from_string" [HL.Lit(HL.LString s)]

let private callThisArg = globalThis ()

type private GeneratorBranch =
    | GeneratorYield of Expr
    | GeneratorYieldStar of Expr
    | GeneratorReturn of Expr

let private freshJsName prefix =
    tmpCounter <- tmpCounter + 1
    sprintf "__jsir_%s%d" prefix tmpCounter

let private jsUndefinedExpr = ELiteral LUndefined
let private jsBoolExpr value = ELiteral(LBool value)
let private jsNumExpr value = ELiteral(LNumber(float value))
let private stateValueExpr stateName = ERead(EVar stateName, Named "value", false)
let private strictEqExpr a b = EBinary(Js.Lang.Ast.BinOp.StrictEq, a, b)

let private setStateStmt stateName value =
    SExpr(EWrite(EVar stateName, Named "value", jsNumExpr value, true))

let private assignNameStmt name value =
    SExpr(EAssign(EVar name, value))

let private iteratorResultExpr value doneValue =
    EObject [
        Named "value", value
        Named "done", jsBoolExpr doneValue
    ]

let private returnIteratorResult value doneValue =
    SReturn(Some(iteratorResultExpr value doneValue))

let private callMethodExpr receiver name args =
    ECall(ERead(receiver, Named name, false), Some receiver, args, CallKind.Method, false)

let private ordinaryFunction (fn: FuncDef) parameters body =
    {
        // A lowering-internal helper of `fn` (generator state machine). It is a
        // distinct function from `fn` and from its sibling helpers, so it gets a
        // distinct FuncId: nothing downstream re-uniquifies these binders.
        FuncId = freshSyntheticFuncId ()
        Name = None
        InferredName = None
        SelfBinding = None
        Kind = Ordinary
        Parameters = parameters
        RestParameter = None
        Body = body
        IsStrict = fn.IsStrict
    }

let private yieldValue = function
    | Some value -> value
    | None -> jsUndefinedExpr

let private tryCollectSequentialGeneratorBranches body =
    let branchOf = function
        | SExpr(EYield(_, value)) -> Some(GeneratorYield(yieldValue value))
        | SExpr(EYieldStar(_, value)) -> Some(GeneratorYieldStar value)
        | SBlock [SExpr(EYield(_, value))] -> Some(GeneratorYield(yieldValue value))
        | SBlock [SExpr(EYieldStar(_, value))] -> Some(GeneratorYieldStar value)
        | SReturn value -> Some(GeneratorReturn(value |> Option.defaultValue jsUndefinedExpr))
        | _ -> None
    let rec loop acc = function
        | [] -> Some(List.rev acc)
        | stmt :: rest ->
            match branchOf stmt with
            | Some(GeneratorReturn _ as branch) -> Some(List.rev (branch :: acc))
            | Some branch -> loop (branch :: acc) rest
            | None -> None
    loop [] body

let private buildGeneratorNextBody stateName branches =
    let doneState = 2147483647
    let doneReturn = [ returnIteratorResult jsUndefinedExpr true ]
    let rec build state branches =
        match branches with
        | [] -> doneReturn
        | GeneratorYield value :: rest ->
            let nextState = state + 1
            [ SIf(
                  strictEqExpr (stateValueExpr stateName) (jsNumExpr state),
                  [ setStateStmt stateName nextState
                    returnIteratorResult value false ],
                  Some(build nextState rest)) ]
        | GeneratorReturn value :: _ ->
            [ SIf(
                  strictEqExpr (stateValueExpr stateName) (jsNumExpr state),
                  [ setStateStmt stateName doneState
                    returnIteratorResult value true ],
                  Some doneReturn) ]
        | GeneratorYieldStar iterable :: rest ->
            let initState = state
            let activeState = state + 1
            let nextState = state + 2
            let delegateName = freshJsName "yieldStarIter"
            let stepName = freshJsName "yieldStarStep"
            [ SIf(
                  strictEqExpr (stateValueExpr stateName) (jsNumExpr initState),
                  [ assignNameStmt delegateName iterable
                    setStateStmt stateName activeState ],
                  None)
              SIf(
                  strictEqExpr (stateValueExpr stateName) (jsNumExpr activeState),
                  [ SVarDecl [
                        { Name = stepName
                          Kind = Var
                          Value = Some(callMethodExpr (EVar delegateName) "next" [])
                          FrameOrigin = None }
                    ]
                    SIf(
                        ERead(EVar stepName, Named "done", false),
                        [ setStateStmt stateName nextState ],
                        Some [ returnIteratorResult (ERead(EVar stepName, Named "value", false)) false ]) ],
                  None) ]
            @ build nextState rest
    build 0 branches

let private tryLowerGeneratorTryCatch (fn: FuncDef) stateName =
    match fn.Body with
    | [ STry([ SExpr(EYield(_, firstYield)) ], Some catchClause, None) ] ->
        match catchClause.Binding, catchClause.Body with
        | Some catchName, [ SExpr(EYield(_, catchYield)) ] ->
            let throwName = freshJsName "genThrow"
            let nextFn =
                ordinaryFunction fn [] [
                    SIf(
                        strictEqExpr (stateValueExpr stateName) (jsNumExpr 0),
                        [ setStateStmt stateName 1
                          returnIteratorResult (yieldValue firstYield) false ],
                        Some [ returnIteratorResult jsUndefinedExpr true ])
                ]
            let throwFn =
                ordinaryFunction fn [throwName] [
                    SIf(
                        strictEqExpr (stateValueExpr stateName) (jsNumExpr 1),
                        [ assignNameStmt catchName (EVar throwName)
                          setStateStmt stateName 2
                          returnIteratorResult (yieldValue catchYield) false ],
                        Some [
                            setStateStmt stateName 2147483647
                            returnIteratorResult (EVar throwName) true
                        ])
                ]
            Some(nextFn, throwFn, [ catchName ])
        | _ ->
            None
    | _ ->
        None

let private rewriteGeneratorFunction (fn: FuncDef) =
    let stateName = freshJsName "genState"
    let returnName = freshJsName "genReturn"
    let iteratorIdentityFn =
        ordinaryFunction fn [] [ SReturn(Some EThis) ]
    let returnFn =
        ordinaryFunction fn [returnName] [
            setStateStmt stateName 2147483647
            returnIteratorResult (EVar returnName) true
        ]
    let nextFn, throwFn, extraVars =
        match tryLowerGeneratorTryCatch fn stateName with
        | Some(nextFn, throwFn, extraVars) ->
            nextFn, throwFn, extraVars
        | None ->
            match tryCollectSequentialGeneratorBranches fn.Body with
            | Some branches ->
                let throwName = freshJsName "genThrow"
                let nextFn = ordinaryFunction fn [] (buildGeneratorNextBody stateName branches)
                let throwFn =
                    ordinaryFunction fn [throwName] [
                        setStateStmt stateName 2147483647
                        returnIteratorResult (EVar throwName) true
                    ]
                nextFn, throwFn, []
            | None ->
                unsupported "unsupported generator body shape in JsIR->HL: name=%A bodyLen=%d" fn.Name fn.Body.Length
    let stateDecl =
        { Name = stateName
          Kind = Var
          Value = Some(EObject [ Named "value", jsNumExpr 0 ])
          FrameOrigin = None }
    let extraDecls =
        extraVars
        |> List.map (fun name ->
            { Name = name
              Kind = Var
              Value = None
              FrameOrigin = None })
    let iterator =
        EObject [
            Named "next", EFunction nextFn
            Named "return", EFunction returnFn
            Named "throw", EFunction throwFn
            Named "@@1", EFunction iteratorIdentityFn
        ]
    { fn with
        Kind = Ordinary
        Body =
            [ SVarDecl (stateDecl :: extraDecls)
              SReturn(Some iterator) ] }

let rec private lowerExpr (ctx: LowerCtx) (expr: Expr) : HL.Expr =
    match expr with
    | ELiteral lit -> lowerLiteral lit
    | EVar name -> lowerNameRead ctx name
    | EThis -> HL.Var(id "this")
    | EGlobalThis -> globalThis ()
    | EObject props ->
        let objId = fresh "obj"
        let writes =
            props
            |> List.map (fun (k, v) ->
                match k with
                | Named name -> HL.JsPropSet(HL.Var objId, name, lowerExpr ctx v)
                | Computed key -> HL.JsPropSetDyn(HL.Var objId, lowerExpr ctx key, lowerExpr ctx v)
                | Private pid -> HL.JsPropSetDyn(HL.Var objId, HL.Lit(HL.LFloat(float pid)), lowerExpr ctx v))
        HL.Let([objId], builtin "obj_create" [HL.Lit HL.LNull], HL.seqList (writes @ [HL.Var objId]))
    | EArray items ->
        HL.JsNewArray(items |> List.map (lowerExpr ctx))
    | EFunction fn ->
        lowerFuncDef ctx fn
    // A non-optional property read requires the receiver to be object-coercible:
    // a read on null/undefined throws a TypeError (RequireObjectCoercible). The
    // coercible builtin performs that check and then the ordinary get, so the
    // HL/CPS tier matches the baseline read words. Optional (`?.`) reads keep the
    // plain get, which yields undefined on a nullish receiver.
    | ERead(baseExpr, Named name, false) ->
        builtin "obj_get_val_coercible" [lowerExpr ctx baseExpr; HL.Lit(HL.LString name)]
    | ERead(baseExpr, Named name, _) ->
        HL.JsPropGet(lowerExpr ctx baseExpr, name)
    | ERead(baseExpr, Computed key, false) ->
        builtin "obj_get_val_coercible" [lowerExpr ctx baseExpr; lowerExpr ctx key]
    | ERead(baseExpr, Computed key, _) ->
        HL.JsPropGetDyn(lowerExpr ctx baseExpr, lowerExpr ctx key)
    | ERead(baseExpr, Private pid, false) ->
        builtin "obj_get_val_coercible" [lowerExpr ctx baseExpr; HL.Lit(HL.LFloat(float pid))]
    | ERead(baseExpr, Private pid, _) ->
        HL.JsPropGetDyn(lowerExpr ctx baseExpr, HL.Lit(HL.LFloat(float pid)))
    | EWrite(baseExpr, Named name, value, _) ->
        HL.JsPropSet(lowerExpr ctx baseExpr, name, lowerExpr ctx value)
    | EWrite(baseExpr, Computed key, value, _) ->
        HL.JsPropSetDyn(lowerExpr ctx baseExpr, lowerExpr ctx key, lowerExpr ctx value)
    | EWrite(baseExpr, Private pid, value, _) ->
        HL.JsPropSetDyn(lowerExpr ctx baseExpr, HL.Lit(HL.LFloat(float pid)), lowerExpr ctx value)
    | EDelete(baseExpr, Named name) ->
        builtin "obj_delete_by_name" [lowerExpr ctx baseExpr; HL.Lit(HL.LString name)]
    | EDelete(baseExpr, Computed key) ->
        builtin "obj_delete_by_key" [lowerExpr ctx baseExpr; lowerExpr ctx key]
    | EDelete(baseExpr, Private pid) ->
        builtin "obj_delete_by_key" [lowerExpr ctx baseExpr; HL.Lit(HL.LFloat(float pid))]
    | ECall(target, thisArg, args, kind, _) ->
        lowerCall ctx target thisArg args kind
    | EBuiltinCall(name, args) ->
        builtin name (args |> List.map (lowerExpr ctx))
    | EAwait(siteId, inner) ->
        match ctx.AsyncPromise with
        // The siteId stamped on the JsIR node IS the suspension point's identity.
        // It rides the HL node down to the CPS frame-metadata boundary; nothing
        // re-derives it from a name or a walk-order counter.
        | Some asyncPromise ->
            let site: HL.AwaitPoint = { AsyncPromise = asyncPromise; SiteId = siteId }
            HL.Await(lowerExpr ctx inner, site)
        | None -> unsupported "await outside async function reached JsIRToHL"
    | EYield _ ->
        unsupported "yield outside JsIR generator state-machine lowering"
    | EYieldStar _ ->
        unsupported "yield* outside JsIR generator state-machine lowering"
    | EUnary(op, inner) ->
        lowerUnary ctx op inner
    | EBinary(op, a, b) ->
        lowerBinary ctx op a b
    | EConditional(c, t, e) ->
        HL.IfJsTruthy(lowerExpr ctx c, lowerExpr ctx t, lowerExpr ctx e)
    | EAssign(EVar name, rhs) ->
        let valueTmp = fresh "assign"
        HL.Let([valueTmp], lowerExpr ctx rhs, lowerNameWriteValue ctx name (HL.Var valueTmp))
    | EAssign(lhs, rhs) ->
        lowerAssignTargetExpr ctx lhs rhs
    | ESequence items ->
        items |> List.map (lowerExpr ctx) |> HL.seqList
    | ETypeOf inner ->
        HL.JsOp(Js.IR.Types.JsTypeOf, [lowerExpr ctx inner])
    | EInstanceOf(a, b) ->
        builtin "js_instanceof" [lowerExpr ctx a; lowerExpr ctx b]
    | EIn(a, b) ->
        builtin "js_in" [lowerExpr ctx a; lowerExpr ctx b]

and private lowerAssignTargetExpr ctx lhs rhs =
    let valueTmp = fresh "assign"
    HL.Let([valueTmp], lowerExpr ctx rhs, lowerAssignTargetValue ctx lhs (HL.Var valueTmp))

and private lowerAssignTargetValue ctx lhs valueExpr =
    match lhs with
    | EVar name ->
        lowerNameWriteValue ctx name valueExpr
    | ERead(baseExpr, Named name, _) ->
        let objTmp = fresh "assignObj"
        HL.Let([objTmp], lowerExpr ctx baseExpr, HL.JsPropSet(HL.Var objTmp, name, valueExpr))
    | ERead(baseExpr, Computed key, _) ->
        let objTmp = fresh "assignObj"
        let keyTmp = fresh "assignKey"
        HL.Let(
            [objTmp],
            lowerExpr ctx baseExpr,
            HL.Let([keyTmp], lowerExpr ctx key, HL.JsPropSetDyn(HL.Var objTmp, HL.Var keyTmp, valueExpr)))
    | ERead(baseExpr, Private pid, _) ->
        let objTmp = fresh "assignObj"
        HL.Let(
            [objTmp],
            lowerExpr ctx baseExpr,
            HL.JsPropSetDyn(HL.Var objTmp, HL.Lit(HL.LFloat(float pid)), valueExpr))
    | _ ->
        unsupported "unsupported assignment target in JsIR->HL: %A" lhs

and private lowerCall ctx target thisArg args kind =
    let argExprs = args |> List.map (lowerExpr ctx)
    match kind, target, thisArg with
    | CallKind.Construct, _, _ ->
        let ctorTmp = fresh "ctor"
        let argsTmp = fresh "ctorArgs"
        let ctorExpr = lowerExpr ctx target
        HL.Let(
            [ctorTmp],
            ctorExpr,
                HL.Let(
                    [argsTmp],
                    HL.JsNewArray argExprs,
                    builtin "js_construct_apply" [HL.Var ctorTmp; HL.Var argsTmp; HL.Lit HL.LUndefined]))
    | _ ->
        let calleeId = fresh "callee"
        let thisId = fresh "thisArg"
        let effectiveThisArg =
            match kind, target, thisArg with
            | CallKind.Method, ERead(baseExpr, _, _), None -> Some baseExpr
            | _ -> thisArg
        let calleeExpr = lowerExpr ctx target
        let thisExpr =
            match kind, effectiveThisArg with
            | CallKind.Method, Some thisExpr -> lowerExpr ctx thisExpr
            | CallKind.Plain, None ->
                match target, ctx.WithScopes with
                | EVar name, _ :: _ when not (isLexical ctx name) ->
                    let rec loop = function
                        | [] -> callThisArg
                        | withObj :: rest ->
                            HL.IfJsTruthy(withHasName withObj name, HL.Var withObj, loop rest)
                    loop ctx.WithScopes
                | _ -> callThisArg
            | _, Some thisExpr -> lowerExpr ctx thisExpr
            | _ -> callThisArg
        // Calls go through the runtime's generic fn_apply:
        // it dispatches BOTH compiled closures and native builtin methods with
        // the correct this/args separation. A direct HL.JsCall(callee, this::args)
        // is only honored by compiled JS closures — native method adapters read
        // user args from the arg window and would see `this` as arg0 (observed:
        // Object.assign treating `Object` itself as the copy target).
        let argsId = fresh "callArgs"
        HL.Let(
            [calleeId],
            calleeExpr,
            HL.Let(
                [thisId],
                thisExpr,
                HL.Let(
                    [argsId],
                    HL.JsNewArray argExprs,
                    builtin "fn_apply" [HL.Var calleeId; HL.Var thisId; HL.Var argsId])))

and private lowerUnary ctx op inner =
    let e = lowerExpr ctx inner
    let one = HL.Const((1L <<< 3) ||| 1L)
    let emitPrePostIncDec (isPre: bool) (isInc: bool) =
        let jsOp = if isInc then Js.IR.Types.JsAdd else Js.IR.Types.JsSub
        let oldVal = fresh "old"
        let numVal = fresh "num"
        let newVal = fresh "new"
        let computeNew =
            [ HL.Set(numVal, builtin "to_number" [HL.Var oldVal])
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
                let objTmp = fresh "global"
                HL.Let(
                    [objTmp],
                    globalThis (),
                    HL.Let(
                        [oldVal],
                        HL.JsPropGet(HL.Var objTmp, name),
                        HL.seqList (
                            computeNew @
                            [ HL.JsPropSet(HL.Var objTmp, name, HL.Var newVal)
                              if isPre then HL.Var newVal else HL.Var oldVal ])))
        | ERead(baseExpr, Named name, _) ->
            let objTmp = fresh "obj"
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
            let objTmp = fresh "obj"
            let keyTmp = fresh "key"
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
            let objTmp = fresh "obj"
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
    | Js.Lang.Ast.UnaryOp.Pos -> builtin "to_number" [e]
    | Js.Lang.Ast.UnaryOp.BitNot -> builtin "js_bitnot" [e]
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
    | Js.Lang.Ast.BinOp.Exp -> builtin "math_pow" [l; r]
    | Js.Lang.Ast.BinOp.Eq -> HL.JsOp(Js.IR.Types.JsEq, [l; r])
    | Js.Lang.Ast.BinOp.Ne -> HL.JsOp(Js.IR.Types.JsNe, [l; r])
    | Js.Lang.Ast.BinOp.StrictEq -> HL.JsOp(Js.IR.Types.JsStrictEq, [l; r])
    | Js.Lang.Ast.BinOp.StrictNe -> HL.JsOp(Js.IR.Types.JsStrictNe, [l; r])
    | Js.Lang.Ast.BinOp.Lt -> HL.JsOp(Js.IR.Types.JsLt, [l; r])
    | Js.Lang.Ast.BinOp.Le -> HL.JsOp(Js.IR.Types.JsLe, [l; r])
    | Js.Lang.Ast.BinOp.Gt -> HL.JsOp(Js.IR.Types.JsGt, [l; r])
    | Js.Lang.Ast.BinOp.Ge -> HL.JsOp(Js.IR.Types.JsGe, [l; r])
    | Js.Lang.Ast.BinOp.BitAnd -> builtin "js_bitand" [l; r]
    | Js.Lang.Ast.BinOp.BitOr -> builtin "js_bitor" [l; r]
    | Js.Lang.Ast.BinOp.BitXor -> builtin "js_bitxor" [l; r]
    | Js.Lang.Ast.BinOp.Shl -> builtin "js_shl" [l; r]
    | Js.Lang.Ast.BinOp.Shr -> builtin "js_shr" [l; r]
    | Js.Lang.Ast.BinOp.UShr -> builtin "js_ushr" [l; r]
    | Js.Lang.Ast.BinOp.And -> HL.JsOp(Js.IR.Types.JsAnd, [l; r])
    | Js.Lang.Ast.BinOp.Or -> HL.JsOp(Js.IR.Types.JsOr, [l; r])
    | Js.Lang.Ast.BinOp.NullCoalesce -> HL.JsOp(Js.IR.Types.JsNullCoalesce, [l; r])
    | Js.Lang.Ast.BinOp.In -> builtin "js_in" [l; r]
    | Js.Lang.Ast.BinOp.InstanceOf -> builtin "js_instanceof" [l; r]

and private lowerFuncDef (ctx: LowerCtx) (fn: FuncDef) =
    let fn =
        if fn.Kind = Generator then rewriteGeneratorFunction fn
        else fn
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
        WithScopes = ctx.WithScopes
    }
    let bodyExpr0 = lowerStmtList bodyCtx fn.Body
    let bodyExpr =
        match asyncCapability with
        | Some(asyncPromiseId, asyncResolveId, asyncRejectId) ->
            let capId = fresh "asyncCap"
            let promiseCtor = if isLexical bodyCtx "Promise" then HL.Var(id "Promise") else globalRead "Promise"
            HL.Let(
                [capId],
                HL.JsCall(HL.JsPropGet(promiseCtor, "withResolvers"), [promiseCtor]),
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
        // The anonymous-function label is the canonical JsIR name (FuncId based),
        // so the CPS tier names the same function the baseline does.
        //
        // `fn.InferredName` is deliberately NOT consulted here. On this tier a
        // function's JS-visible name IS its Ident — LowerToLowIR.funcJsNames reads
        // the *source* namespace of the ident and nothing else — so honouring the
        // inferred name would mean handing the function a source ident, which (this
        // being a LetRec) would also bind that name recursively over its body.
        // SetFunctionName does no such binding, so that would shadow a real variable
        // to buy a name. It would buy nothing anyway: this pipeline currently drops
        // every function name, `function decl() {}` included (measured: `fn.name` is
        // undefined for declarations too under JS_JSIR_HL_FRONTEND=1). Giving the
        // CPS tier working names is a separate fix, below HL, and when it lands the
        // inferred name is already on the FuncDef node waiting for it.
        let anonName = gen (Js.Compile.JsIRFrameState.canonicalFunctionName fn)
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
            HL.JsCall(HL.Var asyncResolve, [HL.Lit HL.LUndefined; HL.Lit HL.LUndefined]),
            HL.Return [HL.Var asyncPromise])
    | _ ->
        HL.Lit HL.LUndefined

and private lowerReturnValue (ctx: LowerCtx) (valueExpr: HL.Expr) =
    let valueId = fresh "ret"
    match ctx.AsyncPromise, ctx.AsyncResolve with
    | Some asyncPromise, Some asyncResolve ->
        HL.Let(
            [valueId],
            valueExpr,
            HL.Seq(
                HL.JsCall(HL.Var asyncResolve, [HL.Lit HL.LUndefined; HL.Var valueId]),
                HL.Return [HL.Var asyncPromise]))
    | _ ->
        HL.Let([valueId], valueExpr, HL.Return([HL.Var valueId]))

and private lowerReturnExpr (ctx: LowerCtx) (expr: Expr) =
    lowerReturnValue ctx (lowerExpr ctx expr)

and private lowerReturnWithFinalizer (ctx: LowerCtx) (finalizer: HL.Expr) (value: Expr option) =
    let valueId = fresh "ret_finally"
    let valueExpr = value |> Option.map (lowerExpr ctx) |> Option.defaultValue (HL.Lit HL.LUndefined)
    HL.Let([valueId], valueExpr, HL.Seq(finalizer, lowerReturnValue ctx (HL.Var valueId)))

and private lowerThrowWithFinalizer (ctx: LowerCtx) (finalizer: HL.Expr) (expr: Expr) =
    let valueId = fresh "throw_finally"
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
        let lastExpr =
            match lastStmt with
            | SExpr expr -> lowerReturnExpr ctx expr
            | other -> lowerStmtInto ctx other (HL.Lit HL.LUndefined)
        // Thread the real continuation through each statement so binding forms
        // (SVarDecl/SFunctionDecl Lets) scope over the statements that follow.
        // Lowering each statement against a dummy Undefined continuation and
        // concatenating leaves every Let with an empty body and later reads unbound.
        restRev |> List.fold (fun rest stmt -> lowerStmtInto ctx stmt rest) lastExpr

and private lowerLoopExpr (ctx: LowerCtx) (labelName: string option) kind init cond step body =
    let one = HL.Const((1L <<< 3) ||| 1L)
    let loopCtx =
        let entered = enterBreakable ctx
        match labelName with
        | Some name -> bindLabel name { BreakDepth = 0; ContinueDepth = Some 0 } entered
        | None -> entered
    let bodyExpr = lowerStmtListNested loopCtx body
    // The init statement's bindings (e.g. SVarDecl Lets) must scope over the
    // loop condition/step/body, so the loop is lowered INTO the init statement's
    // continuation rather than sequenced after an init lowered against Undefined.
    let withInit (loopExpr: HL.Expr) =
        match init with
        | Some stmt -> lowerStmtInto ctx stmt loopExpr
        | None -> loopExpr
    let stepExpr = step |> Option.map (lowerExpr ctx) |> Option.defaultValue (HL.Lit HL.LUndefined)
    let branchOnLoopCond thn els =
        match cond with
        | Some condAst -> HL.IfJsTruthy(lowerExpr ctx condAst, thn, els)
        | None -> HL.IfRawBool(HL.Lit(HL.LInt 1L), thn, els)
    match kind with
    | IterationKind.While
    | IterationKind.For ->
        withInit (
            HL.Loop(
                branchOnLoopCond
                    (HL.seqList [bodyExpr; stepExpr; HL.Continue 0])
                    (HL.Break(0, []))))
    | IterationKind.DoWhile ->
        withInit (
            HL.Loop(
                HL.seqList [
                    bodyExpr
                    branchOnLoopCond (HL.seqList [stepExpr; HL.Continue 0]) (HL.Break(0, []))
                ]))
    | IterationKind.ForIn
    | IterationKind.ForOf ->
        let loopTargetOpt, declaredLoopNameOpt =
            match init with
            | Some (SVarDecl [{ Name = name; Value = None }]) -> Some(EVar name), Some name
            | Some (SExpr target) -> Some target, None
            | _ -> None, None
        match loopTargetOpt, cond with
        | Some loopTarget, Some sourceExpr ->
            let itemsTmp = fresh "iterItems"
            let lenTmp = fresh "iterLen"
            let idxTmp = fresh "iterIdx"
            let valueTmp = fresh "iterValue"
            let helperName =
                match kind with
                | IterationKind.ForIn -> "forInKeysIter"
                | IterationKind.ForOf -> "forOfIter"
                | _ -> failwith "unreachable"
            let helperCall = HL.JsCall(HL.Var(id helperName), [lowerExpr ctx sourceExpr])
            let loopValueExpr = HL.JsPropGetDyn(HL.Var itemsTmp, HL.Var idxTmp)
            let loopExpr =
                HL.Let(
                    [itemsTmp],
                    helperCall,
                    HL.Let(
                        [lenTmp],
                        HL.JsPropGet(HL.Var itemsTmp, "length"),
                        HL.Let(
                            [idxTmp],
                            HL.Const((0L <<< 3) ||| 1L),
                            HL.Let(
                                [valueTmp],
                                HL.Lit HL.LUndefined,
                                HL.Loop(
                                    HL.IfJsBool(
                                        HL.JsOp(Js.IR.Types.JsLt, [HL.Var idxTmp; HL.Var lenTmp]),
                                        HL.seqList [
                                            HL.Set(valueTmp, loopValueExpr)
                                            lowerAssignTargetValue ctx loopTarget (HL.Var valueTmp)
                                            bodyExpr
                                            HL.Set(idxTmp, HL.JsOp(Js.IR.Types.JsAdd, [HL.Var idxTmp; one]))
                                            HL.Continue 0
                                        ],
                                        HL.Break(0, [])))))))
            match declaredLoopNameOpt with
            | Some name -> HL.Let([id name], HL.Lit HL.LUndefined, loopExpr)
            | None -> loopExpr
        | _ ->
            unsupported "loops are not yet supported in JsIR->HL: kind=%A init=%A cond=%A step=%A bodyLen=%d" kind init cond step body.Length

and private lowerStmtInto (ctx: LowerCtx) (stmt: Stmt) (rest: HL.Expr) =
    match stmt with
    | SExpr expr ->
        HL.Seq(lowerExpr ctx expr, rest)
    | SBlock body ->
        HL.Seq(lowerStmtListNested ctx body, rest)
    | SVarDecl decls ->
        // Names in ScopeNames are lexical (function/block scope) → HL.Let.
        // Names NOT in ScopeNames are program-scope vars → globalThis properties
        // (JS semantics). Binding them as Lets breaks
        // closures created in the initializer that reference the name (capture
        // before definition) and diverges from `globalThis.x === x`.
        decls
        |> List.rev
        |> List.fold (fun body decl ->
            let valueExpr = decl.Value |> Option.map (lowerExpr ctx) |> Option.defaultValue (HL.Lit HL.LUndefined)
            if isLexical ctx decl.Name then
                FrameState.preseed (id decl.Name) (decl.FrameOrigin |> Option.defaultValue (FrameState.FrameLocal decl.Name))
                HL.Let([id decl.Name], valueExpr, body)
            else
                HL.Seq(HL.JsPropSet(globalThis (), decl.Name, valueExpr), body)) rest
    | SFunctionDecl(name, fn) ->
        if isLexical ctx name then
            FrameState.preseed (id name) (FrameState.FrameLocal name)
            HL.Let([id name], lowerFuncDef ctx fn, rest)
        else
            HL.Seq(HL.JsPropSet(globalThis (), name, lowerFuncDef ctx fn), rest)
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
        let switchTmp = fresh "switch"
        let matchIdx = fresh "midx"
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
    | SWith(scopeExpr, body) ->
        let withObj = fresh "withObj"
        let withCtx = { ctx with WithScopes = withObj :: ctx.WithScopes }
        HL.Seq(HL.Let([withObj], lowerExpr ctx scopeExpr, lowerStmtListNested withCtx body), rest)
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
        | EAwait(_, inner)
        | EYieldStar(_, inner)
        | ETypeOf inner
        | EUnary(_, inner) -> expr acc inner
        | EYield(_, inner) -> inner |> Option.map (expr acc) |> Option.defaultValue acc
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
        | EAwait(_, inner)
        | EYieldStar(_, inner)
        | ETypeOf inner
        | EUnary(_, inner) -> expr acc inner
        | EYield(_, inner) -> inner |> Option.map (expr acc) |> Option.defaultValue acc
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

let compileProgramWithOptions (options: CompileOptions) (program: Program) : HL.Module =
    tmpCounter <- 0
    seedSyntheticFuncIds program
    // JsIR name reads are already lowered as live globalThis property reads
    // unless the name is lexical. There is no managed-global constant map
    // here, so AllowGlobalConstFold has no equivalent site.
    let _allowGlobalConstFold = options.AllowGlobalConstFold
    let _preferBuiltinNamedGet = options.PreferBuiltinNamedGet
    // Program-scope declarations are NOT lexical: top-level vars/functions live
    // on globalThis (matching JS semantics). Only
    // globalThis/this are pre-bound locals of main.
    let topScope =
        Set.empty
        |> Set.add "globalThis"
        |> Set.add "this"
    let ctx = {
        emptyCtx with
            MutableLocals = collectMutableLocals program.Body
            ScopeNames = topScope
    }
    let mainBody = lowerStmtListWithTopLevelReturn ctx program.Body
    { HL.Main =
        HL.Let([id "globalThis"], globalThis (),
            HL.Let([id "this"], globalThis (), mainBody)) }
    |> requireJavaScriptHighLangModule "js-ir-to-highlang"

let compileProgram (program: Program) : HL.Module =
    compileProgramWithOptions defaultCompileOptions program
