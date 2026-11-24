module Js.Compile.JsAstToJsIR

module AST = Js.Lang.Ast
module JIR = Js.Compile.JsIR
open System.Collections.Generic

exception UnsupportedJsIrLowering of string

let private unsupported fmt =
    Printf.ksprintf (UnsupportedJsIrLowering >> raise) fmt

let mutable private nextSyntheticId = 0

/// Per-program identity counters. Reset at the start of every `compileProgram`,
/// so the same AST always yields the same dense FuncIds and site ids. These are
/// the only identities OSR/tier-up is allowed to use: nothing downstream
/// re-derives them from walk order, names, or reference tables.
let mutable private nextFuncId = JIR.ProgramFuncId
let mutable private nextSiteId = 0

let resetProcessLocalStateForTesting () =
    nextSyntheticId <- 0
    nextFuncId <- JIR.ProgramFuncId
    nextSiteId <- 0

let private freshFuncId () =
    nextFuncId <- nextFuncId + 1
    nextFuncId

let private freshSiteId () =
    nextSiteId <- nextSiteId + 1
    nextSiteId

let private freshSynthetic prefix =
    let id = nextSyntheticId
    nextSyntheticId <- nextSyntheticId + 1
    sprintf "$bc$%s%d" prefix id

let private hasUseStrict (body: AST.Stmt list) =
    body
    |> List.takeWhile (function AST.SExpr(AST.EString _) -> true | _ -> false)
    |> List.exists (function AST.SExpr(AST.EString "use strict") -> true | _ -> false)

let private splitParameters (parameters: string list) =
    let rest =
        parameters
        |> List.tryPick (fun p -> if p.StartsWith("...") then Some(p.Substring(3)) else None)
    let positional =
        parameters
        |> List.choose (fun p -> if p.StartsWith("...") then None else Some p)
    positional, rest

let private stripRestPrefix (p: string) =
    if p.StartsWith("...") then p.Substring(3) else p

type private LowerScope = {
    Bound: Set<string>
    Lexical: Map<string, string>
    ThisAlias: string option
    InArrow: bool
    IsStrict: bool
    SyntheticVars: ResizeArray<string>
}

let private sanitizeSyntheticPart (name: string) =
    name
    |> Seq.map (fun ch -> if System.Char.IsLetterOrDigit ch || ch = '_' then ch else '_')
    |> System.String.Concat

let private freshLexicalName name =
    freshSynthetic ("lex_" + sanitizeSyntheticPart name + "_")

let private resolveLocalName (scope: LowerScope) (name: string) =
    match Map.tryFind name scope.Lexical with
    | Some renamed -> Some renamed
    | None ->
        if Set.contains name scope.Bound then Some name else None

let private bindName (scope: LowerScope) (name: string) =
    resolveLocalName scope name |> Option.defaultValue name

let private withLexicalBindings (names: seq<string>) (scope: LowerScope) =
    let mutable lexical = scope.Lexical
    let mutable bound = scope.Bound
    for name in names do
        let renamed = freshLexicalName name
        lexical <- Map.add name renamed lexical
        bound <- Set.add renamed bound
    { scope with Bound = bound; Lexical = lexical }

let private freshSyntheticVar (scope: LowerScope) prefix =
    let name = freshSynthetic prefix
    scope.SyntheticVars.Add name
    name

let private prependSyntheticVarDecls (synthetics: ResizeArray<string>) body =
    if synthetics.Count = 0 then
        body
    else
        let decls =
            synthetics
            |> Seq.distinct
            |> Seq.map (fun name ->
                ({ Name = name
                   Kind = JIR.BindingKind.Var
                   Value = None }: JIR.VarInit))
            |> Seq.toList
        JIR.SVarDecl decls :: body

// A this-reference matters below a lexical arrow or an expression for
// which this lowering establishes an implicit receiver capture. Ordinary
// functions stop either search. List cursors keep the query short-circuiting.
type private CaptureFrame =
    | Expr of bool * AST.Expr
    | Stmt of bool * AST.Stmt
    | Exprs of bool * AST.Expr list
    | Stmts of bool * AST.Stmt list
    | Props of bool * (AST.PropKey * AST.Expr) list
    | Cases of bool * AST.SwitchCase list

let private bodyNeedsArrowThisCapture body =
    let work = Stack<CaptureFrame>()
    let push f = work.Push f
    let irrelevant = function
        | AST.ENumber _ | AST.EString _ | AST.EBool _ | AST.ENull | AST.EUndefined | AST.EVar _
        | AST.ERegex _ | AST.EPrivateSymbol _ | AST.EIntrinsic _
        | AST.EFunction _ | AST.EAsyncFunction _ | AST.EGeneratorFunction _ -> true
        | _ -> false
    let expr d x =
        let mutable current = x
        let mutable scanning = true
        while scanning do
            match current with
            | AST.EBinary(_,a,b) | AST.EAssign(a,b) | AST.EIndex(a,b) | AST.ECompoundAssign(_,a,b) ->
                if not (irrelevant b) then push (Expr(d,b))
                current <- a
            | AST.EUnary(_,a) | AST.EProperty(a,_) | AST.ESpread a | AST.EAwait a | AST.EYield a | AST.EYieldStar a -> current <- a
            | _ ->
                if not (irrelevant current) then push (Expr(d,current))
                scanning <- false
    let stmt d x = push (Stmt(d,x))
    let exprs d xs = if not (List.isEmpty xs) then push (Exprs(d,xs))
    let stmts d xs = if not (List.isEmpty xs) then push (Stmts(d,xs))
    let spread xs = List.exists (function AST.ESpread _ -> true | _ -> false) xs
    let mutable found = false
    stmts false body
    while not found && work.Count > 0 do
        match work.Pop() with
        | Stmts(d,h::t) -> stmts d t; stmt d h
        | Exprs(d,h::t) -> exprs d t; expr d h
        | Props(d,(k,v)::t) ->
            if not t.IsEmpty then push (Props(d,t))
            expr d v
            match k with AST.PropExpr e -> expr d e | _ -> ()
        | Cases(d,c::t) ->
            if not t.IsEmpty then push (Cases(d,t))
            stmts d c.Body
            Option.iter (expr d) c.Test
        | Expr(d,x) ->
            match x with
            | AST.EThis -> found <- d
            | AST.EArrowFunction(_,b) | AST.EAsyncArrowFunction(_,b) -> stmts true b
            | AST.EBinary _ | AST.EAssign _ | AST.EIndex _ | AST.ECompoundAssign _
            | AST.EUnary _ | AST.EProperty _ | AST.ESpread _ | AST.EAwait _ | AST.EYield _ | AST.EYieldStar _ -> expr d x
            | AST.ECall(fn,args) ->
                let capture = d || spread args
                exprs capture args; expr capture fn
            | AST.ENew(fn,args) -> exprs (d || spread args) args; expr d fn
            | AST.EObject props ->
                let capture = d || (props |> List.exists (function (AST.PropSpread | AST.PropGetter _ | AST.PropSetter _),_ -> true | _ -> false))
                push (Props(capture,props))
            | AST.EArray xs -> exprs (d || spread xs) xs
            | AST.EComma xs | AST.EBuiltinCall(_,xs) | AST.ETemplateLiteral(_,xs) -> exprs d xs
            | AST.ETernary(c,t,f) -> expr d f; expr d t; expr d c
            | _ -> ()
        | Stmt(d,x) ->
            match x with
            | AST.SVar(_,v) | AST.SLet(_,v) | AST.SReturn v -> Option.iter (expr d) v
            | AST.SConst(_,v) | AST.SSyntheticDecl(_,v) | AST.SExpr v | AST.SThrow v | AST.SExportDefault v -> expr d v
            | AST.SBlock b | AST.SSeq b -> stmts d b
            | AST.SWith(v,b) -> stmts d b; expr d v
            | AST.SIf(c,t,f) -> Option.iter (stmt d) f; stmt d t; expr d c
            | AST.SWhile(c,b) | AST.SForIn(_,c,b) | AST.SForOf(_,c,b) -> stmt d b; expr d c
            | AST.SDoWhile(b,c) -> expr d c; stmt d b
            | AST.SFor(i,c,p,b) -> stmt d b; Option.iter (expr d) p; Option.iter (expr d) c; Option.iter (stmt d) i
            | AST.STry(b,_,h,f) -> Option.iter (stmts d) f; stmts d h; stmts d b
            | AST.SSwitch(e,cs) -> push (Cases(d,cs)); expr d e
            | AST.SExport(AST.ExportDecl b) | AST.SLabel(_,b) -> stmt d b
            | _ -> ()
        | _ -> ()
    found

// SSeq is transparent at a statement-list boundary (unlike SBlock).
let private sequenceLeaves stmts = seq {
    let pending = Stack<AST.Stmt list>()
    let mutable current = stmts
    while not (List.isEmpty current) || pending.Count > 0 do
        match current with
        | [] -> current <- pending.Pop()
        | AST.SSeq b::rest ->
            if not (List.isEmpty rest) then pending.Push rest
            current <- b
        | h::rest -> current <- rest; yield h
}

let private lexicalNamesInStmtList stmts =
    sequenceLeaves stmts
    |> Seq.choose (function AST.SLet(n,_) | AST.SConst(n,_) | AST.SSyntheticDecl(n,_) -> Some n | _ -> None)
    |> Seq.distinct |> Seq.toList

let private scriptLexicalDecls stmts =
    sequenceLeaves stmts
    |> Seq.choose (function
        | AST.SLet(n,_) -> Some(n,JIR.BindingKind.Let)
        | AST.SConst(n,_) -> Some(n,JIR.BindingKind.Const)
        | _ -> None)
    |> Seq.toList

let private syntheticNamesInStmtList stmts =
    sequenceLeaves stmts |> Seq.choose (function AST.SSyntheticDecl(n,_) -> Some n | _ -> None) |> Seq.distinct

let private collectFunctionScopedNamesInBody (stmts: AST.Stmt list) : Set<string> =
    let names = ResizeArray<string>()
    let add name = names.Add(name)
    let pending = Stack<AST.Stmt>()
    let walkStmt s = pending.Push s
    List.iter walkStmt stmts
    while pending.Count <> 0 do
        match pending.Pop() with
        | AST.SVar(name, _) -> add name
        | AST.SFunction(name, _, _)
        | AST.SAsyncFunction(name, _, _)
        | AST.SGeneratorFunction(name, _, _) -> add name
        | AST.SBlock stmts
        | AST.SSeq stmts -> stmts |> List.iter walkStmt
        | AST.SIf(_, t, e) -> walkStmt t; e |> Option.iter walkStmt
        | AST.SWhile(_, body)
        | AST.SDoWhile(body, _) -> walkStmt body
        | AST.SFor(init, _, _, body) -> init |> Option.iter walkStmt; walkStmt body
        | AST.SForIn(v, _, body)
        | AST.SForOf(v, _, body) ->
            match v with
            | AST.ForVar n -> add n
            | AST.ForLet _
            | AST.ForConst _
            | AST.ForExisting _ -> ()
            walkStmt body
        | AST.STry(tb, _, cb, fb) ->
            tb |> List.iter walkStmt
            cb |> List.iter walkStmt
            fb |> Option.iter (List.iter walkStmt)
        | AST.SSwitch(_, cases) -> cases |> List.iter (fun c -> c.Body |> List.iter walkStmt)
        | AST.SLabel(_, inner) -> walkStmt inner
        | _ -> ()
    Set.ofSeq names

let private hasSpreadArgs (args: AST.Expr list) =
    args |> List.exists (function | AST.ESpread _ -> true | _ -> false)

let private hasObjectSpread (props: (AST.PropKey * AST.Expr) list) =
    props |> List.exists (fun (k, _) -> match k with | AST.PropSpread -> true | _ -> false)

let private hasObjectAccessor (props: (AST.PropKey * AST.Expr) list) =
    props
    |> List.exists (fun (k, _) ->
        match k with
        | AST.PropGetter _
        | AST.PropSetter _ -> true
        | _ -> false)

/// A call of an engine intrinsic: the function in its runtime-context slot, called
/// with `this` = undefined. Not a name lookup.
let private intrinsicCall (intrinsic: AST.Intrinsic) (args: JIR.Expr list) : JIR.Expr =
    JIR.ECall(JIR.EIntrinsic intrinsic, Some(JIR.ELiteral JIR.LUndefined), args, JIR.CallKind.Plain, false)

/// [[Call]] with an argument array, by builtin address: the code `Reflect.apply`
/// and `Function.prototype.apply` run.
let private applyCall (fn: JIR.Expr) (thisArg: JIR.Expr) (argsArray: JIR.Expr) : JIR.Expr =
    JIR.EBuiltinCall("fn_apply", [fn; thisArg; argsArray])

/// [[Construct]] with an argument array, by builtin address: the code
/// `Reflect.construct` runs.
let private constructCall (ctor: JIR.Expr) (argsArray: JIR.Expr) : JIR.Expr =
    JIR.EBuiltinCall("js_construct_apply", [ctor; argsArray; JIR.ELiteral JIR.LUndefined])

/// Split a list into its leading run of elements satisfying `pred` and the rest.
let private splitLeading (pred: 'a -> bool) (items: 'a list) : 'a list * 'a list =
    List.takeWhile pred items, List.skipWhile pred items

// A suspended lowering operation owns its shallow iterator; recursion between
// operations is exclusively through requests handled by lowerProgramBody.
// The common arithmetic/member spines use compact frames, not iterators.
type private LowerRequest =
    | Value of LowerScope * AST.Expr
    | Named of LowerScope * string * AST.Expr
    | Statement of LowerScope * AST.Stmt
    | Statements of LowerScope * AST.Stmt list
    | Function of LowerScope * JIR.FuncKind * bool * string option * string option * string list * AST.Stmt list
    | FinishValues of LowerScope * int
    | FinishName of string
    | FinishVarAssignment of string * string
    | FinishDeclaration of string * JIR.BindingKind * string voption
    | FinishSequence
    | FinishArray
    | FinishBuiltinCall of string
    | FinishReturn
    | FinishThrow
    | FinishBlock
    | FinishFunctionDecl of string
    | FinishExportDefault
    | FinishExpressionStatement
    | Resume of IEnumerator<LowerRequest>

type private LowerResults = {
    mutable V: JIR.Expr
    mutable Values: JIR.Expr list
    mutable S: JIR.Stmt
    mutable Body: JIR.Stmt list
    mutable Fn: JIR.FuncDef
    mutable Key: JIR.PropertyKey
}

let private lowerValues (r: LowerResults) scope items = seq {
    let values = ResizeArray<JIR.Expr>()
    for x in items do
        yield Value(scope,x)
        values.Add r.V
    r.Values <- List.ofSeq values
}

let private lowerSpreadArray r scope items = seq {
    let plain = function AST.ESpread _ -> false | _ -> true
    let leading, tail = splitLeading plain items
    yield! lowerValues r scope leading
    let mutable acc = JIR.EArray r.Values
    let mutable rest = tail
    while not (List.isEmpty rest) do
        match rest with
        | AST.ESpread x :: xs ->
            yield Value(scope,x)
            acc <- intrinsicCall AST.SpreadAppend [acc;r.V]
            rest <- xs
        | _ ->
            let run, xs = splitLeading plain rest
            yield! lowerValues r scope run
            acc <- intrinsicCall AST.ArrayAppend [acc;JIR.EArray r.Values]
            rest <- xs
    r.V <- acc
}

let private lowerKey r scope key = seq {
    match key with
    | AST.PropName n | AST.PropGetter n | AST.PropSetter n -> r.Key <- JIR.Named n
    | AST.PropExpr e ->
        yield Value(scope,e)
        r.Key <- JIR.Computed r.V
    | AST.PropSpread -> unsupported "object spread property is not yet supported in JsIR lowering"
}

let private lowerMembers r scope props = seq {
    let members = ResizeArray<JIR.PropertyKey * JIR.Expr>()
    for k,v in props do
        match k with
        | AST.PropName n -> yield Named(scope,n,v)
        | _ -> yield Value(scope,v)
        let value = r.V
        yield! lowerKey r scope k
        members.Add(r.Key,value)
    r.V <- JIR.EObject(List.ofSeq members)
}

let private lowerObject r scope props = seq {
    let plain (k,_) = match k with AST.PropName _ | AST.PropExpr _ -> true | _ -> false
    let named (k,_) = match k with AST.PropName _ -> true | _ -> false
    let copy a b = JIR.EBuiltinCall("js_object_assign",[a;b])
    let undef = JIR.ELiteral JIR.LUndefined
    let leading,tail = splitLeading plain props
    yield! lowerMembers r scope leading
    let mutable acc = r.V
    let mutable rest = tail
    while not (List.isEmpty rest) do
        match rest with
        | (AST.PropSpread,v)::xs ->
            yield Value(scope,v)
            acc <- copy acc r.V
            rest <- xs
        | ((AST.PropGetter n | AST.PropSetter n) as k,v)::xs ->
            let getter = match k with AST.PropGetter _ -> true | _ -> false
            yield Named(scope,(if getter then "get " else "set ") + n,v)
            let a,b = if getter then r.V,undef else undef,r.V
            acc <- intrinsicCall AST.DefineAccessor [acc;JIR.ELiteral(JIR.LString n);a;b]
            rest <- xs
        | (AST.PropExpr key,v)::xs ->
            yield Value(scope,key)
            let key = r.V
            yield Value(scope,v)
            acc <- intrinsicCall AST.DefineData [acc;key;r.V]
            rest <- xs
        | (AST.PropName _,_)::_ ->
            let run,xs = splitLeading named rest
            yield! lowerMembers r scope run
            acc <- copy acc r.V
            rest <- xs
        | [] -> ()
    r.V <- acc
}

let private lowerClassMemberGroups r scope groups = seq {
    let groupSize = Js.QuoteLang.LangIntrinsicsRuntime.MemberKind.groupSize
    let length = List.length groups
    if length % groupSize <> 0 then
        unsupported "classDefineMembers: member array length %d is not a multiple of %d" length groupSize
    let values = ResizeArray<JIR.Expr>(length)
    for group in List.chunkBySize groupSize groups do
        match group with
        | [kind;key;a;b] ->
            let accessor = match kind with AST.ENumber n -> (int n &&& 2) <> 0 | _ -> false
            let named prefix x = match key with AST.EString n -> Named(scope,prefix + n,x) | _ -> Value(scope,x)
            yield Value(scope,kind)
            values.Add r.V
            yield Value(scope,key)
            values.Add r.V
            yield named (if accessor then "get " else "") a
            values.Add r.V
            yield (if accessor then named "set " b else Value(scope,b))
            values.Add r.V
        | _ -> unsupported "classDefineMembers: malformed member group"
    r.V <- JIR.EArray(List.ofSeq values)
}

let private lowerForDecl (scope: LowerScope) (decl: AST.ForVarDecl) : JIR.Stmt =
    match decl with
    | AST.ForVar name ->
        JIR.SVarDecl [{ Name = name; Kind = JIR.BindingKind.Var; Value = None }]
    | AST.ForLet name ->
        JIR.SVarDecl [{ Name = bindName scope name; Kind = JIR.BindingKind.Let; Value = None }]
    | AST.ForConst name ->
        JIR.SVarDecl [{ Name = bindName scope name; Kind = JIR.BindingKind.Const; Value = None }]
    | AST.ForExisting name ->
        match resolveLocalName scope name with
        | Some localName -> JIR.SExpr(JIR.EVar localName)
        | None -> JIR.SExpr(JIR.EVar name)

let private compoundToBinary = function
    | AST.CompoundOp.AddAssign -> AST.BinOp.Add
    | AST.CompoundOp.SubAssign -> AST.BinOp.Sub
    | AST.CompoundOp.MulAssign -> AST.BinOp.Mul
    | AST.CompoundOp.DivAssign -> AST.BinOp.Div
    | AST.CompoundOp.ModAssign -> AST.BinOp.Mod
    | AST.CompoundOp.ExpAssign -> AST.BinOp.Exp
    | AST.CompoundOp.BitAndAssign -> AST.BinOp.BitAnd
    | AST.CompoundOp.BitOrAssign -> AST.BinOp.BitOr
    | AST.CompoundOp.BitXorAssign -> AST.BinOp.BitXor
    | AST.CompoundOp.ShlAssign -> AST.BinOp.Shl
    | AST.CompoundOp.ShrAssign -> AST.BinOp.Shr
    | AST.CompoundOp.UShrAssign -> AST.BinOp.UShr
    | AST.CompoundOp.AndAssign -> AST.BinOp.And
    | AST.CompoundOp.OrAssign -> AST.BinOp.Or
    | AST.CompoundOp.NullCoalesceAssign -> AST.BinOp.NullCoalesce

let private lowerAssignment r scope lhs rhs = seq {
    match lhs with
    | AST.EVar name ->
        yield Named(scope,name,rhs)
        r.V <- JIR.EAssign(JIR.EVar(bindName scope name),r.V)
    | AST.EProperty(obj,_) | AST.EIndex(obj,_) ->
        yield Value(scope,obj)
        let obj = r.V
        let mutable key = Unchecked.defaultof<JIR.PropertyKey>
        match lhs with
        | AST.EProperty(_,name) -> key <- JIR.Named name
        | AST.EIndex(_,AST.EPrivateSymbol id) -> key <- JIR.Private id
        | AST.EIndex(_,k) ->
            yield Value(scope,k)
            key <- JIR.Computed r.V
        | _ -> invalidOp "expected member"
        yield Value(scope,rhs)
        r.V <- JIR.EWrite(obj,key,r.V,true)
    | _ -> unsupported "unsupported assignment lhs: %A" lhs
}

let private lowerCompound r scope lhs op rhs = seq {
    match lhs with
    | AST.EProperty(obj,_) | AST.EIndex(obj,_) ->
        let objVar = JIR.EVar(freshSyntheticVar scope "compoundObj")
        let keyVar =
            match lhs with
            | AST.EIndex(_,AST.EPrivateSymbol _) -> None
            | AST.EIndex _ -> Some(JIR.EVar(freshSyntheticVar scope "compoundKey"))
            | _ -> None
        yield Value(scope,obj)
        let initObj = JIR.EAssign(objVar,r.V)
        let mutable key = Unchecked.defaultof<JIR.PropertyKey>
        let mutable initKey = None
        match lhs,keyVar with
        | AST.EProperty(_,n),_ -> key <- JIR.Named n
        | AST.EIndex(_,AST.EPrivateSymbol id),_ -> key <- JIR.Private id
        | AST.EIndex(_,k),Some v ->
            yield Value(scope,k)
            initKey <- Some(JIR.EAssign(v,r.V)); key <- JIR.Computed v
        | _ -> invalidOp "expected member"
        yield Value(scope,rhs)
        let update = JIR.EWrite(objVar,key,JIR.EBinary(op,JIR.ERead(objVar,key,false),r.V),true)
        r.V <- JIR.ESequence(match initKey with Some k -> [initObj;k;update] | None -> [initObj;update])
    | AST.EVar _ -> yield! lowerAssignment r scope lhs (AST.EBinary(op,lhs,rhs))
    | _ -> unsupported "unsupported compound assignment lhs: %A" lhs
}

let private lowerPostUpdate r (scope: LowerScope) (op: AST.UnaryOp) (inner: AST.Expr) = seq {
    let oldName = freshSyntheticVar scope "postUpdateOld"
    let oldVar = JIR.EVar oldName
    let one = JIR.ELiteral(JIR.LNumber 1.0)
    let binOp =
        match op with
        | AST.PostInc -> AST.BinOp.Add
        | AST.PostDec -> AST.BinOp.Sub
        | _ -> failwith "unreachable"
    let numericOld value = JIR.EUnary(AST.Pos, value)
    let updatedValue = JIR.EBinary(binOp, oldVar, one)
    match inner with
    | AST.EVar name ->
        let write =
            match resolveLocalName scope name with
            | Some localName -> JIR.EAssign(JIR.EVar localName, updatedValue)
            | None -> JIR.EAssign(JIR.EVar name, updatedValue)
        yield Value(scope,inner)
        r.V <- JIR.ESequence [
            JIR.EAssign(oldVar, numericOld r.V)
            write
            oldVar
        ]
    | AST.EProperty(obj, name) ->
        let objName = freshSyntheticVar scope "postUpdateObj"
        let objVar = JIR.EVar objName
        yield Value(scope,obj)
        r.V <- JIR.ESequence [
            JIR.EAssign(objVar, r.V)
            JIR.EAssign(oldVar, numericOld (JIR.ERead(objVar, JIR.Named name, false)))
            JIR.EWrite(objVar, JIR.Named name, updatedValue, true)
            oldVar
        ]
    | AST.EIndex(obj, AST.EPrivateSymbol id) ->
        let objName = freshSyntheticVar scope "postUpdateObj"
        let objVar = JIR.EVar objName
        yield Value(scope,obj)
        r.V <- JIR.ESequence [
            JIR.EAssign(objVar, r.V)
            JIR.EAssign(oldVar, numericOld (JIR.ERead(objVar, JIR.Private id, false)))
            JIR.EWrite(objVar, JIR.Private id, updatedValue, true)
            oldVar
        ]
    | AST.EIndex(obj, key) ->
        let objName = freshSyntheticVar scope "postUpdateObj"
        let keyName = freshSyntheticVar scope "postUpdateKey"
        let objVar = JIR.EVar objName
        let keyVar = JIR.EVar keyName
        yield Value(scope,obj)
        let obj = r.V
        yield Value(scope,key)
        r.V <- JIR.ESequence [
            JIR.EAssign(objVar, obj)
            JIR.EAssign(keyVar, r.V)
            JIR.EAssign(oldVar, numericOld (JIR.ERead(objVar, JIR.Computed keyVar, false)))
            JIR.EWrite(objVar, JIR.Computed keyVar, updatedValue, true)
            oldVar
        ]
    | _ -> unsupported "unsupported post-update lhs: %A" inner
}

let private lowerCall r scope callee args = seq {
    match callee,args with
    | AST.EIntrinsic AST.CallWithThis,fn::receiver::args ->
        yield Value(scope,fn)
        let fn = r.V
        yield Value(scope,receiver)
        let receiver = r.V
        if hasSpreadArgs args then
            yield! lowerSpreadArray r scope args
            r.V <- applyCall fn receiver r.V
        else
            yield! lowerValues r scope args
            r.V <- JIR.ECall(fn,Some receiver,r.Values,JIR.CallKind.Plain,false)
    | AST.EIntrinsic AST.CallWithThis,_ -> unsupported "Intrinsic.CallWithThis needs a callee and a receiver"
    | AST.EIntrinsic AST.ClassDefineMembers,[ctor;AST.EArray groups] ->
        yield Value(scope,ctor)
        let ctor = r.V
        yield! lowerClassMemberGroups r scope groups
        r.V <- intrinsicCall AST.ClassDefineMembers [ctor;r.V]
    | AST.EIntrinsic i,_ ->
        yield! lowerValues r scope args
        r.V <- intrinsicCall i r.Values
    | _ when hasSpreadArgs args ->
        match callee with
        | AST.EProperty(obj,_) | AST.EIndex(obj,AST.EPrivateSymbol _) ->
            let receiver = JIR.EVar(freshSyntheticVar scope "spreadThis")
            yield Value(scope,obj)
            let obj = r.V
            let fn = JIR.EVar(freshSyntheticVar scope "spreadFn")
            let key = match callee with AST.EProperty(_,n) -> JIR.Named n | AST.EIndex(_,AST.EPrivateSymbol i) -> JIR.Private i | _ -> invalidOp "expected member"
            yield! lowerSpreadArray r scope args
            r.V <- JIR.ESequence [JIR.EAssign(receiver,obj);JIR.EAssign(fn,JIR.ERead(receiver,key,false));applyCall fn receiver r.V]
        | AST.EIndex(obj,k) ->
            let receiver = JIR.EVar(freshSyntheticVar scope "spreadThis")
            let key = JIR.EVar(freshSyntheticVar scope "spreadKey")
            let fn = JIR.EVar(freshSyntheticVar scope "spreadFn")
            yield Value(scope,obj)
            let obj = r.V
            yield Value(scope,k)
            let k = r.V
            yield! lowerSpreadArray r scope args
            r.V <- JIR.ESequence [JIR.EAssign(receiver,obj);JIR.EAssign(key,k);JIR.EAssign(fn,JIR.ERead(receiver,JIR.Computed key,false));applyCall fn receiver r.V]
        | _ ->
            yield Value(scope,callee)
            let fn = r.V
            yield! lowerSpreadArray r scope args
            r.V <- applyCall fn (JIR.ELiteral JIR.LUndefined) r.V
    | _ ->
        match callee with
        | AST.EProperty(obj,_) | AST.EIndex(obj,_) ->
            yield Value(scope,obj)
            let receiver = r.V
            match callee with
            | AST.EProperty(_,n) -> r.Key <- JIR.Named n
            | AST.EIndex(_,AST.EPrivateSymbol i) -> r.Key <- JIR.Private i
            | AST.EIndex(_,k) ->
                yield Value(scope,k)
                r.Key <- JIR.Computed r.V
            | _ -> invalidOp "expected member"
            let fn = JIR.ERead(receiver,r.Key,false)
            yield! lowerValues r scope args
            r.V <- JIR.ECall(fn,Some receiver,r.Values,JIR.CallKind.Method,false)
        | _ ->
            yield Value(scope,callee)
            let fn = r.V
            yield! lowerValues r scope args
            r.V <- JIR.ECall(fn,None,r.Values,JIR.CallKind.Plain,false)
}

let private lowerComplexValue r scope expr = seq {
    match expr with
    | AST.EUnary(AST.PreInc,inner) -> yield! lowerCompound r scope inner AST.BinOp.Add (AST.ENumber 1.0)
    | AST.EUnary(AST.PreDec,inner) -> yield! lowerCompound r scope inner AST.BinOp.Sub (AST.ENumber 1.0)
    | AST.EUnary((AST.PostInc | AST.PostDec) as op,inner) -> yield! lowerPostUpdate r scope op inner
    | AST.EUnary(AST.Delete,inner) ->
        match inner with
        | AST.EProperty(obj,n) ->
            yield Value(scope,obj)
            r.V <- JIR.EDelete(r.V,JIR.Named n)
        | AST.EIndex(obj,AST.EPrivateSymbol i) ->
            yield Value(scope,obj)
            r.V <- JIR.EDelete(r.V,JIR.Private i)
        | AST.EIndex(obj,k) ->
            yield Value(scope,obj)
            let obj = r.V
            yield Value(scope,k)
            r.V <- JIR.EDelete(obj,JIR.Computed r.V)
        | AST.EVar n ->
            if scope.IsStrict then failwith "SyntaxError: deleting an unqualified identifier in strict mode"
            r.V <- JIR.EUnary(AST.Delete,JIR.EVar(bindName scope n))
        | _ ->
            yield Value(scope,inner)
            r.V <- JIR.ESequence [r.V;JIR.ELiteral(JIR.LBool true)]
    | AST.EIndex(obj,k) ->
        yield Value(scope,obj)
        let obj = r.V
        yield Value(scope,k)
        r.V <- JIR.ERead(obj,JIR.Computed r.V,false)
    | AST.ENew(ctor,args) ->
        yield Value(scope,ctor)
        let ctor = r.V
        if hasSpreadArgs args then
            yield! lowerSpreadArray r scope args
            r.V <- constructCall ctor r.V
        else
            yield! lowerValues r scope args
            r.V <- JIR.ECall(ctor,None,r.Values,JIR.CallKind.Construct,false)
    | AST.ETernary(c,t,f) ->
        yield Value(scope,c)
        let c = r.V
        yield Value(scope,t)
        let t = r.V
        yield Value(scope,f)
        r.V <- JIR.EConditional(c,t,r.V)
    | AST.EFunction(n,p,b) | AST.EAsyncFunction(n,p,b) | AST.EGeneratorFunction(n,p,b) ->
        let kind = match expr with AST.EFunction _ -> JIR.FuncKind.Ordinary | AST.EAsyncFunction _ -> JIR.FuncKind.Async | _ -> JIR.FuncKind.Generator
        yield Function(scope,kind,false,n,n,p,b)
        r.V <- JIR.EFunction r.Fn
    | AST.EArrowFunction(p,b) | AST.EAsyncArrowFunction(p,b) ->
        let kind = match expr with AST.EArrowFunction _ -> JIR.FuncKind.Ordinary | _ -> JIR.FuncKind.Async
        yield Function(scope,kind,true,None,None,p,b)
        r.V <- JIR.EFunction r.Fn
    | AST.EAwait x | AST.EYield x | AST.EYieldStar x ->
        yield Value(scope,x)
        let site = freshSiteId()
        r.V <- match expr with AST.EAwait _ -> JIR.EAwait(site,r.V) | AST.EYield _ -> JIR.EYield(site,Some r.V) | _ -> JIR.EYieldStar(site,r.V)
    | AST.ETemplateLiteral(strings,exprs) ->
        let mutable result = None
        let append x = result <- Some(match result with None -> x | Some v -> JIR.EBinary(AST.BinOp.Add,v,x))
        let mutable rest = exprs
        for s in strings do
            if s <> "" then append (JIR.ELiteral(JIR.LString s))
            match rest with
            | x::xs ->
                yield Value(scope,x)
                append (JIR.EBuiltinCall("to_string",[r.V]))
                rest <- xs
            | [] -> ()
        r.V <- Option.defaultValue (JIR.ELiteral(JIR.LString "")) result
    | _ -> invalidOp "expected complex expression"
}

let private lowerFunction r enclosingScope kind isArrow name selfBinding parameters body = seq {
    // Pre-order: a function is numbered before the functions nested inside it.
    let funcId = freshFuncId()
    let prologueLength = AST.FunctionInfo.parameterPrologueLength body
    let (formalLength, sourceId, sourceStart, sourceEnd, body) = AST.FunctionInfo.extract body
    let positional, rest = splitParameters parameters
    let paramNames = parameters |> List.map stripRestPrefix |> Set.ofList
    let functionScopedNames = collectFunctionScopedNamesInBody body
    let directLexicalList = lexicalNamesInStmtList body
    let directLexicalNames = Set.ofList directLexicalList
    let thisAlias =
        if isArrow then None
        elif bodyNeedsArrowThisCapture body then Some(freshSynthetic "arrowThis")
        else None
    let selfBinding =
        selfBinding
        |> Option.filter (fun selfName ->
            not (Set.contains selfName paramNames)
            && not (Set.contains selfName functionScopedNames)
            && not (Set.contains selfName directLexicalNames))
    let selfName = selfBinding |> Option.map Set.singleton |> Option.defaultValue Set.empty
    let thisName = thisAlias |> Option.map Set.singleton |> Option.defaultValue Set.empty
    let localNames = Set.unionMany [paramNames; functionScopedNames; selfName; thisName]
    let syntheticVars = ResizeArray<string>()
    let bodyScope =
        {
            Bound = Set.union enclosingScope.Bound localNames
            Lexical =
                localNames
                |> Seq.fold (fun lexical localName -> Map.remove localName lexical) enclosingScope.Lexical
            ThisAlias = if isArrow then enclosingScope.ThisAlias else thisAlias
            InArrow = isArrow
            IsStrict = enclosingScope.IsStrict || hasUseStrict body
            SyntheticVars = syntheticVars
        }
        |> withLexicalBindings directLexicalList
    // A generator's parameter-binding statements are lowered on their own so that the
    // number of statements they become is known (FuncDef.PrologueLength).
    let splitPrologue = kind = JIR.FuncKind.Generator && prologueLength > 0 && prologueLength <= List.length body
    let mutable loweredPrologue = []
    if splitPrologue then
        yield Statements(bodyScope,List.take prologueLength body)
        loweredPrologue <- r.Body
    yield Statements(bodyScope,(if splitPrologue then List.skip prologueLength body else body))
    let loweredRest = r.Body
    let loweredBody =
        match thisAlias with
        | Some alias ->
            JIR.SVarDecl [{ Name = alias; Kind = JIR.BindingKind.Var; Value = Some JIR.EThis }] :: (loweredPrologue @ loweredRest)
        | None -> loweredPrologue @ loweredRest
        |> prependSyntheticVarDecls syntheticVars
    // The declarations put in front (this alias, synthetic temporaries) run with the prologue.
    let loweredPrologueLength =
        if splitPrologue then loweredBody.Length - loweredRest.Length else 0
    r.Fn <- {
        FuncId = funcId
        Name = name
        InferredName = None
        SelfBinding = selfBinding
        Kind = kind
        Parameters = positional
        RestParameter = rest
        Body = loweredBody
        PrologueLength = loweredPrologueLength
        IsStrict = bodyScope.IsStrict
        FormalLength = (if formalLength >= 0 then formalLength else positional.Length)
        SourceId = sourceId
        SourceStart = sourceStart
        SourceEnd = sourceEnd
    }
}

let private lowerMany r scope stmt = seq {
    match stmt with
    | AST.SSeq b -> yield Statements(scope,b)
    | _ ->
        yield Statement(scope,stmt)
        r.Body <- [r.S]
}

let private lowerStatement r scope stmt = seq {
    let blockScope b = withLexicalBindings (lexicalNamesInStmtList b) scope
    match stmt with
    | AST.SVar _ | AST.SLet _ | AST.SConst _ | AST.SSyntheticDecl _ | AST.SExpr _ ->
        invalidOp "expected complex statement"
    | AST.SIf(c,t,f) ->
        yield Value(scope,c)
        let cond = r.V
        yield! lowerMany r scope t
        let yes = r.Body
        let mutable no = None
        match f with
        | Some f ->
            yield! lowerMany r scope f
            no <- Some r.Body
        | None -> ()
        r.S <- JIR.SIf(cond,yes,no)
    | AST.SWhile(c,b) | AST.SDoWhile(b,c) ->
        let kind = match stmt with AST.SWhile _ -> JIR.IterationKind.While | _ -> JIR.IterationKind.DoWhile
        let site = freshSiteId()
        yield Value(scope,c)
        let cond = r.V
        yield! lowerMany r scope b
        r.S <- JIR.SLoop(site,kind,None,Some cond,None,r.Body)
    | AST.SFor(init,cond,step,b) ->
        let names = match init with Some(AST.SLet(n,_)) | Some(AST.SConst(n,_)) -> [n] | Some(AST.SSeq xs) -> lexicalNamesInStmtList xs | _ -> []
        let sc = withLexicalBindings names scope
        let site = freshSiteId()
        let mutable init' = None
        let mutable cond' = None
        let mutable step' = None
        match init with
        | Some i ->
            yield Statement(sc,i)
            init' <- Some r.S
        | None -> ()
        match cond with
        | Some c ->
            yield Value(sc,c)
            cond' <- Some r.V
        | None -> ()
        match step with
        | Some x ->
            yield Value(sc,x)
            step' <- Some r.V
        | None -> ()
        yield! lowerMany r sc b
        r.S <- JIR.SLoop(site,JIR.IterationKind.For,init',cond',step',r.Body)
    | AST.SForIn(d,obj,b) | AST.SForOf(d,obj,b) ->
        let sc = match d with AST.ForLet n | AST.ForConst n -> withLexicalBindings [n] scope | _ -> scope
        let kind = match stmt with AST.SForIn _ -> JIR.IterationKind.ForIn | _ -> JIR.IterationKind.ForOf
        let site = freshSiteId()
        let decl = lowerForDecl sc d
        yield Value(scope,obj)
        let obj = r.V
        yield! lowerMany r sc b
        r.S <- JIR.SLoop(site,kind,Some decl,Some obj,None,r.Body)
    | AST.SLabel(n,b) ->
        yield! lowerMany r scope b
        r.S <- JIR.SLabel(n,r.Body)
    | AST.STry(b,n,h,f) ->
        let sc = blockScope b
        let mutable handler: JIR.CatchClause option = None
        // Lower the handler before the protected body: its fresh bindings,
        // function and suspension ids precede the body's in the reference IR.
        if n <> "" || not (List.isEmpty h) then
            let name = freshLexicalName n
            let hs = {scope with Bound=Set.add name scope.Bound; Lexical=Map.add n name scope.Lexical} |> withLexicalBindings (lexicalNamesInStmtList h)
            yield Statements(hs,h)
            handler <- Some { Binding=Some name; Body=r.Body }
        yield Statements(sc,b)
        let body = r.Body
        let mutable cleanup = None
        match f with
        | Some f ->
            yield Statements(blockScope f,f)
            cleanup <- Some r.Body
        | None -> ()
        r.S <- JIR.STry(body,handler,cleanup)
    | AST.SSwitch(x,cases) ->
        yield Value(scope,x)
        let value = r.V
        let arms = ResizeArray<JIR.SwitchCase>()
        for c in cases do
            let mutable test = None
            match c.Test with
            | Some x ->
                yield Value(scope,x)
                test <- Some r.V
            | None -> ()
            yield Statements(blockScope c.Body,c.Body)
            arms.Add { Test=test; Body=r.Body }
        r.S <- JIR.SSwitch(value,List.ofSeq arms)
    | AST.SWith(x,b) ->
        let n = freshSynthetic "with"
        let rewritten = AST.desugarWithBody n (Set.union scope.Bound (scope.Lexical |> Map.toSeq |> Seq.map fst |> Set.ofSeq)) b
        yield Value(scope,x)
        let decl = JIR.SVarDecl [{Name=n;Kind=JIR.BindingKind.Let;Value=Some r.V}]
        let sc = {scope with Bound=Set.add n scope.Bound} |> withLexicalBindings (lexicalNamesInStmtList rewritten)
        yield Statements(sc,rewritten)
        r.S <- JIR.SBlock [decl;JIR.SBlock r.Body]
    | _ -> invalidOp "expected complex statement"
}

let private inferredName name expr =
    match expr with
    | JIR.EFunction fn when fn.Name.IsNone && fn.InferredName.IsNone ->
        JIR.EFunction { fn with InferredName = Some name }
    | _ -> expr

// Lower leaves without a visit/finish round trip. In particular, a binary
// parent with a leaf on the right never needs to save its completed left.
let private leaf sc = function
    | AST.ENumber n -> ValueSome(JIR.ELiteral(JIR.LNumber n))
    | AST.EString s -> ValueSome(JIR.ELiteral(JIR.LString s))
    | AST.EBool b -> ValueSome(JIR.ELiteral(JIR.LBool b))
    | AST.ENull -> ValueSome(JIR.ELiteral JIR.LNull)
    | AST.EUndefined -> ValueSome(JIR.ELiteral JIR.LUndefined)
    | AST.EThis ->
        ValueSome(match sc.InArrow,sc.ThisAlias with true,Some n -> JIR.EVar n | _ -> JIR.EThis)
    | AST.EVar n -> ValueSome(JIR.EVar(bindName sc n))
    | AST.EIntrinsic i -> ValueSome(JIR.EIntrinsic i)
    | AST.EPrivateSymbol i -> ValueSome(JIR.ELiteral(JIR.LNumber(float i)))
    | AST.ERegex(p,f) ->
        ValueSome(JIR.EBuiltinCall("regex_compile",[JIR.ELiteral(JIR.LString p);JIR.ELiteral(JIR.LString f)]))
    | _ -> ValueNone

// Arithmetic/member spines can be arbitrarily deep. Reuse their backing array
// rather than allocating every intermediate capacity while walking them.
type private ExprSpine() =
    let pool = System.Buffers.ArrayPool<AST.Expr>.Shared
    let mutable items = pool.Rent 16
    let mutable count = 0
    member _.Count = count
    member _.Push(x) =
        if count = items.Length then
            let larger = pool.Rent(items.Length * 2)
            System.Array.Copy(items,larger,count)
            pool.Return(items,clearArray=true)
            items <- larger
        items.[count] <- x
        count <- count + 1
    member _.Pop() =
        count <- count - 1
        let x = items.[count]
        items.[count] <- Unchecked.defaultof<_>
        x
    interface System.IDisposable with
        member _.Dispose() = pool.Return(items,clearArray=true)

let private lowerProgramBody scope program =
    let r = { V=JIR.EThis; Values=[]; S=JIR.SBlock []; Body=[]; Fn=Unchecked.defaultof<_>; Key=Unchecked.defaultof<_> }
    let work = Stack<LowerRequest>()
    let push x = work.Push x
    let suspend (steps: seq<LowerRequest>) = push (Resume(steps.GetEnumerator()))
    // The usual left-associated binary/member chain needs just one pointer
    // per parent. Save the lowered left operand only while evaluating a right
    // child, tagged with its parent depth. Nested complex requests start a
    // new segment at spine.Count, and never consume a caller's parent.
    use spine = new ExprSpine()
    let lefts = Stack<struct(int * JIR.Expr)>()
    let values sc boundary first =
        let mutable current = first
        let mutable running = true
        while running do
            match current with
            | ValueSome x ->
                current <- ValueNone
                match x with
                | AST.EUnary _ when AST.Elision.isElision x -> r.V <- JIR.ELiteral JIR.LHole
                | AST.EUnary(AST.Neg,AST.ENumber n) -> r.V <- JIR.ELiteral(JIR.LNumber -n)
                | AST.EUnary(AST.Pos,AST.ENumber n) -> r.V <- JIR.ELiteral(JIR.LNumber n)
                | AST.EUnary((AST.Neg | AST.Pos | AST.Not | AST.TypeOf | AST.BitNot | AST.Void),a)
                | AST.EBinary(_,a,_) | AST.EProperty(a,_) | AST.EIndex(a,AST.EPrivateSymbol _) ->
                    spine.Push x
                    current <- ValueSome a
                | AST.ESpread a -> current <- ValueSome a
                | AST.EAssign(AST.EVar name,rhs) ->
                    let bound = bindName sc name
                    match leaf sc rhs with
                    | ValueSome v -> r.V <- JIR.EAssign(JIR.EVar bound,inferredName name v)
                    | ValueNone ->
                        if spine.Count > boundary then push (FinishValues(sc,boundary))
                        push (FinishVarAssignment(name,bound))
                        push (Value(sc,rhs))
                        running <- false
                | AST.EComma xs ->
                    if spine.Count > boundary then push (FinishValues(sc,boundary))
                    push FinishSequence
                    suspend (lowerValues r sc xs)
                    running <- false
                | AST.EArray xs when not (hasSpreadArgs xs) ->
                    if spine.Count > boundary then push (FinishValues(sc,boundary))
                    push FinishArray
                    suspend (lowerValues r sc xs)
                    running <- false
                | AST.EBuiltinCall(name,xs) ->
                    if spine.Count > boundary then push (FinishValues(sc,boundary))
                    push (FinishBuiltinCall name)
                    suspend (lowerValues r sc xs)
                    running <- false
                | _ ->
                    match leaf sc x with
                    | ValueSome v -> r.V <- v
                    | ValueNone ->
                        if spine.Count > boundary then push (FinishValues(sc,boundary))
                        let steps =
                            match x with
                            | AST.ECall(fn,args) -> lowerCall r sc fn args
                            | AST.EAssign(a,b) -> lowerAssignment r sc a b
                            | AST.ECompoundAssign(op,a,b) -> lowerCompound r sc a (compoundToBinary op) b
                            | AST.EObject props when hasObjectSpread props || hasObjectAccessor props -> lowerObject r sc props
                            | AST.EObject props -> lowerMembers r sc props
                            | AST.EArray xs when hasSpreadArgs xs -> lowerSpreadArray r sc xs
                            | _ -> lowerComplexValue r sc x
                        suspend steps
                        running <- false
            | ValueNone when spine.Count = boundary -> running <- false
            | ValueNone ->
                match spine.Pop() with
                | AST.EBinary(op,_,b) as parent ->
                    match b with
                    | AST.ENumber n -> r.V <- JIR.EBinary(op,r.V,JIR.ELiteral(JIR.LNumber n))
                    | _ ->
                        match leaf sc b with
                        | ValueSome right -> r.V <- JIR.EBinary(op,r.V,right)
                        | ValueNone ->
                            let depth = spine.Count + 1
                            let mutable saved = Unchecked.defaultof<struct(int * JIR.Expr)>
                            if lefts.TryPeek(&saved) && (let struct(d,_) = saved in d = depth) then
                                let struct(_,left) = lefts.Pop()
                                r.V <- JIR.EBinary(op,left,r.V)
                            else
                                spine.Push parent
                                lefts.Push(struct(depth,r.V))
                                current <- ValueSome b
                | AST.EUnary(op,_) -> r.V <- JIR.EUnary(op,r.V)
                | AST.EProperty(_,n) -> r.V <- JIR.ERead(r.V,JIR.Named n,false)
                | AST.EIndex(_,AST.EPrivateSymbol i) -> r.V <- JIR.ERead(r.V,JIR.Private i,false)
                | _ -> invalidOp "expected operand parent"
    push (Statements(scope,program))
    while work.Count <> 0 do
        match work.Pop() with
        | Resume f as frame ->
            if f.MoveNext() then
                push frame
                push f.Current
            else f.Dispose()
        | FinishValues(sc,boundary) -> values sc boundary ValueNone
        | Named(sc,n,x) -> push (FinishName n); values sc spine.Count (ValueSome x)
        | FinishName n -> r.V <- inferredName n r.V
        | FinishVarAssignment(name,bound) ->
            r.V <- JIR.EAssign(JIR.EVar bound,inferredName name r.V)
        | FinishSequence -> r.V <- JIR.ESequence r.Values
        | FinishArray -> r.V <- JIR.EArray r.Values
        | FinishBuiltinCall name -> r.V <- JIR.EBuiltinCall(name,r.Values)
        | FinishReturn -> r.S <- JIR.SReturn(Some r.V)
        | FinishThrow -> r.S <- JIR.SThrow r.V
        | FinishBlock -> r.S <- JIR.SBlock r.Body
        | FinishFunctionDecl name -> r.S <- JIR.SFunctionDecl(name,r.Fn)
        | FinishExportDefault -> r.S <- JIR.SExportDefault r.V
        | FinishDeclaration(name,kind,infer) ->
            let value = match infer with ValueSome n -> inferredName n r.V | ValueNone -> r.V
            r.S <- JIR.SVarDecl [{ Name=name; Kind=kind; Value=Some value }]
        | FinishExpressionStatement -> r.S <- JIR.SExpr r.V
        | Statements(sc,body) -> suspend (seq {
                let lowered = ResizeArray<JIR.Stmt>()
                for s in sequenceLeaves body do
                    yield Statement(sc,s)
                    lowered.Add r.S
                r.Body <- List.ofSeq lowered })
        | Statement(sc,AST.SBlock body) ->
            push FinishBlock
            push (Statements(withLexicalBindings (lexicalNamesInStmtList body) sc,body))
        | Statement(sc,AST.SSeq body) ->
            push FinishBlock
            push (Statements(sc,body))
        | Statement(sc,((AST.SFunction(n,p,b) | AST.SAsyncFunction(n,p,b) | AST.SGeneratorFunction(n,p,b)) as stmt)) ->
            let kind = match stmt with AST.SFunction _ -> JIR.FuncKind.Ordinary | AST.SAsyncFunction _ -> JIR.FuncKind.Async | _ -> JIR.FuncKind.Generator
            push (FinishFunctionDecl n)
            push (Function(sc,kind,false,Some n,None,p,b))
        | Statement(_,AST.SReturn None) -> r.S <- JIR.SReturn None
        | Statement(sc,AST.SReturn(Some x)) ->
            push FinishReturn
            values sc spine.Count (ValueSome x)
        | Statement(_,AST.SBreak n) -> r.S <- JIR.SBreak n
        | Statement(_,AST.SContinue n) -> r.S <- JIR.SContinue n
        | Statement(sc,AST.SThrow x) ->
            push FinishThrow
            values sc spine.Count (ValueSome x)
        | Statement(_,AST.SEmpty) | Statement(_,AST.SImport _)
        | Statement(_,AST.SExport(AST.ExportFrom _)) | Statement(_,AST.SExport(AST.ExportAllFrom _)) ->
            r.S <- JIR.SBlock []
        | Statement(_,AST.SExport(AST.ExportNames names)) -> r.S <- JIR.SExportNamed(List.map snd names)
        | Statement(sc,AST.SExport(AST.ExportDecl decl)) -> push (Statement(sc,decl))
        | Statement(sc,AST.SExportDefault x) ->
            push FinishExportDefault
            push (Named(sc,"default",x))
        | Function(sc,k,arrow,n,self,ps,b) -> suspend (lowerFunction r sc k arrow n self ps b)
        | Statement(sc,((AST.SVar(n,init) | AST.SLet(n,init)) as stmt)) ->
            let kind,name =
                match stmt with
                | AST.SVar _ -> JIR.BindingKind.Var,n
                | _ -> JIR.BindingKind.Let,bindName sc n
            match init with
            | Some x ->
                push (FinishDeclaration(name,kind,ValueSome n))
                values sc spine.Count (ValueSome x)
            | None -> r.S <- JIR.SVarDecl [{ Name=name; Kind=kind; Value=None }]
        | Statement(sc,AST.SConst(n,x)) ->
            push (FinishDeclaration(bindName sc n,JIR.BindingKind.Const,ValueSome n))
            values sc spine.Count (ValueSome x)
        | Statement(sc,AST.SSyntheticDecl(n,x)) ->
            push (FinishDeclaration(bindName sc n,JIR.BindingKind.Let,ValueNone))
            values sc spine.Count (ValueSome x)
        | Statement(sc,AST.SExpr x) ->
            push FinishExpressionStatement
            values sc spine.Count (ValueSome x)
        | Statement(sc,s) -> suspend (lowerStatement r sc s)
        | Value(sc,x) -> values sc spine.Count (ValueSome x)
    r.Body

let compileProgram (program: AST.Program) : JIR.Program =
    // Identity is per program and deterministic: recompiling the same AST yields
    // the same FuncIds and site ids, so independently lowered copies of one
    // program (baseline vs descriptor/CPS) name the same functions and the same
    // suspension points.
    nextFuncId <- JIR.ProgramFuncId
    nextSiteId <- 0
    let thisAlias =
        if bodyNeedsArrowThisCapture program then Some(freshSynthetic "arrowThis")
        else None
    let syntheticVars = ResizeArray<string>()
    let topScope =
        {
            Bound =
                match thisAlias with
                | Some alias -> Set.add alias (collectFunctionScopedNamesInBody program)
                | None -> collectFunctionScopedNamesInBody program
            Lexical = Map.empty
            ThisAlias = thisAlias
            InArrow = false
            IsStrict = AST.classifySource program = AST.SourceType.Module || hasUseStrict program
            SyntheticVars = syntheticVars
        }
        // Script lexical declarations live in the global declarative
        // environment, so their source names must survive lowering. Module and
        // nested lexical scopes retain their independent renamed bindings.
        |> fun scope ->
            match AST.classifySource program with
            | AST.SourceType.Script -> withLexicalBindings (syntheticNamesInStmtList program) scope
            | AST.SourceType.Module -> withLexicalBindings (lexicalNamesInStmtList program) scope
    let loweredBody = lowerProgramBody topScope program
    let loweredBody =
        match thisAlias with
        | Some alias ->
            JIR.SVarDecl [{ Name = alias; Kind = JIR.BindingKind.Var; Value = Some JIR.EThis }] :: loweredBody
        | None -> loweredBody
        |> prependSyntheticVarDecls syntheticVars
    {
        Kind =
            match AST.classifySource program with
            | AST.SourceType.Script -> JIR.ProgramKind.Script
            | AST.SourceType.Module -> JIR.ProgramKind.Module
        IsStrict = hasUseStrict program
        ScriptLexicalDecls =
            match AST.classifySource program with
            | AST.SourceType.Script -> scriptLexicalDecls program
            | AST.SourceType.Module -> []
        SyntheticLocals =
            [ yield! syntheticNamesInStmtList program |> Seq.map (bindName topScope)
              yield! syntheticVars
              match thisAlias with
              | Some name -> yield name
              | None -> () ]
        Body = loweredBody
    }
