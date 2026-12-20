/// JavaScript-semantic IR.
///
/// This sits between the parsed JS AST and the lower-level HighLang IR.
/// The purpose is to preserve JS semantics without eagerly expanding them into
/// large imperative HL.Seq/Set/Store chains.
module Js.Compile.JsIR

module Ast = Js.Lang.Ast

type BindingKind =
    | Var
    | Let
    | Const

type FuncKind =
    | Ordinary
    | Async
    | Generator
    | AsyncGenerator

type CallKind =
    /// fn(args...)
    | Plain
    /// obj.m(args...) or obj[key](args...) where JS this must be preserved
    | Method
    /// new C(args...)
    | Construct

type IterationKind =
    | While
    | DoWhile
    | For
    | ForIn
    | ForOf

type Literal =
    | LUndefined
    | LNull
    | LBool of bool
    | LNumber of float
    | LString of string
    /// An elided array-literal element (`[a, , b]`): the index is absent (a hole).
    | LHole

type Expr =
    | ELiteral of Literal
    | EVar of string
    | EThis
    | EGlobalThis
    /// An engine intrinsic: a function held in a runtime-context slot (`intrinsicSlot`).
    /// It is not a binding - nothing the page does to a global or a property changes
    /// what this evaluates to. Language constructs are implemented by calling these.
    | EIntrinsic of Ast.Intrinsic
    | EObject of (PropertyKey * Expr) list
    | EArray of Expr list
    | EFunction of FuncDef
    | ERead of baseExpr: Expr * key: PropertyKey * isOptional: bool
    | EWrite of baseExpr: Expr * key: PropertyKey * value: Expr * isStrict: bool
    | EDelete of baseExpr: Expr * key: PropertyKey
    | ECall of target: Expr * thisArg: Expr option * args: Expr list * kind: CallKind * isOptional: bool
    | EBuiltinCall of name: string * args: Expr list
    /// Suspension points carry the identity stamped by JsAstToJsIR. The id is a
    /// field on the node so it survives structural rewrites (pruning, lifting,
    /// resume-continuation extraction). Nothing downstream re-derives it.
    | EAwait of siteId: int * Expr
    | EYield of siteId: int * Expr option
    | EYieldStar of siteId: int * Expr
    | EUnary of Ast.UnaryOp * Expr
    | EBinary of Ast.BinOp * Expr * Expr
    | EConditional of Expr * Expr * Expr
    | EAssign of Expr * Expr
    | ESequence of Expr list

and PropertyKey =
    | Named of string
    | Computed of Expr
    | Private of int

and FuncDef = {
    /// Identity stamped once by JsAstToJsIR, dense within the program. Deferred
    /// descendants receive ids at materialization, not at source encounter; all
    /// closures, tiers and structural rewrites share the resulting identities.
    FuncId: int
    /// The name written in the source: a declaration's name, or a *named* function
    /// expression's name. This is also the function's self-binding scope name and
    /// the canonical label, so it is the source text's name and nothing else.
    Name: string option
    /// ES2015 NamedEvaluation (SetFunctionName): the name an *anonymous* function
    /// takes from the binding it is being bound to — `const f = () => {}` gives the
    /// arrow the name "f". Stamped by JsAstToJsIR, the single construction point,
    /// where the binding context is known; nothing downstream re-derives it from a
    /// label or a side table. Only ever `Some` when `Name` is `None`, and it is NOT
    /// a binding: it never enters the function's scope and never names its label.
    InferredName: string option
    SelfBinding: string option
    /// A binding of the function object itself, set at entry like SelfBinding, for
    /// the compiler's own use (Ast.CalleeBindingName: the `callee` of the function's
    /// Arguments object). Never a source name.
    CalleeBinding: string option
    Kind: FuncKind
    Parameters: string list
    RestParameter: string option
    Body: Stmt list
    /// Generators: how many leading statements of `Body` bind the parameters (defaults,
    /// destructuring). They run when the generator function is called, before the
    /// generator object exists; the rest runs on the first `next()`. 0 otherwise.
    PrologueLength: int
    IsStrict: bool
    /// An arrow function: no own `prototype`, `arguments` or `caller`.
    IsArrow: bool
    /// A method (object literal or class member, accessor included): no own
    /// `prototype` (unless a generator), `arguments` or `caller`.
    IsMethod: bool
    /// The spec `length`: parameters before the first default / rest parameter
    /// (recorded by the parser; `Parameters` may have been rewritten since).
    FormalLength: int
    /// Source text span for Function.prototype.toString: id in the function-source
    /// registry (FuncTable.registerSource; -1 = none) and UTF-16 offsets [start, end).
    SourceId: int
    SourceStart: int
    SourceEnd: int
}

and CatchClause = {
    Binding: string option
    Body: Stmt list
}

and VarInit = {
    Name: string
    Kind: BindingKind
    Value: Expr option
}

and SwitchCase = {
    Test: Expr option
    Body: Stmt list
}

and Stmt =
    | SExpr of Expr
    | SBlock of Stmt list
    | SVarDecl of VarInit list
    | SFunctionDecl of string * FuncDef
    | SReturn of Expr option
    /// The scope edges are available before code exists. Forcing the body lowers
    /// its statements once, in the original lexical and identity context.
    | SDeferredBody of references: string list * statements: Lazy<Stmt list>
    | SThrow of Expr
    | SIf of Expr * Stmt list * Stmt list option
    | SBreak of string option
    | SContinue of string option
    | SLabel of string * Stmt list
    | STry of Stmt list * CatchClause option * Stmt list option
    | SSwitch of Expr * SwitchCase list
    /// The backedge enters this canonical loop. Like a suspend site, its identity
    /// survives rewriting: tiers never match loops by source name or visit order.
    | SLoop of siteId: int * IterationKind * init: Stmt option * cond: Expr option * step: Expr option * body: Stmt list
    | SWith of Expr * Stmt list
    | SExportDefault of Expr
    | SExportNamed of string list

type ProgramKind =
    | Script
    | Module

type Program = {
    Kind: ProgramKind
    IsStrict: bool
    /// Direct Script lexical declarations, before lowering introduces synthetic
    /// declarations. Order and duplicates are retained for instantiation.
    ScriptLexicalDecls: (string * BindingKind) list
    /// Renamed compiler-generated declarations at program scope.
    SyntheticLocals: string list
    Body: Stmt list
}

/// Expand only this function. Children retain their own materialization boundary.
let materializeFunction (fn: FuncDef) =
    match fn.Body with
    | [SDeferredBody(_, body)] -> { fn with Body = body.Value }
    | body when body |> List.exists (function SDeferredBody _ -> true | _ -> false) ->
        { fn with Body = body |> List.collect (function SDeferredBody(_, b) -> b.Value | stmt -> [stmt]) }
    | _ -> fn

/// The runtime-context slot an intrinsic's function lives in
/// (compiler/QuoteLang/LangIntrinsicsRuntime.fs, CoroutineLayout.ContextSlot).
/// The realm-intrinsics array entry (JsHeap.IteratorIntrinsic) of an intrinsic that
/// lives there rather than in a runtime-context slot of its own.
let realmIntrinsicIndex (intrinsic: Ast.Intrinsic) : int64 voption =
    match intrinsic with
    | Ast.PrivateGet -> ValueSome Js.QuoteLang.JsHeap.IteratorIntrinsic.privateGet
    | Ast.PrivateSet -> ValueSome Js.QuoteLang.JsHeap.IteratorIntrinsic.privateSet
    | Ast.PrivateDefine -> ValueSome Js.QuoteLang.JsHeap.IteratorIntrinsic.privateDefine
    | Ast.PrivateDefineAccessor -> ValueSome Js.QuoteLang.JsHeap.IteratorIntrinsic.privateDefineAccessor
    | Ast.PrivateHas -> ValueSome Js.QuoteLang.JsHeap.IteratorIntrinsic.privateHas
    | Ast.PrivateNameAlloc -> ValueSome Js.QuoteLang.JsHeap.IteratorIntrinsic.privateNameAlloc
    | Ast.SuperConstructor -> ValueSome Js.QuoteLang.JsHeap.IteratorIntrinsic.superConstructor
    | Ast.DerivedConstructorReturn -> ValueSome Js.QuoteLang.JsHeap.IteratorIntrinsic.derivedConstructorReturn
    | Ast.CopyDataProperties -> ValueSome Js.QuoteLang.JsHeap.IteratorIntrinsic.copyDataProperties
    | Ast.ObjectLiteralProto -> ValueSome Js.QuoteLang.JsHeap.IteratorIntrinsic.objectLiteralProto
    | Ast.StrictFailure -> ValueSome Js.QuoteLang.JsHeap.IteratorIntrinsic.strictFailure
    | Ast.DestructOpen -> ValueSome Js.QuoteLang.JsHeap.IteratorIntrinsic.destructOpen
    | Ast.DestructStep -> ValueSome Js.QuoteLang.JsHeap.IteratorIntrinsic.destructStep
    | Ast.DestructRest -> ValueSome Js.QuoteLang.JsHeap.IteratorIntrinsic.destructRest
    | Ast.DestructClose -> ValueSome Js.QuoteLang.JsHeap.IteratorIntrinsic.destructClose
    | Ast.ForAwaitOpen -> ValueSome Js.QuoteLang.JsHeap.IteratorIntrinsic.forAwaitOpen
    | Ast.ForAwaitNext -> ValueSome Js.QuoteLang.JsHeap.IteratorIntrinsic.forAwaitNext
    | Ast.ForAwaitReturn -> ValueSome Js.QuoteLang.JsHeap.IteratorIntrinsic.forAwaitReturn
    | Ast.ForAwaitResult -> ValueSome Js.QuoteLang.JsHeap.IteratorIntrinsic.forAwaitResult
    | Ast.CopyDataExcluding -> ValueSome Js.QuoteLang.JsHeap.IteratorIntrinsic.copyDataExcluding
    | Ast.WithHasBinding -> ValueSome Js.QuoteLang.JsHeap.IteratorIntrinsic.withHasBinding
    | Ast.TdzError -> ValueSome Js.QuoteLang.JsHeap.IteratorIntrinsic.tdzError
    | Ast.MakeArguments -> ValueSome Js.QuoteLang.JsHeap.IteratorIntrinsic.makeArguments
    | Ast.DynamicImport -> ValueSome Js.QuoteLang.JsHeap.IteratorIntrinsic.dynamicImport
    | Ast.EvaluateModule -> ValueSome Js.QuoteLang.JsHeap.IteratorIntrinsic.evaluateModule
    | Ast.NewTarget -> ValueSome Js.QuoteLang.JsHeap.IteratorIntrinsic.getNewTarget
    | _ -> ValueNone

/// The arguments of `expr` when it is a call of the realm-intrinsics entry of
/// `intrinsic` (the form JsAstToJsIR gives such a call).
let (|RealmIntrinsicCall|_|) (intrinsic: Ast.Intrinsic) (expr: Expr) : Expr list option =
    match realmIntrinsicIndex intrinsic, expr with
    | ValueSome index, ECall(ERead(EIntrinsic Ast.DirectEval, Computed(ELiteral(LNumber n)), false), Some _, args, Plain, false)
        when n = float index -> Some args
    | _ -> None

let intrinsicSlot (intrinsic: Ast.Intrinsic) : int64 =
    match intrinsic with
    | Ast.DirectEval -> Js.QuoteLang.JsHeap.RuntimeContextSlot.iteratorIntrinsics
    | Ast.ClassInherit -> Js.QuoteLang.LangIntrinsicsRuntime.Slot.classInherit
    | Ast.ClassDefineMembers -> Js.QuoteLang.LangIntrinsicsRuntime.Slot.classDefineMembers
    | Ast.ClassCallError -> Js.QuoteLang.LangIntrinsicsRuntime.Slot.classCallError
    | Ast.DerivedConstructorCheck -> Js.QuoteLang.LangIntrinsicsRuntime.Slot.derivedConstructorCheck
    | Ast.DefineAccessor -> Js.QuoteLang.LangIntrinsicsRuntime.Slot.defineAccessor
    | Ast.DefineData -> Js.QuoteLang.LangIntrinsicsRuntime.Slot.defineData
    | Ast.TemplateObject -> Js.QuoteLang.LangIntrinsicsRuntime.Slot.templateObject
    | Ast.ArrayRest -> Js.QuoteLang.LangIntrinsicsRuntime.Slot.arrayRest
    | Ast.ArrayAppend -> Js.QuoteLang.LangIntrinsicsRuntime.Slot.arrayAppend
    | Ast.SpreadAppend -> Js.QuoteLang.CoroutineLayout.ContextSlot.spreadAppend
    | Ast.PrivateGet | Ast.PrivateSet | Ast.PrivateDefine | Ast.PrivateDefineAccessor | Ast.PrivateHas
    | Ast.PrivateNameAlloc | Ast.SuperConstructor | Ast.DerivedConstructorReturn | Ast.CopyDataProperties | Ast.ObjectLiteralProto | Ast.StrictFailure
    | Ast.DestructOpen | Ast.DestructStep | Ast.DestructRest | Ast.DestructClose | Ast.CopyDataExcluding
    | Ast.ForAwaitOpen | Ast.ForAwaitNext | Ast.ForAwaitReturn | Ast.ForAwaitResult
    | Ast.WithHasBinding | Ast.TdzError | Ast.MakeArguments | Ast.NewTarget ->
        failwith "private-name and derived-constructor-return intrinsics are realm-intrinsics array entries: JsAstToJsIR reads them from there (realmIntrinsicIndex)"
    | Ast.NamedEvaluation -> failwith "Intrinsic.NamedEvaluation is a naming form, not a function: JsAstToJsIR lowers its definition under the name"
    | Ast.CallWithThis -> failwith "Intrinsic.CallWithThis is a call form, not a function: JsAstToJsIR lowers it to a call with an explicit this"

/// Canonical FuncId of the top-level program body. Function stamping starts at 1.
let [<Literal>] ProgramFuncId = 0

/// The one canonical function name. Both tiers derive it from the JsIR FuncId,
/// so a rewritten (pruned/lifted) tree still names the same function.
let canonicalFunctionName (fn: FuncDef) =
    fn.Name |> Option.defaultValue (sprintf "<b4-fn-%d>" fn.FuncId)

let [<Literal>] ScriptFunctionName = "<script>"

/// The value of `fn.name`: the source name if the function has one, otherwise the
/// NamedEvaluation name inferred from its binding context. A *named* function
/// expression keeps its own name, so `Name` wins. THE one place both tiers ask
/// what a function is called at runtime — never re-derive this elsewhere.
let jsVisibleName (fn: FuncDef) : string option =
    match fn.Name with
    | Some _ as declared -> declared
    | None -> fn.InferredName

/// The metadata of the function object a FuncDef makes, as both tiers record it in its
/// FuncTable slot (FuncTable.setMeta): the formal length with the own-property bits
/// (no own `prototype`: an arrow, a method, an async function; own `arguments` /
/// `caller`: a sloppy ordinary function), the source id and the source span.
let functionMeta (fn: FuncDef) : int64[] =
    let ordinary = not fn.IsArrow && not fn.IsMethod && fn.Kind = FuncKind.Ordinary
    let ownPropertyBits =
        (if fn.Kind = FuncKind.Generator || fn.Kind = FuncKind.AsyncGenerator || ordinary then 0 else Js.Runtime.FuncTable.metaNoPrototype)
        ||| (if ordinary && not fn.IsStrict then Js.Runtime.FuncTable.metaSloppyOrdinary else 0)
        ||| (if ordinary then Js.Runtime.FuncTable.metaConstructor else 0)
    [| int64 (fn.FormalLength ||| ownPropertyBits ||| Js.Runtime.FuncTable.metaPresent); int64 fn.SourceId; int64 fn.SourceStart; int64 fn.SourceEnd |]

/// Record `meta` (functionMeta) for FuncTable slot `funcIdx`.
let setFunctionMeta (funcIdx: int) (meta: int64[]) =
    Js.Runtime.FuncTable.setMeta funcIdx (int meta.[0]) (int meta.[1]) (int meta.[2]) (int meta.[3])

/// One-level child expansion in source order. Function bodies are explicit so a
/// scope analysis can stop at a declaration without accidentally entering it.
module internal Walk =
    [<Struct>]
    type Node =
        | Expression of expression: Expr
        | Statement of statement: Stmt
        | Function of fn: FuncDef
        | Key of property: PropertyKey
        | Catch of clause: CatchClause
        | Declaration of declaration: VarInit
        | DeferredVariableRead of name: string

    [<return: Struct>]
    let (|VariableRead|_|) = function
        | Expression(EVar name) | DeferredVariableRead name -> ValueSome name
        | _ -> ValueNone

    let children push node =
        let inline expr e = push (Expression e)
        let inline stmt s = push (Statement s)
        let inline key k = push (Key k)
        let inline body ss = for s in ss do stmt s
        match node with
        | Function fn -> body fn.Body
        | Key(Computed e) -> expr e
        | Key _ -> ()
        | Catch c -> body c.Body
        | Declaration d -> match d.Value with Some v -> expr v | None -> ()
        | DeferredVariableRead _ -> ()
        | Expression e ->
            match e with
            | EVar _ | ELiteral _ | EThis | EGlobalThis | EIntrinsic _ -> ()
            | EFunction fn -> push (Function fn)
            | EObject props -> for k, v in props do key k; expr v
            | EArray items | ESequence items | EBuiltinCall(_, items) -> for item in items do expr item
            | ERead(b, k, _) | EDelete(b, k) -> expr b; key k
            | EWrite(b, k, v, _) -> expr b; key k; expr v
            // The parser shares a method receiver with the property read. For
            // dataflow walks, the second visit adds no facts (and repeated
            // method calls would otherwise expand the DAG exponentially).
            | ECall((ERead(b,_,_) as t), Some r, args, Method, _) when obj.ReferenceEquals(b,r) ->
                expr t
                for arg in args do expr arg
            | ECall(t, r, args, _, _) ->
                expr t
                match r with Some receiver -> expr receiver | None -> ()
                for arg in args do expr arg
            | EAwait(_, v) | EYieldStar(_, v) | EUnary(_, v) -> expr v
            | EYield(_, v) -> match v with Some value -> expr value | None -> ()
            | EAssign(a, b) | EBinary(_, a, b) -> expr a; expr b
            | EConditional(c, t, f) -> expr c; expr t; expr f
        | Statement s ->
            match s with
            | SExpr e | SThrow e | SExportDefault e -> expr e
            | SReturn v -> match v with Some value -> expr value | None -> ()
            | SDeferredBody(references, _) ->
                for name in references do push (DeferredVariableRead name)
            | SBlock ss | SLabel(_, ss) -> body ss
            | SWith(e, ss) -> expr e; body ss
            | SVarDecl ds -> for d in ds do push (Declaration d)
            | SFunctionDecl(_, fn) -> push (Function fn)
            | SIf(c, t, f) ->
                expr c; body t
                match f with Some otherwise -> body otherwise | None -> ()
            | STry(ss, c, f) ->
                body ss
                match c with Some clause -> push (Catch clause) | None -> ()
                match f with Some finallyBody -> body finallyBody | None -> ()
            | SSwitch(e, cases) ->
                expr e
                for c in cases do
                    match c.Test with Some test -> expr test | None -> ()
                    body c.Body
            | SLoop(_, _, i, c, step, ss) ->
                match i with Some initial -> stmt initial | None -> ()
                match c with Some condition -> expr condition | None -> ()
                match step with Some increment -> expr increment | None -> ()
                body ss
            | SBreak _ | SContinue _ | SExportNamed _ -> ()

    /// A visitor enqueues only the edges it wants, in visit order. False
    /// immediately stops the walk, including previously queued siblings.
    let run init visit =
        let pending = ResizeArray<Node>()
        let push = pending.Add
        init push
        pending.Reverse()
        let mutable more = true
        while more && pending.Count <> 0 do
            let i = pending.Count - 1
            let node = pending.[i]
            pending.RemoveAt i
            more <- visit push node
            if pending.Count > i + 1 then pending.Reverse(i, pending.Count - i)
        more

    let body stmts push = for s in stmts do push (Statement s)
    let single node push = push node

    /// Method-call receivers alias the base of their property read. A
    /// declaration/layout walk must not register the same function twice.
    let scopeChildren push = function
        | Function _ -> ()
        | Expression(ECall((ERead(_, _, false) as target), Some _, args, Method, _)) ->
            push (Expression target)
            for arg in args do push (Expression arg)
        | n -> children push n

module Analysis =
    let private count init =
        let pending = System.Collections.Generic.Stack<struct (int * Walk.Node)>()
        let mutable weight = 1
        let push node = pending.Push(struct (weight,node))
        init push
        let mutable nodes = 0
        while pending.Count <> 0 do
            let struct (n,node) = pending.Pop()
            weight <- n
            match node with
            | Walk.Statement(SExportNamed names) -> nodes <- nodes + n * (1 + names.Length)
            | Walk.Statement(SWith(_, body)) -> nodes <- nodes + n; Walk.body body push
            | Walk.Expression(EObject props) ->
                nodes <- nodes + n
                for _, v in props do push (Walk.Expression v)
            | Walk.Expression(ECall(ERead(b,k,_),Some r,args,Method,_)) when obj.ReferenceEquals(b,r) ->
                // The metric counts occurrences, not unique nodes. Count the
                // call and read once apiece, and the shared base twice.
                nodes <- nodes + 2*n
                push (Walk.Key k)
                for arg in args do push (Walk.Expression arg)
                pending.Push(struct (2*n,Walk.Expression b))
            | Walk.Statement _ | Walk.Expression _ | Walk.Declaration _ ->
                nodes <- nodes + n
                Walk.children push node
            | _ -> Walk.children push node
        nodes

    let exprNodeCount expr = count (Walk.single (Walk.Expression expr))
    let stmtNodeCount stmt = count (Walk.single (Walk.Statement stmt))
    let stmtListNodeCount stmts = count (Walk.body stmts)

module Traversal =
    /// Every function directly inside this scope, in declaration order.
    let collectChildFunctions (stmts: Stmt list) : FuncDef list =
        let funcs = ResizeArray<FuncDef>()
        Walk.run (Walk.body stmts) (fun push node ->
            match node with
            | Walk.Function fn -> funcs.Add fn
            | Walk.Statement(SWith(_, body)) -> Walk.body body push
            | _ -> Walk.scopeChildren push node
            true) |> ignore
        List.ofSeq funcs

module Pretty =
    let private propKey = function
        | Named name -> "." + name
        | Computed _ -> "[...]"
        | Private id -> sprintf "#%d" id

    [<Struct>]
    type private ShapePart =
        | ValueShape of depth: int * expr: Expr
        | Text of suffix: string

    let exprShape depth expr =
        let output = System.Text.StringBuilder()
        let work = System.Collections.Generic.Stack<ShapePart>()
        let text (s: string) = output.Append s |> ignore
        work.Push(ValueShape(depth,expr))
        while work.Count <> 0 do
            match work.Pop() with
            | Text s -> text s
            | ValueShape(d,_) when d <= 0 -> text "..."
            | ValueShape(d,e) ->
                let child v = work.Push(ValueShape(d - 1,v))
                let suffix s = work.Push(Text s)
                let unary prefix v ending = text prefix; suffix ending; child v
                match e with
                | ELiteral _ -> text "Literal"
                | EVar name -> text (sprintf "Var(%s)" name)
                | EThis -> text "This"
                | EGlobalThis -> text "GlobalThis"
                | EIntrinsic i -> text (sprintf "Intrinsic(%A)" i)
                | EObject props -> text (sprintf "Object(%d)" props.Length)
                | EArray elems -> text (sprintf "Array(%d)" elems.Length)
                | EFunction fn -> text (sprintf "Function(%A,%d)" fn.Kind fn.Parameters.Length)
                | ERead(b,k,opt) -> unary "Read(" b (sprintf "%s,%b)" (propKey k) opt)
                | EWrite(b,k,_,strict) -> unary "Write(" b (sprintf "%s,%b)" (propKey k) strict)
                | EDelete(b,k) -> unary "Delete(" b (propKey k + ")")
                | ECall(t,_,args,kind,opt) -> unary (sprintf "Call(%A,%b," kind opt) t (sprintf ",%d)" args.Length)
                | EBuiltinCall(name,args) -> text (sprintf "Builtin(%s,%d)" name args.Length)
                | EAwait(id,v) -> unary (sprintf "Await#%d(" id) v ")"
                | EYield(id,None) -> text (sprintf "Yield#%d(None)" id)
                | EYield(id,Some v) -> unary (sprintf "Yield#%d(" id) v ")"
                | EYieldStar(id,v) -> unary (sprintf "YieldStar#%d(" id) v ")"
                | EUnary(_,v) -> unary "Unary(" v ")"
                | EBinary(_,a,b) -> text "Binary("; suffix ")"; child b; suffix ","; child a
                | EConditional(c,t,f) -> text "Cond("; suffix ")"; child f; suffix ","; child t; suffix ","; child c
                | EAssign(a,b) -> text "Assign("; suffix ")"; child b; suffix ","; child a
                | ESequence items -> text (sprintf "Sequence(%d)" items.Length)
        output.ToString()

    let stmtShape depth stmt =
        if depth <= 0 then "..."
        else
            match stmt with
            | SExpr expr -> sprintf "Expr(%s)" (exprShape (depth - 1) expr)
            | SBlock body -> sprintf "Block(%d)" body.Length
            | SVarDecl decls -> sprintf "VarDecl(%d)" decls.Length
            | SFunctionDecl(name, fn) -> sprintf "FunctionDecl(%s,%A)" name fn.Kind
            | SReturn value -> sprintf "Return(%b)" value.IsSome
            | SDeferredBody _ -> "DeferredBody"
            | SThrow _ -> "Throw"
            | SIf _ -> "If"
            | SBreak label -> sprintf "Break(%A)" label
            | SContinue label -> sprintf "Continue(%A)" label
            | SLabel(name, _) -> sprintf "Label(%s)" name
            | STry _ -> "Try"
            | SSwitch(_, cases) -> sprintf "Switch(%d)" cases.Length
            | SLoop(_, kind, _, _, _, _) -> sprintf "Loop(%A)" kind
            | SWith _ -> "With"
            | SExportDefault _ -> "ExportDefault"
            | SExportNamed names -> sprintf "ExportNamed(%d)" names.Length
