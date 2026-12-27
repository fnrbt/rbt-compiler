module Dinah.LowerSyntax

open Dinah.Util
open Dinah.Parser.Ast
module C = Dinah.Core

let call f args =
    C.Call(f, args, None)

let send o m args =
    C.Send(o, m, args, None)

let bindPattern (pat: BindPattern) (value: C.Expr) (body: C.Expr) =
    let rec bind incoming pat body =
        match pat with
        | BindName "_" -> C.Seq(incoming, body)
        | BindName name -> C.Let(name, incoming, body)
        | BindFields names ->
            let tmp = gensym "fields"
            let project name rest = C.Let(name, send (C.Ident tmp) name [], rest)
            C.Let(tmp, incoming, List.foldBack project names body)
        | BindTuple args ->
            let tmp = gensym "tuple"
            let element (i: int, child) rest =
                bind (send (C.Ident tmp) "[]" [C.Literal(Dinah.Literal.Int(bigint i))]) child rest
            C.Let(tmp, incoming, List.foldBack element (List.indexed args) body)
    bind value pat body

let bindPatternMulti (ls: (BindPattern * C.Expr) list) (body: C.Expr) =
    List.foldBack (fun (pat, expr) acc -> bindPattern pat expr acc) ls body

let bindArgPattern p body =
    match p with
    | BindName name -> name, body
    | BindTuple _ | BindFields _ ->
        let tmp = gensym "tmp"
        tmp, bindPattern p (C.Ident tmp) body

let bindArgPatterns (ps: BindPattern list) (body: C.Expr) =
    List.foldBack (fun p (names, expr) ->
        match p with
        | BindName name -> (name :: names, expr)
        | BindTuple _ | BindFields _ ->
            let tmp = gensym "tmp"
            let tmpExpr = C.Ident tmp
            tmp :: names, bindPattern p tmpExpr expr
    ) ps ([], body)

let lowerEnum (cases: EnumDef) =
    let constr (name, fields) =
        name, (fields, None),
        C.Object("$self", [], None, [
            ("visit", (["$visitor"], None),
                send (C.Ident "$visitor") name (List.map C.Ident fields))
        ], [], None)
    C.Object("$self", [], None, List.map constr cases, [], None)

let private functionBody body = C.Escape("$return", body)
let private stop value = send (C.Ident "$break") "call" [value]
let private step values = send (C.Ident "$continue") "call" values

let private loop bindings body =
    let initial = bindings |> List.map (fun (name, value) -> name, gensym "initial", value)
    let params' = initial |> List.map (fun (name, slot, _) -> name, C.Ident slot)
    let control name body =
        let escape = gensym "exit"
        C.Escape(escape, C.Let(name, C.CallSpecial("d/control", [C.Ident escape]), body))
    let run = control "$break" (C.For(params', control "$continue" body))
    List.foldBack (fun (_, slot, value) body -> C.Let(slot, value, body)) initial run

let optVoid f exprOpt =
    match exprOpt with
    | Some expr -> f expr
    | None -> C.Literal Dinah.Literal.Void

let private slotName name = "$slot:" + name

let rec private lower slots (e: Expr) =
    let lowerExpr = lower slots
    let lowerBlock = lowerItems slots
    match e with
    | Located(location, e) -> C.Located(location, lowerExpr e)
    | Literal l -> C.Literal l
    | Ident i -> C.Ident i
    | Regex r -> C.CallSpecial("regex", [C.Literal(Dinah.Literal.String r)])
    | Lambda((ps, restOpt), body) ->
        let names, expr = bindArgPatterns ps (lowerExpr body)
        C.Lambda((names, restOpt), functionBody expr)
    | BinaryOp("eq", lhs, rhs) -> C.Equals(lowerExpr lhs, lowerExpr rhs)
    | BinaryOp("neq", lhs, rhs) -> C.NotEquals(lowerExpr lhs, lowerExpr rhs)
    | BinaryOp("!=", lhs, rhs) -> C.CallSpecial("not", [send (lowerExpr lhs) "==" [lowerExpr rhs]])
    | BinaryOp("&&", lhs, rhs) ->
        let tmp = gensym "and"
        C.Let(tmp, lowerExpr lhs, C.If(C.Ident tmp, lowerExpr rhs, C.Ident tmp))
    | BinaryOp("||", lhs, rhs) ->
        let tmp = gensym "or"
        C.Let(tmp, lowerExpr lhs, C.If(C.Ident tmp, C.Ident tmp, lowerExpr rhs))
    | BinaryOp("??", lhs, rhs) ->
        let tmp = gensym "coalesce"
        C.Let(tmp, lowerExpr lhs, C.If(C.NotEquals(C.Ident tmp, C.Literal Dinah.Literal.Null), C.Ident tmp, lowerExpr rhs))
    | BinaryOp(op: string, lhs, rhs) ->
        send (lowerExpr lhs) op [lowerExpr rhs]
    | UnaryOp("!", expr) ->
        C.CallSpecial("not", [lowerExpr expr])
    | UnaryOp(op, expr) ->
        send (lowerExpr expr) op []
    | Call(DotAccess(obj, field), args, rest) ->
        C.Send(lowerExpr obj, field, List.map lowerExpr args, Option.map lowerExpr rest)
    | Assign(DotAccess(obj, field), rhs) ->
        C.SendSetter(lowerExpr obj, field, lowerExpr rhs)
    | DotAccess(obj, field) ->
        send (lowerExpr obj) field []
    | Assign(IndexAccess(obj, index), rhs) ->
        send (lowerExpr obj) "[]=" [lowerExpr index; lowerExpr rhs]
    | IndexAccess(obj, index) ->
        send (lowerExpr obj) "[]" [lowerExpr index]
    | Call(SafeDotAccess(obj, field), args, rest) ->
        let sym = gensym "tmp"
        C.Let(sym, lowerExpr obj,
            C.If(C.NotEquals(C.Ident sym, C.Literal Dinah.Literal.Null),
                C.Send(C.Ident sym, field, List.map lowerExpr args, Option.map lowerExpr rest),
                C.Literal Dinah.Literal.Null))
    | Assign(SafeDotAccess(obj, field), rhs) ->
        let sym = gensym "tmp"
        C.Let(sym, lowerExpr obj,
            C.If(C.NotEquals(C.Ident sym, C.Literal Dinah.Literal.Null),
                C.SendSetter(C.Ident sym, field, lowerExpr rhs),
                C.Literal Dinah.Literal.Null))
    | Assign(SafeIndexAccess(obj, index), rhs) ->
        let sym = gensym "tmp"
        C.Let(sym, lowerExpr obj,
            C.If(C.NotEquals(C.Ident sym, C.Literal Dinah.Literal.Null),
                send (C.Ident sym) "[]=" [lowerExpr index; lowerExpr rhs],
                C.Literal Dinah.Literal.Null))
    | SafeDotAccess(obj, field) ->
        let sym = gensym "tmp"
        C.Let(sym, lowerExpr obj,
            C.If(C.NotEquals(C.Ident sym, C.Literal Dinah.Literal.Null),
                send (C.Ident sym) field [],
                C.Literal Dinah.Literal.Null))
    | SafeIndexAccess(obj, index) ->
        let sym = gensym "tmp"
        C.Let(sym, lowerExpr obj,
            C.If(C.NotEquals(C.Ident sym, C.Literal Dinah.Literal.Null),
                send (C.Ident sym) "[]" [lowerExpr index],
                C.Literal Dinah.Literal.Null))
    | Assign(Ident name, rhs) ->
        C.Assign(name, lowerExpr rhs)
    | Assign _ -> failwith $"Unsupported assignment: {e}"
    | Call(func, args, rest) ->
        C.Send(lowerExpr func, "call", List.map lowerExpr args, Option.map lowerExpr rest)
    | If(cond, yes, no) ->
        C.If(lowerExpr cond, lowerExpr yes,
            match no with Some e -> lowerExpr e | None -> C.Literal Dinah.Literal.Void)
    | While(cond, body) ->
        loop [] (C.If(lowerExpr cond, C.Seq(lowerBlock body, step []), stop (C.Literal Dinah.Literal.Void)))
    | ForIn(args, expr, body) ->
        let name, body = bindArgPattern args (lowerBlock body)
        let visit = C.Lambda(([name; "$break"; "$continue"], None), body)
        C.CallSpecial("for/in", [lowerExpr expr; visit])
    | For(args, body) ->
        let ps = List.map fst args
        let names, body = bindArgPatterns ps (lowerBlock body)
        let bindings = List.zip names (List.map (fun (_, v) -> lowerExpr v) args)
        loop bindings body
    | Tuple(items, rest) | List(items, rest) ->
        let ctor = match e with Tuple _ -> "tuple" | _ -> "make-dinah-list"
        let args = List.map lowerExpr items
        match rest with
        | None -> C.CallSpecial(ctor, args)
        | Some tail ->
            let items = C.CallSpecial("append", [C.CallSpecial("list", args); C.CallSpecial("dinah-list-items", [lowerExpr tail])])
            if ctor = "tuple" then items else C.CallSpecial("items->dinah-list", [items])
    | Record fields ->
        let values = fields |> List.map (fun (name, value) -> name, gensym "field", lowerExpr value)
        let methods = values |> List.map (fun (name, slot, _) -> name, ([], None), C.Ident slot)
        List.foldBack (fun (_, slot, value) body -> C.Let(slot, value, body))
            values (C.Object("$self", [], None, methods, [], None))
    | Map items ->
        C.CallSpecial("make-dinah-map", List.collect (fun (key, value) -> [lowerExpr key; lowerExpr value]) items)
    | Object items -> lowerObject slots [] items
    | Extend(ls, items) -> lowerObject slots ls items
    | Block items -> lowerBlock items
    | Return expr -> call (C.Ident "$return") [optVoid lowerExpr expr]
    | Break expr -> stop (optVoid lowerExpr expr)
    | Continue ls -> step (List.map lowerExpr ls)
    | Yield expr -> C.Yield(optVoid lowerExpr expr)
    | Resume name -> C.Resume name
    | Throw(location, expr) -> C.Throw(location, lowerExpr expr)
    | Try(body, catches) ->
        let lowerCatch (pat, guardOpt, handler) =
            let body = lowerBlock handler
            match guardOpt with
            | None ->
                let arg, body = bindArgPattern pat body
                arg, None, body
            | Some guard ->
                let next = gensym "next"
                let clause = C.If(lowerExpr guard, body, call (C.Ident next) [])
                let arg, clause = bindArgPattern pat clause
                arg, Some next, clause
        C.Try(lowerBlock body, List.map lowerCatch catches)
    | Case(expr, cases, elseOpt) -> lowerCase slots expr cases elseOpt
    | Enum cases -> lowerEnum cases
    | DynamicIdent name ->
        if not (Set.contains name slots) then failwith ("unbound dynamic variable: $" + name)
        send (C.Ident(slotName name)) "get" []

and private lowerItems slots (items: BlockItem list) =
    let lowerExpr = lower slots
    let lowerBlock = lowerItems slots
    let rec letRec funs ls =
        match ls with
        | BlockDecl(FunDecl(name, (args, restOpt), body)) :: rest ->
            let args, body = bindArgPatterns args (lowerExpr body)
            let f = (name, (args, restOpt), functionBody body)
            letRec (f :: funs) rest
        | rest -> C.LetRec(List.rev funs, lowerBlock rest)
    match items with
    | BlockDecl(VarDecl ls) :: rest ->
        bindPatternMulti (List.map (fun (p, v) -> p, lowerExpr v) ls) (lowerBlock rest)
    | BlockDecl(FunDecl _) :: _ ->
        letRec [] items
    | BlockDecl(EnumDecl(name, cases)) :: rest ->
        C.Let(name, lowerEnum cases, lowerBlock rest)
    | DynamicVarDecl ls :: rest ->
        let rec bind slots = function
            | [] -> lowerItems slots rest
            | (name, expr) :: more ->
                let slot = slotName name
                let value = lower slots expr
                if Set.contains name slots then
                    let cleanup = gensym "restore"
                    C.Let(cleanup, send (C.Ident slot) "bind" [value],
                          C.Defer(send (C.Ident cleanup) "call" [], bind slots more))
                else
                    C.Let(slot, send (C.Ident "$dynamic") "call" [value], bind (Set.add name slots) more)
        bind slots ls
    | Defer handler :: rest ->
        C.Defer(lowerBlock handler, lowerBlock rest)
    | CoroutineDecl(name, body) :: rest ->
        let coroFun = C.Lambda(([], None), lowerBlock body)
        C.Let(name, C.CallSpecial("$coroutine", [coroFun]), lowerBlock rest)
    | [Stmt expr] ->
        lowerExpr expr
    | Stmt expr :: rest ->
        C.Seq(lowerExpr expr, lowerBlock rest)
    | [] -> C.Literal Dinah.Literal.Void

and private lowerObject slots (extends: Expr list) (items: ObjectItem list) =
    let lowerExpr = lower slots
    let rec doMethods proxyTarget methods setters items =
        match items with
        | MethodDecl(name, (args, restOpt), body) :: rest ->
            let args, body = bindArgPatterns args (lowerExpr body)
            let f = name, (args, restOpt), functionBody body
            doMethods proxyTarget (f :: methods) setters rest
        | SetterDecl(name, (args, restOpt), body) :: rest ->
            let args, body = bindArgPatterns args (lowerExpr body)
            let f = name, (args, restOpt), functionBody body
            doMethods proxyTarget methods (f :: setters) rest
        | [] -> C.Object("this", List.map lowerExpr extends, proxyTarget, List.rev methods, List.rev setters, None)
        | _ -> failwith "Method declarations must follow all other declarations"
    let rec letRec proxyTarget funs ls =
        match ls with
        | ObjectDecl(FunDecl(name, (args, restOpt), body)) :: rest ->
            let args, body = bindArgPatterns args (lowerExpr body)
            let f = (name, (args, restOpt), functionBody body)
            letRec proxyTarget (f :: funs) rest
        | rest -> C.LetRec(List.rev funs, top proxyTarget rest)
    and top proxyTarget items =
        match items with
        | ObjectDecl(VarDecl decls) :: rest ->
            bindPatternMulti (List.map (fun (p, v) -> p, lowerExpr v) decls) (top proxyTarget rest)
        | ObjectDecl(FunDecl _) :: _ ->
            letRec proxyTarget [] items
        | ObjectDecl(EnumDecl(name, cases)) :: rest ->
            C.Let(name, lowerEnum cases, top proxyTarget rest)
        | Proxy _ :: _ when Option.isSome proxyTarget ->
            failwith "Only one proxy clause is allowed"
        | Proxy expr :: rest ->
            top (Some(lowerExpr expr)) rest
        | rest -> doMethods proxyTarget [] [] rest
    top None items

and private lowerCase slots (e: Expr) (cases: (string * string list * Expr) list) (elseOpt: Expr option) =
    let lowerExpr = lower slots
    let handler (name, fields, body): C.Method = name, (fields, None), lowerExpr body
    let methods: C.Method list = List.map handler cases
    send (lowerExpr e) "visit" [C.Object("$visitor", [], None, methods, [], Option.map lowerExpr elseOpt)]

let lowerExpr e = lower Set.empty e
