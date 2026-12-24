module Dinah.Validate

open Dinah.Parser.Ast

let rec private validateBlockCore (errors: ResizeArray<string>) (ast: Block) =
    List.iter (validateBlockItemCore errors) ast

and private validateBlockItemCore (errors: ResizeArray<string>) (item: BlockItem) =
    match item with
    | Stmt stmt -> validateExprCore errors stmt
    | BlockDecl(FunDecl(_, paramList, expr)) ->
        validateParamListCore errors paramList
        validateExprCore errors expr
    | _ -> ()

and private validateExprCore (errors: ResizeArray<string>) (expr: Expr) =
    match expr with
    | Located(_, inner) -> validateExprCore errors inner
    | BinaryOp(_, lhs, rhs) ->
        validateExprCore errors lhs
        validateExprCore errors rhs
    | Lambda(paramList, body) ->
        validateParamListCore errors paramList
        validateExprCore errors body
    | Tuple(items, tail) | List(items, tail) ->
        List.iter (validateExprCore errors) items
        Option.iter (validateExprCore errors) tail
    | _ -> ()

and private validateParamListCore (errors: ResizeArray<string>) ((ls, _): FunParam) =
    let rec visit (acc: Set<string>) (p: BindPattern) : Set<string> =
        match p with
        | BindName name ->
            if acc.Contains name then
                errors.Add $"Duplicate argument name: {name}"
                acc
            elif name <> "_" then
                acc.Add name
            else
                acc
        | BindTuple args ->
            List.fold visit acc args
        | BindFields names ->
            List.fold (fun seen name -> visit seen (BindName name)) acc names
    ignore (List.fold visit Set.empty ls)

let validateBlock (ast: Block) : string list =
    let errors = ResizeArray<string>()
    validateBlockCore errors ast
    Seq.toList errors

let validateExpr (expr: Expr) : string list =
    let errors = ResizeArray<string>()
    validateExprCore errors expr
    Seq.toList errors
