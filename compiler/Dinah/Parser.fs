module Dinah.Parser

open Dinah.Literal

module Ast =
    type BindPattern = BindName of string | BindTuple of BindPattern list | BindFields of string list
    type FunParam = BindPattern list * string option
    type EnumDef = (string * string list) list

    type Expr =
        | Located of string * Expr
        | Literal of Literal
        | Ident of string
        | BinaryOp of string * Expr * Expr
        | UnaryOp of string * Expr
        | Regex of string
        | Call of Expr * Expr list * Expr option
        | Assign of Expr * Expr
        | DotAccess of Expr * string
        | IndexAccess of Expr * Expr
        | SafeDotAccess of Expr * string
        | SafeIndexAccess of Expr * Expr
        | Case of Expr * (string * string list * Expr) list * Expr option
        | If of Expr * Expr * Expr option
        | Tuple of Expr list * Expr option
        | List of Expr list * Expr option
        | Record of (string * Expr) list
        | Map of (Expr * Expr) list
        | Lambda of FunParam * Expr
        | Object of Object
        | Extend of Expr list * Object
        | Block of Block
        | While of Expr * Block
        | ForIn of BindPattern * Expr * Block
        | For of (BindPattern * Expr) list * Block
        | Return of Expr option
        | Break of Expr option
        | Continue of Expr list
        | Throw of location: string * value: Expr
        | Try of Block * (BindPattern * Expr option * Block) list
        | Enum of EnumDef
        | Yield of Expr option
        | Resume of string
        | DynamicIdent of string

    and Decl =
        | VarDecl of (BindPattern * Expr) list
        | FunDecl of string * FunParam * Expr
        | EnumDecl of string * EnumDef

    and BlockItem =
        | Stmt of Expr
        | Defer of Block
        | DynamicVarDecl of (string * Expr) list
        | CoroutineDecl of string * Block
        | BlockDecl of Decl

    and Block = BlockItem list

    and ObjectItem =
        | MethodDecl of string * FunParam * Expr
        | SetterDecl of string * FunParam * Expr
        | ObjectDecl of Decl
        | Proxy of Expr

    and Object = ObjectItem list

open Ast
open FParsec

let horizontal: Parser<unit, unit> =
    skipAnyOf " \t" <|> (skipChar '#' >>. skipRestOfLine false)
let ws = skipMany (horizontal <|> skipNewline)
let wsNoNewline = skipMany horizontal

let keywordSet = Set.ofList [
  "if"
  "then"
  "else"
  "enum"
  "try"
  "case"
  "catch"
  "for"
  "while"
  "do"
  "null"
  "true"
  "false"
  "this"
  "return"
  "break"
  "continue"
  "throw"
  "finally"
  "object"
  "extend"
  "in"
  "var"
  "fun"
  "coroutine"
  "yield"
  "resume"
  "eq"
  "neq"
]

let pnumber: Parser<bigint, unit> =
    let hexadecimal =
        pstringCI "0x" >>. many1Chars hex
        |>> fun digits -> bigint.Parse("0" + digits, System.Globalization.NumberStyles.AllowHexSpecifier)
    hexadecimal <|> (many1Chars digit |>> fun digits -> bigint.Parse(digits))

let pregex =
    pchar '@' >>.
    pchar '/' >>.
    manyChars (noneOf "/\\" <|> (pchar '\\' >>. anyChar)) .>>
    pchar '/'

let pbareword =
    pipe2
        (letter <|> pchar '_')
        (manyChars (letter <|> digit <|> pchar '_'))
        (fun h t -> string h + t)

let kw word =
    attempt (pbareword >>= fun w ->
        if w = word then preturn ()
        else fail $"expected {word}")

let private location (pos: Position) =
    let name = if pos.StreamName = "" then "<input>" else pos.StreamName
    $"{name}:{pos.Line}:{pos.Column}"

let stringLiteral =
    let escaped = skipChar '\\' >>. choice [
        skipChar 'n' >>% '\n'; skipChar 'r' >>% '\r'; skipChar 't' >>% '\t'
        skipChar '"' >>% '"'; skipChar '\\' >>% '\\' ]
    between (skipChar '"') (skipChar '"') (manyChars (noneOf "\"\\" <|> escaped))

let ident = pbareword >>= fun w ->
    if not (Set.contains w keywordSet) then preturn w
    else fail $"'{w}' is a reserved keyword"

let innerExpr, exprRef = createParserForwardedToRef<Expr, unit>()
let lineExpr, lineExprRef = createParserForwardedToRef<Expr, unit>()
let block, blockRef = createParserForwardedToRef<Block, unit>()
let object, objectRef = createParserForwardedToRef<Object, unit>()

let commaSep p = sepBy (p .>> ws) (pchar ',' >>. ws)
let comma1Sep p = sepBy1 (p .>> ws) (pchar ',' >>. ws)

let lineCommaSep p = sepBy (p .>> wsNoNewline) (pchar ',' >>. ws)

let delimitCommaSep openDelim closeDelim p =
    between (pchar openDelim >>. ws) (pchar closeDelim) (commaSep p)

let exprSeq =
    pipe3
        (innerExpr .>> ws)
        (many (attempt (pchar ',' >>. ws >>. innerExpr .>> ws)))
        (opt (attempt (pchar ',' >>. ws >>. pstring "..." >>. ws >>. innerExpr .>> ws)))
        (fun a b c -> a :: b, c)
    <|>
    (opt (pstring "..." >>. ws >>. (innerExpr .>> ws))
    |>> fun restOpt -> [], restOpt)

let listExpr = between (pchar '[' >>. ws) (pchar ']') exprSeq |>> List

let tuple = between (pchar '(' >>. ws) (ws >>. pchar ')') exprSeq |>> Tuple

let recordExpr =
    let field =
        pbareword .>> ws >>= fun name ->
            let explicit = pchar ':' >>. ws >>. innerExpr
            let shorthand =
                if keywordSet.Contains name then fail "expected ':' after reserved field name"
                else preturn (Ident name)
            (explicit <|> shorthand) |>> fun value -> name, value
    delimitCommaSep '{' '}' field
    |>> Record

let mapExpr =
    attempt (pchar '{' >>. ws >>. pstring "=>" >>. ws >>. pchar '}' >>% Map [])
    <|> (delimitCommaSep '{' '}' (innerExpr .>> ws .>> pstring "=>" .>> ws .>>. innerExpr) |>> Map)

let caseRest =
    let caseOrElse =
        choice [
            kw "else" >>. ws >>. preturn None
            pbareword .>> ws .>>. (pchar '(' >>. ws >>. commaSep pbareword .>> pchar ')')
                |>> Some
        ]
    let case =
        caseOrElse .>> ws .>> pstring "=>" .>> ws .>>. innerExpr .>> ws .>> optional (pchar ';' >>. ws)
    let rec sort ls cases elseOpt =
        match ls with
        | [] -> List.rev cases, elseOpt
        | (Some(name, fields), expr) :: rest -> sort rest ((name, fields, expr) :: cases) elseOpt
        | (None, expr) :: rest ->
            match elseOpt with
            | Some _ -> failwith "Multiple else cases"
            | None -> sort rest cases (Some expr)
    ws >>. innerExpr .>> ws .>>. (pchar '{' >>. ws >>. many case .>> pchar '}')
    |>> fun (expr, cases) ->
        let cases, elseOpt = sort cases [] None
        expr, cases, elseOpt

let rec toBindPattern e =
    match e with
    | Ident name -> Result.Ok(BindName name)
    | Tuple(_, Some _) -> Result.Error "Rest parameter not allowed in bind pattern"
    | Tuple(elements, None) ->
        let rec loop i acc =
            match i with
            | [] -> Result.Ok(List.rev acc)
            | el :: rest ->
                match toBindPattern el with
                | Result.Ok x -> loop rest (x :: acc)
                | Result.Error msg -> Result.Error(sprintf "In tuple element %d: %s" (List.length acc) msg)
        match loop elements [] with
        | Result.Error e -> Result.Error e
        | Result.Ok args -> Result.Ok(BindTuple args)
    | other -> Result.Error(sprintf "Expected identifier or tuple in argument list, got: %A" other)

let toParamList e : Result<FunParam, string> =
    match e with
    | Ident name -> Result.Ok([BindName name], None)
    | Tuple(elements, restOpt) ->
        let rec loop ls acc =
            match ls with
            | [] -> Result.Ok(List.rev acc)
            | el :: rest ->
                match toBindPattern el with
                | Result.Ok x -> loop rest (x :: acc)
                | Result.Error msg -> Result.Error(sprintf "In tuple element %d: %s" (List.length acc) msg)
        match loop elements [] with
        | Result.Error e -> Result.Error e
        | Result.Ok args ->
            match restOpt with
            | Some(Ident name) -> Result.Ok(args, Some name)
            | None -> Result.Ok(args, None)
            | _ -> Result.Error "Rest parameter must be an identifier"
    | other -> Result.Error(sprintf "Expected identifier or tuple in argument list, got: %A" other)

let mapResult p f =
    p >>= fun x ->
        match f x with
        | Result.Ok y -> preturn y
        | Result.Error msg -> fail msg

let paramList = mapResult tuple toParamList

let bindPattern = ident |>> BindName <|> mapResult tuple toBindPattern

let forRest =
    ws >>. commaSep (bindPattern .>> ws .>> pchar '=' .>> ws .>>. innerExpr) .>>. block
    |>> fun (bindings, body) -> For(bindings, body)

let forInRest =
    pipe3
        (ws >>. bindPattern .>> ws)
        (kw "in" >>. ws >>. innerExpr)
        (ws >>. block)
        (fun bindings cond body -> ForIn(bindings, cond, body))

let enumBody =
    let case =
        pbareword .>> ws .>>. (pchar '(' >>. ws >>. commaSep pbareword .>> pchar ')')
    between (pchar '{' >>. ws) (pchar '}') (many (case .>> ws))

let rec expr wsSoft =
    let arrow lhs rhs =
        match toParamList lhs with
        | Result.Ok funArgs -> Lambda(funArgs, rhs)
        | Result.Error msg -> failwith msg
    let assign lhs rhs =
        match lhs with
        | Ident _
        | DotAccess _
        | IndexAccess _
        | SafeDotAccess _
        | SafeIndexAccess _ -> Assign(lhs, rhs)
        | _ -> failwith "Invalid left-hand side of assignment"
    let opp = new OperatorPrecedenceParser<Expr, unit, unit>()

    opp.AddOperator(PrefixOperator("-", ws, 11, true, fun x -> UnaryOp("-", x)))
    opp.AddOperator(PrefixOperator("!", ws, 11, true, fun x -> UnaryOp("!", x)))
    opp.AddOperator(PrefixOperator("~", ws, 11, true, fun x -> UnaryOp("~", x)))

    opp.AddOperator(InfixOperator("*", ws, 10, Associativity.Left, fun x y -> BinaryOp("*", x, y)))
    opp.AddOperator(InfixOperator("/", ws, 10, Associativity.Left, fun x y -> BinaryOp("/", x, y)))
    opp.AddOperator(InfixOperator("//", ws, 10, Associativity.Left, fun x y -> BinaryOp("//", x, y)))
    opp.AddOperator(InfixOperator("%", ws, 10, Associativity.Left, fun x y -> BinaryOp("%", x, y)))

    opp.AddOperator(InfixOperator("+", ws, 9, Associativity.Left, fun x y -> BinaryOp("+", x, y)))
    opp.AddOperator(InfixOperator("-", ws, 9, Associativity.Left, fun x y -> BinaryOp("-", x, y)))

    opp.AddOperator(InfixOperator("<<", ws, 8, Associativity.Left, fun x y -> BinaryOp("<<", x, y)))
    opp.AddOperator(InfixOperator(">>", ws, 8, Associativity.Left, fun x y -> BinaryOp(">>", x, y)))

    opp.AddOperator(InfixOperator("<", ws, 7, Associativity.Left, fun x y -> BinaryOp("<", x, y)))
    opp.AddOperator(InfixOperator("<=", ws, 7, Associativity.Left, fun x y -> BinaryOp("<=", x, y)))
    opp.AddOperator(InfixOperator(">", ws, 7, Associativity.Left, fun x y -> BinaryOp(">", x, y)))
    opp.AddOperator(InfixOperator(">=", ws, 7, Associativity.Left, fun x y -> BinaryOp(">=", x, y)))

    opp.AddOperator(InfixOperator("==", ws, 6, Associativity.Left, fun x y -> BinaryOp("==", x, y)))
    opp.AddOperator(InfixOperator("!=", ws, 6, Associativity.Left, fun x y -> BinaryOp("!=", x, y)))
    opp.AddOperator(InfixOperator("eq", ws, 6, Associativity.Left, fun x y -> BinaryOp("eq", x, y)))
    opp.AddOperator(InfixOperator("neq", ws, 6, Associativity.Left, fun x y -> BinaryOp("neq", x, y)))

    opp.AddOperator(InfixOperator("&", ws, 5, Associativity.Left, fun x y -> BinaryOp("&", x, y)))
    opp.AddOperator(InfixOperator("^", ws, 5, Associativity.Left, fun x y -> BinaryOp("^", x, y)))
    opp.AddOperator(InfixOperator("|", ws, 5, Associativity.Left, fun x y -> BinaryOp("|", x, y)))

    opp.AddOperator(InfixOperator("&&", ws, 4, Associativity.Left, fun x y -> BinaryOp("&&", x, y)))
    opp.AddOperator(InfixOperator("||", ws, 3, Associativity.Left, fun x y -> BinaryOp("||", x, y)))

    opp.AddOperator(InfixOperator("??", ws, 2, Associativity.Right, fun x y -> BinaryOp("??", x, y)))
    opp.AddOperator(InfixOperator("->", ws, 1, Associativity.Right, arrow))
    opp.AddOperator(InfixOperator("=", notFollowedBy (pchar '>') >>. ws, 1, Associativity.Right, assign))

    opp.TermParser <- factor wsSoft
    opp.ExpressionParser

and factor wsSoft =
    let postfix = choice [
        between (pchar '(' .>> ws) (ws >>. pchar ')') exprSeq
            |>> fun (args, restOpt) -> fun e -> Call(e, args, restOpt)
        pchar '.' >>. ws >>. pbareword
            |>> fun field -> fun e -> DotAccess(e, field)
        between (pchar '[' .>> ws) (ws >>. pchar ']') innerExpr
            |>> fun index -> fun e -> IndexAccess(e, index)
        attempt (pchar '?' >>. ws >>. pchar '.' >>. ws >>. pbareword)
            |>> fun field -> fun e -> SafeDotAccess(e, field)
        attempt (between (pchar '?' >>. ws >>. pchar '[' >>. ws) (ws >>. pchar ']') innerExpr)
            |>> fun index -> fun e -> SafeIndexAccess(e, index)
    ]
    atom wsSoft .>>. (wsSoft >>. many (postfix .>> wsSoft))
    |>> fun (e, ops) -> List.fold (fun acc op -> op acc) e ops

and ifExpr wsSoft =
    let rest = choice [
        kw "then" >>. ws >>. innerExpr .>> ws
        .>>. (kw "else" >>. ws >>. expr wsSoft |>> Some)

        block |>> Block .>>.
        opt (attempt (ws >>. kw "else") >>. ws >>.
             ((block |>> Block) <|> (kw "if" >>= fun () -> ifExpr wsSoft)))
    ]
    ws >>. innerExpr .>> ws .>>. rest
    |>> fun (cond, (thenExpr, elseExpr)) -> If(cond, thenExpr, elseExpr)

and exprOrNull wsSoft = wsSoft >>. opt (expr wsSoft)

and atom wsSoft = choice [
    pnumber |>> Int |>> Literal
    stringLiteral |>> String |>> Literal
    pregex |>> Regex
    tuple |>> fun t ->
        match t with
        | Tuple([x], None) -> x
        | _ -> t
    listExpr
    pchar '$' >>. pbareword |>> DynamicIdent
    attempt recordExpr
    attempt mapExpr

    skipChar ':' >>. pbareword |>> Symbol |>> Literal
    getPosition .>> kw "throw" >>= fun pos ->
        ws >>. expr wsSoft |>> fun value -> Throw(location pos, value)

    pbareword >>= fun word ->
        match word with
        | "case" -> caseRest |>> Case
        | "null" -> preturn (Literal Null)
        | "true" -> preturn (Literal(Bool true))
        | "false" -> preturn (Literal(Bool false))
        | "this" -> preturn (Ident "this")
        | "if" -> ifExpr wsSoft
        | "do" -> ws >>. block |>> Block
        | "while" -> ws >>. innerExpr .>> ws .>>. block |>> fun (cond, body) -> While(cond, body)
        | "for" -> choice [ attempt forRest; attempt forInRest ]
        | "return" -> exprOrNull wsSoft |>> Return
        | "break" -> exprOrNull wsSoft |>> Break
        | "continue" -> wsNoNewline >>. lineCommaSep lineExpr |>> Continue
        | "try" -> tryRest wsSoft
        | "object" -> ws >>. object |>> Object
        | "extend" -> ws >>. comma1Sep innerExpr .>> ws .>>. object |>> Extend
        | "enum" -> ws >>. enumBody |>> Enum
        | "resume" -> ws >>. pbareword |>> Resume
        | "yield" -> ws >>. exprOrNull wsSoft |>> Yield
        | _ when not (Set.contains word keywordSet) -> preturn (Ident word)
        | _ -> failwithf "Unexpected keyword: %s" word
]

and tryRest wsSoft =
    ws >>. block .>>. many (
        pipe3
            (attempt (ws >>. kw "catch") >>. ws >>. bindPattern .>> ws)
            (opt (kw "if" >>. ws >>. innerExpr .>> ws))
            (ws >>. block)
            (fun name cond body -> name, cond, body)
    ) |>> Try

let varOrDynamicVarDecl =
    let fields =
        between (pchar '{' >>. ws) (pchar '}') (comma1Sep ident)
        >>= fun names ->
            if List.distinct names <> names then fail "duplicate field binding"
            else preturn (BindFields names)
    let lhs = choice [ (fields <|> bindPattern) |>> Choice1Of2; pchar '$' >>. pbareword |>> Choice2Of2 ]
    let item = lhs .>> ws .>>. (pstring "=" >>. ws >>. lineExpr .>> wsNoNewline)
    let decl = kw "var" >>. ws >>. sepBy item (pchar ',' >>. ws)
    let rec loop vars dyns defs =
        match defs, vars, dyns with
        | (Choice1Of2 bindPattern, expr) :: rest, _, [] ->
            loop ((bindPattern, expr) :: vars) [] rest
        | (Choice2Of2 name, expr) :: rest, [], _ ->
            loop [] ((name, expr) :: dyns) rest
        | [], _, [] -> Choice1Of2(VarDecl(List.rev vars))
        | [], [], _ -> Choice2Of2(List.rev dyns)
        | _ -> failwith "Can't have both dynamic and regular variables in same var declaration"
    decl |>> loop [] []

let funDecl =
    tuple3
        (kw "fun" >>. ws >>. pbareword)
        (ws >>. paramList)
        (ws >>. choice [
            pstring "=" >>. ws >>. lineExpr
            block |>> Block
        ])
        |>> FunDecl

let funOrEnumDecl =
    choice [
        funDecl
        attempt (kw "enum" >>. ws >>. pbareword .>> ws .>>. enumBody) |>> EnumDecl
    ]

let blockSep p =
    let sep = anyOf ";\n" >>. ws
    skipMany sep >>. sepEndBy (p .>> wsNoNewline) (skipMany1 sep)

let blockLike p =
    between (pchar '{' .>> ws) (ws >>. pchar '}') (blockSep p)

let blockItem = choice [
    varOrDynamicVarDecl |>> fun decl ->
        match decl with
        | Choice1Of2 d -> BlockDecl d
        | Choice2Of2 d -> DynamicVarDecl d
    kw "coroutine" >>. ws >>. pbareword .>> ws .>>. block |>> CoroutineDecl
    funOrEnumDecl |>> BlockDecl
    kw "defer" >>. ws >>. block |>> Defer
    attempt lineExpr |>> Stmt
]

blockRef.Value <- blockLike blockItem

objectRef.Value <-
    let setter =
        pipe3
            (attempt (kw "set" >>. ws >>. ident) .>> ws)
            (paramList .>> ws)
            (choice [
                pstring "=" >>. ws >>. lineExpr
                block |>> Block
            ])
            (fun name args body -> SetterDecl(name, args, body))
    let method =
        tuple3
            (choice [ ident; stringLiteral ] .>> ws)
            (paramList .>> ws)
            (choice [
                pstring "=" >>. ws >>. lineExpr
                block |>> Block
            ])
            |>> fun (name, args, body) -> MethodDecl(name, args, body)
    let objectItem = choice [
        varOrDynamicVarDecl |>> fun decl ->
            match decl with
            | Choice1Of2 d -> ObjectDecl d
            | Choice2Of2 _ -> failwith "dynamic variables not allowed in object definition"
        funOrEnumDecl |>> ObjectDecl
        setter
        attempt method
        kw "proxy" >>. ws >>. lineExpr |>> Proxy
    ]
    blockLike objectItem

exprRef.Value <- fun stream -> expr ws stream
lineExprRef.Value <- getPosition >>= fun pos ->
    let p = expr wsNoNewline
    if pos.StreamName = "" then p else p |>> fun e -> Located(location pos, e)

let private unitHeader =
    let sep = anyOf ";\n" >>. ws
    let clause = attempt (kw "require" >>. wsNoNewline >>. sepBy1 (ident .>> wsNoNewline) (pchar ',' >>. ws))
    skipMany sep >>. many (clause .>> (skipMany1 sep <|> lookAhead eof)) |>> List.concat

let parseUnit sourceName str =
    let unitParser = between ws (ws >>. eof) (unitHeader .>>. (blockSep blockItem |>> Block))
    let result = runParserOnString unitParser () sourceName str
    match result with
    | Success((reqs, body), _, _) ->
        let seen = System.Collections.Generic.HashSet<string>()
        for req in reqs do
            if req = "this" then failwith "Invalid requirement name: this"
            if not (seen.Add req) then failwithf "Duplicate requirement: %s" req
        reqs, body
    | Failure(errorMsg, _, _) ->
        failwithf "Parse error: %s" errorMsg

let parseSource sourceName str =
    let reqs, body = parseUnit sourceName str
    if not reqs.IsEmpty then
        let joined = String.concat ", " reqs
        failwithf "Source unit declares requirements (%s); compile it as a unit" joined
    body

let parseScript str = parseSource "" str
