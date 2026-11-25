/// HighLang - expression-oriented high-level IR.
/// This is a shared carrier for F#, JavaScript, and WASM-shaped control flow,
/// but source-specific semantics must stay visible in explicit node forms.
/// Supports multi-value returns, WASM-style exceptions, multi-level break/continue.
module Js.IR.HighLang

open System
open Js.IR.Types
open Js.IR.Ident
open Js.IR.SemanticDomains

// ============================================================================
// Literals
// ============================================================================

type Literal =
    | LInt of int64
    | LFloat of float
    | LBool of bool
    | LString of string
    | LNull
    | LUndefined

type SemanticDomain = SemanticDomains.SemanticDomain
type SemanticBuiltinRef = SemanticDomains.SemanticBuiltinRef

// ============================================================================
// Function parameters
// ============================================================================

/// The parameters of a HighLang function. Whether the function takes a
/// receiver (`this`) is stated here by the front-end that creates it; it is
/// never read off a parameter's name. (An env parameter does not exist at this
/// level: closure conversion introduces it, and records that it did.)
type Params =
    { /// The receiver parameter of a function called with the JS convention.
      This: Ident option
      /// The ordinary positional parameters.
      Args: Ident list }

[<CompilationRepresentation(CompilationRepresentationFlags.ModuleSuffix)>]
module Params =
    /// A function with ordinary parameters only.
    let plain (args: Ident list) : Params = { This = None; Args = args }
    /// A function taking a receiver followed by ordinary parameters.
    let withThis (thisParam: Ident) (args: Ident list) : Params = { This = Some thisParam; Args = args }
    /// Every parameter in positional order (receiver first).
    let all (p: Params) : Ident list =
        match p.This with
        | Some t -> t :: p.Args
        | None -> p.Args
    let conv (p: Params) : FunConv = { HasThis = p.This.IsSome; HasEnv = false }
    /// Rebuild from a positional list produced by transforming `all p`.
    let ofAll (like: Params) (idents: Ident list) : Params =
        match like.This, idents with
        | Some _, t :: args -> { This = Some t; Args = args }
        | Some _, [] -> failwith "HighLang.Params.ofAll: the receiver parameter was dropped"
        | None, args -> { This = None; Args = args }
    let map (f: Ident -> Ident) (p: Params) : Params =
        { This = Option.map f p.This; Args = List.map f p.Args }

// ============================================================================
// Expressions
// ============================================================================

type Expr =
    // Values
    | Lit of Literal
    | Var of Ident

    // Bindings
    | Let of names:Ident list * value:Expr * body:Expr   // multi-value binding
    | Set of name:Ident * value:Expr                      // mutation, returns assigned value
    | LetRec of bindings:(Ident * Params * Ident option * Expr) list * body:Expr  // mutual recursion (name, params, rest, body)
    | Lambda of params:Params * rest:Ident option * body:Expr

    // Sequence (binary)
    | Seq of Expr * Expr

    // Control flow
    // IfTaggedBool branches on a value already in the runtime's tagged boolean representation
    // (Tag.True / Tag.False, what a JS boolean is). IfRawBool branches on a raw 0/1 scalar: an F#
    // source boolean, a helper or machine boolean. A truthiness test is the front-end's to build:
    // IfTaggedBool on the value's normalization (the JS front-end: JsIRToHL.truthyIf).
    | IfTaggedBool of cond:Expr * thn:Expr * els:Expr
    | IfRawBool of cond:Expr * thn:Expr * els:Expr
    | Block of body:Expr                       // labeled scope - Break exits (for WASM block)
    | Loop of body:Expr                        // break exits with value(s), continue restarts
    | Break of depth:int * values:Expr list    // break N levels, multi-value
    | Continue of depth:int
    | Return of values:Expr list               // 0+ values

    // Low-level ops
    | Op of Op * Expr list                     // width-explicit (IAdd W64)
    | Load of Width * LoadKind * Expr
    | Store of Width * Expr * Expr             // ptr, value; returns value

    // JS ops (compiler can reason about semantics)
    | JsOp of JsOp * Expr list

    // JS structural
    | JsPropGet of obj:Expr * prop:string
    | JsPropSet of obj:Expr * prop:string * value:Expr
    | JsPropGetDyn of obj:Expr * key:Expr
    | JsPropSetDyn of obj:Expr * key:Expr * value:Expr
    | JsNewArray of elems:Expr list

    // Calls. HighLang calls must carry their source/ABI semantics explicitly.
    | RuntimeCall of func:Expr * args:Expr list
    | JsCall of func:Expr * args:Expr list
    | PlainClosureCall of func:Expr * args:Expr list
    | WasmCall of func:Expr * args:Expr list
    | SemanticBuiltin of builtin:SemanticBuiltinRef * args:Expr list
    | Intrinsic of Intrinsic * args:Expr list           // CPU-level (MemBarrier)

    // Exceptions (WASM-style)
    | Throw of tag:int * payload:Expr list
    | Try of body:Expr
           * catches:(int * Ident list * Expr) list    // (tag, bindings, handler)
           * catchAll:Expr option

    // JS-specific constructs (for JS compiler)
    | ICGet of obj:Expr * propHash:int64 * icDataAddr:int64  // inline cache get

// ============================================================================
// Module structure
// ============================================================================

type Module = {
    Main: Expr
}

// ============================================================================
// Helpers
// ============================================================================
/// Push children onto a LIFO worklist so they are visited in source order.
let pushChildrenReverse push expr =
    let many xs = for x in List.rev xs do push x
    match expr with
    | Lit _ | Var _ | Continue _ -> ()
    | Let(_, a, b) | Seq(a, b) | Store(_, a, b)
    | JsPropGetDyn(a, b) | JsPropSet(a, _, b) -> push b; push a
    | IfTaggedBool(a, b, c) | IfRawBool(a, b, c) | JsPropSetDyn(a, b, c) ->
        push c; push b; push a
    | Set(_, a) | Lambda(_, _, a) | Block a | Loop a | Load(_, _, a)
    | JsPropGet(a, _) | ICGet(a, _, _) -> push a
    | Op(_, xs) | JsOp(_, xs) | Intrinsic(_, xs) | SemanticBuiltin(_, xs)
    | Break(_, xs) | Return xs | Throw(_, xs) | JsNewArray xs -> many xs
    | RuntimeCall(f, xs) | JsCall(f, xs) | PlainClosureCall(f, xs) | WasmCall(f, xs) ->
        many xs; push f
    | LetRec(defs, body) ->
        push body
        for _, _, _, b in List.rev defs do push b
    | Try(b, catches, fallback) ->
        Option.iter push fallback
        for _, _, h in List.rev catches do push h
        push b

/// Rebuild one node, consuming already transformed children in source order.
let mapImmediate f expr =
    let many xs = List.map f xs
    match expr with
    | Lit _ | Var _ | Continue _ -> expr
    | Let(ns, a, b) -> Let(ns, f a, f b)
    | Set(n, a) -> Set(n, f a)
    | Lambda(ps, rest, b) -> Lambda(ps, rest, f b)
    | LetRec(defs, b) -> LetRec(List.map (fun (n, ps, r, d) -> n, ps, r, f d) defs, f b)
    | Seq(a, b) -> Seq(f a, f b)
    | IfTaggedBool(a, b, c) -> IfTaggedBool(f a, f b, f c)
    | IfRawBool(a, b, c) -> IfRawBool(f a, f b, f c)
    | Block b -> Block(f b)
    | Loop b -> Loop(f b)
    | Break(d, xs) -> Break(d, many xs)
    | Return xs -> Return(many xs)
    | Op(op, xs) -> Op(op, many xs)
    | Load(w, k, a) -> Load(w, k, f a)
    | Store(w, a, b) -> Store(w, f a, f b)
    | JsOp(op, xs) -> JsOp(op, many xs)
    | JsPropGet(a, prop) -> JsPropGet(f a, prop)
    | JsPropSet(a, prop, b) -> JsPropSet(f a, prop, f b)
    | JsPropGetDyn(a, b) -> JsPropGetDyn(f a, f b)
    | JsPropSetDyn(a, b, c) -> JsPropSetDyn(f a, f b, f c)
    | JsNewArray xs -> JsNewArray(many xs)
    | RuntimeCall(a, xs) -> RuntimeCall(f a, many xs)
    | JsCall(a, xs) -> JsCall(f a, many xs)
    | PlainClosureCall(a, xs) -> PlainClosureCall(f a, many xs)
    | WasmCall(a, xs) -> WasmCall(f a, many xs)
    | SemanticBuiltin(b, xs) -> SemanticBuiltin(b, many xs)
    | Intrinsic(i, xs) -> Intrinsic(i, many xs)
    | Throw(t, xs) -> Throw(t, many xs)
    | Try(b, cs, h) -> Try(f b, List.map (fun (t, ns, d) -> t, ns, f d) cs, Option.map f h)
    | ICGet(a, h, ic) -> ICGet(f a, h, ic)

let internal iterNodes visit root =
    let work = Collections.Generic.Stack<Expr>()
    work.Push root
    while work.Count <> 0 do
        let node = work.Pop()
        visit node
        pushChildrenReverse work.Push node


/// Create a simple int constant
let lit n = Lit(LInt n)

/// Create a variable reference
let var s = Var(src s)

/// Create a variable reference from an Ident
let varId id = Var id

/// Create a sequence from a list (right-associative, iterative to avoid stack overflow)
let seqList = function
    | [] -> Lit(LInt 0L)
    | [e] -> e
    | items ->
        let rev = List.rev items
        List.fold (fun acc e -> Seq(e, acc)) (List.head rev) (List.tail rev)

/// Create a raw scalar-bool while loop (sugar for Loop + If + Break/Continue).
let rawBoolWhileLoop cond body =
    Loop(IfRawBool(cond, Seq(body, Continue 0), Break(0, [])))

/// Create a tagged-bool while loop. The condition must already be in the tagged boolean
/// representation.
let taggedBoolWhileLoop cond body =
    Loop(IfTaggedBool(cond, Seq(body, Continue 0), Break(0, [])))

// ============================================================================
// Imperative-style helpers (for compatibility with old-style IR code)
// ============================================================================

/// Constant (alias for Lit(LInt n))
let Const n = Lit(LInt n)

/// Assign as Set (for imperative code where variables are mutable)
let Assign(name, value) = Set(name, value)

/// Pointer addition (alias for IAdd W64)
let PtrAdd(a, b) = Op(IAdd W64, [a; b])

let semanticBuiltinRef domain name =
    SemanticDomains.semanticBuiltinRef domain name

let semanticBuiltin domain name args =
    SemanticBuiltin(semanticBuiltinRef domain name, args)

let private semanticDomainLabel = SemanticDomains.semanticDomainName

let private classifiedSemanticBuiltin expectedDomain context name args =
    match BuiltinMetadata.semanticDomain name with
    | domain when domain = expectedDomain ->
        semanticBuiltin expectedDomain name args
    | domain when domain = UnknownSemantics ->
        failwithf "%s builtin '%s' has no semantic-domain classification" context name
    | domain ->
        failwithf
            "%s builtin '%s' has %s semantics, expected %s"
            context
            name
            (semanticDomainLabel domain)
            (semanticDomainLabel expectedDomain)

let sourceNeutralBuiltin name args =
    classifiedSemanticBuiltin SourceNeutralSemantics "source-neutral" name args

let fsharpBuiltin name args =
    classifiedSemanticBuiltin FSharpSemantics "F#" name args

let javaScriptBuiltin name args =
    classifiedSemanticBuiltin JavaScriptSemantics "JavaScript" name args

let sharedAbiBuiltin name args =
    classifiedSemanticBuiltin SharedAbiSemantics "shared ABI" name args

let runtimeBuiltin name args =
    classifiedSemanticBuiltin RuntimeSemantics "runtime" name args

/// Allocation pointer read (maps to R12 at codegen)
let AllocPtr = runtimeBuiltin "AllocPtr" []

/// Allocation pointer write with new value (maps to R12 at codegen)
let AllocPtrSet value = runtimeBuiltin "AllocPtrSet" [value]

/// Heap base address (for pointer compression)
let HeapBase = runtimeBuiltin "HeapBase" []

/// Context pointer read (first parameter passed to JIT functions, contains heap state)
let CtxPtr = runtimeBuiltin "CtxPtr" []

// ============================================================================
// Semantic domains
// ============================================================================

type ConditionSemantics =
    | TaggedBoolCondition
    | RawBoolCondition

type SemanticWarningKind =
    | DisallowedSemanticDomain
    | UnknownBuiltinSemanticDomain
    | BuiltinSemanticDomainMismatch
    | TaggedBoolConditionWarning
    | RuntimeCallSemanticWarning

type SemanticWarning = {
    Kind: SemanticWarningKind
    Path: string
    Node: string
    Domain: SemanticDomain option
    Message: string
}

type SemanticValidationOptions = {
    AllowedDomains: Set<SemanticDomain>
    WarnOnUnknownBuiltin: bool
    WarnOnBuiltinDomainMismatch: bool
    WarnOnTaggedBoolIf: bool
    WarnOnRuntimeCall: bool
}

let semanticDomainName = semanticDomainLabel

let builtinSemanticDomain (name: string) =
    BuiltinMetadata.semanticDomain name

let private frontendBuiltin context allowedDomains name args =
    let domain = builtinSemanticDomain name
    if domain = UnknownSemantics then
        failwithf "%s builtin '%s' has no semantic-domain classification" context name
    if not (Set.contains domain allowedDomains) then
        failwithf
            "%s builtin '%s' has %s semantics, outside the allowed frontend domains"
            context
            name
            (semanticDomainName domain)
    semanticBuiltin domain name args

let javaScriptFrontendBuiltin name args =
    frontendBuiltin
        "JavaScript frontend"
        (Set.ofList [
            JavaScriptSemantics
            SharedAbiSemantics
            RuntimeSemantics
            MachineSemantics
        ])
        name
        args

let fsharpFrontendBuiltin name args =
    frontendBuiltin
        "F# frontend"
        (Set.ofList [
            FSharpSemantics
            SharedAbiSemantics
            RuntimeSemantics
            MachineSemantics
        ])
        name
        args

let conditionSemantics = function
    | IfTaggedBool _ -> Some TaggedBoolCondition
    | IfRawBool _ -> Some RawBoolCondition
    | _ -> None

let exprNodeSemanticDomain = function
    | Lit _
    | Var _
    | Let _
    | Set _
    | LetRec _
    | Lambda _
    | Seq _
    | Block _
    | Loop _
    | Break _
    | Continue _
    | Return _
    | Throw _
    | Try _ -> SourceNeutralSemantics
    | RuntimeCall _ -> RuntimeSemantics
    | JsCall _ -> JavaScriptSemantics
    | WasmCall _ -> WasmSemantics
    | PlainClosureCall _ -> FSharpSemantics

    | IfTaggedBool _ -> JavaScriptSemantics
    | IfRawBool _ -> SourceNeutralSemantics

    | Op _
    | Load _
    | Store _
    | Intrinsic _ -> MachineSemantics

    | JsOp _
    | JsPropGet _
    | JsPropSet _
    | JsPropGetDyn _
    | JsPropSetDyn _
    | JsNewArray _
    | ICGet _ -> JavaScriptSemantics

    | SemanticBuiltin(builtin, _) -> builtin.Domain

let fsharpSemanticValidationOptions = {
    AllowedDomains =
        Set.ofList [
            SourceNeutralSemantics
            FSharpSemantics
            SharedAbiSemantics
            RuntimeSemantics
            MachineSemantics
    ]
    WarnOnUnknownBuiltin = true
    WarnOnBuiltinDomainMismatch = true
    WarnOnTaggedBoolIf = true
    WarnOnRuntimeCall = true
}

let strictFSharpSemanticValidationOptions = fsharpSemanticValidationOptions

let javaScriptSemanticValidationOptions = {
    AllowedDomains =
        Set.ofList [
            SourceNeutralSemantics
            JavaScriptSemantics
            SharedAbiSemantics
            RuntimeSemantics
            MachineSemantics
    ]
    WarnOnUnknownBuiltin = true
    WarnOnBuiltinDomainMismatch = true
    WarnOnTaggedBoolIf = false
    WarnOnRuntimeCall = true
}

let wasmSemanticValidationOptions = {
    AllowedDomains =
        Set.ofList [
            SourceNeutralSemantics
            WasmSemantics
            MachineSemantics
    ]
    WarnOnUnknownBuiltin = true
    WarnOnBuiltinDomainMismatch = true
    WarnOnTaggedBoolIf = true
    WarnOnRuntimeCall = true
}

let coreBoundarySemanticValidationOptions = {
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
    WarnOnTaggedBoolIf = false
    WarnOnRuntimeCall = false
}

let private semanticChildren (labels: bool) (expr: Expr) : (string * Expr) list =
    let numbered prefix i = if labels then sprintf "%s%d" prefix i else ""
    match expr with
    | Lit _ | Var _ | Continue _ -> []
    | Let(_, value, body) -> ["value", value; "body", body]
    | Set(_, value) -> ["value", value]
    | LetRec(bindings, body) ->
        ("body", body)
        :: (bindings
            |> List.mapi (fun i (name, _, _, bindingBody) ->
                (if labels then sprintf "binding%d:%s" i (Ident.toLabel name) else ""), bindingBody))
    | Lambda(_, _, body) -> ["body", body]
    | Seq(a, b) -> ["first", a; "second", b]
    | IfTaggedBool(c, t, e)
    | IfRawBool(c, t, e) -> ["cond", c; "then", t; "else", e]
    | Block body | Loop body -> ["body", body]
    | Break(_, values) | Return values ->
        values |> List.mapi (fun i value -> numbered "value" i, value)
    | Op(_, args)
    | JsOp(_, args)
    | SemanticBuiltin(_, args)
    | Intrinsic(_, args) ->
        args |> List.mapi (fun i arg -> numbered "arg" i, arg)
    | Load(_, _, ptr) -> ["ptr", ptr]
    | Store(_, ptr, value) -> ["ptr", ptr; "value", value]
    | JsPropGet(obj, _) | ICGet(obj, _, _) -> ["obj", obj]
    | JsPropSet(obj, _, value) -> ["obj", obj; "value", value]
    | JsPropGetDyn(obj, key) -> ["obj", obj; "key", key]
    | JsPropSetDyn(obj, key, value) -> ["obj", obj; "key", key; "value", value]
    | JsNewArray elems ->
        elems |> List.mapi (fun i elem -> numbered "elem" i, elem)
    | RuntimeCall(func, args)
    | JsCall(func, args)
    | PlainClosureCall(func, args)
    | WasmCall(func, args) ->
        ("func", func) :: (args |> List.mapi (fun i arg -> numbered "arg" i, arg))
    | Throw(_, payload) ->
        payload |> List.mapi (fun i value -> numbered "payload" i, value)
    | Try(body, catches, catchAll) ->
        let catchChildren =
            catches |> List.mapi (fun i (_, _, handler) -> numbered "catch" i, handler)
        match catchAll with
        | Some handler -> ("body", body) :: catchChildren @ ["catchAll", handler]
        | None -> ("body", body) :: catchChildren

let collectSemanticDomains (expr: Expr) =
    let mutable domains = Set.empty
    iterNodes (fun node -> domains <- Set.add (exprNodeSemanticDomain node) domains) expr
    domains

let semanticNodeName = function
    | Lit _ -> "Lit"
    | Var _ -> "Var"
    | Let _ -> "Let"
    | Set _ -> "Set"
    | LetRec _ -> "LetRec"
    | Lambda _ -> "Lambda"
    | Seq _ -> "Seq"
    | IfTaggedBool _ -> "IfTaggedBool"
    | IfRawBool _ -> "IfRawBool"
    | Block _ -> "Block"
    | Loop _ -> "Loop"
    | Break _ -> "Break"
    | Continue _ -> "Continue"
    | Return _ -> "Return"
    | Op(op, _) -> sprintf "Op(%A)" op
    | Load(width, _, _) -> sprintf "Load(%A)" width
    | Store(width, _, _) -> sprintf "Store(%A)" width
    | JsOp(op, _) -> sprintf "JsOp(%A)" op
    | JsPropGet(_, prop) -> sprintf "JsPropGet(%s)" prop
    | JsPropSet(_, prop, _) -> sprintf "JsPropSet(%s)" prop
    | JsPropGetDyn _ -> "JsPropGetDyn"
    | JsPropSetDyn _ -> "JsPropSetDyn"
    | JsNewArray _ -> "JsNewArray"
    | RuntimeCall _ -> "RuntimeCall"
    | JsCall _ -> "JsCall"
    | PlainClosureCall _ -> "PlainClosureCall"
    | WasmCall _ -> "WasmCall"
    | SemanticBuiltin(builtin, _) -> sprintf "SemanticBuiltin(%s,%s)" (semanticDomainName builtin.Domain) builtin.Name
    | Intrinsic(intrinsic, _) -> sprintf "Intrinsic(%A)" intrinsic
    | Throw(tag, _) -> sprintf "Throw(%d)" tag
    | Try _ -> "Try"
    | ICGet(_, prop, _) -> sprintf "ICGet(%A)" prop

let private validateSemanticsPass (options: SemanticValidationOptions) detailed (expr: Expr) =
    let warnings = ResizeArray<SemanticWarning>()
    let work = System.Collections.Generic.Stack<struct (string list * Expr)>()
    work.Push(struct ((if detailed then ["root"] else []), expr))
    let mutable found = false
    while work.Count > 0 && (detailed || not found) do
        let struct (pathRev, expr) = work.Pop()
        let domain = exprNodeSemanticDomain expr
        if not (Set.contains domain options.AllowedDomains) then
            found <- true
            if detailed then
                warnings.Add {
                    Kind = DisallowedSemanticDomain
                    Path = String.concat "." (List.rev pathRev)
                    Node = semanticNodeName expr
                    Domain = Some domain
                    Message = sprintf "node has %s semantics outside the allowed semantic set" (semanticDomainName domain)
                }
        match expr with
        | SemanticBuiltin(builtin, _) when options.WarnOnUnknownBuiltin && domain = UnknownSemantics ->
            found <- true
            if detailed then
                warnings.Add {
                    Kind = UnknownBuiltinSemanticDomain
                    Path = String.concat "." (List.rev pathRev)
                    Node = semanticNodeName expr
                    Domain = Some domain
                    Message = sprintf "builtin '%s' has explicit unknown semantic domain" builtin.Name
                }
        | _ -> ()
        match expr with
        | SemanticBuiltin(builtin, _) when options.WarnOnBuiltinDomainMismatch ->
            let classifiedDomain = builtinSemanticDomain builtin.Name
            if classifiedDomain <> UnknownSemantics && classifiedDomain <> domain then
                found <- true
                if detailed then
                    warnings.Add {
                        Kind = BuiltinSemanticDomainMismatch
                        Path = String.concat "." (List.rev pathRev)
                        Node = semanticNodeName expr
                        Domain = Some domain
                        Message =
                            sprintf
                                "builtin '%s' has explicit %s semantics but is classified as %s"
                                builtin.Name
                                (semanticDomainName domain)
                                (semanticDomainName classifiedDomain)
                    }
        | _ -> ()
        match expr with
        | IfTaggedBool _ when options.WarnOnTaggedBoolIf ->
            found <- true
            if detailed then
                warnings.Add {
                    Kind = TaggedBoolConditionWarning
                    Path = String.concat "." (List.rev pathRev)
                    Node = semanticNodeName expr
                    Domain = Some JavaScriptSemantics
                    Message = "tagged-bool branch in this semantic context; use IfRawBool for F# source booleans and helper/machine scalar booleans"
                }
        | RuntimeCall _ when options.WarnOnRuntimeCall ->
            found <- true
            if detailed then
                warnings.Add {
                    Kind = RuntimeCallSemanticWarning
                    Path = String.concat "." (List.rev pathRev)
                    Node = semanticNodeName expr
                    Domain = Some RuntimeSemantics
                    Message = "RuntimeCall is an internal ABI call and is not valid source-language call semantics"
                }
        | _ -> ()
        if detailed || not found then
            let push (label, child) =
                work.Push(struct ((if detailed then label :: pathRev else []), child))
            match semanticChildren detailed expr with
            | [] -> ()
            | [a] -> push a
            | [a; b] -> push b; push a
            | children -> for child in List.rev children do push child
    found, List.ofSeq warnings

let private semanticDomainBit = function
    | SourceNeutralSemantics -> 1
    | FSharpSemantics -> 2
    | JavaScriptSemantics -> 4
    | WasmSemantics -> 8
    | SharedAbiSemantics -> 16
    | RuntimeSemantics -> 32
    | MachineSemantics -> 64
    | UnknownSemantics -> 128

/// Whether validateSemanticsPass would report anything, without building any
/// warning, path or child list: a bit mask for the allowed domains, children
/// pushed straight onto the work stack (in any order: only the answer counts),
/// and one classification per builtin name.
let private semanticViolationExists (options: SemanticValidationOptions) (expr: Expr) =
    let allowed = options.AllowedDomains |> Set.fold (fun mask domain -> mask ||| semanticDomainBit domain) 0
    let unknownBit = semanticDomainBit UnknownSemantics
    let mutable classified : System.Collections.Generic.Dictionary<string, int> = null
    let classifiedBit (name: string) =
        if isNull classified then classified <- System.Collections.Generic.Dictionary<string, int>(System.StringComparer.Ordinal)
        match classified.TryGetValue name with
        | true, bit -> bit
        | false, _ ->
            let bit = semanticDomainBit (builtinSemanticDomain name)
            classified.[name] <- bit
            bit
    let work = System.Collections.Generic.Stack<Expr>()
    let rec pushAll (xs: Expr list) =
        match xs with
        | [] -> ()
        | x :: rest ->
            work.Push x
            pushAll rest
    work.Push expr
    let mutable found = false
    while not found && work.Count > 0 do
        let node = work.Pop()
        let domainBit = semanticDomainBit (exprNodeSemanticDomain node)
        if allowed &&& domainBit = 0 then found <- true
        else
            match node with
            | SemanticBuiltin(builtin, _) ->
                if options.WarnOnUnknownBuiltin && domainBit = unknownBit then found <- true
                elif options.WarnOnBuiltinDomainMismatch then
                    let classifiedDomain = classifiedBit builtin.Name
                    if classifiedDomain <> unknownBit && classifiedDomain <> domainBit then found <- true
            | IfTaggedBool _ when options.WarnOnTaggedBoolIf -> found <- true
            | RuntimeCall _ when options.WarnOnRuntimeCall -> found <- true
            | _ -> ()
        if not found then
            match node with
            | Lit _ | Var _ | Continue _ -> ()
            | Let(_, a, b) | Seq(a, b) | Store(_, a, b)
            | JsPropGetDyn(a, b) | JsPropSet(a, _, b) ->
                work.Push b
                work.Push a
            | IfTaggedBool(a, b, c) | IfRawBool(a, b, c) | JsPropSetDyn(a, b, c) ->
                work.Push c
                work.Push b
                work.Push a
            | Set(_, a) | Lambda(_, _, a) | Block a | Loop a | Load(_, _, a)
            | JsPropGet(a, _) | ICGet(a, _, _) -> work.Push a
            | Op(_, xs) | JsOp(_, xs) | Intrinsic(_, xs) | SemanticBuiltin(_, xs)
            | Break(_, xs) | Return xs | Throw(_, xs) | JsNewArray xs -> pushAll xs
            | RuntimeCall(f, xs) | JsCall(f, xs) | PlainClosureCall(f, xs) | WasmCall(f, xs) ->
                pushAll xs
                work.Push f
            | LetRec(defs, body) ->
                work.Push body
                for _, _, _, b in defs do work.Push b
            | Try(b, catches, fallback) ->
                match fallback with
                | Some h -> work.Push h
                | None -> ()
                for _, _, h in catches do work.Push h
                work.Push b
    found

let validateSemantics (options: SemanticValidationOptions) (expr: Expr) =
    if semanticViolationExists options expr then snd (validateSemanticsPass options true expr) else []

let formatSemanticWarning (warning: SemanticWarning) =
    let domain =
        warning.Domain
        |> Option.map semanticDomainName
        |> Option.defaultValue "none"
    sprintf "%s %s [%A/%s]: %s" warning.Path warning.Node warning.Kind domain warning.Message

let formatSemanticWarnings (warnings: SemanticWarning list) =
    warnings
    |> List.map formatSemanticWarning
    |> String.concat "\n"

let requireSemantics (options: SemanticValidationOptions) (context: string) (expr: Expr) =
    let warnings = validateSemantics options expr
    match warnings with
    | [] -> expr
    | _ ->
        failwithf
            "HighLang semantic validation failed for %s:\n%s"
            context
            (formatSemanticWarnings warnings)

let requireFSharpSemantics context expr =
    requireSemantics strictFSharpSemanticValidationOptions context expr

let requireJavaScriptSemantics context expr =
    requireSemantics javaScriptSemanticValidationOptions context expr

let requireWasmSemantics context expr =
    requireSemantics wasmSemanticValidationOptions context expr

let requireCoreBoundarySemantics context expr =
    requireSemantics coreBoundarySemanticValidationOptions context expr

// ============================================================================
// Pretty printing
// ============================================================================

type private PrintToken = Text of string | Node of Expr

/// Write incrementally; depth counts enclosing `indent` transformations, each
/// of which adds two spaces after every newline (even inside a string literal).
let writePretty (writer: IO.TextWriter) (expr: Expr) =
    let work = Collections.Generic.Stack<struct (int * PrintToken)>()
    let names xs = xs |> List.map Ident.toLabel |> String.concat ", "
    let parameters ps rest =
        let suffix = rest |> Option.map (Ident.toLabel >> sprintf ", ...%s") |> Option.defaultValue ""
        names (Params.all ps) + suffix
    let spaces = "                                                                "
    let writeText depth (s: string) =
        if depth = 0 then writer.Write s
        else
            let mutable start = 0
            let mutable index = s.IndexOf '\n'
            while index >= 0 do
                writer.Write(s.AsSpan(start, index - start + 1))
                let mutable n = depth * 2
                while n > 0 do
                    let chunk = min n spaces.Length
                    writer.Write(spaces.AsSpan(0, chunk))
                    n <- n - chunk
                start <- index + 1
                index <- s.IndexOf('\n', start)
            writer.Write(s.AsSpan(start))
    work.Push(struct (0, Node expr))
    while work.Count > 0 do
        let struct (d, token) = work.Pop()
        match token with
        | Text s -> writeText d s
        | Node e ->
            let emit s = writeText d s
            let text s = work.Push(struct (d, Text s))
            let child x = work.Push(struct (d, Node x))
            let nested x = work.Push(struct (d + 1, Node x))
            let separated sep push xs =
                let mutable last = true
                for x in List.rev xs do
                    if not last then text sep
                    push x
                    last <- false
            let args prefix xs =
                emit prefix; text ")"; separated ", " child xs
            let call prefix f xs =
                args prefix xs; text ")("; child f
            match e with
            | Lit(LInt n) -> emit (sprintf "%d" n)
            | Lit(LFloat f) -> emit (sprintf "%f" f)
            | Lit(LBool b) -> emit (if b then "true" else "false")
            | Lit(LString s) -> emit (sprintf "\"%s\"" s)
            | Lit LNull -> emit "null"
            | Lit LUndefined -> emit "undefined"
            | Var v -> emit (Ident.toLabel v)
            | Let(ns, v, b) -> emit ("let " + names ns + " = "); child b; text " in\n"; child v
            | Set(n, v) -> emit (Ident.toLabel n + " := "); child v
            | LetRec(fs, b) ->
                emit "letrec "; child b; text " in\n"
                fs |> separated " and " (fun (n, ps, r, body) ->
                    child body; text (sprintf "%s(%s) = " (Ident.toLabel n) (parameters ps r)))
            | Lambda(ps, r, b) -> emit (sprintf "fun(%s) -> " (parameters ps r)); child b
            | Seq(a, b) -> child b; text ";\n"; child a
            | IfTaggedBool(c, t, f) | IfRawBool(c, t, f) ->
                emit (match e with IfTaggedBool _ -> "if[tagged-bool] " | _ -> "if[raw-bool] ")
                nested f; text "\nelse\n  "; nested t; text " then\n  "; child c
            | Block b | Loop b ->
                emit (match e with Block _ -> "block {\n  " | _ -> "loop {\n  ")
                text "\n}"; nested b
            | Break(n, xs) -> args (sprintf "break %d (" n) xs
            | Continue n -> emit (sprintf "continue %d" n)
            | Return xs -> args "return (" xs
            | Op(op, xs) -> args (sprintf "%A(" op) xs
            | JsOp(op, xs) -> args (sprintf "%A(" op) xs
            | Load(w, _, p) -> emit (sprintf "load%A(" w); text ")"; child p
            | Store(w, p, v) -> emit (sprintf "store%A(" w); text ")"; child v; text ", "; child p
            | JsPropGet(o, p) -> text ("." + p); child o
            | JsPropSet(o, p, v) -> child v; text ("." + p + " = "); child o
            | JsPropGetDyn(o, k) -> text "]"; child k; text "["; child o
            | JsPropSetDyn(o, k, v) -> child v; text "] = "; child k; text "["; child o
            | JsNewArray xs -> emit "["; text "]"; separated ", " child xs
            | RuntimeCall(f, xs) -> call "runtime_call(" f xs
            | JsCall(f, xs) -> call "js_call(" f xs
            | PlainClosureCall(f, xs) -> call "fsharp_call(" f xs
            | WasmCall(f, xs) -> call "wasm_call(" f xs
            | SemanticBuiltin(b, xs) -> args (sprintf "@%s:%s(" (semanticDomainName b.Domain) b.Name) xs
            | Intrinsic(i, xs) -> args (sprintf "%%%A(" i) xs
            | Throw(t, xs) -> args (sprintf "throw #%d (" t) xs
            | Try(b, cs, fallback) ->
                emit "try {\n  "
                fallback |> Option.iter (fun h -> child h; text "catch_all -> ")
                text " "
                cs |> separated " " (fun (t, ns, h) -> child h; text (sprintf "catch #%d (%s) -> " t (names ns)))
                text "\n} "; nested b
            | ICGet(o, h, ic) -> emit "ic_get("; text (sprintf ", 0x%X, 0x%X)" h ic); child o

let prettyPrint (expr: Expr) : string =
    use writer = new IO.StringWriter()
    writePretty writer expr
    writer.ToString()

// ============================================================================
// Analysis: find modified variables
// ============================================================================

/// Find all variables that are modified (Set) in an expression
let modifiedVars (expr: Expr) : Set<Ident> =
    let mutable modified = Set.empty
    iterNodes (function Set(name, _) -> modified <- Set.add name modified | _ -> ()) expr
    modified

/// Find all free variables in an expression (referenced but not locally bound).
/// Iterative to stay stack-safe on deeply nested JS-generated HL trees.
let freeVars (expr: Expr) : Set<Ident> =
    let mutable free = Set.empty
    let work = System.Collections.Generic.Stack<Expr * Set<Ident>>()
    work.Push(expr, Set.empty)

    while work.Count > 0 do
        let cur, bound = work.Pop()
        match cur with
        | Lit _ -> ()
        | Var v ->
            if not (Set.contains v bound) then
                free <- Set.add v free
        | Let(names, value, body) ->
            work.Push(body, Set.union bound (Set.ofList names))
            work.Push(value, bound)
        | Set(name, value) ->
            if not (Set.contains name bound) then
                free <- Set.add name free
            work.Push(value, bound)
        | LetRec(bindings, body) ->
            let funcNames = bindings |> List.map (fun (n, _, _, _) -> n) |> Set.ofList
            let boundWithFuncs = Set.union bound funcNames
            work.Push(body, boundWithFuncs)
            for (_, parms, rest, b) in bindings do
                let mutable bodyBound = Set.union boundWithFuncs (Set.ofList (Params.all parms))
                match rest with
                | Some r -> bodyBound <- Set.add r bodyBound
                | None -> ()
                work.Push(b, bodyBound)
        | Lambda(parms, rest, body) ->
            let mutable bodyBound = Set.union bound (Set.ofList (Params.all parms))
            match rest with
            | Some r -> bodyBound <- Set.add r bodyBound
            | None -> ()
            work.Push(body, bodyBound)
        | Seq(a, b) ->
            work.Push(b, bound)
            work.Push(a, bound)
        | IfTaggedBool(c, t, e)
        | IfRawBool(c, t, e) ->
            work.Push(e, bound)
            work.Push(t, bound)
            work.Push(c, bound)
        | Block body | Loop body ->
            work.Push(body, bound)
        | Break(_, vs) | Return vs ->
            for v in vs do work.Push(v, bound)
        | Continue _ -> ()
        | Op(_, args) | JsOp(_, args) | SemanticBuiltin(_, args) | Intrinsic(_, args) ->
            for a in args do work.Push(a, bound)
        | Load(_, _, ptr) ->
            work.Push(ptr, bound)
        | Store(_, ptr, v) ->
            work.Push(v, bound)
            work.Push(ptr, bound)
        | JsPropGet(obj, _) | ICGet(obj, _, _) ->
            work.Push(obj, bound)
        | JsPropSet(obj, _, v) ->
            work.Push(v, bound)
            work.Push(obj, bound)
        | JsPropGetDyn(obj, key) ->
            work.Push(key, bound)
            work.Push(obj, bound)
        | JsPropSetDyn(obj, key, v) ->
            work.Push(v, bound)
            work.Push(key, bound)
            work.Push(obj, bound)
        | JsNewArray elems ->
            for e in elems do work.Push(e, bound)
        | RuntimeCall(f, args)
        | JsCall(f, args)
        | PlainClosureCall(f, args)
        | WasmCall(f, args) ->
            for a in args do work.Push(a, bound)
            work.Push(f, bound)
        | Throw(_, payload) ->
            for p in payload do work.Push(p, bound)
        | Try(body, catches, catchAll) ->
            work.Push(body, bound)
            for (_, bindings, h) in catches do
                work.Push(h, Set.union bound (Set.ofList bindings))
            match catchAll with
            | Some h -> work.Push(h, bound)
            | None -> ()

    free
