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

type FSharpIntBinaryOp =
    | IntAdd
    | IntSub
    | IntMul
    | IntDiv
    | IntRem
    | IntAnd
    | IntOr
    | IntXor
    | IntShl
    | IntShr

type FSharpIntUnaryOp =
    | IntNeg
    | IntAbs

type FSharpIntMinMaxOp =
    | IntMin
    | IntMax

type FSharpBoolUnaryOp =
    | BoolNot

type FSharpFloatBinaryOp =
    | FloatAdd
    | FloatSub
    | FloatMul
    | FloatDiv

type FSharpFloatUnaryOp =
    | FloatNeg

type FSharpFloatUnaryMathOp =
    | FloatMathAbs
    | FloatMathSqrt
    | FloatMathSin
    | FloatMathCos
    | FloatMathTan
    | FloatMathAsin
    | FloatMathAcos
    | FloatMathAtan
    | FloatMathLog
    | FloatMathLog2
    | FloatMathLog10
    | FloatMathExp
    | FloatMathCbrt
    | FloatMathFloor
    | FloatMathCeil
    | FloatMathRound
    | FloatMathTrunc

type FSharpFloatBinaryMathOp =
    | FloatMathPow
    | FloatMathAtan2

type FSharpFloatPredicateOp =
    | FloatIsNaN
    | FloatIsInfinity

type FSharpOp =
    | FSharpIntCompare of Width * isUnsigned:bool * CmpOp
    | FSharpIntBinary of Width * isUnsigned:bool * FSharpIntBinaryOp
    | FSharpIntUnary of Width * isUnsigned:bool * FSharpIntUnaryOp
    | FSharpIntMinMax of Width * isUnsigned:bool * FSharpIntMinMaxOp
    | FSharpBoolUnary of FSharpBoolUnaryOp
    | FSharpIntToFloat64 of Width * isUnsigned:bool
    | FSharpFloatUnary of FSharpFloatUnaryOp
    | FSharpFloatBinary of FSharpFloatBinaryOp
    | FSharpFloatCompare of CmpOp
    | FSharpFloatToInt64
    | FSharpFloatUnaryMath of FSharpFloatUnaryMathOp
    | FSharpFloatBinaryMath of FSharpFloatBinaryMathOp
    | FSharpFloatPredicate of FSharpFloatPredicateOp

type FSharpFieldGetOp =
    | FSharpPrivateImmutableFieldGet
    | FSharpPrivateImmutableFieldGetUnchecked
    | FSharpPrivateImmutableFieldGetRaw
    | FSharpPrivateImmutableFieldGetSmi
    | FSharpPrivateFieldGetSmi
    | FSharpPrivateFieldGetSmiUnchecked
    | FSharpCompactFieldGet
    | FSharpCompactFieldGetSmi

type FSharpFieldSetOp =
    | FSharpPrivateFieldSetUnchecked
    | FSharpPrivateFieldSetSmi
    | FSharpPrivateFieldSetSmiUnchecked
    | FSharpCompactFieldSetSmi
    | FSharpPrivateFieldAddSmiUnchecked

type FSharpStringLiteralTestOp =
    | FSharpStringEqLit
    | FSharpStringEqLitValue
    | FSharpStringStartsWithLit
    | FSharpStringEndsWithLit

type FSharpStringCaseConversionOp =
    | FSharpStringToLower
    | FSharpStringToUpper

type SemanticDomain = SemanticDomains.SemanticDomain
type SemanticBuiltinRef = SemanticDomains.SemanticBuiltinRef

// ============================================================================
// Expressions
// ============================================================================

/// A JS suspension point, carried by HighLang `Await` and threaded unchanged
/// through Core (`TAwait`) and CfgIR (`SAwait`) into the CPS frame-metadata
/// boundary. `SiteId` is the id stamped on the JsIR `EAwait` node by
/// `JsAstToJsIR` — the single construction point. Nothing downstream re-derives
/// it from a debug name, a walk-order counter, or a reference-keyed side table.
///
/// Front-ends without JS suspension points (the F#/FCS front-end) never build an
/// `Await`, so they owe no site id; there is no sentinel and no default.
type AwaitPoint = {
    /// The async function's own promise, returned to the caller if the awaited
    /// value is still pending.
    AsyncPromise: Ident
    /// Identity of the JsIR `EAwait` node this await came from.
    SiteId: int
}

type Expr =
    // Values
    | Lit of Literal
    | Var of Ident

    // Bindings
    | Let of names:Ident list * value:Expr * body:Expr   // multi-value binding
    | Set of name:Ident * value:Expr                      // mutation, returns assigned value
    | LetRec of bindings:(Ident * Ident list * Ident option * Expr) list * body:Expr  // mutual recursion (name, params, rest, body)
    | Lambda of params:Ident list * rest:Ident option * body:Expr

    // Sequence (binary)
    | Seq of Expr * Expr

    // Control flow
    // IfJsBool branches on a value already normalized to the JS boolean value
    // representation. F# source booleans use IfFSharpBool. Helper/machine
    // scalar booleans use IfRawBool. Raw JS conditions use IfJsTruthy so
    // lowering inserts the normalization.
    | IfJsBool of cond:Expr * thn:Expr * els:Expr
    | IfFSharpBool of cond:Expr * thn:Expr * els:Expr
    | IfRawBool of cond:Expr * thn:Expr * els:Expr
    | IfJsTruthy of cond:Expr * thn:Expr * els:Expr
    | Block of body:Expr                       // labeled scope - Break exits (for WASM block)
    | Loop of body:Expr                        // break exits with value(s), continue restarts
    | Break of depth:int * values:Expr list    // break N levels, multi-value
    | Continue of depth:int
    | Return of values:Expr list               // 0+ values

    // Low-level ops
    | Op of Op * Expr list                     // width-explicit (IAdd W64)
    | Load of Width * Expr
    | Store of Width * Expr * Expr             // ptr, value; returns value

    // JS ops (compiler can reason about semantics)
    | JsOp of JsOp * Expr list

    // F# semantic ops. These are source-language operations after type/shape
    // resolution, not guesses from final identifier names. Later stages may
    // lower them to machine ops, but passes can see that the contract is F#.
    | FSharpOp of FSharpOp * Expr list
    | FSharpFieldGet of FSharpFieldGetOp * receiver:Expr * slot:Expr
    | FSharpFieldSet of FSharpFieldSetOp * receiver:Expr * slot:Expr * value:Expr

    // JS structural
    | JsPropGet of obj:Expr * prop:string
    | JsPropSet of obj:Expr * prop:string * value:Expr
    | JsPropGetDyn of obj:Expr * key:Expr
    | JsPropSetDyn of obj:Expr * key:Expr * value:Expr
    | JsArrayGet of arr:Expr * idx:Expr
    | JsArraySet of arr:Expr * idx:Expr * value:Expr
    | JsNewArray of elems:Expr list
    | JsNewObject of props:(string * Expr) list

    // Calls. HighLang calls must carry their source/ABI semantics explicitly.
    | RuntimeCall of func:Expr * args:Expr list
    | JsCall of func:Expr * args:Expr list
    | FSharpCall of func:Expr * args:Expr list
    | WasmCall of func:Expr * args:Expr list
    | SemanticBuiltin of builtin:SemanticBuiltinRef * args:Expr list
    | Intrinsic of Intrinsic * args:Expr list           // CPU-level (MemBarrier)

    // Exceptions (WASM-style)
    | Throw of tag:int * payload:Expr list
    | Try of body:Expr
           * catches:(int * Ident list * Expr) list    // (tag, bindings, handler)
           * catchAll:Expr option
    | Rethrow of depth:int                              // depth into catch stack

    // JS-specific constructs (for JS compiler)
    | ICGet of obj:Expr * propHash:int64 * icDataAddr:int64  // inline cache get

    // Async/await
    | Await of promise:Expr * site:AwaitPoint          // await promise at an identified JsIR suspension site

    // Generators
    | Yield of value:Expr * generatorState:Ident       // yield value; generatorState is the generator's state variable

// ============================================================================
// Module structure
// ============================================================================

type Module = {
    Main: Expr
}

// ============================================================================
// Helpers
// ============================================================================

/// Create a simple int constant
let lit n = Lit(LInt n)

/// Create a variable reference
let var s = Var(src s)

/// Create a single-value let binding
let letVal name value body = Let([name], value, body)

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

/// Create a JS bool-value while loop. The condition must already be the tagged
/// JS boolean representation.
let jsBoolValueWhileLoop cond body =
    Loop(IfJsBool(cond, Seq(body, Continue 0), Break(0, [])))

/// Create a JS truthiness while loop. The condition may be any JS value.
let jsTruthyWhileLoop cond body =
    Loop(IfJsTruthy(cond, Seq(body, Continue 0), Break(0, [])))

/// Create an F# bool while loop.
let fsharpBoolWhileLoop cond body =
    Loop(IfFSharpBool(cond, Seq(body, Continue 0), Break(0, [])))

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

let semanticBuiltinName (builtin: SemanticBuiltinRef) =
    builtin.Name

let semanticBuiltinDomain (builtin: SemanticBuiltinRef) =
    builtin.Domain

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

let fsharpStringCaseConversionBuiltinName = function
    | FSharpStringToLower -> "fsharp_string_to_lower"
    | FSharpStringToUpper -> "fsharp_string_to_upper"

let tryFSharpStringCaseConversionBuiltin (builtin: SemanticBuiltinRef) =
    if builtin.Domain <> FSharpSemantics then
        None
    else
        match builtin.Name with
        | "fsharp_string_to_lower" -> Some FSharpStringToLower
        | "fsharp_string_to_upper" -> Some FSharpStringToUpper
        | _ -> None

let fsharpStringCaseConversionBuiltinRef op =
    semanticBuiltinRef FSharpSemantics (fsharpStringCaseConversionBuiltinName op)

let fsharpStringCaseConversion op value =
    SemanticBuiltin(fsharpStringCaseConversionBuiltinRef op, [value])

let fsharpStringLiteralTestBuiltinName = function
    | FSharpStringEqLit -> "fsharp_string_eq_lit"
    | FSharpStringEqLitValue -> "fsharp_string_eq_lit_value"
    | FSharpStringStartsWithLit -> "fsharp_string_starts_with_lit"
    | FSharpStringEndsWithLit -> "fsharp_string_ends_with_lit"

let tryFSharpStringLiteralTestBuiltin (builtin: SemanticBuiltinRef) =
    if builtin.Domain <> FSharpSemantics then
        None
    else
        match builtin.Name with
        | "fsharp_string_eq_lit" -> Some FSharpStringEqLit
        | "fsharp_string_eq_lit_value" -> Some FSharpStringEqLitValue
        | "fsharp_string_starts_with_lit" -> Some FSharpStringStartsWithLit
        | "fsharp_string_ends_with_lit" -> Some FSharpStringEndsWithLit
        | _ -> None

let fsharpStringLiteralTestBuiltinRef op =
    semanticBuiltinRef FSharpSemantics (fsharpStringLiteralTestBuiltinName op)

let fsharpLowercaseStringLiteralTestBuiltinRef = function
    | FSharpStringEqLit
    | FSharpStringEqLitValue ->
        Some(semanticBuiltinRef FSharpSemantics "fsharp_string_eq_lower_lit")
    | FSharpStringStartsWithLit ->
        Some(semanticBuiltinRef FSharpSemantics "fsharp_string_starts_with_lower_lit")
    | FSharpStringEndsWithLit ->
        Some(semanticBuiltinRef FSharpSemantics "fsharp_string_ends_with_lower_lit")

let fsharpFieldGetBuiltinName = function
    | FSharpPrivateImmutableFieldGet -> "fsharp_private_immutable_field_get"
    | FSharpPrivateImmutableFieldGetUnchecked -> "fsharp_private_immutable_field_get_unchecked"
    | FSharpPrivateImmutableFieldGetRaw -> "fsharp_private_immutable_field_get_raw"
    | FSharpPrivateImmutableFieldGetSmi -> "fsharp_private_immutable_field_get_smi"
    | FSharpPrivateFieldGetSmi -> "fsharp_private_field_get_smi"
    | FSharpPrivateFieldGetSmiUnchecked -> "fsharp_private_field_get_smi_unchecked"
    | FSharpCompactFieldGet -> "fsharp_compact_field_get"
    | FSharpCompactFieldGetSmi -> "fsharp_compact_field_get_smi"

let fsharpFieldSetBuiltinName = function
    | FSharpPrivateFieldSetUnchecked -> "fsharp_private_field_set_unchecked"
    | FSharpPrivateFieldSetSmi -> "fsharp_private_field_set_smi"
    | FSharpPrivateFieldSetSmiUnchecked -> "fsharp_private_field_set_smi_unchecked"
    | FSharpCompactFieldSetSmi -> "fsharp_compact_field_set_smi"
    | FSharpPrivateFieldAddSmiUnchecked -> "fsharp_private_field_add_smi_unchecked"

let fsharpFieldGet op receiver slot =
    FSharpFieldGet(op, receiver, slot)

let fsharpFieldSet op receiver slot value =
    FSharpFieldSet(op, receiver, slot, value)

let javaScriptBuiltin name args =
    classifiedSemanticBuiltin JavaScriptSemantics "JavaScript" name args

let sharedAbiBuiltin name args =
    classifiedSemanticBuiltin SharedAbiSemantics "shared ABI" name args

let runtimeBuiltin name args =
    classifiedSemanticBuiltin RuntimeSemantics "runtime" name args

let machineBuiltin name args =
    semanticBuiltin MachineSemantics name args

/// Allocation pointer read (maps to R12 at codegen)
let AllocPtr = runtimeBuiltin "AllocPtr" []

/// Allocation pointer write with new value (maps to R12 at codegen)
let AllocPtrSet value = runtimeBuiltin "AllocPtrSet" [value]

/// Heap base address (for pointer compression)
let HeapBase = runtimeBuiltin "HeapBase" []

/// Context pointer read (first parameter passed to JIT functions, contains heap state)
let CtxPtr = runtimeBuiltin "CtxPtr" []

/// Load with integer width (8, 16, 32, 64)
let loadN width ptr =
    let w = match width with 8 -> W8 | 16 -> W16 | 32 -> W32 | 64 -> W64 | _ -> W64
    Load(w, ptr)

/// Store with integer width (8, 16, 32, 64)
let storeN width ptr value =
    let w = match width with 8 -> W8 | 16 -> W16 | 32 -> W32 | 64 -> W64 | _ -> W64
    Store(w, ptr, value)

// ============================================================================
// Semantic domains
// ============================================================================

type ConditionSemantics =
    | JsBoolValueCondition
    | FSharpBoolCondition
    | RawBoolCondition
    | JsTruthyCondition

type SemanticWarningKind =
    | DisallowedSemanticDomain
    | UnknownBuiltinSemanticDomain
    | BuiltinSemanticDomainMismatch
    | JsBoolValueConditionWarning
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
    WarnOnJsBoolValueIf: bool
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
    | IfJsBool _ -> Some JsBoolValueCondition
    | IfFSharpBool _ -> Some FSharpBoolCondition
    | IfRawBool _ -> Some RawBoolCondition
    | IfJsTruthy _ -> Some JsTruthyCondition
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
    | Try _
    | Rethrow _ -> SourceNeutralSemantics
    | RuntimeCall _ -> RuntimeSemantics
    | JsCall _ -> JavaScriptSemantics
    | WasmCall _ -> WasmSemantics
    | FSharpCall _
    | IfFSharpBool _
    | FSharpOp _
    | FSharpFieldGet _
    | FSharpFieldSet _ -> FSharpSemantics

    | IfJsBool _ -> JavaScriptSemantics
    | IfRawBool _ -> SourceNeutralSemantics
    | IfJsTruthy _ -> JavaScriptSemantics

    | Op _
    | Load _
    | Store _
    | Intrinsic _ -> MachineSemantics

    | JsOp _
    | JsPropGet _
    | JsPropSet _
    | JsPropGetDyn _
    | JsPropSetDyn _
    | JsArrayGet _
    | JsArraySet _
    | JsNewArray _
    | JsNewObject _
    | ICGet _
    | Await _
    | Yield _ -> JavaScriptSemantics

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
    WarnOnJsBoolValueIf = true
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
    WarnOnJsBoolValueIf = false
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
    WarnOnJsBoolValueIf = true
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
    WarnOnJsBoolValueIf = false
    WarnOnRuntimeCall = false
}

let rec private semanticChildren (expr: Expr) : (string * Expr) list =
    match expr with
    | Lit _ | Var _ | Continue _ | Rethrow _ -> []
    | Let(_, value, body) -> ["value", value; "body", body]
    | Set(_, value) -> ["value", value]
    | LetRec(bindings, body) ->
        ("body", body)
        :: (bindings
            |> List.mapi (fun i (name, _, _, bindingBody) ->
                sprintf "binding%d:%s" i (Ident.toLabel name), bindingBody))
    | Lambda(_, _, body) -> ["body", body]
    | Seq(a, b) -> ["first", a; "second", b]
    | IfJsBool(c, t, e)
    | IfFSharpBool(c, t, e)
    | IfRawBool(c, t, e)
    | IfJsTruthy(c, t, e) -> ["cond", c; "then", t; "else", e]
    | Block body | Loop body -> ["body", body]
    | Break(_, values) | Return values ->
        values |> List.mapi (fun i value -> sprintf "value%d" i, value)
    | Op(_, args)
    | FSharpOp(_, args)
    | JsOp(_, args)
    | SemanticBuiltin(_, args)
    | Intrinsic(_, args) ->
        args |> List.mapi (fun i arg -> sprintf "arg%d" i, arg)
    | Load(_, ptr) -> ["ptr", ptr]
    | Store(_, ptr, value) -> ["ptr", ptr; "value", value]
    | FSharpFieldGet(_, receiver, slot) -> ["receiver", receiver; "slot", slot]
    | FSharpFieldSet(_, receiver, slot, value) -> ["receiver", receiver; "slot", slot; "value", value]
    | JsPropGet(obj, _) | ICGet(obj, _, _) -> ["obj", obj]
    | JsPropSet(obj, _, value) -> ["obj", obj; "value", value]
    | JsPropGetDyn(obj, key)
    | JsArrayGet(obj, key) -> ["obj", obj; "key", key]
    | JsPropSetDyn(obj, key, value)
    | JsArraySet(obj, key, value) -> ["obj", obj; "key", key; "value", value]
    | JsNewArray elems ->
        elems |> List.mapi (fun i elem -> sprintf "elem%d" i, elem)
    | JsNewObject props ->
        props |> List.mapi (fun i (_, value) -> sprintf "prop%d" i, value)
    | RuntimeCall(func, args)
    | JsCall(func, args)
    | FSharpCall(func, args)
    | WasmCall(func, args) ->
        ("func", func) :: (args |> List.mapi (fun i arg -> sprintf "arg%d" i, arg))
    | Throw(_, payload) ->
        payload |> List.mapi (fun i value -> sprintf "payload%d" i, value)
    | Try(body, catches, catchAll) ->
        let catchChildren =
            catches |> List.mapi (fun i (_, _, handler) -> sprintf "catch%d" i, handler)
        match catchAll with
        | Some handler -> ("body", body) :: catchChildren @ ["catchAll", handler]
        | None -> ("body", body) :: catchChildren
    | Await(promise, _) -> ["promise", promise]
    | Yield(value, _) -> ["value", value]

let collectSemanticDomains (expr: Expr) =
    let rec loop acc expr =
        let acc' = Set.add (exprNodeSemanticDomain expr) acc
        semanticChildren expr
        |> List.fold (fun state (_, child) -> loop state child) acc'
    loop Set.empty expr

let semanticNodeName = function
    | Lit _ -> "Lit"
    | Var _ -> "Var"
    | Let _ -> "Let"
    | Set _ -> "Set"
    | LetRec _ -> "LetRec"
    | Lambda _ -> "Lambda"
    | Seq _ -> "Seq"
    | IfJsBool _ -> "IfJsBool"
    | IfFSharpBool _ -> "IfFSharpBool"
    | IfRawBool _ -> "IfRawBool"
    | IfJsTruthy _ -> "IfJsTruthy"
    | Block _ -> "Block"
    | Loop _ -> "Loop"
    | Break _ -> "Break"
    | Continue _ -> "Continue"
    | Return _ -> "Return"
    | Op(op, _) -> sprintf "Op(%A)" op
    | FSharpOp(op, _) -> sprintf "FSharpOp(%A)" op
    | FSharpFieldGet(op, _, _) -> sprintf "FSharpFieldGet(%s)" (fsharpFieldGetBuiltinName op)
    | FSharpFieldSet(op, _, _, _) -> sprintf "FSharpFieldSet(%s)" (fsharpFieldSetBuiltinName op)
    | Load(width, _) -> sprintf "Load(%A)" width
    | Store(width, _, _) -> sprintf "Store(%A)" width
    | JsOp(op, _) -> sprintf "JsOp(%A)" op
    | JsPropGet(_, prop) -> sprintf "JsPropGet(%s)" prop
    | JsPropSet(_, prop, _) -> sprintf "JsPropSet(%s)" prop
    | JsPropGetDyn _ -> "JsPropGetDyn"
    | JsPropSetDyn _ -> "JsPropSetDyn"
    | JsArrayGet _ -> "JsArrayGet"
    | JsArraySet _ -> "JsArraySet"
    | JsNewArray _ -> "JsNewArray"
    | JsNewObject _ -> "JsNewObject"
    | RuntimeCall _ -> "RuntimeCall"
    | JsCall _ -> "JsCall"
    | FSharpCall _ -> "FSharpCall"
    | WasmCall _ -> "WasmCall"
    | SemanticBuiltin(builtin, _) -> sprintf "SemanticBuiltin(%s,%s)" (semanticDomainName builtin.Domain) builtin.Name
    | Intrinsic(intrinsic, _) -> sprintf "Intrinsic(%A)" intrinsic
    | Throw(tag, _) -> sprintf "Throw(%d)" tag
    | Try _ -> "Try"
    | Rethrow _ -> "Rethrow"
    | ICGet(_, prop, _) -> sprintf "ICGet(%A)" prop
    | Await _ -> "Await"
    | Yield _ -> "Yield"

let validateSemantics (options: SemanticValidationOptions) (expr: Expr) =
    let appendPath parent child =
        if String.IsNullOrEmpty parent then child else parent + "." + child

    let rec loop path expr =
        let domain = exprNodeSemanticDomain expr
        let node = semanticNodeName expr
        let domainWarnings =
            [ if not (Set.contains domain options.AllowedDomains) then
                  yield {
                      Kind = DisallowedSemanticDomain
                      Path = path
                      Node = node
                      Domain = Some domain
                      Message = sprintf "node has %s semantics outside the allowed semantic set" (semanticDomainName domain)
                  }
              match expr with
              | SemanticBuiltin(builtin, _) when options.WarnOnUnknownBuiltin && domain = UnknownSemantics ->
                  yield {
                      Kind = UnknownBuiltinSemanticDomain
                      Path = path
                      Node = node
                      Domain = Some domain
                      Message = sprintf "builtin '%s' has explicit unknown semantic domain" builtin.Name
                  }
              | _ -> ()
              match expr with
              | SemanticBuiltin(builtin, _) when options.WarnOnBuiltinDomainMismatch ->
                  let classifiedDomain = builtinSemanticDomain builtin.Name
                  if classifiedDomain <> UnknownSemantics && classifiedDomain <> domain then
                      yield {
                          Kind = BuiltinSemanticDomainMismatch
                          Path = path
                          Node = node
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
              | IfJsBool _ when options.WarnOnJsBoolValueIf ->
                  yield {
                      Kind = JsBoolValueConditionWarning
                      Path = path
                      Node = node
                      Domain = Some JavaScriptSemantics
                      Message = "JS bool-value branch in this semantic context; use IfFSharpBool for F# source booleans, IfRawBool for helper/machine scalar booleans, or IfJsTruthy for raw JS conditions"
                  }
              | RuntimeCall _ when options.WarnOnRuntimeCall ->
                  yield {
                      Kind = RuntimeCallSemanticWarning
                      Path = path
                      Node = node
                      Domain = Some RuntimeSemantics
                      Message = "RuntimeCall is an internal ABI call and is not valid source-language call semantics"
                  }
              | _ -> () ]
        let childWarnings =
            semanticChildren expr
            |> List.collect (fun (label, child) -> loop (appendPath path label) child)
        domainWarnings @ childWarnings

    loop "root" expr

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

let rec prettyPrint (expr: Expr) : string =
    let indent s = s |> String.collect (fun c -> if c = '\n' then "\n  " else string c)
    match expr with
    | Lit(LInt n) -> sprintf "%d" n
    | Lit(LFloat f) -> sprintf "%f" f
    | Lit(LBool b) -> if b then "true" else "false"
    | Lit(LString s) -> sprintf "\"%s\"" s
    | Lit LNull -> "null"
    | Lit LUndefined -> "undefined"
    | Var v -> Ident.toLabel v
    | Let(names, value, body) ->
        sprintf "let %s = %s in\n%s" (names |> List.map Ident.toLabel |> String.concat ", ") (prettyPrint value) (prettyPrint body)
    | Set(name, value) ->
        sprintf "%s := %s" (Ident.toLabel name) (prettyPrint value)
    | LetRec(bindings, body) ->
        let bindStr = bindings |> List.map (fun (n, ps, rest, b) ->
            let restStr = rest |> Option.map (Ident.toLabel >> sprintf ", ...%s") |> Option.defaultValue ""
            sprintf "%s(%s%s) = %s" (Ident.toLabel n) (ps |> List.map Ident.toLabel |> String.concat ", ") restStr (prettyPrint b))
        sprintf "letrec %s in\n%s" (String.concat " and " bindStr) (prettyPrint body)
    | Lambda(params, rest, body) ->
        let restStr = rest |> Option.map (Ident.toLabel >> sprintf ", ...%s") |> Option.defaultValue ""
        sprintf "fun(%s%s) -> %s" (params |> List.map Ident.toLabel |> String.concat ", ") restStr (prettyPrint body)
    | Seq(a, b) ->
        sprintf "%s;\n%s" (prettyPrint a) (prettyPrint b)
    | IfJsBool(c, t, e) ->
        sprintf "if[js-bool] %s then\n  %s\nelse\n  %s" (prettyPrint c) (indent (prettyPrint t)) (indent (prettyPrint e))
    | IfFSharpBool(c, t, e) ->
        sprintf "if[fsharp-bool] %s then\n  %s\nelse\n  %s" (prettyPrint c) (indent (prettyPrint t)) (indent (prettyPrint e))
    | IfRawBool(c, t, e) ->
        sprintf "if[raw-bool] %s then\n  %s\nelse\n  %s" (prettyPrint c) (indent (prettyPrint t)) (indent (prettyPrint e))
    | IfJsTruthy(c, t, e) ->
        sprintf "if[js-truthy] %s then\n  %s\nelse\n  %s" (prettyPrint c) (indent (prettyPrint t)) (indent (prettyPrint e))
    | Block body ->
        sprintf "block {\n  %s\n}" (indent (prettyPrint body))
    | Loop body ->
        sprintf "loop {\n  %s\n}" (indent (prettyPrint body))
    | Break(d, vs) ->
        sprintf "break %d (%s)" d (vs |> List.map prettyPrint |> String.concat ", ")
    | Continue d ->
        sprintf "continue %d" d
    | Return vs ->
        sprintf "return (%s)" (vs |> List.map prettyPrint |> String.concat ", ")
    | Op(op, args) ->
        sprintf "%A(%s)" op (args |> List.map prettyPrint |> String.concat ", ")
    | Load(w, ptr) ->
        sprintf "load%A(%s)" w (prettyPrint ptr)
    | Store(w, ptr, v) ->
        sprintf "store%A(%s, %s)" w (prettyPrint ptr) (prettyPrint v)
    | JsOp(op, args) ->
        sprintf "%A(%s)" op (args |> List.map prettyPrint |> String.concat ", ")
    | FSharpOp(op, args) ->
        sprintf "fsharp_%A(%s)" op (args |> List.map prettyPrint |> String.concat ", ")
    | FSharpFieldGet(op, receiver, slot) ->
        sprintf "fsharp_field_get[%s](%s, %s)" (fsharpFieldGetBuiltinName op) (prettyPrint receiver) (prettyPrint slot)
    | FSharpFieldSet(op, receiver, slot, value) ->
        sprintf "fsharp_field_set[%s](%s, %s, %s)" (fsharpFieldSetBuiltinName op) (prettyPrint receiver) (prettyPrint slot) (prettyPrint value)
    | JsPropGet(obj, prop) ->
        sprintf "%s.%s" (prettyPrint obj) prop
    | JsPropSet(obj, prop, v) ->
        sprintf "%s.%s = %s" (prettyPrint obj) prop (prettyPrint v)
    | JsPropGetDyn(obj, key) ->
        sprintf "%s[%s]" (prettyPrint obj) (prettyPrint key)
    | JsPropSetDyn(obj, key, v) ->
        sprintf "%s[%s] = %s" (prettyPrint obj) (prettyPrint key) (prettyPrint v)
    | JsArrayGet(arr, idx) ->
        sprintf "%s[%s]" (prettyPrint arr) (prettyPrint idx)
    | JsArraySet(arr, idx, v) ->
        sprintf "%s[%s] = %s" (prettyPrint arr) (prettyPrint idx) (prettyPrint v)
    | JsNewArray elems ->
        sprintf "[%s]" (elems |> List.map prettyPrint |> String.concat ", ")
    | JsNewObject props ->
        sprintf "{ %s }" (props |> List.map (fun (k, v) -> sprintf "%s: %s" k (prettyPrint v)) |> String.concat ", ")
    | RuntimeCall(f, args) ->
        sprintf "runtime_call(%s)(%s)" (prettyPrint f) (args |> List.map prettyPrint |> String.concat ", ")
    | JsCall(f, args) ->
        sprintf "js_call(%s)(%s)" (prettyPrint f) (args |> List.map prettyPrint |> String.concat ", ")
    | FSharpCall(f, args) ->
        sprintf "fsharp_call(%s)(%s)" (prettyPrint f) (args |> List.map prettyPrint |> String.concat ", ")
    | WasmCall(f, args) ->
        sprintf "wasm_call(%s)(%s)" (prettyPrint f) (args |> List.map prettyPrint |> String.concat ", ")
    | SemanticBuiltin(builtin, args) ->
        sprintf "@%s:%s(%s)" (semanticDomainName builtin.Domain) builtin.Name (args |> List.map prettyPrint |> String.concat ", ")
    | Intrinsic(intr, args) ->
        sprintf "%%%A(%s)" intr (args |> List.map prettyPrint |> String.concat ", ")
    | Throw(tag, payload) ->
        sprintf "throw #%d (%s)" tag (payload |> List.map prettyPrint |> String.concat ", ")
    | Try(body, catches, catchAll) ->
        let catchStr = catches |> List.map (fun (tag, bindings, handler) ->
            sprintf "catch #%d (%s) -> %s" tag (bindings |> List.map Ident.toLabel |> String.concat ", ") (prettyPrint handler))
        let catchAllStr = catchAll |> Option.map (fun h -> sprintf "catch_all -> %s" (prettyPrint h)) |> Option.defaultValue ""
        sprintf "try {\n  %s\n} %s %s" (indent (prettyPrint body)) (String.concat " " catchStr) catchAllStr
    | Rethrow d ->
        sprintf "rethrow %d" d
    | ICGet(obj, propHash, icDataAddr) ->
        sprintf "ic_get(%s, 0x%X, 0x%X)" (prettyPrint obj) propHash icDataAddr
    | Await(promise, site) ->
        sprintf "await %s (asyncPromise=%s, site=%d)" (prettyPrint promise) (Ident.toLabel site.AsyncPromise) site.SiteId
    | Yield(value, genState) ->
        sprintf "yield %s (genState=%s)" (prettyPrint value) (Ident.toLabel genState)

// ============================================================================
// Analysis: find modified variables
// ============================================================================

/// Find all variables that are modified (Set) in an expression
let rec modifiedVars (expr: Expr) : Set<Ident> =
    match expr with
    | Lit _ | Var _ -> Set.empty
    | Let(_, value, body) -> Set.union (modifiedVars value) (modifiedVars body)
    | Set(name, value) -> Set.add name (modifiedVars value)
    | LetRec(bindings, body) ->
        let bindingMods = bindings |> List.map (fun (_, _, _, b) -> modifiedVars b) |> Set.unionMany
        Set.union bindingMods (modifiedVars body)
    | Lambda(_, _, body) -> modifiedVars body
    | Seq(a, b) -> Set.union (modifiedVars a) (modifiedVars b)
    | IfJsBool(c, t, e)
    | IfFSharpBool(c, t, e)
    | IfRawBool(c, t, e)
    | IfJsTruthy(c, t, e) -> Set.unionMany [modifiedVars c; modifiedVars t; modifiedVars e]
    | Block body -> modifiedVars body
    | Loop body -> modifiedVars body
    | Break(_, vs) -> vs |> List.map modifiedVars |> Set.unionMany
    | Continue _ -> Set.empty
    | Return vs -> vs |> List.map modifiedVars |> Set.unionMany
    | Op(_, args) -> args |> List.map modifiedVars |> Set.unionMany
    | FSharpOp(_, args) -> args |> List.map modifiedVars |> Set.unionMany
    | FSharpFieldGet(_, receiver, slot) -> Set.union (modifiedVars receiver) (modifiedVars slot)
    | FSharpFieldSet(_, receiver, slot, value) -> Set.unionMany [modifiedVars receiver; modifiedVars slot; modifiedVars value]
    | Load(_, ptr) -> modifiedVars ptr
    | Store(_, ptr, v) -> Set.union (modifiedVars ptr) (modifiedVars v)
    | JsOp(_, args) -> args |> List.map modifiedVars |> Set.unionMany
    | JsPropGet(obj, _) -> modifiedVars obj
    | JsPropSet(obj, _, v) -> Set.union (modifiedVars obj) (modifiedVars v)
    | JsPropGetDyn(obj, key) -> Set.union (modifiedVars obj) (modifiedVars key)
    | JsPropSetDyn(obj, key, v) -> Set.unionMany [modifiedVars obj; modifiedVars key; modifiedVars v]
    | JsArrayGet(arr, idx) -> Set.union (modifiedVars arr) (modifiedVars idx)
    | JsArraySet(arr, idx, v) -> Set.unionMany [modifiedVars arr; modifiedVars idx; modifiedVars v]
    | JsNewArray elems -> elems |> List.map modifiedVars |> Set.unionMany
    | JsNewObject props -> props |> List.map (snd >> modifiedVars) |> Set.unionMany
    | RuntimeCall(f, args)
    | JsCall(f, args)
    | FSharpCall(f, args)
    | WasmCall(f, args) -> Set.union (modifiedVars f) (args |> List.map modifiedVars |> Set.unionMany)
    | SemanticBuiltin(_, args) -> args |> List.map modifiedVars |> Set.unionMany
    | Intrinsic(_, args) -> args |> List.map modifiedVars |> Set.unionMany
    | Throw(_, payload) -> payload |> List.map modifiedVars |> Set.unionMany
    | Try(body, catches, catchAll) ->
        let bodyMods = modifiedVars body
        let catchMods = catches |> List.map (fun (_, _, h) -> modifiedVars h) |> Set.unionMany
        let catchAllMods = catchAll |> Option.map modifiedVars |> Option.defaultValue Set.empty
        Set.unionMany [bodyMods; catchMods; catchAllMods]
    | Rethrow _ -> Set.empty
    | ICGet(obj, _, _) -> modifiedVars obj
    | Await(promise, _) -> modifiedVars promise
    | Yield(value, _) -> modifiedVars value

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
                let mutable bodyBound = Set.union boundWithFuncs (Set.ofList parms)
                match rest with
                | Some r -> bodyBound <- Set.add r bodyBound
                | None -> ()
                work.Push(b, bodyBound)
        | Lambda(parms, rest, body) ->
            let mutable bodyBound = Set.union bound (Set.ofList parms)
            match rest with
            | Some r -> bodyBound <- Set.add r bodyBound
            | None -> ()
            work.Push(body, bodyBound)
        | Seq(a, b) ->
            work.Push(b, bound)
            work.Push(a, bound)
        | IfJsBool(c, t, e)
        | IfFSharpBool(c, t, e)
        | IfRawBool(c, t, e)
        | IfJsTruthy(c, t, e) ->
            work.Push(e, bound)
            work.Push(t, bound)
            work.Push(c, bound)
        | Block body | Loop body ->
            work.Push(body, bound)
        | Break(_, vs) | Return vs ->
            for v in vs do work.Push(v, bound)
        | Continue _ -> ()
        | Op(_, args) | FSharpOp(_, args) | JsOp(_, args) | SemanticBuiltin(_, args) | Intrinsic(_, args) ->
            for a in args do work.Push(a, bound)
        | FSharpFieldGet(_, receiver, slot) ->
            work.Push(slot, bound)
            work.Push(receiver, bound)
        | FSharpFieldSet(_, receiver, slot, value) ->
            work.Push(value, bound)
            work.Push(slot, bound)
            work.Push(receiver, bound)
        | Load(_, ptr) ->
            work.Push(ptr, bound)
        | Store(_, ptr, v) ->
            work.Push(v, bound)
            work.Push(ptr, bound)
        | JsPropGet(obj, _) | ICGet(obj, _, _) ->
            work.Push(obj, bound)
        | JsPropSet(obj, _, v) ->
            work.Push(v, bound)
            work.Push(obj, bound)
        | JsPropGetDyn(obj, key) | JsArrayGet(obj, key) ->
            work.Push(key, bound)
            work.Push(obj, bound)
        | JsPropSetDyn(obj, key, v) | JsArraySet(obj, key, v) ->
            work.Push(v, bound)
            work.Push(key, bound)
            work.Push(obj, bound)
        | JsNewArray elems ->
            for e in elems do work.Push(e, bound)
        | JsNewObject props ->
            for (_, v) in props do work.Push(v, bound)
        | RuntimeCall(f, args)
        | JsCall(f, args)
        | FSharpCall(f, args)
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
        | Rethrow _ -> ()
        | Await(promise, _) ->
            work.Push(promise, bound)
        | Yield(value, _) ->
            work.Push(value, bound)

    free
