/// HighLang → Core IR conversion
/// Structural tree-to-tree translation applying Expr/Stmt/Term discipline.
/// Key: HL is expression-oriented (everything returns a value).
/// Core separates Expr (pure), Stmt (effects), Term (control).
///
/// Strategy: convertTerm puts HL in tail/control position.
/// exprOf extracts a pure value, accumulating side-effect stmts.
module Js.IR.HLToCore

open Js.IR.Types
open Js.IR.Ident
open Js.IR.SemanticDomains
open System.Threading
module HL = Js.IR.HighLang
module C = Js.IR.Core

// ============================================================================
// Fresh name generator
// ============================================================================

type FreshGen() =
    let mutable counter = 0
    let mutable sourceCounter = 2
    let mutable knownFunctions = Set.empty<Ident>
    let mutable declaredVars = Set.empty<Ident>
    let mutable renames = Map.empty<Ident, Ident list>
    let scopeStack = System.Collections.Generic.Stack<Set<Ident> * Set<Ident> * Map<Ident, Ident list>>()
    member _.Fresh(prefix: string) : Ident =
        counter <- counter + 1
        Ident.gen (prefix + "_" + string counter)
    member _.FreshSourceLike(v: Ident) : Ident =
        let fresh = (Ident.name v, sourceCounter)
        sourceCounter <- sourceCounter + 1
        fresh
    member _.Lookup(name: Ident) =
        match Map.tryFind name renames with
        | Some (fresh :: _) -> fresh
        | Some [] | None -> name
    member _.PushScope() = scopeStack.Push((declaredVars, knownFunctions, renames))
    member _.PopScope() =
        let (dv, kf, rs) = scopeStack.Pop()
        declaredVars <- dv
        knownFunctions <- kf
        renames <- rs
    member _.KnownFunctions = knownFunctions
    member _.AddKnownFunction(name: Ident) =
        knownFunctions <- Set.add name knownFunctions
    /// Track a variable as declared (via HL.Let or function param).
    /// Removes the name from knownFunctions so params shadow letrec names.
    member this.DeclareVar(name: Ident) =
        let fresh =
            if Ident.isSource name then
                let fresh = this.FreshSourceLike name
                Js.IR.FrameState.copy fresh name
                fresh
            else
                name
        let stack =
            match Map.tryFind name renames with
            | Some ids -> fresh :: ids
            | None -> [fresh]
        renames <- Map.add name stack renames
        declaredVars <- Set.add fresh declaredVars
        knownFunctions <- Set.remove name knownFunctions
        knownFunctions <- Set.remove fresh knownFunctions
        fresh
    /// Check if a variable is declared (HL.Let, param, or LetRec function name).
    /// HL.Set to an undeclared variable should emit SLet (first definition).
    member _.IsDeclared(name: Ident) =
        let resolved =
            match Map.tryFind name renames with
            | Some (fresh :: _) -> fresh
            | Some [] | None -> name
        declaredVars.Contains(resolved) || knownFunctions.Contains(name) || knownFunctions.Contains(resolved)
    member _.ScopeDepth = scopeStack.Count

// ============================================================================
// HL.Literal → Core.Expr
// ============================================================================

let litToExpr (lit: HL.Literal) : C.Expr =
    match lit with
    | HL.LInt n -> C.ELit n
    | HL.LFloat f -> C.EFloat f
    | HL.LBool b -> C.EBool b
    | HL.LString s -> C.EString s
    | HL.LNull -> C.ENull
    | HL.LUndefined -> C.EUndefined

// ============================================================================
// Helpers
// ============================================================================

/// Wrap a term with preceding statements
let rec wrapStmts (stmts: C.Stmt list) (term: C.Term) : C.Term =
    match stmts with
    | [] -> term
    | _ ->
        match term with
        | C.TSeq(existingStmts, innerTerm) -> C.TSeq(stmts @ existingStmts, innerTerm)
        | _ -> C.TSeq(stmts, term)

/// Check if an HL expression is "simple" (no control flow, directly translatable to Expr)
let rec isSimple (e: HL.Expr) : bool =
    match e with
    | HL.Lit _ | HL.Var _ -> true
    | HL.Op(_, args) | HL.FSharpOp(_, args) | HL.JsOp(_, args) | HL.JsNewArray args
    | HL.SemanticBuiltin(_, args) | HL.Intrinsic(_, args) ->
        args |> List.forall isSimple
    | HL.FSharpFieldGet(_, receiver, slot) -> isSimple receiver && isSimple slot
    | HL.FSharpFieldSet(_, receiver, slot, value) -> isSimple receiver && isSimple slot && isSimple value
    | HL.RuntimeCall(func, args)
    | HL.JsCall(func, args)
    | HL.FSharpCall(func, args)
    | HL.WasmCall(func, args) -> isSimple func && args |> List.forall isSimple
    | HL.Load(_, ptr) -> isSimple ptr
    | HL.JsPropGet(obj, _) -> isSimple obj
    | HL.JsPropGetDyn(obj, key) -> isSimple obj && isSimple key
    | HL.JsArrayGet(arr, idx) -> isSimple arr && isSimple idx
    | HL.JsNewObject props -> props |> List.forall (snd >> isSimple)
    | HL.ICGet(obj, _, _) -> isSimple obj
    | HL.Let _ | HL.Set _ | HL.Seq _ -> false
    | _ -> false

/// Check if an HL expression contains control flow (can't be flattened to Stmt list)
let rec hasControlFlow (e: HL.Expr) : bool =
    match e with
    | HL.IfJsBool _ | HL.IfFSharpBool _ | HL.IfRawBool _ | HL.IfJsTruthy _ | HL.Block _ | HL.Loop _ | HL.Break _ | HL.Continue _
    | HL.Return _ | HL.LetRec _ | HL.Throw _ | HL.Try _ | HL.Rethrow _
    | HL.Await _ | HL.Yield _ | HL.Lambda _ -> true
    | HL.Seq(e1, e2) -> hasControlFlow e1 || hasControlFlow e2
    | HL.Let(_, rhs, body) -> hasControlFlow rhs || hasControlFlow body
    | HL.Set(_, value) -> hasControlFlow value
    | HL.FSharpFieldGet(_, receiver, slot) -> hasControlFlow receiver || hasControlFlow slot
    | HL.FSharpFieldSet(_, receiver, slot, value) -> hasControlFlow receiver || hasControlFlow slot || hasControlFlow value
    | _ -> false

let rec private hasSuspension (e: HL.Expr) : bool =
    match e with
    | HL.Await _
    | HL.Yield _ -> true
    | HL.Seq(e1, e2) -> hasSuspension e1 || hasSuspension e2
    | HL.Let(_, rhs, body) -> hasSuspension rhs || hasSuspension body
    | HL.Set(_, value) -> hasSuspension value
    | HL.FSharpFieldGet(_, receiver, slot) -> hasSuspension receiver || hasSuspension slot
    | HL.FSharpFieldSet(_, receiver, slot, value) -> hasSuspension receiver || hasSuspension slot || hasSuspension value
    | HL.IfJsBool(cond, thn, els)
    | HL.IfFSharpBool(cond, thn, els)
    | HL.IfRawBool(cond, thn, els)
    | HL.IfJsTruthy(cond, thn, els) -> hasSuspension cond || hasSuspension thn || hasSuspension els
    | HL.Block body
    | HL.Loop body -> hasSuspension body
    | HL.LetRec(_, body) ->
        // Suspensions inside nested function bodies do not suspend the current
        // expression/statement sequence. Only the LetRec body participates in
        // the enclosing control flow.
        hasSuspension body
    | HL.Try(body, catches, catchAll) ->
        hasSuspension body
        || (catches |> List.exists (fun (_, _, h) -> hasSuspension h))
        || (catchAll |> Option.exists hasSuspension)
    | _ -> false

/// Replace all THalt(x) in a term with cont(x).
/// Used to graft continuations onto control-flow exits.
/// Does NOT recurse into TBlock/TLoop — those are self-contained and
/// produce their own result (via TBreak). Uses TSeqTerm to sequence them.
let rec replaceHalt (cont: C.Expr -> C.Term) (term: C.Term) : C.Term =
    match term with
    | C.THalt(expr) -> cont expr
    | C.TSeq(stmts, inner) -> C.TSeq(stmts, replaceHalt cont inner)
    | C.TSeqTerm(t1, t2) -> C.TSeqTerm(t1, replaceHalt cont t2)
    | C.TIfJsBool(cond, thn, els) -> C.TIfJsBool(cond, replaceHalt cont thn, replaceHalt cont els)
    | C.TIfRawBool(cond, thn, els) -> C.TIfRawBool(cond, replaceHalt cont thn, replaceHalt cont els)
    | C.TLetRec(funs, body) -> C.TLetRec(funs, replaceHalt cont body)
    | C.TTry(body, exn, handler) -> C.TTry(replaceHalt cont body, exn, replaceHalt cont handler)
    | C.TAwait(e, ap, r, k) -> C.TAwait(e, ap, r, replaceHalt cont k)
    | C.TYield(e, gs, r, k) -> C.TYield(e, gs, r, replaceHalt cont k)
    // Self-contained scopes — sequence with TSeqTerm
    | C.TBlock _ | C.TLoop _ -> C.TSeqTerm(term, cont C.EUndefined)
    // These are terminal — don't touch them
    | C.TBreak _ | C.TContinue _ | C.TReturn _ | C.TThrow _ -> term

let private coreExprIsDiscardable = function
    | C.ELit _ | C.EBool _ | C.ENull | C.EUndefined | C.EVar _
    | C.EString _ | C.EFloat _ -> true
    | _ -> false

let private jsTruthyAsBoolValue (cond: HL.Expr) =
    HL.javaScriptBuiltin "js_not" [HL.javaScriptBuiltin "js_not" [cond]]

let private coreInt n =
    C.ELit n

let private corePrim op args =
    C.EPrim(op, args)

let private coreRawFloatIsNaN bits =
    let exponent =
        corePrim
            (IAnd W64)
            [
                corePrim (IShrU W64) [bits; coreInt 52L]
                coreInt 0x7FFL
            ]
    let mantissa =
        corePrim
            (IAnd W64)
            [
                bits
                coreInt 0x000FFFFFFFFFFFFFL
            ]
    corePrim
        (IAnd W64)
        [
            corePrim (ICmp(W64, Eq)) [exponent; coreInt 0x7FFL]
            corePrim (ICmp(W64, Ne)) [mantissa; coreInt 0L]
        ]

let private coreRawFloatIsInfinity bits =
    let absBits =
        corePrim (IAnd W64) [bits; coreInt 0x7FFFFFFFFFFFFFFFL]
    corePrim (ICmp(W64, Eq)) [absBits; coreInt 0x7FF0000000000000L]

let private fsharpFloatCompareToCore cmp left right =
    let nan =
        corePrim (IOr W64) [coreRawFloatIsNaN left; coreRawFloatIsNaN right]
    let rawCmp =
        C.EIntrinsic(FloatCmp, [left; right])
    let cmpTest =
        match cmp with
        | Lt -> corePrim (ICmp(W64, Lt)) [rawCmp; coreInt 0L]
        | Le -> corePrim (ICmp(W64, Le)) [rawCmp; coreInt 0L]
        | Gt -> corePrim (ICmp(W64, Gt)) [rawCmp; coreInt 0L]
        | Ge -> corePrim (ICmp(W64, Ge)) [rawCmp; coreInt 0L]
        | Eq -> corePrim (ICmp(W64, Eq)) [rawCmp; coreInt 0L]
        | Ne -> corePrim (ICmp(W64, Ne)) [rawCmp; coreInt 0L]
    match cmp with
    | Ne -> corePrim (IOr W64) [nan; cmpTest]
    | _ ->
        let notNan = corePrim (ICmp(W64, Eq)) [nan; coreInt 0L]
        corePrim (IAnd W64) [notNan; cmpTest]

let private fsharpFloatUnaryMathIntrinsic = function
    | HL.FloatMathAbs -> None
    | HL.FloatMathSqrt -> Some FloatSqrt
    | HL.FloatMathSin -> Some FloatSin
    | HL.FloatMathCos -> Some FloatCos
    | HL.FloatMathTan -> Some FloatTan
    | HL.FloatMathAsin -> Some FloatAsin
    | HL.FloatMathAcos -> Some FloatAcos
    | HL.FloatMathAtan -> Some FloatAtan
    | HL.FloatMathLog -> Some FloatLog
    | HL.FloatMathLog2 -> Some FloatLog2
    | HL.FloatMathLog10 -> Some FloatLog10
    | HL.FloatMathExp -> Some FloatExp
    | HL.FloatMathCbrt -> Some FloatCbrt
    | HL.FloatMathFloor -> Some FloatFloor
    | HL.FloatMathCeil -> Some FloatCeil
    | HL.FloatMathRound -> Some FloatNearest
    | HL.FloatMathTrunc -> Some FloatTrunc

let private fsharpOpToCore op args =
    match op, args with
    | HL.FSharpIntCompare(width, isUnsigned, cmp), [left; right] ->
        let prim =
            if isUnsigned then ICmpU(width, cmp)
            else ICmp(width, cmp)
        C.EPrim(prim, [left; right])
    | HL.FSharpIntBinary(width, isUnsigned, op), [left; right] ->
        let prim =
            match op with
            | HL.IntAdd -> IAdd width
            | HL.IntSub -> ISub width
            | HL.IntMul -> IMul width
            | HL.IntDiv -> if isUnsigned then IDivU width else IDiv width
            | HL.IntRem -> if isUnsigned then IRemU width else IRem width
            | HL.IntAnd -> IAnd width
            | HL.IntOr -> IOr width
            | HL.IntXor -> IXor width
            | HL.IntShl -> IShl width
            | HL.IntShr -> if isUnsigned then IShrU width else IShr width
        C.EPrim(prim, [left; right])
    | HL.FSharpIntUnary(width, _, op), [value] ->
        match op with
        | HL.IntNeg ->
            corePrim (ISub width) [coreInt 0L; value]
        | HL.IntAbs ->
            let shift =
                match width with
                | W8 -> 7L
                | W16 -> 15L
                | W32 -> 31L
                | W64 -> 63L
            let mask = corePrim (IShr width) [value; coreInt shift]
            corePrim (ISub width) [corePrim (IXor width) [value; mask]; mask]
    | HL.FSharpIntMinMax(width, isUnsigned, op), [left; right] ->
        let cmp =
            match op with
            | HL.IntMin -> Lt
            | HL.IntMax -> Gt
        let comparePrim =
            if isUnsigned then ICmpU(width, cmp)
            else ICmp(width, cmp)
        let cond = corePrim comparePrim [left; right]
        let mask = corePrim (ISub width) [coreInt 0L; cond]
        let inverseMask = corePrim (IXor width) [mask; coreInt -1L]
        corePrim
            (IOr width)
            [
                corePrim (IAnd width) [mask; left]
                corePrim (IAnd width) [inverseMask; right]
            ]
    | HL.FSharpBoolUnary op, [value] ->
        match op with
        | HL.BoolNot ->
            corePrim (ICmp(W64, Eq)) [value; coreInt 0L]
    | HL.FSharpIntToFloat64(_, _), [value] ->
        C.EIntrinsic(FloatFromInt, [value])
    | HL.FSharpFloatUnary op, [value] ->
        match op with
        | HL.FloatNeg ->
            let signBit = corePrim (IShl W64) [coreInt 1L; coreInt 63L]
            corePrim (IXor W64) [value; signBit]
    | HL.FSharpFloatBinary op, [left; right] ->
        let intrinsic =
            match op with
            | HL.FloatAdd -> FloatAdd
            | HL.FloatSub -> FloatSub
            | HL.FloatMul -> FloatMul
            | HL.FloatDiv -> FloatDiv
        C.EIntrinsic(intrinsic, [left; right])
    | HL.FSharpFloatCompare cmp, [left; right] ->
        fsharpFloatCompareToCore cmp left right
    | HL.FSharpFloatToInt64, [value] ->
        C.EIntrinsic(FloatToInt, [value])
    | HL.FSharpFloatUnaryMath op, [value] ->
        match fsharpFloatUnaryMathIntrinsic op with
        | Some intrinsic -> C.EIntrinsic(intrinsic, [value])
        | None -> corePrim (IAnd W64) [value; coreInt 0x7FFFFFFFFFFFFFFFL]
    | HL.FSharpFloatBinaryMath op, [left; right] ->
        let intrinsic =
            match op with
            | HL.FloatMathPow -> FloatPow
            | HL.FloatMathAtan2 -> FloatAtan2
        C.EIntrinsic(intrinsic, [left; right])
    | HL.FSharpFloatPredicate op, [value] ->
        match op with
        | HL.FloatIsNaN -> coreRawFloatIsNaN value
        | HL.FloatIsInfinity -> coreRawFloatIsInfinity value
    | _ ->
        failwithf "Unsupported HighLang FSharpOp lowering: %A with %d args" op args.Length

let rec private appendSequencedTail (t1: C.Term) (t2: C.Term) : C.Term =
    match t1 with
    | C.TSeq(stmts, term) -> C.TSeq(stmts, appendSequencedTail term t2)
    | C.TSeqTerm(a, b) -> C.TSeqTerm(a, appendSequencedTail b t2)
    | C.THalt expr ->
        if coreExprIsDiscardable expr then t2
        else C.TSeq([C.SDo expr], t2)
    | C.TIfJsBool(cond, thn, els) -> C.TIfJsBool(cond, appendSequencedTail thn t2, appendSequencedTail els t2)
    | C.TIfRawBool(cond, thn, els) -> C.TIfRawBool(cond, appendSequencedTail thn t2, appendSequencedTail els t2)
    | C.TLetRec(funs, body) -> C.TLetRec(funs, appendSequencedTail body t2)
    | C.TTry(body, exn, handler) -> C.TTry(appendSequencedTail body t2, exn, appendSequencedTail handler t2)
    | C.TAwait(e, ap, r, k) -> C.TAwait(e, ap, r, appendSequencedTail k t2)
    | C.TYield(e, gs, r, k) -> C.TYield(e, gs, r, appendSequencedTail k t2)
    | _ -> C.TSeqTerm(t1, t2)

let private collectSeq (e: HL.Expr) : HL.Expr list * HL.Expr =
    let rec loop acc cur =
        match cur with
        | HL.Seq(a, b) -> loop (a :: acc) b
        | _ -> List.rev acc, cur
    loop [] e

let private rebuildSeq (prefix: HL.Expr list) (tail: HL.Expr) : HL.Expr =
    (tail, List.rev prefix) ||> List.fold (fun acc part -> HL.Seq(part, acc))

// ============================================================================
// Pre-pass: lift control flow from sub-expression positions into Let bindings
// ============================================================================

/// Lift control-flow sub-expressions into Let bindings.
/// Transforms e.g. f(if c then a else b) → (let _t = if c then a else b in f(_t))
/// This ensures exprOf only sees expressions without nested control flow.
let rec liftCF (gen: FreshGen) (e: HL.Expr) : HL.Expr =
    match e with
    // Already terminal / leaf
    | HL.Lit _ | HL.Var _ -> e
    // Compound expressions: lift CF from sub-expressions
    | HL.Op(op, args) ->
        let args', binds = liftArgs gen args
        wrapBinds binds (HL.Op(op, args'))
    | HL.FSharpOp(op, args) ->
        let args', binds = liftArgs gen args
        wrapBinds binds (HL.FSharpOp(op, args'))
    | HL.JsOp(op, args) ->
        let args', binds = liftArgs gen args
        wrapBinds binds (HL.JsOp(op, args'))
    | HL.Load(w, ptr) ->
        let ptr', binds = liftArg gen ptr
        wrapBinds binds (HL.Load(w, ptr'))
    | HL.JsPropGet(obj, prop) ->
        let obj', binds = liftArg gen obj
        wrapBinds binds (HL.JsPropGet(obj', prop))
    | HL.JsPropGetDyn(obj, key) ->
        let obj', b1 = liftArg gen obj
        let key', b2 = liftArg gen key
        wrapBinds (b1 @ b2) (HL.JsPropGetDyn(obj', key'))
    | HL.JsArrayGet(arr, idx) ->
        let arr', b1 = liftArg gen arr
        let idx', b2 = liftArg gen idx
        wrapBinds (b1 @ b2) (HL.JsArrayGet(arr', idx'))
    | HL.JsNewArray elems ->
        let elems', binds = liftArgs gen elems
        wrapBinds binds (HL.JsNewArray elems')
    | HL.JsNewObject props ->
        let props', binds =
            props |> List.fold (fun (ps, bs) (k, v) ->
                let v', b = liftArg gen v
                (ps @ [(k, v')], bs @ b)) ([], [])
        wrapBinds binds (HL.JsNewObject props')
    | HL.ICGet(obj, h, ic) ->
        let obj', binds = liftArg gen obj
        wrapBinds binds (HL.ICGet(obj', h, ic))
    | HL.RuntimeCall(func, args) ->
        if hasSuspension func || (args |> List.exists hasSuspension) then
            let bindOperand prefix expr =
                let lifted = liftCF gen expr
                let tmp = gen.Fresh(prefix)
                HL.Var tmp, [(tmp, lifted)]
            let func', funcBinds =
                match func with
                | HL.Var name when gen.KnownFunctions.Contains name -> func, []
                | _ -> bindOperand "_runtime_call" func
            let args', argBinds =
                args
                |> List.mapi (fun i arg -> bindOperand (sprintf "_arg%d" i) arg)
                |> List.unzip
            wrapBinds (funcBinds @ (argBinds |> List.collect id)) (HL.RuntimeCall(func', args'))
        else
            let func', b0 = liftArg gen func
            let args', b1 = liftArgs gen args
            wrapBinds (b0 @ b1) (HL.RuntimeCall(func', args'))
    | HL.JsCall(func, args) ->
        if hasSuspension func || (args |> List.exists hasSuspension) then
            let bindOperand prefix expr =
                let lifted = liftCF gen expr
                let tmp = gen.Fresh(prefix)
                HL.Var tmp, [(tmp, lifted)]
            let func', funcBinds =
                match func with
                | HL.Var name when gen.KnownFunctions.Contains name -> func, []
                | _ -> bindOperand "_js_call" func
            let args', argBinds =
                args
                |> List.mapi (fun i arg -> bindOperand (sprintf "_arg%d" i) arg)
                |> List.unzip
            wrapBinds (funcBinds @ (argBinds |> List.collect id)) (HL.JsCall(func', args'))
        else
            let func', b0 = liftArg gen func
            let args', b1 = liftArgs gen args
            wrapBinds (b0 @ b1) (HL.JsCall(func', args'))
    | HL.FSharpCall(func, args) ->
        if hasSuspension func || (args |> List.exists hasSuspension) then
            let bindOperand prefix expr =
                let lifted = liftCF gen expr
                let tmp = gen.Fresh(prefix)
                HL.Var tmp, [(tmp, lifted)]
            let func', funcBinds =
                match func with
                | HL.Var name when gen.KnownFunctions.Contains name -> func, []
                | _ -> bindOperand "_fsharp_call" func
            let args', argBinds =
                args
                |> List.mapi (fun i arg -> bindOperand (sprintf "_arg%d" i) arg)
                |> List.unzip
            wrapBinds (funcBinds @ (argBinds |> List.collect id)) (HL.FSharpCall(func', args'))
        else
            let func', b0 = liftArg gen func
            let args', b1 = liftArgs gen args
            wrapBinds (b0 @ b1) (HL.FSharpCall(func', args'))
    | HL.WasmCall(func, args) ->
        if hasSuspension func || (args |> List.exists hasSuspension) then
            let bindOperand prefix expr =
                let lifted = liftCF gen expr
                let tmp = gen.Fresh(prefix)
                HL.Var tmp, [(tmp, lifted)]
            let func', funcBinds =
                match func with
                | HL.Var name when gen.KnownFunctions.Contains name -> func, []
                | _ -> bindOperand "_wasm_call" func
            let args', argBinds =
                args
                |> List.mapi (fun i arg -> bindOperand (sprintf "_arg%d" i) arg)
                |> List.unzip
            wrapBinds (funcBinds @ (argBinds |> List.collect id)) (HL.WasmCall(func', args'))
        else
            let func', b0 = liftArg gen func
            let args', b1 = liftArgs gen args
            wrapBinds (b0 @ b1) (HL.WasmCall(func', args'))
    | HL.SemanticBuiltin(builtin, args) ->
        let args', binds = liftArgs gen args
        wrapBinds binds (HL.SemanticBuiltin(builtin, args'))
    | HL.FSharpFieldGet(op, receiver, slot) ->
        let receiver', b1 = liftArg gen receiver
        let slot', b2 = liftArg gen slot
        wrapBinds (b1 @ b2) (HL.FSharpFieldGet(op, receiver', slot'))
    | HL.FSharpFieldSet(op, receiver, slot, value) ->
        let receiver', b1 = liftArg gen receiver
        let slot', b2 = liftArg gen slot
        let value', b3 = liftArg gen value
        wrapBinds (b1 @ b2 @ b3) (HL.FSharpFieldSet(op, receiver', slot', value'))
    | HL.Intrinsic(intr, args) ->
        let args', binds = liftArgs gen args
        wrapBinds binds (HL.Intrinsic(intr, args'))
    | HL.Store(w, ptr, value) ->
        let ptr', b1 = liftArg gen ptr
        let value', b2 = liftArg gen value
        wrapBinds (b1 @ b2) (HL.Store(w, ptr', value'))
    | HL.JsPropSet(obj, prop, value) ->
        let obj', b1 = liftArg gen obj
        let value', b2 = liftArg gen value
        wrapBinds (b1 @ b2) (HL.JsPropSet(obj', prop, value'))
    | HL.JsPropSetDyn(obj, key, value) ->
        let obj', b1 = liftArg gen obj
        let key', b2 = liftArg gen key
        let value', b3 = liftArg gen value
        wrapBinds (b1 @ b2 @ b3) (HL.JsPropSetDyn(obj', key', value'))
    | HL.JsArraySet(arr, idx, value) ->
        let arr', b1 = liftArg gen arr
        let idx', b2 = liftArg gen idx
        let value', b3 = liftArg gen value
        wrapBinds (b1 @ b2 @ b3) (HL.JsArraySet(arr', idx', value'))
    // Structural — recurse into sub-structures
    | HL.Let(names, rhs, body) ->
        HL.Let(names, liftCF gen rhs, liftCF gen body)
    | HL.Set(name, value) ->
        HL.Set(name, liftCF gen value)
    | HL.Seq _ ->
        let prefix, tail = collectSeq e
        let prefix' = prefix |> List.map (liftCF gen)
        let tail' = liftCF gen tail
        rebuildSeq prefix' tail'
    | HL.IfJsBool(cond, thn, els) ->
        let cond', binds = liftArg gen cond
        wrapBinds binds (HL.IfJsBool(cond', liftCF gen thn, liftCF gen els))
    | HL.IfFSharpBool(cond, thn, els) ->
        let cond', binds = liftArg gen cond
        wrapBinds binds (HL.IfFSharpBool(cond', liftCF gen thn, liftCF gen els))
    | HL.IfRawBool(cond, thn, els) ->
        let cond', binds = liftArg gen cond
        wrapBinds binds (HL.IfRawBool(cond', liftCF gen thn, liftCF gen els))
    | HL.IfJsTruthy(cond, thn, els) ->
        let cond', binds = liftArg gen cond
        wrapBinds binds (HL.IfJsTruthy(cond', liftCF gen thn, liftCF gen els))
    | HL.Block body -> HL.Block(liftCF gen body)
    | HL.Loop body -> HL.Loop(liftCF gen body)
    | HL.Break(n, vs) ->
        let vs', binds = liftArgs gen vs
        wrapBinds binds (HL.Break(n, vs'))
    | HL.Continue n -> e
    | HL.Return vs ->
        let vs', binds = liftArgs gen vs
        wrapBinds binds (HL.Return vs')
    | HL.LetRec(bindings, body) ->
        let bindings' = bindings |> List.map (fun (n, ps, rest, b) -> (n, ps, rest, liftCF gen b))
        HL.LetRec(bindings', liftCF gen body)
    | HL.Throw(tag, payload) ->
        let payload', binds = liftArgs gen payload
        wrapBinds binds (HL.Throw(tag, payload'))
    | HL.Try(body, catches, catchAll) ->
        let body' = liftCF gen body
        let catches' = catches |> List.map (fun (t, bs, h) -> (t, bs, liftCF gen h))
        let catchAll' = catchAll |> Option.map (liftCF gen)
        HL.Try(body', catches', catchAll')
    | HL.Rethrow _ -> e
    | HL.Await(p, site) ->
        let p', binds = liftArg gen p
        wrapBinds binds (HL.Await(p', site))
    | HL.Yield(v, gs) ->
        let v', binds = liftArg gen v
        wrapBinds binds (HL.Yield(v', gs))
    | HL.Lambda _ -> e

/// Lift a single arg: if it has control flow, bind to a temp var
and liftArg (gen: FreshGen) (e: HL.Expr) : HL.Expr * (Ident * HL.Expr) list =
    let e' = liftCF gen e
    if hasControlFlow e' then
        let tmp = gen.Fresh("_cf")
        (HL.Var tmp, [(tmp, e')])
    else
        (e', [])

/// Lift a list of args
and liftArgs (gen: FreshGen) (args: HL.Expr list) : HL.Expr list * (Ident * HL.Expr) list =
    let results = args |> List.map (liftArg gen)
    results |> List.map fst, results |> List.collect snd

/// Wrap bindings around an expression
and wrapBinds (binds: (Ident * HL.Expr) list) (e: HL.Expr) : HL.Expr =
    match binds with
    | [] -> e
    | (name, rhs) :: rest -> HL.Let([name], rhs, wrapBinds rest e)

// ============================================================================
// HL.Expr → (Core.Stmt list, Core.Expr)
// Returns accumulated side-effect stmts + the pure result expression.
// Used for expressions in value position (arguments, RHS of let, etc.)
// ============================================================================

let rec exprOf (gen: FreshGen) (e: HL.Expr) : C.Stmt list * C.Expr =
    match e with
    | HL.Lit lit -> [], litToExpr lit
    | HL.Var x when gen.KnownFunctions.Contains x -> [], C.EFuncAddr x
    | HL.Var x -> [], C.EVar(gen.Lookup x)
    | HL.Op(op, args) ->
        let ss, es = argsOf gen args
        ss, C.EPrim(op, es)
    | HL.FSharpOp(op, args) ->
        let ss, es = argsOf gen args
        ss, fsharpOpToCore op es
    | HL.JsOp(op, args) ->
        let ss, es = argsOf gen args
        ss, C.EJsPrim(op, es)
    | HL.Load(w, ptr) ->
        let ss, e = exprOf gen ptr
        ss, C.ELoad(w, e)
    | HL.JsPropGet(obj, prop) ->
        let ss, o = exprOf gen obj
        ss, C.EJsPropGet(o, prop)
    | HL.JsPropGetDyn(obj, key) ->
        let s1, o = exprOf gen obj
        let s2, k = exprOf gen key
        s1 @ s2, C.EJsPropGetDyn(o, k)
    | HL.JsArrayGet(arr, idx) ->
        let s1, a = exprOf gen arr
        let s2, i = exprOf gen idx
        s1 @ s2, C.EJsArrayGet(a, i)
    | HL.JsNewArray elems ->
        let ss, es = argsOf gen elems
        ss, C.EJsNewArray es
    | HL.JsNewObject props ->
        let pairs = props |> List.map (fun (k, v) -> let s, e = exprOf gen v in (s, (k, e)))
        let ss = pairs |> List.collect fst
        let ps = pairs |> List.map snd
        ss, C.EJsNewObject ps
    | HL.ICGet(obj, h, ic) ->
        let ss, o = exprOf gen obj
        ss, C.EICGet(o, h, ic)

    | HL.RuntimeCall(HL.Var name, args) when gen.KnownFunctions.Contains name ->
        let ss, es = argsOf gen args
        ss, C.ERuntimeCall(C.EFuncAddr name, es)
    | HL.RuntimeCall(func, args) ->
        let s1, f = exprOf gen func
        let s2, es = argsOf gen args
        s1 @ s2, C.ERuntimeCall(f, es)
    | HL.JsCall(HL.Var name, args) when gen.KnownFunctions.Contains name ->
        let ss, es = argsOf gen args
        ss, C.EJsCall(C.EFuncAddr name, es)
    | HL.JsCall(func, args) ->
        let s1, f = exprOf gen func
        let s2, es = argsOf gen args
        s1 @ s2, C.EJsClosureCall(f, es)
    | HL.FSharpCall(HL.Var name, args) when gen.KnownFunctions.Contains name ->
        let ss, es = argsOf gen args
        ss, C.EFSharpClosureCall(C.EFuncAddr name, es)
    | HL.FSharpCall(func, args) ->
        let s1, f = exprOf gen func
        let s2, es = argsOf gen args
        s1 @ s2, C.EFSharpClosureCall(f, es)
    | HL.WasmCall(HL.Var name, args) when gen.KnownFunctions.Contains name ->
        let ss, es = argsOf gen args
        ss, C.ECall(C.EFuncAddr name, es)
    | HL.WasmCall(func, args) ->
        let s1, f = exprOf gen func
        let s2, es = argsOf gen args
        s1 @ s2, C.ECall(f, es)
    | HL.SemanticBuiltin(builtin, args) ->
        let ss, es = argsOf gen args
        ss, C.ESemanticBuiltin(builtin, es)
    | HL.FSharpFieldGet(op, receiver, slot) ->
        let ss, es = argsOf gen [receiver; slot]
        ss, C.ESemanticBuiltin(HL.semanticBuiltinRef FSharpSemantics (HL.fsharpFieldGetBuiltinName op), es)
    | HL.FSharpFieldSet(op, receiver, slot, value) ->
        let ss, es = argsOf gen [receiver; slot; value]
        ss, C.ESemanticBuiltin(HL.semanticBuiltinRef FSharpSemantics (HL.fsharpFieldSetBuiltinName op), es)
    | HL.Intrinsic(intr, args) ->
        let ss, es = argsOf gen args
        ss, C.EIntrinsic(intr, es)

    // Bindings in value position
    | HL.Let(names, rhs, body) when not (hasControlFlow rhs) && not (hasControlFlow body) ->
        let name = List.head names
        let s1, rhsE = exprOf gen rhs
        gen.PushScope()
        let name' = gen.DeclareVar(name)
        let s2, bodyE = exprOf gen body
        gen.PopScope()
        s1 @ [C.SLet(name', rhsE)] @ s2, bodyE

    | HL.Set(name, value) when not (hasControlFlow value) ->
        let ss, valE = exprOf gen value
        if gen.IsDeclared(name) then
            let name' = gen.Lookup name
            ss @ [C.SSet(name', valE)], C.EVar name'
        else
            let name' = gen.DeclareVar(name)
            ss @ [C.SLet(name', valE)], C.EVar name'

    | HL.Seq(e1, e2) when not (hasControlFlow e1) ->
        let s1 = stmtsOf gen e1
        let s2, resultE = exprOf gen e2
        s1 @ s2, resultE

    // Side-effect expressions that produce a value
    | HL.Store(w, ptr, value) ->
        let s1, p = exprOf gen ptr
        let s2, v = exprOf gen value
        s1 @ s2 @ [C.SStore(w, p, v)], C.ELit 0L

    | HL.JsPropSet(obj, prop, value) ->
        let s1, o = exprOf gen obj
        let s2, v = exprOf gen value
        let tmp = gen.Fresh("_v")
        s1 @ s2 @ [C.SLet(tmp, v); C.SJsPropSet(o, prop, C.EVar tmp)], C.EVar tmp

    | HL.JsPropSetDyn(obj, key, value) ->
        let s1, o = exprOf gen obj
        let s2, k = exprOf gen key
        let s3, v = exprOf gen value
        let tmp = gen.Fresh("_v")
        s1 @ s2 @ s3 @ [C.SLet(tmp, v); C.SJsPropSetDyn(o, k, C.EVar tmp)], C.EVar tmp

    | HL.JsArraySet(arr, idx, value) ->
        let s1, a = exprOf gen arr
        let s2, i = exprOf gen idx
        let s3, v = exprOf gen value
        let tmp = gen.Fresh("_v")
        s1 @ s2 @ s3 @ [C.SLet(tmp, v); C.SJsArraySet(a, i, C.EVar tmp)], C.EVar tmp

    // Control flow in value position: compile as term with result variable.
    // This arises when control-flow HL expressions are nested in non-tail positions.
    | HL.Let _ | HL.Set _ | HL.Seq _
    | HL.IfJsBool _ | HL.IfFSharpBool _ | HL.IfRawBool _ | HL.IfJsTruthy _ | HL.Block _ | HL.Loop _ | HL.Break _ | HL.Continue _
    | HL.Return _ | HL.LetRec _ | HL.Throw _ | HL.Try _ | HL.Rethrow _
    | HL.Await _ | HL.Yield _ ->
        failwithf "Control flow in value position: %A (should be handled by convertTerm)" (e.GetType().Name)

    | HL.Lambda _ -> failwith "Lambda should be closure-converted before HLToCore"

and argsOf (gen: FreshGen) (args: HL.Expr list) : C.Stmt list * C.Expr list =
    let pairs = args |> List.map (exprOf gen)
    pairs |> List.collect fst, pairs |> List.map snd

/// Convert an HL expression to just statements (discarding result value).
/// PRECONDITION: e should not contain top-level control flow.
/// Control-flow Seq/Let cases are handled by convertTerm before calling stmtsOf.
and stmtsOf (gen: FreshGen) (e: HL.Expr) : C.Stmt list =
    match e with
    | HL.Seq(e1, e2) when not (hasControlFlow e1) && not (hasControlFlow e2) ->
        stmtsOf gen e1 @ stmtsOf gen e2
    | HL.Let(names, rhs, body) when not (hasControlFlow rhs) && not (hasControlFlow body) ->
        let name = List.head names
        let ss, rhsE = exprOf gen rhs
        gen.PushScope()
        let name' = gen.DeclareVar(name)
        let bodyStmts = stmtsOf gen body
        gen.PopScope()
        ss @ [C.SLet(name', rhsE)] @ bodyStmts
    | HL.Set(name, value) when not (hasControlFlow value) ->
        let ss, valE = exprOf gen value
        if gen.IsDeclared(name) then
            ss @ [C.SSet(gen.Lookup name, valE)]
        else
            let name' = gen.DeclareVar(name)
            ss @ [C.SLet(name', valE)]
    | HL.Store(w, ptr, value) ->
        let s1, p = exprOf gen ptr
        let s2, v = exprOf gen value
        s1 @ s2 @ [C.SStore(w, p, v)]
    | HL.JsPropSet(obj, prop, value) ->
        let s1, o = exprOf gen obj
        let s2, v = exprOf gen value
        s1 @ s2 @ [C.SJsPropSet(o, prop, v)]
    | HL.JsPropSetDyn(obj, key, value) ->
        let s1, o = exprOf gen obj
        let s2, k = exprOf gen key
        let s3, v = exprOf gen value
        s1 @ s2 @ s3 @ [C.SJsPropSetDyn(o, k, v)]
    | HL.JsArraySet(arr, idx, value) ->
        let s1, a = exprOf gen arr
        let s2, i = exprOf gen idx
        let s3, v = exprOf gen value
        s1 @ s2 @ s3 @ [C.SJsArraySet(a, i, v)]
    | _ when not (hasControlFlow e) ->
        let ss, expr = exprOf gen e
        match expr with
        | C.ELit _ | C.EBool _ | C.ENull | C.EUndefined | C.EVar _
        | C.EString _ | C.EFloat _ -> ss
        | _ -> ss @ [C.SDo expr]
    | _ ->
        failwithf "stmtsOf: unexpected control flow in %A (should be handled by convertTerm)" (e.GetType().Name)

// ============================================================================
// HL.Expr → Core.Term (tail / control position)
// ============================================================================

and convertTerm (gen: FreshGen) (e: HL.Expr) : C.Term =
    match e with
    // Values in tail position → THalt
    | HL.Lit _ | HL.Var _
    | HL.Op _ | HL.FSharpOp _ | HL.JsOp _ | HL.Load _ | HL.JsPropGet _ | HL.JsPropGetDyn _
    | HL.JsArrayGet _ | HL.JsNewArray _ | HL.JsNewObject _ | HL.ICGet _
    | HL.RuntimeCall _ | HL.JsCall _ | HL.FSharpCall _ | HL.WasmCall _
    | HL.SemanticBuiltin _ | HL.FSharpFieldGet _ | HL.FSharpFieldSet _ | HL.Intrinsic _ ->
        let ss, expr = exprOf gen e
        wrapStmts ss (C.THalt expr)

    | HL.Let(names, rhs, body) ->
        let name = List.head names
        if hasControlFlow rhs then
            // RHS has control flow — use result var + TSeqTerm to avoid duplication
            let rhsTerm = convertTerm gen rhs
            gen.PushScope()
            let name' = gen.DeclareVar(name)
            // replaceHalt with a SMALL continuation (just set the var) — no duplication risk
            let setTerm = replaceHalt (fun rhsVal ->
                wrapStmts [C.SSet(name', rhsVal)] (C.THalt C.EUndefined)) rhsTerm
            let bodyTerm = convertTerm gen body
            gen.PopScope()
            wrapStmts [C.SLet(name', C.EUndefined)]
                (C.TSeqTerm(setTerm, bodyTerm))
        else
            let ss, rhsE = exprOf gen rhs
            gen.PushScope()
            let name' = gen.DeclareVar(name)
            let bodyTerm = convertTerm gen body
            gen.PopScope()
            wrapStmts (ss @ [C.SLet(name', rhsE)]) bodyTerm

    | HL.Set(name, value) ->
        let isDeclared = gen.IsDeclared(name)
        if hasControlFlow value then
            let valTerm = convertTerm gen value
            let name' =
                if isDeclared then gen.Lookup name
                else gen.DeclareVar(name)
            let setTerm = replaceHalt (fun v ->
                if isDeclared then
                    wrapStmts [C.SSet(name', v)] (C.THalt C.EUndefined)
                else
                    wrapStmts [C.SLet(name', v)] (C.THalt C.EUndefined)) valTerm
            if isDeclared then
                C.TSeqTerm(setTerm, C.THalt(C.EVar name'))
            else
                C.TSeqTerm(setTerm, C.THalt(C.EVar name'))
        else
            let ss, valE = exprOf gen value
            if isDeclared then
                let name' = gen.Lookup name
                wrapStmts (ss @ [C.SSet(name', valE)]) (C.THalt(C.EVar name'))
            else
                let name' = gen.DeclareVar(name)
                wrapStmts (ss @ [C.SLet(name', valE)]) (C.THalt(C.EVar name'))

    | HL.Seq(_, _) ->
        // Flatten non-control-flow prefix iteratively to avoid stack overflow
        let stmts = ResizeArray<C.Stmt>()
        let mutable cur = e
        let mutable keepFlattening = true
        while keepFlattening do
            match cur with
            | HL.Seq(e1, e2) when not (hasControlFlow e1) ->
                stmts.AddRange(stmtsOf gen e1)
                cur <- e2
            | _ ->
                keepFlattening <- false
        // cur is either a control-flow Seq or a terminal — recurse (bounded depth)
        let result =
            match cur with
            | HL.Seq(e1, e2) when hasControlFlow e1 ->
                if hasSuspension e1 then
                    let t1 = convertTerm gen e1
                    appendSequencedTail t1 (convertTerm gen e2)
                else
                    let t1 = convertTerm gen e1
                    let t1' = replaceHalt (fun e ->
                        match e with
                        | C.ELit _ | C.EVar _ | C.EUndefined -> C.THalt C.EUndefined
                        | _ -> wrapStmts [C.SDo e] (C.THalt C.EUndefined)) t1
                    C.TSeqTerm(t1', convertTerm gen e2)
            | HL.Seq(e1, e2) ->
                C.TSeqTerm(convertTerm gen e1, convertTerm gen e2)
            | _ ->
                convertTerm gen cur
        wrapStmts (List.ofSeq stmts) result

    | HL.IfJsBool(cond, thn, els) ->
        let ss, condE = exprOf gen cond
        wrapStmts ss (C.TIfJsBool(condE, convertTerm gen thn, convertTerm gen els))

    | HL.IfFSharpBool(cond, thn, els) ->
        let ss, condE = exprOf gen cond
        wrapStmts ss (C.TIfRawBool(condE, convertTerm gen thn, convertTerm gen els))

    | HL.IfRawBool(cond, thn, els) ->
        let ss, condE = exprOf gen cond
        wrapStmts ss (C.TIfRawBool(condE, convertTerm gen thn, convertTerm gen els))

    | HL.IfJsTruthy(cond, thn, els) ->
        let ss, condE = exprOf gen (jsTruthyAsBoolValue cond)
        wrapStmts ss (C.TIfJsBool(condE, convertTerm gen thn, convertTerm gen els))

    | HL.Block(body) -> C.TBlock(convertTerm gen body)

    | HL.Loop(body) ->
        // HL.Loop: body repeats on fall-through; Break(0) exits.
        // Core TLoop serves as the break/continue target.
        // We convert the body with convertTermLoop which replaces
        // fall-through (THalt) with TContinue(0) to loop back.
        C.TLoop(convertTermLoop gen body)

    | HL.Break(depth, values) ->
        let ss, es = argsOf gen values
        wrapStmts ss (C.TBreak(depth, es))

    | HL.Continue(depth) -> C.TContinue(depth, [])

    | HL.Return(values) ->
        let ss, es = argsOf gen values
        wrapStmts ss (C.TReturn es)

    | HL.LetRec(bindings, body) ->
        gen.PushScope()
        for (name, _, _, _) in bindings do
            gen.AddKnownFunction(name)
        let funs = bindings |> List.map (fun (name, parms, rest, fbody) ->
            gen.PushScope()
            let parms' = parms |> List.map gen.DeclareVar
            let rest' =
                match rest with
                | Some r -> Some(gen.DeclareVar r)
                | None -> None
            let body' = convertTerm gen fbody
            gen.PopScope()
            { C.FunDef.Name = name
              C.FunDef.Params = parms'
              C.FunDef.Rest = rest'
              C.FunDef.Body = body' })
        let body' = convertTerm gen body
        gen.PopScope()
        C.TLetRec(funs, body')

    | HL.Throw(tag, payload) ->
        let ss, es = argsOf gen payload
        wrapStmts ss (C.TThrow(tag, es))

    | HL.Try(body, catches, catchAll) ->
        convertTry gen body catches catchAll

    | HL.Rethrow(depth) -> C.TThrow(-1, [C.ELit(int64 depth)])

    | HL.Store(w, ptr, value) ->
        let s1, p = exprOf gen ptr
        let s2, v = exprOf gen value
        wrapStmts (s1 @ s2 @ [C.SStore(w, p, v)]) (C.THalt(C.ELit 0L))

    | HL.JsPropSet(obj, prop, value) ->
        let s1, o = exprOf gen obj
        let s2, v = exprOf gen value
        wrapStmts (s1 @ s2 @ [C.SJsPropSet(o, prop, v)]) (C.THalt v)

    | HL.JsPropSetDyn(obj, key, value) ->
        let s1, o = exprOf gen obj
        let s2, k = exprOf gen key
        let s3, v = exprOf gen value
        wrapStmts (s1 @ s2 @ s3 @ [C.SJsPropSetDyn(o, k, v)]) (C.THalt v)

    | HL.JsArraySet(arr, idx, value) ->
        let s1, a = exprOf gen arr
        let s2, i = exprOf gen idx
        let s3, v = exprOf gen value
        wrapStmts (s1 @ s2 @ s3 @ [C.SJsArraySet(a, i, v)]) (C.THalt v)

    | HL.Await(promise, site) ->
        let ss, promE = exprOf gen promise
        let tmp = gen.Fresh("awaited")
        // The suspension site travels with the node: its JsIR SiteId is carried
        // through untouched, only the asyncPromise binding is renamed.
        let site' = { site with AsyncPromise = gen.Lookup site.AsyncPromise }
        wrapStmts ss (C.TAwait(promE, site', tmp, C.THalt(C.EVar tmp)))

    | HL.Yield(value, genState) ->
        let ss, valE = exprOf gen value
        let tmp = gen.Fresh("yielded")
        wrapStmts ss (C.TYield(valE, gen.Lookup genState, tmp, C.THalt(C.EVar tmp)))

    | HL.Lambda _ -> failwith "Lambda should be closure-converted before HLToCore"

/// Convert a loop body: like convertTerm but replaces fall-through (THalt)
/// with TContinue(0) to loop back.
and convertTermLoop (gen: FreshGen) (e: HL.Expr) : C.Term =
    match e with
    // Expressions that would normally fall through → TContinue(0) instead
    | HL.Lit _ | HL.Var _
    | HL.Op _ | HL.FSharpOp _ | HL.JsOp _ | HL.Load _ | HL.JsPropGet _ | HL.JsPropGetDyn _
    | HL.JsArrayGet _ | HL.JsNewArray _ | HL.JsNewObject _ | HL.ICGet _
    | HL.RuntimeCall _ | HL.JsCall _ | HL.FSharpCall _ | HL.WasmCall _
    | HL.SemanticBuiltin _ | HL.FSharpFieldGet _ | HL.FSharpFieldSet _ | HL.Intrinsic _ ->
        let ss, _ = exprOf gen e
        wrapStmts ss (C.TContinue(0, []))

    | HL.Let(names, rhs, body) ->
        let name = List.head names
        if hasControlFlow rhs then
            let rhsTerm = convertTerm gen rhs
            gen.PushScope()
            let name' = gen.DeclareVar(name)
            let setTerm = replaceHalt (fun rhsVal ->
                wrapStmts [C.SSet(name', rhsVal)] (C.THalt C.EUndefined)) rhsTerm
            let bodyTerm = convertTermLoop gen body
            gen.PopScope()
            wrapStmts [C.SLet(name', C.EUndefined)]
                (C.TSeqTerm(setTerm, bodyTerm))
        else
            let ss, rhsE = exprOf gen rhs
            gen.PushScope()
            let name' = gen.DeclareVar(name)
            let bodyTerm = convertTermLoop gen body
            gen.PopScope()
            wrapStmts (ss @ [C.SLet(name', rhsE)]) bodyTerm

    | HL.Set(name, value) ->
        let isDeclared = gen.IsDeclared(name)
        if hasControlFlow value then
            let valTerm = convertTerm gen value
            let name' =
                if isDeclared then gen.Lookup name
                else gen.DeclareVar(name)
            let setTerm = replaceHalt (fun v ->
                if isDeclared then
                    wrapStmts [C.SSet(name', v)] (C.THalt C.EUndefined)
                else
                    wrapStmts [C.SLet(name', v)] (C.THalt C.EUndefined)) valTerm
            C.TSeqTerm(setTerm, C.TContinue(0, []))
        else
            let ss, valE = exprOf gen value
            if isDeclared then
                wrapStmts (ss @ [C.SSet(gen.Lookup name, valE)]) (C.TContinue(0, []))
            else
                let name' = gen.DeclareVar(name)
                wrapStmts (ss @ [C.SLet(name', valE)]) (C.TContinue(0, []))

    | HL.Seq(_, _) ->
        // Flatten non-control-flow prefix iteratively to avoid stack overflow
        let stmts = ResizeArray<C.Stmt>()
        let mutable cur = e
        let mutable keepFlattening = true
        while keepFlattening do
            match cur with
            | HL.Seq(e1, e2) when not (hasControlFlow e1) ->
                stmts.AddRange(stmtsOf gen e1)
                cur <- e2
            | _ ->
                keepFlattening <- false
        let result =
            match cur with
            | HL.Seq(e1, e2) when hasControlFlow e1 ->
                if hasSuspension e1 then
                    let t1 = convertTerm gen e1
                    appendSequencedTail t1 (convertTermLoop gen e2)
                else
                    let t1 = convertTerm gen e1
                    let t1' = replaceHalt (fun e ->
                        match e with
                        | C.ELit _ | C.EVar _ | C.EUndefined -> C.THalt C.EUndefined
                        | _ -> wrapStmts [C.SDo e] (C.THalt C.EUndefined)) t1
                    C.TSeqTerm(t1', convertTermLoop gen e2)
            | HL.Seq(e1, e2) ->
                C.TSeqTerm(convertTerm gen e1, convertTermLoop gen e2)
            | _ ->
                convertTermLoop gen cur
        wrapStmts (List.ofSeq stmts) result

    | HL.IfJsBool(cond, thn, els) ->
        let ss, condE = exprOf gen cond
        wrapStmts ss (C.TIfJsBool(condE, convertTermLoop gen thn, convertTermLoop gen els))

    | HL.IfFSharpBool(cond, thn, els) ->
        let ss, condE = exprOf gen cond
        wrapStmts ss (C.TIfRawBool(condE, convertTermLoop gen thn, convertTermLoop gen els))

    | HL.IfRawBool(cond, thn, els) ->
        let ss, condE = exprOf gen cond
        wrapStmts ss (C.TIfRawBool(condE, convertTermLoop gen thn, convertTermLoop gen els))

    | HL.IfJsTruthy(cond, thn, els) ->
        let ss, condE = exprOf gen (jsTruthyAsBoolValue cond)
        wrapStmts ss (C.TIfJsBool(condE, convertTermLoop gen thn, convertTermLoop gen els))

    | HL.Store(w, ptr, value) ->
        let s1, p = exprOf gen ptr
        let s2, v = exprOf gen value
        wrapStmts (s1 @ s2 @ [C.SStore(w, p, v)]) (C.TContinue(0, []))

    | HL.JsPropSet(obj, prop, value) ->
        let s1, o = exprOf gen obj
        let s2, v = exprOf gen value
        wrapStmts (s1 @ s2 @ [C.SJsPropSet(o, prop, v)]) (C.TContinue(0, []))

    | HL.JsPropSetDyn(obj, key, value) ->
        let s1, o = exprOf gen obj
        let s2, k = exprOf gen key
        let s3, v = exprOf gen value
        wrapStmts (s1 @ s2 @ s3 @ [C.SJsPropSetDyn(o, k, v)]) (C.TContinue(0, []))

    | HL.JsArraySet(arr, idx, value) ->
        let s1, a = exprOf gen arr
        let s2, i = exprOf gen idx
        let s3, v = exprOf gen value
        wrapStmts (s1 @ s2 @ s3 @ [C.SJsArraySet(a, i, v)]) (C.TContinue(0, []))

    // Control flow: these don't fall through, so delegate to convertTerm
    | HL.IfFSharpBool _ | HL.IfRawBool _ | HL.IfJsTruthy _
    | HL.Block _ | HL.Loop _ | HL.Break _ | HL.Continue _ | HL.Return _
    | HL.LetRec _ | HL.Throw _ | HL.Try _ | HL.Rethrow _
    | HL.Await _ | HL.Yield _ | HL.Lambda _ ->
        convertTerm gen e

/// Convert HL Try/Catch to Core TTry
and convertTry (gen: FreshGen) (body: HL.Expr)
               (catches: (int * Ident list * HL.Expr) list)
               (catchAll: HL.Expr option) : C.Term =
    let exnVar = gen.Fresh("_exn")
    let bodyTerm = convertTerm gen body
    let catches' =
        catches
        |> List.map (fun (tag, binds, handler) ->
            gen.PushScope()
            let binds' = binds |> List.map gen.DeclareVar
            let handler' = convertTerm gen handler
            gen.PopScope()
            (tag, binds', handler'))
    let catchAll' = catchAll |> Option.map (convertTerm gen)
    // Collect all catch binding variable names — we pre-define them before the try
    // so they dominate all paths (including post-letrec-call continuations in finally lowering)
    let allBindVars = catches' |> List.collect (fun (_, binds, _) -> binds)
    for bind in allBindVars do
        if Ident.isSource bind then
            Js.IR.FrameState.set bind (Js.IR.FrameState.FrameLocal(Ident.name bind))
    let handlerTerm =
        match catches', catchAll' with
        | [(_, binds, handler)], None ->
            let assignStmts = binds |> List.map (fun name -> C.SSet(name, C.EVar exnVar))
            wrapStmts assignStmts handler
        | [], Some handler ->
            handler
        | _ ->
            let tagVar = gen.Fresh("exn_tag")
            let tagStmt = C.SLet(tagVar, C.ESemanticBuiltin(HL.semanticBuiltinRef RuntimeSemantics "get_exn_tag", []))
            wrapStmts [tagStmt] (convertCatchChain gen catches' catchAll' tagVar)
    let tryTerm = C.TTry(bodyTerm, exnVar, handlerTerm)
    // Pre-define catch binding variables so they dominate the entire try scope
    let preDefs = allBindVars |> List.map (fun name -> C.SLet(name, C.EUndefined))
    wrapStmts preDefs tryTerm

and convertCatchChain (gen: FreshGen) (catches: (int * Ident list * C.Term) list)
                      (catchAll: C.Term option) (tagVar: Ident) : C.Term =
    match catches with
    | [] ->
        match catchAll with
        | Some handler -> handler
        | None -> C.TThrow(-1, [C.EVar tagVar])
    | (tag, binds, handler) :: rest ->
        let cmpExpr = C.EPrim(ICmp(W64, Eq), [C.EVar tagVar; C.ELit(int64 tag)])
        let bindStmts = binds |> List.mapi (fun i name ->
            C.SSet(name, C.ESemanticBuiltin(HL.semanticBuiltinRef RuntimeSemantics "get_exn_payload", [C.ELit(int64 i)])))
        let matchTerm = wrapStmts bindStmts handler
        let nextTerm = convertCatchChain gen rest catchAll tagVar
        C.TIfRawBool(cmpExpr, matchTerm, nextTerm)

// ============================================================================
// Entry points
// ============================================================================

let private convertDirect (m: HL.Module) : C.Module =
    let main = HL.requireCoreBoundarySemantics "HLToCore" m.Main
    let gen = FreshGen()
    let mainTerm = convertTerm gen (liftCF gen main)
    { C.Module.Main = mainTerm }

let convert (m: HL.Module) : C.Module =
    let mutable result = Unchecked.defaultof<C.Module>
    let mutable error: exn option = None
    let worker =
        Thread(ThreadStart(fun () ->
            try
                result <- convertDirect m
            with ex ->
                error <- Some ex
        ), 1024 * 1024 * 1024)
    worker.Start()
    worker.Join()
    match error with
    | Some ex -> raise ex
    | None -> result
