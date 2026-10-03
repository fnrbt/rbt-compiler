/// F#-front-end hook for ClosureConvert: raw-f64 variables.
///
/// The typed F# front-end keeps floats as RAW f64 bits in locals. ClosureConvert
/// boxes have a 32-bit value slot, so a raw f64 must be tagged on the way in and
/// untagged on the way out. This file holds the analysis that decides which
/// variables are raw f64 and the F# builtins used to tag/untag; it is installed
/// through the F# language pack (FSharpPack.fs). The JS engine does not run it.
module Js.FSharpBackend.ClosureBoxes

open Js.IR
open Js.IR.Types
open Js.IR.Ident

module C = Js.IR.Core

// ============================================================================
// Raw-f64 variable analysis
//
// The typed F# front-end keeps `let mutable` floats as RAW f64 bits (64-bit) in
// locals; a value only gets tagged (fsharp_float_box_raw) when it crosses into a
// 32-bit heap slot (list/tuple element, closure capture). A ClosureConvert box is
// ALSO a 32-bit heap slot, but it is inserted here, AFTER the front-end, so a raw
// f64 stored into it via SStoreBox is truncated by the W32 box value slot (and the
// truncated low-32 bits would be traced as a heap pointer by the GC). We therefore
// tag on store/init and untag on load for boxes whose variable holds a raw f64.
//
// Soundness: a variable is classified raw-f64 only if it participates in a raw-f64
// operation (an f64-typed intrinsic argument/result, the fsharp_float_box_raw /
// fsharp_float_unbox_raw builtins) directly or through a pure copy (`let a = b`).
// In typed F# a variable has a single type, so a copy never crosses int/ptr↔f64,
// and JS never emits f64 intrinsics on named values — so JS/ptr boxes are never
// classified.
// ============================================================================

/// Intrinsics whose result is raw f64 bits.
let private intrinsicResultIsF64 (i: Intrinsic) : bool =
    match i with
    | FloatSqrt | FloatSin | FloatCos | FloatTan | FloatLog | FloatLog2 | FloatLog10 | FloatExp
    | FloatCbrt | FloatPow | FloatAtan2 | FloatHypot | FloatAsin | FloatAcos | FloatAtan
    | FloatSinh | FloatCosh | FloatTanh | FloatLog1p | FloatExpm1 | FloatAsinh | FloatAcosh | FloatAtanh
    | FloatAdd | FloatSub | FloatMul | FloatDiv
    | FloatCeil | FloatFloor | FloatTrunc | FloatNearest | FloatMin | FloatMax
    | FloatFromInt | Float32ToFloat64 -> true
    | _ -> false

/// Intrinsics whose arguments are raw f64 bits.
let private intrinsicArgsAreF64 (i: Intrinsic) : bool =
    match i with
    | FloatSqrt | FloatSin | FloatCos | FloatTan | FloatLog | FloatLog2 | FloatLog10 | FloatExp
    | FloatCbrt | FloatPow | FloatAtan2 | FloatHypot | FloatAsin | FloatAcos | FloatAtan
    | FloatSinh | FloatCosh | FloatTanh | FloatLog1p | FloatExpm1 | FloatAsinh | FloatAcosh | FloatAtanh
    | FloatAdd | FloatSub | FloatMul | FloatDiv
    | FloatCeil | FloatFloor | FloatTrunc | FloatNearest | FloatMin | FloatMax
    | FloatCmp | FloatToInt | Float64ToFloat32 -> true
    | _ -> false

let private rawFloatArgBuiltin (name: string) : bool =
    match name with
    | "fsharp_float_box_raw" | "fsharp_float_compare_raw" | "fsharp_float_arith"
    | "fsharp_float_to_string" | "fsharp_float_to_int_raw" -> true
    | _ -> false

let private rawFloatResultBuiltin (name: string) : bool =
    match name with
    | "fsharp_float_unbox_raw" | "fsharp_float_from_value_raw" | "fsharp_float_arith"
    | "fsharp_float_parse_ok_raw" -> true
    | _ -> false

/// Collect raw-f64 seed variables and pure-copy edges from an expression.
let rec private collectRawFloatExpr (seeds: System.Collections.Generic.HashSet<C.Var>) (e: C.Expr) : unit =
    let seedArgVars args = args |> List.iter (function C.EVar v -> seeds.Add v |> ignore | _ -> ())
    match e with
    | C.EIntrinsic(i, args) ->
        if intrinsicArgsAreF64 i then seedArgVars args
        args |> List.iter (collectRawFloatExpr seeds)
    | C.ESemanticBuiltin(builtin, args) ->
        if rawFloatArgBuiltin builtin.Name then seedArgVars args
        args |> List.iter (collectRawFloatExpr seeds)
    | C.EVar _ | C.ELit _ | C.EFloat _ | C.EString _ | C.EBool _ | C.ENull | C.EUndefined
    | C.EFuncAddr _ | C.EEnvGet _ -> ()
    | C.EPrim(_, args) | C.EJsPrim(_, args) | C.EJsNewArray args | C.EBuiltin(_, args) ->
        args |> List.iter (collectRawFloatExpr seeds)
    | C.ELoad(_, p) | C.EAllocBox p | C.ELoadBox p -> collectRawFloatExpr seeds p
    | C.EJsPropGet(o, _) | C.EICGet(o, _, _) -> collectRawFloatExpr seeds o
    | C.EJsPropGetDyn(o, k) | C.EJsArrayGet(o, k) -> collectRawFloatExpr seeds o; collectRawFloatExpr seeds k
    | C.EJsNewObject props -> props |> List.iter (snd >> collectRawFloatExpr seeds)
    | C.ECall(f, args) | C.ERuntimeCall(f, args) | C.EJsCall(f, args)
    | C.EJsClosureCall(f, args) | C.EInternalClosureCall(f, args) | C.EFSharpClosureCall(f, args) ->
        collectRawFloatExpr seeds f; args |> List.iter (collectRawFloatExpr seeds)
    | C.EMakeClosure(_, caps) -> caps |> List.iter (collectRawFloatExpr seeds)

/// Is `e` a raw-f64-producing expression (used for assignment seeding)?
let private exprProducesRawF64 (e: C.Expr) : bool =
    match e with
    | C.EIntrinsic(i, _) -> intrinsicResultIsF64 i
    | C.ESemanticBuiltin(builtin, _) -> rawFloatResultBuiltin builtin.Name
    | _ -> false

/// Analyse a term collecting raw-f64 seeds (into `seeds`) and pure-copy edges
/// (into `edges` as (dst, src)).
let rec private collectRawFloatTerm
        (seeds: System.Collections.Generic.HashSet<C.Var>)
        (edges: ResizeArray<C.Var * C.Var>)
        (t: C.Term) : unit =
    let doStmt (s: C.Stmt) =
        match s with
        | C.SLet(v, e) | C.SSet(v, e) ->
            (match e with C.EVar b -> edges.Add(v, b) | _ -> ())
            if exprProducesRawF64 e then seeds.Add v |> ignore
            collectRawFloatExpr seeds e
        | C.SDo e -> collectRawFloatExpr seeds e
        | C.SStore(_, p, v) -> collectRawFloatExpr seeds p; collectRawFloatExpr seeds v
        | C.SJsPropSet(o, _, v) -> collectRawFloatExpr seeds o; collectRawFloatExpr seeds v
        | C.SJsPropSetDyn(o, k, v) -> collectRawFloatExpr seeds o; collectRawFloatExpr seeds k; collectRawFloatExpr seeds v
        | C.SJsArraySet(a, i, v) -> collectRawFloatExpr seeds a; collectRawFloatExpr seeds i; collectRawFloatExpr seeds v
        | C.SStoreBox(b, v) -> collectRawFloatExpr seeds b; collectRawFloatExpr seeds v
    let work = System.Collections.Generic.Stack<C.Term>()
    work.Push t
    while work.Count > 0 do
        match work.Pop() with
        | C.THalt e -> collectRawFloatExpr seeds e
        | C.TSeq(stmts, term) -> stmts |> List.iter doStmt; work.Push term
        | C.TSeqTerm(t1, t2) -> work.Push t2; work.Push t1
        | C.TIfJsBool(c, thn, els) | C.TIfRawBool(c, thn, els) ->
            collectRawFloatExpr seeds c; work.Push els; work.Push thn
        | C.TBlock b | C.TLoop b -> work.Push b
        | C.TBreak(_, vs) | C.TContinue(_, vs) | C.TReturn vs | C.TThrow(_, vs) ->
            vs |> List.iter (collectRawFloatExpr seeds)
        | C.TLetRec(funs, body) ->
            for f in funs do work.Push f.Body
            work.Push body
        | C.TTry(body, _, handler) -> work.Push handler; work.Push body
        | C.TAwait(e, _, _, k) | C.TYield(e, _, _, k) -> collectRawFloatExpr seeds e; work.Push k

/// Compute the set of variables that hold raw f64 bits, closing seeds over pure copies.
let private analyzeRawFloatVars (t: C.Term) : Set<C.Var> =
    let seeds = System.Collections.Generic.HashSet<C.Var>()
    let edges = ResizeArray<C.Var * C.Var>()
    collectRawFloatTerm seeds edges t
    if seeds.Count = 0 then Set.empty
    else
        // Undirected adjacency over pure-copy edges.
        let adj = System.Collections.Generic.Dictionary<C.Var, ResizeArray<C.Var>>()
        let addAdj a b =
            match adj.TryGetValue a with
            | true, xs -> xs.Add b
            | false, _ -> let xs = ResizeArray<C.Var>() in xs.Add b; adj.[a] <- xs
        for (a, b) in edges do addAdj a b; addAdj b a
        let result = System.Collections.Generic.HashSet<C.Var>()
        let work = System.Collections.Generic.Stack<C.Var>()
        for s in seeds do
            if result.Add s then work.Push s
        while work.Count > 0 do
            let v = work.Pop()
            match adj.TryGetValue v with
            | true, neighbours -> for n in neighbours do if result.Add n then work.Push n
            | false, _ -> ()
        Set.ofSeq result

let private fsharpFloatBoxRawExpr (e: C.Expr) : C.Expr =
    C.ESemanticBuiltin(HighLang.semanticBuiltinRef Js.IR.SemanticDomains.FSharpSemantics "fsharp_float_box_raw", [e])
let private fsharpFloatUnboxRawExpr (e: C.Expr) : C.Expr =
    C.ESemanticBuiltin(HighLang.semanticBuiltinRef Js.IR.SemanticDomains.FSharpSemantics "fsharp_float_unbox_raw", [e])

let rawFloatBoxHook : ClosureConvert.RawBoxValueHook =
    { Analyze = analyzeRawFloatVars
      Tag = fsharpFloatBoxRawExpr
      Untag = fsharpFloatUnboxRawExpr
      TryUntagged =
        function
        | C.ESemanticBuiltin(builtin, [inner]) when builtin.Name = "fsharp_float_box_raw" -> Some inner
        | _ -> None }
