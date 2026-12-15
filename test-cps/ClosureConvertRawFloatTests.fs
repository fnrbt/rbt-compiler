/// Regression tests for the ClosureConvert raw-f64 boxing miscompile.
///
/// The typed F# front-end keeps `let mutable` floats as RAW f64 bits (64-bit). When
/// ClosureConvert boxes such a variable (captured + mutated by an escaping/promoted
/// closure), the box value slot is only 32-bit, so a raw f64 stored straight into it
/// used to be TRUNCATED (its high 32 bits — which hold the value for round doubles —
/// were dropped, reading back 0.0), and the truncated low bits were a GC-root hazard.
///
/// The fix tags raw-f64 box values (fsharp_float_box_raw) on store/init and untags
/// (fsharp_float_unbox_raw) on load, so the box holds a normal tagged number. These
/// tests assert that transformation happens for a float box and does NOT happen for a
/// co-captured pointer (list-like) box.
module TestCps.ClosureConvertRawFloatTests

open Js.IR
open Js.IR.Types
open Js.IR.Ident

module C = Js.IR.Core
module CC = Js.IR.ClosureConvert

let private expect label condition =
    if condition then
        printfn "  PASS: %s" label
        0
    else
        printfn "  FAIL: %s" label
        1

/// raw f64 bits for `float n`, expressed as an intrinsic the classifier recognises.
let private rawFloat (n: int64) : C.Expr = C.EIntrinsic(FloatFromInt, [C.ELit n])

let private isFloatBoxRaw (e: C.Expr) =
    match e with
    | C.ESemanticBuiltin(b, _) -> b.Name = "fsharp_float_box_raw"
    | _ -> false

let private isFloatUnboxOfLoad (e: C.Expr) =
    match e with
    | C.ESemanticBuiltin(b, [C.ELoadBox _]) -> b.Name = "fsharp_float_unbox_raw"
    | _ -> false

// Collect all exprs and store-box (ptr, value) pairs in a converted term.
let rec private walkExpr (exprs: ResizeArray<C.Expr>) (e: C.Expr) =
    exprs.Add e
    match e with
    | C.EPrim(_, a) | C.EJsPrim(_, a) | C.EJsNewArray a | C.EBuiltin(_, a)
    | C.ESemanticBuiltin(_, a) | C.EIntrinsic(_, a) | C.EMakeClosure(_, a) ->
        a |> List.iter (walkExpr exprs)
    | C.ELoad(_, _, p) | C.EAllocBox p | C.ELoadBox p -> walkExpr exprs p
    | C.EJsPropGet(o, _) | C.EICGet(o, _, _) -> walkExpr exprs o
    | C.EJsPropGetDyn(o, k) -> walkExpr exprs o; walkExpr exprs k
    | C.ECall(f, a) | C.ERuntimeCall(f, a) | C.EJsCall(f, a) | C.EJsClosureCall(f, a)
    | C.EInternalClosureCall(f, a, _) | C.EPlainClosureCall(f, a, _) ->
        walkExpr exprs f; a |> List.iter (walkExpr exprs)
    | _ -> ()

let rec private walkTerm (exprs: ResizeArray<C.Expr>) (stores: ResizeArray<C.Expr>) (t: C.Term) =
    let doStmt (s: C.Stmt) =
        match s with
        | C.SLet(_, e) | C.SSet(_, e) | C.SDo e -> walkExpr exprs e
        | C.SStore(_, p, v) -> walkExpr exprs p; walkExpr exprs v
        | C.SJsPropSet(o, _, v) -> walkExpr exprs o; walkExpr exprs v
        | C.SJsPropSetDyn(o, k, v) -> walkExpr exprs o; walkExpr exprs k; walkExpr exprs v
        | C.SStoreBox(p, v) -> walkExpr exprs p; walkExpr exprs v; stores.Add v
    match t with
    | C.THalt e -> walkExpr exprs e
    | C.TSeq(ss, term) -> ss |> List.iter doStmt; walkTerm exprs stores term
    | C.TSeqTerm(t1, t2) -> walkTerm exprs stores t1; walkTerm exprs stores t2
    | C.TIfTaggedBool(c, a, b) | C.TIfRawBool(c, a, b) ->
        walkExpr exprs c; walkTerm exprs stores a; walkTerm exprs stores b
    | C.TBlock b | C.TLoop b -> walkTerm exprs stores b
    | C.TBreak(_, vs) | C.TContinue(_, vs) | C.TReturn vs | C.TThrow(_, vs) ->
        vs |> List.iter (walkExpr exprs)
    | C.TLetRec(funs, body) ->
        funs |> List.iter (fun f -> walkTerm exprs stores f.Body)
        walkTerm exprs stores body
    | C.TTry(b, _, h) -> walkTerm exprs stores b; walkTerm exprs stores h

/// A raw-f64 mutable `acc` and a pointer mutable `lst`, both captured AND mutated by a
/// local `worker` (so ClosureConvert boxes both), with the body also mutating them.
let private buildModule () : C.Module =
    let acc = Ident.src "cc_rawf_acc"
    let lst = Ident.src "cc_rawf_lst"
    let worker = Ident.src "cc_rawf_worker"
    let workerBody =
        C.TSeq(
            [ C.SSet(acc, C.EIntrinsic(FloatAdd, [C.EVar acc; rawFloat 1L]))
              C.SSet(lst, C.EJsNewArray [C.EVar acc]) ],
            C.THalt C.EUndefined)
    let workerDef : C.FunDef = { Name = worker; Params = []; Rest = None; Conv = Js.IR.Ident.FunConv.plain; Body = workerBody }
    let body =
        C.TSeq(
            [ C.SSet(acc, C.EIntrinsic(FloatAdd, [C.EVar acc; rawFloat 10L]))
              C.SSet(lst, C.EJsNewArray []) ],
            C.THalt(C.EVar acc))
    let main =
        C.TSeq(
            [ C.SLet(acc, rawFloat 0L)
              C.SLet(lst, C.ENull) ],
            C.TLetRec([workerDef], body))
    { C.Module.Main = main }

let private testRawFloatBoxIsTagged () =
    let converted = CC.convert (buildModule ())
    let exprs = ResizeArray<C.Expr>()
    let stores = ResizeArray<C.Expr>()
    walkTerm exprs stores converted.Main
    // The float box (`acc`) must be tagged on store and untagged on load.
    let hasFloatBoxStore = stores |> Seq.exists isFloatBoxRaw
    let hasFloatUnboxLoad = exprs |> Seq.exists isFloatUnboxOfLoad
    // The pointer box (`lst`) must NOT be tagged: at least one store-box value is a
    // plain array, not wrapped in fsharp_float_box_raw.
    let hasUnwrappedPtrStore =
        stores |> Seq.exists (fun v -> match v with C.EJsNewArray _ -> true | _ -> false)
    // And no fsharp_float_box_raw should wrap a pointer (array) value.
    let noFloatBoxOfArray =
        exprs |> Seq.forall (fun e ->
            match e with
            | C.ESemanticBuiltin(b, [C.EJsNewArray _]) when b.Name = "fsharp_float_box_raw" -> false
            | _ -> true)
    expect "raw-f64 box store is tagged (fsharp_float_box_raw)" hasFloatBoxStore
    + expect "raw-f64 box load is untagged (fsharp_float_unbox_raw of load_box)" hasFloatUnboxLoad
    + expect "co-captured pointer box store is left unwrapped" hasUnwrappedPtrStore
    + expect "pointer value is never wrapped in fsharp_float_box_raw" noFloatBoxOfArray

let runAll () =
    printfn ""
    printfn "  CLOSURECONVERT RAW-F64 BOX TEST SUITE"
    testRawFloatBoxIsTagged ()
