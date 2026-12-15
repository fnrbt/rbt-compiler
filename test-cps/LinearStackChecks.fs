/// Isolated CPS/linear pass fixtures. Inspect subtrees with a cursor, never structural equality.
module TestCps.LinearStackChecks

open System
open System.IO
open Js.IR
open Js.IR.Types
open Js.IR.Ident

module P = CpsConvert
module L = Linearity

let private halt n = P.CpsHalt(P.CpsConst n)

// Force completion through both sorts of final branch, a catch-all, and the
// final handler of a try without catch-all. An escaping definition also makes
// the free-variable and shallow env-read analyses visit the whole deep tree.
let private finalArms depth =
    let x = genStated "slot" ValueKind.Value
    let k = genStated "escape" ValueKind.Ref
    let bound = genStated "payload" ValueKind.Value
    let mutable body =
        P.CpsLetVal(closureEnv, P.CpsConst 42L, P.CpsLetEnvGet(x, 4, P.CpsHalt(P.CpsVar x)))
    for i = depth downto 1 do
        let marker = int64 i
        body <-
            match i % 4 with
            | 0 -> P.CpsIfTaggedBool(P.CpsConst marker, halt (-marker), body)
            | 1 -> P.CpsIfRawBool(P.CpsConst marker, halt (-marker), body)
            | 2 -> P.CpsTry(halt marker, [i, [bound], P.CpsHalt(P.CpsVar bound)], Some body)
            | _ -> P.CpsTry(halt marker, [-i, [], halt (-marker); i, [bound], body], None)
    // No free variables. Only the env read in the final arm warrants an env
    // parameter. Conversely, an env read in a nested definition must not.
    let shallow = src "shallow"
    let inner = src "inner"
    let def = P.CpsLetCont(inner, [], P.OneShot, P.CpsLetVal(closureEnv, P.CpsConst 1L, P.CpsLetEnvGet(x, 0, halt 0L)), halt 1L)
    let input = P.CpsLetCont(k, [], P.Escaping, body, P.CpsLetCont(shallow, [], P.Escaping, def, halt 9L))
    let caller = Environment.CurrentManagedThreadId
    let mutable observed = -1
    let observer : L.ProgramPass = { Name = "caller-thread"; Run = fun p -> observed <- Environment.CurrentManagedThreadId; p }
    let passes = L.packProgramPasses
    let linear =
        try
            L.packProgramPasses <- passes @ [observer]
            L.linearizeProgram { Functions = []; Main = input }
        finally L.packProgramPasses <- passes
    if observed <> caller then failwith "linearization changed thread"
    let mutable cursor =
        match linear.Main with
        | L.LLetCont(v, [env], L.Escaping true, b, L.LLetMakeClosure(dst, target, [], L.LLetCont(s, [], L.Escaping false, _, _)))
            when v = k && env.Kind = ValueSome ValueKind.Ref && dst = v && target = v && s = shallow -> b
        | _ -> failwith "wrong env/no-env decisions or escaping captures"
    for i = 1 to depth do
        let marker = int64 i
        match i % 4, cursor with
        | 0, L.LIfTaggedBool(L.LConst c, L.LHalt(L.LConst a), tail)
        | 1, L.LIfRawBool(L.LConst c, L.LHalt(L.LConst a), tail) when c = marker && a = -marker -> cursor <- tail
        | 2, L.LTry(L.LHalt(L.LConst c), [tag, [p], L.LHalt(L.LVar ret)], Some tail)
            when c = marker && tag = i && p = bound && ret = p -> cursor <- tail
        | 3, L.LTry(L.LHalt(L.LConst c), [first, [], L.LHalt(L.LConst a); tag, [p], tail], None)
            when c = marker && first = -i && tag = i && p = bound && a = -marker -> cursor <- tail
        | _ -> failwithf "incorrect branch or handler order at %d" i
    match cursor with
    | L.LLetVal(e, L.LConst 42L, L.LLetEnvGet(p, srcEnv, 4, L.LHalt(L.LVar ret))) when e = closureEnv && srcEnv = e && p = x && ret = p -> ()
    | _ -> failwith "lost final environment read"

let private dumpOrder _ =
    let a, x, y, k = src "a", src "x", src "y", src "k"
    let fn name pars body : P.CpsFunDef = { Name = src name; Params = pars; Conv = FunConv.plain; Body = body }
    let def = P.CpsTry(halt 1L, [7, [y], P.CpsHalt(P.CpsVar y); 8, [], halt 8L], Some(halt 9L))
    let tail = P.CpsIfRawBool(P.CpsConst 0L, P.CpsAppCont(k, [P.CpsConst 1L]), halt 99L)
    let cps = P.CpsLetRec([fn "f" [a] (halt 11L); fn "g" [] (P.CpsThrow(2, [P.CpsConst 8L]))], P.CpsLetCont(k, [x], P.OneShot, def, tail))
    // Some joins intentionally have no newline before 'else', 'in', or '}'.
    let cpsText = String.concat "\n" [
        ">letrec"; ">  fun f(a) ="; ">    halt 11"; ">  fun g() ="; ">    throw #2(8)"; ">in"
        ">letcont[oneshot] k(x) ="; ">  try {"; ">    halt 1>  } >  catch #7(y):"
        ">    halt y>  catch #8():"; ">    halt 8>  catch_all:"; ">    halt 9>in"
        ">if[raw-bool] 0 then"; ">  k(1)>else"; ">  halt 99" ]
    if P.prettyExpr ">" cps <> cpsText then failwith "CPS function/branch/handler dump differs"
    let linear = L.linearizeProgram { Functions = []; Main = cps }
    let linearText = String.concat "\n" [
        ">letcont[oneshot] k(x) ="; ">  try ="; ">    halt 1"; ">  catch #7 (y) ="; ">    halt y"
        ">  catch #8 () ="; ">    halt 8"; ">  catch_all ="; ">    halt 9>in"
        ">if[raw-bool] 0 then"; ">  k(1)>else"; ">  halt 99" ]
    if L.prettyExpr ">" linear.Main <> linearText then failwith "linear branch/handler dump differs"

// A deep branch dump contains quadratic *output* (indentation). Count the
// stream without retaining that output, checking every level contributes.
let private deepDump depth =
    let mutable cps = halt 17L
    for _ = 1 to depth do cps <- P.CpsIfRawBool(P.CpsConst 0L, halt 1L, cps)
    let mutable count = 0L
    use writer =
        { new TextWriter() with
            override _.Encoding = System.Text.Encoding.UTF8
            override _.Write(_: char) = count <- count + 1L
            override _.Write(text: string) = count <- count + int64 text.Length
            override _.Write(_: char[], _: int, length: int) = count <- count + int64 length }
    let n = int64 depth
    // Each branch at level i prints 2i + (2i+2) + 2i spaces; the leaf prints 2n.
    let headerChars = int64 ("if[raw-bool] 0 then\nhalt 1else\n".Length)
    let expected = n * headerChars + 3L * n * (n - 1L) + 4L * n + int64 ("halt 17".Length)
    P.writePrettyExpr writer "" cps
    if count <> expected then failwithf "CPS dump length %d, expected %d" count expected
    count <- 0L
    let linear = L.linearizeProgram { Functions = []; Main = cps }
    L.writePrettyExpr writer "" linear.Main
    if count <> expected then failwithf "linear dump length %d, expected %d" count expected

let cases : (string * (int -> unit)) list =
    [ "linear-final-arms", finalArms; "cps-linear-dump-order", dumpOrder; "cps-linear-stream-depth", deepDump ]
