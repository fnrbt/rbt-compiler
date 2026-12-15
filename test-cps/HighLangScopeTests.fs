module TestCps.HighLangScopeTests

open System.Runtime.InteropServices
open Js.Asm.Backend
open Js.Asm.BackendInterface
open Js.IR.Types

module HL = Js.IR.HighLang

let private ident name = Js.IR.Ident.src name
let private intLit n = HL.Lit(HL.LInt n)

let private runHighLang label expr =
    let jit = Js.Program.ensureJitInitialized()
    let backend = X64Backend() :> IBackend
    let addr = Js.Compile.Compile.compileIRToMachineCode backend jit expr
    let func = Marshal.GetDelegateForFunctionPointer<Js.Compile.Compile.CompiledFuncWithHeap>(addr)
    Js.Compile.Compile.runWithHeapNamed ("cps-highlang-scope-" + label) func

let private requireEq name expected actual =
    if actual <> expected then
        failwithf "%s: expected %d, got %d" name expected actual

let private testValuePositionLetShadowingDoesNotLeak () =
    let name = "value-position-let-shadow"
    let result = ident "result"
    let first = ident "first"
    let forced = ident "forced"
    let expr =
        HL.Let(
            [first],
            HL.Let([result], intLit 10L, HL.Var result),
            HL.Let(
                [result],
                HL.Var first,
                HL.Let(
                    [forced],
                    HL.Let([result], intLit 20L, HL.Var result),
                    HL.Var result)))
    let actual = runHighLang name expr
    requireEq name 10L actual
    printfn "  [highlang-scope] %-28s ok result=%d" name actual

let runAll () =
    printfn ""
    printfn "=========================================="
    printfn "  HighLang Scope Tests"
    printfn "=========================================="
    try
        testValuePositionLetShadowingDoesNotLeak ()
        printfn "  HIGHLANG SCOPE: ALL TESTS PASSED!"
        0
    with ex ->
        printfn "  FAIL: %s" ex.Message
        1
