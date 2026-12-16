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

let private testStrictBlockScopedFunctions () =
    let sveltePattern = """
        'use strict';
        function Jo(e, r, i) {
            var d = {};
            for (let a in r) {
                if (r[a] != null) {
                    function i(...args) {
                        return e[a](...args);
                    }
                    i.fnName = i.name;
                    d[a] = i;
                }
            }
            return i + '|' + d.x(10) + '|' + d.y(20) + '|' + d.x.fnName;
        }
        var target = { x: function(v) { return v + 1; }, y: function(v) { return v + 2; } };
        Jo(target, { x: 1, y: 1 }, 'svelte-1fj0bgn');
    """
    let svelteActual = Js.Program.runToString sveltePattern
    if svelteActual <> "svelte-1fj0bgn|11|22|i" then
        failwithf "strict-block-fn-svelte: expected svelte-1fj0bgn|11|22|i, got %s" svelteActual

    let hoistAndIsolation = """
        'use strict';
        function topLevel() { return 99; }
        function run(x) {
            var res = [typeof x, x];
            {
                res.push(f());
                function f() { return 42; }
                function x() { return 7; }
                res.push(x());
            }
            res.push(typeof f, x, topLevel());
            switch (1) {
                case 1:
                    res.push(sw());
                    function sw() { return 'ok'; }
                    break;
            }
            return res.join('|');
        }
        run('param');
    """
    let isoActual = Js.Program.runToString hoistAndIsolation
    if isoActual <> "string|param|42|7|undefined|param|99|ok" then
        failwithf "strict-block-fn-isolation: expected string|param|42|7|undefined|param|99|ok, got %s" isoActual

    let sloppyCompat = """
        function outer() {
            var a = typeof b;
            if (true) {
                function b() { return 5; }
                var c = b();
            }
            return a + '|' + b() + '|' + c;
        }
        outer();
    """
    let sloppyActual = Js.Program.runToString sloppyCompat
    if sloppyActual <> "function|5|5" then
        failwithf "sloppy-block-fn: expected function|5|5, got %s" sloppyActual
    printfn "  [highlang-scope] %-28s ok" "strict-block-functions"

let testBaselineNamedReadPrototypeICs () =
    let code = """
        function testProtoICs() {
            var s = "hello";
            var a = [1, 2, 3];
            function f() { return 1; }
            f.custom = 42;
            var ok = 0;
            for (var i = 0; i < 8; i++) {
                var sFn = s.slice;
                var aFn = a.push;
                var fOwn = f.custom;
                var fProto = f.bind;
                if (typeof sFn === "function" && typeof aFn === "function" && fOwn === 42 && typeof fProto === "function") {
                    ok++;
                }
            }
            return ok;
        }
        testProtoICs();
    """
    let actual = Js.Program.runToString code
    if actual <> "8" then
        failwithf "baseline-named-read-proto-ics: expected 8, got %s" actual
    printfn "  [highlang-scope] %-28s ok" "baseline-named-read-proto-ics"

let runAll () =
    printfn ""
    printfn "=========================================="
    printfn "  HighLang Scope Tests"
    printfn "=========================================="
    try
        testValuePositionLetShadowingDoesNotLeak ()
        testStrictBlockScopedFunctions ()
        testBaselineNamedReadPrototypeICs ()
        printfn "  HIGHLANG SCOPE: ALL TESTS PASSED!"
        0
    with ex ->
        printfn "  FAIL: %s" ex.Message
        1
