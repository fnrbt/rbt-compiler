module TestCps.JsSyntaxStackChecks

open System
open System.Diagnostics
open System.IO
module A = Js.Lang.Ast
module J = Js.Compile.JsIR
module Lower = Js.Compile.JsAstToJsIR
module Modules = Js.Compile.ModuleLoader

// Measure only compileProgram, not tree construction, formatting or the oracle.
// The same two samples can be collected against the reference assembly at a
// supported shallow depth. Time is informational, never a CI pass criterion.
let private measure label depth make check =
    let sample n =
        let input = make n
        let bytes = GC.GetAllocatedBytesForCurrentThread()
        let start = Stopwatch.GetTimestamp()
        let output = Lower.compileProgram input
        let elapsed = Stopwatch.GetElapsedTime start
        let allocated = GC.GetAllocatedBytesForCurrentThread() - bytes
        check n output
        printfn "js-ast-cost shape=%s depth=%d bytes=%d us=%.1f" label n allocated elapsed.TotalMicroseconds
        allocated
    Lower.compileProgram (make 1) |> ignore
    let small = sample (max 1 (depth / 2))
    let large = sample depth
    // Allow fixed setup and stack backing-store growth. A doubled input which
    // recopies all the prefixes (4x allocation) does not pass at deep sizes.
    if depth >= 1024 && large > small * 3L + 65536L then
        failwithf "%s: superlinear allocation (%d -> %d)" label small large

let private arithmetic depth =
    let make n =
        let mutable x = A.EVar "seed"
        for i = 1 to n do x <- A.EBinary(A.Sub,x,A.ENumber(float i))
        [A.SExpr x]
    let check n (p:J.Program) =
        let mutable x = match p.Body with [J.SExpr x] -> x | _ -> failwith "expected expression"
        for i = n downto 1 do
            match x with
            | J.EBinary(A.Sub,left,J.ELiteral(J.LNumber right)) when right = float i -> x <- left
            | _ -> failwithf "arithmetic associativity/operand changed at %d" i
        match x with J.EVar "seed" -> () | _ -> failwith "lost initial operand"
    measure "flat-operator-chain" depth make check

let private sequences depth =
    let make n =
        let mutable s = A.SExpr(A.ENumber 0.)
        for i = 1 to n do s <- A.SSeq [s; A.SLet("x" + string i,Some(A.ENumber(float i)))]
        [s]
    let check n (p:J.Program) =
        let mutable declarations = p.ScriptLexicalDecls
        let mutable body = match p.Body with J.SExpr(J.ELiteral(J.LNumber 0.))::t -> t | _ -> failwith "wrong first statement"
        for i = 1 to n do
            match body,declarations with
            | J.SVarDecl [{ Name=name; Kind=J.BindingKind.Let; Value=Some(J.ELiteral(J.LNumber v)) }]::t,
              (decl,J.BindingKind.Let)::ds when v = float i && decl = name && name = "x" + string i ->
                body <- t
                declarations <- ds
            | _ -> failwithf "SSeq or script declaration order changed at %d" i
        if not (List.isEmpty body && List.isEmpty declarations) then failwith "extra flattened declarations"
    measure "left-sequence" depth make check

// Use a skewed receiver in both calls. Method calls share their receiver IR;
// the spread call must evaluate receiver, key, then the argument runs once.
let private receiverSpread depth =
    let mutable obj = A.EVar "obj"
    for i = 1 to depth do obj <- A.EProperty(obj,string i)
    let plain = A.ECall(A.EProperty(obj,"m"),[])
    let await = A.EAwait
    // Both the binary parent and its right child suspend; neither may consume
    // the other's saved left operand when returning to the value walker.
    let key = A.EBinary(A.Add,await (A.EVar "key"),
                          A.EBinary(A.Sub,await (A.ENumber 9.),await (A.ENumber 6.)))
    let spread = A.ECall(A.EIndex(await obj,key),
                            [await (A.ENumber 11.); A.ESpread(await (A.EVar "items"));
                             A.EArrowFunction([], [A.SReturn(Some A.EThis)]); await (A.ENumber 22.)])
    let program = Lower.compileProgram [A.SAsyncFunction("run",["obj";"key";"items"],[A.SReturn(Some(A.EArray [plain;spread]))])]
    let receiver x =
        let mutable x = x
        for i = depth downto 1 do
            match x with
            | J.ERead(baseObj,J.Named n,false) when n = string i -> x <- baseObj
            | _ -> failwithf "member chain order changed at %d" i
        match x with J.EVar "obj" -> () | _ -> failwith "lost base object"
    let intrinsic kind = function
        | J.ECall(J.EIntrinsic actual,Some(J.ELiteral J.LUndefined),[a;b],J.CallKind.Plain,false) when actual = kind -> a,b
        | _ -> failwith "wrong argument-list operation or receiver"
    match program.Body with
    | [J.SFunctionDecl("run",fn)] when fn.FuncId = 1 && fn.Kind = J.FuncKind.Async ->
        match fn.Body with
        | [J.SVarDecl temps; J.SVarDecl [{ Name=alias; Value=Some J.EThis }]; J.SReturn(Some(J.EArray [methodCall;spreadCall]))] ->
            let names = temps |> List.map (fun t -> t.Name)
            if names <> ["$bc$spreadThis1";"$bc$spreadKey2";"$bc$spreadFn3"] || alias <> "$bc$arrowThis0" then
                failwith "wrong synthetic declaration order"
            match methodCall with
            | J.ECall(J.ERead(baseObj,J.Named "m",false),Some thisArg,[],J.CallKind.Method,false) when Object.ReferenceEquals(baseObj,thisArg) -> receiver baseObj
            | _ -> failwith "method lost its receiver"
            match spreadCall with
            | J.ESequence [J.EAssign(J.EVar tempObj,J.EAwait(1,baseObj));
                           J.EAssign(J.EVar tempKey,J.EBinary(A.Add,J.EAwait(2,J.EVar "key"),
                               J.EBinary(A.Sub,J.EAwait(3,J.ELiteral(J.LNumber 9.)),J.EAwait(4,J.ELiteral(J.LNumber 6.)))));
                           J.EAssign(J.EVar tempFn,J.ERead(J.EVar objRef,J.Computed(J.EVar keyRef),false));
                           J.EBuiltinCall("fn_apply",[J.EVar fnRef;J.EVar thisRef;args])]
                when names = [tempObj;tempKey;tempFn] && objRef = tempObj && keyRef = tempKey && fnRef = tempFn && thisRef = tempObj ->
                receiver baseObj
                let spreadRun,last = intrinsic A.ArrayAppend args
                let leading,middle = intrinsic A.SpreadAppend spreadRun
                match leading,middle,last with
                | J.EArray [J.EAwait(5,J.ELiteral(J.LNumber 11.))], J.EAwait(6,J.EVar "items"),
                  J.EArray [J.EFunction { FuncId=2; Body=[J.SReturn(Some(J.EVar captured))] }; J.EAwait(7,J.ELiteral(J.LNumber 22.))] when captured = alias -> ()
                | _ -> failwith "spread argument order, site id or arrow capture changed"
            | _ -> failwith "computed spread call duplicated or reordered an operand"
        | _ -> failwith "expected synthetic declarations and result"
    | _ -> failwith "expected the async function"

let private withShadow depth =
    let mutable body = A.SExpr(A.ECall(A.EVar "free",[A.EVar "x"]))
    for i = depth downto 1 do
        body <- A.SBlock [A.SLet("x",Some(A.ENumber(float i)));body;A.SExpr(A.EVar "x")]
    let program = Lower.compileProgram [A.SWith(A.EVar "environment",[body])]
    match program.Body with
    | [J.SBlock [J.SVarDecl [{Name=withName;Value=Some(J.EVar "environment")}];J.SBlock [nested]]] ->
        let seen = Collections.Generic.HashSet<string>()
        let mutable inner = nested
        let mutable bound = ""
        for i = 1 to depth do
            match inner with
            | J.SBlock [J.SVarDecl [{Name=n;Kind=J.BindingKind.Let;Value=Some(J.ELiteral(J.LNumber init))}];b;J.SExpr(J.EVar after)]
                when init = float i && after = n && seen.Add n ->
                inner <- b
                bound <- n
            | _ -> failwithf "wrong lexical shadow/restoration at %d" i
        match inner with
        | J.SExpr(J.EConditional(J.EBinary(A.In,J.ELiteral(J.LString "free"),J.EVar guard),
                                 J.ECall(J.ERead(J.EVar obj,J.Named "free",false),Some(J.EVar recv),[J.EVar x],J.CallKind.Method,false),
                                 J.ECall(J.EVar "free",None,[J.EVar y],J.CallKind.Plain,false)))
            when guard = withName && obj = withName && recv = withName && x = bound && y = bound -> ()
        | _ -> failwith "with did not guard the free call, or rewrote its bound argument"
    | _ -> failwith "missing with-object binding"

let private generatorHandlers depth =
    let mutable nested = A.SReturn(Some(A.EVar "leaf"))
    for _ = 1 to depth do nested <- A.SFunction("nested",[],[nested])
    let yieldSite name = A.SExpr(A.EYield(A.EVar name))
    let handler = A.STry([yieldSite "try"],"err",[nested;yieldSite "err"],Some [yieldSite "finally"])
    let fnBody = [A.FunctionInfo.lengthStmt 0;A.SSeq [A.SExpr(A.ENumber 1.);A.SExpr(A.ENumber 2.)];A.FunctionInfo.paramsEndStmt;handler]
    let program = Lower.compileProgram [A.SGeneratorFunction("g",[],fnBody)]
    match program.Body with
    | [J.SFunctionDecl("g",{ FuncId=1;Kind=J.FuncKind.Generator;PrologueLength=2;FormalLength=0;
                              Body=[J.SExpr(J.ELiteral(J.LNumber 1.));J.SExpr(J.ELiteral(J.LNumber 2.));
                                    J.STry([J.SExpr(J.EYield(2,Some(J.EVar "try")))],
                                           Some {Binding=Some caught;Body=[chain;J.SExpr(J.EYield(1,Some(J.EVar err)))]},
                                           Some [J.SExpr(J.EYield(3,Some(J.EVar "finally")))])] })] when caught = err ->
        let mutable cur = chain
        for i = 2 to depth + 1 do
            match cur with
            | J.SFunctionDecl("nested",{FuncId=id;Body=[b]}) when id = i -> cur <- b
            | _ -> failwithf "nested function identity changed at %d" i
        match cur with J.SReturn(Some(J.EVar "leaf")) -> () | _ -> failwith "lost nested function leaf"
    | _ -> failwith "wrong generator prologue, catch binding or suspension ids"

let private fileName i = string i + ".js"
let private moduleSource i depth =
    let next = "./" + fileName (i + 1)
    let edge =
        if i = depth then ""
        else
            match i % 3 with
            | 0 -> sprintf "import '%s';" next
            | 1 -> sprintf "export { v as child } from '%s';" next
            | _ -> sprintf "export * from '%s';" next
    edge + "export const v = 1;"

let private checkOrder depth path (modules:Modules.ResolvedModule list) =
    let mutable i = depth
    for m in modules do
        if i < 0 || m.Path <> path i || m.Source <> A.Module || m.Exports <> Map.ofList ["v","v"] then
            failwithf "wrong module publication at %d" i
        match m.Imports,m.ReExportFrom,m.ReExportStar with
        | [],[],[] when i = depth -> ()
        | [(p,A.ImportSideEffect)],[],[] when i < depth && i % 3 = 0 && p = path (i+1) -> ()
        | [],[(p,[("v","child")])],[] when i < depth && i % 3 = 1 && p = path (i+1) -> ()
        | [],[],[p] when i < depth && i % 3 = 2 && p = path (i+1) -> ()
        | _ -> failwithf "wrong resolved edge metadata at %d" i
        i <- i - 1
    if i <> -1 then failwith "missing module"

let private fileModules depth =
    let dir = Directory.CreateTempSubdirectory("js-stack-modules-")
    let path i = Path.Combine(dir.FullName,fileName i)
    try
        for i = 0 to depth do File.WriteAllText(path i,moduleSource i depth)
        Modules.resolveModules (path 0) |> checkOrder depth path
        File.WriteAllText(path depth,"export * from './0.js';")
        let cycle =
            try Modules.resolveModules (path 0) |> ignore; None
            with ex -> Some ex.Message
        if cycle <> Some ("Circular module dependency detected: " + path 0) then failwith "file loader failed to reject its back-edge"
    finally
        dir.Delete(true)

// The host resolves module specifiers; these tests use relative and absolute URLs only.
let private testResolveSpecifier (baseUrl: string) (specifier: string) =
    if specifier.StartsWith "./" || specifier.StartsWith "../" || specifier.StartsWith "/" then
        System.Uri(System.Uri baseUrl, specifier).AbsoluteUri
    elif specifier.StartsWith "http://" || specifier.StartsWith "https://" then specifier
    else failwithf "Bare module specifier '%s'" specifier

let private urlModules depth =
    let root = "https://modules.invalid/"
    let path i = root + fileName i
    let mutable count = 0
    let fetch url =
        count <- count + 1
        if url <> path count then failwithf "out-of-order fetch %d" count
        moduleSource count depth
    Modules.resolveModulesFromUrl testResolveSpecifier (path 0) (path 0) (moduleSource 0 depth) fetch |> checkOrder depth path
    if count <> depth then failwith "wrong number of chain fetches"

    // A broken transitive dependency must fail graph resolution with its original error.
    let entry = root + "entry.js"
    let src = "import './child.js';"
    let fetchFailure (url: string) =
        if url = root + "child.js" then "import './missing.js';"
        else failwith "missing source"
    let failure =
        try
            Modules.resolveModulesFromUrl testResolveSpecifier entry entry src fetchFailure |> ignore
            None
        with ex -> Some ex.Message
    if failure <> Some "missing source" then
        failwithf "transitive module load failure lost: %A" failure

// An object with both a leading computed member and a computed member after
// a spread exercises two different lowering orders. The *lowering* order is
// observable in FuncIds, independently of the runtime's property evaluation.
let private preludeMemberOrder depth =
    let call n args = A.ECall(A.EVar n,args)
    let mutable spine = call "__bridgeFoo" []
    for i = 1 to depth do
        spine <- call (if i % 2 = 0 then "__test_builtin" else "$test") [spine;A.ENumber(float i)]
    let fn name result = A.EFunction(Some name,[],[A.SReturn(Some result)])
    let obj = A.EObject [
        A.PropExpr(fn "firstKey" (A.EString "key")),fn "firstValue" spine
        A.PropSpread,A.EVar "middle"
        A.PropExpr(fn "lastKey" (A.EString "key")),fn "lastValue" (A.EString "value") ]
    let program = [A.SExportDefault obj] |> A.rewriteBuiltins Js.Lang.Parser.parseDeferredBody |> Lower.compileProgram
    match program.Body with
    | [J.SExportDefault(J.ECall(J.EIntrinsic A.DefineData,Some(J.ELiteral J.LUndefined),
                                [J.EBuiltinCall("js_object_assign",[
                                    J.EObject [(J.Computed(J.EFunction firstKey),J.EFunction firstValue)];
                                    J.EVar "middle"]);
                                 J.EFunction lastKey; J.EFunction lastValue],J.CallKind.Plain,false))] ->
        if (firstKey.FuncId,firstValue.FuncId,lastKey.FuncId,lastValue.FuncId) <> (2,1,3,4)
           || (firstKey.Name,firstValue.Name,lastKey.Name,lastValue.Name) <>
              (Some "firstKey",Some "firstValue",Some "lastKey",Some "lastValue") then
            failwith "computed member key/value lowering order changed"
        let mutable current =
            match firstValue.Body with [J.SReturn(Some x)] -> x | _ -> failwith "lost member value body"
        for i = depth downto 1 do
            match current with
            | J.EBuiltinCall(n,[child;J.ELiteral(J.LNumber ordinal)])
                when n = (if i % 2 = 0 then "test_builtin" else "test") && ordinal = float i ->
                current <- child
            | _ -> failwithf "wrong prelude rewrite/argument order at %d" i
        match current with
        | J.ECall(J.EVar "__bridgeFoo",None,[],J.CallKind.Plain,false) -> ()
        | _ -> failwith "rewrote a non-builtin call"
    | _ -> failwith "wrong computed member or spread shape"

// Batch 71 Track 2
let private asiRestrictedProductions (_depth: int) =
    let parse stmts = Js.Lang.Parser.parse stmts
    let assertThrows label source =
        let threw =
            try
                parse source |> ignore
                false
            with _ -> true
        if not threw then failwithf "%s: expected parse error for %s" label source

    // continue / break ASI across newlines, line comments, block comments with newlines, and '}'
    match parse "outer: for (;;) { continue\ninner; }" with
    | [A.SLabel("outer", A.SFor(_, _, _, A.SBlock [A.SContinue None; A.SExpr(A.EVar "inner")]))] -> ()
    | ast -> failwithf "continue + newline parsed label: %A" ast

    match parse "outer: for (;;) { continue // comment\ninner; }" with
    | [A.SLabel("outer", A.SFor(_, _, _, A.SBlock [A.SContinue None; A.SExpr(A.EVar "inner")]))] -> ()
    | ast -> failwithf "continue + line comment parsed label: %A" ast

    match parse "outer: for (;;) { continue /* line1\nline2 */ inner; }" with
    | [A.SLabel("outer", A.SFor(_, _, _, A.SBlock [A.SContinue None; A.SExpr(A.EVar "inner")]))] -> ()
    | ast -> failwithf "continue + multiline block comment parsed label: %A" ast

    match parse "outer: for (;;) { continue /*\r*/ inner; continue /*\u2028*/ inner; continue /*\u2029*/ inner; }" with
    | [A.SLabel("outer", A.SFor(_, _, _, A.SBlock [A.SContinue None; A.SExpr(A.EVar "inner"); A.SContinue None; A.SExpr(A.EVar "inner"); A.SContinue None; A.SExpr(A.EVar "inner")]))] -> ()
    | ast -> failwithf "continue + CR/LS/PS comment parsed label: %A" ast

    match parse "outer: for (;;) { continue /* same line */ outer; }" with
    | [A.SLabel("outer", A.SFor(_, _, _, A.SBlock [A.SContinue(Some "outer")]))] -> ()
    | ast -> failwithf "continue + same-line comment lost label: %A" ast

    match parse "for (;;) { continue }" with
    | [A.SFor(_, _, _, A.SBlock [A.SContinue None])] -> ()
    | ast -> failwithf "continue before } failed: %A" ast

    // break ASI including lunr.js pattern (`break\n commonPrefix++`)
    match parse "for (var i = 0; i < 3; i++) { if (a[i] !== b[i]) break\n    commonPrefix++ }" with
    | [A.SFor(_, _, _, A.SBlock [A.SIf(_, A.SBreak None, None); A.SExpr(A.EUnary(A.PostInc, A.EVar "commonPrefix"))])] -> ()
    | ast -> failwithf "break + newline + post-inc failed: %A" ast

    match parse "outer: while (1) { break // c\nouter; break /*\n*/ outer; break /* ok */ outer; break }" with
    | [A.SLabel("outer", A.SWhile(_, A.SBlock [A.SBreak None; A.SExpr(A.EVar "outer"); A.SBreak None; A.SExpr(A.EVar "outer"); A.SBreak(Some "outer"); A.SBreak None]))] -> ()
    | ast -> failwithf "break ASI variants failed: %A" ast

    // return & throw ASI
    match parse "function f() { return\n1; return // c\n2; return /*\n*/ 3; return /* ok */ 4; return }" with
    | [A.SFunction("f", [], _ :: _ :: [A.SReturn None; A.SExpr(A.ENumber 1.); A.SReturn None; A.SExpr(A.ENumber 2.); A.SReturn None; A.SExpr(A.ENumber 3.); A.SReturn(Some(A.ENumber 4.)); A.SReturn None])] -> ()
    | ast -> failwithf "return ASI variants failed: %A" ast

    match parse "function g() { throw /* same line */ 9; }" with
    | [A.SFunction("g", [], _ :: _ :: [A.SThrow(A.ENumber 9.)])] -> ()
    | ast -> failwithf "throw same-line comment failed: %A" ast

    assertThrows "throw newline" "throw\n1;"
    assertThrows "throw line comment" "throw // c\n1;"
    assertThrows "throw multiline block comment" "throw /*\n*/ 1;"
    assertThrows "throw CR comment" "throw /*\r*/ 1;"
    assertThrows "throw closing brace" "function h() { throw }"

let private regexClassOctalAndSymbolWrapper (_depth: int) =
    let jit = Js.Program.ensureJitInitialized()
    let source = String.concat "\n" [
        "(function () {"
        "try {"
        "function assertEq(label, got, want) {"
        "  if (got !== want) throw new Error(label + ': got ' + String(got) + ', want ' + String(want));"
        "}"
        "function assertThrowsTypeError(label, fn) {"
        "  var ok = false;"
        "  try { fn(); } catch (e) { ok = e instanceof TypeError; }"
        "  if (!ok) throw new Error(label + ': expected TypeError');"
        "}"
        "// 1. ASI runtime behavior for continue/break/return"
        "var hits = 0, outer = 0;"
        "outer: for (var i = 0; i < 3; i++) {"
        "  for (var j = 0; j < 2; j++) {"
        "    if (j === 0) continue"
        "      outer = 99;"
        "    hits++;"
        "  }"
        "}"
        "assertEq('continue ASI hits', hits, 3);"
        "assertEq('continue ASI outer', outer, 99);"
        "var commonPrefix = 0;"
        "for (var k = 0; k < 5; k++) {"
        "  if (k === 2) break"
        "    commonPrefix++"
        "}"
        "assertEq('break ASI commonPrefix', commonPrefix, 2);"
        "function retAsi() {"
        "  return"
        "    42;"
        "}"
        "assertEq('return ASI', retAsi(), undefined);"
        "// 2. RegExp character-class octal escapes (Annex B)"
        "var wsRe = /[\\11\\12\\14\\15\\40]+/;"
        "assertEq('noaa once id', wsRe.test('drupal-once-12450'), false);"
        "assertEq('noaa tab', wsRe.test('\\t'), true);"
        "assertEq('noaa nl', wsRe.test('\\n'), true);"
        "assertEq('noaa ff', wsRe.test('\\f'), true);"
        "assertEq('noaa cr', wsRe.test('\\r'), true);"
        "assertEq('noaa sp', wsRe.test(' '), true);"
        "assertEq('noaa digit 1', wsRe.test('1'), false);"
        "assertEq('noaa digit 4', wsRe.test('4'), false);"
        "assertEq('octal 0 matches nul', /[\\0]/.test('\\u0000'), true);"
        "assertEq('octal 0 not 0', /[\\0]/.test('0'), false);"
        "assertEq('octal 377 matches 255', /[\\377]/.test('\\u00ff'), true);"
        "assertEq('octal 377 not 3', /[\\377]/.test('3'), false);"
        "assertEq('octal 400 -> space or 0 (space)', /[\\400]/.test(' '), true);"
        "assertEq('octal 400 -> space or 0 (0)', /[\\400]/.test('0'), true);"
        "assertEq('octal 400 not U+0100', /[\\400]/.test('\\u0100'), false);"
        "assertEq('octal 18 -> U+0001 or 8 (U+0001)', /[\\18]/.test('\\u0001'), true);"
        "assertEq('octal 18 -> U+0001 or 8 (8)', /[\\18]/.test('8'), true);"
        "assertEq('octal 18 not 1', /[\\18]/.test('1'), false);"
        "assertEq('octal range 0-377', /[\\0-\\377]/.test('\\u00ff') && /[\\0-\\377]/.test('\\u0000') && !/[\\0-\\377]/.test('\\u0100'), true);"
        "assertEq('unicode /u \\0', /[\\0]/u.test('\\u0000'), true);"
        "assertEq('ctrl \\cA in class', /[\\cA]/.test('\\u0001') && !/[\\cA]/.test('A'), true);"
        "// 3. Symbol toString / description / valueOf on wrappers and receivers"
        "assertEq('Object(Symbol(w)).toString()', Object(Symbol('w')).toString(), 'Symbol(w)');"
        "assertEq('Object(Symbol(w)).description', Object(Symbol('w')).description, 'w');"
        "var symW = Symbol('w');"
        "assertEq('Object(symW).valueOf() === symW', Object(symW).valueOf() === symW, true);"
        "assertEq('Object(Symbol()).toString()', Object(Symbol()).toString(), 'Symbol()');"
        "assertEq('Object(Symbol()).description', Object(Symbol()).description, undefined);"
        "assertEq('Object(Symbol.iterator).toString()', Object(Symbol.iterator).toString(), 'Symbol(Symbol.iterator)');"
        "assertEq('Object(Symbol.iterator).description', Object(Symbol.iterator).description, 'Symbol.iterator');"
        "assertEq('Symbol.species.toString()', Symbol.species.toString(), 'Symbol(Symbol.species)');"
        "assertEq('Object.prototype.toString.call(Symbol())', Object.prototype.toString.call(Symbol()), '[object Symbol]');"
        "assertThrowsTypeError('Symbol.prototype.toString on {}', function () { Symbol.prototype.toString.call({}); });"
        "assertThrowsTypeError('Symbol.prototype.valueOf on {}', function () { Symbol.prototype.valueOf.call({}); });"
        "var descGet = Object.getOwnPropertyDescriptor(Symbol.prototype, 'description').get;"
        "assertThrowsTypeError('Symbol.prototype.description on {}', function () { descGet.call({}); });"
        "return 777;"
        "} catch (e) { console.log('JS ERR:', e && e.message ? e.message : String(e)); return -1; }"
        "})()"
    ]
    try
        let entry = Js.Compile.Compile.compilePageScript jit source
        let actual = Js.Compile.Compile.runWithHeapNamedWithoutCheckpoint "stack-js-b71-t2" entry
        let expected = uint32 (Js.Value.Tagged.mkSmi 777)
        if uint32 actual <> expected then
            failwithf "regexClassOctalAndSymbolWrapper: expected 777 (0x%08X), got 0x%016X" expected actual
        let verifySlot, verifyVal = Js.Runtime.Builtins.gcVerifyFailure ()
        if verifySlot <> 0L || verifyVal <> 0L then
            failwithf "regexClassOctalAndSymbolWrapper: gc verify failed slot=%d val=%d" verifySlot verifyVal
    finally
        Js.Program.resetForNavigation()

let cases : (string * (int -> unit)) list =
    [ "js-ast-arithmetic", arithmetic
      "js-ast-sequence", sequences
      "js-ast-receiver-spread", receiverSpread
      "js-ast-with-shadow", withShadow
      "js-ast-generator-handlers", generatorHandlers
      "js-ast-prelude-member-order", preludeMemberOrder
      "js-modules-file", fileModules
      "js-modules-url", urlModules
      "js-asi-restricted-productions", asiRestrictedProductions
      "js-regex-class-octal-and-symbol-wrapper", regexClassOctalAndSymbolWrapper ]
