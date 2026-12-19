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

// Batch 72 Track 1
let private withGcVerifyAndStress (run: unit -> unit) =
    let oldVerify = Js.Runtime.Builtins.setGcVerify 1L
    let oldStress = Js.Runtime.Builtins.gcStressInterval ()
    try
        if oldStress = 0L || oldStress > 4096L then
            Js.Runtime.Builtins.setGcStressInterval 4096L |> ignore
        run ()
    finally
        Js.Runtime.Builtins.setGcStressInterval oldStress |> ignore
        Js.Runtime.Builtins.setGcVerify oldVerify |> ignore

let private withEnvVar name value (run: unit -> unit) =
    let prev = Environment.GetEnvironmentVariable name
    try
        Environment.SetEnvironmentVariable(name, value)
        run ()
    finally
        Environment.SetEnvironmentVariable(name, prev)

let private jsOldSpaceArrayAndDynMapGcVerify (_depth: int) =
    let jit = Js.Program.ensureJitInitialized()
    let source = String.concat "\n" [
        "(function () {"
        "try {"
        "function assertEq(label, got, want) {"
        "  if (got !== want) throw new Error(label + ': got ' + String(got) + ', want ' + String(want));"
        "}"
        "function churnGc() {"
        "  var trash = [];"
        "  for (var c = 0; c < 120; c++) {"
        "    trash.push({ k: c, s: 'churn_' + c });"
        "  }"
        "  return trash.length;"
        "}"
        "function makeRest0(a, ...rest) { return rest; }"
        "// 1. Old-space JS arrays > 8 slots: grow, promote, shrink, then relocate via arr_set, obj_set_prop, push, unshift, and sparse->dense/large"
        "var arrProp = [];"
        "var arrSet = [];"
        "var arrExpando = [];"
        "var arrUnshift = [];"
        "var arrToLarge = [];"
        "var arrZeroShrink = [];"
        "for (var i = 0; i < 14; i++) {"
        "  arrProp.push({ id: i });"
        "  arrSet.push({ id: i + 100 });"
        "  arrExpando.push({ id: i + 200 });"
        "  arrUnshift.push({ id: i + 300 });"
        "  arrToLarge.push({ id: i + 400 });"
        "  arrZeroShrink.push({ id: i + 500 });"
        "}"
        "arrExpando.tag = 'companion';"
        "var rest0 = makeRest0(1);"
        "churnGc();"
        "churnGc();"
        "// Shrink in old space while tail slots still hold object pointers"
        "arrProp.splice(8, 6);"
        "arrSet.length = 8;"
        "arrExpando.pop(); arrExpando.pop(); arrExpando.pop(); arrExpando.pop(); arrExpando.pop(); arrExpando.pop();"
        "arrUnshift.splice(8, 6);"
        "arrToLarge.splice(8, 6);"
        "arrZeroShrink.splice(0, 14);"
        "// Relocate old-space arrays via string-key numeric write (obj_set_prop), arr_set, unshift, large grow, and 0-cap rest push"
        "arrProp['20'] = { id: 901 };"
        "arrSet[20] = { id: 902 };"
        "for (var u = 0; u < 10; u++) arrUnshift.unshift({ id: 910 + u });"
        "arrExpando['20'] = { id: 903 };"
        "arrToLarge['65540'] = { id: 904 };"
        "arrZeroShrink['20'] = { id: 905 };"
        "rest0.push({ id: 906 });"
        "churnGc();"
        "// Also test sparse -> dense / slice / concat / flat across GCs"
        "var sparse = [];"
        "sparse[30] = { id: 907 };"
        "churnGc();"
        "sparse[0] = { id: 908 };"
        "sparse.push({ id: 909 });"
        "var sliced = arrProp.slice(0, 3);"
        "var concatted = sliced.concat(rest0);"
        "var nested = [[1, 2], [3, 4]];"
        "var flat = nested.flat();"
        "assertEq('arrProp.length', arrProp.length, 21);"
        "assertEq('arrProp[7].id', arrProp[7].id, 7);"
        "assertEq('arrProp[20].id', arrProp[20].id, 901);"
        "assertEq('arrSet.length', arrSet.length, 21);"
        "assertEq('arrSet[20].id', arrSet[20].id, 902);"
        "assertEq('arrExpando.tag', arrExpando.tag, 'companion');"
        "assertEq('arrExpando[20].id', arrExpando[20].id, 903);"
        "assertEq('arrUnshift.length', arrUnshift.length, 18);"
        "assertEq('arrToLarge.length', arrToLarge.length, 65541);"
        "assertEq('arrToLarge[65540].id', arrToLarge[65540].id, 904);"
        "assertEq('arrZeroShrink[20].id', arrZeroShrink[20].id, 905);"
        "assertEq('rest0[0].id', rest0[0].id, 906);"
        "assertEq('sparse[31].id', sparse[31].id, 909);"
        "assertEq('concatted.length', concatted.length, 4);"
        "assertEq('flat.length', flat.length, 4);"
        "// 2. Old-space DynMap growth across multiple GCs"
        "var dm = {};"
        "for (var k = 0; k < 260; k++) {"
        "  dm['dyn_key_' + k] = { v: k };"
        "}"
        "churnGc();"
        "for (var k2 = 260; k2 < 520; k2++) {"
        "  dm['dyn_key_' + k2] = { v: k2 };"
        "}"
        "churnGc();"
        "assertEq('dm.dyn_key_0.v', dm['dyn_key_0'].v, 0);"
        "assertEq('dm.dyn_key_519.v', dm['dyn_key_519'].v, 519);"
        "return 888;"
        "} catch (e) { console.log('JS ERR:', e && e.message ? e.message : String(e)); return -1; }"
        "})()"
    ]
    for hotTier in [ "0"; "1" ] do
        withEnvVar "JS_HOT_TIER" hotTier (fun () ->
            withGcVerifyAndStress (fun () ->
                try
                    let gcBefore = Js.Runtime.Builtins.gcMinorCount()
                    let entry = Js.Compile.Compile.compilePageScript jit source
                    let actual = Js.Compile.Compile.runWithHeapNamedWithoutCheckpoint ("stack-js-b72-t1-tier" + hotTier) entry
                    let expected = uint32 (Js.Value.Tagged.mkSmi 888)
                    if uint32 actual <> expected then
                        failwithf "jsOldSpaceArrayAndDynMapGcVerify (JS_HOT_TIER=%s): expected 888 (0x%08X), got 0x%016X" hotTier expected actual
                    let gcAfter = Js.Runtime.Builtins.gcMinorCount()
                    if gcAfter - gcBefore < 3L then
                        failwithf "jsOldSpaceArrayAndDynMapGcVerify (JS_HOT_TIER=%s): expected >= 3 collections, got %d" hotTier (gcAfter - gcBefore)
                    Js.Runtime.Builtins.requestFullCollection()
                    let postFullEntry = Js.Compile.Compile.compilePageScript jit "var x = []; for (var i = 0; i < 40; i++) x.push({ a: i }); x.length"
                    let postActual = Js.Compile.Compile.runWithHeapNamedWithoutCheckpoint ("stack-js-b72-t1-full-tier" + hotTier) postFullEntry
                    if uint32 postActual <> uint32 (Js.Value.Tagged.mkSmi 40) then
                        failwithf "jsOldSpaceArrayAndDynMapGcVerify post-full (JS_HOT_TIER=%s): unexpected result 0x%016X" hotTier postActual
                    let verifySlot, verifyVal = Js.Runtime.Builtins.gcVerifyFailure ()
                    if verifySlot <> 0L || verifyVal <> 0L then
                        failwithf "jsOldSpaceArrayAndDynMapGcVerify (JS_HOT_TIER=%s): gc verify failed slot=%d val=%d" hotTier verifySlot verifyVal
                finally
                    Js.Program.resetForNavigation()))

let private fsharpOldSpaceResizeArrayAndHashTableGcVerify (_depth: int) =
    Js.Runtime.FSharpRuntimeBuiltins.install ()
    let jit = Js.Program.ensureJitInitialized()
    let openLow = Js.IR.LowIR.Expr.LetPrim
    let smi (n: int64) = (n <<< 3) ||| 1L
    let r n = TestRegs.r n
    let ri n = TestRegs.ri n
    let tupleCtor = Js.IR.LowIR.heapRecord "fsharp_tuple_new"
    // Build a LowIR program matching F# ResizeArray / HashTable entry arrays (0x0003420A elements):
    // 1. Allocate ResizeArray and push 12 FSharpAggregate (2-field) entries -> cap = 16.
    // 2. Churn allocations so GC promotes the ResizeArray + its 12 entries to old space.
    // 3. Splice length from 12 down to 8 (`method_arr_splice`, leaving entries 8..11 in tail).
    // 4. Relocate old-space ResizeArray via `obj_set_prop` (index "20") AND another via `arr_set`.
    // 5. Also allocate and grow a SlotsBlock + ResizeArray bucket table and churn GC again.
    let pushLoop arrReg count =
        let loopLabel = "push_loop"
        let idx = ri 10
        let agg = r 11
        let nextIdx = ri 12
        let cond = ri 13
        let tmp = r 14
        Js.IR.LowIR.Expr.LetAtom(idx, Js.IR.LowIR.Atom.Lit 0L,
            Js.IR.LowIR.Expr.Label(loopLabel,
                Js.IR.LowIR.Expr.LetPrim(cond, Js.IR.LowIR.Primop.LowOp(Js.IR.Types.ICmp(Js.IR.Types.W64, Js.IR.Types.Lt)), [Js.IR.LowIR.Atom.Vreg idx; Js.IR.LowIR.Atom.Lit count],
                    Js.IR.LowIR.Expr.CaseRawBool(Js.IR.LowIR.Atom.Vreg cond,
                        Js.IR.LowIR.Expr.LetPrim(nextIdx, Js.IR.LowIR.Primop.LowOp(Js.IR.Types.IAdd Js.IR.Types.W64), [Js.IR.LowIR.Atom.Vreg idx; Js.IR.LowIR.Atom.Lit 1L],
                            Js.IR.LowIR.Expr.LetHeapRecord(agg, tupleCtor, [Js.IR.LowIR.Atom.Lit (smi 111L); Js.IR.LowIR.Atom.Lit (smi 222L)],
                                openLow(tmp, Js.IR.LowIR.Primop.LowBuiltin "method_arr_push", [Js.IR.LowIR.Atom.Vreg arrReg; Js.IR.LowIR.Atom.Vreg agg],
                                    Js.IR.LowIR.Expr.LetAtom(idx, Js.IR.LowIR.Atom.Vreg nextIdx,
                                        Js.IR.LowIR.Expr.Goto loopLabel)))),
                        Js.IR.LowIR.Expr.LetAtom(tmp, Js.IR.LowIR.Atom.Vreg arrReg,
                            Js.IR.LowIR.Expr.Return(Js.IR.LowIR.Atom.Vreg tmp))))))

    let churnBody (labelName: string) (baseId: int) cont =
        let ci = ri baseId
        let cNext = ri (baseId + 1)
        let cCond = ri (baseId + 2)
        let cTrash = r (baseId + 3)
        let cDiscard = r (baseId + 4)
        Js.IR.LowIR.Expr.LetAtom(ci, Js.IR.LowIR.Atom.Lit 0L,
            Js.IR.LowIR.Expr.Label(labelName,
                Js.IR.LowIR.Expr.LetPrim(cCond, Js.IR.LowIR.Primop.LowOp(Js.IR.Types.ICmp(Js.IR.Types.W64, Js.IR.Types.Lt)), [Js.IR.LowIR.Atom.Vreg ci; Js.IR.LowIR.Atom.Lit 200L],
                    Js.IR.LowIR.Expr.CaseRawBool(Js.IR.LowIR.Atom.Vreg cCond,
                        Js.IR.LowIR.Expr.LetPrim(cNext, Js.IR.LowIR.Primop.LowOp(Js.IR.Types.IAdd Js.IR.Types.W64), [Js.IR.LowIR.Atom.Vreg ci; Js.IR.LowIR.Atom.Lit 1L],
                            Js.IR.LowIR.Expr.LetHeapRecord(cTrash, tupleCtor, [Js.IR.LowIR.Atom.Lit (smi 1L); Js.IR.LowIR.Atom.Lit (smi 2L)],
                                openLow(cDiscard, Js.IR.LowIR.Primop.LowBuiltin "arr_alloc", [Js.IR.LowIR.Atom.Lit (smi 16L)],
                                    Js.IR.LowIR.Expr.LetAtom(ci, Js.IR.LowIR.Atom.Vreg cNext,
                                        Js.IR.LowIR.Expr.Goto labelName)))),
                        cont))))

    let arr1 = r 0
    let arr2 = r 1
    let extra1 = r 2
    let extra2 = r 3
    let slots = r 4
    let strKey = r 5
    let sp1 = r 6
    let sp2 = r 7
    let ign1 = r 8
    let ign2 = r 9
    let len1 = ri 30
    let elem20 = r 31
    let field0 = ri 32
    let elem20b = r 33
    let field20b = ri 34
    let resPart = ri 35
    let resSum = ri 36

    let mainExpr =
        Js.IR.LowIR.Expr.LetJsNewArray(arr1, [],
            Js.IR.LowIR.Expr.LetJsNewArray(arr2, [],
                // Push 12 0x0003420A tuples into arr1 and arr2 using a helper function
                Js.IR.LowIR.Expr.Call(ign1, "push12", [Js.IR.LowIR.Atom.Vreg arr1],
                    Js.IR.LowIR.Expr.Call(ign2, "push12", [Js.IR.LowIR.Atom.Vreg arr2],
                        // Allocate a SlotsBlock (tag 12) for HashTable buckets too
                        openLow(slots, Js.IR.LowIR.Primop.LowBuiltin "heap_slots_alloc", [Js.IR.LowIR.Atom.Lit 16L],
                            // Churn GC so arr1, arr2, slots, and their 0x0003420A elements promote to old space
                            churnBody "churn_promote" 100 (
                                // Shrink both arr1 and arr2 from 12 down to 8 while slots 8..11 still hold 0x0003420A refs
                                openLow(sp1, Js.IR.LowIR.Primop.LowBuiltin "method_arr_splice", [Js.IR.LowIR.Atom.Vreg arr1; Js.IR.LowIR.Atom.Lit (smi 8L); Js.IR.LowIR.Atom.Lit (smi 4L)],
                                    openLow(sp2, Js.IR.LowIR.Primop.LowBuiltin "method_arr_splice", [Js.IR.LowIR.Atom.Vreg arr2; Js.IR.LowIR.Atom.Lit (smi 8L); Js.IR.LowIR.Atom.Lit (smi 4L)],
                                        Js.IR.LowIR.Expr.LetHeapRecord(extra1, tupleCtor, [Js.IR.LowIR.Atom.Lit (smi 555L); Js.IR.LowIR.Atom.Lit (smi 666L)],
                                            Js.IR.LowIR.Expr.LetHeapRecord(extra2, tupleCtor, [Js.IR.LowIR.Atom.Lit (smi 777L); Js.IR.LowIR.Atom.Lit (smi 888L)],
                                                // Relocate arr1 via obj_set_prop("20", extra1) and arr2 via arr_set(20, extra2)
                                                openLow(strKey, Js.IR.LowIR.Primop.LowBuiltin "to_string", [Js.IR.LowIR.Atom.Lit (smi 20L)],
                                                    openLow(ign1, Js.IR.LowIR.Primop.LowBuiltin "obj_set_prop", [Js.IR.LowIR.Atom.Vreg arr1; Js.IR.LowIR.Atom.Vreg strKey; Js.IR.LowIR.Atom.Vreg extra1],
                                                        openLow(ign2, Js.IR.LowIR.Primop.LowBuiltin "arr_set", [Js.IR.LowIR.Atom.Vreg arr2; Js.IR.LowIR.Atom.Lit (smi 20L); Js.IR.LowIR.Atom.Vreg extra2],
                                                            // Churn GC again so gcVerify walks old space across the forwarded arr1/arr2 stubs
                                                            churnBody "churn_verify" 200 (
                                                                openLow(len1, Js.IR.LowIR.Primop.LowBuiltin "arr_len_smi", [Js.IR.LowIR.Atom.Vreg arr1],
                                                                    openLow(elem20, Js.IR.LowIR.Primop.LowBuiltin "arr_get_index", [Js.IR.LowIR.Atom.Vreg arr1; Js.IR.LowIR.Atom.Lit 20L],
                                                                        Js.IR.LowIR.Expr.LetHeapLoad(field0, Js.IR.Types.W32, Js.IR.LowIR.Atom.Vreg elem20, Js.QuoteLang.TypedPtr.Offsets.FSharpAggregateData,
                                                                            openLow(elem20b, Js.IR.LowIR.Primop.LowBuiltin "arr_get_index", [Js.IR.LowIR.Atom.Vreg arr2; Js.IR.LowIR.Atom.Lit 20L],
                                                                                Js.IR.LowIR.Expr.LetHeapLoad(field20b, Js.IR.Types.W32, Js.IR.LowIR.Atom.Vreg elem20b, Js.QuoteLang.TypedPtr.Offsets.FSharpAggregateData,
                                                                                    Js.IR.LowIR.Expr.LetPrim(resPart, Js.IR.LowIR.Primop.LowOp(Js.IR.Types.IAdd Js.IR.Types.W64), [Js.IR.LowIR.Atom.Vreg len1; Js.IR.LowIR.Atom.Vreg field0],
                                                                                        Js.IR.LowIR.Expr.LetPrim(resSum, Js.IR.LowIR.Primop.LowOp(Js.IR.Types.IAdd Js.IR.Types.W64), [Js.IR.LowIR.Atom.Vreg resPart; Js.IR.LowIR.Atom.Vreg field20b],
                                                                                            Js.IR.LowIR.Expr.Return(Js.IR.LowIR.Atom.Vreg resSum))))))))))))))))))))))

    let pushFn : Js.IR.LowIR.FunDef =
        { Name = "push12"
          Params = [ r 0 ]
          ThisParam = false
          EnvParam = false
          DirectCallAbi = true
          Body = pushLoop (r 0) 12L }

    let prog : Js.IR.LowIR.Program =
        { Functions = [ pushFn ]
          Main = mainExpr }

    withGcVerifyAndStress (fun () ->
        try
            let gcBefore = Js.Runtime.Builtins.gcMinorCount()
            let func, _ = Js.Compile.Compile.compileLowProgramForTesting jit prog
            let actual = Js.Compile.Compile.runWithHeapNamed "cps-b72-t1-fsharp-old-space" func
            let expected = smi 21L + smi 555L + smi 777L
            if actual <> expected then
                failwithf "fsharpOldSpaceResizeArrayAndHashTableGcVerify: expected 0x%X, got 0x%X" expected actual
            let gcAfter = Js.Runtime.Builtins.gcMinorCount()
            if gcAfter - gcBefore < 3L then
                failwithf "fsharpOldSpaceResizeArrayAndHashTableGcVerify: expected >= 3 GCs, got %d" (gcAfter - gcBefore)
            let verifySlot, verifyVal = Js.Runtime.Builtins.gcVerifyFailure ()
            if verifySlot <> 0L || verifyVal <> 0L then
                failwithf "fsharpOldSpaceResizeArrayAndHashTableGcVerify: gc verify failed slot=%d val=%d" verifySlot verifyVal
        finally
            Js.Program.resetForNavigation())

// Batch 73 Track 1
let private vmHeaderAndLayoutInvariants (_: int) : unit =
    let assertEq (label: string) (expected: int64) (actual: int64) =
        if expected <> actual then
            failwithf "vmHeaderAndLayoutInvariants[%s]: expected 0x%X (%d), got 0x%X (%d)" label expected expected actual actual

    let moduleTag = Js.QuoteLang.TypedPtr.HeapTags.Number
    assertEq "tag.Number" (int64 Js.Value.Tagged.HeapTag.Number) moduleTag
    assertEq "tag.Number.IR" Js.IR.Types.HeapTag.Number Js.QuoteLang.TypedPtr.HeapTags.Number
    assertEq "tag.Number.Spec" Js.Runtime.SpecBuiltins.HeapTagI64.Number Js.QuoteLang.TypedPtr.HeapTags.Number
    assertEq "tag.String" (int64 Js.Value.Tagged.HeapTag.String) Js.QuoteLang.TypedPtr.HeapTags.String
    assertEq "tag.Object" (int64 Js.Value.Tagged.HeapTag.Object) Js.QuoteLang.TypedPtr.HeapTags.Object
    assertEq "tag.Function" (int64 Js.Value.Tagged.HeapTag.Function) Js.QuoteLang.TypedPtr.HeapTags.Function
    assertEq "tag.Array" (int64 Js.Value.Tagged.HeapTag.Array) Js.QuoteLang.TypedPtr.HeapTags.Array
    assertEq "tag.Symbol" (int64 Js.Value.Tagged.HeapTag.Symbol) Js.QuoteLang.TypedPtr.HeapTags.Symbol
    assertEq "tag.RegExp" (int64 Js.Value.Tagged.HeapTag.RegExp) Js.QuoteLang.TypedPtr.HeapTags.RegExp
    assertEq "tag.Forwarded" Js.IR.Types.HeapTag.Forwarded Js.QuoteLang.TypedPtr.HeapTags.Forwarded
    assertEq "tag.Forwarded.Spec" Js.Runtime.SpecBuiltins.HeapTagI64.Forwarded Js.QuoteLang.TypedPtr.HeapTags.Forwarded
    assertEq "tag.Props" Js.QuoteLang.TypedPtr.Offsets.PropsArrayTag Js.QuoteLang.TypedPtr.HeapTags.Props
    assertEq "tag.DynMap" Js.QuoteLang.TypedPtr.Offsets.DynMapTag Js.QuoteLang.TypedPtr.HeapTags.DynMap
    assertEq "tag.FSharpAggregate" (int64 Js.Value.Tagged.HeapTag.FSharpAggregate) Js.QuoteLang.TypedPtr.HeapTags.FSharpAggregate
    assertEq "tag.SlotsBlock" (int64 Js.Value.Tagged.HeapTag.SlotsBlock) Js.QuoteLang.TypedPtr.HeapTags.SlotsBlock
    assertEq "tag.BytesBlock" (int64 Js.Value.Tagged.HeapTag.BytesBlock) Js.QuoteLang.TypedPtr.HeapTags.BytesBlock

    // Struct-derived array layout offset invariants
    assertEq "arr.HeaderOffset"
        (int64 (System.Runtime.InteropServices.Marshal.OffsetOf<Js.QuoteLang.TypedPtr.JsArrayHeader>("Packed")))
        Js.QuoteLang.TypedPtr.Offsets.HeaderOffset
    assertEq "arr.CapOrCompanionOffset"
        (int64 (System.Runtime.InteropServices.Marshal.OffsetOf<Js.QuoteLang.TypedPtr.JsArrayHeader>("Companion")))
        Js.QuoteLang.TypedPtr.Offsets.CapOrCompanionOffset
    assertEq "arr.ElementsOffset"
        (int64 (System.Runtime.InteropServices.Marshal.SizeOf<Js.QuoteLang.TypedPtr.JsArrayHeader>()))
        Js.QuoteLang.TypedPtr.Offsets.ElementsOffset
    assertEq "arr.ArrayLength" Js.QuoteLang.TypedPtr.Offsets.HeaderOffset Js.QuoteLang.TypedPtr.Offsets.ArrayLength
    assertEq "arr.ArrayData" Js.QuoteLang.TypedPtr.Offsets.ElementsOffset Js.QuoteLang.TypedPtr.Offsets.ArrayData

    // Exact bit-pattern parity with legacy header encodings
    assertEq "hdr.number" 0x4200L Js.QuoteLang.TypedPtr.HeapHeader.numberHeader
    assertEq "hdr.objectTagMagic" 0x4202L (Js.QuoteLang.TypedPtr.HeapHeader.tagMagicWord Js.QuoteLang.TypedPtr.HeapTags.Object Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic)
    assertEq "hdr.smallArray0" 0x4204L (Js.QuoteLang.TypedPtr.HeapHeader.smallArrayHeader Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic 0L)
    assertEq "hdr.smallArrayRaw" 0x00054404L (Js.QuoteLang.TypedPtr.HeapHeader.smallArrayHeader Js.QuoteLang.TypedPtr.HeapHeader.RawPayloadMagic 5L)
    assertEq "hdr.largeArrayStd" 0xFFFF4204L (Js.QuoteLang.TypedPtr.HeapHeader.largeArrayHeader Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic)
    assertEq "hdr.largeArrayRaw" 0xFFFF4404L (Js.QuoteLang.TypedPtr.HeapHeader.largeArrayHeader Js.QuoteLang.TypedPtr.HeapHeader.RawPayloadMagic)
    assertEq "hdr.forwardingZero" 0x4207L (Js.QuoteLang.TypedPtr.HeapHeader.forwardingHeader Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic 0L)
    assertEq "hdr.forwardingCap24" 0x00184207L (Js.QuoteLang.TypedPtr.HeapHeader.forwardingHeader Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic 24L)
    assertEq "hdr.forwardingLarge" 0xFFFF4207L (Js.QuoteLang.TypedPtr.HeapHeader.forwardingHeader Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic Js.QuoteLang.TypedPtr.HeapHeader.LargeArrayLengthSentinel)
    assertEq "hdr.slotsBlock" 0x420CL Js.QuoteLang.TypedPtr.Offsets.SlotsBlockHeader
    assertEq "hdr.bytesBlock8" 0x080DL (Js.QuoteLang.TypedPtr.Offsets.bytesBlockHeader 8L)

    // Round-trip encode/decode across tags, magics, and boundary slot counts
    let tags = [| Js.QuoteLang.TypedPtr.HeapTags.Number; Js.QuoteLang.TypedPtr.HeapTags.Object; Js.QuoteLang.TypedPtr.HeapTags.Function; Js.QuoteLang.TypedPtr.HeapTags.Array; Js.QuoteLang.TypedPtr.HeapTags.Symbol; Js.QuoteLang.TypedPtr.HeapTags.Forwarded; Js.QuoteLang.TypedPtr.HeapTags.Props; Js.QuoteLang.TypedPtr.HeapTags.FSharpAggregate |]
    let magics = [| Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic; Js.QuoteLang.TypedPtr.HeapHeader.RuntimeMagic; Js.QuoteLang.TypedPtr.HeapHeader.RawPayloadMagic; Js.QuoteLang.TypedPtr.HeapHeader.WeakRecordMagic |]
    let slots = [| 0L; 1L; 4L; 24L; 65534L; 65535L |]
    for t in tags do
        for m in magics do
            for s in slots do
                let packed = Js.QuoteLang.TypedPtr.HeapHeader.packHeader t m s
                assertEq "rt.tag" t (Js.QuoteLang.TypedPtr.HeapHeader.tagOf packed)
                assertEq "rt.magic" m (Js.QuoteLang.TypedPtr.HeapHeader.magicOf packed)
                assertEq "rt.slotCount" s (Js.QuoteLang.TypedPtr.HeapHeader.slotCountOf packed)

    // Forwarding preserves explicit magic and capacity/slotCount
    for m in [| Js.QuoteLang.TypedPtr.HeapHeader.StandardMagic; Js.QuoteLang.TypedPtr.HeapHeader.RawPayloadMagic |] do
        for cap in [| 4L; 16L; 1024L; 65534L; Js.QuoteLang.TypedPtr.HeapHeader.LargeArrayLengthSentinel |] do
            let fwd = Js.QuoteLang.TypedPtr.HeapHeader.forwardingHeader m cap
            assertEq "fwd.tag" Js.QuoteLang.TypedPtr.HeapTags.Forwarded (Js.QuoteLang.TypedPtr.HeapHeader.tagOf fwd)
            assertEq "fwd.magic" m (Js.QuoteLang.TypedPtr.HeapHeader.magicOf fwd)
            assertEq "fwd.cap" cap (Js.QuoteLang.TypedPtr.HeapHeader.slotCountOf fwd)

    // Smi capacity encoding round-trip
    for cap in [| 0L; 1L; 4L; 16L; 65534L |] do
        let enc = Js.QuoteLang.TypedPtr.HeapHeader.smiCapacity cap
        assertEq "smiCap.tag" Js.QuoteLang.TypedPtr.HeapHeader.SmiTag (enc &&& 7L)
        assertEq "smiCap.val" cap (enc >>> Js.QuoteLang.TypedPtr.HeapHeader.SmiShift)

// Batch 74 Track 2
let private b74Track2ConformanceAndHotspotChecks (_depth: int) =
    let jit = Js.Program.ensureJitInitialized()
    let source = String.concat "\n" [
        "(function () {"
        "try {"
        "function assertEq(label, got, want) {"
        "  if (got !== want) throw new Error(label + ': got ' + String(got) + ', want ' + String(want));"
        "}"
        "// 1. Array literal string index reads (SuspendConformance: array-index-and-property-key-coercion, rest-and-arguments-element-method-call)"
        "var a = [10, 20, 30];"
        "assertEq('a[\"1\"]', a['1'], 20);"
        "assertEq('a[\"0\"]', a['0'], 10);"
        "assertEq('a[\"2\"]', a['2'], 30);"
        "assertEq('a[\"9\"]', a['9'], undefined);"
        "assertEq('a[\"01\"]', a['01'], undefined);"
        "function f(...r) { return r[0](2); }"
        "function g(...r) { var o = r; return o['1'](3); }"
        "function h(x) { return arguments['0'](4); }"
        "function t(...r) { return r['0']() === r; }"
        "assertEq('rest f', f(function (x) { return x + 1; }), 3);"
        "assertEq('rest g', g(0, function (x) { return x * 2; }), 6);"
        "assertEq('args h', h(function (x) { return x - 1; }), 3);"
        "assertEq('rest this', t(function () { return this; }), true);"
        "// Hole falls through to Array.prototype"
        "var sparse = [1, , 3];"
        "Array.prototype[1] = 99;"
        "try {"
        "  assertEq('sparse hole[\"1\"]', sparse['1'], 99);"
        "  assertEq('dense[\"1\"] shadows proto', a['1'], 20);"
        "} finally {"
        "  delete Array.prototype[1];"
        "}"
        "// Expando string key with non-canonical numeric prefix"
        "a['01'] = 'leading-zero';"
        "assertEq('a[\"01\"] expando', a['01'], 'leading-zero');"
        "assertEq('a[1] unchanged', a['1'], 20);"
        "// 2. parseFloat precision and exponent bounds (SuspendConformance: num-parse-detect)"
        "assertEq('parseFloat 0.30000000000000004', parseFloat('0.30000000000000004') === 0.30000000000000004, true);"
        "assertEq('parseFloat -0', 1 / parseFloat('-0'), -Infinity);"
        "assertEq('parseFloat -0.0e5', parseFloat('-0.0e5') === 0, true);"
        "assertEq('parseFloat 1e21', parseFloat('1e21'), 1e21);"
        "assertEq('parseFloat -.5', parseFloat('-.5'), -0.5);"
        "assertEq('parseFloat 1e999999999', parseFloat('1e999999999'), Infinity);"
        "assertEq('parseFloat -1e999999999', parseFloat('-1e999999999'), -Infinity);"
        "assertEq('parseFloat 1e-999999999', parseFloat('1e-999999999'), 0);"
        "assertEq('parseFloat 1e-999999999 neg', 1 / parseFloat('-1e-999999999'), -Infinity);"
        "assertEq('parseFloat 0x10', parseFloat('0x10'), 0);"
        "assertEq('parseFloat Infinity', parseFloat('Infinity'), Infinity);"
        "assertEq('parseFloat -Infinity', parseFloat('-Infinity'), -Infinity);"
        "assertEq('parseFloat NaN', isNaN(parseFloat('abc')), true);"
        "// 3. chainValidityCell stability & invalidation across sibling prototype chains"
        "function A() { this.x = 1; }"
        "function B() { this.y = 2; }"
        "var oa = new A();"
        "var ob = new B();"
        "function readMissing(o) { return o.__b74_missing; }"
        "for (var i = 0; i < 50; i++) {"
        "  assertEq('missing A', readMissing(oa), undefined);"
        "  assertEq('missing B', readMissing(ob), undefined);"
        "}"
        "A.prototype.__b74_missing = 'fromA';"
        "assertEq('shadow A', readMissing(oa), 'fromA');"
        "assertEq('still missing B', readMissing(ob), undefined);"
        "Object.prototype.__b74_missing = 'fromObj';"
        "try {"
        "  assertEq('A keeps own proto', readMissing(oa), 'fromA');"
        "  assertEq('B sees Object.prototype', readMissing(ob), 'fromObj');"
        "} finally {"
        "  delete A.prototype.__b74_missing;"
        "  delete Object.prototype.__b74_missing;"
        "}"
        "assertEq('after delete A', readMissing(oa), undefined);"
        "assertEq('after delete B', readMissing(ob), undefined);"
        "// 4. computed_string_dynmap_get_ic cache-first & direct prototype fallback"
        "var p = { inheritedKey: 42 };"
        "var child = Object.create(p);"
        "child.ownKey = 7;"
        "var nullObj = Object.create(null);"
        "nullObj.n = 11;"
        "var kOwn = 'ownKey';"
        "var kInh = 'inheritedKey';"
        "var kMiss = 'noSuchKey';"
        "for (var j = 0; j < 20; j++) {"
        "  assertEq('dyn own', child[kOwn], 7);"
        "  assertEq('dyn inh', child[kInh], 42);"
        "  assertEq('dyn miss', child[kMiss], undefined);"
        "  assertEq('dyn null own', nullObj['n'], 11);"
        "  assertEq('dyn null miss', nullObj[kMiss], undefined);"
        "}"
        "child[kInh] = 100;"
        "assertEq('dyn shadowed', child[kInh], 100);"
        "assertEq('dyn proto intact', p[kInh], 42);"
        "// 5. obj_get_prop_flags fast path on empty DynMap"
        "var em = { a: 1 };"
        "for (var m = 0; m < 45; m++) { em['d' + m] = m; }"
        "for (var m2 = 0; m2 < 45; m2++) { delete em['d' + m2]; }"
        "assertEq('empty dynmap has a', 'a' in em, true);"
        "assertEq('empty dynmap no d0', 'd0' in em, false);"
        "assertEq('empty dynmap hasOwn a', Object.prototype.hasOwnProperty.call(em, 'a'), true);"
        "assertEq('empty dynmap hasOwn d0', Object.prototype.hasOwnProperty.call(em, 'd0'), false);"
        "return 777;"
        "} catch (e) { console.log('JS ERR:', e && e.message ? e.message : String(e)); return -1; }"
        "})()"
    ]
    try
        let entry = Js.Compile.Compile.compilePageScript jit source
        let actual = Js.Compile.Compile.runWithHeapNamedWithoutCheckpoint "stack-js-b74-t2" entry
        let expected = uint32 (Js.Value.Tagged.mkSmi 777)
        if uint32 actual <> expected then
            failwithf "b74Track2ConformanceAndHotspotChecks: expected 777 (0x%08X), got 0x%016X" expected actual
        let verifySlot, verifyVal = Js.Runtime.Builtins.gcVerifyFailure ()
        if verifySlot <> 0L || verifyVal <> 0L then
            failwithf "b74Track2ConformanceAndHotspotChecks: gc verify failed slot=%d val=%d" verifySlot verifyVal
    finally
        Js.Program.resetForNavigation()

let private b75Track2RuntimeSpeedChecks (_stack: int) =
    let jit = Js.Program.ensureJitInitialized()
    let source = String.concat "\n" [
        "(function () {"
        "try {"
        "function assertEq(label, got, exp) {"
        "  if (got !== exp) throw new Error(label + ': got ' + String(got) + ' expected ' + String(exp));"
        "}"
        "// 1. Function companion (>8 props) and Function.prototype fast IC lookup"
        "function fc() { return 1; }"
        "fc.p0 = 0; fc.p1 = 1; fc.p2 = 2; fc.p3 = 3; fc.p4 = 4;"
        "fc.p5 = 5; fc.p6 = 6; fc.p7 = 7; fc.p8 = 8; fc.p9 = 9;"
        "Object.defineProperty(fc, 'acc', { get: function () { return this.p9 + 1; } });"
        "function readFn(f) { return f.p8 + f.p9 + f.acc; }"
        "function readFnProto(f) { return f.call; }"
        "function plainFn() { return 2; }"
        "for (var i = 0; i < 40; i++) {"
        "  assertEq('fn comp', readFn(fc), 27);"
        "  assertEq('fn proto plain', readFnProto(plainFn), Function.prototype.call);"
        "  assertEq('fn proto comp', readFnProto(fc), Function.prototype.call);"
        "}"
        "Function.prototype.__b75_proto = 'ok';"
        "try {"
        "  assertEq('fn proto mut', plainFn.__b75_proto, 'ok');"
        "  assertEq('fn comp proto mut', fc.__b75_proto, 'ok');"
        "} finally {"
        "  delete Function.prototype.__b75_proto;"
        "}"
        "assertEq('fn proto del', plainFn.__b75_proto, undefined);"
        "assertEq('Promise.resolve type', typeof Promise.resolve, 'function');"
        "// 2. Array companion (>8 props), array/string computed numeric keys, and pre-sized Array/join"
        "var ac = [10, 20, 30];"
        "ac.e0 = 1; ac.e1 = 2; ac.e2 = 3; ac.e3 = 4; ac.e4 = 5;"
        "ac.e5 = 6; ac.e6 = 7; ac.e7 = 8; ac.e8 = 9; ac.e9 = 10;"
        "function readArrExp(a) { return a.e9; }"
        "for (var j = 0; j < 40; j++) {"
        "  assertEq('arr comp >8', readArrExp(ac), 10);"
        "  assertEq('arr slice', typeof ac.slice, 'function');"
        "}"
        "var k0 = '0'; var k1 = '1'; var k2 = '2'; var k01 = '01';"
        "ac[k01] = 'noncanon';"
        "var s = 'abcdef';"
        "var sparse = [1, , 3];"
        "for (var k = 0; k < 30; k++) {"
        "  assertEq('arr[k0]', ac[k0], 10);"
        "  assertEq('arr[k1]', ac[k1], 20);"
        "  assertEq('arr[k01]', ac[k01], 'noncanon');"
        "  assertEq('sparse[k1]', sparse[k1], undefined);"
        "  assertEq('str[k0]', s[k0], 'a');"
        "  assertEq('str[k2]', s[k2], 'c');"
        "  assertEq('str[k01]', s[k01], undefined);"
        "}"
        "assertEq('Array ctor args', new Array('a', 'b', 'c').join('-'), 'a-b-c');"
        "assertEq('Array.of', Array.of(4, 5, 6).join(':'), '4:5:6');"
        "assertEq('join objects', [{ toString: function () { return 'x'; } }, null, undefined, 7].join(','), 'x,,,7');"
        "assertEq('join array-like', Array.prototype.join.call({ length: 3, 0: 'p', 2: 'q' }, '-'), 'p--q');"
        "// 3. obj_set_inherited / obj_set_strict_reason / obj_get_prop_flags empty & dynmap paths"
        "var base = { x: 1 };"
        "var sub = Object.create(base);"
        "sub.y = 2;"
        "assertEq('empty flags', Object.prototype.hasOwnProperty.call({}, 'nope'), false);"
        "assertEq('sub write new', (sub.z = 3), 3);"
        "assertEq('sub z', sub.z, 3);"
        "Object.defineProperty(base, 'ro', { value: 9, writable: false });"
        "var strictThrew = false;"
        "try { (function () { 'use strict'; sub.ro = 10; })(); } catch (e) { strictThrew = true; }"
        "assertEq('strict ro threw', strictThrew, true);"
        "assertEq('ro unchanged', sub.ro, 9);"
        "// Empty dynmap on prototype must still allow fast writes"
        "var dp = {};"
        "for (var m = 0; m < 40; m++) { dp['k' + m] = m; }"
        "for (var m2 = 0; m2 < 40; m2++) { delete dp['k' + m2]; }"
        "var dc = Object.create(dp);"
        "dc.val = 55;"
        "assertEq('empty dynmap proto write', dc.val, 55);"
        "// 4. GC Cheney fastWalk over strings, numbers, small/large arrays, dynMaps, typed arrays, closures"
        "var keep = [];"
        "var big = new Array(2000);"
        "for (var bi = 0; bi < 2000; bi++) { big[bi] = { id: bi, txt: 'item_' + bi, num: bi + 0.5 }; }"
        "var ta = new Uint8Array(128);"
        "for (var ti = 0; ti < 128; ti++) { ta[ti] = ti; }"
        "var dm = {};"
        "for (var di = 0; di < 64; di++) { dm['dyn_' + di] = 'v' + di; }"
        "var captured = 'alive';"
        "var clo = function () { return captured; };"
        "keep.push(big, ta, dm, clo);"
        "// Force nursery churn"
        "for (var gi = 0; gi < 400; gi++) {"
        "  var tmp = { a: 's' + gi, b: [gi, gi + 1, gi + 2], c: gi + 0.25 };"
        "  if (gi === 200) keep.push(tmp);"
        "}"
        "assertEq('gc big', big[1999].id, 1999);"
        "assertEq('gc big txt', big[1234].txt, 'item_1234');"
        "assertEq('gc big num', big[10].num, 10.5);"
        "assertEq('gc ta', ta[127], 127);"
        "assertEq('gc dm', dm['dyn_63'], 'v63');"
        "assertEq('gc clo', clo(), 'alive');"
        "return 888;"
        "} catch (e) { console.log('JS ERR:', e && e.message ? e.message : String(e)); return -1; }"
        "})()"
    ]
    try
        let entry = Js.Compile.Compile.compilePageScript jit source
        let actual = Js.Compile.Compile.runWithHeapNamedWithoutCheckpoint "stack-js-b75-t2" entry
        let expected = uint32 (Js.Value.Tagged.mkSmi 888)
        if uint32 actual <> expected then
            failwithf "b75Track2RuntimeSpeedChecks: expected 888 (0x%08X), got 0x%016X" expected actual
        let verifySlot, verifyVal = Js.Runtime.Builtins.gcVerifyFailure ()
        if verifySlot <> 0L || verifyVal <> 0L then
            failwithf "b75Track2RuntimeSpeedChecks: gc verify failed slot=%d val=%d" verifySlot verifyVal
    finally
        Js.Program.resetForNavigation()

let private b76Track2Checks (_stack: int) =
    let jit = Js.Program.ensureJitInitialized()
    let source = String.concat "\n" [
        "(function () {"
        "try {"
        "function assertEq(label, got, exp) {"
        "  if (got !== exp) throw new Error(label + ': got ' + String(got) + ' expected ' + String(exp));"
        "}"
        "// 1. Object.create(null) negative IC caching & invalidation"
        "var n1 = Object.create(null);"
        "n1.a = 1;"
        "var n2 = Object.create(null);"
        "n2.a = 2;"
        "function readNullMissing(o) { return o.__b76_missing; }"
        "for (var i = 0; i < 40; i++) {"
        "  assertEq('null miss 1', readNullMissing(n1), undefined);"
        "  assertEq('null miss 2', readNullMissing(n2), undefined);"
        "}"
        "n1.__b76_missing = 'added';"
        "assertEq('null after add', readNullMissing(n1), 'added');"
        "assertEq('null sibling still miss', readNullMissing(n2), undefined);"
        "delete n1.__b76_missing;"
        "assertEq('null after delete', readNullMissing(n1), undefined);"
        "var nProto = { __b76_missing: 'fromSetProto' };"
        "Object.setPrototypeOf(n2, nProto);"
        "assertEq('null after setPrototypeOf', readNullMissing(n2), 'fromSetProto');"
        "// 2. Empty dynMap on receiver & prototype (grow then delete all)"
        "var ep = { base: 10 };"
        "for (var m = 0; m < 45; m++) { ep['k' + m] = m; }"
        "for (var m2 = 0; m2 < 45; m2++) { delete ep['k' + m2]; }"
        "var ec = Object.create(ep);"
        "for (var m3 = 0; m3 < 45; m3++) { ec['c' + m3] = m3; }"
        "for (var m4 = 0; m4 < 45; m4++) { delete ec['c' + m4]; }"
        "function readEcBase(o) { return o.base; }"
        "function readEcMiss(o) { return o.__b76_ec_miss; }"
        "for (var ei = 0; ei < 30; ei++) {"
        "  assertEq('empty dyn base', readEcBase(ec), 10);"
        "  assertEq('empty dyn miss', readEcMiss(ec), undefined);"
        "}"
        "ep.__b76_ec_miss = 'revived';"
        "assertEq('empty dyn proto revived', readEcMiss(ec), 'revived');"
        "ec.__b76_ec_miss = 'shadow';"
        "assertEq('empty dyn own shadow', readEcMiss(ec), 'shadow');"
        "// 3. Function companion non-shadowing read falls through to Function.prototype"
        "function fnComp() { return 42; }"
        "fnComp.extra = 99;"
        "function readFnCall(f) { return f.call; }"
        "function readFnApply(f) { return f.apply; }"
        "for (var fi = 0; fi < 30; fi++) {"
        "  assertEq('fnComp.call', readFnCall(fnComp), Function.prototype.call);"
        "  assertEq('fnComp.apply', readFnApply(fnComp), Function.prototype.apply);"
        "}"
        "fnComp.call = 'shadowCall';"
        "assertEq('fnComp shadowed call', readFnCall(fnComp), 'shadowCall');"
        "delete fnComp.call;"
        "assertEq('fnComp unshadowed call', readFnCall(fnComp), Function.prototype.call);"
        "Function.prototype.__b76_fn_proto = 'ok';"
        "try {"
        "  assertEq('fnComp new proto prop', fnComp.__b76_fn_proto, 'ok');"
        "} finally {"
        "  delete Function.prototype.__b76_fn_proto;"
        "}"
        "// 4. computed_string_dynmap_get_ic direct prototype path for String & Array"
        "var kUpper = 'toUpperCase';"
        "var kSlice = 'slice';"
        "var kPush = 'push';"
        "var kProto = '__proto__';"
        "var kMiss = '__b76_comp_miss';"
        "var s = 'hello';"
        "var arr = [1, 2, 3];"
        "var arrExp = [4, 5];"
        "arrExp.custom = 77;"
        "for (var ci = 0; ci < 30; ci++) {"
        "  assertEq('str[toUpperCase]', s[kUpper], String.prototype.toUpperCase);"
        "  assertEq('str[miss]', s[kMiss], undefined);"
        "  assertEq('str getPrototypeOf', Object.getPrototypeOf(s), String.prototype);"
        "  assertEq('arr[slice]', arr[kSlice], Array.prototype.slice);"
        "  assertEq('arr[push]', arr[kPush], Array.prototype.push);"
        "  assertEq('arr[miss]', arr[kMiss], undefined);"
        "  assertEq('arr[__proto__]', arr[kProto], Array.prototype);"
        "  assertEq('arrExp[custom]', arrExp['custom'], 77);"
        "}"
        "var arrSubProto = Object.create(Array.prototype);"
        "arrSubProto.customTag = 'sub';"
        "var arrSub = [7];"
        "Object.setPrototypeOf(arrSub, arrSubProto);"
        "assertEq('arrSub[customTag]', arrSub['customTag'], 'sub');"
        "// 5. String.prototype.replace / replaceAll / split fast paths"
        "var src = 'alpha-beta-gamma';"
        "assertEq('replace no-match', src.replace(/zzz/, 'X'), src);"
        "assertEq('replace global no-match', src.replace(/zzz/g, 'X'), src);"
        "assertEq('replace single', src.replace(/beta/, 'BETA'), 'alpha-BETA-gamma');"
        "assertEq('replace single start', 'foo-bar'.replace(/^foo/, 'baz'), 'baz-bar');"
        "assertEq('replace single end', 'foo-bar'.replace(/bar$/, 'qux'), 'foo-qux');"
        "assertEq('replace global', 'a1b2c3'.replace(/[0-9]/g, '#'), 'a#b#c#');"
        "assertEq('replace cb', 'x=10,y=20'.replace(/([xy])=(\\d+)/g, function (m, k, v, pos, whole) {"
        "  return k + ':' + (Number(v) + 1) + '@' + pos + '/' + whole.length;"
        "}), 'x:11@0/9,y:21@5/9');"
        "assertEq('replaceAll no-match', src.replaceAll('zzz', 'X'), src);"
        "assertEq('replaceAll match', 'a-b-c'.replaceAll('-', '+'), 'a+b+c');"
        "var sp0 = 'hello'.split();"
        "assertEq('split no-arg len', sp0.length, 1);"
        "assertEq('split no-arg 0', sp0[0], 'hello');"
        "var spu = 'hello'.split(undefined);"
        "assertEq('split undef len', spu.length, 1);"
        "assertEq('split undef 0', spu[0], 'hello');"
        "assertEq('split comma', 'a,b,c'.split(',').join('|'), 'a|b|c');"
        "// 6. GC small-object inline copy/scan & null-proto negative cache survival"
        "var surv = [];"
        "for (var gi = 0; gi < 600; gi++) {"
        "  var o8 = { v: gi };"
        "  var nObj = Object.create(null);"
        "  nObj.x = gi + 0.5;"
        "  var sStr = 'k' + gi;"
        "  surv.push(o8, nObj, sStr);"
        "  if (gi % 5 === 0) assertEq('gc null miss', readNullMissing(nObj), undefined);"
        "}"
        "assertEq('gc surv obj', surv[0].v, 0);"
        "assertEq('gc surv null', surv[1].x, 0.5);"
        "assertEq('gc surv str', surv[2], 'k0');"
        "assertEq('gc surv last', surv[surv.length - 3].v, 599);"
        "assertEq('gc null miss post', readNullMissing(n1), undefined);"
        "// 7. Function companion proto fast path must respect Object.setPrototypeOf(__proto__)"
        "function FnProtoA(){} FnProtoA.apply = function(){ return this === FnProtoB ? 'static' : 'bad'; };"
        "function FnProtoB(){}"
        "var fnProtoBefore = typeof FnProtoB.apply;"
        "Object.setPrototypeOf(FnProtoB, FnProtoA);"
        "assertEq('fn static proto apply', fnProtoBefore + ':' + FnProtoB.apply(), 'function:static');"
        "return 999;"
        "} catch (e) { console.log('JS ERR:', e && e.message ? e.message : String(e)); return -1; }"
        "})()"
    ]
    try
        let entry = Js.Compile.Compile.compilePageScript jit source
        let actual = Js.Compile.Compile.runWithHeapNamedWithoutCheckpoint "stack-js-b76-t2" entry
        let expected = uint32 (Js.Value.Tagged.mkSmi 999)
        if uint32 actual <> expected then
            failwithf "b76Track2Checks: expected 999 (0x%08X), got 0x%016X" expected actual
        let verifySlot, verifyVal = Js.Runtime.Builtins.gcVerifyFailure ()
        if verifySlot <> 0L || verifyVal <> 0L then
            failwithf "b76Track2Checks: gc verify failed slot=%d val=%d" verifySlot verifyVal
    finally
        Js.Program.resetForNavigation()

let private b77Track2Checks (_stack: int) =
    let jit = Js.Program.ensureJitInitialized()
    let source = String.concat "\n" [
        "(function() {"
        "try {"
        "function assertEq(label, got, exp) {"
        "  if (!Object.is(got, exp)) {"
        "    console.log('FAIL ' + label + ': got=' + String(got) + ' exp=' + String(exp));"
        "    throw new Error('assertEq failed: ' + label);"
        "  }"
        "}"
        "// 1. IEEE-754 modulo / js_mod_slow edge cases"
        "assertEq('5 % 0 isNaN', Number.isNaN(5 % 0), true);"
        "assertEq('isNaN(5 % 0)', isNaN(5 % 0), true);"
        "assertEq('-5 % 0', Number.isNaN((-5) % 0), true);"
        "assertEq('0 % 0', Number.isNaN(0 % 0), true);"
        "assertEq('-0 % 0', Number.isNaN((-0) % 0), true);"
        "assertEq('5 % -0', Number.isNaN(5 % (-0)), true);"
        "assertEq('Inf % 2', Number.isNaN(Infinity % 2), true);"
        "assertEq('-Inf % 2', Number.isNaN((-Infinity) % 2), true);"
        "assertEq('Inf % Inf', Number.isNaN(Infinity % Infinity), true);"
        "assertEq('NaN % 2', Number.isNaN(NaN % 2), true);"
        "assertEq('2 % NaN', Number.isNaN(2 % NaN), true);"
        "assertEq('5 % Inf', 5 % Infinity, 5);"
        "assertEq('-5 % -Inf', (-5) % (-Infinity), -5);"
        "assertEq('-0 % 5', (-0) % 5, -0);"
        "assertEq('-0 % -5', (-0) % (-5), -0);"
        "assertEq('-4 % 2', (-4) % 2, -0);"
        "assertEq('4 % 2', 4 % 2, 0);"
        "assertEq('-4 % -2', (-4) % (-2), -0);"
        "assertEq('-5 % 2', (-5) % 2, -1);"
        "assertEq('5 % -2', 5 % (-2), 1);"
        "assertEq('str 5 % 0', Number.isNaN('5' % '0'), true);"
        "assertEq('5 % null', Number.isNaN(5 % null), true);"
        "assertEq('undef % 5', Number.isNaN(undefined % 5), true);"
        "assertEq('obj % 0', Number.isNaN({ valueOf: function(){ return 5; } } % 0), true);"
        "assertEq('huge 1e30 % 3', Math.abs((1e30 % 3) - 1) < 1e-12, true);"
        "assertEq('subnormal eq', 5e-324 % 5e-324, 0);"
        "var negZeroNum = -0.0;"
        "var posZeroDiv = 0.0;"
        "assertEq('f64 -0 % 5', negZeroNum % 5.0, -0);"
        "assertEq('f64 5 % 0', Number.isNaN(5.0 % posZeroDiv), true);"
        "assertEq('f64 5.5 % 2.0', 5.5 % 2.0, 1.5);"
        "// Verify exact fmod on non-dyadic decimal operands"
        "assertEq('exact 0.5 % 0.2', (0.5 % 0.2) === 0.5 - 2 * 0.2, true);"
        "assertEq('exact 10.5 % 0.1', (10.5 % 0.1) < 0.1 && (10.5 % 0.1) > 0, true);"
        "// 2. String.prototype.split(sep, limit) per ES2024 §22.1.3.23"
        "assertEq('split limit 0', 'a,b,c'.split(',', 0).length, 0);"
        "assertEq('split limit 1', 'a,b,c'.split(',', 1).join('|'), 'a');"
        "assertEq('split limit 2', 'a,b,c'.split(',', 2).join('|'), 'a|b');"
        "assertEq('split limit 3', 'a,b,c'.split(',', 3).join('|'), 'a|b|c');"
        "assertEq('split limit 4', 'a,b,c'.split(',', 4).join('|'), 'a|b|c');"
        "assertEq('split limit -1', 'a,b,c'.split(',', -1).join('|'), 'a|b|c');"
        "assertEq('split limit 2^32', 'a,b,c'.split(',', 4294967296).length, 0);"
        "assertEq('split limit 2^32+2', 'a,b,c'.split(',', 4294967298).join('|'), 'a|b');"
        "assertEq('split limit 1.9', 'a,b,c'.split(',', 1.9).join('|'), 'a');"
        "assertEq('split limit undef', 'a,b,c'.split(',', undefined).join('|'), 'a|b|c');"
        "assertEq('split limit null', 'a,b,c'.split(',', null).length, 0);"
        "assertEq('split limit NaN', 'a,b,c'.split(',', NaN).length, 0);"
        "assertEq('split limit Inf', 'a,b,c'.split(',', Infinity).length, 0);"
        "assertEq('split limit -Inf', 'a,b,c'.split(',', -Infinity).length, 0);"
        "assertEq('split empty sep limit 0', 'abc'.split('', 0).length, 0);"
        "assertEq('split empty sep limit 2', 'abc'.split('', 2).join('|'), 'a|b');"
        "assertEq('split no-arg limit 0', 'abc'.split(undefined, 0).length, 0);"
        "assertEq('split undef limit 1', 'abc'.split(undefined, 1).join('|'), 'abc');"
        "assertEq('split regex limit 0', 'a,b,c'.split(/,/, 0).length, 0);"
        "assertEq('split regex limit 2', 'a,b,c'.split(/,/, 2).join('|'), 'a|b');"
        "assertEq('split regex cap limit 2', 'a1b2c'.split(/(\\d)/, 2).join('|'), 'a|1');"
        "assertEq('split regex cap limit 3', 'a1b2c'.split(/(\\d)/, 3).join('|'), 'a|1|b');"
        "var orderLog = '';"
        "var sepObj = { toString: function(){ orderLog += 'S'; return ','; } };"
        "var limObj = { valueOf: function(){ orderLog += 'L'; return 0; } };"
        "var spOrder = 'a,b,c'.split(sepObj, limObj);"
        "assertEq('split side-effect len', spOrder.length, 0);"
        "assertEq('split side-effect order', orderLog, 'LS');"
        "var orderLog2 = '';"
        "var limObj2 = { valueOf: function(){ orderLog2 += 'L'; return 2; } };"
        "var sepObj2 = { toString: function(){ orderLog2 += 'S'; return ','; } };"
        "var spOrder2 = 'a,b,c'.split(sepObj2, limObj2);"
        "assertEq('split side-effect2 val', spOrder2.join('|'), 'a|b');"
        "assertEq('split side-effect2 order', orderLog2, 'LS');"
        "// 3. String primitive __proto__ (dot, literal computed, dynamic computed)"
        "function readStrProtoDot(s){ return s.__proto__; }"
        "function readStrProtoBracket(s){ return s['__proto__']; }"
        "function readStrProtoDyn(s, k){ return s[k]; }"
        "var kProto = '__proto__';"
        "for (var si = 0; si < 32; si++) {"
        "  var sv = (si & 1) ? 'hello' : '';"
        "  assertEq('str.__proto__', readStrProtoDot(sv), String.prototype);"
        "  assertEq('str[__proto__]', readStrProtoBracket(sv), String.prototype);"
        "  assertEq('str[kProto]', readStrProtoDyn(sv, kProto), String.prototype);"
        "}"
        "assertEq('lit.__proto__', 'hello'.__proto__, String.prototype);"
        "assertEq('lit[__proto__]', 'hello'['__proto__'], String.prototype);"
        "// 4. Negative IC caching & invalidation for String, Array, Function"
        "function readStrMiss(s){ return s.__b77_miss_s; }"
        "function readArrMiss(a){ return a.__b77_miss_a; }"
        "function readFnMiss(f){ return f.__b77_miss_f; }"
        "function dummyFn(){}"
        "var arrTest = [1, 2, 3];"
        "for (var mi = 0; mi < 32; mi++) {"
        "  assertEq('str miss pre', readStrMiss('abc'), undefined);"
        "  assertEq('arr miss pre', readArrMiss(arrTest), undefined);"
        "  assertEq('fn miss pre', readFnMiss(dummyFn), undefined);"
        "}"
        "String.prototype.__b77_miss_s = 's_ok';"
        "Array.prototype.__b77_miss_a = 'a_ok';"
        "Function.prototype.__b77_miss_f = 'f_ok';"
        "try {"
        "  assertEq('str miss inv', readStrMiss('abc'), 's_ok');"
        "  assertEq('arr miss inv', readArrMiss(arrTest), 'a_ok');"
        "  assertEq('fn miss inv', readFnMiss(dummyFn), 'f_ok');"
        "} finally {"
        "  delete String.prototype.__b77_miss_s;"
        "  delete Array.prototype.__b77_miss_a;"
        "  delete Function.prototype.__b77_miss_f;"
        "}"
        "assertEq('str miss post', readStrMiss('abc'), undefined);"
        "assertEq('arr miss post', readArrMiss(arrTest), undefined);"
        "assertEq('fn miss post', readFnMiss(dummyFn), undefined);"
        "// 5. ProtoBaseShape non-poisoning under {} transitions & dynmap writes + GC"
        "var emptyProto = {};"
        "var childOfEmpty = Object.create(emptyProto);"
        "function readEmptyChild(o){ return o.__b77_ep; }"
        "for (var ei = 0; ei < 32; ei++) {"
        "  assertEq('ep miss pre', readEmptyChild(childOfEmpty), undefined);"
        "}"
        "var holder = [];"
        "for (var oi = 0; oi < 200; oi++) {"
        "  var plain = {};"
        "  plain.a = oi;"
        "  plain['dyn_' + oi] = oi + 1;"
        "  holder.push(plain);"
        "}"
        "assertEq('ep miss after {}', readEmptyChild(childOfEmpty), undefined);"
        "emptyProto.__b77_ep = 42;"
        "assertEq('ep hit after write', readEmptyChild(childOfEmpty), 42);"
        "delete emptyProto.__b77_ep;"
        "assertEq('ep miss after del', readEmptyChild(childOfEmpty), undefined);"
        "return 777;"
        "} catch (e) { console.log('JS ERR:', e && e.message ? e.message : String(e)); return -1; }"
        "})()"
    ]
    try
        let entry = Js.Compile.Compile.compilePageScript jit source
        let actual = Js.Compile.Compile.runWithHeapNamedWithoutCheckpoint "stack-js-b77-t2" entry
        let expected = uint32 (Js.Value.Tagged.mkSmi 777)
        if uint32 actual <> expected then
            failwithf "b77Track2Checks: expected 777 (0x%08X), got 0x%016X" expected actual
        let verifySlot, verifyVal = Js.Runtime.Builtins.gcVerifyFailure ()
        if verifySlot <> 0L || verifyVal <> 0L then
            failwithf "b77Track2Checks: gc verify failed slot=%d val=%d" verifySlot verifyVal
    finally
        Js.Program.resetForNavigation()

let private b78Track2Checks (_stack: int) =
    let jit = Js.Program.ensureJitInitialized()
    let source = String.concat "\n" [
        "(function(){"
        "try {"
        "function assertEq(label, got, exp){"
        "  if (got !== exp) throw new Error(label + ': got=' + String(got) + ' exp=' + String(exp));"
        "}"
        "// 1. Object.create(emptyProto) inherited/negative ICs stay hot across {} transitions & direct {} dynmap writes"
        "var ep = {};"
        "var childEp = Object.create(ep);"
        "function readEpMiss(o){ return o.__b78_ep_miss; }"
        "function readEpToString(o){ return o.toString; }"
        "for (var i = 0; i < 16; i++) {"
        "  assertEq('ep miss pre', readEpMiss(childEp), undefined);"
        "  assertEq('ep toString pre', readEpToString(childEp), Object.prototype.toString);"
        "}"
        "// Two-hop empty {} prototype chain"
        "var pA = {};"
        "var pB = Object.create(pA);"
        "var cAB = Object.create(pB);"
        "function readAB(o){ return o.__b78_ab; }"
        "for (var j = 0; j < 16; j++) {"
        "  assertEq('ab miss pre', readAB(cAB), undefined);"
        "}"
        "// Thrash ProtoBaseShape with ordinary {} named transitions AND direct {} dynmap writes"
        "var trash = [];"
        "for (var t = 0; t < 200; t++) {"
        "  var a = {};"
        "  a.x = t;"
        "  a['d_' + t] = t + 1;"
        "  var b = {};"
        "  b['direct_' + t] = t + 2;"
        "  trash.push(a);"
        "  trash.push(b);"
        "}"
        "var baseEp = 0;"
        "for (var k = 0; k < 200; k++) {"
        "  assertEq('ep miss hot', readEpMiss(childEp), undefined);"
        "  assertEq('ep toString hot', readEpToString(childEp), Object.prototype.toString);"
        "  assertEq('ab miss hot', readAB(cAB), undefined);"
        "  baseEp += (readEpMiss(childEp) === undefined ? 1 : 0);"
        "}"
        "assertEq('ep loop count', baseEp, 200);"
        "// Mutating the actual empty prototype MUST invalidate immediately"
        "ep.__b78_ep_miss = 42;"
        "assertEq('ep named write inv', readEpMiss(childEp), 42);"
        "delete ep.__b78_ep_miss;"
        "assertEq('ep delete inv', readEpMiss(childEp), undefined);"
        "var dk = '__b78_ep_miss';"
        "ep[dk] = 99;"
        "assertEq('ep dyn write inv', readEpMiss(childEp), 99);"
        "delete ep[dk];"
        "assertEq('ep dyn delete inv', readEpMiss(childEp), undefined);"
        "// Mutating outer hop of 2-hop chain MUST invalidate"
        "pA.__b78_ab = 123;"
        "assertEq('ab outer write inv', readAB(cAB), 123);"
        "delete pA.__b78_ab;"
        "assertEq('ab outer delete inv', readAB(cAB), undefined);"
        "// 2. Function prototype chain (Object.prototype.toString / hasOwnProperty) & computed fn[k]"
        "function sampleFn(){ return 1; }"
        "function readFnToString(f){ return f.toString; }"
        "function readFnHasOwn(f){ return f.hasOwnProperty; }"
        "function readFnComputed(f, k){ return f[k]; }"
        "for (var fi = 0; fi < 64; fi++) {"
        "  assertEq('fn toString', readFnToString(sampleFn), Function.prototype.toString);"
        "  assertEq('fn hasOwnProperty', readFnHasOwn(sampleFn), Object.prototype.hasOwnProperty);"
        "  assertEq('fn[toString]', readFnComputed(sampleFn, 'toString'), Function.prototype.toString);"
        "  assertEq('fn[hasOwnProperty]', readFnComputed(sampleFn, 'hasOwnProperty'), Object.prototype.hasOwnProperty);"
        "  assertEq('fn[name]', readFnComputed(sampleFn, 'name'), 'sampleFn');"
        "  assertEq('fn[length]', readFnComputed(sampleFn, 'length'), 0);"
        "  assertEq('fn[__b78_fn_miss]', readFnComputed(sampleFn, '__b78_fn_miss'), undefined);"
        "}"
        "assertEq('Promise.resolve computed', readFnComputed(Promise, 'resolve'), Promise.resolve);"
        "sampleFn.toString = 'shadowed';"
        "assertEq('fn toString shadowed', readFnToString(sampleFn), 'shadowed');"
        "delete sampleFn.toString;"
        "assertEq('fn toString unshadowed', readFnToString(sampleFn), Function.prototype.toString);"
        "// 3. Out-of-bounds numeric computed reads on Array/String respect prototype"
        "var arr = [10, 20];"
        "var str = 'hi';"
        "function readIdx(x, idx){ return x[idx]; }"
        "for (var ai = 0; ai < 32; ai++) {"
        "  assertEq('arr oob', readIdx(arr, '50'), undefined);"
        "  assertEq('str oob', readIdx(str, '50'), undefined);"
        "}"
        "Array.prototype[50] = 'ap50';"
        "try {"
        "  assertEq('arr oob proto', readIdx(arr, '50'), 'ap50');"
        "} finally {"
        "  delete Array.prototype[50];"
        "}"
        "assertEq('arr oob post', readIdx(arr, '50'), undefined);"
        "// 4. objGetPropFlags / in / hasOwnProperty with empty-after-delete dynmap & non-ordinary objects"
        "var dObj = {};"
        "var key1 = 'b78_dyn_1';"
        "dObj[key1] = 77;"
        "assertEq('dyn has pre', Object.prototype.hasOwnProperty.call(dObj, key1), true);"
        "assertEq('dyn in pre', key1 in dObj, true);"
        "delete dObj[key1];"
        "assertEq('dyn has post del', Object.prototype.hasOwnProperty.call(dObj, key1), false);"
        "assertEq('dyn in post del', key1 in dObj, false);"
        "// Re-populate and force allocation pressure across GC"
        "dObj['b78_dyn_live'] = 555;"
        "var gcKeep = [];"
        "for (var gi = 0; gi < 400; gi++) gcKeep.push({ v: gi, s: 'str_' + gi });"
        "assertEq('dyn has post gc', Object.prototype.hasOwnProperty.call(dObj, 'b78_dyn_live'), true);"
        "assertEq('dyn in post gc', 'b78_dyn_live' in dObj, true);"
        "assertEq('arr has no comp', Object.prototype.hasOwnProperty.call(arr, 'notThere'), false);"
        "assertEq('fn has no comp', Object.prototype.hasOwnProperty.call(sampleFn, 'notThere'), false);"
        "return 788;"
        "} catch (e) { console.log('JS ERR:', e && e.message ? e.message : String(e)); return -1; }"
        "})()"
    ]
    let warmCheckSource = String.concat "\n" [
        "(function(){"
        "var ep = {};"
        "var child = Object.create(ep);"
        "function readMiss(o){ return o.__b78_hot_miss; }"
        "function readProto(o){ return o.toString; }"
        "var sum = 0;"
        "for (var i = 0; i < 400; i++) {"
        "  if (readMiss(child) === undefined) sum++;"
        "  if (readProto(child) === Object.prototype.toString) sum++;"
        "}"
        "var sink = [];"
        "for (var t = 0; t < 100; t++) {"
        "  var plain = {};"
        "  plain.a = t;"
        "  plain['k_' + t] = t;"
        "  sink.push(plain);"
        "}"
        "for (var j = 0; j < 400; j++) {"
        "  if (readMiss(child) === undefined) sum++;"
        "  if (readProto(child) === Object.prototype.toString) sum++;"
        "}"
        "return sum;"
        "})()"
    ]
    try
        let entry = Js.Compile.Compile.compilePageScript jit source
        let actual = Js.Compile.Compile.runWithHeapNamedWithoutCheckpoint "stack-js-b78-t2" entry
        let expected = uint32 (Js.Value.Tagged.mkSmi 788)
        if uint32 actual <> expected then
            failwithf "b78Track2Checks: expected 788 (0x%08X), got 0x%016X" expected actual
        let verifySlot, verifyVal = Js.Runtime.Builtins.gcVerifyFailure ()
        if verifySlot <> 0L || verifyVal <> 0L then
            failwithf "b78Track2Checks: gc verify failed slot=%d val=%d" verifySlot verifyVal
    finally
        Js.Program.resetForNavigation()
    // Second sub-check: assert Object.create(proto) inherited & negative ICs stay hot
    // (do not revert to hundreds of icSlowGet misses / protoShapeHits) across {} thrashing.
    let savedPerf = System.Runtime.InteropServices.Marshal.ReadInt64(nativeint Js.Runtime.Builtins.builtinPerfEnabledAddr)
    try
        System.Runtime.InteropServices.Marshal.WriteInt64(nativeint Js.Runtime.Builtins.builtinPerfEnabledAddr, 1L)
        let before = Js.Runtime.Builtins.readBuiltinPerfCounters()
        let entry = Js.Compile.Compile.compilePageScript jit warmCheckSource
        let actual = Js.Compile.Compile.runWithHeapNamedWithoutCheckpoint "stack-js-b78-t2-hot" entry
        let after = Js.Runtime.Builtins.readBuiltinPerfCounters()
        let expected = uint32 (Js.Value.Tagged.mkSmi 1600)
        if uint32 actual <> expected then
            failwithf "b78Track2Checks (hot): expected 1600 (0x%08X), got 0x%016X" expected actual
        let deltaMissing = after.IcSlowMissing - before.IcSlowMissing
        let deltaProtoHit = after.IcSlowProtoShapeHit - before.IcSlowProtoShapeHit
        if deltaMissing > 32L then
            failwithf "b78Track2Checks (hot): negative IC poisoned by {} writes (deltaMissing=%d)" deltaMissing
        if deltaProtoHit > 32L then
            failwithf "b78Track2Checks (hot): inherited IC poisoned by {} writes (deltaProtoHit=%d)" deltaProtoHit
        let verifySlot, verifyVal = Js.Runtime.Builtins.gcVerifyFailure ()
        if verifySlot <> 0L || verifyVal <> 0L then
            failwithf "b78Track2Checks (hot): gc verify failed slot=%d val=%d" verifySlot verifyVal
    finally
        System.Runtime.InteropServices.Marshal.WriteInt64(nativeint Js.Runtime.Builtins.builtinPerfEnabledAddr, savedPerf)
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
      "js-regex-class-octal-and-symbol-wrapper", regexClassOctalAndSymbolWrapper
      "js-old-space-array-relocate-gc-verify", jsOldSpaceArrayAndDynMapGcVerify
      "fsharp-old-space-resize-hashtable-dynmap-gc-verify", fsharpOldSpaceResizeArrayAndHashTableGcVerify
      "vm-header-and-layout-invariants", vmHeaderAndLayoutInvariants
      "b74-t2-conformance-and-hotspots", b74Track2ConformanceAndHotspotChecks
      "b75-t2-runtime-speed", b75Track2RuntimeSpeedChecks
      "b76-t2-missing-nonord-gc-speed", b76Track2Checks
      "b77-t2-conformance-and-ic-speed", b77Track2Checks
      "b78-t2-protobase-ic-and-speed", b78Track2Checks ]
