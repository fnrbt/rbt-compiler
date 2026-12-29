module TestCps.JsTierStackChecks

open System
open System.IO
open System.Runtime.InteropServices
open Js.Compile.JsIR
module B4 = Js.Compile.BaselineV4
module HL = Js.IR.HighLang
module Tier = Js.Compile.JsIRToHL
module Engine = Js.Compile.Compile

let private expect label ok = if not ok then failwith label
let private smi n = (int64 n <<< 3) ||| 1L
// JS values occupy the low 32 bits. In particular a negative Smi loaded
// from a value slot need not be sign-extended in its 64-bit return register.
let private expectNumber label expected (actual: int64) =
    let bits = uint32 (Js.Value.Tagged.mkSmi expected)
    if uint32 actual <> bits then
        failwithf "%s: expected %d (0x%08X), got 0x%016X" label expected bits actual
let private num n = ELiteral(LNumber(float n))
let private call f args = ECall(f,None,args,Plain,false)
let private fn id parameters body : FuncDef =
    { FuncId = id; Name = None; InferredName = None; SelfBinding = None; CalleeBinding = None; Kind = Ordinary
      Parameters = parameters; RestParameter = None; Body = body; PrologueLength = 0; IsStrict = true
      IsArrow = false; IsMethod = false
      FormalLength = parameters.Length; SourceId = -1; SourceStart = 0; SourceEnd = 0 }
let private script body : Program =
    { Kind = Script; IsStrict = true; ScriptLexicalDecls = []; SyntheticLocals = []; Body = body }

let private compileAndRun label program =
    let jit = Js.Program.ensureJitInitialized()
    let result = B4.compileProgramWithOptions jit B4.defaultCompileOptions program
    expect "baseline emitted an unsupported word" (result.UnsupportedCount = 0)
    printfn "  completed eager BaselineV4 layouts and emission (%s)" label
    let addr = jit.WriteCodeWithSites(result.Code,result.Sites)
    let entry = Marshal.GetDelegateForFunctionPointer<Engine.CompiledFuncWithHeap>(addr)
    Engine.runWithHeapNamedWithoutCheckpoint label entry

// Only the child parameter shadows x. The rest parameter is a captured heap
// value (not a caller-frame alias). A finalizer overrides the pending return.
let private capturedRest depth =
    let mutable e = EVar "x"
    for _ = 1 to depth do e <- EBinary(Js.Lang.Ast.Sub,e,num 1)
    let length = ERead(EVar "r",Named "length",false)
    let inner = fn 2 ["x"] [SReturn(Some(EBinary(Js.Lang.Ast.Add,e,length)))]
    let invoke n = SReturn(Some(call (EVar "child") [num n]))
    let outer = { fn 1 ["x"] [SFunctionDecl("child",inner); STry([invoke 13],None,Some [invoke 23])] with RestParameter = Some "r" }
    let program = script [SExpr(call (EFunction outer) [num 80; num 11; num 12])]
    let children = Traversal.collectChildFunctions program.Body
    expect "child function leaked through scope" (children.Length = 1 && children.Head.FuncId = 1)
    let count = Analysis.stmtListNodeCount program.Body
    expect "wrong JSIR occurrence count" (count = 21 + 2*depth)
    expectNumber "capture, rest, or finally" (25-depth) (compileAndRun "stack-baseline-capture" program)

// Every function is compiled eagerly, but the guest calls just the outermost
// one. Thus a JS execution-stack limit cannot masquerade as a compiler failure.
let private eagerFunctions depth =
    let mutable child = fn depth [] [SReturn(Some(num 1))]
    for i = depth-1 downto 1 do
        child <- fn i [] [SExpr(EFunction child); SReturn(Some(num (i+10)))]
    let expected = if depth = 1 then 1 else 11
    expectNumber "outer function entry" expected (compileAndRun "stack-baseline-functions" (script [SExpr(call (EFunction child) [])]))

// The promoted front end must bind all nonliteral operands from left to
// right and the array must read the corresponding unique saved values.
let private wideTier depth =
    let name i = if i % 2 = 0 then "even" else "odd"
    let values = List.init depth (fun i -> EVar(name i))
    let source = fn 41 ["even";"odd"] [SReturn(Some(EArray values))]
    match Tier.tryCompileTierFunction source with
    | Error why -> failwith why
    | Ok (program,_) ->
        match program.Main with
        | HL.LetRec([_,_,_,HL.Let([ret],array,HL.Return [HL.Var returned])],_) when ret = returned ->
            let saved = ResizeArray<Js.IR.Ident.Ident>()
            let mutable node = array
            for i = 0 to depth-1 do
                match node with
                | HL.Let([tmp],HL.Var input,body) when input.Name = name i ->
                    saved.Add tmp
                    node <- body
                | _ -> failwithf "wrong operand binding at %d" i
            match node with
            | HL.JsNewArray items ->
                expect "wrong operand count" (items.Length = depth)
                items |> List.iteri (fun i -> function HL.Var v when v = saved.[i] -> () | _ -> failwithf "wrong operand %d" i)
            | _ -> failwith "missing tier array"
        | _ -> failwith "wrong tier function/return shape"

// Independently built DAGs compare by structure. A direct method call must
// use the saved receiver in its getter, whereas different bases need separate
// target and receiver evaluations. Hashing the IR structurally here defeats
// the purpose of testing this path.
let private receiverDags depth =
    let make start =
        let mutable expr = EVar start
        for _ = 1 to depth do expr <- ECall(ERead(expr,Named "step",false),Some expr,[],Method,false)
        expr
    let left = make "x"
    let mutable count = 1
    for _ = 1 to depth do count <- 2*count + 2
    expect "lost method receiver occurrences" (Analysis.exprNodeCount left = count)
    let check start same =
        let receiver = make start
        let call = ECall(ERead(left,Named "end",false),Some receiver,[],Method,false)
        match Tier.tryCompileTierFunction (fn 5 ["x";"y"] [SReturn(Some call)]) with
        | Error why -> failwith why
        | Ok (m,_) ->
            match m.Main with
            | HL.LetRec([_,_,_,HL.Let(_,HL.Let([id],_,HL.Let(_,HL.JsPropGet(HL.Var refId,"end"),_)),_)],_) ->
                expect "wrong method receiver binding" (same && id = refId)
            | HL.LetRec([_,_,_,HL.Let(_,HL.Let(_,HL.JsPropGet(_,"end"),_),_)],_) ->
                expect "equal method receiver evaluated twice" (not same)
            | _ -> failwith "unexpected call lowering"
    check "x" true
    check "y" false

let private shapeDump depth =
    let mutable e = EVar "start"
    for _ = 1 to depth do e <- ERead(e,Named "p",false)
    let expected n leaf = String.replicate n "Read(" + leaf + String.replicate n ".p,false)"
    expect "JSIR dump depth boundary" (Pretty.exprShape depth e = expected depth "...")
    expect "deep JSIR statement dump" (Pretty.stmtShape (depth+2) (SExpr e) = "Expr("+expected depth "Var(start)"+")")

let private environment pairs f =
    let old = pairs |> List.map (fun (name,_) -> name, Environment.GetEnvironmentVariable name)
    try
        for name,value in pairs do Environment.SetEnvironmentVariable(name,value)
        f()
    finally
        for name,value in old do Environment.SetEnvironmentVariable(name,value)

let private captureTierTrace () =
    let old = Console.Error
    use captured = new StringWriter()
    try
        Console.SetError captured
        B4.reportEnteredPageTiers()
    finally Console.SetError old
    captured.ToString()

// Observe the witness written by native optimized code, not just compilation
// or publication of an entry. These are integration witnesses; wideTier and
// the direct B4 inputs above separately exercise ordinary-stack pass bodies.
let private promoted backedge depth =
    let jit = Js.Program.ensureJitInitialized()
    let spine = String.replicate depth "-1"
    let source,result =
        if backedge then "function worker(x){for(var i=0;i<4;i++){x=x+3;}return x"+spine+";}worker(30)",42-depth
        else "function worker(x){return x"+spine+";}worker(10);worker(20);worker(30)",30-depth
    let options = ["JS_HOT_CALL",(if backedge then "0" else "1"); "JS_HOT_BACKEDGE",(if backedge then "1" else "0")
                   "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0"]
    environment options (fun () ->
        let entry = Engine.compilePageScript jit source
        let actual = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-tier" entry
        let trace = captureTierTrace ()
        let expected = if backedge then "[tier-enter] backedge FuncId=1 " else "[tier-enter] call FuncId=1 "
        expect "expected optimized entry never ran" (trace.Contains(expected,StringComparison.Ordinal))
        expectNumber "promoted result" result actual)

let private promotedEquality _depth =
    let jit = Js.Program.ensureJitInitialized()
    let source = """
function compare(x,a,b) {
    return (x == null ? 1 : 0) + (null != x ? 2 : 0) +
           (void 0 == x ? 4 : 0) + (x != void 0 ? 8 : 0) +
           ((a & 255) == (b & 255) ? 16 : 0) + ((a & 255) != (b & 255) ? 32 : 0);
}
function logical(a,b) {
    return [(a == b) && ++calls, (a != b) || ++calls];
}
function ordered(o) {
    var before = o.x;
    return [(o.x < o.next) && 'taken', (o.x < o.next) || 'other',
            (o.next, o.x === before + 3) ? o.x : -1];
}
var calls = 0, conversions = 0;
compare(0,0,0);
ordered({x:0, next:1});
var observed = ordered({x:5, get next(){ return ++this.x; }});
logical(1,2);
var obj = { valueOf: function() { throw 1; } };
var equal = logical({valueOf:function(){ ++conversions; return '1'; }},1);
var different = logical(-1,1);
// 3 = equal, 0 = unequal, in value and branch position; -1 = the two disagree.
function loose(a,b) {
    var eq = a == b, ne = a != b, taken = 0;
    if (a == b) taken += 1;
    if (a != b) taken += 0; else taken += 2;
    return eq === !ne && taken === (eq ? 3 : 0) ? taken : -1;
}
function both(a,b,want) { return loose(a,b) === want && loose(b,a) === want; }
function allPairs(pairs,want) {
    for (var i = 0; i < pairs.length; i++)
        if (!both(pairs[i][0], pairs[i][1], want)) return false;
    return true;
}
function numericStrings() {
    var zeros = '';
    for (var i = 0; i < 350; i++) zeros += '0';
    return allPairs([[1.14,'1.14'], [-1.14,'-1.14'], [1.14,'114e-2'], [1.14,'1.1400000000000000000'],
                     [0.015,'.015'], [0.14,'.14'], [1.4142135623730951,'1.4142135623730951'],
                     [1,'0.' + zeros + '1e351'], [1.5,'0.' + zeros + '15e351'],
                     [0,'1e-324'], [5e-324,'5e-324'], [0,'-0.0'],
                     [1.7976931348623157e308,'1.7976931348623157e308'], [-1.7976931348623157e308,'-1.7976931348623157e308'],
                     [Infinity,'1.7976931348623159e308'], [-Infinity,'-1e309'], [1e23,'1e23'],
                     [5e-324,'3e-324'], [0,'2e-324'], [2.225073858507201e-308,'2.225073858507201e-308'],
                     [2.2250738585072014e-308,'2.2250738585072014e-308'],
                     [9007199254740992,'9007199254740993.' + zeros], [9007199254740996,'9007199254740995.' + zeros],
                     [9007199254740994,'9007199254740993.' + zeros + zeros + zeros + '1']], 3) &&
           allPairs([[1.7976931348623157e308,'1.7976931348623155e308'], [1.7976931348623157e308,'1.7976931348623159e308'],
                     [5e-324,'2e-324']], 0) &&
           allPairs([[1.14,'1.15'], [1,'(1)'], [0,'5e-324'], [1,'0.' + zeros + '1e350']], 0) &&
           allPairs([[1.5,'1.5'], [1,'1'], [-7,' -7\n'], [0,''], [0,' \t '], [-0,'0'], [0,'-0'],
                     [0.5,'.5'], [5,'5.'], [100,'1e2'], [100,'1E+2'], [0.015,'1.5e-2'], [16,'0x10'],
                     [2.5,'\u00a02.5\u00a0'], [0,'0e9999'], [0,'1e-99999999999999999999'],
                     [Infinity,'1e99999999999999999999'], [-Infinity,'-Infinity '],
                     [1e20,'100000000000000000000'], [true,'1.0'], [false,'0']], 3) &&
           allPairs([[1.5,'1.25'], [1,'1.5'], [1,'1x'], [1.5,'1.5x'], [1.5,'1.5.'], [1,'1 2'],
                     [1,'1e'], [1,'1e+'], [10,'1e+-1'], [10,'1e1+'], [1,'--1'], [0,'.'], [0,'+'],
                     [16,'0x10g'], [Infinity,'Infinityx'], [NaN,'NaN'], [NaN,'1'], [true,'2'],
                     ['1.5','1.50'], [null,'0'], [undefined,'']], 0);
}
function grownAliases() {
    var a = [], twin = [], holder = {ref:a}, list = [a], captured = a;
    var read = function() { return captured; };
    var o = {valueOf:function(){ throw 1; }}, objectHolder = {ref:o};
    for (var i = 0; i < 40; i++) {
        a.push(i); twin.push(i); o['p' + i] = i;
        if (!both(a, holder.ref, 3) || !both(list[0], a, 3) || !both(read(), a, 3) ||
            !both(o, objectHolder.ref, 3) || !both(a, twin, 0) || !both(o, a, 0)) return false;
    }
    return both(a, holder.ref, 3) && both(list[0], a, 3) && both(read(), holder.ref, 3) &&
           both(read(), list[0], 3) && both(o, objectHolder.ref, 3) &&
           both(a, twin, 0) && both(holder.ref, twin, 0) && both(o, a, 0) && both(holder.ref, null, 0);
}
(numericStrings() && grownAliases() && compare(null,257,1) === 21 && compare(undefined,0,255) === 37 &&
 compare(obj,0,0) === 26 && compare(false,0,1) === 42 &&
 compare('',1,1) === 26 && compare(NaN,1,0) === 42 &&
 equal[0] === 1 && equal[1] === 2 && conversions === 2 &&
 different[0] === false && different[1] === true && calls === 2 &&
 observed[0] === 'taken' && observed[1] === true && observed[2] === 8) ? 1 : 0
"""
    environment ["JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","0"; "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0"] (fun () ->
        let entry = Engine.compilePageScript jit source
        let result = Engine.runWithHeapNamedWithoutCheckpoint "tier-equality" entry
        let trace = captureTierTrace ()
        expect "comparison did not tier up" (trace.Contains("[tier-enter] call FuncId=1 ", StringComparison.Ordinal))
        expect "ordered comparison did not tier up" (trace.Contains("[tier-enter] call FuncId=3 ", StringComparison.Ordinal))
        expectNumber "nullish equality without coercion and masked integer comparisons" 1 result)

let private promotedReceiver _depth =
    let jit = Js.Program.ensureJitInitialized()
    let source = """
function receiver() { return this; }
var obj = { read: receiver }, arr = [], fn = function() {};
obj.read();
var boxed = receiver.call(7);
(obj.read() === obj && receiver.call(arr) === arr && receiver.call(fn) === fn &&
 receiver.call(null) === globalThis && receiver() === globalThis &&
 typeof boxed === 'object' && boxed.valueOf() === 7 &&
 receiver.call('abc').valueOf() === 'abc' && receiver.call(false).valueOf() === false) ? 1 : 0
"""
    environment ["JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","0"; "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0"] (fun () ->
        let entry = Engine.compilePageScript jit source
        let result = Engine.runWithHeapNamedWithoutCheckpoint "tier-receiver" entry
        expect "receiver did not tier up" ((captureTierTrace ()).Contains("[tier-enter] call FuncId=1 ", StringComparison.Ordinal))
        expectNumber "sloppy receiver identity and boxing" 1 result)

// Verify EObject lowering in tiered IR preserves computed-key evaluation order
// and binds conditional property values so HLToCore never sees control flow in
// value position.
let private objectTierOperands _depth =
    let obj =
        EObject [
            Computed(EVar "k"), ESequence [ EAssign(EVar "k", ELiteral(LString "bad")); num 42 ]
            Named "c", EConditional(EBinary(Js.Lang.Ast.Gt, EVar "x", num 0), num 10, num 20)
        ]
    let source = fn 42 ["k"; "x"] [ SReturn(Some obj) ]
    match Tier.tryCompileTierFunction source with
    | Error why -> failwith why
    | Ok (program, _) ->
        match program.Main with
        | HL.LetRec([_,_,_,HL.Let([ret],HL.Let([objId],HL.SemanticBuiltin(b,_),HL.Seq(firstWrite,HL.Seq(secondWrite,HL.Var objRet))),HL.Return [HL.Var returned])],_)
            when ret = returned && b.Name = "obj_create_default" && objId = objRet ->
            match firstWrite with
            | HL.Let([kTmp], HL.Var kVar, HL.Let([vTmp], HL.Seq _, HL.JsPropSetDyn(HL.Var target, HL.Var kRef, HL.Var vRef)))
                when kVar.Name = "k" && target = objId && kRef = kTmp && vRef = vTmp -> ()
            | _ -> failwith "unexpected computed property lowering in EObject"
            match secondWrite with
            | HL.Let([vTmp], HL.IfTaggedBool _, HL.Let([_], HL.SemanticBuiltin(b2, [HL.Var target; HL.Lit(HL.LString "c"); HL.Var vRef]), HL.Var _))
                when b2.Name = "obj_define_own_data_by_name" && target = objId && vRef = vTmp -> ()
            | _ -> failwith "unexpected named conditional property lowering in EObject"
        | _ -> failwith "unexpected EObject tier lowering shape"

// Verify page-script tiering invalidates cleanly across navigations (both call
// and backedge tiers) and respects the JS_HOT_TIER=0 killswitch.
let private multiNavigation depth =
    let jit = Js.Program.ensureJitInitialized()
    let spine = String.replicate depth "-1"
    try
        let nav1Options = ["JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","0"; "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0"]
        environment nav1Options (fun () ->
            let source = "function worker(x){var o={a:x,b:x>0?x+1:0};return o.b"+spine+";}worker(10);worker(20);worker(30)"
            let entry = Engine.compilePageScript jit source
            let actual = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-nav-1" entry
            let trace = captureTierTrace ()
            expect "nav1 expected call tier entry" (trace.Contains("[tier-enter] call FuncId=1 ",StringComparison.Ordinal))
            expectNumber "nav1 result" (31-depth) actual)
        Js.Program.resetForNavigation()
        expect "nav1 tier witnesses survived navigation reset" (captureTierTrace () = "")

        let nav2Options = ["JS_HOT_CALL","0"; "JS_HOT_BACKEDGE","1"; "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0"]
        environment nav2Options (fun () ->
            let source = "function worker(x){for(var i=0;i<4;i++){x=x+3;}return {v:x}.v"+spine+";}worker(30)"
            let entry = Engine.compilePageScript jit source
            let actual = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-nav-2" entry
            let trace = captureTierTrace ()
            expect "nav2 expected backedge tier entry" (trace.Contains("[tier-enter] backedge FuncId=1 ",StringComparison.Ordinal))
            expectNumber "nav2 result" (42-depth) actual)
        Js.Program.resetForNavigation()
        expect "nav2 tier witnesses survived navigation reset" (captureTierTrace () = "")

        let nav3Options = ["JS_HOT_TIER","0"; "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","1"; "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0"]
        environment nav3Options (fun () ->
            let source = "function worker(x){return x"+spine+";}worker(10);worker(20);worker(30)"
            let entry = Engine.compilePageScript jit source
            let actual = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-nav-3" entry
            let trace = captureTierTrace ()
            expect "JS_HOT_TIER=0 killswitch did not disable page tiering" (not (trace.Contains("[tier-enter]",StringComparison.Ordinal)))
            expectNumber "nav3 killswitch result" (30-depth) actual)
    finally
        Js.Program.resetForNavigation()

let private suspended depth =
    let jit = Js.Program.ensureJitInitialized()
    let source = "var closed=0;function* gen(x){try{yield x;return x"+String.replicate depth "-1"+";}finally{closed=9;}}var it=gen(21);var first=it.next().value;var last=it.next().value;first+last+closed"
    let entry = Engine.compilePageScript jit source
    expectNumber "saved operand, resume, or finally" (51-depth) (Engine.runWithHeapNamedWithoutCheckpoint "stack-baseline-resume" entry)

// SWith is not produced by the current parser. As a supported JsIR input it
// still needs the complete lookup chain, innermost first, for all three uses.
let private withChain depth =
    let mutable body = [SExpr(EAssign(EVar "w",EVar "r")); SExpr(call (EVar "f") [])]
    for i = depth downto 1 do body <- [SWith(num i,body)]
    let result = Tier.compileProgram (script body)
    let mutable cursor = match result.Main with HL.Let(_,_,b) -> b | _ -> failwith "missing this"
    let mutable lookup = []
    for i = 1 to depth do
        match cursor with
        | HL.Seq(HL.Let([obj],HL.Lit(HL.LFloat n),inner),_) when n = float i ->
            lookup <- obj :: lookup
            cursor <- inner
        | _ -> failwithf "wrong with scope %d" i
    let chain check root =
        let mutable e = root
        for id in lookup do
            match e with
            | HL.IfTaggedBool(_,found,rest) when check id found -> e <- rest
            | _ -> failwith "wrong lexical lookup order"
        e
    let read name id = function HL.JsPropGet(HL.Var v,k) -> v = id && k = name | _ -> false
    match cursor with
    | HL.Seq(HL.Let([value],r,w),HL.Seq(HL.Let(_,f,HL.Let(_,receiver,_)),_)) ->
        match chain (read "r") r, chain (read "f") f with
        | HL.JsPropGet(_,"r"), HL.JsPropGet(_,"f") -> ()
        | _ -> failwith "lost global fallback"
        chain (fun id -> function HL.JsPropSet(HL.Var v,"w",HL.Var rhs) -> id = v && rhs = value | _ -> false) w |> ignore
        chain (fun id -> function HL.Var v -> id = v | _ -> false) receiver |> ignore
    | _ -> failwith "lost with assignment or call"

let private icSeed depth =
    Js.Program.ensureJitInitialized() |> ignore
    let registry = Js.Object.Shape.ShapeRegistry()
    let read n = HL.JsPropGet(HL.Lit HL.LNull,n)
    let nested = HL.Lambda(HL.Params.plain [],None,read "unseeded")
    let mutable tree = HL.Try(read "body",[7,[],read "catch"],Some (read "all"))
    for i = depth downto 1 do tree <- HL.Seq(HL.Const(int64 i), tree)
    let initial = Js.Compile.IcSlots.getICSlotCount()
    let result = Js.Compile.HlIcSeed.seedModule registry { HL.Main = HL.Loop(HL.Seq(nested, tree)) }
    match result.Main with
    | HL.Loop(HL.Seq(fn,e)) ->
        expect "rewrote a read inside a lambda" (obj.ReferenceEquals(fn,nested))
        let mutable cursor = e
        for i = 1 to depth do
            match cursor with
            | HL.Seq(HL.Lit(HL.LInt n),tail) when n = int64 i -> cursor <- tail
            | _ -> failwith "reordered IC-seeded sequence"
        match cursor with
        | HL.Try(HL.ICGet(_,body,ba),[7,[],HL.ICGet(_,handler,ha)],Some(HL.ICGet(_,last,la))) ->
            let hash = Js.Runtime.Builtins.hashPropertyName
            expect "IC metadata/name order" (handler = hash "catch" && body = hash "body" && last = hash "all" && ha < ba && ba < la)
        | _ -> failwith "missing protected/handler ICs"
    | _ -> failwith "missing seeded loop"
    expect "wrong number of IC allocations" (Js.Compile.IcSlots.getICSlotCount() = initial + 3L)

let private compilerThread depth =
    let jit = Js.Program.ensureJitInitialized()
    let caller = Environment.CurrentManagedThreadId
    let mutable observed = -1
    let observer : Js.IR.Linearity.ProgramPass =
        { Name = "js-caller-thread"; Run = fun p -> observed <- Environment.CurrentManagedThreadId; p }
    let mutable body = HL.Const(smi 42)
    for i = 1 to depth do body <- HL.Seq(HL.Const(smi i),body)
    let old = Js.IR.Linearity.packProgramPasses
    try
        Js.IR.Linearity.packProgramPasses <- old @ [observer]
        let backend = Js.Asm.Backend.current ()
        let addr = Engine.compileIRToMachineCode backend jit body
        expect "JS compilation not performed on caller's thread" (caller = observed)
        let entry = Marshal.GetDelegateForFunctionPointer<Engine.CompiledFuncWithHeap>(addr)
        expectNumber "compiled IR result" 42 (Engine.runWithHeapNamedWithoutCheckpoint "stack-js-thread" entry)
    finally Js.IR.Linearity.packProgramPasses <- old

let private runTieredPageScript label options source =
    let jit = Js.Program.ensureJitInitialized()
    environment options (fun () ->
        let entry = Engine.compilePageScript jit source
        let actual = Engine.runWithHeapNamedWithoutCheckpoint label entry
        let trace = captureTierTrace ()
        actual, trace)

let private switchTier depth =
    let spine = String.replicate depth "-1"
    try
        let options = ["JS_BASELINE_V4","1"; "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","0"
                       "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0"]
        let source =
            "function classify(x){var acc=0;switch(x){case 1:acc=10;break;case 2:acc=20;case 3:acc=acc+5;break;default:acc=7;}return acc"+spine+";}classify(1)+classify(2)+classify(3)+classify(99)"
        let actual, trace = runTieredPageScript "stack-js-tier-switch" options source
        expect "switchTier expected call tier entry" (trace.Contains("[tier-enter] call FuncId=1 ",StringComparison.Ordinal))
        expectNumber "switchTier result" (47-4*depth) actual
    finally
        Js.Program.resetForNavigation()

let private tryCatchFinallyTier depth =
    let spine = String.replicate depth "-1"
    try
        let options = ["JS_BASELINE_V4","1"; "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","0"
                       "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0"]
        let source =
            "function runTry(x){var out=0;try{try{if(x<0)throw 5;out=x;}finally{out=out+10;}}catch(e){out=out+e;}return out"+spine+";}runTry(1)+runTry(2)+runTry(-1)"
        let actual, trace = runTieredPageScript "stack-js-tier-try" options source
        expect "tryCatchFinallyTier expected call tier entry" (trace.Contains("[tier-enter] call FuncId=1 ",StringComparison.Ordinal))
        expectNumber "tryCatchFinallyTier result" (38-3*depth) actual
    finally
        Js.Program.resetForNavigation()

let private forOfTier depth =
    let spine = String.replicate depth "-1"
    try
        let options = ["JS_BASELINE_V4","1"; "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","0"
                       "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0"]
        let source =
            "function sumArray(xs){var total=0;for(var v of xs){if(v<0)continue;total=total+v;}return total"+spine+";}sumArray([1,-2,3])+sumArray([4,5])+sumArray([6,7])"
        let actual, trace = runTieredPageScript "stack-js-tier-forof" options source
        expect "forOfTier expected call tier entry" (trace.Contains("[tier-enter] call FuncId=1 ",StringComparison.Ordinal))
        expectNumber "forOfTier result" (26-3*depth) actual
    finally
        Js.Program.resetForNavigation()

let private allowedGlobalsTier depth =
    let spine = String.replicate depth "-1"
    try
        let options = ["JS_BASELINE_V4","1"; "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","0"
                       "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0"]
        let source =
            "function helper(v){return v*2;}function useGlobals(x){var missingCaught=0;var typeofOk=(typeof noSuchGlobalXYZ==='undefined')?1:0;var undefOk=(undefined===void 0&&globalThis!==undefined)?1:0;try{return noSuchGlobalXYZ;}catch(e){if(e instanceof ReferenceError&&e.name==='ReferenceError')missingCaught=1;}return Math.max(helper(x),5)+typeofOk+undefOk+missingCaught"+spine+";}useGlobals(1)+useGlobals(4)+useGlobals(5)"
        let actual, trace = runTieredPageScript "stack-js-tier-globals" options source
        expect "allowedGlobalsTier expected helper tier entry" (trace.Contains("[tier-enter] call FuncId=1 ",StringComparison.Ordinal))
        expect "allowedGlobalsTier expected useGlobals tier entry" (trace.Contains("[tier-enter] call FuncId=2 ",StringComparison.Ordinal))
        expectNumber "allowedGlobalsTier result" (32-3*depth) actual
    finally
        Js.Program.resetForNavigation()

let private globalLexicalInvalidation depth =
    let spine = String.replicate depth "-1"
    try
        let options = ["JS_BASELINE_V4","1"; "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","0"
                       "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0"]
        let s1 = "function readDyn(){return (typeof dynLetGlobal==='undefined'?1:dynLetGlobal)"+spine+";}readDyn()+readDyn()+readDyn()"
        let r1, t1 = runTieredPageScript "stack-js-tier-lex-1" options s1
        expect "globalLexicalInvalidation expected tier entry on script 1" (t1.Contains("[tier-enter] call FuncId=1 ",StringComparison.Ordinal))
        expectNumber "globalLexicalInvalidation script 1 result" (3-3*depth) r1

        let s2 = "let dynLetGlobal=77;readDyn()"
        let r2, _ = runTieredPageScript "stack-js-tier-lex-2" options s2
        expectNumber "globalLexicalInvalidation script 2 de-tiered result" (77-depth) r2

        let s3 = "function readDyn2(){return dynLetGlobal"+spine+";}readDyn2()+readDyn2()+readDyn2()"
        let r3, t3 = runTieredPageScript "stack-js-tier-lex-3" options s3
        expect "globalLexicalInvalidation script 3 must not tier runtime global lexical" (not (t3.Contains("[tier-enter]",StringComparison.Ordinal)))
        expectNumber "globalLexicalInvalidation script 3 result" (231-3*depth) r3
    finally
        Js.Program.resetForNavigation()

let private prefilterSkipsNonTierable _depth =
    let switchFn = fn 100 ["x"] [SSwitch(EVar "x", [{ Test = Some (num 1); Body = [SReturn(Some(num 10))] }; { Test = None; Body = [SReturn(Some(num 20))] }])]
    let tryFn = fn 101 ["x"] [STry([SReturn(Some(EVar "x"))], Some { Binding = Some "e"; Body = [SReturn(Some(EVar "e"))] }, Some [SExpr(num 1)])]
    let forOfLoop = SLoop(1, IterationKind.ForOf, Some(SVarDecl [{ Name = "v"; Kind = BindingKind.Var; Value = None }]), Some(EVar "xs"), None, [SExpr(EVar "v")])
    let forOfFn = fn 102 ["xs"] [forOfLoop; SReturn(Some(num 1))]
    let globalFn = fn 103 ["x"] [SReturn(Some(ECall(ERead(EVar "Math", Named "abs", false), Some(EVar "Math"), [EVar "x"], Method, false)))]
    let closureFn = fn 104 ["x"] [SFunctionDecl("inner", fn 105 [] [SReturn(Some(EVar "x"))]); SReturn(Some(num 1))]
    let globalThisFn = fn 106 [] [SReturn(Some EGlobalThis)]

    expect "switchFn should be tier-eligible" (Tier.isTierFunctionEligible Set.empty switchFn)
    expect "tryFn should be tier-eligible" (Tier.isTierFunctionEligible Set.empty tryFn)
    expect "forOfFn should be tier-eligible" (Tier.isTierFunctionEligible Set.empty forOfFn)
    expect "globalThisFn should be tier-eligible" (Tier.isTierFunctionEligible Set.empty globalThisFn)
    expect "globalFn should require allowedGlobals" (not (Tier.isTierFunctionEligible Set.empty globalFn))
    expect "globalFn should be eligible when Math is allowed" (Tier.isTierFunctionEligible (Set.ofList ["Math"]) globalFn)
    expect "closureFn must be rejected when localEnvs is empty" (not (Tier.isTierFunctionEligible Set.empty closureFn))
    expect "closureFn with localEnvs should be eligible" (Tier.isTierFunctionEligibleWithEnvs Set.empty (Map.ofList ["x", (0, false)]) Map.empty closureFn)
    expect "ForOf loop itself must be rejected as OSR target" (not (Tier.isTierLoopEligible Set.empty forOfFn forOfLoop ["xs"; "v"]))

    try
        let options = ["JS_BASELINE_V4","1"; "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","1"
                       "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0"]
        let oldErr = Console.Error
        use capturedErr = new StringWriter()
        let actual, enterTrace =
            try
                Console.SetError capturedErr
                runTieredPageScript "stack-js-tier-prefilter" options
                    "function outerClosure(x){function inner(y){return x+y;}return inner(1);}outerClosure(10)+outerClosure(20)+outerClosure(30)"
            finally Console.SetError oldErr
        let _skipTrace = capturedErr.ToString()
        expect "outerClosure (LocalEnv) should now enter call tier" (enterTrace.Contains("[tier-enter] call FuncId=1 ",StringComparison.Ordinal))
        expectNumber "prefilterSkipsNonTierable result" 63 actual
        Js.Program.resetForNavigation()

        // Rest-parameter functions are tier-eligible since 2eb2931; check result
        // and verify a genuinely non-tierable async function is skipped and logs [tier-skip].
        let actualRest, _ =
            runTieredPageScript "stack-js-tier-prefilter-rest" options
                "function sumRest(...xs){return xs.length;}sumRest(1,2)+sumRest(3,4,5)+sumRest(6)"
        expectNumber "prefilterSkipsNonTierable rest result" 6 actualRest
        Js.Program.resetForNavigation()

        let oldErr2 = Console.Error
        use capturedErr2 = new StringWriter()
        let actualEval, enterEval =
            try
                Console.SetError capturedErr2
                runTieredPageScript "stack-js-tier-prefilter-eval" options
                    "function evalSkip(x){return eval(x);}evalSkip('1')+evalSkip('2')+evalSkip('4')"
            finally Console.SetError oldErr2
        let skipEval = capturedErr2.ToString()
        expect "pre-filter must not enter tier for direct-eval function" (not (enterEval.Contains("[tier-enter]",StringComparison.Ordinal)))
        expect "pre-filter should log tier-skip for direct-eval function" (skipEval.Contains("[tier-skip]",StringComparison.Ordinal))
        expectNumber "prefilterSkipsNonTierable eval result" 7 actualEval
    finally
        Js.Program.resetForNavigation()

let private asyncQueueTier depth =
    let jit = Js.Program.ensureJitInitialized()
    let spine = String.replicate depth "-1"
    let oldPasses = Js.IR.Linearity.packProgramPasses
    let mutable observedThreadName = ""
    let observer : Js.IR.Linearity.ProgramPass =
        { Name = "js-async-tier-thread"
          Run = fun p ->
            observedThreadName <- System.Threading.Thread.CurrentThread.Name
            p }
    try
        Js.IR.Linearity.packProgramPasses <- oldPasses @ [observer]

        // 1. Explicit async mode with trace: call #2 enqueues without blocking;
        //    after background compile completes + drains, call #3 enters tier.
        let asyncTraceOpts =
            [ "JS_BASELINE_V4","1"; "JS_HOT_TIER_SYNC","0"; "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","0"
              "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0" ]
        environment asyncTraceOpts (fun () ->
            let e1 = Engine.compilePageScript jit ("function worker(x){return x"+spine+";}worker(10)+worker(20)")
            let r1 = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-tier-async-1" e1
            expectNumber "asyncQueueTier pre-drain result" (30-2*depth) r1
            expect "asyncQueueTier must not enter tier before drain" (captureTierTrace () = "")
            expect "async compiler thread timed out (part 1)" (B4.waitForIdlePageTierCompilerForTesting 5000)
            expect "async tier did not compile on compilerThread" (observedThreadName = "js-page-tier-compiler")
            B4.drainCompletedPageTiers ()
            let e2 = Engine.compilePageScript jit "worker(30)"
            let r2 = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-tier-async-2" e2
            let trace2 = captureTierTrace ()
            expect "asyncQueueTier expected call tier entry after drain" (trace2.Contains("[tier-enter] call FuncId=1 ",StringComparison.Ordinal))
            expectNumber "asyncQueueTier post-drain result" (30-depth) r2)
        Js.Program.resetForNavigation()

        // 2. Opt-in threshold (> 20) defaults to async without JS_HOT_TIER_SYNC.
        observedThreadName <- ""
        let optInOpts =
            [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","1"; "JS_HOT_CALL","25"; "JS_HOT_BACKEDGE","0"
              "JS_BASELINE_V4_DEFER_BODIES","0" ]
        environment optInOpts (fun () ->
            let e1 = Engine.compilePageScript jit "function hotFn(x){return x+1;}var s=0;for(var i=0;i<26;i++){s=s+hotFn(i);}s"
            let r1 = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-tier-async-optin-1" e1
            expectNumber "asyncQueueTier opt-in sum" 351 r1
            expect "async compiler thread timed out (part 2)" (B4.waitForIdlePageTierCompilerForTesting 5000)
            expect "opt-in tier (>20) did not compile asynchronously on compilerThread" (observedThreadName = "js-page-tier-compiler")
            B4.drainCompletedPageTiers ()
            let e2 = Engine.compilePageScript jit "hotFn(41)"
            let r2 = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-tier-async-optin-2" e2
            expectNumber "asyncQueueTier opt-in post-drain call" 42 r2)
        Js.Program.resetForNavigation()

        // 3. Generation invalidation across resetForNavigation discards stale async jobs cleanly.
        environment asyncTraceOpts (fun () ->
            let stale =
                Engine.compilePageScript jit
                    ("function staleA(x){return x"+spine+";}function staleB(x){return x+2;}staleA(1)+staleA(2)+staleB(3)+staleB(4)")
            let rStale = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-tier-async-stale" stale
            expectNumber "asyncQueueTier stale script result" (14-2*depth) rStale
            Js.Program.resetForNavigation()
            expect "async compiler thread timed out (part 3)" (B4.waitForIdlePageTierCompilerForTesting 5000)
            B4.drainCompletedPageTiers ()
            expect "stale async tier witnesses survived navigation reset" (captureTierTrace () = "")

            let fresh1 = Engine.compilePageScript jit "function freshFn(x){return x+5;}freshFn(1)+freshFn(2)"
            let rFresh1 = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-tier-async-fresh-1" fresh1
            expectNumber "asyncQueueTier fresh nav pre-drain" 13 rFresh1
            expect "async compiler thread timed out (part 4)" (B4.waitForIdlePageTierCompilerForTesting 5000)
            B4.drainCompletedPageTiers ()
            let fresh2 = Engine.compilePageScript jit "freshFn(3)"
            let rFresh2 = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-tier-async-fresh-2" fresh2
            let freshTrace = captureTierTrace ()
            expect "fresh navigation expected call tier entry" (freshTrace.Contains("[tier-enter] call FuncId=1 ",StringComparison.Ordinal))
            expectNumber "asyncQueueTier fresh nav post-drain" 8 rFresh2)
    finally
        Js.IR.Linearity.packProgramPasses <- oldPasses
        Js.Program.resetForNavigation()

let private callConstructPolyIc (_depth: int) =
    let jit = Js.Program.ensureJitInitialized()
    let options =
        [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","0"; "JS_BASELINE_V4_DEFER_BODIES","0" ]
    let source = """
// 1. Monomorphic Call (no-this and method)
function monoFn(x) { return x + 7; }
var monoCallSum = 0;
for (var i = 0; i < 6; i++) {
    monoCallSum = monoCallSum + monoFn(i);
}
var monoHolder = { m: function(x) { return x * 3 + 1; } };
var monoMethodSum = 0;
for (var i = 0; i < 6; i++) {
    monoMethodSum = monoMethodSum + monoHolder.m(i);
}

// 2. Monomorphic ConstructNoThis
function MonoCtor(x) { this.v = x + 10; }
MonoCtor.prototype.get = function() { return this.v; };
var monoCtorSum = 0;
for (var i = 0; i < 6; i++) {
    var inst = new MonoCtor(i);
    monoCtorSum = monoCtorSum + inst.get();
}

// 3. Polymorphic CallNoThis (2..5 targets, mixing closure-env and non-env functions)
function cf0(x) { return x + 1; }
function makeCf1(k) { return function(x) { return x + k; }; }
var cf1 = makeCf1(10);
function cf2(x) { return x * 2; }
function makeCf3(a, b) { return function(x) { return x + a + b; }; }
var cf3 = makeCf3(20, 30);
function cf4(x) { return x - 3; }

var fns2 = [cf0, cf1];
var fns3 = [cf0, cf1, cf2];
var fns4 = [cf0, cf1, cf2, cf3];
var fns5 = [cf0, cf1, cf2, cf3, cf4];

function runPolyCallNoThis(arr, rounds) {
    var sum = 0;
    var n = arr.length;
    for (var r = 0; r < rounds; r++) {
        for (var j = 0; j < n; j++) {
            var fn = arr[j];
            sum = sum + fn(r + j);
        }
    }
    return sum;
}
var call2Sum = runPolyCallNoThis(fns2, 3);
var call3Sum = runPolyCallNoThis(fns3, 3);
var call4Sum = runPolyCallNoThis(fns4, 3);
var call5Sum = runPolyCallNoThis(fns5, 4);

// 4. Polymorphic Call with receiver (2..5 targets, mixing closure-env and non-env methods)
var recvs5 = [
    { base: 1, m: function(x) { return this.base + x; } },
    { base: 2, m: makeCf1(100) },
    { base: 3, m: function(x) { return this.base * 2 + x; } },
    { base: 4, m: makeCf3(5, 6) },
    { base: 5, m: function(x) { return this.base + x * 3; } }
];
var callRecvSum = 0;
for (var r = 0; r < 4; r++) {
    for (var j = 0; j < 5; j++) {
        callRecvSum = callRecvSum + recvs5[j].m(r);
    }
}

// 5. Polymorphic ConstructNoThis (2..5 targets, mixed companion shapes & prototype offsets)
function C0(x) { this.v = x + 1; }
C0.prototype.tag = 1;
C0.prototype.read = function() { return this.v + this.tag; };

function C1(x) { this.v = x + 2; }
C1.prototype = { tag: 10, read: function() { return this.v + this.tag; } };

function C2(x) { this.v = x + 3; }
C2.meta = 77;
C2.prototype = { tag: 20, read: function() { return this.v + this.tag; } };

function C3(x) { this.v = x + 4; }
C3.a = 1;
C3.b = 2;
C3.prototype = { tag: 30, read: function() { return this.v + this.tag; } };

function makeC4(k) { return function(x) { this.v = x + k; }; }
var C4 = makeC4(5);
C4.a = 1;
C4.b = 2;
C4.c = 3;
C4.prototype = { tag: 40, read: function() { return this.v + this.tag; } };

function runPolyCtor(ctors, rounds) {
    var sum = 0;
    var n = ctors.length;
    for (var r = 0; r < rounds; r++) {
        for (var j = 0; j < n; j++) {
            var C = ctors[j];
            var obj = new C(r);
            sum = sum + obj.read();
        }
    }
    return sum;
}
var ctor2Sum = runPolyCtor([C0, C1], 3);
var ctor3Sum = runPolyCtor([C0, C1, C2], 3);
var ctor4Sum = runPolyCtor([C0, C1, C2, C3], 3);
var ctor5Sum = runPolyCtor([C0, C1, C2, C3, C4], 4);

// Live prototype mutation on an already-cached constructor shape must be observed on IC hit.
C2.prototype = { tag: 200, read: function() { return this.v + this.tag; } };
var ctor5MutSum = runPolyCtor([C0, C1, C2, C3, C4], 2);

monoCallSum + monoMethodSum + monoCtorSum + call2Sum + call3Sum + call4Sum + call5Sum + callRecvSum + ctor2Sum + ctor3Sum + ctor4Sum + ctor5Sum + ctor5MutSum
"""
    let expectedTotal = 57 + 51 + 75 + 42 + 60 + 222 + 316 + 534 + 48 + 120 + 225 + 494 + 597
    let slotBase = Js.Compile.IcSlots.getICDataBase ()
    let slotSize = int64 Js.Runtime.Context.ICDataSlotSize
    let inspectPolyCallOrCtorSlots (beforeSlot: int64) (afterSlot: int64) =
        let mutable monoFound = false
        let mutable evictedFound = false
        for idx = int beforeSlot to int afterSlot - 1 do
            let addr = nativeint (slotBase + int64 idx * slotSize)
            let count = Marshal.ReadInt32(addr, 0)
            let state = Marshal.ReadInt32(addr, 4)
            let keys = [| for k in 0..3 -> Marshal.ReadInt64(addr, 8 + k * 16) |]
            let pvs = [| for k in 0..3 -> Marshal.ReadInt32(addr, 20 + k * 16) |]
            if pvs |> Array.forall ((=) 0) then
                if count = 1 && (keys.[0] &&& 7L) = 1L && (keys.[1] &&& 7L) <> 1L then
                    monoFound <- true
                if count = 4 && state > 0 && (keys |> Array.forall (fun k -> (k &&& 7L) = 1L)) then
                    evictedFound <- true
        expect "expected at least one monomorphic Call/Construct PolyIC slot (entryCount=1)" monoFound
        expect "expected at least one evicted 4-entry Call/Construct PolyIC slot (entryCount=4, state>0)" evictedFound
    try
        environment options (fun () ->
            let beforeSlot = Js.Compile.IcSlots.getICSlotCount ()
            let entry = Engine.compilePageScript jit source
            let afterSlot = Js.Compile.IcSlots.getICSlotCount ()
            let r1 = Engine.runWithHeapNamedWithoutCheckpoint "b4-polyic-run1" entry
            expectNumber "callConstructPolyIc run1" expectedTotal r1
            inspectPolyCallOrCtorSlots beforeSlot afterSlot

            // Invalidate all IC slots mid-test and re-execute the exact same compiled code.
            Js.Compile.IcSlots.invalidateAllICSlots ()
            for idx = int beforeSlot to int afterSlot - 1 do
                let addr = nativeint (slotBase + int64 idx * slotSize)
                expect "invalidated slot entryCount <> 0" (Marshal.ReadInt32(addr, 0) = 0)
                expect "invalidated slot state <> 0" (Marshal.ReadInt32(addr, 4) = 0)
                for k = 0 to 3 do
                    expect "invalidated slot key <> 0xDEADBEEF" (Marshal.ReadInt64(addr, 8 + k * 16) = 0xDEADBEEFL)
            let r2 = Engine.runWithHeapNamedWithoutCheckpoint "b4-polyic-run2-post-invalidate" entry
            expectNumber "callConstructPolyIc run2 post-invalidate" expectedTotal r2
            inspectPolyCallOrCtorSlots beforeSlot afterSlot

            // Trigger minor/full GC stress across another invalidation + re-execution pass.
            Js.Compile.IcSlots.invalidateAllICSlots ()
            environment (options @ [ "JS_GC_STRESS","1" ]) (fun () ->
                let r3 = Engine.runWithHeapNamedWithoutCheckpoint "b4-polyic-run3-gc-stress" entry
                expectNumber "callConstructPolyIc run3 gc-stress" expectedTotal r3))
    finally
        Js.Program.resetForNavigation()

let private nonLocalEnvDepth0Tier depth =
    let spine = String.replicate depth "-1"
    let runWithDefer deferFlag label =
        let options = [ "JS_BASELINE_V4","1"; "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","0"
                        "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES",deferFlag ]
        let source =
            "(function(){" +
            "var acc=10; let count=0; const factor=2;" +
            "function step(x){ acc += x * factor; count++; return acc + count" + spine + "; }" +
            "return step(1) + step(2) + step(3) + step(4);" +
            "})()"
        let actual, trace = runTieredPageScript label options source
        expect ("nonLocalEnvDepth0Tier expected tier entry (" + label + ")") (trace.Contains("[tier-enter] call FuncId=2 ",StringComparison.Ordinal))
        // Call 1: acc=12, count=1 -> 13; Call 2: acc=16, count=2 -> 18; Call 3: acc=22, count=3 -> 25; Call 4: acc=30, count=4 -> 34. Sum = 90.
        expectNumber ("nonLocalEnvDepth0Tier result (" + label + ")") (90 - 4*depth) actual
    try
        runWithDefer "0" "stack-js-tier-nonlocal-d0-eager"
        Js.Program.resetForNavigation()
        runWithDefer "1" "stack-js-tier-nonlocal-d0-lazy"
    finally
        Js.Program.resetForNavigation()

let private nonLocalEnvDepth1PlusTier depth =
    let spine = String.replicate depth "-1"
    try
        let options = [ "JS_BASELINE_V4","1"; "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","0"
                        "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0" ]
        // Depth 2: moduleEnv (top) -> midEnv -> innerEnv -> passThrough (NeedsEnv=false) -> worker (NeedsEnv=false, ParentEnv depths 0,1,2)
        let source =
            "(function(){" +
            "var outer=100;" +
            "return (function(){" +
            "  let mid=10;" +
            "  return (function(){" +
            "    let inner=1;" +
            "    function passThrough(){" +
            "      function worker(dx){ outer += dx; mid = mid + 2; ++inner; return outer + mid + inner" + spine + "; }" +
            "      return worker(5) + worker(6) + worker(7);" +
            "    }" +
            "    return passThrough();" +
            "  })();" +
            "})();" +
            "})()"
        let actual, trace = runTieredPageScript "stack-js-tier-nonlocal-d1plus" options source
        // Call 1: outer=105, mid=12, inner=2 -> 119; Call 2: outer=111, mid=14, inner=3 -> 128; Call 3: outer=118, mid=16, inner=4 -> 138. Sum = 385.
        expect "nonLocalEnvDepth1PlusTier expected worker tier entry" (trace.Contains("[tier-enter] call FuncId=5 ",StringComparison.Ordinal))
        expectNumber "nonLocalEnvDepth1PlusTier result" (385 - 3*depth) actual
    finally
        Js.Program.resetForNavigation()

let private nonLocalEnvGcStress _depth =
    try
        // Allocate enough young-gen garbage before updating the tiered closure's
        // b4Env so the b4Env is promoted into old space, then store freshly allocated
        // young-gen objects and strings into that old-gen b4Env under JS_GC_STRESS=1
        // across multiple minor and major GCs.
        let options = [ "JS_BASELINE_V4","1"; "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","0"
                        "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0"
                        "JS_GC_STRESS","1" ]
        let source = """
var sum = 0;
(function() {
    var box = { tag: 'init', n: 0 };
    var label = 'seed';
    var outerSum = 0;
    (function() {
        var step = 1;
        function updateAndRead(i) {
            var arr = [i, i + 1, i + 2, i + 3];
            var freshObj = { tag: 'item', n: arr[0] + arr[3], extra: { v: i * 2 } };
            var freshStr = 'k_' + i + '_' + step;
            var prevN = box.n;
            var prevLen = label.length;
            box = freshObj;
            label = freshStr;
            step = step + 1;
            outerSum = outerSum + prevN + prevLen;
            return box.n + box.extra.v + label.length;
        }
        // Warm and age b4Env into old space while allocating across GCs.
        var trash = [];
        for (var p = 0; p < 60; p++) {
            trash.push({ a: p, b: [p, p + 1, p + 2, p + 3] });
            if (trash.length > 8) trash.shift();
        }
        for (var i = 1; i <= 40; i++) {
            sum = sum + updateAndRead(i);
            // Force additional allocations between calls so minor/major GCs relocate young & old refs.
            var pad = [i, i + 1, i + 2, i + 3, i + 4, i + 5];
            sum = sum + pad[0];
        }
        sum = sum + box.n + box.extra.v + label.length + outerSum;
    })();
})();
sum
"""
        let actual, trace = runTieredPageScript "stack-js-tier-nonlocal-gc-stress" options source
        expect "nonLocalEnvGcStress expected updateAndRead tier entry" (trace.Contains("[tier-enter] call FuncId=3 ",StringComparison.Ordinal))
        // Compute exact expected total:
        // For i=1..40: step=i at entry, label='k_' + i + '_' + i, box.n = 2*i+3, box.extra.v = 2*i
        // prevN (i=1 -> 0, i>1 -> 2*(i-1)+3), prevLen (i=1 -> 4 ('seed'), i>1 -> ('k_'+(i-1)+'_'+(i-1)).length)
        let mutable expected = 0
        let mutable prevN = 0
        let mutable lastEv = 0
        let mutable prevLen = 4
        let mutable outerSum = 0
        for i = 1 to 40 do
            let bn = 2 * i + 3
            let ev = 2 * i
            let lblLen = (sprintf "k_%d_%d" i i).Length
            outerSum <- outerSum + prevN + prevLen
            expected <- expected + (bn + ev + lblLen) + i
            prevN <- bn
            lastEv <- ev
            prevLen <- lblLen
        expected <- expected + prevN + lastEv + prevLen + outerSum
        expectNumber "nonLocalEnvGcStress result" expected actual
    finally
        Js.Program.resetForNavigation()

let private nonLocalEnvConstAndTdz _depth =
    // Unit eligibility checks for ParentEnv + const write protection.
    let parentReadFn = fn 201 ["x"] [SReturn(Some(EBinary(Js.Lang.Ast.Add, EVar "c", EVar "x")))]
    let parentWriteFn = fn 202 ["x"] [SExpr(EAssign(EVar "c", EVar "x")); SReturn(Some(EVar "c"))]
    let parentForOfFn = fn 203 ["xs"] [SLoop(1, IterationKind.ForOf, Some(SExpr(EVar "c")), Some(EVar "xs"), None, [SExpr(EVar "c")]); SReturn(Some(num 1))]
    let constParent = Map.ofList [ "c", (0, 0, true) ]
    let mutParent = Map.ofList [ "c", (0, 0, false) ]
    expect "const ParentEnv read should be eligible" (Tier.isTierFunctionEligibleWithEnv Set.empty constParent parentReadFn)
    expect "const ParentEnv write must be rejected" (not (Tier.isTierFunctionEligibleWithEnv Set.empty constParent parentWriteFn))
    expect "const ParentEnv for-of target must be rejected" (not (Tier.isTierFunctionEligibleWithEnv Set.empty constParent parentForOfFn))
    expect "mutable ParentEnv write should be eligible" (Tier.isTierFunctionEligibleWithEnv Set.empty mutParent parentWriteFn)

    try
        let options = [ "JS_BASELINE_V4","1"; "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","0"
                        "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0" ]
        let oldErr = Console.Error
        use capturedErr = new StringWriter()
        let actual, enterTrace =
            try
                Console.SetError capturedErr
                runTieredPageScript "stack-js-tier-nonlocal-const-tdz" options """
(function() {
    const fixed = 50;
    var readConst = function(x) { return fixed + x; };
    var writeConst = function(x) { fixed = x; return fixed; };

    function readTdzLet() { return lateLet; }
    function typeofTdzLet() { return typeof lateLet; }
    function readTdzConst() { return lateConst; }

    var errCount = 0;
    for (var i = 0; i < 3; i++) {
        try { readTdzLet(); } catch (e) { if (e instanceof ReferenceError && e.name === 'ReferenceError') errCount++; }
        try { typeofTdzLet(); } catch (e) { if (e instanceof ReferenceError && e.name === 'ReferenceError') errCount++; }
        try { readTdzConst(); } catch (e) { if (e instanceof ReferenceError && e.name === 'ReferenceError') errCount++; }
    }

    let lateLet = 7;
    const lateConst = 13;

    var postTdz = readTdzLet() + readTdzLet() + readTdzConst() + readTdzConst();
    var constSum = readConst(1) + readConst(2) + readConst(3);
    // Keep writeConst in the script so its [tier-skip] is checked without altering `fixed`.
    if (false) writeConst(99);
    return errCount * 1000 + postTdz + constSum;
})()
"""
            finally Console.SetError oldErr
        let skipTrace = capturedErr.ToString()
        // FuncId=2: readConst, FuncId=3: writeConst, FuncId=4: readTdzLet, FuncId=5: typeofTdzLet, FuncId=6: readTdzConst
        expect "readConst should enter tier" (enterTrace.Contains("[tier-enter] call FuncId=2 ",StringComparison.Ordinal))
        expect "writeConst must not enter tier" (not (enterTrace.Contains("[tier-enter] call FuncId=3 ",StringComparison.Ordinal)))
        expect "writeConst should log tier-skip" (skipTrace.Contains("[tier-skip] call FuncId=3 ",StringComparison.Ordinal))
        expect "readTdzLet should enter tier" (enterTrace.Contains("[tier-enter] call FuncId=4 ",StringComparison.Ordinal))
        expect "typeofTdzLet should enter tier" (enterTrace.Contains("[tier-enter] call FuncId=5 ",StringComparison.Ordinal))
        expect "readTdzConst should enter tier" (enterTrace.Contains("[tier-enter] call FuncId=6 ",StringComparison.Ordinal))
        // errCount = 9; postTdz = 7+7+13+13 = 40; constSum = 51+52+53 = 156 -> 9196
        expectNumber "nonLocalEnvConstAndTdz result" 9196 actual
    finally
        Js.Program.resetForNavigation()

let private nonLocalEnvBackedgeOsr depth =
    let spine = String.replicate depth "-1"
    // Unit checks for ParentEnv loop eligibility.
    let loopStmt = SLoop(1, While, None, Some(EBinary(Js.Lang.Ast.Lt, EVar "i", num 5)), None, [SExpr(EAssign(EVar "c", EBinary(Js.Lang.Ast.Add, EVar "c", EVar "i"))); SExpr(EAssign(EVar "i", EBinary(Js.Lang.Ast.Add, EVar "i", num 1)))])
    let loopReadOnlyStmt = SLoop(1, While, None, Some(EBinary(Js.Lang.Ast.Lt, EVar "i", num 5)), None, [SExpr(EAssign(EVar "acc", EBinary(Js.Lang.Ast.Add, EVar "acc", EVar "c"))); SExpr(EAssign(EVar "i", EBinary(Js.Lang.Ast.Add, EVar "i", num 1)))])
    let loopMutFn = fn 301 ["n"] [SVarDecl [{ Name = "i"; Kind = Var; Value = Some(num 0) }]; loopStmt; SReturn(Some(EVar "c"))]
    let loopReadFn = fn 302 ["n"] [SVarDecl [{ Name = "i"; Kind = Var; Value = Some(num 0) }]; SVarDecl [{ Name = "acc"; Kind = Var; Value = Some(num 0) }]; loopReadOnlyStmt; SReturn(Some(EVar "acc"))]
    let constParent = Map.ofList [ "c", (0, 0, true) ]
    let mutParent = Map.ofList [ "c", (0, 0, false) ]
    expect "mutable ParentEnv loop should be OSR-eligible" (Tier.isTierLoopEligibleWithEnv Set.empty mutParent loopMutFn loopStmt ["n"; "i"])
    expect "const ParentEnv write loop must be rejected" (not (Tier.isTierLoopEligibleWithEnv Set.empty constParent loopMutFn loopStmt ["n"; "i"]))
    expect "const ParentEnv read-only loop should be OSR-eligible" (Tier.isTierLoopEligibleWithEnv Set.empty constParent loopReadFn loopReadOnlyStmt ["n"; "i"; "acc"])

    try
        let options = [ "JS_BASELINE_V4","1"; "JS_HOT_CALL","0"; "JS_HOT_BACKEDGE","1"
                        "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0"
                        "JS_GC_STRESS","1" ]
        // Depth 0 ParentEnv backedge OSR across GC allocations.
        let src0 =
            "(function(){" +
            "var acc = 5; const step = 3; let box = { v: 1 };" +
            "function hotLoop(n){" +
            "  var local = 0;" +
            "  for (var i = 0; i < n; i++) {" +
            "    var tmp = [i, { x: i + 1 }];" +
            "    acc = acc + step + (tmp[1].x - tmp[0]);" +
            "    box = { v: box.v + 2 };" +
            "    local = local + box.v" + spine + ";" +
            "  }" +
            "  return acc + box.v + local;" +
            "}" +
            "return hotLoop(12);" +
            "})()"
        let r0, t0 = runTieredPageScript "stack-js-tier-nonlocal-osr-d0" options src0
        expect "nonLocalEnvBackedgeOsr expected depth-0 backedge tier entry" (t0.Contains("[tier-enter] backedge FuncId=2 ",StringComparison.Ordinal))
        // i=0..11 (12 iters):
        // step=3, tmp[1].x - tmp[0] = 1 -> each iter acc += 4 -> final acc = 5 + 48 = 53
        // box.v goes 3, 5, 7, ..., 25 -> sum(box.v) = 12*(3+25)/2 = 168, final box.v = 25
        // local = 168 - 12*depth; total = 53 + 25 + 168 - 12*depth = 246 - 12*depth
        expectNumber "nonLocalEnvBackedgeOsr depth 0 result" (246 - 12*depth) r0
        Js.Program.resetForNavigation()

        // Depth 1+ ParentEnv backedge OSR through a no-env passthrough frame.
        let src1 =
            "(function(){" +
            "var outerAcc = 10;" +
            "return (function(){" +
            "  let midCount = 1;" +
            "  function passThrough(){" +
            "    function workerLoop(n){" +
            "      var s = 0;" +
            "      for (var i = 0; i < n; i++) {" +
            "        var pad = { a: i, b: [i, i + 1] };" +
            "        outerAcc = outerAcc + pad.b[0] + 1;" +
            "        midCount = midCount + 2;" +
            "        s = s + outerAcc + midCount" + spine + ";" +
            "      }" +
            "      return s;" +
            "    }" +
            "    return workerLoop(10);" +
            "  }" +
            "  return passThrough();" +
            "})();" +
            "})()"
        let r1, t1 = runTieredPageScript "stack-js-tier-nonlocal-osr-d1" options src1
        expect "nonLocalEnvBackedgeOsr expected depth-1 backedge tier entry" (t1.Contains("[tier-enter] backedge FuncId=4 ",StringComparison.Ordinal))
        let mutable expOuter = 10
        let mutable expMid = 1
        let mutable expS = 0
        for i = 0 to 9 do
            expOuter <- expOuter + i + 1
            expMid <- expMid + 2
            expS <- expS + expOuter + expMid - depth
        expectNumber "nonLocalEnvBackedgeOsr depth 1 result" expS r1
    finally
        Js.Program.resetForNavigation()

let private pureChildFunctionsTier depth =
    let spine = String.replicate depth "-1"
    // Unit checks for pure vs capturing / unsafe child functions.
    let pureChild = fn 401 ["x"] [SReturn(Some(EBinary(Js.Lang.Ast.Add, EVar "x", num 1)))]
    let capLocalChild = fn 402 ["x"] [SReturn(Some(EBinary(Js.Lang.Ast.Add, EVar "x", EVar "outerVar")))]
    let arrowThisChild = { fn 403 [] [SReturn(Some EThis)] with IsArrow = true }
    let plainThisChild = fn 404 [] [SReturn(Some EThis)]
    let restChild = { fn 405 [] [SReturn(Some(num 1))] with RestParameter = Some "r" }

    let outerPureFn = fn 410 ["outerVar"] [SExpr(EFunction pureChild); SReturn(Some(EVar "outerVar"))]
    let outerCapFn = fn 411 ["outerVar"] [SExpr(EFunction capLocalChild); SReturn(Some(EVar "outerVar"))]
    let outerArrowThisFn = fn 412 ["outerVar"] [SExpr(EFunction arrowThisChild); SReturn(Some(EVar "outerVar"))]
    let outerPlainThisFn = fn 413 ["outerVar"] [SExpr(EFunction plainThisChild); SReturn(Some(EVar "outerVar"))]
    let outerRestFn = fn 414 ["outerVar"] [SExpr(EFunction restChild); SReturn(Some(EVar "outerVar"))]

    expect "pure child function should be call-tier eligible" (Tier.isTierFunctionEligible Set.empty outerPureFn)
    expect "capturing child function must be rejected" (not (Tier.isTierFunctionEligible Set.empty outerCapFn))
    expect "arrow child reading EThis must be rejected" (not (Tier.isTierFunctionEligible Set.empty outerArrowThisFn))
    expect "non-arrow child reading EThis should be eligible" (Tier.isTierFunctionEligible Set.empty outerPlainThisFn)
    expect "rest-param child function must be rejected" (not (Tier.isTierFunctionEligible Set.empty outerRestFn))

    // Pure child inside a ParentEnv function: allowed; child referencing ParentEnv: rejected.
    let parentEnvMap = Map.ofList [ "p", (0, 0, false) ]
    let parentWithPureChild = fn 415 ["a"] [SExpr(EFunction pureChild); SReturn(Some(EBinary(Js.Lang.Ast.Add, EVar "a", EVar "p")))]
    let childReadsParent = fn 416 ["x"] [SReturn(Some(EBinary(Js.Lang.Ast.Add, EVar "x", EVar "p")))]
    let parentWithCapChild = fn 417 ["a"] [SExpr(EFunction childReadsParent); SReturn(Some(EVar "a"))]
    expect "ParentEnv + pure child should be eligible" (Tier.isTierFunctionEligibleWithEnv Set.empty parentEnvMap parentWithPureChild)
    expect "ParentEnv + capturing child must be rejected" (not (Tier.isTierFunctionEligibleWithEnv Set.empty parentEnvMap parentWithCapChild))

    try
        let callOpts = [ "JS_BASELINE_V4","1"; "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","0"
                         "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0"
                         "JS_GC_STRESS","1" ]
        let callSrc =
            "(function(){" +
            "var acc = 10;" +
            "function process(xs){" +
            "  function dbl(y){ return y * 2; }" +
            "  var mapped = xs.map(x => ({ v: x + 1 }));" +
            "  var sum = 0;" +
            "  for (var i = 0; i < mapped.length; i++) sum += dbl(mapped[i].v);" +
            "  acc += sum;" +
            "  return sum" + spine + ";" +
            "}" +
            "var a = process([1, 2, 3]);" +
            "var b = process([4, 5]);" +
            "var c = process([10]);" +
            "return a + b + c + acc;" +
            "})()"
        let rCall, tCall = runTieredPageScript "stack-js-tier-pure-child-call" callOpts callSrc
        expect "pureChildFunctionsTier expected process tier entry" (tCall.Contains("[tier-enter] call FuncId=2 ",StringComparison.Ordinal))
        // process([1,2,3]) -> dbl(2)+dbl(3)+dbl(4) = 18; process([4,5]) -> dbl(5)+dbl(6) = 22; process([10]) -> dbl(11) = 22.
        // sum = 62, acc = 10 + 62 = 72; total = 62 - 3*depth + 72 = 134 - 3*depth
        expectNumber "pureChildFunctionsTier call result" (134 - 3*depth) rCall
        Js.Program.resetForNavigation()

        // Also test escaping pure child returned from tiered function and called directly from B4.
        let escapeOpts = [ "JS_BASELINE_V4","1"; "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","0"
                           "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0"
                           "JS_GC_STRESS","1" ]
        let escapeSrc =
            "function makeBoxer(flag){" +
            "  if (flag) return x => ({ v: x + 7, arr: [x, x + 1] });" +
            "  return function(x){ return { v: x + 3, arr: [x, x + 2] }; };" +
            "}" +
            "var f1 = makeBoxer(true);" +
            "var f2 = makeBoxer(true);" +
            "var f3 = makeBoxer(false);" +
            "var o1 = f1(10); var o2 = f2(20); var o3 = f3(30);" +
            "o1.v + o1.arr[1] + o2.v + o2.arr[1] + o3.v + o3.arr[1]" + spine
        let rEsc, tEsc = runTieredPageScript "stack-js-tier-pure-child-escape" escapeOpts escapeSrc
        expect "pureChildFunctionsTier expected makeBoxer tier entry" (tEsc.Contains("[tier-enter] call FuncId=1 ",StringComparison.Ordinal))
        // o1: 17+11=28, o2: 27+21=48, o3: 33+32=65 -> 141 - depth
        expectNumber "pureChildFunctionsTier escaped child result" (141 - depth) rEsc
        Js.Program.resetForNavigation()

        // OSR backedge loop containing a pure child callback + ParentEnv access.
        let osrOpts = [ "JS_BASELINE_V4","1"; "JS_HOT_CALL","0"; "JS_HOT_BACKEDGE","1"
                        "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0"
                        "JS_GC_STRESS","1" ]
        let osrSrc =
            "(function(){" +
            "var outer = 2;" +
            "function runOsr(n){" +
            "  function inc(y){ return y + 1; }" +
            "  var total = 0;" +
            "  for (var i = 0; i < n; i++) {" +
            "    var ys = [i, i + 1].map(x => x * 2);" +
            "    outer = outer + 1;" +
            "    total = total + inc(ys[0]) + ys[1] + outer" + spine + ";" +
            "  }" +
            "  return total;" +
            "}" +
            "return runOsr(8);" +
            "})()"
        let rOsr, tOsr = runTieredPageScript "stack-js-tier-pure-child-osr" osrOpts osrSrc
        expect "pureChildFunctionsTier expected runOsr backedge tier entry" (tOsr.Contains("[tier-enter] backedge FuncId=2 ",StringComparison.Ordinal))
        // i=0..7: ys = [2i, 2i+2], inc(2i) = 2i+1, outer = 3+i -> iter = 5i + 6 - depth
        // sum_{i=0..7} (5i + 6) = 5*28 + 48 = 188
        expectNumber "pureChildFunctionsTier OSR result" (188 - 8*depth) rOsr
    finally
        Js.Program.resetForNavigation()

let private propPolyIc _depth =
    let jit = Js.Program.ensureJitInitialized()
    let options = [ "JS_BASELINE_V4","1"; "JS_HOT_CALL","0"; "JS_HOT_BACKEDGE","0" ]
    let source = """
var s0 = { a: 1, x: 10 };
var s1 = { b: 1, x: 20 };
var s2 = { c: 1, x: 30 };
var s3 = { d: 1, x: 40 };
var s4 = { e: 1, x: 50 };

function readPoly(arr, rounds) {
    var sum = 0;
    for (var r = 0; r < rounds; r++) {
        for (var i = 0; i < arr.length; i++) {
            sum = sum + arr[i].x;
        }
    }
    return sum;
}
var r2 = readPoly([s0, s1], 3);
var r3 = readPoly([s0, s1, s2], 3);
var r4 = readPoly([s0, s1, s2, s3], 3);
var r5 = readPoly([s0, s1, s2, s3, s4], 4);

var m0 = { a: 1, m: function(k) { return k + 1; } };
var m1 = { b: 1, m: function(k) { return k + 2; } };
var m2 = { c: 1, m: function(k) { return k + 3; } };
var m3 = { d: 1, m: function(k) { return k + 4; } };
var m4 = { e: 1, m: function(k) { return k + 5; } };

function methodPoly(arr, rounds) {
    var sum = 0;
    for (var r = 0; r < rounds; r++) {
        for (var i = 0; i < arr.length; i++) {
            sum = sum + arr[i].m(r);
        }
    }
    return sum;
}
var mr4 = methodPoly([m0, m1, m2, m3], 3);
var mr5 = methodPoly([m0, m1, m2, m3, m4], 3);

function writePoly(arr, rounds) {
    var sum = 0;
    for (var r = 0; r < rounds; r++) {
        for (var i = 0; i < arr.length; i++) {
            arr[i].x = i + r + 1;
            sum = sum + arr[i].x;
        }
    }
    return sum;
}
var w0 = { a: 1, x: 0 };
var w1 = { b: 1, x: 0 };
var w2 = { c: 1, x: 0 };
var w3 = { d: 1, x: 0 };
var w4 = { e: 1, x: 0 };
var wr4 = writePoly([w0, w1, w2, w3], 3);
var wr5 = writePoly([w0, w1, w2, w3, w4], 3);

// WriteTransition: adding property `.z` while preserving expectedProtoRef at [icSlot+24].
function WTBase(v) { this.base = v; }
WTBase.prototype = { pval: 7 };
function addZ(o, val) {
    o.z = val;
    return o.z + o.pval;
}
var wtSum = 0;
for (var i = 0; i < 6; i++) {
    var obj = new WTBase(i);
    wtSum = wtSum + addZ(obj, i + 10);
    // Overwrite on already-transitioned shape (exercises newShapeId match on WriteTransition IC).
    wtSum = wtSum + addZ(obj, i + 20);
}
// Mutate prototype after WriteTransition IC warmed: must invalidate WriteTransition validity cell.
WTBase.prototype = { pval: 100 };
var wtMutObj = new WTBase(99);
wtSum = wtSum + addZ(wtMutObj, 5);

// Dynamic property read & write PolyIC across multiple shapes and keys.
function dynPoly(arr, keys, rounds) {
    var sum = 0;
    for (var r = 0; r < rounds; r++) {
        for (var i = 0; i < arr.length; i++) {
            var k = keys[i];
            arr[i][k] = arr[i][k] + 1;
            sum = sum + arr[i][k];
        }
    }
    return sum;
}
var d0 = { k0: 1 };
var d1 = { p: 0, k1: 2 };
var d2 = { q: 0, k2: 3 };
var d3 = { r: 0, k3: 4 };
var d4 = { s: 0, k4: 5 };
var dr = dynPoly([d0, d1, d2, d3, d4], ['k0', 'k1', 'k2', 'k3', 'k4'], 3);

r2 + r3 + r4 + r5 + mr4 + mr5 + wr4 + wr5 + wtSum + dr
"""
    // Expected:
    // r2 = 3*(10+20) = 90
    // r3 = 3*(10+20+30) = 180
    // r4 = 3*(10+20+30+40) = 300
    // r5 = 4*(10+20+30+40+50) = 600
    // mr4: r=0..2: (1+2+3+4) + 4*r -> 10+14+18 = 42
    // mr5: r=0..2: (1+2+3+4+5) + 5*r -> 15+20+25 = 60
    // wr4: r=0..2: sum_{i=0..3}(i+r+1) = 10 + 14 + 18 = 42
    // wr5: r=0..2: sum_{i=0..4}(i+r+1) = 15 + 20 + 25 = 60
    // wtSum: i=0..5: (i+10+7) + (i+20+7) = 2i+44 -> 6*44 + 2*15 = 294; + (5+100) = 399
    // dr: d_i starts at i+1, incremented 3 times: (i+2)+(i+3)+(i+4) = 3i+9; sum_{i=0..4} (3i+9) = 30+45 = 75
    let expectedTotal = 90 + 180 + 300 + 600 + 42 + 60 + 42 + 60 + 399 + 75
    let slotBase = Js.Compile.IcSlots.getICDataBase ()
    let slotSize = int64 Js.Runtime.Context.ICDataSlotSize
    let wtFlag = int32 Js.Runtime.Context.ICGuardSentinel.WriteTransitionFlag
    let computedFlag = int32 Js.Runtime.Context.ICGuardSentinel.ComputedOwnShape
    let inspectSlots (beforeSlot: int64) (afterSlot: int64) =
        let mutable polyNamedFound = false
        let mutable wtIntactFound = false
        let mutable polyDynFound = false
        for idx = int beforeSlot to int afterSlot - 1 do
            let addr = nativeint (slotBase + int64 idx * slotSize)
            let count = Marshal.ReadInt32(addr, 0)
            let pv0 = Marshal.ReadInt32(addr, 20)
            let s1 = Marshal.ReadInt64(addr, 24)
            if count >= 2 && count <= 4 && pv0 = 0 then
                polyNamedFound <- true
            if count >= 2 && count <= 4 && pv0 = computedFlag then
                polyDynFound <- true
            if (pv0 &&& wtFlag) <> 0 && s1 <> 0xDEADBEEFL && s1 <> 0L then
                wtIntactFound <- true
        expect "expected at least one 2..4-entry polymorphic Named IC slot" polyNamedFound
        expect "expected at least one 2..4-entry polymorphic Computed/Dynamic IC slot" polyDynFound
        expect "expected WriteTransition IC slot with intact expectedProtoRef at +24" wtIntactFound
    try
        environment options (fun () ->
            let beforeSlot = Js.Compile.IcSlots.getICSlotCount ()
            let entry = Engine.compilePageScript jit source
            let afterSlot = Js.Compile.IcSlots.getICSlotCount ()
            let r1 = Engine.runWithHeapNamedWithoutCheckpoint "b4-prop-polyic-run1" entry
            expectNumber "propPolyIc run1" expectedTotal r1
            inspectSlots beforeSlot afterSlot

            Js.Compile.IcSlots.invalidateAllICSlots ()
            let r2 = Engine.runWithHeapNamedWithoutCheckpoint "b4-prop-polyic-run2-post-invalidate" entry
            expectNumber "propPolyIc run2 post-invalidate" expectedTotal r2
            inspectSlots beforeSlot afterSlot

            Js.Compile.IcSlots.invalidateAllICSlots ()
            environment (options @ [ "JS_GC_STRESS","1" ]) (fun () ->
                let r3 = Engine.runWithHeapNamedWithoutCheckpoint "b4-prop-polyic-run3-gc-stress" entry
                expectNumber "propPolyIc run3 gc-stress" expectedTotal r3))
    finally
        Js.Program.resetForNavigation()

let private jsAddSlowGcPoison _depth =
    let jit = Js.Program.ensureJitInitialized()
    // Verify explicit root metadata for js_add_slow / js_add_slow_runtime in JavaScriptPack.
    expect "js_add_slow must have ResultIsRoot" (Js.IR.BuiltinMetadata.resultRootKind "js_add_slow" = Js.IR.BuiltinMetadata.ResultIsRoot)
    expect "js_add_slow_runtime must have ResultIsRoot" (Js.IR.BuiltinMetadata.resultRootKind "js_add_slow_runtime" = Js.IR.BuiltinMetadata.ResultIsRoot)
    expect "js_add_slow must root both args" (Js.IR.BuiltinMetadata.builtinRootArgMask "js_add_slow" 2 = [| true; true |])
    expect "js_add_slow_runtime must root both args" (Js.IR.BuiltinMetadata.builtinRootArgMask "js_add_slow_runtime" 2 = [| true; true |])
    let oldPoison = Js.Runtime.Builtins.setGcPoison true
    try
        let options = [ "JS_BASELINE_V4","1"; "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","1"
                        "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0"
                        "JS_GC_STRESS","1"; "JS_GC_VERIFY","1" ]
        let source = """
function testAddSlowGc() {
    var acc = 0;
    for (var i = 0; i < 60; i++) {
        var e = new TypeError("boom_" + i);
        var s1 = "prefix_" + e;
        var s2 = ("TypeError_" + i) + ("_tail_" + (i * 3));
        var trash = [i, { a: s1, b: s2 }, [1, 2, 3, 4]];
        if (s1.indexOf("TypeError: boom_" + i) !== 7) throw new Error("bad s1: " + s1);
        if (s2.indexOf("TypeError_") !== 0) throw new Error("bad s2: " + s2);
        acc += s1.length + s2.length + trash[2].length;
    }
    return acc;
}
testAddSlowGc()
"""
        let actual, trace = runTieredPageScript "stack-js-add-slow-gc-poison" options source
        expect "jsAddSlowGcPoison expected backedge tier entry" (trace.Contains("[tier-enter] backedge FuncId=1 ",StringComparison.Ordinal))
        expectNumber "jsAddSlowGcPoison result" 2942 actual
    finally
        Js.Runtime.Builtins.setGcPoison oldPoison |> ignore
        Js.Program.resetForNavigation()

let private localEnvCallAndOsrTier depth =
    let spine = String.replicate depth "-1"
    // Unit checks for LocalEnv eligibility, const write protection, and loop-let clone rejection.
    let localConstWriteFn = fn 501 ["x"] [SVarDecl [{ Name = "c"; Kind = Const; Value = Some(EVar "x") }]; SFunctionDecl("r", fn 502 [] [SReturn(Some(EVar "c"))]); SExpr(EAssign(EVar "c", num 9)); SReturn(Some(EVar "c"))]
    let forLetCapLoop = SLoop(1, For, Some(SVarDecl [{ Name = "i"; Kind = Let; Value = Some(num 0) }]), Some(EBinary(Js.Lang.Ast.Lt, EVar "i", num 3)), Some(EAssign(EVar "i", EBinary(Js.Lang.Ast.Add, EVar "i", num 1))), [SExpr(EFunction(fn 503 [] [SReturn(Some(EVar "i"))]))])
    let forLetCapFn = fn 504 [] [forLetCapLoop; SReturn(Some(num 1))]
    let localOsrLoop = SLoop(2, While, None, Some(EBinary(Js.Lang.Ast.Lt, EVar "i", num 4)), None, [SExpr(EAssign(EVar "acc", EBinary(Js.Lang.Ast.Add, EVar "acc", EVar "i"))); SExpr(EAssign(EVar "i", EBinary(Js.Lang.Ast.Add, EVar "i", num 1)))])
    let localOsrFn = fn 505 ["n"] [SVarDecl [{ Name = "acc"; Kind = Var; Value = Some(num 0) }; { Name = "i"; Kind = Var; Value = Some(num 0) }]; SFunctionDecl("getAcc", fn 506 [] [SReturn(Some(EVar "acc"))]); localOsrLoop; SReturn(Some(call (EVar "getAcc") []))]
    expect "write to const LocalEnv must be rejected" (not (Tier.isTierFunctionEligibleWithEnvs Set.empty (Map.ofList ["c", (0, true)]) Map.empty localConstWriteFn))
    expect "for-let captured loop LocalEnv must be rejected" (not (Tier.isTierFunctionEligibleWithEnvs Set.empty (Map.ofList ["i", (0, false)]) Map.empty forLetCapFn))
    expect "LocalEnv loop with StackLocal frame should be OSR-eligible" (Tier.isTierLoopEligibleWithEnvs Set.empty (Map.ofList ["acc", (0, false)]) Map.empty localOsrFn localOsrLoop ["n"; "i"; "getAcc"])

    let oldPoison = Js.Runtime.Builtins.setGcPoison true
    try
        // 1. Call tiering with LocalEnv (captured param, var, const, catch(e), child->grandchild) + GC stress.
        let callOpts = [ "JS_BASELINE_V4","1"; "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","0"
                         "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0"
                         "JS_GC_STRESS","1"; "JS_GC_VERIFY","1" ]
        let callSource =
            "function makeCounter(start, step){" +
            "  var total = start; const k = step; var caught = 0;" +
            "  try { throw 5; } catch (e) { var readExn = function() { return e; }; caught = readExn(); }" +
            "  function inc(x){ var pad = [x, { v: x }]; total += pad[1].v * k; return function(){ return total + caught; }; }" +
            "  function get(){ return total + step; }" +
            "  return inc(3)() + inc(4)() + get()" + spine + ";" +
            "}" +
            "makeCounter(1, 2) + makeCounter(10, 3) + makeCounter(20, 4)"
        let rCall, tCall = runTieredPageScript "stack-js-tier-localenv-call" callOpts callSource
        expect "localEnvCallAndOsrTier expected call tier entry for makeCounter" (tCall.Contains("[tier-enter] call FuncId=1 ",StringComparison.Ordinal))
        // makeCounter(1,2): inc(3) -> total=7 (+5=12), inc(4) -> total=15 (+5=20), get() -> 17 => 49
        // makeCounter(10,3): inc(3) -> total=19 (+5=24), inc(4) -> total=31 (+5=36), get() -> 34 => 94
        // makeCounter(20,4): inc(3) -> total=32 (+5=37), inc(4) -> total=48 (+5=53), get() -> 52 => 142
        // Total = 49 + 94 + 142 - 3*depth = 285 - 3*depth
        expectNumber "localEnvCallAndOsrTier call result" (285 - 3*depth) rCall
        Js.Program.resetForNavigation()

        // 2. Backedge OSR with LocalEnv: pre-OSR closure + OSR loop + post-OSR closure sharing exact same b4Env!
        let osrOpts = [ "JS_BASELINE_V4","1"; "JS_HOT_CALL","0"; "JS_HOT_BACKEDGE","1"
                        "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0"
                        "JS_GC_STRESS","1"; "JS_GC_VERIFY","1" ]
        let osrSource =
            "(function(){" +
            "  var outerBias = 7;" +
            "  function osrSharedEnv(n){" +
            "    var acc = 5; var box = { v: 1 }; const mult = 2;" +
            "    function preReader(){ return acc + box.v + outerBias; }" +
            "    var postReader = null;" +
            "    for (var i = 0; i < n; i++) {" +
            "      var pad = [i, { x: i + 1 }];" +
            "      acc += mult + (pad[1].x - pad[0]);" +
            "      box = { v: box.v + 3 };" +
            "      outerBias += 1;" +
            "      if (i === 5) postReader = function(){ return acc * 10 + box.v + outerBias; };" +
            "    }" +
            "    acc += 4;" +
            "    return preReader() + postReader() + acc" + spine + ";" +
            "  }" +
            "  return osrSharedEnv(10);" +
            "})()"
        let rOsr, tOsr = runTieredPageScript "stack-js-tier-localenv-osr" osrOpts osrSource
        expect "localEnvCallAndOsrTier expected backedge OSR entry for osrSharedEnv" (tOsr.Contains("[tier-enter] backedge FuncId=2 ",StringComparison.Ordinal))
        // i=0..9 (10 iters): each iter acc += 3, box.v += 3, outerBias += 1.
        // After loop: acc = 5 + 30 = 35; +4 -> 39. box.v = 1 + 30 = 31. outerBias = 7 + 10 = 17.
        // preReader() = 39 + 31 + 17 = 87. postReader() = 39*10 + 31 + 17 = 438.
        // total = 87 + 438 + 39 - depth = 564 - depth.
        expectNumber "localEnvCallAndOsrTier backedge OSR result" (564 - depth) rOsr
    finally
        Js.Runtime.Builtins.setGcPoison oldPoison |> ignore
        Js.Program.resetForNavigation()

let private upwardChildCapturesTier depth =
    let spine = String.replicate depth "-1"
    let oldPoison = Js.Runtime.Builtins.setGcPoison true
    try
        let gcOpts =
            [ "JS_BASELINE_V4","1"; "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","0"
              "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0"
              "JS_GC_STRESS","1"; "JS_GC_VERIFY","1" ]

        // 1. Call tiering: mid has LocalEnv (ownMul) and does NOT directly read gpAcc,
        //    globalScale, or Math; only its child closure `calc` reads/writes them, across
        //    an intermediate no-env frame `pass`.
        let callSrc =
            "var globalScale = 3;" +
            "function grand(base){" +
            "  var gpAcc = base;" +
            "  function pass(step){" +
            "    function mid(x){" +
            "      var ownMul = 2;" +
            "      function calc(v){" +
            "        var pad = [v, { k: v + 1 }];" +
            "        gpAcc = gpAcc + (pad[1].k - pad[0]) + v;" +
            "        return Math.max(gpAcc, ownMul) * globalScale + ownMul;" +
            "      }" +
            "      return calc(x) + calc(x + 1)" + spine + ";" +
            "    }" +
            "    return mid(step) + mid(step + 1) + mid(step + 2);" +
            "  }" +
            "  return pass(1);" +
            "}" +
            "grand(10)"
        let rCall, tCall = runTieredPageScript "stack-js-tier-upward-call" gcOpts callSrc
        expect "upwardChildCapturesTier expected mid call tier entry" (tCall.Contains("[tier-enter] call FuncId=3 ",StringComparison.Ordinal))
        expectNumber "upwardChildCapturesTier call result" (384 - 3*depth) rCall
        Js.Program.resetForNavigation()

        // 2. Call tiering on a no-env function whose pure child closure reads globals.
        let noEnvSrc =
            "var globalScale = 3;" +
            "function outerNoEnv(n){" +
            "  function inner(v){" +
            "    var pad = [v, { x: v }];" +
            "    return Math.min(pad[1].x, 5) * globalScale;" +
            "  }" +
            "  return inner(n) + inner(n + 2)" + spine + ";" +
            "}" +
            "outerNoEnv(2) + outerNoEnv(4) + outerNoEnv(6)"
        let rNoEnv, tNoEnv = runTieredPageScript "stack-js-tier-upward-noenv" gcOpts noEnvSrc
        expect "upwardChildCapturesTier expected outerNoEnv call tier entry" (tNoEnv.Contains("[tier-enter] call FuncId=1 ",StringComparison.Ordinal))
        expectNumber "upwardChildCapturesTier no-env global child result" (75 - 3*depth) rNoEnv
        Js.Program.resetForNavigation()

        // 3. Backedge OSR: loopOwner does NOT directly read gpTotal, globalScale, or Math;
        //    child closure `stepFn` reads/mutates grandparent ParentEnv + globals across passOsr.
        let osrOpts =
            [ "JS_BASELINE_V4","1"; "JS_HOT_CALL","0"; "JS_HOT_BACKEDGE","1"
              "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0"
              "JS_GC_STRESS","1"; "JS_GC_VERIFY","1" ]
        let osrSrc =
            "var globalScale = 3;" +
            "function grandOsr(init){" +
            "  var gpTotal = init;" +
            "  function passOsr(n){" +
            "    function loopOwner(k){" +
            "      var ownBias = 4;" +
            "      function stepFn(x){" +
            "        var trash = [x, { v: x + 1 }];" +
            "        gpTotal = gpTotal + trash[1].v;" +
            "        return Math.min(x + 2, 7) * globalScale + ownBias;" +
            "      }" +
            "      var acc = 0;" +
            "      for (var i = 0; i < k; i++) {" +
            "        var pad = { a: i, b: [i, i + 1] };" +
            "        acc = acc + stepFn(pad.b[0]);" +
            "      }" +
            "      return acc + gpTotal + ownBias" + spine + ";" +
            "    }" +
            "    return loopOwner(n);" +
            "  }" +
            "  return passOsr(10);" +
            "}" +
            "grandOsr(5)"
        let rOsr, tOsr = runTieredPageScript "stack-js-tier-upward-osr" osrOpts osrSrc
        expect "upwardChildCapturesTier expected loopOwner backedge tier entry" (tOsr.Contains("[tier-enter] backedge FuncId=3 ",StringComparison.Ordinal))
        expectNumber "upwardChildCapturesTier backedge OSR result" (269 - depth) rOsr
        Js.Program.resetForNavigation()

        // 4. Script global lexical referenced only in child closure must remain rejected (non-local binding).
        let oldErr = Console.Error
        use capturedErr = new StringWriter()
        let lexActual, lexEnter =
            try
                Console.SetError capturedErr
                runTieredPageScript "stack-js-tier-upward-globallex" gcOpts
                    ("let topLex = 11;" +
                     "function usesLexInChild(x){ function inner(){ return topLex + x; } return inner()" + spine + "; }" +
                     "usesLexInChild(1) + usesLexInChild(2) + usesLexInChild(3)")
            finally Console.SetError oldErr
        let lexSkip = capturedErr.ToString()
        expect "child reading script global lexical must not enter tier" (not (lexEnter.Contains("[tier-enter]",StringComparison.Ordinal)))
        expect "child reading script global lexical should log tier-skip" (lexSkip.Contains("[tier-skip] call FuncId=1 ",StringComparison.Ordinal))
        expectNumber "upwardChildCapturesTier global lexical fallback result" (39 - 3*depth) lexActual
    finally
        Js.Runtime.Builtins.setGcPoison oldPoison |> ignore
        Js.Program.resetForNavigation()

let private intrinsicsAndBuiltinsTier depth =
    let spine = String.replicate depth "-1"
    // Unit eligibility checks for EIntrinsic and EBuiltinCall allow/reject rules.
    let allowedIntrinsicFn =
        fn 601 ["o"; "k"; "v"]
            [ SExpr(call (EIntrinsic Js.Lang.Ast.DefineData) [EVar "o"; EVar "k"; EVar "v"; ELiteral(LBool false)])
              SExpr(call (EIntrinsic Js.Lang.Ast.DefineAccessor) [EVar "o"; EVar "k"; EFunction(fn 602 [] [SReturn(Some(num 1))]); ELiteral LUndefined])
              SExpr(call (ERead(EIntrinsic Js.Lang.Ast.DirectEval, Computed(ELiteral(LNumber(float Js.QuoteLang.JsHeap.IteratorIntrinsic.copyDataProperties))), false)) [EVar "o"; EObject []])
              SReturn(Some(EVar "o")) ]
    let makeArgsFn =
        fn 603 []
            [ SExpr(call (ERead(EIntrinsic Js.Lang.Ast.DirectEval, Computed(ELiteral(LNumber(float Js.QuoteLang.JsHeap.IteratorIntrinsic.makeArguments))), false)) [ELiteral LUndefined; ELiteral LUndefined; ELiteral LUndefined])
              SReturn(Some(num 1)) ]
    let bareDirectEvalFn =
        fn 604 []
            [ SReturn(Some(EIntrinsic Js.Lang.Ast.DirectEval)) ]
    let safeBuiltinsFn =
        fn 605 ["x"; "f"; "args"]
            [ SVarDecl [ { Name = "s"; Kind = Var; Value = Some(EBuiltinCall("to_string", [EVar "x"])) }
                         { Name = "re"; Kind = Var; Value = Some(EBuiltinCall("regex_compile", [ELiteral(LString "a"); ELiteral(LString "")])) }
                         { Name = "o"; Kind = Var; Value = Some(EBuiltinCall("obj_create", [ELiteral LNull])) }
                         { Name = "r1"; Kind = Var; Value = Some(EBuiltinCall("fn_apply", [EVar "f"; ELiteral LUndefined; EVar "args"])) }
                         { Name = "r2"; Kind = Var; Value = Some(EBuiltinCall("js_construct_apply", [EVar "f"; EVar "args"; ELiteral LUndefined])) } ]
              SReturn(Some(EVar "o")) ]
    let privGetFn = fn 606 ["o"] [SReturn(Some(EBuiltinCall("js_private_get", [EVar "o"; num 1])))]
    let unknownBuiltinFn = fn 607 ["o"] [SReturn(Some(EBuiltinCall("js_object_freeze", [EVar "o"])))]
    let dynamicImportFn =
        fn 608 []
            [ SExpr(call (ERead(EIntrinsic Js.Lang.Ast.DirectEval, Computed(ELiteral(LNumber(float Js.QuoteLang.JsHeap.IteratorIntrinsic.dynamicImport))), false)) [ELiteral(LString "./x.js"); num 0])
              SReturn(Some(num 1)) ]
    let newTargetFn =
        fn 609 []
            [ SReturn(Some(call (ERead(EIntrinsic Js.Lang.Ast.DirectEval, Computed(ELiteral(LNumber(float Js.QuoteLang.JsHeap.IteratorIntrinsic.getNewTarget))), false)) [EThis])) ]
    let withHasBindingFn =
        fn 610 ["o"]
            [ SReturn(Some(call (ERead(EIntrinsic Js.Lang.Ast.DirectEval, Computed(ELiteral(LNumber(float Js.QuoteLang.JsHeap.IteratorIntrinsic.withHasBinding))), false)) [EVar "o"; ELiteral(LString "x")])) ]

    expect "EIntrinsic DefineData/DefineAccessor/CopyDataProperties should be eligible" (Tier.isTierFunctionEligible Set.empty allowedIntrinsicFn)
    expect "RealmIntrinsicCall MakeArguments should be eligible" (Tier.isTierFunctionEligible Set.empty makeArgsFn)
    expect "bare EIntrinsic DirectEval must be rejected" (not (Tier.isTierFunctionEligible Set.empty bareDirectEvalFn))
    expect "DynamicImport realm intrinsic must be rejected" (not (Tier.isTierFunctionEligible Set.empty dynamicImportFn))
    expect "NewTarget realm intrinsic must be rejected" (not (Tier.isTierFunctionEligible Set.empty newTargetFn))
    expect "WithHasBinding realm intrinsic must be rejected" (not (Tier.isTierFunctionEligible Set.empty withHasBindingFn))
    expect "safe allocating EBuiltinCalls should be eligible" (Tier.isTierFunctionEligible Set.empty safeBuiltinsFn)
    expect "js_private_get EBuiltinCall should be eligible" (Tier.isTierFunctionEligible Set.empty privGetFn)
    expect "non-allowlisted EBuiltinCall must be rejected" (not (Tier.isTierFunctionEligible Set.empty unknownBuiltinFn))

    let oldPoison = Js.Runtime.Builtins.setGcPoison true
    try
        let jit = Js.Program.ensureJitInitialized()
        // 1. Direct JsIR->HL->machine-code execution of EBuiltinCall("obj_create", [LNull]) under GC stress.
        let objCreateWorker =
            fn 1 ["x"]
                [ SVarDecl [ { Name = "o"; Kind = Var; Value = Some(EBuiltinCall("obj_create", [ELiteral LNull])) } ]
                  SExpr(EWrite(EVar "o", Named "v", EBinary(Js.Lang.Ast.Add, EVar "x", num 10), true))
                  SExpr(EVar "o")
                  SReturn(Some(ERead(EVar "o", Named "v", false))) ]
        match Tier.tryCompileTierFunction objCreateWorker with
        | Error why -> failwithf "obj_create tier compilation failed: %s" why
        | Ok (hlProg, _) ->
            let invokeBody =
                match hlProg.Main with
                | HL.LetRec([(entry, pars, restOpt, bodyExpr)], HL.Var _) ->
                    HL.LetRec([(entry, pars, restOpt, bodyExpr)], HL.JsCall(HL.Var entry, [HL.Lit HL.LUndefined; HL.Const(smi 32)]))
                | _ -> failwith "unexpected tryCompileTierFunction HL shape for obj_create"
            environment [ "JS_GC_STRESS","1"; "JS_GC_VERIFY","1" ] (fun () ->
                let backend = Js.Asm.Backend.current ()
                let addr = Engine.compileIRToMachineCode backend jit invokeBody
                let entryFn = Marshal.GetDelegateForFunctionPointer<Engine.CompiledFuncWithHeap>(addr)
                let actual = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-tier-obj-create" entryFn
                expectNumber "obj_create tier result" 42 actual)
        Js.Program.resetForNavigation()

        let gcCallOpts =
            [ "JS_BASELINE_V4","1"; "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","0"
              "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0"
              "JS_GC_STRESS","1"; "JS_GC_VERIFY","1" ]

        // 2. Call tiering with DefineData, DefineAccessor, CopyDataProperties, ClassDefineMembers,
        //    to_string (template literal), regex_compile, fn_apply (spread call), js_construct_apply (spread new).
        let callSource =
            "function sum3(a, b, c) { return a + b + c; }" +
            "function workIntrinsics(n, keyName) {" +
            "  class Box {" +
            "    constructor(a, b) { this.a = a; this.b = b; }" +
            "    get total() { return this.a + this.b; }" +
            "    static make(a, b) { return new Box(a, b); }" +
            "  }" +
            "  var args = [n, n + 1];" +
            "  var box = new Box(...args);" +
            "  var box2 = Box.make(n + 2, n + 3);" +
            "  var baseObj = {" +
            "    [keyName]: box.total," +
            "    _v: 5," +
            "    get acc() { return this._v + box2.total; }," +
            "    set acc(v) { this._v = v; }" +
            "  };" +
            "  baseObj.acc = 10;" +
            "  var spreadObj = { ...baseObj, tail: 3 };" +
            "  var text = `item_${n}_${spreadObj[keyName]}`;" +
            "  var re = /^item_(\\d+)_(\\d+)$/;" +
            "  var m = re.exec(text);" +
            "  var spreadSum = sum3(...[n, box.total, box2.total]);" +
            "  return (m ? m[1].length + m[2].length : 0) + spreadObj[keyName] + spreadObj.tail + baseObj.acc + spreadSum" + spine + ";" +
            "}" +
            "workIntrinsics(10, 'k') + workIntrinsics(20, 'k') + workIntrinsics(30, 'k')"
        let rCall, tCall = runTieredPageScript "stack-js-tier-intrinsics-call" gcCallOpts callSource
        expect "intrinsicsAndBuiltinsTier expected workIntrinsics call tier entry" (tCall.Contains("[tier-enter] call FuncId=2 ",StringComparison.Ordinal))
        expectNumber "intrinsicsAndBuiltinsTier call result" (627 - 3*depth) rCall
        Js.Program.resetForNavigation()

        // 3. Backedge OSR under GC stress with intrinsics + builtins inside the hot loop.
        let gcOsrOpts =
            [ "JS_BASELINE_V4","1"; "JS_HOT_CALL","0"; "JS_HOT_BACKEDGE","1"
              "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0"
              "JS_GC_STRESS","1"; "JS_GC_VERIFY","1" ]
        let osrSource =
            "function add2(x, y) { return x + y; }" +
            "function osrIntrinsics(n, keyName) {" +
            "  class Pair { constructor(x, y) { this.x = x; this.y = y; } sum() { return this.x + this.y; } }" +
            "  var total = 0;" +
            "  for (var i = 1; i <= n; i++) {" +
            "    var p = new Pair(...[i, i + 1]);" +
            "    var obj = { [keyName]: p.sum(), get dbl() { return this[keyName] * 2; } };" +
            "    var copy = { ...obj, bonus: 1 };" +
            "    var tag = `k_${i}_${copy.dbl}`;" +
            "    var hit = /^k_(\\d+)_(\\d+)$/.test(tag);" +
            "    total = total + add2(...[copy[keyName], copy.bonus]) + (hit ? 1 : 0);" +
            "  }" +
            "  return total" + spine + ";" +
            "}" +
            "osrIntrinsics(8, 'v')"
        // Each iter i=1..8: p.sum() = 2i+1, dbl = 4i+2, add2(2i+1, 1) + 1 = 2i+3.
        // sum_{i=1..8} (2i + 3) = 2*36 + 24 = 96.
        let rOsr, tOsr = runTieredPageScript "stack-js-tier-intrinsics-osr" gcOsrOpts osrSource
        expect "intrinsicsAndBuiltinsTier expected osrIntrinsics backedge tier entry" (tOsr.Contains("[tier-enter] backedge FuncId=2 ",StringComparison.Ordinal))
        expectNumber "intrinsicsAndBuiltinsTier backedge OSR result" (96 - depth) rOsr
    finally
        Js.Runtime.Builtins.setGcPoison oldPoison |> ignore
        Js.Program.resetForNavigation()

let private primitiveStringWriteGuard depth =
    let spine = String.replicate depth "-1"
    let oldPoison = Js.Runtime.Builtins.setGcPoison true
    try
        let opts =
            [ "JS_BASELINE_V4","1"; "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","0"
              "JS_BASELINE_V4_DEFER_BODIES","0"
              "JS_GC_STRESS","1"; "JS_GC_VERIFY","1" ]
        let source =
            "function checkPrim() {" +
            "  var s = 'Type' + 'Error';" +
            "  s.foo = 123;" +
            "  s[0] = 'X';" +
            "  s['bar'] = 456;" +
            "  s[1.5] = 789;" +
            "  s[Symbol.toStringTag] = 'bad';" +
            "  if (s !== 'TypeError' || s.charCodeAt(0) !== 84 || s.charCodeAt(1) !== 121 || s.length !== 9) throw new Error('corrupted: ' + s);" +
            "  var threw1 = false;" +
            "  try { Object.defineProperty(s, 'x', { value: 1 }); } catch (e) { threw1 = e instanceof TypeError; }" +
            "  var threw2 = false;" +
            "  try { Reflect.defineProperty(s, 'x', { value: 1 }); } catch (e) { threw2 = e instanceof TypeError; }" +
            "  var threw3 = false;" +
            "  try { Object.defineProperty(42, 'x', { value: 1 }); } catch (e) { threw3 = e instanceof TypeError; }" +
            "  (42).foo = 1; (true)['bar'] = 2;" +
            "  if (!threw1 || !threw2 || !threw3) throw new Error('missing TypeError');" +
            "  if (s !== 'TypeError') throw new Error('corrupted after defineProperty: ' + s);" +
            "  return 100" + spine + ";" +
            "}" +
            "checkPrim()"
        let actual, _ = runTieredPageScript "stack-js-primitive-string-write-guard" opts source
        expectNumber "primitiveStringWriteGuard result" (100 - depth) actual
    finally
        Js.Runtime.Builtins.setGcPoison oldPoison |> ignore
        Js.Program.resetForNavigation()

let private proxyGetOwnPropertyDescriptorGcPoison depth =
    let spine = String.replicate depth "-1"
    let oldPoison = Js.Runtime.Builtins.setGcPoison true
    try
        let opts =
            [ "JS_BASELINE_V4","1"; "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","0"
              "JS_BASELINE_V4_DEFER_BODIES","0"
              "JS_GC_STRESS","1"; "JS_GC_VERIFY","1" ]
        let source =
            "function testProxyGopd() {" +
            "  var target = { a: 1, b: 2 };" +
            "  Object.defineProperty(target, 'locked', { value: 77, writable: false, enumerable: true, configurable: false });" +
            "  var getterFn = function() { return 99; };" +
            "  var calls = 0;" +
            "  var p = new Proxy(target, {" +
            "    getOwnPropertyDescriptor: function(t, prop) {" +
            "      calls++;" +
            "      var trash = [1, 2, 3, { k: prop }];" +
            "      var tmp = {}; Object.defineProperty(tmp, 'z', { value: trash.length });" +
            "      if (prop === 'a') return { value: t.a + tmp.z, enumerable: true, configurable: true };" +
            "      if (prop === 'acc') return { get: getterFn, configurable: true };" +
            "      if (prop === 'missing') return undefined;" +
            "      if (prop === 'badNonConfig') return { value: 1, configurable: false };" +
            "      if (prop === 'badType') return 42;" +
            "      if (prop === 'locked') return { value: 78, writable: false, enumerable: true, configurable: false };" +
            "      return undefined;" +
            "    }" +
            "  });" +
            "  var d1 = Object.getOwnPropertyDescriptor(p, 'a');" +
            "  var d2 = Reflect.getOwnPropertyDescriptor(p, 'a');" +
            "  if (d1.value !== 5 || d1.writable !== false || d1.enumerable !== true || d1.configurable !== true) throw new Error('bad d1');" +
            "  if (d2.value !== 5 || d2.writable !== false || calls !== 2) throw new Error('bad d2');" +
            "  var da = Object.getOwnPropertyDescriptor(p, 'acc');" +
            "  if (da.get !== getterFn || da.set !== undefined || da.enumerable !== false || da.configurable !== true) throw new Error('bad da');" +
            "  if (Object.getOwnPropertyDescriptor(p, 'missing') !== undefined) throw new Error('bad missing');" +
            "  var pFall = new Proxy(new Proxy(target, {}), {});" +
            "  if (Reflect.getOwnPropertyDescriptor(pFall, 'b').value !== 2) throw new Error('bad fallthrough');" +
            "  var t1 = false, t2 = false, t3 = false, t4 = false;" +
            "  try { Object.getOwnPropertyDescriptor(p, 'locked'); } catch (e) { t1 = e instanceof TypeError; }" +
            "  try { Reflect.getOwnPropertyDescriptor(p, 'badNonConfig'); } catch (e) { t2 = e instanceof TypeError; }" +
            "  try { Object.getOwnPropertyDescriptor(p, 'badType'); } catch (e) { t3 = e instanceof TypeError; }" +
            "  var pDrop = new Proxy(target, { getOwnPropertyDescriptor: function() { return undefined; } });" +
            "  try { Object.getOwnPropertyDescriptor(pDrop, 'locked'); } catch (e) { t4 = e instanceof TypeError; }" +
            "  if (!t1 || !t2 || !t3 || !t4) throw new Error('missing invariant TypeError: ' + t1 + ',' + t2 + ',' + t3 + ',' + t4);" +
            "  return 200" + spine + ";" +
            "}" +
            "testProxyGopd()"
        let actual, _ = runTieredPageScript "stack-js-proxy-gopd-gc-poison" opts source
        expectNumber "proxyGetOwnPropertyDescriptorGcPoison result" (200 - depth) actual
    finally
        Js.Runtime.Builtins.setGcPoison oldPoison |> ignore
        Js.Program.resetForNavigation()

let private restParametersTier depth =
    let spine = String.replicate depth "-1"
    // Unit eligibility checks for rest parameter functions, child functions, and OSR loops.
    let childRest = { fn 702 ["b"] [SReturn(Some(EBinary(Js.Lang.Ast.Add, EVar "b", ERead(EVar "cr", Named "length", false))))] with RestParameter = Some "cr" }
    let outerRest =
        { fn 701 ["a"]
            [ SFunctionDecl("child", childRest)
              SReturn(Some(EBinary(Js.Lang.Ast.Add, EBinary(Js.Lang.Ast.Add, EVar "a", ERead(EVar "r", Named "length", false)), call (EVar "child") [num 5; num 6; num 7]))) ]
          with RestParameter = Some "r" }
    let dupRest = { fn 703 ["r"] [SReturn(Some(EVar "r"))] with RestParameter = Some "r" }
    let osrLoop = SLoop(1, For, Some(SVarDecl [{ Name = "i"; Kind = Var; Value = Some(num 0) }]), Some(EBinary(Js.Lang.Ast.Lt, EVar "i", ERead(EVar "r", Named "length", false))), Some(EAssign(EVar "i", EBinary(Js.Lang.Ast.Add, EVar "i", num 1))), [SExpr(EAssign(EVar "sum", EBinary(Js.Lang.Ast.Add, EVar "sum", ERead(EVar "r", Computed(EVar "i"), false))))])
    let osrRestFn =
        { fn 704 ["base"]
            [ SVarDecl [{ Name = "sum"; Kind = Var; Value = Some(EVar "base") }; { Name = "i"; Kind = Var; Value = Some(num 0) }]
              osrLoop
              SReturn(Some(EVar "sum")) ]
          with RestParameter = Some "r" }
    expect "rest parameter outer + child should be tier-eligible" (Tier.isTierFunctionEligible Set.empty outerRest)
    expect "duplicate rest parameter name must be rejected" (not (Tier.isTierFunctionEligible Set.empty dupRest))
    expect "rest parameter loop should be OSR-eligible" (Tier.isTierLoopEligible Set.empty osrRestFn osrLoop ["base"; "r"; "sum"; "i"])

    let oldPoison = Js.Runtime.Builtins.setGcPoison true
    try
        let callOpts =
            [ "JS_BASELINE_V4","1"; "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","0"
              "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0"
              "JS_GC_STRESS","1"; "JS_GC_VERIFY","1" ]
        let callSource =
            "function outerRest(a, ...rest) {" +
            "  var pad = [a, rest.slice(), { n: rest.length }];" +
            "  function inner(b, ...more) {" +
            "    var tmp = [rest[0], more[0], more[1]];" +
            "    return a + rest.length + rest[1] + b + more.length + tmp[1] + tmp[2];" +
            "  }" +
            "  return inner(pad[2].n, 20, 30) + pad[0];" +
            "}" +
            "function plainRest(x, ...ys) {" +
            "  var arr = ys.map(function(v) { return v + 1; });" +
            "  return x + ys.length + arr[0] + arr[1];" +
            "}" +
            "outerRest(10, 4, 5) + outerRest(10, 4, 5) + plainRest(1, 2, 3) + plainRest(1, 2, 3)" + spine
        // outerRest(10, 4, 5): inner(2, 20, 30) = 10 + 2 + 5 + 2 + 2 + 20 + 30 = 71; + pad[0]=10 => 81.
        // plainRest(1, 2, 3): 1 + 2 + 3 + 4 = 10.
        // Total = 81 + 81 + 10 + 10 = 182.
        let rCall, tCall = runTieredPageScript "stack-js-tier-rest-call" callOpts callSource
        expect "restParametersTier expected outerRest call tier entry" (tCall.Contains("[tier-enter] call FuncId=1 ",StringComparison.Ordinal))
        expect "restParametersTier expected plainRest call tier entry" (tCall.Contains("[tier-enter] call FuncId=3 ",StringComparison.Ordinal))
        expectNumber "restParametersTier call result" (182 - depth) rCall
        Js.Program.resetForNavigation()

        let osrOpts =
            [ "JS_BASELINE_V4","1"; "JS_HOT_CALL","0"; "JS_HOT_BACKEDGE","1"
              "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0"
              "JS_GC_STRESS","1"; "JS_GC_VERIFY","1" ]
        let osrSource =
            "function sumRestLoop(base, ...vals) {" +
            "  var acc = base;" +
            "  var getVals = function() { return vals; };" +
            "  for (var i = 0; i < vals.length; i++) {" +
            "    var trash = { i: i, arr: [i, vals[i]] };" +
            "    acc += trash.arr[1] + getVals().length;" +
            "  }" +
            "  return acc" + spine + ";" +
            "}" +
            "sumRestLoop(10, 1, 2, 3, 4, 5, 6)"
        // base=10, 6 vals (1..6 => sum=21), each iter adds getVals().length=6 => +36. Total = 67.
        let rOsr, tOsr = runTieredPageScript "stack-js-tier-rest-osr" osrOpts osrSource
        expect "restParametersTier expected sumRestLoop backedge tier entry" (tOsr.Contains("[tier-enter] backedge FuncId=1 ",StringComparison.Ordinal))
        expectNumber "restParametersTier osr result" (67 - depth) rOsr
    finally
        Js.Runtime.Builtins.setGcPoison oldPoison |> ignore
        Js.Program.resetForNavigation()

let private argumentsAndIntrinsicsTier depth =
    let spine = String.replicate depth "-1"
    // Unit eligibility checks for child CalleeBinding, top-level CalleeBinding, and OSR tail CalleeBinding guard.
    let makeArgsStmt =
        SExpr(ECall(ERead(EIntrinsic Js.Lang.Ast.DirectEval, Computed(ELiteral(LNumber(float Js.QuoteLang.JsHeap.IteratorIntrinsic.makeArguments))), false), Some(ELiteral LUndefined), [EVar "arguments"; EVar "%callee"; ELiteral(LBool false)], Plain, false))
    let childSloppyArgs =
        { fn 802 [] [ makeArgsStmt; SReturn(Some(ERead(EVar "arguments", Named "length", false))) ] with
            RestParameter = Some "arguments"
            CalleeBinding = Some "%callee" }
    let parentWithSloppyChild =
        fn 801 []
            [ SFunctionDecl("inner", childSloppyArgs)
              SReturn(Some(call (EVar "inner") [num 10; num 20])) ]
    let loopStmt =
        SLoop(1, For, Some(SVarDecl [{ Name = "i"; Kind = Var; Value = Some(num 0) }]), Some(EBinary(Js.Lang.Ast.Lt, EVar "i", ERead(EVar "arguments", Named "length", false))), Some(EAssign(EVar "i", EBinary(Js.Lang.Ast.Add, EVar "i", num 1))), [SExpr(EAssign(EVar "acc", EBinary(Js.Lang.Ast.Add, EVar "acc", ERead(EVar "arguments", Computed(EVar "i"), false))))])
    let sloppyOsrFn =
        { fn 803 []
            [ makeArgsStmt
              SVarDecl [{ Name = "acc"; Kind = Var; Value = Some(num 0) }; { Name = "i"; Kind = Var; Value = Some(num 0) }]
              loopStmt
              SReturn(Some(EVar "acc")) ] with
            RestParameter = Some "arguments"
            CalleeBinding = Some "%callee" }
    let badTailLoop =
        SLoop(2, While, None, Some(ELiteral(LBool true)), None, [SExpr(EVar "%callee"); SBreak None])
    let badTailFn =
        { fn 804 []
            [ makeArgsStmt
              badTailLoop
              SReturn(Some(num 0)) ] with
            RestParameter = Some "arguments"
            CalleeBinding = Some "%callee" }
    expect "child sloppy CalleeBinding + MakeArguments should be eligible" (Tier.isTierFunctionEligible Set.empty parentWithSloppyChild)
    expect "top-level sloppy CalleeBinding + MakeArguments should be eligible" (Tier.isTierFunctionEligible Set.empty childSloppyArgs)
    expect "sloppy CalleeBinding OSR loop should be eligible" (Tier.isTierLoopEligible Set.empty sloppyOsrFn loopStmt ["arguments"; "acc"; "i"; "%callee"])
    expect "sloppy CalleeBinding mentioned in OSR tail must be rejected" (not (Tier.isTierLoopEligible Set.empty badTailFn badTailLoop ["arguments"; "%callee"]))

    let oldPoison = Js.Runtime.Builtins.setGcPoison true
    try
        let callOpts =
            [ "JS_BASELINE_V4","1"; "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","0"
              "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0"
              "JS_GC_STRESS","1"; "JS_GC_VERIFY","1" ]

        // 1. Strict arguments (length, indexed read, Array.from, strict callee descriptor + TypeError)
        //    both in a top-level tiered function and in a child function.
        //    Note: uses `arguments['callee']` / `Reflect.get(arguments, 'callee')` because
        //    `arguments.callee` is seeded to `ICGet` and `ic_slow_get` currently reads array-companion
        //    slots without checking accessor flags (pre-existing runtime bug in Builtins.fs).
        let strictSource =
            "function strictArgsTop(x) {" +
            "  'use strict';" +
            "  var arr = Array.from(arguments);" +
            "  if (Array.isArray(arguments)) return 750 + arguments.length;" +
            "  var d = Object.getOwnPropertyDescriptor(arguments, 'callee');" +
            "  if (!d || typeof d.get !== 'function' || typeof d.set !== 'function' || d.enumerable || d.configurable) return 740;" +
            "  var calleeThrew = 0;" +
            "  try { void arguments['callee']; calleeThrew = 1; } catch (e) { calleeThrew = (e instanceof TypeError) ? 2 : 3; }" +
            "  if (calleeThrew !== 2) return 700 + calleeThrew;" +
            "  function strictChild(y) {" +
            "    'use strict';" +
            "    var cArr = Array.from(arguments);" +
            "    var childThrew = 0;" +
            "    try { void Reflect.get(arguments, 'callee'); childThrew = 1; } catch (e) { childThrew = (e instanceof TypeError) ? 2 : 3; }" +
            "    if (childThrew !== 2) return 800 + childThrew;" +
            "    return arguments.length + arguments[0] + arguments[1] + cArr[2] + y;" +
            "  }" +
            "  var cr = strictChild(5, 6, 7);" +
            "  if (cr !== 26) return 6000 + (cr | 0);" +
            "  return arguments.length + arguments[0] + arguments[1] + arr[2] + x + cr" + spine + ";" +
            "}" +
            "strictArgsTop(10, 20, 30) + strictArgsTop(10, 20, 30)"
        let rStrict, tStrict = runTieredPageScript "stack-js-tier-strict-args" callOpts strictSource
        expect "argumentsAndIntrinsicsTier expected strictArgsTop call tier entry" (tStrict.Contains("[tier-enter] call FuncId=1 ",StringComparison.Ordinal))
        expectNumber "argumentsAndIntrinsicsTier strict arguments result" (198 - 2*depth) rStrict
        Js.Program.resetForNavigation()

        // 2. Sloppy arguments + arguments.callee identity (top-level + nested child),
        //    mapped arguments mutation, and OSR loop with sloppy arguments.
        let sloppySource =
            "function sloppyTop(a, b) {" +
            "  var pad = [arguments.length, { k: a }];" +
            "  if (arguments.callee !== sloppyTop) throw new Error('top callee mismatch');" +
            "  a = a + 1;" +
            "  var mapped = arguments[0];" +
            "  function sloppyChild(c) {" +
            "    if (arguments.callee !== sloppyChild) throw new Error('child callee mismatch');" +
            "    function sloppyGrandchild() {" +
            "      if (arguments.callee !== sloppyGrandchild) throw new Error('grandchild callee mismatch');" +
            "      return arguments.length + arguments[0];" +
            "    }" +
            "    return arguments.length + arguments[1] + c + sloppyGrandchild(9);" +
            "  }" +
            "  return pad[0] + mapped + b + sloppyChild(4, 8)" + spine + ";" +
            "}" +
            "sloppyTop(10, 20) + sloppyTop(10, 20)"
        // sloppyGrandchild(9): 1 + 9 = 10; sloppyChild(4, 8): 2 + 8 + 4 + 10 = 24
        // sloppyTop(10, 20): 2 + 11 + 20 + 24 = 57; * 2 = 114.
        let rSloppy, tSloppy = runTieredPageScript "stack-js-tier-sloppy-args" callOpts sloppySource
        expect "argumentsAndIntrinsicsTier expected sloppyTop call tier entry" (tSloppy.Contains("[tier-enter] call FuncId=1 ",StringComparison.Ordinal))
        expectNumber "argumentsAndIntrinsicsTier sloppy arguments result" (114 - 2*depth) rSloppy
        Js.Program.resetForNavigation()

        let osrOpts =
            [ "JS_BASELINE_V4","1"; "JS_HOT_CALL","0"; "JS_HOT_BACKEDGE","1"
              "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0"
              "JS_GC_STRESS","1"; "JS_GC_VERIFY","1" ]
        let sloppyOsrSource =
            "function sloppyArgsLoop(n) {" +
            "  var sum = 0;" +
            "  for (var i = 0; i < n; i++) {" +
            "    var arr = Array.from(arguments);" +
            "    sum += arr[0] + arr[1] + (arguments.callee === sloppyArgsLoop ? 1 : 0);" +
            "  }" +
            "  return sum" + spine + ";" +
            "}" +
            "sloppyArgsLoop(6, 3)"
        // Each iter (6 times): 6 + 3 + 1 = 10; total = 60.
        let rSloppyOsr, tSloppyOsr = runTieredPageScript "stack-js-tier-sloppy-args-osr" osrOpts sloppyOsrSource
        expect "argumentsAndIntrinsicsTier expected sloppyArgsLoop backedge tier entry" (tSloppyOsr.Contains("[tier-enter] backedge FuncId=1 ",StringComparison.Ordinal))
        expectNumber "argumentsAndIntrinsicsTier sloppy arguments OSR result" (60 - depth) rSloppyOsr
        Js.Program.resetForNavigation()

        // 3. Destructuring ([a, ...rest], { a, ...rest }), object spread ({ ...obj }),
        //    #privateField reads/writes/in, derived class super()/super.m(), and BigInt literal.
        let featuresSource =
            "function testIntrinsicsAndBuiltins(xs, obj, start) {" +
            "  var [first, ...tail] = xs;" +
            "  var { a, ...restObj } = obj;" +
            "  var spread = { ...restObj, z: first };" +
            "  var assigned = Object.assign({ w: 1 }, spread);" +
            "  class Base {" +
            "    #secret = 10;" +
            "    constructor(v) { this.#secret = v; }" +
            "    readSecret() { return this.#secret; }" +
            "    writeSecret(v) { this.#secret = v; }" +
            "    hasSecret(other) { return #secret in other; }" +
            "    baseVal() { return 7; }" +
            "  }" +
            "  class Derived extends Base {" +
            "    #tag = 5;" +
            "    constructor(v) { super(v); this.#tag = v + 1; }" +
            "    total() { return this.readSecret() + this.#tag + super.baseVal(); }" +
            "  }" +
            "  var d = new Derived(start);" +
            "  d.writeSecret(start + 2);" +
            "  var big = 9007199254740993n;" +
            "  var bigOk = (big - 9007199254740990n) === 3n ? 1 : 0;" +
            "  var hasOk = d.hasSecret(d) && !d.hasSecret({}) ? 1 : 0;" +
            "  return a + tail.length + tail[1] + assigned.b + assigned.z + assigned.w + d.total() + bigOk + hasOk" + spine + ";" +
            "}" +
            "testIntrinsicsAndBuiltins([2, 4, 6], { a: 3, b: 8 }, 10) + testIntrinsicsAndBuiltins([2, 4, 6], { a: 3, b: 8 }, 10)"
        // first=2, tail=[4,6] (len=2, tail[1]=6), a=3, restObj={b:8}, spread={b:8,z:2}, assigned={w:1,b:8,z:2}
        // d.writeSecret(12), d.#tag=11, super.baseVal()=7 -> d.total() = 12 + 11 + 7 = 30
        // sum = 3 + 2 + 6 + 8 + 2 + 1 + 30 + 1 + 1 = 54; * 2 = 108.
        let rFeat, tFeat = runTieredPageScript "stack-js-tier-intrinsics-features" callOpts featuresSource
        expect "argumentsAndIntrinsicsTier expected testIntrinsicsAndBuiltins call tier entry" (tFeat.Contains("[tier-enter] call FuncId=1 ",StringComparison.Ordinal))
        expectNumber "argumentsAndIntrinsicsTier features result" (108 - 2*depth) rFeat
    finally
        Js.Runtime.Builtins.setGcPoison oldPoison |> ignore
        Js.Program.resetForNavigation()

let private icArrayCompanionAccessorTier depth =
    let spine = String.replicate depth "-1"
    Js.Program.ensureJitInitialized() |> ignore
    // Verify strict arguments.callee lowers to HL.ICGet so this test directly exercises
    // ic_slow_get's array-companion accessor path.
    let makeArgsStmt =
        SExpr(ECall(ERead(EIntrinsic Js.Lang.Ast.DirectEval, Computed(ELiteral(LNumber(float Js.QuoteLang.JsHeap.IteratorIntrinsic.makeArguments))), false), Some(ELiteral LUndefined), [EVar "arguments"; EVar "%callee"; ELiteral(LBool false)], Plain, false))
    let strictCalleeAst =
        { fn 901 [] [ makeArgsStmt; SReturn(Some(ERead(EVar "arguments", Named "callee", false))) ] with
            RestParameter = Some "arguments"
            CalleeBinding = Some "%callee" }
    match Tier.tryCompileTierFunction strictCalleeAst with
    | Error why -> failwith why
    | Ok (hlProg, _) ->
        let seeded = Js.Compile.HlIcSeed.seedHotModule (Js.Object.Shape.ShapeRegistry()) hlProg
        let rec hasICGet expr =
            match expr with
            | HL.ICGet _ -> true
            | HL.Let(_, rhs, body) -> hasICGet rhs || hasICGet body
            | HL.LetRec(defs, body) -> List.exists (fun (_, _, _, b) -> hasICGet b) defs || hasICGet body
            | HL.Seq(a, b) -> hasICGet a || hasICGet b
            | HL.Return es -> List.exists hasICGet es
            | _ -> false
        expect "strict arguments.callee must seed to HL.ICGet" (hasICGet seeded.Main)

    let hadPoison = not (String.IsNullOrEmpty(Environment.GetEnvironmentVariable("JS_GC_POISON")))
    let oldPoison = if hadPoison then false else Js.Runtime.Builtins.setGcPoison true
    try
        let opts =
            [ "JS_BASELINE_V4","1"; "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","0"
              "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0"
              "JS_GC_STRESS","1"; "JS_GC_VERIFY","1" ]
        let source =
            "function strictCallee() {" +
            "  'use strict';" +
            "  return arguments.callee;" +
            "}" +
            "function readArrayAccessor(a) {" +
            "  return a.g + (a.s === undefined ? 10 : 0);" +
            "}" +
            "function readPropMap(a) {" +
            "  return a.map;" +
            "}" +
            "function readArrayMapFallback(a) {" +
            "  return a.map(function(x) { return x + 1; });" +
            "}" +
            "function exerciseByVal(obj, ta, f64, keys, idx) {" +
            "  var sum = 0;" +
            "  obj[keys[0]] = idx + 1;" +
            "  obj[keys[1]] = idx + 2;" +
            "  obj[0] = idx + 3;" +
            "  sum += obj['a'] + obj['b'] + obj[0];" +
            "  sum += (obj[99] === undefined ? 1 : 0);" +
            "  sum += (obj['missing'] === undefined ? 1 : 0);" +
            "  obj[1.5] = 7;" +
            "  sum += obj[1.5];" +
            "  ta[0] = idx + 10;" +
            "  ta['1'] = idx + 20;" +
            "  ta[1.0] = ta[1.0] + 5;" +
            "  f64[0] = 2.5;" +
            "  f64[1] = 3.5;" +
            "  var oob = (ta[99] === undefined && ta[-1] === undefined) ? 1 : 0;" +
            "  ta[99] = 123;" +
            "  return sum + ta[0] + ta['1'] + f64[0] + f64[1] + oob;" +
            "}" +
            "function readCleanObj(o, k) {" +
            "  return o[k] + (o[0] === undefined ? 1 : 0) + (o['missing'] === undefined ? 1 : 0);" +
            "}" +
            "function churnGc(n) {" +
            "  var tmp = [];" +
            "  for (var i = 0; i < n; i++) tmp.push([i, { k: i, v: 's' + i }]);" +
            "  return tmp.length;" +
            "}" +
            "function runAll() {" +
            "  var strictHits = 0;" +
            "  for (var i = 0; i < 4; i++) {" +
            "    try { strictCallee(); return 9001; }" +
            "    catch (e) { if (!(e instanceof TypeError)) return 9002; strictHits++; }" +
            "  }" +
            "  var setterVal = 0;" +
            "  var arr = [10, 20];" +
            "  arr.base = 40;" +
            "  Object.defineProperty(arr, 'g', { get: function() { return this.base + 2; }, configurable: true });" +
            "  Object.defineProperty(arr, 's', { set: function(v) { setterVal = v; }, configurable: true });" +
            "  arr.s = 9;" +
            "  var accRes = 0;" +
            "  for (var j = 0; j < 3; j++) { churnGc(40); accRes = readArrayAccessor(arr); }" +
            "  arr.map = 123;" +
            "  var ownMapVal = 0;" +
            "  for (var m = 0; m < 3; m++) { ownMapVal = readPropMap(arr); }" +
            "  delete arr.map;" +
            "  churnGc(60);" +
            "  var mapped = null;" +
            "  for (var m2 = 0; m2 < 3; m2++) { mapped = readArrayMapFallback(arr); }" +
            "  var big = [5, 6];" +
            "  big.base = 40;" +
            "  Object.defineProperty(big, 'g', { get: function() { return this.base + 2; }, configurable: true });" +
            "  Object.defineProperty(big, 's', { set: function(v) { setterVal = v; }, configurable: true });" +
            "  big.map = 77;" +
            "  big.length = 70000;" +
            "  delete big.map;" +
            "  churnGc(40);" +
            "  var bigAcc = readArrayAccessor(big);" +
            "  var bigMapped = readArrayMapFallback(big);" +
            "  if (bigMapped[0] !== 6 || bigMapped[1] !== 7) return 9003;" +
            "  var plainObj = {};" +
            "  var ta = new Uint8Array(4);" +
            "  var f64 = new Float64Array(2);" +
            "  var keys = ['a', 'b'];" +
            "  var byValRes = 0;" +
            "  for (var b = 0; b < 3; b++) { churnGc(30); byValRes = exerciseByVal(plainObj, ta, f64, keys, 5); }" +
            "  var cleanObj = { a: 10, b: 20 };" +
            "  var cleanRes = 0;" +
            "  for (var c = 0; c < 3; c++) { cleanRes = readCleanObj(cleanObj, 'a'); }" +
            "  return strictHits + accRes + setterVal + ownMapVal + (mapped[0] + mapped[1]) + (bigAcc + big[0]) + (byValRes + cleanRes)" + spine + ";" +
            "}" +
            "runAll()"
        let actual, trace = runTieredPageScript "stack-js-tier-ic-array-companion-accessor" opts source
        expect "icArrayCompanionAccessorTier expected strictCallee call tier entry" (trace.Contains("[tier-enter] call FuncId=1 ",StringComparison.Ordinal))
        expect "icArrayCompanionAccessorTier expected readArrayAccessor call tier entry" (trace.Contains("[tier-enter] call FuncId=2 ",StringComparison.Ordinal))
        expect "icArrayCompanionAccessorTier expected readArrayMapFallback call tier entry" (trace.Contains("[tier-enter] call FuncId=4 ",StringComparison.Ordinal))
        let verifySlot, verifyVal = Js.Runtime.Builtins.gcVerifyFailure ()
        expect (sprintf "expected verify-errors=0, got slot=%d val=%d" verifySlot verifyVal) (verifySlot = 0L && verifyVal = 0L)
        expectNumber "icArrayCompanionAccessorTier result" (371 - depth) actual
    finally
        if not hadPoison then Js.Runtime.Builtins.setGcPoison oldPoison |> ignore
        Js.Program.resetForNavigation()

let private asyncConcurrentNamesAndGcTier depth =
    let jit = Js.Program.ensureJitInitialized()
    let spine = String.replicate depth "-1"
    let hadPoison = not (String.IsNullOrEmpty(Environment.GetEnvironmentVariable("JS_GC_POISON")))
    let oldPoison = if hadPoison then false else Js.Runtime.Builtins.setGcPoison true
    let oldPasses = Js.IR.Linearity.packProgramPasses
    let compilerEnteredGate = new System.Threading.ManualResetEventSlim(false)
    let releaseCompilerGate = new System.Threading.ManualResetEventSlim(false)
    let mutable pauseOnce = 1
    let pausePass : Js.IR.Linearity.ProgramPass =
        { Name = "js-async-nonblocking-lock-probe"
          Run = fun p ->
            if System.Threading.Thread.CurrentThread.Name = "js-page-tier-compiler"
               && System.Threading.Interlocked.Exchange(&pauseOnce, 0) = 1 then
                compilerEnteredGate.Set()
                releaseCompilerGate.Wait(5000) |> ignore
            p }
    try
        // 1. Verify JS_TIER_TRACE=1 does NOT force sync at threshold > 20, and verify
        //    compilerThread (hlCompileLock) never blocks compileBaselineV4 (compileLock) on main thread.
        Js.IR.Linearity.packProgramPasses <- oldPasses @ [pausePass]
        let nonBlockingOpts =
            [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","1"; "JS_HOT_CALL","25"; "JS_HOT_BACKEDGE","0"
              "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0"
              "JS_GC_STRESS","1"; "JS_GC_VERIFY","1" ]
        environment nonBlockingOpts (fun () ->
            let mutable callsSrc = "function hotLockProbe(o) { return o.p0 + o.p1" + spine + "; }\nvar objLock = { p0: 10, p1: 20 };\nvar acc = 0;\nfor (var i = 0; i < 27; i++) acc = hotLockProbe(objLock);\nacc"
            let e1 = Engine.compilePageScript jit callsSrc
            let r1 = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-tier-async-nonblock-1" e1
            expectNumber "asyncConcurrentNamesAndGcTier pre-drain result" (30 - depth) r1
            expect "JS_TIER_TRACE=1 must not force threshold > 20 to sync" (captureTierTrace () = "")
            expect "compilerThread did not enter hlCompileLock probe" (compilerEnteredGate.Wait(5000))
            // While compilerThread is paused holding hlCompileLock, compileBaselineV4 (compileLock) must finish promptly.
            let eMain = Engine.compilePageScript jit "function whileBgCompiles(x) { return x + 7; } whileBgCompiles(35)"
            let rMain = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-tier-async-nonblock-main" eMain
            expectNumber "main thread BaselineV4 blocked on background compilerThread" 42 rMain
            releaseCompilerGate.Set()
            expect "async compiler thread timed out (part 1)" (B4.waitForIdlePageTierCompilerForTesting 5000)
            B4.drainCompletedPageTiers ()
            let e2 = Engine.compilePageScript jit "hotLockProbe(objLock)"
            let r2 = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-tier-async-nonblock-2" e2
            let trace2 = captureTierTrace ()
            expect "asyncConcurrentNamesAndGcTier expected call tier entry" (trace2.Contains("[tier-enter] call FuncId=1 ",StringComparison.Ordinal))
            expectNumber "asyncConcurrentNamesAndGcTier post-drain result" (30 - depth) r2)
        Js.Program.resetForNavigation()

        // 2. Stress concurrent NameSymbols / permanent space / HlIcSeed / IcSlots / GC
        //    while 24 named-IC functions compile on compilerThread and JIT executes > 3000 property names.
        Js.IR.Linearity.packProgramPasses <- oldPasses
        let concurrentOpts =
            [ "JS_BASELINE_V4","1"; "JS_HOT_TIER_SYNC","0"; "JS_HOT_CALL","10"; "JS_HOT_BACKEDGE","10"
              "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","1"
              "JS_GC_STRESS","1"; "JS_GC_VERIFY","1" ]
        environment concurrentOpts (fun () ->
            let sb = System.Text.StringBuilder()
            for f = 0 to 23 do
                sb.Append(sprintf "function icFn%d(o, k) { return o.prop_%d_a + o.prop_%d_b + (o[k] | 0) + 1.5; }\n" f f f) |> ignore
            sb.Append("function runConcurrentNames() {\n") |> ignore
            sb.Append("  var bag = {};\n") |> ignore
            sb.Append("  var o = {};\n") |> ignore
            sb.Append("  for (var i = 0; i < 3200; i++) {\n") |> ignore
            sb.Append("    bag['dyn_' + i] = i;\n") |> ignore
            sb.Append("    if (i < 64) o['dyn_' + i] = i;\n") |> ignore
            sb.Append("    if (i % 50 === 0) { var t = { x: i, arr: [i, 's_' + i] }; t.arr.push(1.25); }\n") |> ignore
            sb.Append("  }\n") |> ignore
            for f = 0 to 23 do
                sb.Append(sprintf "  o.prop_%d_a = %d; o.prop_%d_b = %d;\n" f (f + 1) f (f + 2)) |> ignore
            sb.Append("  var total = 0;\n") |> ignore
            for f = 0 to 23 do
                sb.Append(sprintf "  for (var j = 0; j < 15; j++) total += icFn%d(o, 'dyn_' + ((j + %d) %% 3200));\n" f f) |> ignore
            sb.Append("  return Math.floor(total);\n}\nrunConcurrentNames()") |> ignore
            let prog1 = Engine.compilePageScript jit (sb.ToString())
            let rPre = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-tier-async-concurrent-1" prog1
            // Force at least some queued compiles to overlap with a second batch of dynamic lookups
            let progMid = Engine.compilePageScript jit "var chk = 0; for (var k = 0; k < 400; k++) { chk += icFn0( { prop_0_a: 1, prop_0_b: 2, dyn_0: 3 }, 'dyn_0'); } Math.floor(chk)"
            let rMid = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-tier-async-concurrent-mid" progMid
            expect "async compiler thread timed out (part 2)" (B4.waitForIdlePageTierCompilerForTesting 10000)
            B4.drainCompletedPageTiers ()
            let progPost = Engine.compilePageScript jit "Math.floor(icFn12({ prop_12_a: 13, prop_12_b: 14, dyn_9: 5 }, 'dyn_9') + icFn23({ prop_23_a: 24, prop_23_b: 25, dyn_1: 2 }, 'dyn_1'))"
            let rPost = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-tier-async-concurrent-post" progPost
            // Verify expected totals:
            // For each f=0..23 and j=0..14: (f+1) + (f+2) + ((j+f)%3200) + 1.5 = 2*f + 4.5 + j + f = 3*f + j + 4.5
            // Over f=0..23 (24 funcs) and j=0..14 (15 calls): 3*15*(24*23/2) + 24*(15*14/2) + 24*15*4.5 = 12420 + 2520 + 1620 = 16560.
            expectNumber "asyncConcurrentNamesAndGcTier pre/during concurrent run" 16560 rPre
            // chk = 400 * (1 + 2 + 3 + 1.5) = 3000
            expectNumber "asyncConcurrentNamesAndGcTier mid concurrent run" 3000 rMid
            // post = (13+14+5+1.5) + (24+25+2+1.5) = 33.5 + 52.5 = 86
            expectNumber "asyncConcurrentNamesAndGcTier post-drain result" 86 rPost
            let trace = captureTierTrace ()
            expect "asyncConcurrentNamesAndGcTier expected at least one tiered entry" (trace.Contains("[tier-enter] ",StringComparison.Ordinal))
            let verifySlot, verifyVal = Js.Runtime.Builtins.gcVerifyFailure ()
            expect (sprintf "asyncConcurrentNamesAndGcTier expected verify-errors=0, got slot=%d val=%d" verifySlot verifyVal) (verifySlot = 0L && verifyVal = 0L))
    finally
        releaseCompilerGate.Set()
        compilerEnteredGate.Dispose()
        releaseCompilerGate.Dispose()
        Js.IR.Linearity.packProgramPasses <- oldPasses
        if not hadPoison then Js.Runtime.Builtins.setGcPoison oldPoison |> ignore
        Js.Program.resetForNavigation()

let private deferredBodiesAsyncTier depth =
    let jit = Js.Program.ensureJitInitialized()
    let spine = String.replicate depth "-1"
    // 1. Pre-filter MUST NOT force deferred child bodies during cold BaselineV4 compilation.
    let deferredChildLazy = lazy [SReturn(Some(num 99))]
    let deferredChildFn =
        { fn 2 ["y"] [SDeferredBody(["y"], deferredChildLazy)] with
            Body = [SDeferredBody([], deferredChildLazy)] }
    let parentWithDeferredChild =
        fn 1 ["x"] [ SFunctionDecl("child", deferredChildFn); SReturn(Some(EBinary(Js.Lang.Ast.Add, EVar "x", num 1))) ]
    expect "pre-filter must accept parent with unforced deferred child"
        (Tier.isTierFunctionPreEligibleWithEnvs 2500 Set.empty Map.empty Map.empty parentWithDeferredChild)
    expect "pre-filter materialized deferred child body prematurely" (not deferredChildLazy.IsValueCreated)
    expect "pre-filter must reject functions exceeding node budget"
        (not (Tier.isTierFunctionPreEligibleWithEnvs 2 Set.empty Map.empty Map.empty parentWithDeferredChild))

    // 2. End-to-end JS_BASELINE_V4_DEFER_BODIES=1 + JS_HOT_TIER_SYNC=0 with deferred child,
    //    rest params, arguments.callee, LocalEnv, and strict negative-Smi `this` OSR.
    let hadPoison = not (String.IsNullOrEmpty(Environment.GetEnvironmentVariable("JS_GC_POISON")))
    let oldPoison = if hadPoison then false else Js.Runtime.Builtins.setGcPoison true
    try
        let opts =
            [ "JS_BASELINE_V4","1"; "JS_HOT_TIER_SYNC","0"; "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","1"
              "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","1"
              "JS_GC_STRESS","1"; "JS_GC_VERIFY","1" ]
        environment opts (fun () ->
            let source =
                "function coldContainer(v) {\n" +
                "  function neverCalled(z) { return z * 3; }\n" +
                "  return v + 1;\n" +
                "}\n" +
                "function hotParent(base, ...rest) {\n" +
                "  var scale = 2;\n" +
                "  function deferredHelper(delta) { return base + scale + delta; }\n" +
                "  var calleeOk = arguments.callee === hotParent ? 1 : 0;\n" +
                "  return deferredHelper(rest[0]) + rest.length + calleeOk" + spine + ";\n" +
                "}\n" +
                "function strictNegThisOsr(n) {\n" +
                "  'use strict';\n" +
                "  var sum = 0;\n" +
                "  for (var i = 0; i < n; i++) { sum += this + i; }\n" +
                "  return sum;\n" +
                "}\n" +
                "hotParent(10, 4, 8) + hotParent(10, 4, 8) + strictNegThisOsr.call(-5, 6) + coldContainer(0)"
            // hotParent(10, 4, 8): deferredHelper(4) = 10 + 2 + 4 = 16; + rest.length(2) + calleeOk(1) = 19; *2 = 38.
            // strictNegThisOsr.call(-5, 6): sum_{i=0..5} (-5 + i) = (-5 -4 -3 -2 -1 + 0) = -15.
            // coldContainer(0) = 1. Total = 38 - 15 + 1 = 24 - 2*depth.
            let e1 = Engine.compilePageScript jit source
            let r1 = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-tier-defer-async-1" e1
            expectNumber "deferredBodiesAsyncTier pre-drain result" (24 - 2 * depth) r1
            expect "deferredBodiesAsyncTier async compiler timed out" (B4.waitForIdlePageTierCompilerForTesting 5000)
            B4.drainCompletedPageTiers ()
            let e2 = Engine.compilePageScript jit "hotParent(10, 4, 8) + strictNegThisOsr.call(-5, 6)"
            let r2 = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-tier-defer-async-2" e2
            let trace2 = captureTierTrace ()
            expect "deferredBodiesAsyncTier expected hotParent call tier entry" (trace2.Contains("[tier-enter] call FuncId=",StringComparison.Ordinal))
            expect "deferredBodiesAsyncTier expected strictNegThisOsr backedge tier entry" (trace2.Contains("[tier-enter] backedge FuncId=",StringComparison.Ordinal))
            // 19 + (-15) = 4 - depth
            expectNumber "deferredBodiesAsyncTier post-drain result" (4 - depth) r2
            let verifySlot, verifyVal = Js.Runtime.Builtins.gcVerifyFailure ()
            expect (sprintf "deferredBodiesAsyncTier expected verify-errors=0, got slot=%d val=%d" verifySlot verifyVal) (verifySlot = 0L && verifyVal = 0L))
    finally
        if not hadPoison then Js.Runtime.Builtins.setGcPoison oldPoison |> ignore
        Js.Program.resetForNavigation()

let private shapeTailShareAndGlobalThisGcPoison depth =
    let spine = String.replicate depth "-1"
    let hadPoison = not (String.IsNullOrEmpty(Environment.GetEnvironmentVariable("JS_GC_POISON")))
    let oldPoison = if hadPoison then false else Js.Runtime.Builtins.setGcPoison true
    let oldStress = Js.Runtime.Builtins.gcStressInterval ()
    let oldPerf = Js.Runtime.Builtins.builtinPerfCountersEnabled ()
    try
        let opts =
            [ "JS_BASELINE_V4","1"; "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","1"
              "JS_BASELINE_V4_DEFER_BODIES","0"
              "JS_GC_VERIFY","1" ]
        Js.Runtime.Builtins.setBuiltinPerfCountersEnabled true
        environment opts (fun () ->
            // Warm runtime first, then enable GC stress + measure ShapeAllocNamedOverflow across 60-prop growth + branching + globalThis > 64 props.
            let warmSource = "var _w = { a: 1 }; _w.a"
            let _ = runTieredPageScript "stack-js-shape-warm" opts warmSource
            if oldStress = 0L || oldStress > 8192L then
                Js.Runtime.Builtins.setGcStressInterval 8192L |> ignore
            Js.Runtime.Builtins.resetBuiltinPerfCounters()
            let gcBefore = Js.Runtime.Builtins.gcMinorCount()

            let sb = System.Text.StringBuilder()
            sb.AppendLine("function makeWideNoGc(seed) {") |> ignore
            sb.AppendLine("  var o = {};") |> ignore
            for i = 0 to 59 do
                sb.AppendLine(sprintf "  o.w_%d = seed + %d;" i i) |> ignore
            sb.AppendLine("  return o.w_0 + o.w_40 + o.w_41 + o.w_59;") |> ignore
            sb.AppendLine("}") |> ignore
            // Branch two objects from the same >41 shape (prop 42) so tailSharedClaimedFlag isolates siblings.
            sb.AppendLine("function testBranchTail(seed) {") |> ignore
            sb.AppendLine("  var base = {};") |> ignore
            for i = 0 to 41 do
                sb.AppendLine(sprintf "  base.b_%d = seed + %d;" i i) |> ignore
            sb.AppendLine("  var left = {};") |> ignore
            sb.AppendLine("  var right = {};") |> ignore
            for i = 0 to 41 do
                sb.AppendLine(sprintf "  left.b_%d = seed + %d; right.b_%d = seed + %d;" i i i (i * 2)) |> ignore
            sb.AppendLine("  left.branchL = 111; right.branchR = 222;") |> ignore
            sb.AppendLine("  if (left.branchR !== undefined || right.branchL !== undefined) throw new Error('tail alias corruption');") |> ignore
            // Also trigger minor GCs via allocations between dynamic property additions across 41..75 props.
            sb.AppendLine("  var across = {};") |> ignore
            sb.AppendLine("  var junk = [];") |> ignore
            sb.AppendLine("  for (var k = 0; k < 65; k++) {") |> ignore
            sb.AppendLine("    across['dyn_' + k] = k + 1;") |> ignore
            sb.AppendLine("    if ((k & 7) === 0) { var tmp = new Array(64); tmp[0] = k; junk.push(tmp); }") |> ignore
            sb.AppendLine("  }") |> ignore
            sb.AppendLine("  return left.b_41 + left.branchL + right.b_41 + right.branchR + across.dyn_0 + across.dyn_64 + junk.length;") |> ignore
            sb.AppendLine("}") |> ignore
            // Push globalThis past 64 properties (well below globalNamedShapeMapThreshold = 256) and read repeatedly via Tier-2 globals.
            sb.AppendLine("for (var g = 0; g < 130; g++) { globalThis['perf_glob_' + g] = g + 1000; }") |> ignore
            sb.AppendLine("function readHighGlobals(iter) {") |> ignore
            sb.AppendLine("  var acc = 0;") |> ignore
            sb.AppendLine("  for (var t = 0; t < iter; t++) { acc += perf_glob_0 + perf_glob_80 + perf_glob_129; }") |> ignore
            sb.AppendLine("  return acc;") |> ignore
            sb.AppendLine("}") |> ignore
            sb.AppendLine("var w1 = makeWideNoGc(10);") |> ignore
            sb.AppendLine("var w2 = makeWideNoGc(20);") |> ignore
            sb.AppendLine("var br = testBranchTail(5);") |> ignore
            sb.AppendLine("var gl = readHighGlobals(10) + readHighGlobals(10);") |> ignore
            sb.AppendLine("var pOk = typeof Promise === 'function' ? 1 : 0;") |> ignore
            // Expected:
            // w1 = 10 + 50 + 51 + 69 = 180
            // w2 = 20 + 60 + 61 + 79 = 220
            // br = (5+41) + 111 + (5+82) + 222 + 1 + 65 + 9 = 46 + 111 + 87 + 222 + 75 = 541
            // gl = 2 * 10 * (1000 + 1080 + 1129) = 20 * 3209 = 64180
            // pOk = 1
            // Total = 180 + 220 + 541 + 64180 + 1 = 65122
            sb.AppendLine("w1 + w2 + br + gl + pOk" + spine) |> ignore

            let actual, _ = runTieredPageScript "stack-js-shape-tail-share" opts (sb.ToString())
            let c = Js.Runtime.Builtins.readBuiltinPerfCounters()
            let gcAfter = Js.Runtime.Builtins.gcMinorCount()
            expect "shapeTailShareAndGlobalThisGcPoison expected minor GCs to run" (gcAfter > gcBefore)
            // Previously, adding props 42..60 alone allocated 19 overflow blocks per chain (~250+ total here).
            // With safe tail-sharing, ShapeAllocNamedOverflow stays strictly bounded well below raw transitions.
            expect (sprintf "ShapeAllocNamedOverflow unexpectedly high: %d" c.ShapeAllocNamedOverflow) (c.ShapeAllocNamedOverflow <= 80L)
            let verifySlot, verifyVal = Js.Runtime.Builtins.gcVerifyFailure ()
            expect (sprintf "shapeTailShare expected verify-errors=0, got slot=%d val=%d" verifySlot verifyVal) (verifySlot = 0L && verifyVal = 0L)
            expectNumber "shapeTailShareAndGlobalThisGcPoison result" (65122 - depth) actual)

        Js.Program.resetForNavigation()
        // Run post-navigation object growth to ensure shapeShareFloor preserves checkpoint/nav boundary.
        let navResult, _ =
            runTieredPageScript "stack-js-shape-tail-postnav" opts
                ("var o = {}; for (var i = 0; i < 55; i++) o['p_' + i] = i + 2; o.p_0 + o.p_54" + spine)
        expectNumber "shapeTailShare post-nav result" (58 - depth) navResult
        let verifySlot2, verifyVal2 = Js.Runtime.Builtins.gcVerifyFailure ()
        expect (sprintf "shapeTailShare post-nav expected verify-errors=0, got slot=%d val=%d" verifySlot2 verifyVal2) (verifySlot2 = 0L && verifyVal2 = 0L)
    finally
        Js.Runtime.Builtins.setGcStressInterval oldStress |> ignore
        Js.Runtime.Builtins.setBuiltinPerfCountersEnabled oldPerf
        if not hadPoison then Js.Runtime.Builtins.setGcPoison oldPoison |> ignore
        Js.Program.resetForNavigation()

let private icSlowGetCutsAndPolyGcPoison depth =
    let spine = String.replicate depth "-1"
    let hadPoison = not (String.IsNullOrEmpty(Environment.GetEnvironmentVariable("JS_GC_POISON")))
    let oldPoison = if hadPoison then false else Js.Runtime.Builtins.setGcPoison true
    let oldStress = Js.Runtime.Builtins.gcStressInterval ()
    let oldPerf = Js.Runtime.Builtins.builtinPerfCountersEnabled ()
    try
        let opts =
            [ "JS_BASELINE_V4","1"; "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","1"
              "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0"
              "JS_GC_VERIFY","1" ]
        Js.Runtime.Builtins.setBuiltinPerfCountersEnabled true
        environment opts (fun () ->
            if oldStress = 0L || oldStress > 8192L then
                Js.Runtime.Builtins.setGcStressInterval 8192L |> ignore
            let cleanJs = String.concat "\n" [
                "function NamedCtor(a, b) { this.a = a; this.b = b; }"
                "NamedCtor.prototype.scale = 3;"
                "function addTwo(x, y) { return x + y; }"
                "var arr = [10, 20, 30, 40];"
                "var str = 'abcdef';"
                "function hotNonOrdinary(a, s, fn, ctor) {"
                "  var t = 0;"
                "  for (var i = 0; i < 60; i++) {"
                "    t += a.length + s.length + s.charCodeAt(0) + fn.length + fn.name.length;"
                "    t += ctor.prototype.scale;"
                "    t += addTwo.call(null, 1, 2);"
                "  }"
                "  return t;"
                "}"
                "function readLengthPoly(xs) {"
                "  var s = 0;"
                "  for (var i = 0; i < xs.length; i++) { s += xs[i].length; }"
                "  return s;"
                "}"
                "var dynObj = {};"
                "for (var d = 0; d < 70; d++) { dynObj['k_' + d] = d + 1; }"
                "var protoRoot = { pVal: 100 };"
                "var protoMid = Object.create(protoRoot);"
                "var leaf1 = Object.create(protoMid); leaf1.tag = 1;"
                "var leaf2 = Object.create(protoMid); leaf2.tag = 2; leaf2.extra = 0;"
                "function hotDynAndProto(oDyn, oLeaf) {"
                "  return oDyn.k_69 + oLeaf.pVal + oLeaf.tag;"
                "}"
                "var polyItems = [arr, str, addTwo, { length: 9 }];"
                "var r1 = hotNonOrdinary(arr, str, addTwo, NamedCtor) + hotNonOrdinary(arr, str, addTwo, NamedCtor);"
                "var r2 = 0;"
                "for (var p = 0; p < 10; p++) { r2 += readLengthPoly(polyItems); }"
                "var r3 = 0;"
                "for (var q = 0; q < 10; q++) { r3 += hotDynAndProto(dynObj, (q & 1) === 0 ? leaf1 : leaf2); }"
                // Mutate dynObj + prototype and verify live update (no stale IC cache!)
                "dynObj.k_69 = 10;"
                "protoRoot.pVal = 200;"
                "var r4 = hotDynAndProto(dynObj, leaf1);"
                "for (var k = 70; k < 350; k++) dynObj['k_' + k] = k;"
                "if (hotDynAndProto(dynObj, leaf1) !== 211) throw new Error('rehash');"
                "var reads = 0;"
                "Object.defineProperty(dynObj, 'k_69', {get:function(){ reads++; return 17; }, configurable:true});"
                "if (hotDynAndProto(dynObj, leaf1) !== 218 || reads !== 1) throw new Error('cached accessor');"
                "delete dynObj.k_69;"
                "var r5 = Number.isNaN(hotDynAndProto(dynObj, leaf1)) ? 1 : 0;"
                // Calculations:
                // hotNonOrdinary per call = 60 * (4 + 6 + 97 + 2 + 6 + 3 + 3) = 60 * 121 = 7260; r1 = 14520
                // readLengthPoly(polyItems) = 4 + 6 + 2 + 9 = 21; r2 = 210
                // hotDynAndProto baseline: leaf1 => 70+100+1 = 171 (5 times = 855); leaf2 => 70+100+2 = 172 (5 times = 860); r3 = 1715
                // r4 = 10 + 200 + 1 = 211; r5 = 1
                // Total = 14520 + 210 + 1715 + 211 + 1 = 16657
                "r1 + r2 + r3 + r4 + r5" + spine
            ]
            Js.Runtime.Builtins.resetBuiltinPerfCounters()
            let actual, trace = runTieredPageScript "stack-js-ic-slow-get-cuts" opts cleanJs
            let c = Js.Runtime.Builtins.readBuiltinPerfCounters()
            expect "icSlowGetCutsAndPolyGcPoison expected hotNonOrdinary tier entry" (trace.Contains("[tier-enter] call FuncId=3 ", StringComparison.Ordinal) || trace.Contains("[tier-enter] backedge FuncId=3 ", StringComparison.Ordinal))
            expect "icSlowGetCutsAndPolyGcPoison expected hotDynAndProto tier entry" (trace.Contains("[tier-enter] call FuncId=5 ", StringComparison.Ordinal))
            // After tier-up, Tier-2 inline fast paths keep IcSlowNonOrdinary bounded to only un-inlined method reads (.charCodeAt/.call ~240).
            expect (sprintf "IcSlowNonOrdinary remained too high across 2x60 non-ordinary loops: %d" c.IcSlowNonOrdinary) (c.IcSlowNonOrdinary < 320L)
            let verifySlot, verifyVal = Js.Runtime.Builtins.gcVerifyFailure ()
            expect (sprintf "icSlowGetCuts expected verify-errors=0, got slot=%d val=%d" verifySlot verifyVal) (verifySlot = 0L && verifyVal = 0L)
            expectNumber "icSlowGetCutsAndPolyGcPoison result" (16657 - depth) actual)
    finally
        Js.Runtime.Builtins.setGcStressInterval oldStress |> ignore
        Js.Runtime.Builtins.setBuiltinPerfCountersEnabled oldPerf
        if not hadPoison then Js.Runtime.Builtins.setGcPoison oldPoison |> ignore
        Js.Program.resetForNavigation()

let private unblockedTierEntriesGcPoison depth =
    let jit = Js.Program.ensureJitInitialized()
    let spine = String.replicate depth "-1"
    let hadPoison = not (String.IsNullOrEmpty(Environment.GetEnvironmentVariable("JS_GC_POISON")))
    let oldPoison = if hadPoison then false else Js.Runtime.Builtins.setGcPoison true
    let oldStress = Js.Runtime.Builtins.gcStressInterval ()
    try
        let _ = Js.Program.ensureJitInitialized()
        if oldStress = 0L || oldStress > 8192L then
            Js.Runtime.Builtins.setGcStressInterval 8192L |> ignore
        let source = String.concat "\n" [
            // 1. Named function expression self-binding (recursive) + child self-binding
            "var fibSelf = function selfFib(n) { return n <= 1 ? n : selfFib(n - 1) + selfFib(n - 2); };"
            "function outerWithChildSelf(k) {"
            "  var g = function innerSelf(n) { return n <= 0 ? k : innerSelf(n - 1) + 1; };"
            "  return g(3);"
            "}"
            // Assigned self-binding must remain safely skipped (returns expected JS semantics without tiering)
            "var mutSelf = function sMut(x) { if (false) sMut = 99; return typeof sMut === 'function' ? x + 1 : 0; };"
            // 2. Non-local binding with localEnvs = Map.empty and child closure capturing parent variable
            "function outerParentOnly(p) {"
            "  function middleNoLocalEnv(z) {"
            "    function innerReader(y) { return p + y; }"
            "    var sum = 0;"
            "    for (var i = 0; i < z; i++) { sum += innerReader(i); }"
            "    return sum + p;"
            "  }"
            "  return middleNoLocalEnv(4) + middleNoLocalEnv(4);"
            "}"
            // 3. Nested / SBlock / SIf loops for OSR backedge
            "function osrNonDirectLoops(flag, n) {"
            "  var acc = 0;"
            "  { for (var a = 0; a < n; a++) { acc += a; } }"
            "  if (flag) { for (var b = 0; b < n; b++) { acc += b * 2; } }"
            "  for (var i = 0; i < 3; i++) {"
            "    for (var j = 0; j < n; j++) { acc += i + j; }"
            "  }"
            "  return acc;"
            "}"
            // A break in the interrupted outer iteration must skip its update and remaining iterations.
            "function nestedOuterBreak(limit) {"
            "  var s = 0;"
            "  for (var i = 0; i < 5; i++) {"
            "    for (var j = 0; j < 10; j++) { s += j; if (j === 2) break; }"
            "    if (i === limit) break;"
            "  }"
            "  return s;"
            "}"
            "function runAll() {"
            "  var rFib = fibSelf(6) + fibSelf(6);" // 8 + 8 = 16
            "  var rChild = outerWithChildSelf(10) + outerWithChildSelf(10);" // 13 + 13 = 26
            "  var rMut = mutSelf(5) + mutSelf(5);" // 6 + 6 = 12 (sloppy/strict: sMut in NFE is immutable so sMut remains function!)
            "  var rParent = outerParentOnly(5);" // 2 * ( (5+0)+(5+1)+(5+2)+(5+3) + 5 ) = 2 * (26 + 5) = 62
            "  var rLoops = osrNonDirectLoops(true, 6);" // 15 + 30 + (15 + 21 + 27 = 63) = 108
            "  var rBrk = nestedOuterBreak(2);" // i=0,1,2 each j=0,1,2 -> 3*(0+1+2)=9
            "  return rFib + rChild + rMut + rParent + rLoops + rBrk" + spine + ";"
            "}"
            "runAll()"
        ]
        // Expected = 16 + 26 + 12 + 62 + 108 + 9 = 233

        // Verify sync mode tier-entry and absence of skipped reasons for unblocked categories.
        let syncOpts =
            [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","1"; "JS_HOT_TIER_SYNC","1"
              "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","1"
              "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0"
              "JS_GC_STRESS","8192"; "JS_GC_VERIFY","1" ]
        let oldErr = Console.Error
        use capturedErr = new StringWriter()
        let syncActual, syncTrace =
            try
                Console.SetError capturedErr
                runTieredPageScript "stack-js-unblocked-sync" syncOpts source
            finally Console.SetError oldErr
        let skipLog = capturedErr.ToString()
        expect (sprintf "unexpected callee self binding skip on FuncId=1/2/3 in log:\n%s" skipLog)
            (not (skipLog.Contains("[tier-skip] call FuncId=1 ", StringComparison.Ordinal))
             && not (skipLog.Contains("[tier-skip] call FuncId=2 ", StringComparison.Ordinal))
             && not (skipLog.Contains("[tier-skip] call FuncId=3 ", StringComparison.Ordinal)))
        expect (sprintf "expected negative test mutSelf (FuncId=4) to still skip in log:\n%s" skipLog)
            (skipLog.Contains("[tier-skip] call FuncId=4 ", StringComparison.Ordinal))
        expect (sprintf "unexpected non-local binding skip in log:\n%s" skipLog) (not (skipLog.Contains("non-local binding", StringComparison.Ordinal)))
        expect (sprintf "unexpected non-direct loop skip in osrNonDirectLoops (FuncId=8) in log:\n%s" skipLog)
            (not (skipLog.Contains("[tier-skip] backedge FuncId=8 ", StringComparison.Ordinal)))
        expect (sprintf "nestedOuterBreak did not enter the backedge tier:\n%s" syncTrace)
            (syncTrace.Contains("[tier-enter] backedge FuncId=9 ", StringComparison.Ordinal))
        expect (sprintf "unblockedTierEntries expected call tier entry for selfFib in:\n%s" syncTrace) (syncTrace.Contains("[tier-enter] call FuncId=1 ", StringComparison.Ordinal))
        expect (sprintf "unblockedTierEntries expected tier entry for middleNoLocalEnv (FuncId=6) in:\n%s" syncTrace)
            (syncTrace.Contains("[tier-enter] call FuncId=6 ", StringComparison.Ordinal) || syncTrace.Contains("[tier-enter] backedge FuncId=6 ", StringComparison.Ordinal))
        expect (sprintf "unblockedTierEntries expected backedge tier entry for osrNonDirectLoops (FuncId=8) in:\n%s" syncTrace)
            (syncTrace.Contains("[tier-enter] backedge FuncId=8 ", StringComparison.Ordinal))
        expectNumber "unblockedTierEntries sync result" (233 - depth) syncActual
        let verifySlot, verifyVal = Js.Runtime.Builtins.gcVerifyFailure ()
        expect (sprintf "unblockedTierEntries sync expected verify-errors=0, got slot=%d val=%d" verifySlot verifyVal) (verifySlot = 0L && verifyVal = 0L)
        Js.Program.resetForNavigation()

        // Also exercise async compilation queue (JS_HOT_TIER_SYNC=0) + drain + GC poison.
        let asyncOpts =
            [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","1"; "JS_HOT_TIER_SYNC","0"
              "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","1"
              "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","1"
              "JS_GC_STRESS","8192"; "JS_GC_VERIFY","1" ]
        environment asyncOpts (fun () ->
            let e1 = Engine.compilePageScript jit source
            let r1 = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-unblocked-async-1" e1
            expectNumber "unblockedTierEntries async pre-drain result" (233 - depth) r1
            expect "unblockedTierEntries async compiler timed out" (B4.waitForIdlePageTierCompilerForTesting 5000)
            B4.drainCompletedPageTiers ()
            let e2 = Engine.compilePageScript jit "runAll()"
            let r2 = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-unblocked-async-2" e2
            let trace2 = captureTierTrace ()
            expect "unblockedTierEntries async expected tier entry" (trace2.Contains("[tier-enter]", StringComparison.Ordinal))
            expectNumber "unblockedTierEntries async post-drain result" (233 - depth) r2
            let verifySlot2, verifyVal2 = Js.Runtime.Builtins.gcVerifyFailure ()
            expect (sprintf "unblockedTierEntries async expected verify-errors=0, got slot=%d val=%d" verifySlot2 verifyVal2) (verifySlot2 = 0L && verifyVal2 = 0L))
    finally
        Js.Runtime.Builtins.setGcStressInterval oldStress |> ignore
        if not hadPoison then Js.Runtime.Builtins.setGcPoison oldPoison |> ignore
        Js.Program.resetForNavigation()

// Batch 70 Track 1
let private symbolDescriptionAndMethodNameGcPoison depth =
    let spine = String.replicate depth "-1"
    let oldPoison = Js.Runtime.Builtins.setGcPoison true
    try
        let opts =
            [ "JS_BASELINE_V4","1"; "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","0"
              "JS_BASELINE_V4_DEFER_BODIES","0"
              "JS_GC_STRESS","1"; "JS_GC_VERIFY","1" ]
        let source =
            "function testSymbols() {" +
            "  var sa = Symbol('a');" +
            "  var su = Symbol(undefined);" +
            "  var se = Symbol();" +
            "  var sn = Symbol(null);" +
            "  var snum = Symbol(123);" +
            "  var sempty = Symbol('');" +
            "  if (sa.description !== 'a') throw new Error('sa.description=' + String(sa.description));" +
            "  if (su.description !== undefined) throw new Error('su.description=' + String(su.description));" +
            "  if (se.description !== undefined) throw new Error('se.description=' + String(se.description));" +
            "  if (sn.description !== 'null') throw new Error('sn.description=' + String(sn.description));" +
            "  if (snum.description !== '123') throw new Error('snum.description=' + String(snum.description));" +
            "  if (sempty.description !== '') throw new Error('sempty.description=' + String(sempty.description));" +
            "  if (sa.toString() !== 'Symbol(a)') throw new Error('sa.toString=' + sa.toString());" +
            "  if (su.toString() !== 'Symbol()') throw new Error('su.toString=' + su.toString());" +
            "  if (se.toString() !== 'Symbol()') throw new Error('se.toString=' + se.toString());" +
            "  if (sn.toString() !== 'Symbol(null)') throw new Error('sn.toString=' + sn.toString());" +
            "  if (String(sa) !== 'Symbol(a)') throw new Error('String(sa)=' + String(sa));" +
            "  var sg = Symbol('g');" +
            "  var genObj = { *[sg]() { yield 1; } };" +
            "  if (genObj[sg].name !== '[g]') throw new Error('genObj[sg].name=' + JSON.stringify(genObj[sg].name));" +
            "  var genMulti = { *[sempty]() {}, *[se]() {} };" +
            "  if (genMulti[sempty].name !== '[]') throw new Error('genMulti[sempty].name=' + JSON.stringify(genMulti[sempty].name));" +
            "  if (genMulti[se].name !== '') throw new Error('genMulti[se].name=' + JSON.stringify(genMulti[se].name));" +
            "  var scg = Symbol('cg');" +
            "  class GenCls { *[scg]() { yield 2; } }" +
            "  if (GenCls.prototype[scg].name !== '[cg]') throw new Error('GenCls.prototype[scg].name=' + JSON.stringify(GenCls.prototype[scg].name));" +
            "  var sf = Symbol.for('fk');" +
            "  if (sf.description !== 'fk' || Symbol.keyFor(sf) !== 'fk') throw new Error('Symbol.for failed');" +
            "  if (Object.prototype.hasOwnProperty.call(sa, 'description') !== false) throw new Error('hasOwnProperty on Symbol should be false');" +
            "  if (Object.hasOwn(sa, 'description') !== false) throw new Error('Object.hasOwn on Symbol should be false');" +
            "  sa.x = 1; sa['y'] = 2; sa.description = 'mutated';" +
            "  if (sa.x !== undefined || sa.y !== undefined || sa.description !== 'a') throw new Error('Symbol write guard failed');" +
            "  var threwDef = false;" +
            "  try { Object.defineProperty(sa, 'x', { value: 1 }); } catch (e) { threwDef = e instanceof TypeError; }" +
            "  if (!threwDef) throw new Error('Object.defineProperty(Symbol) should throw TypeError');" +
            "  var ps = 'ab' + 'c';" +
            "  ps.x = 1; ps[0] = 'Z';" +
            "  if (ps !== 'abc' || ps.x !== undefined) throw new Error('primitive string write guard failed');" +
            "  return 300" + spine + ";" +
            "}" +
            "testSymbols()"
        let actual, _ = runTieredPageScript "stack-js-symbol-description-gc-poison" opts source
        expectNumber "symbolDescriptionAndMethodNameGcPoison result" (300 - depth) actual
        let verifySlot, verifyVal = Js.Runtime.Builtins.gcVerifyFailure ()
        expect (sprintf "symbolDescriptionAndMethodNameGcPoison expected verify-errors=0, got slot=%d val=%d" verifySlot verifyVal) (verifySlot = 0L && verifyVal = 0L)
    finally
        Js.Runtime.Builtins.setGcPoison oldPoison |> ignore
        Js.Program.resetForNavigation()

let private intlNumberFormatCompactGcPoison depth =
    let spine = String.replicate depth "-1"
    let oldPoison = Js.Runtime.Builtins.setGcPoison true
    try
        let opts =
            [ "JS_BASELINE_V4","1"; "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","0"
              "JS_BASELINE_V4_DEFER_BODIES","0"
              "JS_GC_STRESS","1"; "JS_GC_VERIFY","1" ]
        let source =
            "function assertEq(label, got, want) {" +
            "  if (got !== want) throw new Error(label + ': got ' + JSON.stringify(got) + ', want ' + JSON.stringify(want));" +
            "}" +
            "function testCompact() {" +
            "  var def = new Intl.NumberFormat('en-US', { notation: 'compact' });" +
            "  assertEq('def 0', def.format(0), '0');" +
            "  assertEq('def 0.001234', def.format(0.001234), '0.0012');" +
            "  assertEq('def 0.1234', def.format(0.1234), '0.12');" +
            "  assertEq('def 1.234', def.format(1.234), '1.2');" +
            "  assertEq('def 12.34', def.format(12.34), '12');" +
            "  assertEq('def 123.4', def.format(123.4), '123');" +
            "  assertEq('def 999', def.format(999), '999');" +
            "  assertEq('def 999.4', def.format(999.4), '999');" +
            "  assertEq('def 999.5', def.format(999.5), '1K');" +
            "  assertEq('def 999.9', def.format(999.9), '1K');" +
            "  assertEq('def 1000', def.format(1000), '1K');" +
            "  assertEq('def 1049', def.format(1049), '1K');" +
            "  assertEq('def 1050', def.format(1050), '1.1K');" +
            "  assertEq('def 1800', def.format(1800), '1.8K');" +
            "  assertEq('def 1840', def.format(1840), '1.8K');" +
            "  assertEq('def 1850', def.format(1850), '1.9K');" +
            "  assertEq('def 1949', def.format(1949), '1.9K');" +
            "  assertEq('def 1950', def.format(1950), '2K');" +
            "  assertEq('def 1999', def.format(1999), '2K');" +
            "  assertEq('def 9950', def.format(9950), '10K');" +
            "  assertEq('def 150000', def.format(150000), '150K');" +
            "  assertEq('def 152000', def.format(152000), '152K');" +
            "  assertEq('def 999499', def.format(999499), '999K');" +
            "  assertEq('def 999500', def.format(999500), '1M');" +
            "  assertEq('def 999999', def.format(999999), '1M');" +
            "  assertEq('def -1840', def.format(-1840), '-1.8K');" +
            "  assertEq('def -1850', def.format(-1850), '-1.9K');" +
            "  var ro = def.resolvedOptions();" +
            "  assertEq('ro maxSig', ro.maximumSignificantDigits, 2);" +
            "  assertEq('ro prio', ro.roundingPriority, 'morePrecision');" +
            "  assertEq('ro cd', ro.compactDisplay, 'short');" +
            "  var parts = def.formatToParts(1800);" +
            "  assertEq('parts len', parts.length, 4);" +
            "  assertEq('parts joined', parts[0].value + parts[1].value + parts[2].value + parts[3].value, '1.8K');" +
            "  assertEq('parts types', parts[0].type + ',' + parts[1].type + ',' + parts[2].type + ',' + parts[3].type, 'integer,decimal,fraction,compact');" +
            "  var stripeFmt = new Intl.NumberFormat('en-US', { notation: 'compact', minimumFractionDigits: 0, maximumFractionDigits: 0, minimumSignificantDigits: 1, maximumSignificantDigits: 3, roundingPriority: 'morePrecision' });" +
            "  assertEq('stripe 1800', stripeFmt.format(1800), '1.8K');" +
            "  assertEq('stripe 1842', stripeFmt.format(1842), '1.84K');" +
            "  assertEq('stripe 1845', stripeFmt.format(1845), '1.85K');" +
            "  assertEq('stripe 12.345', stripeFmt.format(12.345), '12.3');" +
            "  assertEq('stripe 150000', stripeFmt.format(150000), '150K');" +
            "  assertEq('stripe 999.5', stripeFmt.format(999.5), '1K');" +
            "  var maxFrac0 = new Intl.NumberFormat('en-US', { notation: 'compact', maximumFractionDigits: 0 });" +
            "  assertEq('maxFrac0 1800', maxFrac0.format(1800), '2K');" +
            "  assertEq('maxFrac0 1842', maxFrac0.format(1842), '2K');" +
            "  assertEq('maxFrac0 999.4', maxFrac0.format(999.4), '999');" +
            "  assertEq('maxFrac0 999.9', maxFrac0.format(999.9), '1K');" +
            "  var maxFrac1 = new Intl.NumberFormat('en-US', { notation: 'compact', maximumFractionDigits: 1 });" +
            "  assertEq('maxFrac1 1842', maxFrac1.format(1842), '1.8K');" +
            "  var minFrac2 = new Intl.NumberFormat('en-US', { notation: 'compact', minimumFractionDigits: 2 });" +
            "  assertEq('minFrac2 1800', minFrac2.format(1800), '1.80K');" +
            "  assertEq('minFrac2 999.5', minFrac2.format(999.5), '999.50');" +
            "  var maxSig2 = new Intl.NumberFormat('en-US', { notation: 'compact', maximumSignificantDigits: 2 });" +
            "  assertEq('maxSig2 1842', maxSig2.format(1842), '1.8K');" +
            "  var maxSig3 = new Intl.NumberFormat('en-US', { notation: 'compact', maximumSignificantDigits: 3 });" +
            "  assertEq('maxSig3 1842', maxSig3.format(1842), '1.84K');" +
            "  assertEq('maxSig3 999500', maxSig3.format(999500), '1M');" +
            "  var minSig3 = new Intl.NumberFormat('en-US', { notation: 'compact', minimumSignificantDigits: 3 });" +
            "  assertEq('minSig3 1000', minSig3.format(1000), '1.00K');" +
            "  var lessPrio = new Intl.NumberFormat('en-US', { notation: 'compact', maximumFractionDigits: 0, maximumSignificantDigits: 3, roundingPriority: 'lessPrecision' });" +
            "  assertEq('lessPrio 1842', lessPrio.format(1842), '2K');" +
            "  var autoBoth = new Intl.NumberFormat('en-US', { notation: 'compact', maximumFractionDigits: 0, maximumSignificantDigits: 3 });" +
            "  assertEq('autoBoth 1842', autoBoth.format(1842), '1.84K');" +
            "  var longFmt = new Intl.NumberFormat('en-US', { notation: 'compact', compactDisplay: 'long' });" +
            "  assertEq('long 1800', longFmt.format(1800), '1.8 thousand');" +
            "  assertEq('long 1842', longFmt.format(1842), '1.8 thousand');" +
            "  assertEq('long 2000000', longFmt.format(2000000), '2 million');" +
            "  var shortFmt = new Intl.NumberFormat('en-US', { notation: 'compact', compactDisplay: 'short' });" +
            "  assertEq('short 1800', shortFmt.format(1800), '1.8K');" +
            "  var curFmt = new Intl.NumberFormat('en-US', { style: 'currency', currency: 'USD', notation: 'compact' });" +
            "  assertEq('cur 1800', curFmt.format(1800), '$1.8K');" +
            "  assertEq('cur 1850', curFmt.format(1850), '$1.9K');" +
            "  assertEq('cur 999.5', curFmt.format(999.5), '$1K');" +
            "  assertEq('cur 4e12', curFmt.format(4e12), '$4T');" +
            "  assertEq('cur 19e11', curFmt.format(19e11), '$1.9T');" +
            "  var pctFmt = new Intl.NumberFormat('en-US', { style: 'percent', notation: 'compact' });" +
            "  assertEq('pct 18.4', pctFmt.format(18.4), '1.8K%');" +
            "  return 400" + spine + ";" +
            "}" +
            "testCompact()"
        let actual, _ = runTieredPageScript "stack-js-intl-compact-gc-poison" opts source
        expectNumber "intlNumberFormatCompactGcPoison result" (400 - depth) actual
        let verifySlot, verifyVal = Js.Runtime.Builtins.gcVerifyFailure ()
        expect (sprintf "intlNumberFormatCompactGcPoison expected verify-errors=0, got slot=%d val=%d" verifySlot verifyVal) (verifySlot = 0L && verifyVal = 0L)
    finally
        Js.Runtime.Builtins.setGcPoison oldPoison |> ignore
        Js.Program.resetForNavigation()

// Batch 70 Track 2
let private gcPushCatchHandlerPhiCase depth =
    TestCps.LowCodeGenGcBitmapTests.runPushCatchHandlerPhiCase depth

let private idbProxyRestAndSpreadTier depth =
    let jit = Js.Program.ensureJitInitialized()
    let spine = String.replicate depth "-1"
    try
        let opts =
            [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","1"; "JS_HOT_TIER_SYNC","1"
              "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","0"
              "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0" ]
        let jsSource = """
(function() {
  var IDBDatabase = function(name) { this.name = name; this.objectStoreNames = ["s0"]; };
  var IDBTransaction = function(storeNames) { this.objectStoreNames = storeNames; };
  IDBTransaction.prototype.objectStore = function(name) { return new IDBObjectStore(name); };
  var IDBObjectStore = function(name) { this.storeName = name; };
  IDBObjectStore.prototype.get = function(k) { return { result: k + 10, _isReq: true }; };
  IDBDatabase.prototype.transaction = function(storeName, mode) { return new IDBTransaction([storeName]); };
  var IDBIndex = function() {};
  var IDBCursor = function() {};
  IDBCursor.prototype.advance = function() {};
  IDBCursor.prototype.continue = function() {};
  IDBCursor.prototype.continuePrimaryKey = function() {};
  var t, o, d, u;
  var tV = (n, e) => e.some(e => n instanceof e);
  var tU = new WeakMap();
  var tW = new WeakMap();
  var tQ = new WeakMap();
  var t$ = {
    get(n, e, rec) {
      if (n instanceof IDBTransaction) {
        if ("done" === e) return tU.get(n);
        if ("store" === e) return rec.objectStoreNames[1] ? void 0 : rec.objectStore(rec.objectStoreNames[0]);
      }
      return tG(n[e]);
    },
    set: (n, e, v) => (n[e] = v, !0),
    has: (n, e) => n instanceof IDBTransaction && ("done" === e || "store" === e) || e in n
  };
  function tG(n) {
    if (n && n._isReq) return n.result;
    if (n && ("object" === typeof n || "function" === typeof n) && tW.has(n)) return tW.get(n);
    let e = function(n) {
      if ("function" == typeof n)
        return (o || (o = [IDBCursor.prototype.advance, IDBCursor.prototype.continue, IDBCursor.prototype.continuePrimaryKey])).includes(n)
          ? function(...e) { return n.apply(tZ(this), e), tG(this.request); }
          : function(...e) { return tG(n.apply(tZ(this), e)); };
      return (tV(n, t || (t = [IDBDatabase, IDBObjectStore, IDBIndex, IDBCursor, IDBTransaction]))) ? new Proxy(n, t$) : n;
    }(n);
    if (e !== n && n && ("object" === typeof n || "function" === typeof n)) { tW.set(n, e); tQ.set(e, n); }
    return e;
  }
  var tZ = n => tQ.get(n);
  var t0 = function(n, e) { return void 0; };
  var t4 = function(n, e) { return false; };
  var t8 = function() {};
  t$ = { ...d = t$, get: (n, e, rec) => t0(n, e) || d.get(n, e, rec), has: (n, e) => !!t0(n, e) || d.has(n, e) };
  t$ = { ...u = t$, get: (n, e, rec) => t4(n, e) ? t8 : u.get(n, e, rec), has: (n, e) => t4(n, e) || u.has(n, e) };
  var rawDb = new IDBDatabase("duet");
  var db = tG(rawDb);
  var sum = 0;
  for (var i = 0; i < 6; i++) {
    var st = db.transaction("duet-last-read", "readonly").store;
    sum += st.get(i);
  }
  return sum;
})()"""
        let actual, syncTrace = runTieredPageScript "stack-js-idb-proxy-rest-spread" opts (jsSource + spine)
        // i=0..5 => 10+11+12+13+14+15 = 75
        expectNumber "idbProxyRestAndSpreadTier result" (75 - depth) actual
        expect "idbProxyRestAndSpreadTier expected tier entry for proxy trap" (syncTrace.Contains("[tier-enter] call FuncId=", StringComparison.Ordinal))
        Js.Program.resetForNavigation()

        // Also cover async tiering, Proxy without get trap, dynamically assigned get trap,
        // and pre-filter profitability gating at production CallThreshold (>= 100).
        let asyncOpts =
            [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","1"; "JS_HOT_TIER_SYNC","0"
              "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","0"
              "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0" ]
        environment asyncOpts (fun () ->
            let setupJs = """
var __h = {};
var __p1 = new Proxy({ a: 20 }, __h);
var __p2 = new Proxy({ a: 5 }, { get(t, k, r) { return t[k] * 2; } });
function __readA(x) { return x.a; }
function __runProxyBatch() {
  var total = __readA(__p1) + __readA(__p2);
  __h.get = function(t, k, r) { return t[k] + 3; };
  total += __readA(__p1) + __readA(__p2);
  delete __h.get;
  return total;
}
__runProxyBatch()"""
            let e1 = Engine.compilePageScript jit setupJs
            let r1 = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-idb-proxy-async-1" e1
            expectNumber "idbProxy async warmup result" 63 r1
            expect "async compiler thread timed out" (B4.waitForIdlePageTierCompilerForTesting 5000)
            B4.drainCompletedPageTiers ()
            let e2 = Engine.compilePageScript jit ("__runProxyBatch()" + spine)
            let r2 = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-idb-proxy-async-2" e2
            let t2 = captureTierTrace ()
            expect "idbProxy async expected call tier entry" (t2.Contains("[tier-enter] call FuncId=", StringComparison.Ordinal))
            expectNumber "idbProxy async post-drain result" (63 - depth) r2)
        Js.Program.resetForNavigation()

        let loopFreeTinyFn = fn 101 ["x"] [ SReturn(Some(ERead(EVar "x", Named "a", false))) ]
        let callHeavyFn = fn 102 ["x"] [ SReturn(Some(ECall(ERead(EVar "x", Named "m", false), Some(EVar "x"), [], Method, false))) ]
        let hotLoopFn = fn 103 ["n"] [
            SVarDecl [{ Name = "s"; Kind = BindingKind.Var; Value = Some(num 0) }]
            SLoop(1, IterationKind.While, None, Some(EBinary(Js.Lang.Ast.Lt, EVar "n", num 10)), None, [ SExpr(EAssign(EVar "s", EBinary(Js.Lang.Ast.Add, EVar "s", num 1))) ])
            SReturn(Some(EVar "s"))
        ]
        expect "explicit small threshold keeps tiny loop-free function eligible" (Tier.isTierFunctionPreEligibleForThresholdWithEnvs 2500 25 Set.empty Map.empty Map.empty loopFreeTinyFn)
        expect "production threshold skips trivial loop-free function" (not (Tier.isTierFunctionPreEligibleForThresholdWithEnvs 2500 1000 Set.empty Map.empty Map.empty loopFreeTinyFn))
        expect "production threshold skips call-dominated loop-free function" (not (Tier.isTierFunctionPreEligibleForThresholdWithEnvs 2500 1000 Set.empty Map.empty Map.empty callHeavyFn))
        expect "production threshold keeps loop-containing function eligible" (Tier.isTierFunctionPreEligibleForThresholdWithEnvs 2500 1000 Set.empty Map.empty Map.empty hotLoopFn)
    finally
        Js.Program.resetForNavigation()

// Batch 71 Track 1
let private tier2FastCallsAndExceptions depth =
    let jit = Js.Program.ensureJitInitialized()
    let spine = String.replicate depth "-1"
    // 1. Verify Tier-2 lowering uses fn_call0..fn_call4 without JsNewArray for 0..4 args,
    //    and falls back to fn_apply for 5+ args.
    let rec containsExpr pred (e: HL.Expr) =
        if pred e then true
        else
            match e with
            | HL.Lit _ | HL.Var _ | HL.Continue _ -> false
            | HL.Let(_, a, b) | HL.Seq(a, b) | HL.Store(_, a, b) | HL.JsPropSet(a, _, b)
            | HL.JsPropGetDyn(a, b) ->
                containsExpr pred a || containsExpr pred b
            | HL.Set(_, v) | HL.Block v | HL.Loop v | HL.Load(_, _, v) | HL.JsPropGet(v, _) | HL.ICGet(v, _, _) | HL.Lambda(_, _, v) ->
                containsExpr pred v
            | HL.LetRec(bs, b) -> (bs |> List.exists (fun (_, _, _, v) -> containsExpr pred v)) || containsExpr pred b
            | HL.IfRawBool(a, b, c) | HL.IfTaggedBool(a, b, c) | HL.JsPropSetDyn(a, b, c) ->
                containsExpr pred a || containsExpr pred b || containsExpr pred c
            | HL.Break(_, vs) | HL.Return vs | HL.Op(_, vs) | HL.JsOp(_, vs) | HL.JsNewArray vs
            | HL.SemanticBuiltin(_, vs) | HL.Intrinsic(_, vs) | HL.Throw(_, vs) -> List.exists (containsExpr pred) vs
            | HL.RuntimeCall(f, vs) | HL.JsCall(f, vs) | HL.PlainClosureCall(f, vs) | HL.WasmCall(f, vs) ->
                containsExpr pred f || List.exists (containsExpr pred) vs
            | HL.Try(b, cs, all) ->
                containsExpr pred b
                || (cs |> List.exists (fun (_, _, h) -> containsExpr pred h))
                || (match all with Some a -> containsExpr pred a | None -> false)

    for k in 0 .. 5 do
        let argVars = List.init k (fun i -> EVar (sprintf "a%d" i))
        let paramNames = "f" :: List.init k (fun i -> sprintf "a%d" i)
        let callFn = fn (200 + k) paramNames [ SReturn(Some(ECall(EVar "f", None, argVars, Plain, false))) ]
        match Tier.tryCompileTierFunction callFn with
        | Error why -> failwithf "tier2FastCalls arity %d compile failed: %s" k why
        | Ok (hlMod, _) ->
            let hasNewArray = containsExpr (function HL.JsNewArray _ -> true | _ -> false) hlMod.Main
            let expectedName = if k <= 4 then sprintf "fn_call%d" k else "fn_apply"
            let hasExpected = containsExpr (function HL.SemanticBuiltin(b, _) when b.Name = expectedName -> true | _ -> false) hlMod.Main
            let hasFnApply = containsExpr (function HL.SemanticBuiltin(b, _) when b.Name = "fn_apply" -> true | _ -> false) hlMod.Main
            expect (sprintf "arity %d expected builtin %s" k expectedName) hasExpected
            if k <= 4 then
                expect (sprintf "arity %d must not allocate JsNewArray" k) (not hasNewArray)
                expect (sprintf "arity %d must not call fn_apply" k) (not hasFnApply)
            else
                expect "arity 5 should allocate JsNewArray" hasNewArray

    let oldPoison = Js.Runtime.Builtins.setGcPoison true
    try
        let asyncOpts =
            [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","1"; "JS_HOT_TIER_SYNC","0"
              "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","0"
              "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0" ]
        environment asyncOpts (fun () ->
            let setupJs = """
function assertEq(label, got, exp) {
  if (got !== exp) throw new Error(label + ": expected " + exp + ", got " + got);
}
var order = "";
function rec(tag, val) { order += tag; return val; }
function f0() { "use strict"; return this === undefined ? 100 : -1; }
function f0Sloppy() { return this === globalThis ? 101 : -2; }
function f1(a) { return a + 10; }
function f2(a, b) { return a * 10 + b; }
function f3(a, b, c) { return a + b + c; }
function f4(a, b, c, d) { return a + b * 2 + c * 3 + d * 4; }
function f5(a, b, c, d, e) { return a + b + c + d + e; }
function throwIfNeg(x, obj) { if (x < 0) throw { tag: "boom", val: obj.k }; return x + obj.k; }

var recv = {
  base: 7,
  m0: function() { return this === recv ? this.base : -1; },
  m1: function(a) { return this.base + a; },
  m2: function(a, b) { return this.base + a + b; },
  m3: function(a, b, c) { return this.base + a + b + c; },
  m4: function(a, b, c, d) { return this.base + a + b + c + d; },
  m5: function(a, b, c, d, e) { return this.base + a + b + c + d + e; }
};
var getCount = 0;
function getRecv() { getCount++; return recv; }

function runFastCalls(flag) {
  order = "";
  getCount = 0;
  var total = 0;
  total += f0() + f0Sloppy();
  total += f1(5) + f2(3, 4) + f3(1, 2, 3) + f4(1, 2, 3, 4) + f5(1, 2, 3, 4, 5);
  total += getRecv().m0() + getRecv().m1(1) + getRecv().m2(1, 2) + getRecv().m3(1, 2, 3) + getRecv().m4(1, 2, 3, 4) + getRecv().m5(1, 2, 3, 4, 5);
  assertEq("getCount", getCount, 6);
  var ordRes = f3(rec("a", 1), rec("b", 2), rec("c", 3));
  assertEq("order", order, "abc");
  assertEq("ordRes", ordRes, 6);
  var target = { a: 1 };
  Object.assign(target, { b: 2 });
  assertEq("Object.assign", target.a + target.b, 3);
  var liveObj = { k: 40 };
  var caught = 0;
  try {
    caught += throwIfNeg(2, liveObj);
    caught += throwIfNeg(flag ? -1 : 3, liveObj);
  } catch (e) {
    caught += e.val + liveObj.k;
  } finally {
    caught += 5;
  }
  var te = 0;
  try {
    var notFn = 42;
    notFn(1, 2);
  } catch (e) {
    if (e instanceof TypeError) te = 1;
  }
  assertEq("TypeError", te, 1);
  return total + caught;
}
runFastCalls(true)"""
            let e1 = Engine.compilePageScript jit setupJs
            let r1 = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-b71-calls-1" e1
            // f0=100, f0Sloppy=101, f1=15, f2=34, f3=6, f4=30, f5=15 => plain = 301
            // m0=7, m1=8, m2=10, m3=13, m4=17, m5=22 => methods = 77
            // caught = (2+40) + (40+40) + 5 = 127
            // total + caught = 301 + 77 + 127 = 505
            expectNumber "b71 fast calls warmup" 505 r1
            expect "async compiler thread timed out (b71 calls)" (B4.waitForIdlePageTierCompilerForTesting 5000)
            B4.drainCompletedPageTiers ()
            let e2 = Engine.compilePageScript jit ("runFastCalls(true)" + spine)
            let r2 = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-b71-calls-2" e2
            let t2 = captureTierTrace ()
            expect "b71 fast calls expected tier entry" (t2.Contains("[tier-enter] call FuncId=", StringComparison.Ordinal))
            expectNumber "b71 fast calls post-drain" (505 - depth) r2
            let verifySlot, verifyVal = Js.Runtime.Builtins.gcVerifyFailure ()
            expect (sprintf "b71 fast calls gcVerify expected 0, got slot=%d val=%d" verifySlot verifyVal) (verifySlot = 0L && verifyVal = 0L))
    finally
        Js.Runtime.Builtins.setGcPoison oldPoison |> ignore
        Js.Program.resetForNavigation()

let private tier2ProxyApplyAndReceiver depth =
    let jit = Js.Program.ensureJitInitialized()
    let spine = String.replicate depth "-1"
    let oldPoison = Js.Runtime.Builtins.setGcPoison true
    try
        let asyncOpts =
            [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","1"; "JS_HOT_TIER_SYNC","0"
              "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","0"
              "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0" ]
        environment asyncOpts (fun () ->
            let setupJs = """
function assertEq(label, got, exp) {
  if (got !== exp) throw new Error(label + ": expected " + exp + ", got " + got);
}
function baseAdd(a, b) {
  var tmp = { x: a, y: b };
  return tmp.x + tmp.y + (this && this.bias ? this.bias : 0);
}
var pApply = new Proxy(baseAdd, {
  apply(target, thisArg, args) {
    var arr = [1, 2, 3, 4];
    return target.apply(thisArg, args) * 10 + arr.length;
  }
});
var pNoTrap = new Proxy(baseAdd, {});
var pNested = new Proxy(new Proxy(baseAdd, {}), {
  apply(target, thisArg, args) {
    return target(args[0] + 1, args[1] + 2) + 100;
  }
});
var pDynTrap = new Proxy(baseAdd, {
  get apply() {
    var alloc = { n: 5 };
    return function(t, th, args) { return t(args[0], args[1]) + alloc.n; };
  }
});
var pNotCallable = new Proxy({ a: 1 }, { apply() { throw new Error("must not invoke apply"); } });
var host = { bias: 3, callProxy: pApply, callNoTrap: pNoTrap };
var rx = new Proxy({ v: 11 }, { get(t, k, r) { return k === "v" ? t.v * 3 : 0; } });
var ord = { v: 7 };

function runProxyCalls() {
  var a = pApply(2, 3);             // (2+3)*10 + 4 = 54
  var b = host.callProxy(2, 3);     // (2+3+3)*10 + 4 = 84
  var c = host.callNoTrap(4, 5);    // 4+5+3 = 12
  var d = pNested(1, 2);            // (2+4) + 100 = 106
  var e = pDynTrap(3, 4);           // 3+4+5 = 12
  var f = 0;
  for (var i = 0; i < 4; i++) {
    var cur = (i % 2 === 0) ? ord : rx;
    f += cur.v;                     // 7 + 33 + 7 + 33 = 80
  }
  var te = 0;
  try { pNotCallable(1); } catch (err) { if (err instanceof TypeError) te = 1; }
  assertEq("pNotCallable", te, 1);
  return a + b + c + d + e + f;     // 54+84+12+106+12+80 = 348
}
runProxyCalls()"""
            let e1 = Engine.compilePageScript jit setupJs
            let r1 = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-b71-proxy-1" e1
            expectNumber "b71 proxy warmup" 348 r1
            expect "async compiler thread timed out (b71 proxy)" (B4.waitForIdlePageTierCompilerForTesting 5000)
            B4.drainCompletedPageTiers ()
            let e2 = Engine.compilePageScript jit ("runProxyCalls()" + spine)
            let r2 = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-b71-proxy-2" e2
            let t2 = captureTierTrace ()
            expect "b71 proxy expected tier entry" (t2.Contains("[tier-enter] call FuncId=", StringComparison.Ordinal))
            expectNumber "b71 proxy post-drain" (348 - depth) r2
            let verifySlot, verifyVal = Js.Runtime.Builtins.gcVerifyFailure ()
            expect (sprintf "b71 proxy gcVerify expected 0, got slot=%d val=%d" verifySlot verifyVal) (verifySlot = 0L && verifyVal = 0L))
    finally
        Js.Runtime.Builtins.setGcPoison oldPoison |> ignore
        Js.Program.resetForNavigation()

let private tier2PolyAndInheritedIcGet depth =
    let jit = Js.Program.ensureJitInitialized()
    let spine = String.replicate depth "-1"
    let oldPoison = Js.Runtime.Builtins.setGcPoison true
    try
        let asyncOpts =
            [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","1"; "JS_HOT_TIER_SYNC","0"
              "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","0"
              "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0" ]
        environment asyncOpts (fun () ->
            let setupJs = """
function assertEq(label, got, exp) {
  if (got !== exp) throw new Error(label + ": expected " + exp + ", got " + got);
}
// 4 distinct shapes with `val` at different slot offsets, plus an own-getter shape
var s1 = { val: 10 };
var s2 = { pad1: 1, val: 20 };
var s3 = { pad1: 1, pad2: 2, val: 30 };
var s4 = { get val() { return this.secret; }, secret: 40 };

function readPoly4(arr) {
  var sum = 0;
  for (var i = 0; i < arr.length; i++) {
    sum += arr[i].val;
  }
  return sum;
}

var grandProto = { shared: 100, get computed() { return this.tag * 2; } };
var protoA = Object.create(grandProto);
protoA.tag = 5;
var protoB = Object.create(grandProto);
protoB.shared = 200;

var inst1 = Object.create(protoA);
inst1.tag = 7;
var inst2 = Object.create(protoB);
inst2.tag = 9;

function readProtoChain(x) {
  var s = 0;
  for (var i = 0; i < 3; i++) {
    s += x.shared + x.computed + (x.missing === undefined ? 1 : 1000);
  }
  return s;
}

function repeatRead(x) { return x.val * 10 + x.val; }
function runIcSuite() {
  var counter = { n: 0, get val() { return ++this.n; } };
  assertEq("getter runs twice", repeatRead(counter), 12);
  var poly = [s1, s2, s3, s4];
  var pSum = 0;
  for (var i = 0; i < 4; i++) {
    pSum += readPoly4(poly); // 100 * 4 = 400
  }
  var c1 = readProtoChain(inst1); // 3 * (100 + 14 + 1) = 345
  var c2 = readProtoChain(inst2); // 3 * (200 + 18 + 1) = 657
  return pSum + c1 + c2;          // 400 + 345 + 657 = 1402
}
runIcSuite()"""
            let e1 = Engine.compilePageScript jit setupJs
            let r1 = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-b71-polyic-1" e1
            expectNumber "b71 poly/proto IC warmup" 1402 r1
            expect "async compiler thread timed out (b71 polyic)" (B4.waitForIdlePageTierCompilerForTesting 5000)
            B4.drainCompletedPageTiers ()

            // Run under Tier-2, then mutate prototype chain and verify immediate invalidation!
            let runTieredJs =
                ("""
var pre = runIcSuite();
assertEq("pre mutation", pre, 1402);
var nullishErrors = 0;
try { repeatRead(null); } catch (e) { if (e instanceof TypeError) nullishErrors++; }
try { repeatRead(undefined); } catch (e) { if (e instanceof TypeError) nullishErrors++; }
assertEq("first read still checks its receiver", nullishErrors, 2);
// 1. Mutate grandProto.shared
grandProto.shared = 110;
var afterGrand = readProtoChain(inst1); // 3 * (110 + 14 + 1) = 375
assertEq("afterGrand", afterGrand, 375);
// 2. Shadow `shared` on intermediate protoA (previously only on grandProto)
protoA.shared = 300;
var afterShadow = readProtoChain(inst1); // 3 * (300 + 14 + 1) = 945
assertEq("afterShadow", afterShadow, 945);
// 3. Delete `shared` from protoA -> falls back to grandProto (110)
delete protoA.shared;
var afterDelete = readProtoChain(inst1); // 3 * (110 + 14 + 1) = 375
assertEq("afterDelete", afterDelete, 375);
// 4. Add previously missing property on grandProto
grandProto.missing = 5;
var afterMissing = readProtoChain(inst1); // 3 * (110 + 14 + 1000) = 3372
assertEq("afterMissing", afterMissing, 3372);
// Restore for clean return check
delete grandProto.missing;
grandProto.shared = 100;
// 5. setPrototypeOf on inst1
var altProto = { shared: 50, computed: 25 };
Object.setPrototypeOf(inst1, altProto);
var afterSetProto = readProtoChain(inst1); // 3 * (50 + 25 + 1) = 228
assertEq("afterSetProto", afterSetProto, 228);
Object.setPrototypeOf(inst1, protoA);
afterSetProto""" + spine)
            let e2 = Engine.compilePageScript jit runTieredJs
            let r2 = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-b71-polyic-2" e2
            let t2 = captureTierTrace ()
            expect "b71 poly/proto IC expected tier entry" (t2.Contains("[tier-enter] call FuncId=", StringComparison.Ordinal))
            expectNumber "b71 poly/proto IC post-drain" (228 - depth) r2
            let verifySlot, verifyVal = Js.Runtime.Builtins.gcVerifyFailure ()
            expect (sprintf "b71 poly/proto IC gcVerify expected 0, got slot=%d val=%d" verifySlot verifyVal) (verifySlot = 0L && verifyVal = 0L))
    finally
        Js.Runtime.Builtins.setGcPoison oldPoison |> ignore
        Js.Program.resetForNavigation()

let private tier2SpeedBench (_depth: int) =
    let jit = Js.Program.ensureJitInitialized()
    let benchJs = """
function ProtoBase() {}
ProtoBase.prototype.bias = 3;
function ShapeA(x) { this.x = x; }
ShapeA.prototype = Object.create(ProtoBase.prototype);
function ShapeB(x) { this.pad = 1; this.x = x; }
ShapeB.prototype = Object.create(ProtoBase.prototype);
function ShapeC(x) { this.p1 = 1; this.p2 = 2; this.x = x; }
ShapeC.prototype = Object.create(ProtoBase.prototype);
function step(a, b) { return a + b; }
function hotBench() {
  var objs = [new ShapeA(1), new ShapeB(2), new ShapeC(3)];
  var acc = 0;
  for (var i = 0; i < 60000; i++) {
    var o = objs[i % 3];
    acc = (acc + step(o.x, o.bias)) | 0;
  }
  return acc;
}
hotBench()"""
    let measure label opts =
        try
            environment opts (fun () ->
                let entry = Engine.compilePageScript jit benchJs
                let sw = System.Diagnostics.Stopwatch.StartNew()
                let res = Engine.runWithHeapNamedWithoutCheckpoint label entry
                if opts |> List.exists (fun (k, v) -> k = "JS_HOT_TIER" && v = "1") then
                    B4.waitForIdlePageTierCompilerForTesting 5000 |> ignore
                    B4.drainCompletedPageTiers ()
                    let entry2 = Engine.compilePageScript jit "hotBench()"
                    sw.Restart()
                    let res2 = Engine.runWithHeapNamedWithoutCheckpoint (label + "-hot") entry2
                    sw.Stop()
                    expectNumber (label + " result") 300000 res2
                    sw.Elapsed.TotalMilliseconds
                else
                    sw.Stop()
                    expectNumber (label + " result") 300000 res
                    sw.Elapsed.TotalMilliseconds)
        finally
            Js.Program.resetForNavigation()
    let b4Ms = measure "b71-bench-b4" [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","0"; "JS_BASELINE_V4_DEFER_BODIES","0" ]
    let t2Ms = measure "b71-bench-t2" [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","1"; "JS_HOT_TIER_SYNC","0"; "JS_HOT_CALL","100"; "JS_HOT_BACKEDGE","100"; "JS_BASELINE_V4_DEFER_BODIES","0" ]
    printfn "[b71-bench] BaselineV4=%.2fms Tier2-Async=%.2fms (speedup=%.2fx)" b4Ms t2Ms (if t2Ms > 0.0 then b4Ms / t2Ms else 1.0)

// Batch 72 Track 2
let private tier2CallIcPolyAndFallback depth =
    let jit = Js.Program.ensureJitInitialized()
    let spine = String.replicate depth "-1"
    let oldPoison = Js.Runtime.Builtins.setGcPoison true
    try
        let asyncOpts =
            [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","1"; "JS_HOT_TIER_SYNC","0"
              "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","0"
              "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0" ]
        environment asyncOpts (fun () ->
            let setupJs = """
function assertEq(label, got, exp) {
  if (got !== exp) throw new Error(label + ": expected " + exp + ", got " + got);
}
function c0() { return 7; }
function c1(a) { return a + 1; }
function c2(a, b) { return a * 10 + b; }
function c3(a, b, c) { return a + b + c; }
function c4(a, b, c, d) { return a + b + c + d; }
function makeEnvAdder(base) {
  var bias = base;
  return function(a, b) { return bias + a + b; };
}
var envA = makeEnvAdder(100);
var envB = makeEnvAdder(200);
var noEnvA = function(a, b) { return a + b + 1; };
var noEnvB = function(a, b) { return a + b + 2; };
var noEnvC = function(a, b) { return a + b + 3; };
var noEnvD = function(a, b) { return a + b + 4; };
var pApply = new Proxy(c2, {
  apply(target, thisArg, args) { return target(args[0], args[1]) + 1000; }
});
var pBad = new Proxy({ k: 1 }, {});
function sloppyThis() { "use strict"; return typeof this; }
function runCallIc(fns) {
  var s = c0() + c1(2) + c2(3, 4) + c3(1, 2, 3) + c4(1, 2, 3, 4); // 7 + 3 + 34 + 6 + 10 = 60
  for (var i = 0; i < fns.length; i++) {
    s += fns[i](2, 3);
  }
  assertEq("strict this", sloppyThis.call(undefined), "undefined");
  var threw = 0;
  try { var bad = 123; bad(); } catch (e) { if (e instanceof TypeError) threw = 1; }
  assertEq("non-callable", threw, 1);
  var pThrew = 0;
  try { pBad(1, 2); } catch (e) { if (e instanceof TypeError) pThrew = 1; }
  assertEq("proxy non-callable", pThrew, 1);
  return s;
}
var mix = [envA, noEnvA, envB, noEnvB, noEnvC, noEnvD, pApply];
runCallIc(mix) // 60 + 105 + 6 + 205 + 7 + 8 + 9 + 1023 = 1423"""
            let r1 = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-b72-callic-1" (Engine.compilePageScript jit setupJs)
            expectNumber "b72 call-ic warmup" 1423 r1
            expect "async compiler timed out (b72 call-ic)" (B4.waitForIdlePageTierCompilerForTesting 5000)
            B4.drainCompletedPageTiers ()
            let r2 = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-b72-callic-2" (Engine.compilePageScript jit ("runCallIc(mix)" + spine))
            let t2 = captureTierTrace ()
            expect "b72 call-ic expected tier entry" (t2.Contains("[tier-enter] call FuncId=", StringComparison.Ordinal))
            expectNumber "b72 call-ic post-drain" (1423 - depth) r2
            let verifySlot, verifyVal = Js.Runtime.Builtins.gcVerifyFailure ()
            expect (sprintf "b72 call-ic gcVerify expected 0, got slot=%d val=%d" verifySlot verifyVal) (verifySlot = 0L && verifyVal = 0L))
    finally
        Js.Runtime.Builtins.setGcPoison oldPoison |> ignore
        Js.Program.resetForNavigation()

let private tier2WriteIcPolyTransitionAndSemantics depth =
    let jit = Js.Program.ensureJitInitialized()
    let spine = String.replicate depth "-1"
    let oldPoison = Js.Runtime.Builtins.setGcPoison true
    try
        let asyncOpts =
            [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","1"; "JS_HOT_TIER_SYNC","0"
              "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","0"
              "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0" ]
        environment asyncOpts (fun () ->
            let setupJs = """
function assertEq(label, got, exp) {
  if (got !== exp) throw new Error(label + ": expected " + exp + ", got " + got);
}
var protoBase = { shared: 10 };
var protoChild = Object.create(protoBase);
function readShared(o) { return o.shared; }
function writeShared(o, v) { o.shared = v; return o.shared; }
function writePolyX(o, v) { o.x = v; return o.x; }
function addPropY(o, v) { o.y = v; return o.y; }
function writeStrictX(o, v) { "use strict"; o.x = v; return o.x; }
var s1 = { x: 1 };
var s2 = { a: 1, x: 2 };
var s3 = { a: 1, b: 2, x: 3 };
var s4 = { a: 1, b: 2, c: 3, x: 4 };
var dyn = {};
for (var k = 0; k < 40; k++) dyn["p" + k] = k;
dyn.x = 5;
var accLog = 0;
var accObj = { get x() { return this._x; }, set x(v) { accLog += v; this._x = v; }, _x: 0 };
var roObj = {};
Object.defineProperty(roObj, "x", { value: 9, writable: false });
var pSetLog = 0;
var pSet = new Proxy({ x: 1 }, { set(t, k, v) { pSetLog += v; t[k] = v; return true; } });
function runWriteIc() {
  protoBase.shared = 10;
  var total = 0;
  var poly = [s1, s2, s3, s4];
  for (var i = 0; i < poly.length; i++) {
    total += writePolyX(poly[i], 10 + i);
  }
  // WriteTransition adding y to fresh { x: 1 } objects
  for (var j = 0; j < 4; j++) {
    var obj = { x: j };
    total += addPropY(obj, 20 + j);
  }
  // Dynamic-map write
  total += writePolyX(dyn, 50);
  // Accessor setter via LetICSet
  total += writePolyX(accObj, 17);
  assertEq("accLog", accLog >= 17, true);
  // Proxy set trap
  total += writePolyX(pSet, 13);
  assertEq("pSetLog", pSetLog >= 13, true);
  // Strict writable + strict non-writable TypeError + sloppy no-op
  total += writeStrictX(s1, 33);
  var strictThrew = 0;
  try { writeStrictX(roObj, 99); } catch (e) { if (e instanceof TypeError) strictThrew = 1; }
  assertEq("strict non-writable", strictThrew, 1);
  writePolyX(roObj, 99);
  assertEq("sloppy ro unchanged", roObj.x, 9);
  // Validity cell invalidation when inherited read cache is shadowed by LetICSet on protoBase
  var beforeShared = readShared(protoChild) + readShared(protoChild);
  writeShared(protoBase, 42);
  var afterShared = readShared(protoChild);
  assertEq("afterShared", afterShared, 42);
  return total + beforeShared + afterShared;
}
runWriteIc()"""
            let r1 = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-b72-writeic-1" (Engine.compilePageScript jit setupJs)
            expectNumber "b72 write-ic warmup" 307 r1
            expect "async compiler timed out (b72 write-ic)" (B4.waitForIdlePageTierCompilerForTesting 5000)
            B4.drainCompletedPageTiers ()
            let r2 = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-b72-writeic-2" (Engine.compilePageScript jit ("runWriteIc()" + spine))
            let t2 = captureTierTrace ()
            expect "b72 write-ic expected tier entry" (t2.Contains("[tier-enter] call FuncId=", StringComparison.Ordinal))
            expectNumber "b72 write-ic post-drain" (307 - depth) r2
            let verifySlot, verifyVal = Js.Runtime.Builtins.gcVerifyFailure ()
            expect (sprintf "b72 write-ic gcVerify expected 0, got slot=%d val=%d" verifySlot verifyVal) (verifySlot = 0L && verifyVal = 0L))
    finally
        Js.Runtime.Builtins.setGcPoison oldPoison |> ignore
        Js.Program.resetForNavigation()

let private tier2ArrayStringIndexing depth =
    let jit = Js.Program.ensureJitInitialized()
    let spine = String.replicate depth "-1"
    let oldPoison = Js.Runtime.Builtins.setGcPoison true
    try
        let asyncOpts =
            [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","1"; "JS_HOT_TIER_SYNC","0"
              "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","0"
              "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0" ]
        environment asyncOpts (fun () ->
            let setupJs = """
function assertEq(label, got, exp) {
  if (got !== exp) throw new Error(label + ": expected " + exp + ", got " + got);
}
function readIdx(a, i) { return a[i]; }
function writeIdx(a, i, v) { a[i] = v; return a[i]; }
function writeStrictIdx(a, i, v) { "use strict"; a[i] = v; return a[i]; }
var small = [10, 20, 30, 40];
// Grown array tests forwarding-header dereference in fast path
var grown = [1];
for (var g = 0; g < 60; g++) grown.push(g);
var frozenArr = Object.freeze([5, 6]);
var sparse = [1, , 3];
var strAscii = "hello";
var strUni = "\u03B1\u03B2";
function runIndexing() {
  var sum = 0;
  for (var i = 0; i < 4; i++) {
    var sv = readIdx(small, i);
    assertEq("small type " + i, typeof sv, "number");
    sum += sv;
    writeIdx(small, i, small[i] + 1);
  }
  var gv1 = readIdx(grown, 50);
  assertEq("grown[50] before", gv1, 49);
  sum += gv1;
  writeIdx(grown, 50, 99);
  var gv2 = readIdx(grown, 50);
  assertEq("grown[50] after", gv2, 99);
  sum += gv2;
  assertEq("oob array", readIdx(small, 99), undefined);
  assertEq("neg array", readIdx(small, -1), undefined);
  assertEq("hole reads undefined", readIdx(sparse, 1), undefined);
  var frzThrew = 0;
  try { writeStrictIdx(frozenArr, 0, 12); } catch (e) { if (e instanceof TypeError) frzThrew = 1; }
  assertEq("frozen strict array write", frzThrew, 1);
  assertEq("frozen unchanged", frozenArr[0], 5);
  assertEq("ascii str[1]", readIdx(strAscii, 1), "e");
  assertEq("unicode str[1]", readIdx(strUni, 1), "\u03B2");
  assertEq("str oob", readIdx(strAscii, 99), undefined);
  return sum;
}
function runAllIdx() {
  small[0] = 10; small[1] = 20; small[2] = 30; small[3] = 40;
  grown[50] = 49;
  var res = runIndexing();
  return res;
}
runAllIdx()"""
            let r1 = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-b72-idx-1" (Engine.compilePageScript jit setupJs)
            expectNumber "b72 array/str indexing warmup" 248 r1
            expect "async compiler timed out (b72 array/str)" (B4.waitForIdlePageTierCompilerForTesting 5000)
            B4.drainCompletedPageTiers ()
            let r2 = Engine.runWithHeapNamedWithoutCheckpoint "stack-js-b72-idx-2" (Engine.compilePageScript jit ("runAllIdx()" + spine))
            let t2 = captureTierTrace ()
            expect "b72 array/str expected tier entry" (t2.Contains("[tier-enter] call FuncId=", StringComparison.Ordinal))
            expectNumber "b72 array/str post-drain" (248 - depth) r2
            let verifySlot, verifyVal = Js.Runtime.Builtins.gcVerifyFailure ()
            expect (sprintf "b72 array/str gcVerify expected 0, got slot=%d val=%d" verifySlot verifyVal) (verifySlot = 0L && verifyVal = 0L))
    finally
        Js.Runtime.Builtins.setGcPoison oldPoison |> ignore
        Js.Program.resetForNavigation()

let private tier2CompileAndExecBench _depth =
    let jit = Js.Program.ensureJitInitialized()
    // Compile-time check: 300 trivial loop-free functions with BaselineV4+Tiering vs BaselineV4-only
    let sb = System.Text.StringBuilder()
    for i = 0 to 299 do
        sb.Append(sprintf "function f%d(a, b) { return a + b + %d; }\n" i i) |> ignore
    sb.Append("f0(1, 2) + f299(3, 4)") |> ignore
    let manyFnsJs = sb.ToString()
    let measureCompile label opts =
        try
            environment opts (fun () ->
                let sw = System.Diagnostics.Stopwatch.StartNew()
                let entry = Engine.compilePageScript jit manyFnsJs
                sw.Stop()
                let res = Engine.runWithHeapNamedWithoutCheckpoint label entry
                expectNumber (label + " result") 309 res
                sw.Elapsed.TotalMilliseconds)
        finally
            Js.Program.resetForNavigation()
    // Warm once before timing compile overhead
    ignore (measureCompile "b72-cmp-warm" [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","0"; "JS_BASELINE_V4_DEFER_BODIES","0" ])
    let cB4Ms = measureCompile "b72-cmp-b4" [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","0"; "JS_BASELINE_V4_DEFER_BODIES","0" ]
    let cT2Ms = measureCompile "b72-cmp-t2" [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","1"; "JS_HOT_TIER_SYNC","0"; "JS_HOT_CALL","1000"; "JS_HOT_BACKEDGE","2000"; "JS_BASELINE_V4_DEFER_BODIES","0" ]
    printfn "[b72-compile] 300-fns BaselineV4=%.2fms Tier2-Enabled=%.2fms" cB4Ms cT2Ms

    // Execution benchmark: polymorphic calls + LetICSet + dense array read/write + ASCII string index
    let benchJs = """
function step0(o, v) { o.x = (o.x + v) | 0; return o.x; }
function step1(o, v) { o.x = (o.x + v + 1) | 0; return o.x; }
function step2(o, v) { o.x = (o.x + v + 2) | 0; return o.x; }
function benchAll(n) {
  var objs = [{ x: 1 }, { pad: 0, x: 2 }, { pad: 0, b: 1, x: 3 }];
  var fns = [step0, step1, step2];
  var arr = [0, 1, 2, 3, 4, 5, 6, 7];
  var s = "abcdefgh";
  var acc = 0;
  for (var i = 0; i < n; i++) {
    var k = i & 7;
    var o = objs[i % 3];
    var f = fns[i % 3];
    var r = f(o, i);
    arr[k] = r & 255;
    var ch = s[k];
    acc = (acc + arr[k] + (ch === "a" ? 1 : 0)) | 0;
  }
  return acc;
}
benchAll(60000)"""
    let measureExec label opts =
        try
            environment opts (fun () ->
                let entry = Engine.compilePageScript jit benchJs
                if opts |> List.exists (fun (k, v) -> k = "JS_HOT_TIER" && v = "1") then
                    ignore (Engine.runWithHeapNamedWithoutCheckpoint (label + "-warm") entry)
                    expect "b72-bench compiler timed out" (B4.waitForIdlePageTierCompilerForTesting 5000)
                    B4.drainCompletedPageTiers ()
                else
                    ignore (Engine.runWithHeapNamedWithoutCheckpoint (label + "-warm") entry)
                let sw = System.Diagnostics.Stopwatch.StartNew()
                let res = Engine.runWithHeapNamedWithoutCheckpoint label entry
                sw.Stop()
                expectNumber (label + " result") 7655740 res
                sw.Elapsed.TotalMilliseconds)
        finally
            Js.Program.resetForNavigation()
    let eB4Ms = measureExec "b72-exec-b4" [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","0"; "JS_BASELINE_V4_DEFER_BODIES","0" ]
    let eT2Ms = measureExec "b72-exec-t2" [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","1"; "JS_HOT_TIER_SYNC","0"; "JS_HOT_CALL","100"; "JS_HOT_BACKEDGE","100"; "JS_BASELINE_V4_DEFER_BODIES","0" ]
    printfn "[b72-bench] BaselineV4=%.2fms Tier2-Async=%.2fms (speedup=%.2fx)" eB4Ms eT2Ms (if eT2Ms > 0.0 then eB4Ms / eT2Ms else 1.0)

// Batch 73 Track 2
let private b73PrefilterWorthProbing _depth =
    let trivialFn = fn 7301 ["x"] [SReturn(Some(EBinary(Js.Lang.Ast.Add, EVar "x", num 1)))]
    expect "b73 trivial fn skipped at callThreshold=1000"
        (not (Tier.isTierCallWorthProbing 2500 1000 trivialFn))
    expect "b73 trivial fn allowed at callThreshold=1"
        (Tier.isTierCallWorthProbing 2500 1 trivialFn)

    let callDominatedBody =
        [ for i in 0 .. 9 do yield SExpr(ECall(EVar (sprintf "g%d" i), None, [num i], Plain, false))
          yield SReturn(Some(num 0)) ]
    let callDomFn = fn 7302 [] callDominatedBody
    expect "b73 call-dominated loop-free fn skipped at callThreshold=1000"
        (not (Tier.isTierCallWorthProbing 2500 1000 callDomFn))

    let loopFn =
        fn 7303 ["n"]
            [ SVarDecl [ { Name = "s"; Kind = Var; Value = Some(num 0) } ]
              SLoop(1, For,
                    Some(SVarDecl [ { Name = "i"; Kind = Var; Value = Some(num 0) } ]),
                    Some(EBinary(Js.Lang.Ast.Lt, EVar "i", EVar "n")),
                    Some(EAssign(EVar "i", EBinary(Js.Lang.Ast.Add, EVar "i", num 1))),
                    [ SExpr(EAssign(EVar "s", EBinary(Js.Lang.Ast.Add, EVar "s", EVar "i"))) ])
              SReturn(Some(EVar "s")) ]
    expect "b73 loop fn kept at callThreshold=1000"
        (Tier.isTierCallWorthProbing 2500 1000 loopFn)

    let asyncFn = { fn 7304 ["x"] [SReturn(Some(EVar "x"))] with Kind = Async }
    expect "b73 async fn skipped" (not (Tier.isTierCallWorthProbing 2500 1000 asyncFn))

    let withFn = fn 7305 ["o"] [SWith(EVar "o", [SReturn(Some(num 1))])]
    expect "b73 with fn skipped" (not (Tier.isTierCallWorthProbing 2500 1000 withFn))

    let awaitFn = fn 7306 ["x"] [SReturn(Some(EAwait(0, EVar "x")))]
    expect "b73 await fn skipped" (not (Tier.isTierCallWorthProbing 2500 1000 awaitFn))

    expect "b73 maxNodes budget respected"
        (not (Tier.isTierCallWorthProbing 5 1000 loopFn))

    let callDomLoopFn =
        fn 7308 ["n"]
            [ SLoop(2, For,
                    Some(SVarDecl [ { Name = "i"; Kind = Var; Value = Some(num 0) } ]),
                    Some(EBinary(Js.Lang.Ast.Lt, EVar "i", EVar "n")),
                    Some(EAssign(EVar "i", EBinary(Js.Lang.Ast.Add, EVar "i", num 1))),
                    [ for k in 0 .. 7 -> SExpr(ECall(EVar (sprintf "f%d" k), None, [EVar "i"], Plain, false)) ])
              SReturn(Some(num 0)) ]
    expect "b74 call-dominated loop fn skipped at callThreshold=1000"
        (not (Tier.isTierCallWorthProbing 2500 1000 callDomLoopFn))
    expect "b74 call-dominated loop fn allowed at callThreshold=1"
        (Tier.isTierCallWorthProbing 2500 1 callDomLoopFn)
    expect "b74 loop prefilter keeps tight numeric loop"
        (Tier.isTierLoopWorthProbing 2500 2000 1 loopFn)
    expect "b74 loop prefilter skips call-dominated loop at threshold=2000"
        (not (Tier.isTierLoopWorthProbing 2500 2000 2 callDomLoopFn))
    expect "b74 loop prefilter allows call-dominated loop at threshold=10"
        (Tier.isTierLoopWorthProbing 2500 10 2 callDomLoopFn)
    expect "b74 loop prefilter skips missing siteId"
        (not (Tier.isTierLoopWorthProbing 2500 2000 999 loopFn))
    expect "b74 loop prefilter respects maxNodes budget"
        (not (Tier.isTierLoopWorthProbing 5 2000 1 loopFn))

    let tryWrappedLoopFn =
        fn 7309 ["n"]
            [ STry(
                [ SLoop(3, For,
                        Some(SVarDecl [ { Name = "i"; Kind = Var; Value = Some(num 0) } ]),
                        Some(EBinary(Js.Lang.Ast.Lt, EVar "i", EVar "n")),
                        Some(EAssign(EVar "i", EBinary(Js.Lang.Ast.Add, EVar "i", num 1))),
                        []) ],
                Some { Binding = Some "e"; Body = [] },
                None)
              SReturn(Some(num 0)) ]
    expect "b74 loop prefilter keeps try-wrapped loop"
        (Tier.isTierLoopWorthProbing 2500 2000 3 tryWrappedLoopFn)

    // Consistency: never reject any function that checkTierFunctionPreEligibilityForThresholdWithEnvs accepts.
    let pureLongLoopFree =
        fn 7307 ["a"; "b"]
            [ yield SVarDecl [ { Name = "x"; Kind = Var; Value = Some(EBinary(Js.Lang.Ast.Add, EVar "a", EVar "b")) } ]
              for i in 1 .. 15 do
                  yield SVarDecl [ { Name = sprintf "v%d" i; Kind = Var; Value = Some(EBinary(Js.Lang.Ast.Add, EVar (if i = 1 then "x" else sprintf "v%d" (i - 1)), num i)) } ]
              yield SReturn(Some(EVar "v15")) ]
    for f in [ trivialFn; callDomFn; loopFn; callDomLoopFn; asyncFn; withFn; awaitFn; pureLongLoopFree ] do
        for th in [ 1; 100; 1000 ] do
            match Tier.checkTierFunctionPreEligibilityForThresholdWithEnvs 2500 th Set.empty Map.empty Map.empty f with
            | Ok () ->
                expect (sprintf "b73 prefilter must not reject eligible fn %d at th=%d" f.FuncId th)
                    (Tier.isTierCallWorthProbing 2500 th f)
            | Error _ -> ()

    // Runtime check with many trivial loop-free helpers + hot loop function.
    let jit = Js.Program.ensureJitInitialized()
    let helpers =
        [| for i in 0 .. 49 -> sprintf "function h%d(x) { return x + %d; }" i i |]
        |> String.concat "\n"
    let js =
        helpers + "\n" +
        """function driver(n) {
  var acc = 0;
  for (var i = 0; i < n; i++) {
    acc = (acc + h0(i) + h1(i) + h2(i)) | 0;
  }
  return acc;
}
driver(1200)"""
    try
        let res =
            environment [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","1"; "JS_HOT_TIER_SYNC","0"; "JS_HOT_CALL","100"; "JS_HOT_BACKEDGE","100"; "JS_BASELINE_V4_DEFER_BODIES","0" ] (fun () ->
                let entry = Engine.compilePageScript jit js
                ignore (Engine.runWithHeapNamedWithoutCheckpoint "b73-prefilter-warm" entry)
                expect "b73-prefilter compiler timed out" (B4.waitForIdlePageTierCompilerForTesting 5000)
                B4.drainCompletedPageTiers ()
                Engine.runWithHeapNamedWithoutCheckpoint "b73-prefilter-run" entry)
        // sum_{i=0..1199} (3i + 3) = 3 * 1200 * 1201 / 2 = 2161800
        expectNumber "b73 prefilter runtime result" 2161800 res
    finally
        Js.Program.resetForNavigation()

let private b73TypeofFastPath _depth =
    let jit = Js.Program.ensureJitInitialized()
    let js = """
function classify(v) {
  var t = typeof v;
  if (t === "number") return 1;
  if (t === "string") return 2;
  if (t === "boolean") return 3;
  if (t === "undefined") return 4;
  if (t === "function") return 5;
  if (t === "symbol") return 6;
  if (t === "object") return 7;
  return 99;
}
function runAll(iters) {
  var pObj = new Proxy({ a: 1 }, {});
  var pFn = new Proxy(function () { return 1; }, {});
  var samples = [
    0, -42, 12345,
    3.14, -0.0, NaN,
    null, undefined,
    true, false,
    "", "hello", "αβγ",
    { x: 1 }, [1, 2], /abc/,
    function () {}, () => 1,
    Symbol("s"), Symbol.iterator,
    pObj, pFn
  ];
  var acc = 0;
  for (var k = 0; k < iters; k++) {
    var row = 0;
    for (var i = 0; i < samples.length; i++) {
      row = (row * 3 + classify(samples[i])) | 0;
    }
    acc = (acc + (row & 65535)) | 0;
  }
  return acc;
}
runAll(2000)"""
    // Expected per-sample codes:
    // 1,1,1, 1,1,1, 7,4, 3,3, 2,2,2, 7,7,7, 5,5, 6,6, 7,5
    let codes = [| 1;1;1; 1;1;1; 7;4; 3;3; 2;2;2; 7;7;7; 5;5; 6;6; 7;5 |]
    let mutable row = 0
    for c in codes do row <- (row * 3 + c)
    let expected = 2000 * (row &&& 65535)
    let measure label opts =
        try
            environment opts (fun () ->
                let entry = Engine.compilePageScript jit js
                if opts |> List.exists (fun (k, v) -> k = "JS_HOT_TIER" && v = "1") then
                    ignore (Engine.runWithHeapNamedWithoutCheckpoint (label + "-warm") entry)
                    expect (label + " compiler timed out") (B4.waitForIdlePageTierCompilerForTesting 5000)
                    B4.drainCompletedPageTiers ()
                else
                    ignore (Engine.runWithHeapNamedWithoutCheckpoint (label + "-warm") entry)
                let sw = System.Diagnostics.Stopwatch.StartNew()
                let res = Engine.runWithHeapNamedWithoutCheckpoint label entry
                sw.Stop()
                expectNumber (label + " result") expected res
                sw.Elapsed.TotalMilliseconds)
        finally
            Js.Program.resetForNavigation()
    let b4Ms = measure "b73-typeof-b4" [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","0"; "JS_BASELINE_V4_DEFER_BODIES","0" ]
    let t2Ms = measure "b73-typeof-t2" [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","1"; "JS_HOT_TIER_SYNC","0"; "JS_HOT_CALL","50"; "JS_HOT_BACKEDGE","50"; "JS_BASELINE_V4_DEFER_BODIES","0" ]
    printfn "[b73-typeof-bench] BaselineV4=%.2fms Tier2-Async=%.2fms (speedup=%.2fx)" b4Ms t2Ms (if t2Ms > 0.0 then b4Ms / t2Ms else 1.0)

let private b73ArrayCapacityHeader _depth =
    let jit = Js.Program.ensureJitInitialized()
    let js = """
function makeRest(a, ...rest) {
  rest.push(a);
  return rest;
}
function Ctor(x, y, z) {
  this.sum = x + y + z;
}
function run(n) {
  var total = 0;
  for (var i = 0; i < n; i++) {
    var empty = [];
    empty.push(i);
    var lit = [1, 2, 3];
    lit.push(4);
    var r = makeRest(10, i, i + 1);
    var c = new Ctor(1, 2, 3);
    total = (total + empty[0] + empty.length + lit[3] + lit.length + r[0] + r[2] + r.length + c.sum) | 0;
  }
  return total;
}
run(400)"""
    try
        let res =
            environment [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","1"; "JS_HOT_TIER_SYNC","0"; "JS_HOT_CALL","50"; "JS_HOT_BACKEDGE","50"; "JS_BASELINE_V4_DEFER_BODIES","0" ] (fun () ->
                let entry = Engine.compilePageScript jit js
                ignore (Engine.runWithHeapNamedWithoutCheckpoint "b73-arrcap-warm" entry)
                expect "b73-arrcap compiler timed out" (B4.waitForIdlePageTierCompilerForTesting 5000)
                B4.drainCompletedPageTiers ()
                Engine.runWithHeapNamedWithoutCheckpoint "b73-arrcap-run" entry)
        // per i: empty[0]=i, empty.len=1, lit[3]=4, lit.len=4, r[0]=i, r[2]=10, r.len=3, c.sum=6 -> 2i + 28
        // sum_{i=0..399} (2i + 28) = 400*399 + 400*28 = 159600 + 11200 = 170800
        expectNumber "b73 array capacity header result" 170800 res
    finally
        Js.Program.resetForNavigation()

// Batch 75 Track 1: BaselineV4 framed call/construct words save up to 16 bytes
// plus FP/LR between the BaselineFrame.Kind descriptor and the caller return address
// (placing it at d + 56). FuncTable.describeStack must accept it without admitting
// stale return addresses from returned calls.
let private b75ErrorStackFrames _depth =
    let jit = Js.Program.ensureJitInitialized()
    let js = """function where() { return new Error('w').stack.split('\n') }
function outer() { return where() }
var a = where();
var b = outer();
function lineOf(s) { var m = /:(\d+):(\d+)\)?$/.exec(s); return m ? +m[1] : -1 }
function nameOf(s) { var m = /^\s+at (\S+) \(/.exec(s); return m ? m[1] : '' }
var r = [a[0], nameOf(a[1]), nameOf(b[1]), nameOf(b[2]), lineOf(b[2]) - lineOf(a[2]), lineOf(b[1]) === lineOf(a[1])];
try { undefined.x } catch (e) { var s = e.stack.split('\n'); r.push(/^\s+at /.test(s[1]), lineOf(s[1]) - lineOf(a[2])) }
try { (function inner() { null.y })() } catch (e) { r.push(nameOf(e.stack.split('\n')[1])) }
var got1 = r.join();
var exp1 = 'Error: w,where,where,outer,-1,true,true,5,inner';
if (got1 !== exp1) throw new Error('stack1: got ' + got1 + ', expected ' + exp1);

var o = { m() { return new Error('m') }, get g() { return new Error('g') } };
function viaMethod() { return o.m() }
function viaGetter() { return o.g }
function viaCallback() { var r; [1].forEach(function cb() { r = new Error('f') }); return r }
viaMethod();
var g = viaGetter().stack, f = viaCallback().stack;
var got2 = [/^\s+at viaGetter /.test(g.split('\n')[2]), !/ at (Object\.)?m \(/.test(g),
     f.indexOf(' at cb ') > 0, f.indexOf(' at cb ') < f.indexOf(' at viaCallback ')].join();
var exp2 = 'true,true,true,true';
if (got2 !== exp2) throw new Error('stack2: got ' + got2 + ', expected ' + exp2);

function CtorFrame() { this.err = new Error('c'); }
function viaNew() { return new CtorFrame().err.stack; }
var ns = viaNew();
if (ns.indexOf(' at CtorFrame ') <= 0 || ns.indexOf(' at viaNew ') <= ns.indexOf(' at CtorFrame ')) {
  throw new Error('stack3 (new): ' + ns);
}
1"""
    try
        let res =
            environment [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","0"; "JS_BASELINE_V4_DEFER_BODIES","0" ] (fun () ->
                let entry = Engine.compilePageScript jit js
                Engine.runWithHeapNamedWithoutCheckpoint "b75-error-stack" entry)
        expectNumber "b75 error stack frames result" 1 res
    finally
        Js.Program.resetForNavigation()

// Batch 76 Track 1: exercise collapsed LowCodeGen ops (JsMul, JsDiv, JsMod,
// JsEq/JsNe, JsNeg, JsNot, inline JsStrictEq full string comparison, string
// length/charCodeAt) and backedge-only duplicate ftIdx disarm.
let private b76CollapsedOpsAndBackedgeDisarm _depth =
    let jit = Js.Program.ensureJitInitialized()
    let js = """function checkOps(n) {
  var acc = 0;
  var negOne = -1;
  var zero = 0;
  var words = ["", "a", "ab", "object", "function", "undefined"];
  var copies = ["", "a", "a" + "b", "obj" + "ect", "func" + "tion", "undef" + "ined"];
  for (var i = 0; i < n; i++) {
    var k = i % 6;
    if ((zero * negOne) !== 0 || (1 / (zero * negOne)) !== -Infinity) return -1;
    if ((zero / negOne) !== 0 || (1 / (zero / negOne)) !== -Infinity) return -2;
    if ((1 / zero) !== Infinity || (-1 / zero) !== -Infinity || !isNaN(zero / zero)) return -3;
    if ((3 / 2) !== 1.5 || (6 / 3) !== 2) return -4;
    if ((5 % 2) !== 1) return -51;
    if ((1 / ((-4) % 2)) !== -Infinity) return -52;
    if ((7 % 3) !== 1) return -53;
    if ((-(-42)) !== 42 || (1 / (-zero)) !== -Infinity) return -6;
    if (!(!0) || !(!null) || !(!undefined) || !(!false) || !("") !== true || (!!"") !== false || !("x") !== false) return -7;
    if ((null == undefined) !== true || (null != undefined) !== false) return -8;
    if ((NaN == NaN) !== false || (NaN != NaN) !== true) return -9;
    if ((words[k] === copies[k]) !== true || (words[k] !== copies[k]) !== false) return -10;
    if (("object" === "objecX") !== false || ("function" === "functioX") !== false) return -11;
    if (("undefined" === "undefineX") !== false || ("ab" === "ac") !== false) return -12;
    acc = (acc + (3 * 7) + words[k].length + (copies[k].charCodeAt(0) || 0)) | 0;
  }
  return acc;
}
function twoLoops(n) {
  var total = 0;
  for (var a = 0; a < n; a++) {
    total = (total + 1) | 0;
  }
  for (var b = 0; b < n; b++) {
    total = (total + 2) | 0;
  }
  return total;
}
function nestedLoops(outer, inner) {
  var total = 0;
  for (var i = 0; i < outer; i++) {
    for (var j = 0; j < inner; j++) {
      total = (total + ((i * j) % 7)) | 0;
    }
  }
  return total;
}
var c = checkOps(200);
if (c < 0) return c;
var t = twoLoops(300);
var nl = nestedLoops(40, 30);
c + t + nl"""
    try
        let res =
            environment [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","1"; "JS_HOT_TIER_SYNC","0"; "JS_HOT_CALL","0"; "JS_HOT_BACKEDGE","100"; "JS_BASELINE_V4_DEFER_BODIES","0" ] (fun () ->
                let entry = Engine.compilePageScript jit js
                ignore (Engine.runWithHeapNamedWithoutCheckpoint "b76-ops-warm" entry)
                expect "b76 compiler timed out" (B4.waitForIdlePageTierCompilerForTesting 5000)
                B4.drainCompletedPageTiers ()
                Engine.runWithHeapNamedWithoutCheckpoint "b76-ops-run" entry)
        let expOps =
            let lens = [| 0; 1; 2; 6; 8; 9 |]
            let c0s = [| 0; 97; 97; 111; 102; 117 |]
            let mutable s = 0
            for i = 0 to 199 do
                let k = i % 6
                s <- s + 21 + lens.[k] + c0s.[k]
            s
        let expTwo = 900
        let expNested =
            let mutable s = 0
            for i = 0 to 39 do
                for j = 0 to 29 do
                    s <- s + ((i * j) % 7)
            s
        expectNumber "b76 collapsed ops + backedge disarm result" (expOps + expTwo + expNested) res
    finally
        Js.Program.resetForNavigation()

let private b77OsrPrefilterAndDefaultPolicy _depth =
    // 1. Tightened loop OSR prefilter skips call-dominated (2+ calls), alloc-dominated (incl. non-empty arrays),
    //    delete-heavy, and >600-node loops at production backedge thresholds (>= 100), while keeping tight compute loops.
    let callDomLoop =
        fn 7701 ["n"] [
            SLoop(1, While, None, Some(EBinary(Js.Lang.Ast.Lt, EVar "i", EVar "n")), None, [
                SExpr(ECall(EVar "f", None, [], Plain, false))
                SExpr(ECall(EVar "g", None, [], Plain, false))
            ])
        ]
    expect "b77 call-dominated 2-call loop skipped at b=8000"
        (not (Tier.isTierLoopWorthProbing 2500 8000 1 callDomLoop))
    expect "b77 call-dominated 2-call loop allowed at b=1"
        (Tier.isTierLoopWorthProbing 2500 1 1 callDomLoop)
    let padded = { callDomLoop with Body = callDomLoop.Body @ [SReturn(Some(EArray(List.init 24 num)))] }
    expect "cold return must not dilute the hot loop's call density"
        (not (Tier.isTierLoopWorthProbing 2500 8000 1 padded))

    let arrAllocLoop =
        fn 7702 ["n"] [
            SLoop(2, While, None, Some(EBinary(Js.Lang.Ast.Lt, EVar "i", EVar "n")), None, [
                SExpr(EArray [num 1; num 2])
                SExpr(EArray [num 3; num 4])
            ])
        ]
    expect "b77 array-alloc-dominated loop skipped at b=8000"
        (not (Tier.isTierLoopWorthProbing 2500 8000 2 arrAllocLoop))
    let emptyArrays = fn 7706 ["n"] [SLoop(2, While, None, Some(EVar "n"), None, [SExpr(EArray []); SExpr(EArray [])])]
    expect "empty arrays still allocate on each iteration"
        (not (Tier.isTierLoopWorthProbing 2500 8000 2 emptyArrays))

    let deleteLoop =
        fn 7703 ["o"] [
            SLoop(3, While, None, Some(EVar "o"), None, [
                SExpr(EDelete(EVar "o", Named "a"))
                SExpr(EDelete(EVar "o", Named "b"))
            ])
        ]
    expect "b77 delete-dominated loop skipped at b=8000"
        (not (Tier.isTierLoopWorthProbing 2500 8000 3 deleteLoop))

    let computeLoop =
        fn 7704 ["n"] [
            SLoop(4, For, None, Some(EBinary(Js.Lang.Ast.Lt, EVar "i", EVar "n")),
                  Some(EAssign(EVar "i", EBinary(Js.Lang.Ast.Add, EVar "i", num 1))), [
                SExpr(EAssign(EVar "s", EBinary(Js.Lang.Ast.Add, EVar "s", EVar "i")))
            ])
        ]
    expect "b77 pure compute loop allowed at b=8000"
        (Tier.isTierLoopWorthProbing 2500 8000 4 computeLoop)

    let dispatch body =
        fn 7709 ["xs"; "n"; "cb"] [
            SLoop(6, For, None, Some(EBinary(Js.Lang.Ast.Lt, EVar "i", EVar "n")),
                  Some(EAssign(EVar "i", EBinary(Js.Lang.Ast.Add, EVar "i", num 1))), body)
        ]
    let forward = SExpr(call (EVar "cb") [ERead(EVar "xs", Computed(EVar "i"), false)])
    let onlyDispatch = dispatch [forward]
    expect "a counted callback loop is still dispatch-only"
        (not (Tier.isTierLoopWorthProbing 2500 8000 6 onlyDispatch)
         && Tier.isTierLoopWorthProbing 2500 1 6 onlyDispatch)
    let callback = fn 7710 ["v"] [SReturn(Some(EBinary(Js.Lang.Ast.Mul, EVar "v", num 2)))]
    expect "arithmetic in a nested callback is not loop work"
        (not (Tier.isTierLoopWorthProbing 2500 8000 6 (dispatch [SExpr(call (EVar "cb") [EFunction callback])])))
    let accumulate = SExpr(EAssign(EVar "s", EBinary(Js.Lang.Ast.Add, EVar "s", EVar "i")))
    expect "mixed compute and dispatch retains its numeric opportunity"
        (Tier.isTierLoopWorthProbing 2500 8000 6 (dispatch [accumulate; forward]))
    let copying = dispatch [SExpr(EWrite(EVar "xs", Computed(EVar "i"), EVar "v", false)); forward; accumulate]
    expect "a single sum does not pay for dispatch plus an indexed write"
        (not (Tier.isTierLoopWorthProbing 2500 8000 6 copying)
         && Tier.isTierLoopWorthProbing 2500 1 6 copying)
    let coldCalls = { computeLoop with Body = computeLoop.Body @ List.replicate 6 (SExpr(call (EVar "done") [])) }
    expect "cold dispatch after a compute loop only counts towards code size"
        (Tier.isTierLoopWorthProbing 2500 8000 4 coldCalls)

    let hugeLoop =
        fn 7705 ["n"] [
            SLoop(5, While, None, Some(EBinary(Js.Lang.Ast.Lt, EVar "i", EVar "n")), None,
                  [ for _ in 0 .. 220 do yield SExpr(EAssign(EVar "s", EBinary(Js.Lang.Ast.Add, EVar "s", num 1))) ])
        ]
    expect "b77 >600-node loop skipped at b=8000"
        (not (Tier.isTierLoopWorthProbing 2500 8000 5 hugeLoop))

    // The optimizer compiles closures in the residual body eagerly, but an
    // already-created closure arrives as an ordinary frame value.
    let returning child = { computeLoop with Body = computeLoop.Body @ [SReturn(Some(EFunction child))] }
    let deferredBody = lazy [SReturn(Some(num 42))]
    let deferred = fn 7707 [] [SDeferredBody([], deferredBody)]
    expect "OSR continuation must budget nested code"
        (not (Tier.isTierLoopWorthProbing 2500 8000 4 (returning hugeLoop)))
    expect "production OSR must not admit an unbounded deferred closure"
        (not (Tier.isTierLoopWorthProbing 2500 8000 4 (returning deferred)))
    expect "forced OSR still supports deferred closures"
        (Tier.isTierLoopWorthProbing 2500 1 4 (returning deferred))
    let loop = computeLoop.Body.Head
    let prefix = fn 7708 ["n"; "i"; "s"] [SFunctionDecl("init", deferred); loop; SReturn(Some(EVar "init"))]
    expect "deferred closure in the prefix wrongly excluded a numeric loop"
        (Tier.isTierLoopWorthProbing 2500 8000 4 prefix)
    let jit = Js.Program.ensureJitInitialized()
    match Tier.tryCompileTierLoop prefix loop ["n"; "i"; "s"; "init"] with
    | Error why -> failwith why
    | Ok _ -> expect "OSR parsed an already-created closure" (not deferredBody.IsValueCreated)

    // Exercise the opt-in policy without overriding either threshold. A trivial
    // addOne is deliberately ineligible: use a substantial loop-free leaf.
    try
        let js =
            "function leaf(x) { return x" + String.replicate 32 "+1" + """; }
function count(n) { var s = 0; for (var i = 0; i < n; i++) s += i & 1; return s; }
var result = 0;
for (var i = 0; i < 9000; i++) result = leaf(result);
result + count(34000)"""
        environment [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","1"; "JS_HOT_TIER_SYNC","0"
                      "JS_HOT_CALL",null; "JS_HOT_BACKEDGE",null
                      "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0" ] (fun () ->
            let entry = Engine.compilePageScript jit js
            let r = Engine.runWithHeapNamedWithoutCheckpoint "b77-default-warm" entry
            expectNumber "b77 warm result" (9000 * 32 + 17000) r
            expect "b77 async compiler timed out" (B4.waitForIdlePageTierCompilerForTesting 5000)
            B4.drainCompletedPageTiers ()
            let hot = Engine.compilePageScript jit "leaf(10) + count(100)"
            expectNumber "b77 hot result" 92 (Engine.runWithHeapNamedWithoutCheckpoint "b77-default-hot" hot)
            let trace = captureTierTrace ()
            for kind in ["call"; "backedge"] do
                expect (sprintf "missing default %s entry:\n%s" kind trace)
                    (trace.Contains("[tier-enter] " + kind + " ", StringComparison.Ordinal)))
        Js.Program.resetForNavigation()

        // With trace enabled, a hot callback-only loop must not consume the
        // function's one OSR slot before the following numeric loop.
        let actual, trace =
            runTieredPageScript "tier-production-dispatch"
                [ "JS_HOT_TIER","1"; "JS_HOT_TIER_SYNC","1"; "JS_HOT_CALL","0"; "JS_HOT_BACKEDGE","100"
                  "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0" ] """
function visit(n, f) {
  var total = 0;
  for (var i = 0; i < n; i++) f(i);
  for (var j = 0; j < n; j++) total += j;
  return total;
}
var count = 0;
visit(105, function () { count++; }) + count"""
        expectNumber "dispatch before numeric loop" 5565 actual
        expect "trace must identify the same profitable edge as untraced OSR"
            (trace.Contains("[tier-enter] backedge FuncId=1 siteId=2 ", StringComparison.Ordinal))

        // Only the second edge is taken. It must unwind its own handler before
        // using the first edge's transfer code, including the captured total.
        environment [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","1"; "JS_HOT_TIER_SYNC","0"; "JS_HOT_CALL","0"; "JS_HOT_BACKEDGE","1"
                      "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0" ] (fun () ->
            let warm = Engine.compilePageScript jit """
function multi(n) {
  var total = 1;
  function result() { return total; }
  for (var i = 0; i < n; ++i) total += 2;
  try {
    for (var j = 0; j < 4; ++j) total += j;
  } finally { total += 5; }
  return result();
}
multi(0)"""
            expectNumber "shared OSR warmup" 12 (Engine.runWithHeapNamedWithoutCheckpoint "b77-warm" warm)
            expect "shared OSR compiler timed out" (B4.waitForIdlePageTierCompilerForTesting 5000)
            B4.drainCompletedPageTiers ()
            let hot = Engine.compilePageScript jit "multi(0)"
            expectNumber "shared OSR handler and captured local" 12 (Engine.runWithHeapNamedWithoutCheckpoint "b77-hot" hot)
            expect "shared OSR transfer not entered"
                ((captureTierTrace ()).Contains("[tier-enter] backedge ", StringComparison.Ordinal)))
    finally
        Js.Program.resetForNavigation()

let private b82NamedCallbackDispatch _depth =
    let jit = Js.Program.ensureJitInitialized()
    try
        environment [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","0"; "JS_GC_VERIFY","1" ] (fun () ->
            let js = """
var gets = 0, methods = 0, traps = 0, expected;
function capture(k) {
  return function(a, b, c) {
    if (this !== expected || arguments.length !== 3) throw 1;
    return this.bias + k + 100*a + 10*b + c;
  };
}
var proto = {
  get v() { if (this !== expected) throw 2; ++gets; return this.bias; },
  get m() { ++methods; return capture(this.bias); }
};
function combine(x, y) { return x*1000 + y; }
function read(o, cb) { expected = o; return cb(o.v, o.m(1,2,3)); }
var clean = Object.create(proto), busy = Object.create(proto);
clean.bias = 4; busy.bias = 5;
if (read(clean, combine) !== 4131 || read(clean, combine) !== 4131) throw 3;
for (var j = 0; j < 80; ++j) busy["extra" + j] = j;
if (read(busy, combine) !== 5133) throw 4;
// Same low hash bits as v and m; an occupied home bucket cannot prove absence.
busy["\u0176"] = 0; busy["\u016d"] = 0;
Object.defineProperty(busy, "v", {value: 9, configurable: true});
Object.defineProperty(busy, "m", {value: capture(8), configurable: true});
if (read(busy, combine) !== 9136 || gets !== 3 || methods !== 3) throw 5;
delete busy.v; delete busy.m;
var proxy = new Proxy(combine, { apply: function(f, t, a) {
  ++traps; return f(a[0], a[1]) + 1;
} });
if (read(busy, proxy) !== 5134) throw 6;
Object.defineProperty(proto, "m", {get: function() { throw 42; }});
var caught = 0;
try { read(clean, proxy); } catch (e) { caught = e; }
caught * 1000 + gets * 100 + methods * 10 + traps"""
            let entry = Engine.compilePageScript jit js
            let result = Engine.runWithHeapNamedWithoutCheckpoint "b82-named-callback-dispatch" entry
            expectNumber "b82 getter effects and callback arguments" 42541 result)
    finally
        Js.Program.resetForNavigation()

let private b83NamedGetterDispatch _depth =
    let jit = Js.Program.ensureJitInitialized()
    try
        environment [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","0"; "JS_BASELINE_V4_DEFER_BODIES","0"
                      "JS_GC_STRESS","1"; "JS_GC_VERIFY","1" ] (fun () ->
            let run label expected source =
                let entry = Engine.compilePageScript jit source
                expectNumber label expected (Engine.runWithHeapNamedWithoutCheckpoint label entry)
            // Independent calls through a local callback must not consume an
            // arena slot each. Keep the global/property overhead out of the bound.
            let calls = String.replicate 64 "x = cb(x);"
            let before = Js.Compile.IcSlots.getICSlotCount()
            run "b83 callback sites" 64
                ("(function(cb){var x = 0;" + calls + "return x;})(function(n){return n+1;})")
            let slots = Js.Compile.IcSlots.getICSlotCount() - before
            expect (sprintf "b83 local calls used %d IC slots" slots) (slots < 64L)
            run "b83 named getter dispatch" 42 """
var calls = 0, traps = 0, obj;
function makeGetter(k) {
  return function() {
    if (this !== obj || arguments.length !== 0) throw 1;
    ++calls;
    var saved = { v: this.x + k };
    return function(y) { return this.x + saved.v + y; };
  };
}
var proto = {};
Object.defineProperty(proto, "m", {get: makeGetter(3), configurable: true});
obj = Object.create(proto);
obj.x = 10;
function use(o, arg) { return o.m(arg()); }
function inc() { return ++obj.x; }
if (use(obj, inc) !== 35 || use(obj, inc) !== 38) throw 2;
var wrapped = new Proxy(makeGetter(1), {apply: function(f, self, a) {
  if (self !== obj || a.length !== 0) throw 3;
  ++traps; return f.call(self);
}});
Object.defineProperty(obj, "m", {get: wrapped, configurable: true});
if (use(obj, inc) !== 39 || calls !== 3 || traps !== 1) throw 4;
function read(o) { return o.v; }
Object.defineProperty(obj, "v", {get: function(){ throw 17; }, configurable: true});
try { read(obj); throw 5; } catch (e) { if (e !== 17) throw e; }
Object.defineProperty(obj, "v", {get: undefined, set: function(x){}, configurable: true});
if (read(obj) !== undefined) throw 6;
Object.defineProperty(obj, "v", {get: function(){ return this.x; }});
function apply(fn, a) { return fn(a); }
read(obj) + apply(Math.abs, -12) + apply(function(x){return x + 1;}, 16)""")
    finally
        Js.Program.resetForNavigation()

let private b81Tier2ReadIc _depth =
    let jit = Js.Program.ensureJitInitialized()
    let opts =
        [ "JS_HOT_TIER","1"; "JS_HOT_TIER_SYNC","0"; "JS_HOT_CALL","1"
          "JS_HOT_BACKEDGE","0"; "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0" ]
    try
        environment opts (fun () ->
            let run label expected js =
                let entry = Engine.compilePageScript jit js
                expectNumber label expected (Engine.runWithHeapNamedWithoutCheckpoint label entry)
            run "b81 read warmup" 101 """
function pair(o) {
  var first = o.v;
  var second = o.v;
  return first.n * 100 + second.n;
}
var own = { pad: 0, v: { n: 1 } };
var left = { v: { n: 2 } }, right = { v: { n: 3 } };
var a = Object.create(left), b = Object.create(right);
var calls = 0, stopAt = 0;
var acc = { get v() {
  if (++calls === stopAt) throw 42;
  return { n: calls };
} };
pair(own); pair(own)"""
            expect "b81 read compiler timed out" (B4.waitForIdlePageTierCompilerForTesting 5000)
            B4.drainCompletedPageTiers ()
            // Same receiver layout, different prototypes. Keep the first result
            // live across the second access, including calls that allocate.
            run "b81 read polymorphic" 506 """
for (var i = 0; i < 2; ++i) {
  if (pair(a) !== 202 || pair(b) !== 303 || pair(own) !== 101) throw 1;
  if (pair(acc) !== 102 + 202 * i) throw 2;
}
pair(acc)"""
            expect "b81 pair never entered Tier 2" ((captureTierTrace ()).Contains("[tier-enter] call FuncId=1 ", StringComparison.Ordinal))
            run "b81 read throwing getter" 42 """
stopAt = 8;
var caught = 0;
try { pair(acc); } catch (e) { caught = e; }
caught"""
            run "b81 read invalidation" 707 """
right.v = { n: 7 };
if (pair(a) !== 202) throw 3;
pair(b)"""
            run "b81 read proxy receiver" 910 """
var proxy = new Proxy(own, { get: function(target, key, receiver) {
  if (receiver !== proxy || key !== "v") throw 4;
  return { n: ++calls };
} });
pair(proxy)""")
    finally
        Js.Program.resetForNavigation()

let private b78BitwiseFastPath _depth =
    let jit = Js.Program.ensureJitInitialized()
    let js = """
function bitSuite(n) {
  var a = 0x0FFFFFFF;
  var b = -0x10000000;
  var acc = 0;
  for (var i = 0; i < n; i++) {
    var x = (i * 7 - 500) | 0;
    var y = (i * 3 + 11) | 0;
    acc = (acc + (x & y)) | 0;
    acc = (acc + (x & 255)) | 0;
    acc = (acc + (x | y)) | 0;
    acc = (acc + (x ^ y)) | 0;
    acc = (acc + (~x)) | 0;
    acc = (acc + (x >> (y & 7))) | 0;
    acc = (acc + (x << (y & 3))) | 0;
    acc = (acc + ((x & 0xFFFF) >>> (y & 3))) | 0;
    acc = (acc + (+x)) | 0;
  }
  // Boundary & overflow checks (must match HeapNumber fallback exactly)
  var edge = 0;
  if ((a << 1) === 536870910) edge += 1;
  if ((1 << 31) === -2147483648) edge += 2;
  if ((-1 << 28) === -268435456) edge += 4;
  if ((-1 << 29) === -536870912) edge += 8;
  if ((-1 >>> 0) === 4294967295) edge += 16;
  if ((-1 >>> 4) === 268435455) edge += 32;
  if ((-1 >>> 31) === 1) edge += 64;
  if ((1 << 32) === 1) edge += 128;
  if ((16 >> -31) === 8) edge += 256;
  if ((-1 >> -1) === -1) edge += 512;
  if ((~0) === -1 && (~1) === -2 && (~(-1)) === 0) edge += 1024;
  if (((3.7 | 0) === 3) && ((-3.7 | 0) === -3)) edge += 2048;
  if ((("42" & 255) === 42) && ((true << 2) === 4)) edge += 4096;
  if (((null | 5) === 5) && ((undefined ^ 7) === 7) && ((NaN | 0) === 0)) edge += 8192;
  if ((b >> 0) === -268435456) edge += 16384;
  if ((+(3.5)) === 3.5 && (+"12") === 12 && (+true) === 1) edge += 32768;
  if (edge !== 65535) return -edge;
  return acc;
}
bitSuite(2000)"""
    let runOne label opts =
        try
            environment opts (fun () ->
                let entry = Engine.compilePageScript jit js
                let r1 = Engine.runWithHeapNamedWithoutCheckpoint (label + "-1") entry
                if opts |> List.exists (fun (k, v) -> k = "JS_HOT_TIER" && v = "1") then
                    expect "b78 async compiler timed out" (B4.waitForIdlePageTierCompilerForTesting 5000)
                    B4.drainCompletedPageTiers ()
                    let e2 = Engine.compilePageScript jit "bitSuite(2000)"
                    let r2 = Engine.runWithHeapNamedWithoutCheckpoint (label + "-2") e2
                    r1, r2
                else
                    r1, r1)
        finally
            Js.Program.resetForNavigation()
    let b4a, _ = runOne "b78-bit-b4" [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","0"; "JS_BASELINE_V4_DEFER_BODIES","0" ]
    let t2a, t2b = runOne "b78-bit-t2" [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","1"; "JS_HOT_TIER_SYNC","0"; "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","100"; "JS_BASELINE_V4_DEFER_BODIES","0" ]
    expect (sprintf "b78 bitwise warm mismatch: b4=0x%08X t2=0x%08X" (uint32 b4a) (uint32 t2a)) (uint32 b4a = uint32 t2a)
    expect (sprintf "b78 bitwise hot mismatch: b4=0x%08X t2=0x%08X" (uint32 b4a) (uint32 t2b)) (uint32 b4a = uint32 t2b)
    expect (sprintf "b78 bitwise expected SMI result, got 0x%016X" t2b) ((t2b &&& 7L) = 1L)
    let gotVal = (int32 (uint32 t2b)) >>> 3
    expect (sprintf "b78 bitwise edge bits failed: got %d" gotVal) (not (gotVal >= -65535 && gotVal <= 0))

let private b81BackedgeContinuations _depth =
    let loop = SLoop(1, While, None, Some(EVar "x"), None, [SBreak None])
    let checkPath expected name statement =
        let f = fn 1 ["x"] [statement; SReturn(Some(EVar "x"))]
        expect (name + " prefilter") (Tier.isTierLoopWorthProbing 2500 8000 1 f = expected)
        expect (name + " eligibility") (Tier.isTierLoopEligible Set.empty f loop ["x"] = expected)
    checkPath true "catch continuation" (STry([SThrow(num 1)], Some { Binding = None; Body = [loop] }, Some []))
    checkPath false "pending finally completion" (STry([SReturn(Some(num 1))], None, Some [loop]))
    checkPath false "live iterator" (SLoop(2, ForOf, Some(SExpr(EVar "x")), Some(EVar "x"), None, [loop]))
    let captured = SLoop(3, For, Some(SVarDecl [{ Name = "x"; Kind = Let; Value = Some(num 0) }]), None, None, [loop])
    let capturedFn = fn 2 [] [captured]
    let env = Map.ofList ["x", (0, false)]
    for target in [captured; loop] do
        expect "cannot resume across per-iteration environment cloning"
            (not (Tier.isTierLoopEligibleWithEnvs Set.empty env Map.empty capturedFn target []))

    // The outer loops take at most one backedge. At threshold two a witness
    // therefore proves entry at the inner site, not merely the enclosing loop.
    let source = """
function nested() {
  var s = 0, i = 0, tests = 0;
  outer: for (; ++tests < 5; ++i) {
    s += 100;
    try {
      for (var j = 0; j < 5; j++) {
        s += 1;
        if (i === 0 && j === 3) continue outer;
      }
      if (i === 1) break;
      s += 1000;
    } finally { s += 10; }
  }
  return s + i + tests;
}
function protectedLoop() {
  var s = 0, i = 0;
  try {
    try {
      s += 100;
      while (i < 5) {
        ++i;
        if (i === 4) throw 7;
        s += i;
      }
    } finally { s += 10; }
  } catch (e) { s += e; }
  return s;
}
function fromCatch(o) {
  try { throw 7; }
  catch (e) {
    for (var i = 0; i < 4; i++) e += i;
    throw e;
  } finally { o.n += 1; }
}
function pending(o) {
  try { return 17; }
  finally { for (var i = 0; i < 4; i++) o.n += 1; }
}
function doOuter() {
  var i = 0, n = 0;
  do {
    ++i;
    for (var j = 0; j < 4; ++j) n += i;
    if (i === 1) continue;
    n += 10;
  } while (i < 2);
  return n;
}
function breakAndReturn() {
  var i = 0, n = 0;
  try {
    for (; i < 3; ++i) {
      while (n < 5) ++n;
      if (n === 5) break;
    }
    return 7;
  } finally {
    if (i === 0 && n === 5) return 8;
  }
}
function run() {
  var o = {n: 0}, caught = 0;
  if (nested() !== 232) return -1;
  if (protectedLoop() !== 123) return -2;
  try { fromCatch(o); } catch (e) { caught = e; }
  if (caught !== 13 || o.n !== 1) return -3;
  if (pending(o) !== 17 || o.n !== 5) return -4;
  if (doOuter() !== 22) return -5;
  if (breakAndReturn() !== 8) return -6;
  return 1;
}
run()"""
    let options =
        [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","1"; "JS_HOT_TIER_SYNC","1"
          "JS_HOT_CALL","0"; "JS_HOT_BACKEDGE","2"; "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0" ]
    try
        let actual, trace = runTieredPageScript "b81-backedge-continuations" options source
        expectNumber "backedge control flow" 1 actual
        let entered id = trace.Contains(sprintf "[tier-enter] backedge FuncId=%d " id, StringComparison.Ordinal)
        for id in [1; 2; 3; 5; 6] do
            expect (sprintf "missing backedge entry for FuncId=%d:\n%s" id trace) (entered id)
        expect "resumed inside a finally with pending return" (not (entered 4))
    finally
        Js.Program.resetForNavigation()

let private b79BranchFusionAndMul _depth =
    let jit = Js.Program.ensureJitInitialized()
    let js = """
function b79Suite(n) {
  var acc = 0;
  var fail = 0;

  // Hot loop exercising fused <, <=, >, >=, ===, !== on Smis & literals
  for (var i = 0; i < n; i++) {
    var x = i - 50;
    var y = (i % 17) - 8;
    if (i < 100) acc += 1;
    if (i <= 50) acc += 2;
    if (i > 120) acc += 3;
    if (i >= 150) acc += 4;
    if (10 < x) acc += 5;
    if (10 <= x) acc += 6;
    if (10 > x) acc += 7;
    if (10 >= x) acc += 8;
    if (x < y) acc += 1;
    else if (x === y) acc += 2;
    else if (x > y) acc += 3;
    if (y !== 0) acc += 1;
    if (0 === y) acc += 2;
    if (x <= y) acc += 1;
    if (x >= y) acc += 1;
    // Literal add/sub in loop
    acc = (acc + (y + 3)) | 0;
    acc = (acc + (3 + y)) | 0;
    acc = (acc + (y - 3)) | 0;
    acc = (acc + (3 - y)) | 0;
    acc = (acc + (y + (-1))) | 0;
    acc = (acc + (y - (-1))) | 0;
    acc = (acc + (y * 2)) | 0;
    acc = (acc + (2 * y)) | 0;
    // Value-producing comparisons with literals
    var ltLit = x < 0;
    var litLt = 0 < x;
    var eqLit = y === 0;
    var neLit = 0 !== y;
    if (ltLit) acc += 1;
    if (litLt) acc += 1;
    if (eqLit) acc += 1;
    if (neLit) acc += 1;
  }

  // Non-Smi & edge comparisons (must preserve exact JS semantics)
  var nan = NaN;
  var negZero = -0;
  var posZero = +0;
  var zero = 0;
  var neg = -1;
  var neg5 = -5;
  var pos = 5;
  var f1 = 1.5;
  var f2 = -1.5;
  var f3 = 3.0;
  var smiMax = 0x0FFFFFFF;
  var smiMin = -0x10000000;
  var s1 = "ab";
  var s2 = "abc";
  var sDyn = "a" + "b";
  var o1 = { a: 1 };
  var o2 = { a: 1 };

  // NaN
  if (nan < 0) fail |= 1;
  if (nan <= 0) fail |= 1;
  if (nan > 0) fail |= 1;
  if (nan >= 0) fail |= 1;
  if (0 < nan) fail |= 1;
  if (0 <= nan) fail |= 1;
  if (0 > nan) fail |= 1;
  if (0 >= nan) fail |= 1;
  if (nan === nan) fail |= 1;
  if (!(nan !== nan)) fail |= 1;
  if (nan === 0) fail |= 1;
  if (!(nan !== 0)) fail |= 1;

  // -0 and +0
  if (!(negZero === posZero)) fail |= 2;
  if (!(posZero === negZero)) fail |= 2;
  if (negZero !== posZero) fail |= 2;
  if (!(negZero === 0)) fail |= 2;
  if (!(0 === negZero)) fail |= 2;
  if (negZero !== 0) fail |= 2;
  if (0 !== negZero) fail |= 2;
  if (negZero < 0) fail |= 2;
  if (!(negZero <= 0)) fail |= 2;
  if (negZero > 0) fail |= 2;
  if (!(negZero >= 0)) fail |= 2;

  // Floats & Smi boundaries
  if (!(f2 < 0)) fail |= 4;
  if (!(f1 > 1)) fail |= 4;
  if (!(f3 === 3)) fail |= 4;
  if (!(3 === f3)) fail |= 4;
  if (!(smiMin < smiMax)) fail |= 4;
  if (!(smiMin < 0)) fail |= 4;
  if (!(0 < smiMax)) fail |= 4;
  if (!(-1 < 0)) fail |= 4;
  if (!(-1 <= -1)) fail |= 4;
  if (!(0 > -1)) fail |= 4;
  if (!(-1 >= -1)) fail |= 4;
  if (!(smiMax + 1 === 268435456)) fail |= 4;
  if (!(1 + smiMax === 268435456)) fail |= 4;
  if (!(smiMin - 1 === -268435457)) fail |= 4;
  if (!((-1) - smiMax === -268435456)) fail |= 4;
  if (!(0 - smiMin === 268435456)) fail |= 4;
  if (!(smiMax + 0 === 268435455)) fail |= 4;
  if (!(0 + smiMin === -268435456)) fail |= 4;
  if (!(smiMin - 0 === -268435456)) fail |= 4;
  if (!(f1 + 1 === 2.5)) fail |= 4;
  if (!(1 + f1 === 2.5)) fail |= 4;
  if (!(f1 - 1 === 0.5)) fail |= 4;
  if (!(1 - f1 === -0.5)) fail |= 4;

  // Strings
  if (!(s1 < s2)) fail |= 8;
  if (!(s1 <= s2)) fail |= 8;
  if (!(s2 > s1)) fail |= 8;
  if (!(s2 >= s1)) fail |= 8;
  if (!(s1 === sDyn)) fail |= 8;
  if (s1 !== sDyn) fail |= 8;
  if (s1 === s2) fail |= 8;
  if (!(s1 !== s2)) fail |= 8;
  if (!("a" + 1 === "a1")) fail |= 8;
  if (!(1 + "a" === "1a")) fail |= 8;

  // Objects, coercion, exceptions
  if (!(o1 === o1)) fail |= 16;
  if (o1 !== o1) fail |= 16;
  if (o1 === o2) fail |= 16;
  if (!(o1 !== o2)) fail |= 16;
  var threw = false;
  var boom = { valueOf: function() { throw "b79-boom"; } };
  try {
    if (boom < 1) fail |= 16;
  } catch (e) {
    if (e === "b79-boom") threw = true;
  }
  if (!threw) fail |= 16;

  // null, undefined, booleans, BigInt
  if (!(null === null)) fail |= 32;
  if (!(undefined === undefined)) fail |= 32;
  if (null === undefined) fail |= 32;
  if (!(null !== undefined)) fail |= 32;
  if (null === 0) fail |= 32;
  if (undefined === 0) fail |= 32;
  if (!(null < 1)) fail |= 32;
  if (undefined < 1) fail |= 32;
  if (!(true === true)) fail |= 32;
  if (!(false === false)) fail |= 32;
  if (true === 1) fail |= 32;
  if (false === 0) fail |= 32;
  if (!(true !== 1)) fail |= 32;
  if (!(false !== 0)) fail |= 32;
  if (!(false < true)) fail |= 32;
  if (1n === 1) fail |= 32;
  if (!(1n !== 1)) fail |= 32;
  if (!(1n < 2)) fail |= 32;

  // JsMul: -0 in both operand orders, +0, overflow into HeapNumber, non-Smi
  if (!Object.is((-1) * 0, -0)) fail |= 64;
  if (!Object.is(0 * (-1), -0)) fail |= 64;
  if (!Object.is(neg * zero, -0)) fail |= 64;
  if (!Object.is(zero * neg, -0)) fail |= 64;
  if (!Object.is(neg5 * zero, -0)) fail |= 64;
  if (!Object.is(zero * neg5, -0)) fail |= 64;
  if (!Object.is(neg * 0, -0)) fail |= 64;
  if (!Object.is(0 * neg, -0)) fail |= 64;
  if (!Object.is(0 * 0, 0)) fail |= 128;
  if (!Object.is(zero * zero, 0)) fail |= 128;
  if (!Object.is(5 * 0, 0)) fail |= 128;
  if (!Object.is(0 * 5, 0)) fail |= 128;
  if (!Object.is(pos * zero, 0)) fail |= 128;
  if (!Object.is(zero * pos, 0)) fail |= 128;
  if (!(smiMax * 2 === 536870910)) fail |= 256;
  if (!(smiMin * (-1) === 268435456)) fail |= 256;
  if (!(65536 * 65536 === 4294967296)) fail |= 256;
  if (!(smiMin * smiMin === 72057594037927936)) fail |= 256;
  if (!(smiMin * 1 === -268435456)) fail |= 256;
  if (!(smiMax * 1 === 268435455)) fail |= 256;
  if (!(2 * f1 === 3)) fail |= 512;
  if (!(f1 * 2 === 3)) fail |= 512;
  if (!("3" * 4 === 12)) fail |= 512;
  if (!(4 * "3" === 12)) fail |= 512;
  if (!Object.is(null * -1, -0)) fail |= 512;
  if (!(true * 5 === 5)) fail |= 512;
  if (!Number.isNaN(nan * 0)) fail |= 512;

  if (fail !== 0) return -fail;
  return acc;
}
b79Suite(300)"""
    let runOne label opts =
        try
            environment opts (fun () ->
                let entry = Engine.compilePageScript jit js
                let r1 = Engine.runWithHeapNamedWithoutCheckpoint (label + "-1") entry
                if opts |> List.exists (fun (k, v) -> k = "JS_HOT_TIER" && v = "1") then
                    expect "b79 async compiler timed out" (B4.waitForIdlePageTierCompilerForTesting 5000)
                    B4.drainCompletedPageTiers ()
                    let e2 = Engine.compilePageScript jit "b79Suite(300)"
                    let r2 = Engine.runWithHeapNamedWithoutCheckpoint (label + "-2") e2
                    r1, r2
                else
                    r1, r1)
        finally
            Js.Program.resetForNavigation()
    let b4a, _ = runOne "b79-b4" [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","0"; "JS_BASELINE_V4_DEFER_BODIES","0" ]
    let t2a, t2b = runOne "b79-t2" [ "JS_BASELINE_V4","1"; "JS_HOT_TIER","1"; "JS_HOT_TIER_SYNC","0"; "JS_HOT_CALL","1"; "JS_HOT_BACKEDGE","100"; "JS_BASELINE_V4_DEFER_BODIES","0" ]
    expect (sprintf "b79 warm mismatch: b4=0x%08X t2=0x%08X" (uint32 b4a) (uint32 t2a)) (uint32 b4a = uint32 t2a)
    expect (sprintf "b79 hot mismatch: b4=0x%08X t2=0x%08X" (uint32 b4a) (uint32 t2b)) (uint32 b4a = uint32 t2b)
    expect (sprintf "b79 expected SMI result, got 0x%016X" t2b) ((t2b &&& 7L) = 1L)
    let gotVal = (int32 (uint32 t2b)) >>> 3
    expect (sprintf "b79 suite failed mask: %d" (-gotVal)) (gotVal > 0)

let private b80SmiGuards _depth =
    let jit = Js.Program.ensureJitInitialized()
    let source = """
function guarded(x, y, limit, replace) {
  var a = x & 255, b = y & 255;
  var product = (a + 1) * (b + 1) - 1;
  var negative = ~((a ^ b) >> 1);
  if (negative >= 0) return -1;
  if (!(0 < product)) return -1;
  if (product <= negative) return -1;
  if (a === limit) return -2;
  if (limit < b) return -9;
  var mixed = b;
  if (replace) mixed = limit;
  if (mixed + 1 !== (replace ? limit + 1 : b + 1)) return -3;

  // A bounded result can still overflow on its next operation, or make -0.
  var wide = x >>> 4;
  if (wide === 268435455) {
    if (wide + 1 <= wide || 0 >= wide * 2) return -4;
    if ((wide << 1) !== 536870910 || (x >>> 0) !== 4294967295) return -5;
    if ((x | 0) !== -1 || (x | 0) + 1 !== 0) return -6;
  }
  if (b === 0 && !Object.is(negative * b, -0)) return -7;
  if (a === 0 && (x | 0) - 1 !== 536870911) return -8;
  return product + negative;
}
guarded(7, 3, 4, false);
guarded(7, 3, 4, false)"""
    let opts =
        [ "JS_HOT_TIER","1"; "JS_HOT_TIER_SYNC","0"; "JS_HOT_CALL","1"
          "JS_HOT_BACKEDGE","0"; "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0" ]
    try
        environment opts (fun () ->
            let run label expected js =
                let entry = Engine.compilePageScript jit js
                expectNumber label expected (Engine.runWithHeapNamedWithoutCheckpoint label entry)
            run "b80 warmup" 28 source
            expect "b80 async compiler timed out" (B4.waitForIdlePageTierCompilerForTesting 5000)
            B4.drainCompletedPageTiers ()
            run "b80 bounded arithmetic" 28 "guarded(7, 3, 4, false)"
            expect "b80 guarded never entered Tier 2" ((captureTierTrace ()).Contains("[tier-enter] call FuncId=1 ", StringComparison.Ordinal))
            run "b80 shift overflow and negative zero" 127 "guarded(-1, 0, 1, false)"
            run "b80 coercion and reassignment" 28 """guarded("7", 3.5, "4", true)"""
            run "b80 heap integer" 1 "guarded(536870912, 3, 4.5, true)"
            run "b80 fractional comparison" -9 "guarded(7, 3, 2.5, false)"
            run "b80 signed zero comparison" -2 "guarded(0, 3, -0, false)")
    finally
        Js.Program.resetForNavigation()

// An inherited read-only property blocks assignment even though the receiver
// itself is extensible. Receivers with equal layouts can have different
// prototypes, so an add-property transition warmed elsewhere must not hit here.
let private inheritedFrozenWrites _depth =
    // The write kernels come first so that they own FuncIds 1-4.
    let source = """
function sloppyNamed(o, k, v) { return o.x = v; }
function sloppyComputed(o, k, v) { return o[k] = v; }
function strictNamed(o, k, v) { "use strict"; return o.x = v; }
function strictComputed(o, k, v) { "use strict"; return o[k] = v; }
function readNamed(o) { return o.x; }
function must(label, ok) { if (!ok) throw new Error(label); }
function own(o, k) { return Object.prototype.hasOwnProperty.call(o, k); }
function pad(o, n) { for (var i = 0; i < n; ++i) o["p" + i] = i; return o; }
function defineX(o, v) {
  Object.defineProperty(o, "x", { value: v, writable: true, enumerable: true, configurable: true });
  return o;
}
var frozen = Object.freeze({ x: 7 });
var middle = Object.create(frozen);
middle.tag = 1;
var frozenShadow = Object.freeze(defineX(Object.create({ x: 1 }), 7));
var frozenArray = [];
frozenArray.x = 7;
Object.freeze(frozenArray);
function frozenFunction() {}
frozenFunction.x = 7;
Object.freeze(frozenFunction);
var setterCalls = 0, setterThis = null;
var accessors = Object.freeze({
  get x() { return this.slot; },
  set x(v) { ++setterCalls; setterThis = this; this.slot = v; }
});

function checkBlocked(label, write, k, strict) {
  var protos = [Object.freeze({ x: 7 }), frozen, middle, Object.create(middle), frozenShadow,
                frozenArray, frozenFunction];
  for (var i = 0; i < protos.length; ++i) {
    for (var n = 0; n < 3; ++n) {
      // Always a fresh receiver: an own x left by an earlier bad write would
      // make a later strict assignment legal and hide the missing TypeError.
      var o = pad(Object.create(protos[i]), n), got = 0, error = null;
      try { got = write(o, k, 99); } catch (e) { error = e; }
      var where = label + " proto " + i + " pad " + n;
      if (strict) must(where + " TypeError", error instanceof TypeError);
      else must(where + " returns RHS", error === null && got === 99);
      must(where + " own x", !own(o, "x"));
      must(where + " read", readNamed(o) === 7 && o[k] === 7);
      must(where + " prototype", protos[i].x === 7 && frozen.x === 7);
      must(where + " middle own x", !own(middle, "x"));
    }
  }
}
function checkAllowed(label, write, k) {
  var shadow = defineX(Object.create(frozen), 20), child = Object.create(shadow);
  must(label + " inherited shadow RHS", write(child, k, 21) === 21);
  must(label + " inherited shadow", own(child, "x") && readNamed(child) === 21 && shadow.x === 20);
  must(label + " own shadow RHS", write(shadow, k, 22) === 22);
  must(label + " own shadow", readNamed(shadow) === 22 && child.x === 21 && frozen.x === 7);

  var targets = [Object.create(accessors), Object.create(Object.create(accessors))];
  for (var i = 0; i < targets.length; ++i) {
    var target = targets[i];
    setterCalls = 0; setterThis = null;
    must(label + " setter RHS", write(target, k, 31 + i) === 31 + i);
    must(label + " setter call", setterCalls === 1 && setterThis === target);
    must(label + " setter storage", !own(target, "x") && own(target, "slot") && !own(accessors, "slot"));
    must(label + " getter", readNamed(target) === 31 + i);
  }

  var base = Object.freeze({ y: 1 }), missing = Object.create(base);
  must(label + " missing RHS", write(missing, k, 41) === 41);
  must(label + " missing key", own(missing, "x") && readNamed(missing) === 41 && !("x" in base));
}
function warm(label, write, k) {
  for (var i = 0; i < 4; ++i) {
    // The last two have the empty layout that blocked receivers start with.
    var shapes = [{ x: 0 }, { a: 1, x: 0 }, Object.create({ x: 1 }), Object.create({})];
    for (var j = 0; j < shapes.length; ++j) {
      must(label + " warm RHS", write(shapes[j], k, 10 + i) === 10 + i);
      must(label + " warm own", own(shapes[j], "x") && readNamed(shapes[j]) === 10 + i);
    }
  }
}
function warmAll() {
  warm("sloppy named", sloppyNamed, "x");
  warm("sloppy computed", sloppyComputed, "x");
  warm("strict named", strictNamed, "x");
  warm("strict computed", strictComputed, "x");
}
function checkAll() {
  checkBlocked("sloppy named", sloppyNamed, "x", false);
  checkBlocked("sloppy computed", sloppyComputed, "x", false);
  checkBlocked("strict named", strictNamed, "x", true);
  checkBlocked("strict computed", strictComputed, "x", true);
  checkAllowed("sloppy named", sloppyNamed, "x");
  checkAllowed("sloppy computed", sloppyComputed, "x");
  checkAllowed("strict named", strictNamed, "x");
  checkAllowed("strict computed", strictComputed, "x");
}
"""
    let run tiered order calls =
        let label = sprintf "js-tier-inherited-frozen %s %s" (if tiered then "tiered" else "baseline") order
        let hot = if tiered then "1" else "0"
        let options =
            [ "JS_BASELINE_V4","1"; "JS_HOT_TIER",hot; "JS_HOT_TIER_SYNC","1"
              "JS_HOT_CALL",hot; "JS_HOT_BACKEDGE","0"
              "JS_TIER_TRACE","1"; "JS_BASELINE_V4_DEFER_BODIES","0" ]
        try
            let actual, trace = runTieredPageScript label options (source + calls)
            expectNumber label 1 actual
            if tiered then
                for id = 1 to 4 do
                    expect (sprintf "%s: write kernel %d never entered Tier 2" label id)
                        (trace.Contains(sprintf "[tier-enter] call FuncId=%d " id, StringComparison.Ordinal))
            else
                expect (label + ": unexpected tier entry")
                    (not (trace.Contains("[tier-enter]", StringComparison.Ordinal)))
        finally
            Js.Program.resetForNavigation()
    for tiered in [ false; true ] do
        run tiered "cold" "checkAll(); warmAll(); checkAll(); 1"
        run tiered "warmed" "warmAll(); checkAll(); checkAll(); 1"

let cases : (string * (int -> unit)) list =
    [ "gc-pushcatch-handler-phi", gcPushCatchHandlerPhiCase
      "js-idb-proxy-rest-spread", idbProxyRestAndSpreadTier
      "js-b71-tier2-fast-calls", tier2FastCallsAndExceptions
      "js-b71-tier2-proxy-apply", tier2ProxyApplyAndReceiver
      "js-b71-tier2-poly-ic", tier2PolyAndInheritedIcGet
      "js-b71-tier2-speed-bench", tier2SpeedBench
      "js-b72-tier2-call-ic", tier2CallIcPolyAndFallback
      "js-b72-tier2-write-ic", tier2WriteIcPolyTransitionAndSemantics
      "js-b72-tier2-array-string-idx", tier2ArrayStringIndexing
      "js-b72-tier2-compile-and-exec-bench", tier2CompileAndExecBench
      "js-b73-tier2-prefilter-fast", b73PrefilterWorthProbing
      "js-b73-tier2-typeof-fast", b73TypeofFastPath
      "js-b73-array-capacity-header", b73ArrayCapacityHeader
      "js-b75-error-stack-frames", b75ErrorStackFrames
      "js-b76-collapsed-ops-and-backedge-disarm", b76CollapsedOpsAndBackedgeDisarm
      "js-b77-osr-prefilter-and-default-policy", b77OsrPrefilterAndDefaultPolicy
      "js-b82-named-callback-dispatch", b82NamedCallbackDispatch
      "js-b83-named-getter-dispatch", b83NamedGetterDispatch
      "js-b81-tier2-read-ic", b81Tier2ReadIc
      "js-b78-tier2-bitwise-fast", b78BitwiseFastPath
      "js-b81-backedge-continuations", b81BackedgeContinuations
      "js-b79-tier2-branch-fusion-and-mul", b79BranchFusionAndMul
      "js-b80-tier2-smi-guards", b80SmiGuards
      "js-baseline-capture",capturedRest; "js-baseline-eager-functions",eagerFunctions
      "js-tier-wide-operands",wideTier; "js-tier-enter-call",promoted false
      "js-tier-receiver",promotedReceiver
      "js-tier-equality",promotedEquality
      "js-tier-inherited-frozen",inheritedFrozenWrites
      "js-tier-enter-backedge",promoted true; "js-tier-eobject-operands",objectTierOperands
      "js-tier-multi-navigation",multiNavigation; "js-baseline-suspend-finally",suspended
      "js-tier-switch",switchTier; "js-tier-try-finally",tryCatchFinallyTier
      "js-tier-for-of",forOfTier; "js-tier-allowed-globals",allowedGlobalsTier
      "js-tier-global-lexical-invalidation",globalLexicalInvalidation
      "js-tier-prefilter-skip",prefilterSkipsNonTierable
      "js-tier-nonlocal-depth0",nonLocalEnvDepth0Tier
      "js-tier-nonlocal-depth1",nonLocalEnvDepth1PlusTier
      "js-tier-nonlocal-gc-stress",nonLocalEnvGcStress
      "js-tier-nonlocal-const-tdz",nonLocalEnvConstAndTdz
      "js-tier-nonlocal-backedge-osr",nonLocalEnvBackedgeOsr
      "js-tier-pure-child-functions",pureChildFunctionsTier
      "js-tier-localenv",localEnvCallAndOsrTier
      "js-add-slow-gc-poison",jsAddSlowGcPoison
      "js-tier-upward-child-captures",upwardChildCapturesTier
      "js-tier-intrinsics-builtins",intrinsicsAndBuiltinsTier
      "js-tier-arguments-intrinsics",argumentsAndIntrinsicsTier
      "js-tier-async-queue",asyncQueueTier
      "js-tier-async-concurrent-names-gc",asyncConcurrentNamesAndGcTier
      "js-tier-defer-bodies-async",deferredBodiesAsyncTier
      "js-shape-tail-share-gc-poison",shapeTailShareAndGlobalThisGcPoison
      "js-ic-slow-get-cuts-gc-poison",icSlowGetCutsAndPolyGcPoison
      "js-unblocked-tier-entries-gc-poison",unblockedTierEntriesGcPoison
      "js-b4-call-construct-polyic",callConstructPolyIc
      "js-b4-prop-polyic",propPolyIc
      "js-primitive-string-write-guard",primitiveStringWriteGuard
      "js-proxy-gopd-gc-poison",proxyGetOwnPropertyDescriptorGcPoison
      "js-tier-rest-params",restParametersTier
      "js-tier-ic-array-companion-accessor",icArrayCompanionAccessorTier
      "js-symbol-description-method-name-gc-poison",symbolDescriptionAndMethodNameGcPoison
      "js-intl-compact-gc-poison",intlNumberFormatCompactGcPoison
      "js-hl-receiver-dags",receiverDags; "js-ir-dump",shapeDump; "js-hl-with",withChain; "js-hl-ic-seed",icSeed; "js-compiler-thread",compilerThread ]
