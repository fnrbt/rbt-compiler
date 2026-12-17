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

let cases : (string * (int -> unit)) list =
    [ "js-baseline-capture",capturedRest; "js-baseline-eager-functions",eagerFunctions
      "js-tier-wide-operands",wideTier; "js-tier-enter-call",promoted false
      "js-tier-enter-backedge",promoted true; "js-tier-eobject-operands",objectTierOperands
      "js-tier-multi-navigation",multiNavigation; "js-baseline-suspend-finally",suspended
      "js-hl-receiver-dags",receiverDags; "js-ir-dump",shapeDump; "js-hl-with",withChain; "js-hl-ic-seed",icSeed; "js-compiler-thread",compilerThread ]
