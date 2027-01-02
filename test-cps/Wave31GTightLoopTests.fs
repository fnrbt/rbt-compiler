/// Wave 31G — Tight-Loop F# Codegen Tests (`os-bench` deficiencies)
///
/// Verifies:
///   1. Exact Granlund-Montgomery `IDivU W32` / `IRemU W32` magic-multiply strength reduction
///      (0 hardware div/rem left in LowIR, bit-exact native JIT execution across edge values)
///   2. Immutable array-length tracking across mutating effects + shift-range bounds-check elimination
///      (`fsharp_array_alloc_raw` len 256 + `&&& 0xFF`, 2-elem `LetHeapRecord` + `i < 8192` + `i >>> 12`)
///   3. `blendPixel`-shaped single-use pure helper (>128, <=256 HL nodes) inlined by `HighLangOptimize`
module TestCps.Wave31GTightLoopTests

open System
open Js.IR
open Js.IR.Types
open Js.IR.LowIR
open Js.IR.LowIROptimize
open Js.IR.CompileTarget
open Js.Runtime
open Js.Runtime.SemispaceRuntime

let private expect (label: string) (cond: bool) =
    if cond then
        printfn "  PASS: %s" label
        0
    else
        printfn "  FAIL: %s" label
        1

let private fsharpLowBuiltin (name: string) : Primop =
    LowSemanticBuiltin { Domain = SemanticDomains.FSharpSemantics; Name = name }

let private vInt id = VReg.stated id ValueKind.Int
let private vRef id = VReg.stated id ValueKind.Ref
let private vVal id = VReg.stated id ValueKind.Value

let private countLowPrims (pred: Primop -> bool) (expr: Expr) : int =
    let mutable c = 0
    let st = System.Collections.Generic.Stack<Expr>()
    st.Push expr
    while st.Count > 0 do
        match st.Pop() with
        | LetPrim(_, p, _, b) ->
            if pred p then c <- c + 1
            st.Push b
        | LetAtom(_, _, b) | LetLoad(_, _, _, b) | Store(_, _, _, b) | LetPtrAdd(_, _, _, b)
        | LetHeapLoad(_, _, _, _, b) | HeapStore(_, _, _, _, b) | LetAllocPtr(_, b)
        | SetAllocPtr(_, b) | LetStackAlloc(_, _, b) | LetFuncAddr(_, _, b)
        | LetArgCount(_, b) | LetArgsBase(_, b) | LetJsNewArray(_, _, b)
        | LetHeapRecord(_, _, _, b) | LetICGet(_, _, _, _, b) | LetICSet(_, _, _, _, _, _, _, b)
        | Call(_, _, _, b) | CallIndirect(_, _, _, b) | CallDirect(_, _, _, b)
        | JsCall(_, _, _, _, b) | JsCallIndirect(_, _, _, _, b) | Label(_, b)
        | PushCatch(_, b) | PopCatch b -> st.Push b
        | CaseTaggedBool(_, t, f) | CaseRawBool(_, t, f)
        | Loop(_, _, _, t, f) | PushCatchFrame(_, _, t, f) -> st.Push f; st.Push t
        | Switch(_, _, cs, d) ->
            st.Push d
            for _, h in cs do st.Push h
        | MultiLabel bs ->
            for _, _, b in bs do st.Push b
        | LowIR.Return _ | TailCall _ | TailJump _ | LowIR.Goto _ | GotoArgs _
        | Throw _ | ThrowWithUnwind _ -> ()
    c

let private withFreshNative (action: SemispaceRuntime -> Js.Asm.Jit.JitCompiler -> unit) =
    let target = { Arch = Js.Asm.Target.current; Gc = GcPolicy.semispaceCheney; Link = JitAbsolute }
    use runtime = new SemispaceRuntime(65536, false)
    use jit = new Js.Asm.Jit.JitCompiler(2 * 1024 * 1024)
    let savedGc = LowCodeGen.getGcTrampoline ()
    let savedExhausted = LowCodeGen.getHeapExhaustedHandler ()
    CompileTarget.withTarget target (fun () ->
        try
            LowCodeGen.setGcTrampoline runtime.GcTrampolineAddress
            LowCodeGen.setHeapExhaustedHandler runtime.HeapExhaustedAddress
            action runtime jit
        finally
            LowCodeGen.setGcTrampoline savedGc
            LowCodeGen.setHeapExhaustedHandler savedExhausted)

// 1. Magic-multiply IDivU W32 / IRemU W32
let private testMagicDivRemU32 () =
    let mutable failures = 0
    let divisors = [ 255L; 3L; 5L; 10L; 100L; 1000L ]
    let dividends : uint32 list =
        [ 0u; 1u; 254u; 255u; 256u; 65025u; 65152u; 0x7FFFFFFFu; 0xFFFFFFFEu; 0xFFFFFFFFu ]
    let mutable divOpsRemaining = 0
    let mutable mismatches = 0
    let isDiv = function LowOp(IDivU _ | IRemU _) -> true | _ -> false
    let optFuncs = ResizeArray<FunDef>()
    let checks = ResizeArray<string * int64 * int64 * int64>()
    for d in divisors do
        let p0 = vInt 0
        let rQ = vInt 1
        let rR = vInt 2
        let divFun : FunDef =
            { Name = sprintf "divu_%d" d
              Params = [ p0 ]
              Body = LetPrim(rQ, LowOp(IDivU W32), [ Vreg p0; Lit d ], LowIR.Return(Vreg rQ))
              DirectCallAbi = true; ThisParam = false; EnvParam = false }
        let remFun : FunDef =
            { Name = sprintf "remu_%d" d
              Params = [ p0 ]
              Body = LetPrim(rR, LowOp(IRemU W32), [ Vreg p0; Lit d ], LowIR.Return(Vreg rR))
              DirectCallAbi = true; ThisParam = false; EnvParam = false }
        let optPair = LowIROptimize.optimizeProgram { Functions = [ divFun; remFun ]; Main = LowIR.Return(Lit 0L) }
        divOpsRemaining <- divOpsRemaining + (optPair.Functions |> List.sumBy (fun f -> countLowPrims isDiv f.Body))
        optFuncs.AddRange optPair.Functions
        for idx, x in dividends |> List.indexed do
            let qExp = int64 (uint64 (x / uint32 d))
            let rExp = int64 (uint64 (x % uint32 d))
            let xArg = int64 (uint64 x)
            checks.Add(divFun.Name, xArg, qExp, d * 1000L + int64 idx + 1L)
            checks.Add(remFun.Name, xArg, rExp, d * 1000L + int64 idx + 501L)
    let mutable nextId = 100
    let fresh () =
        let v = vInt nextId
        nextId <- nextId + 1
        v
    let mainBody =
        Seq.foldBack
            (fun (fnName, xArg, expVal, errCode) acc ->
                let rGot = fresh ()
                let rEq = fresh ()
                Call(rGot, fnName, [ Lit xArg ],
                    LetPrim(rEq, LowOp(ICmp(W64, Eq)), [ Vreg rGot; Lit expVal ],
                        CaseRawBool(Vreg rEq, acc, LowIR.Return(Lit errCode)))))
            checks
            (LowIR.Return(Lit 0L))
    let combinedProg : Program = { Functions = Seq.toList optFuncs; Main = mainBody }
    withFreshNative (fun runtime jit ->
        let code, sites, labels =
            LowCodeGen.compileProgramToBytesWithSites (Js.Asm.Backend.current ()) BuiltinRegistry.empty combinedProg false
        let baseAddr = jit.WriteCodeWithSites(code, sites)
        let mainOff = Map.find "<main>" labels
        let rc = runtime.RunEntry(baseAddr + nativeint mainOff)
        if rc <> 0L then
            printfn "  FAIL: Wave31G magic div/rem check failed with code=%d" rc
            mismatches <- 1)
    failures <- failures + expect (sprintf "Wave31G IDivU/IRemU W32 magic-multiply (divOpsLeft=%d)" divOpsRemaining) (divOpsRemaining = 0)
    failures <- failures + expect (sprintf "Wave31G IDivU/IRemU W32 bit-exact native execution (mismatches=%d)" mismatches) (mismatches = 0)
    failures

// 2. Immutable array length tracking + shift-range bounds-check elimination
let private testArrayBoundsElimination () =
    let mutable failures = 0
    // Temporarily install F# LowIR CSE rules.
    let savedRules = LowIROptimize.packRules
    LowIROptimize.packRules <- { CseBuiltinRules = Js.FSharpBackend.LowIRPasses.cseBuiltinRules }
    try
    let isCheckedGet = function
        | LowSemanticBuiltin sb when sb.Name = "fsharp_array_get_index_raw" || sb.Name = "fsharp_array_get_index_raw_known_length" -> true
        | _ -> false
    let isUncheckedGet = function
        | LowSemanticBuiltin sb when sb.Name = "fsharp_array_get_index_raw_unchecked" -> true
        | _ -> false

    // Case A: fsharp_array_alloc_raw (Smi-tagged len 256) + mutating fsharp_array_set_raw + (idx &&& 0xFF)
    let p0, vArr, vIgn, vIdx, vElem = vInt 0, vRef 1, vVal 2, vInt 3, vInt 4
    let taggedLen256 = (256L <<< 3) ||| Tag.Smi
    let progA : Program =
        { Functions =
            [ { Name = "crc_lookup"
                Params = [ p0 ]
                DirectCallAbi = true; ThisParam = false; EnvParam = false
                Body =
                    LetPrim(vArr, fsharpLowBuiltin "fsharp_array_alloc_raw", [ Lit taggedLen256 ],
                        LetPrim(vIgn, fsharpLowBuiltin "fsharp_array_set_raw", [ Vreg vArr; Lit 0L; Lit 42L ],
                            LetPrim(vIdx, LowOp(IAnd W64), [ Vreg p0; Lit 0xFFL ],
                                LetPrim(vElem, fsharpLowBuiltin "fsharp_array_get_index_raw", [ Vreg vArr; Vreg vIdx ],
                                    LowIR.Return(Vreg vElem))))) } ]
          Main = LowIR.Return(Lit 0L) }
    let optA = LowIROptimize.optimizeProgram progA
    let bodyA = optA.Functions.Head.Body
    let chkA = countLowPrims isCheckedGet bodyA
    let unchkA = countLowPrims isUncheckedGet bodyA
    failures <- failures + expect (sprintf "Wave31G fsharp_array_alloc_raw(256) + &&& 0xFF BCE across set (checked=%d unchecked=%d)" chkA unchkA)
        (chkA = 0 && unchkA = 1)

    // Case B: 2-elem LetHeapRecord (BytesBlock 4) + bounded loop i in [0, 8191] + (i >>> 12) + mutating store
    let vChunks, vI, vCmp, vCi, vValLoad, vNext = vRef 10, vInt 11, vInt 12, vInt 13, vInt 14, vInt 15
    let vAcc, vAcc2 = vInt 16, vInt 17
    let vPtr = vInt 18
    let arrRec : HeapRecord =
        { Ctor = "fsharp_array_new:gc=0"
          Kind = BuiltinMetadata.BytesBlock 4
          RootMask = Some 0L }
    let progB : Program =
        { Functions =
            [ { Name = "sg_loop"
                Params = [ vPtr ]
                DirectCallAbi = true; ThisParam = false; EnvParam = false
                Body =
                    LetHeapRecord(vChunks, arrRec, [ Lit 10L; Lit 20L ],
                        MultiLabel
                            [ "entry", [], GotoArgs("hdr", [ Lit 0L; Lit 0L ])
                              "hdr", [ vI; vAcc ],
                                LetPrim(vCmp, LowOp(ICmp(W64, Lt)), [ Vreg vI; Lit 8192L ],
                                    CaseRawBool(Vreg vCmp,
                                        Store(W8, Vreg vPtr, Lit 1L,
                                            LetPrim(vCi, LowOp(IShrU W64), [ Vreg vI; Lit 12L ],
                                                LetPrim(vValLoad, fsharpLowBuiltin "fsharp_array_get_index_raw", [ Vreg vChunks; Vreg vCi ],
                                                    LetPrim(vAcc2, LowOp(IAdd W64), [ Vreg vAcc; Vreg vValLoad ],
                                                        LetPrim(vNext, LowOp(IAdd W64), [ Vreg vI; Lit 1L ],
                                                            GotoArgs("hdr", [ Vreg vNext; Vreg vAcc2 ])))))),
                                        LowIR.Return(Vreg vAcc))) ]) } ]
          Main = LowIR.Return(Lit 0L) }
    let optB = LowIROptimize.optimizeProgram progB
    let bodyB = optB.Functions.Head.Body
    let chkB = countLowPrims isCheckedGet bodyB
    let unchkB = countLowPrims isUncheckedGet bodyB
    failures <- failures + expect (sprintf "Wave31G 2-elem array + i<8192 + i>>>12 BCE across store (checked=%d unchecked=%d)" chkB unchkB)
        (chkB = 0 && unchkB = 1)
    finally
        LowIROptimize.packRules <- savedRules
    failures

// 3. Single-use pure leaf helper (>128, <=256 HL nodes) inlined by HighLangOptimize
let private testSingleUseLeafInlining () =
    let mutable failures = 0
    let helperId = Ident.gen "blendPixelLike"
    let dstId = Ident.gen "dst"
    let srcId = Ident.gen "src"
    let sumId = Ident.gen "sum"
    let loopParam = Ident.gen "x"
    let chExpr (shiftBits: int64) =
        let srcCh = HighLang.Op(IAnd W64, [ HighLang.Op(IShrU W64, [ HighLang.Var srcId; HighLang.Lit(HighLang.LInt shiftBits) ]); HighLang.Lit(HighLang.LInt 255L) ])
        let dstCh = HighLang.Op(IAnd W64, [ HighLang.Op(IShrU W64, [ HighLang.Var dstId; HighLang.Lit(HighLang.LInt shiftBits) ]); HighLang.Lit(HighLang.LInt 255L) ])
        let invA = HighLang.Op(ISub W64, [ HighLang.Lit(HighLang.LInt 255L); HighLang.Op(IShrU W64, [ HighLang.Var srcId; HighLang.Lit(HighLang.LInt 24L) ]) ])
        let prod = HighLang.Op(IAdd W64, [ HighLang.Op(IMul W64, [ dstCh; invA ]); HighLang.Lit(HighLang.LInt 127L) ])
        let q = HighLang.Op(IDivU W32, [ prod; HighLang.Lit(HighLang.LInt 255L) ])
        let c = HighLang.Op(IAdd W64, [ srcCh; q ])
        HighLang.IfRawBool(
            HighLang.Op(ICmp(W64, Gt), [ c; HighLang.Lit(HighLang.LInt 255L) ]),
            HighLang.Lit(HighLang.LInt 255L),
            c)
    // ~150+ HL nodes (3 channels + 3 clamps + shifts/masks/divides -> exceeds old 128 budget, fits 256!)
    let helperBody =
        let r = chExpr 16L
        let g = chExpr 8L
        let b = chExpr 0L
        let rg = HighLang.Op(IOr W64, [ HighLang.Op(IShl W64, [ r; HighLang.Lit(HighLang.LInt 16L) ]); HighLang.Op(IShl W64, [ g; HighLang.Lit(HighLang.LInt 8L) ]) ])
        HighLang.Op(IOr W64, [ rg; b ])
    let mainExpr =
        HighLang.LetRec(
            [ (helperId, HighLang.Params.plain [ dstId; srcId ], None, helperBody) ],
            HighLang.Let([ loopParam ], HighLang.Lit(HighLang.LInt 0xFF203040L),
                HighLang.Let([ sumId ],
                    HighLang.PlainClosureCall(HighLang.Var helperId, [ HighLang.Var loopParam; HighLang.Lit(HighLang.LInt 0x80102030L) ]),
                    HighLang.Return [ HighLang.Var sumId ])))
    let opt = HighLangOptimize.optimizeModule { Main = mainExpr }
    let rec hasHelperDef (e: HighLang.Expr) =
        match e with
        | HighLang.LetRec(bs, body) ->
            (bs |> List.exists (fun (n, _, _, _) -> n = helperId)) || hasHelperDef body
        | HighLang.Let(_, v, b) -> hasHelperDef v || hasHelperDef b
        | HighLang.Seq(a, b) -> hasHelperDef a || hasHelperDef b
        | _ -> false
    let stillPresent = hasHelperDef opt.Main
    failures <- failures + expect (sprintf "Wave31G blendPixel-shaped single-use helper inlined (stillPresent=%b)" stillPresent) (not stillPresent)
    failures

let runAll () : int =
    printfn "=== Wave31GTightLoopTests ==="
    let f =
        testMagicDivRemU32 ()
        + testArrayBoundsElimination ()
        + testSingleUseLeafInlining ()
    if f = 0 then printfn "=== Wave31GTightLoopTests: ALL PASSED (0 failures) ==="
    else printfn "=== Wave31GTightLoopTests: FAIL (%d failure(s)) ===" f
    f
