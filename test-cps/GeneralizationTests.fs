module TestCps.GeneralizationTests

open System
open Js.Asm
open Js.Asm.Machine
open Js.Asm.BackendInterface
open Js.Asm.StructuredAsm
open Js.Asm.AotObject
open Js.IR
open Js.IR.Types
open Js.IR.CompileTarget
open Js.IR.LowIR
open Js.IR.HeapCodegen
open Js.Runtime.SemispaceRuntime
open TestRegs

module AsmBackend = Js.Asm.Backend
module PackBackend = Js.IR.Backend

let private smi (n: int64) = (n <<< 3) ||| 1L

let private expect name cond =
    if cond then
        printfn "  PASS: %s" name
        0
    else
        printfn "  FAIL: %s" name
        1

let private saveAndRestoreLowCodeGenHooks (f: unit -> 'T) : 'T =
    let gc = LowCodeGen.getGcTrampoline ()
    let ex = LowCodeGen.getHeapExhaustedHandler ()
    let oldA = LowCodeGen.getOldAllocHandler ()
    try f ()
    finally
        LowCodeGen.setGcTrampoline gc
        LowCodeGen.setHeapExhaustedHandler ex
        LowCodeGen.setOldAllocHandler oldA

// ============================================================================
// 1. Pluggable GcPolicy tests (both X64 and Arm64)
// ============================================================================

let private storeProgramWithHeapRecord () : Program =
    // Store a freshly allocated aggregate into a parameter VReg (unknown age) so
    // CardTable emits a write barrier (KnownYoungHeapRefs elides stores into
    // objects known to be freshly allocated in the same block), while keeping
    // LetHeapRecord so StressCollect still exercises the allocation check path.
    let vObj = r 0
    let v1 = r 1
    let vSum = ri 3
    { Functions =
        [ { Name = "store_into_param"
            Params = [ vObj ]
            ThisParam = false
            EnvParam = false
            DirectCallAbi = true
            Body =
              LetHeapRecord(v1, heapRecord "fsharp_tuple_new", [ Lit (smi 3L); Lit (smi 4L) ],
                  HeapStore(W32, Vreg vObj, 12L, Vreg v1,
                      LetAtom(vSum, Lit (smi 42L), Return (Vreg vSum)))) } ]
      Main = Return (Lit (smi 0L)) }

let private allocBytesProgram () : Program =
    let vPtr = ri 10
    { Functions = []
      Main =
        LetPrim(vPtr, LowBuiltin "AllocBytes", [ Lit 64L ], Return (Vreg vPtr)) }

let private testGcPolicyCrossTarget (arch: Target.Arch) =
    let tag = sprintf "%A" arch
    let mutable failures = 0
    CompileTarget.withTarget { Arch = arch; Gc = GcPolicy.generational; Link = JitAbsolute } (fun () ->
        let genNarrow = Barrier.bytes Reg.R0 Reg.R1 Reg.R1
        let genWide = Barrier.wideBytes Reg.R0 Reg.R1
        let genStmt = Barrier.storeBarrier Reg.R0 Reg.R1 Reg.R1
        failures <- failures + expect (sprintf "GcPolicy %s CardTable barrier non-empty" tag) (genNarrow.Length > 0 && genWide.Length > 0 && genStmt <> Nil)

        GcPolicy.withPolicy GcPolicy.semispaceCheney (fun () ->
            let noNarrow = Barrier.bytes Reg.R0 Reg.R1 Reg.R1
            let noWide = Barrier.wideBytes Reg.R0 Reg.R1
            let noStmt = Barrier.storeBarrier Reg.R0 Reg.R1 Reg.R1
            let noStmtWide = Barrier.storeBarrierWide Reg.R0 Reg.R1
            failures <- failures + expect (sprintf "GcPolicy %s NoBarrier barrier empty/Nil" tag)
                (noNarrow.Length = 0 && noWide.Length = 0 && noStmt = Nil && noStmtWide = Nil))

        // Verify perTarget barrier leaf cache is not poisoned when compiling under NoBarrier first.
        saveAndRestoreLowCodeGenHooks (fun () ->
            LowCodeGen.setGcTrampoline 0x11223344L
            LowCodeGen.setHeapExhaustedHandler 0x22334455L
            LowCodeGen.setOldAllocHandler 0x33445566L
            let prog = storeProgramWithHeapRecord ()
            let codeNoBarrier, _, _ =
                GcPolicy.withPolicy GcPolicy.semispaceCheney (fun () ->
                    LowCodeGen.compileProgramToBytesWithSites (AsmBackend.current ()) BuiltinRegistry.empty prog true)
            let codeCardTable, _, _ =
                GcPolicy.withPolicy GcPolicy.generational (fun () ->
                    LowCodeGen.compileProgramToBytesWithSites (AsmBackend.current ()) BuiltinRegistry.empty prog true)
            failures <- failures + expect (sprintf "GcPolicy %s NoBarrier shrinks HeapStore program vs CardTable (no cache poisoning)" tag)
                (codeNoBarrier.Length < codeCardTable.Length)

            // SemispaceOnly omits oldAllocAddr call sites in AllocBytes.
            let abProg = allocBytesProgram ()
            let _, sitesOldGen, _ =
                GcPolicy.withPolicy GcPolicy.generational (fun () ->
                    LowCodeGen.compileProgramToBytesWithSites (AsmBackend.current ()) BuiltinRegistry.empty abProg true)
            let _, sitesSemiOnly, _ =
                GcPolicy.withPolicy GcPolicy.semispaceCheney (fun () ->
                    LowCodeGen.compileProgramToBytesWithSites (AsmBackend.current ()) BuiltinRegistry.empty abProg true)
            let hasOldAllocSite sites = sites |> List.exists (fun (s: Masm.ExternalSite) -> s.Target = 0x33445566L)
            failures <- failures + expect (sprintf "GcPolicy %s OldGenOverflow references oldAllocAddr, SemispaceOnly omits it" tag)
                (hasOldAllocSite sitesOldGen && not (hasOldAllocSite sitesSemiOnly))

            // StressCollect & ZeroDeadRefSlots alter emitted code deterministically.
            let stressPolicy = { GcPolicy.semispaceCheney with StressCollect = true }
            let codeStress, _, _ =
                GcPolicy.withPolicy stressPolicy (fun () ->
                    LowCodeGen.compileProgramToBytesWithSites (AsmBackend.current ()) BuiltinRegistry.empty prog true)
            let codeNoZero, _, _ =
                GcPolicy.withPolicy { GcPolicy.semispaceCheney with ZeroDeadRefSlots = false } (fun () ->
                    LowCodeGen.compileProgramToBytesWithSites (AsmBackend.current ()) BuiltinRegistry.empty prog true)
            failures <- failures + expect (sprintf "GcPolicy %s StressCollect emits distinct check code" tag)
                (codeStress <> codeNoBarrier)
            failures <- failures + expect (sprintf "GcPolicy %s ZeroDeadRefSlots emits valid bytes" tag)
                (codeNoZero.Length > 0)))
    failures

// ============================================================================
// 2. SymbolName & IrVerify tests
// ============================================================================

let private testSymbolNameAndIrVerify () =
    let mutable failures = 0
    let s1 = SymbolName.deterministicSymbol "fn" "MyModule.Generic`1<System.Int32>"
    let s2 = SymbolName.deterministicSymbol "fn" "MyModule.Generic`1<System.Int32>"
    let s3 = SymbolName.deterministicSymbol "fn" "MyModule.Generic`1<System.String>"
    let isValidIdentChar c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c = '_'
    failures <- failures + expect "SymbolName deterministic and valid C ident"
        (s1 = s2 && s1 <> s3 && (s1 |> Seq.forall isValidIdentChar))

    let noSafepointReg =
        BuiltinRegistry.fromInfoMap (Map.ofList [
            "pure_hw", { Address = 0x1000L; Effect = NoSafepoint }
            "alloc_rt", { Address = 0x2000L; Effect = MaySafepoint }
        ])
    let cleanProg : Program =
        { Functions =
            [ { Name = "isr_clean"
                Params = [ ri 0 ]
                ThisParam = false
                EnvParam = false
                DirectCallAbi = true
                Body = Call(ri 1, "pure_helper", [ Vreg (ri 0) ], Return (Vreg (ri 1))) }
              { Name = "pure_helper"
                Params = [ ri 0 ]
                ThisParam = false
                EnvParam = false
                DirectCallAbi = true
                Body =
                  LetPrim(ri 1, LowBuiltin "pure_hw", [ Vreg (ri 0) ],
                      LetPrim(ri 2, LowOp (IAdd Types.W64), [ Vreg (ri 1); Lit 1L ], Return (Vreg (ri 2)))) } ]
          Main = Return (Lit 0L) }
    let pass = IrVerify.noAllocationPass "no-alloc" noSafepointReg (fun n -> n.StartsWith "isr_") false
    failures <- failures + expect "IrVerify.noAllocationPass accepts clean transitive graph"
        (IrVerify.verifyProgram [ pass ] cleanProg |> List.isEmpty)

    let transitiveBadProg : Program =
        { Functions =
            [ { Name = "isr_bad"
                Params = []
                ThisParam = false
                EnvParam = false
                DirectCallAbi = true
                Body = Call(ri 1, "mid_fn", [], Return (Vreg (ri 1))) }
              { Name = "mid_fn"
                Params = []
                ThisParam = false
                EnvParam = false
                DirectCallAbi = true
                Body = Call(ri 2, "leaf_alloc", [], Return (Vreg (ri 2))) }
              { Name = "leaf_alloc"
                Params = []
                ThisParam = false
                EnvParam = false
                DirectCallAbi = true
                Body = LetHeapRecord(r 3, heapRecord "fsharp_tuple_new", [ Lit (smi 1L) ], Return (Vreg (r 3))) } ]
          Main = Return (Lit 0L) }
    let badDiags = IrVerify.verifyProgram [ pass ] transitiveBadProg
    failures <- failures + expect "IrVerify.noAllocationPass flags transitive allocation with exact chain"
        (match badDiags with
         | [ d ] -> d.Function = "isr_bad" && d.CallChain = [ "isr_bad"; "mid_fn"; "leaf_alloc" ]
         | _ -> false)

    let indirectProg : Program =
        { Functions =
            [ { Name = "isr_ind"
                Params = [ ri 0 ]
                ThisParam = false
                EnvParam = false
                DirectCallAbi = true
                Body = CallIndirect(ri 1, Vreg (ri 0), [], Return (Vreg (ri 1))) } ]
          Main = Return (Lit 0L) }
    let passAllowInd = IrVerify.noAllocationPass "no-alloc-ind" noSafepointReg (fun n -> n.StartsWith "isr_") true
    failures <- failures + expect "IrVerify.noAllocationPass enforces allowIndirectCalls flag"
        (not (IrVerify.verifyProgram [ pass ] indirectProg |> List.isEmpty)
         && (IrVerify.verifyProgram [ passAllowInd ] indirectProg |> List.isEmpty))

    // Custom pass registered through LanguagePack runs via verifyInstalled.
    let customPack =
        { PackBackend.generic with
            Name = "test-verify-pack"
            LowIrVerifyPasses =
                [ { Name = "no-main-throw"
                    Verify = fun p ->
                        if p.Functions |> List.exists (fun f -> f.Name = "forbidden_fn") then
                            [ { Pass = "no-main-throw"; Function = "forbidden_fn"; Message = "forbidden"; CallChain = [ "forbidden_fn" ] } ]
                        else [] } ] }
    PackBackend.install customPack
    let badResult = IrVerify.verifyInstalled { Functions = [ { Name = "forbidden_fn"; Params = []; ThisParam = false; EnvParam = false; DirectCallAbi = true; Body = Return (Lit 0L) } ]; Main = Return (Lit 0L) }
    let okResult = IrVerify.verifyInstalled cleanProg
    failures <- failures + expect "Backend.LanguagePack.LowIrVerifyPasses executes via IrVerify.verifyInstalled"
        ((match badResult with Error [ _ ] -> true | _ -> false) && okResult = Ok ())
    failures

// ============================================================================
// 3. Relocatable AOT emission, GC stack-map codec, and static linking
// ============================================================================

let private testAotEmissionAndLinking (arch: Target.Arch) =
    let tag = sprintf "%A" arch
    let mutable failures = 0
    let aotTarget =
        { Arch = arch
          Gc = { GcPolicy.semispaceCheney with SafepointMode = StaticStackMapTable }
          Link = AotSymbolic }
    CompileTarget.withTarget aotTarget (fun () ->
        let backend = AsmBackend.current ()
        // StructuredAsm symbolic emission + SafepointMark offsets
        let sTree =
            seqList [
                Instr(Masm.enterFrame ())
                CallExternalSym "ext_foo"
                SafepointMark 101
                LeaExternalSym(Reg.R1, "rodata_tbl")
                MovSymAddr(Reg.R2, "abs_hook")
                Instr(Masm.leaveFrame ())
                Ret
            ]
        let cfg = lowerToCfg "sym_test" Map.empty sTree
        let code, _, relocs, _, spOffs = StructuredAsm.emitWithRelocations backend cfg
        let hasKinds =
            relocs |> List.exists (fun r -> r.Kind = CallRel && r.Symbol = "ext_foo")
            && relocs |> List.exists (fun r -> r.Kind = LeaRel && r.Symbol = "rodata_tbl")
            && relocs |> List.exists (fun r -> r.Kind = Abs64 && r.Symbol = "abs_hook")
        failures <- failures + expect (sprintf "AOT %s StructuredAsm symbolic relocs + SafepointMark" tag)
            (code.Length > 0 && hasKinds && Map.containsKey 101 spOffs && spOffs.[101] > 0)

        // The helper has an empty forwarding entry. Threading across that
        // entry would place its private body (and PC 2) inside the caller.
        let block (instructions: CInstr list) term =
            { Insns = ResizeArray<CInstr>(instructions); BlockRefs = []; Term = Some term }
        let split =
            { Entry = 0; PlacementRoots = Set.ofList [0; 3]; LabelMap = readOnlyDict [ "helper", 3 ]
              Blocks =
                [| block [] (CJcc(Cond.CZero Reg.R0, 1, 2))
                   block [ CRaw(Masm.nops 4) ] (CJmp 3)
                   block [ CCallExternalSym "gc"; CSafepointMark 1 ] CRet
                   block [] (CJmp 4)
                   block [ CCallExternalSym "gc"; CSafepointMark 2 ] CRet |] }
        let _, _, _, entries, points = emitWithRelocations backend split
        failures <- failures + expect (sprintf "AOT %s tail jump never threads through another frame" tag)
            (points.[1] < entries.["helper"] && entries.["helper"] < points.[2])

        // LowCodeGen.compileProgramToAotModule with DCE + StaticStackMapTable
        let vRoot = r 1
        let vRes = ri 2
        let aotProg : Program =
            { Functions =
                [ { Name = "live_fn"
                    Params = [ r 0 ]
                    ThisParam = false
                    EnvParam = false
                    DirectCallAbi = true
                    Body =
                      LetPrim(ri 1, LowBuiltin "ext_helper", [ Vreg (r 0) ], Return (Vreg (ri 1))) }
                  { Name = "dead_fn"
                    Params = []
                    ThisParam = false
                    EnvParam = false
                    DirectCallAbi = true
                    Body = Return (Lit 999L) } ]
              Main =
                LetHeapRecord(vRoot, heapRecord "fsharp_tuple_new", [ Lit (smi 7L); Lit (smi 8L) ],
                    Call(vRes, "live_fn", [ Vreg vRoot ], Return (Vreg vRes))) }
        let aotOpts : LowCodeGen.AotCompileOptions =
            { Target = aotTarget
              ExportedSymbols = Set.ofList [ "<main>" ]
              ExternalBuiltinSymbols = Map.ofList [ "ext_helper", "rt_ext_helper" ]
              GcTrampolineSymbol = Some "rt_gc_collect"
              HeapExhaustedSymbol = Some "rt_heap_exhausted"
              OldAllocSymbol = None
              DropUnreachableFunctions = true
              NoAllocSysVExports = [] }
        let aotMod = LowCodeGen.compileProgramToAotModule BuiltinRegistry.empty aotProg true aotOpts
        let symNames = aotMod.Symbols |> Array.map (fun s -> s.Name) |> Set.ofArray
        let relocSyms = aotMod.Relocations |> Array.map (fun r -> r.Symbol) |> Set.ofArray
        failures <- failures + expect (sprintf "AOT %s DCE keeps live_fn and drops dead_fn" tag)
            (symNames.Contains "<main>" && symNames.Contains "live_fn" && not (symNames.Contains "dead_fn"))
        failures <- failures + expect (sprintf "AOT %s symbolic GC and external builtin relocations emitted" tag)
            (relocSyms.Contains "rt_gc_collect" && relocSyms.Contains "rt_ext_helper")

        let serialized = serializeGcTable aotMod.GcTable
        let roundTripped = deserializeGcTable serialized
        let allSps = aotMod.GcTable |> Array.collect (fun g -> g.Safepoints)
        // The wrapper calls a symbolic builtin without a JIT address. Its
        // caller must still have a return-PC map in addition to the allocation.
        let entry = aotMod.GcTable |> Array.find (fun f -> f.Name = "<main>")
        failures <- failures + expect (sprintf "AOT %s symbolic call propagates GC effects to caller" tag)
            (entry.Safepoints.Length >= 2 &&
             entry.Safepoints |> Array.forall (fun sp ->
                 sp.CodeOffset >= entry.CodeOffset && sp.CodeOffset < entry.CodeOffset + entry.CodeSize))
        let lookupOk =
            allSps.Length >= 2
            && (allSps |> Array.forall (fun sp ->
                match findSafepoint roundTripped sp.CodeOffset with
                | Some found -> found.CodeOffset = sp.CodeOffset && found.FrameSize = sp.FrameSize && found.BitmapWords = sp.BitmapWords
                | None -> false))
        failures <- failures + expect (sprintf "AOT %s static GC table serialize/deserialize + PC lookup" tag)
            (roundTripped.Length = aotMod.GcTable.Length && lookupOk)

        // DFS reaches a tail jump to the shared throw helper before the
        // sibling containing the call. The sibling still owns main's frame.
        let unwindProg =
            { aotProg with
                Main =
                    LetHeapRecord(vRoot, heapRecord "fsharp_tuple_new", [ Lit (smi 7L); Lit (smi 8L) ],
                        Call(vRes, "live_fn", [ Vreg vRoot ],
                            CaseRawBool(Vreg vRes, ThrowWithUnwind(Lit 0L, Vreg vRoot),
                                Call(ri 3, "live_fn", [ Vreg vRoot ], Return (Vreg vRoot))))) }
        let unwind = LowCodeGen.compileProgramToAotModule BuiltinRegistry.empty unwindProg true aotOpts
        let maps = unwind.GcTable |> serializeGcTable |> deserializeGcTable
        let main = maps |> Array.find (fun f -> f.Name = "<main>")
        let helper = unwind.Symbols |> Array.find (fun s -> s.Name = "__cps_throw_with_unwind")
        failures <- failures + expect (sprintf "AOT %s unwind keeps sibling maps in main" tag)
            (main.CodeOffset + main.CodeSize <= helper.Offset && helper.Size > 0 &&
             main.Safepoints.Length >= 3 && Array.exists (fun p -> p.BitmapWords.Length > 0) main.Safepoints &&
             maps |> Array.forall (fun f ->
                 f.Safepoints |> Array.forall (fun p -> findSafepoint maps p.CodeOffset = Some p)))

        let point pc words =
            { CodeOffset = pc; FrameSize = 544; BaseOffset = -8; SlotCount = 65
              BitmapWords = words; ArgsArea = false }
        let first = point 4 [| 1UL; 1UL |]
        let second = point 8 [| 3UL; 1UL |]
        let repeated = { point 12 [| 1UL; 1UL |] with ArgsArea = true }
        let owner =
            { Name = "owner"; CodeOffset = 0; CodeSize = 16; FrameSize = 544
              Safepoints = [| first; second; repeated |] }
        let packed = serializeGcTable [| owner |]
        failures <- failures + expect (sprintf "AOT %s exact multiword bitmap slices shared, PC flags preserved" tag)
            (BitConverter.ToInt32(packed, 20) = 4 && deserializeGcTable packed = [| owner |])
        let rejects entries =
            try serializeGcTable entries |> ignore; false
            with Failure _ -> true
        failures <- failures + expect (sprintf "AOT %s reject ambiguous return PCs and invalid function extents" tag)
            (rejects [| { owner with CodeSize = 12 } |] &&
             rejects [| { owner with Safepoints = [| first; first |] } |] &&
             rejects [| owner; { owner with Name = "overlap"; CodeOffset = 15; Safepoints = [||] } |] &&
             rejects [| { owner with CodeOffset = Int32.MaxValue; Safepoints = [||] } |])

        // Multi-module linkStatic with DCE and cross-module CallRel patching.
        let modACode, _, modARelocs, _, _ =
            emitWithRelocations backend (lowerToCfg "entry_main" Map.empty (seqList [ Instr(Masm.enterFrame ()); CallExternalSym "mod_b_helper"; CallExternalSym "external_import"; Instr(Masm.leaveFrame ()); Ret ]))
        let modADead, _, _, _, _ =
            emitWithRelocations backend (lowerToCfg "unused_a" Map.empty (seqList [ Ret ]))
        let align = max 1 (Masm.current ()).InstrAlign
        let deadAOff = ((modACode.Length + align - 1) / align) * align
        let modAText = Array.append (Array.append modACode (Masm.nops (deadAOff - modACode.Length))) modADead
        let modA : AotModule =
            { Arch = arch
              Text = modAText
              Rodata = [||]
              Data = [||]
              Symbols =
                [| { Name = "entry_main"; Section = ".text"; Offset = 0; Size = modACode.Length; IsExported = true; IsNoAllocSysV = false; IsNoAllocSysVHelper = false; Align = 0 }
                   { Name = "unused_a"; Section = ".text"; Offset = deadAOff; Size = modADead.Length; IsExported = false; IsNoAllocSysV = false; IsNoAllocSysVHelper = false; Align = 0 } |]
              Relocations = Array.ofList modARelocs
              DataRelocations = [||]
              GcTable = [||]
              IsPurePic = false
              PicRoOffset = 0
              PicGotOffset = 0
              GotEntries = [||] }
        let modBCode, _, _, _, _ =
            emitWithRelocations backend (lowerToCfg "mod_b_helper" Map.empty (seqList [ Instr(Masm.movImm Machine.W64 Reg.R0 42L); Ret ]))
        let modB : AotModule =
            { Arch = arch
              Text = modBCode
              Rodata = [||]
              Data = [||]
              Symbols = [| { Name = "mod_b_helper"; Section = ".text"; Offset = 0; Size = modBCode.Length; IsExported = false; IsNoAllocSysV = false; IsNoAllocSysVHelper = false; Align = 0 } |]
              Relocations = [||]
              DataRelocations = [||]
              GcTable = [||]
              IsPurePic = false
              PicRoOffset = 0
              PicGotOffset = 0
              GotEntries = [||] }
        let linked = linkStatic [ modA; modB ] [ "entry_main" ]
        let linkedSyms = linked.Symbols |> Array.map (fun s -> s.Name) |> Set.ofArray
        let linkedRelocSyms = linked.Relocations |> Array.map (fun r -> r.Symbol) |> Array.toList
        failures <- failures + expect (sprintf "AOT %s linkStatic prunes unused_a, resolves mod_b_helper, keeps external_import" tag)
            (linkedSyms = Set.ofList [ "entry_main"; "mod_b_helper" ] && linkedRelocSyms = [ "external_import" ])

        // .data with absolute DataRelocations: a two-slot function table keeps the
        // functions it names; an unreferenced data symbol is dropped; slots rebase.
        let modD : AotModule =
            { emptyModule arch with
                Data = Array.zeroCreate 24
                Symbols =
                  [| { Name = "dead_global"; Section = ".data"; Offset = 0; Size = 8; IsExported = false; IsNoAllocSysV = false; IsNoAllocSysVHelper = false; Align = 0 }
                     { Name = "__rbt_functable"; Section = ".data"; Offset = 8; Size = 16; IsExported = true; IsNoAllocSysV = false; IsNoAllocSysVHelper = false; Align = 0 } |]
                DataRelocations =
                  [| { Section = ".data"; Offset = 8; Symbol = "unused_a"; Addend = 0L }
                     { Section = ".data"; Offset = 16; Symbol = "mod_b_helper"; Addend = 0L } |] }
        let linkedD = linkStatic [ modA; modB; modD ] [ "entry_main"; "__rbt_functable" ]
        let linkedDSyms = linkedD.Symbols |> Array.map (fun s -> s.Name) |> Set.ofArray
        let tableSym = linkedD.Symbols |> Array.tryFind (fun s -> s.Name = "__rbt_functable")
        let slots = linkedD.DataRelocations |> Array.map (fun r -> r.Offset, r.Symbol) |> Array.sort
        failures <- failures + expect (sprintf "AOT %s linkStatic keeps .data table + its targets, drops dead_global, rebases slots" tag)
            (linkedDSyms = Set.ofList [ "entry_main"; "mod_b_helper"; "unused_a"; "__rbt_functable" ]
             && linkedD.Data.Length = 16
             && (match tableSym with Some t -> t.Offset = 0 && t.Section = ".data" | None -> false)
             && slots = [| (0, "unused_a"); (8, "mod_b_helper") |])

        // RBTAOTM1 module file: write -> read -> write is byte-identical and keeps
        // every field (sections, symbols, text + data relocations, GC table).
        let fileMod = { aotMod with Rodata = [| 1uy; 2uy; 3uy |]; Data = linkedD.Data; DataRelocations = linkedD.DataRelocations }
        let bytes1 = writeModule fileMod
        let back = readModule bytes1
        let bytes2 = writeModule back
        failures <- failures + expect (sprintf "AOT %s RBTAOTM1 writeModule/readModule round trip" tag)
            (bytes1 = bytes2
             && back.Arch = fileMod.Arch && back.Text = fileMod.Text && back.Rodata = fileMod.Rodata
             && back.Data = fileMod.Data && back.Symbols = fileMod.Symbols
             && back.Relocations = fileMod.Relocations && back.DataRelocations = fileMod.DataRelocations
             && back.GcTable.Length = fileMod.GcTable.Length
             && (Array.forall2 (fun (a: FuncGcTableEntry) (b: FuncGcTableEntry) ->
                    a.Name = b.Name && a.CodeOffset = b.CodeOffset && a.Safepoints.Length = b.Safepoints.Length)
                    (fileMod.GcTable |> Array.sortBy (fun g -> g.CodeOffset)) back.GcTable)))
    failures

// ============================================================================
// 4. End-to-end execution on standalone SemispaceRuntime (no JS, no barriers)
// ============================================================================

let private buildCheneyMutationLoopProgram (iterations: int64) (mutateAt: int64) : Program =
    // Allocates `iterations` pairs (16 bytes each) inside a small semispace:
    // - Keeps `survivor = tuple(smi 100, smi 0)` alive across all GCs.
    // - At iteration `mutateAt`, stores a freshly allocated pair `(smi 2499, smi 0)` into
    //   `survivor`'s slot 1 via `HeapStore(W32, ...)` with zero write barriers!
    // - Continues allocating pairs afterwards so BOTH `survivor` and the mutated child get
    //   evacuated across collections after the mutation.
    // - At the end reads `survivor.slot0` (100) + `survivor.slot1.slot0` (2499) = 2599.
    let vSurvivor = r 1
    let vIter = r 2
    let vCond = ri 3
    let vFresh = r 4
    let vIsMut = ri 5
    let vNextIter = r 6
    let vF0 = ri 7
    let vChild = r 8
    let vChildF0 = ri 9
    let vU0 = ri 10
    let vU1 = ri 11
    let vSum = ri 12

    let afterLoop =
        LetHeapLoad(vF0, W32, Vreg vSurvivor, 8L,
            LetHeapLoad(vChild, W32, Vreg vSurvivor, 12L,
                LetHeapLoad(vChildF0, W32, Vreg vChild, 8L,
                    LetPrim(vU0, LowOp (IShr Types.W64), [ Vreg vF0; Lit 3L ],
                        LetPrim(vU1, LowOp (IShr Types.W64), [ Vreg vChildF0; Lit 3L ],
                            LetPrim(vSum, LowOp (IAdd Types.W64), [ Vreg vU0; Vreg vU1 ],
                                Return (Vreg vSum)))))))

    { Functions = []
      Main =
        LetHeapRecord(vSurvivor, heapRecord "fsharp_tuple_new", [ Lit (smi 100L); Lit (smi 0L) ],
            MultiLabel [
                "entry", [], GotoArgs("loop_hdr", [ Lit (smi 0L) ])
                "loop_hdr", [ vIter ],
                    LetPrim(vCond, LowOp (ICmp(Types.W64, CmpOp.Eq)), [ Vreg vIter; Lit (smi iterations) ],
                        CaseRawBool(Vreg vCond,
                            afterLoop,
                            LetHeapRecord(vFresh, heapRecord "fsharp_tuple_new", [ Vreg vIter; Lit (smi 0L) ],
                                LetPrim(vIsMut, LowOp (ICmp(Types.W64, CmpOp.Eq)), [ Vreg vIter; Lit (smi mutateAt) ],
                                    CaseRawBool(Vreg vIsMut,
                                        HeapStore(W32, Vreg vSurvivor, 12L, Vreg vFresh,
                                            LetPrim(vNextIter, LowOp (IAdd Types.W64), [ Vreg vIter; Lit 8L ],
                                                GotoArgs("loop_hdr", [ Vreg vNextIter ]))),
                                        LetPrim(vNextIter, LowOp (IAdd Types.W64), [ Vreg vIter; Lit 8L ],
                                            GotoArgs("loop_hdr", [ Vreg vNextIter ])))))))
            ]) }

let private testSemispaceRuntimeLive () =
    let mutable failures = 0
    // 2500 * 16 bytes = 40,000 bytes allocated in a 4,096-byte semispace (with poisonOldSpace=true).
    // Mutation occurs at i = 1500 (~1000 more allocations / ~4 collections AFTER mutation).
    let prog = buildCheneyMutationLoopProgram 2500L 1500L
    let res, collections, _liveBytes = compileAndRun 4096 true (Some GcPolicy.semispaceCheney) BuiltinRegistry.empty prog
    failures <- failures + expect "SemispaceRuntime pure Cheney (no barriers, poisoned old space, >=8 GCs, exact mutated graph)"
        (res = 1600L && collections >= 8)

    // StressCollect = true collects on every single allocation check.
    let stressProg = buildCheneyMutationLoopProgram 40L 25L
    let stressPolicy = { GcPolicy.semispaceCheney with StressCollect = true }
    let sRes, sCollections, _ = compileAndRun 4096 true (Some stressPolicy) BuiltinRegistry.empty stressProg
    failures <- failures + expect "SemispaceRuntime StressCollect collects on every allocation"
        (sRes = 125L && sCollections >= 40)
    failures

let runAll () : int =
    printfn "Running generalization tests..."
    let mutable failures = 0
    failures <- failures + testGcPolicyCrossTarget Target.X64
    failures <- failures + testGcPolicyCrossTarget Target.Arm64
    failures <- failures + testSymbolNameAndIrVerify ()
    failures <- failures + testAotEmissionAndLinking Target.X64
    failures <- failures + testAotEmissionAndLinking Target.Arm64
    failures <- failures + testSemispaceRuntimeLive ()
    printfn "Generalization tests: %s (%d failures)" (if failures = 0 then "ALL PASSED" else "FAILED") failures
    failures
