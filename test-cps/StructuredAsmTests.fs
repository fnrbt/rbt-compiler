module TestCps.StructuredAsmTests

open System
open System.Collections.Generic
open Js.Asm.Encoding
open Js.Asm.Backend
open Js.Asm.BackendInterface
open Js.Asm.StructuredAsm

let private backend = X64Backend() :> IBackend

let private block (insns: CInstr list) (refs: int list) term =
    { Insns = ResizeArray<CInstr>(insns)
      BlockRefs = List.rev refs
      Term = Some term }

let private emit blocks (labels: Dictionary<string, int>) roots =
    emitWithAddrPatches backend
        { Blocks = blocks
          Entry = 0
          LabelMap = labels :> IReadOnlyDictionary<string, int>
          PlacementRoots = roots }

let private expect name condition =
    if condition then
        printfn "  PASS: %s" name
        0
    else
        printfn "  FAIL: %s" name
        1

let private testPlacementAndLabels () =
    let labels = Dictionary<string, int>()
    labels.Add("entry", 0)
    labels.Add("reachable", 1)
    labels.Add("alias", 1)
    labels.Add("root", 2)
    labels.Add("diagnostic", 3)
    let blocks =
        [| block [CRaw [| 0x90uy |]] [] (CJmp 1)
           block [CRaw [| 0x91uy |]] [] CRet
           block [CRaw [| 0x92uy |]] [] CRet
           block [CRaw [| 0x93uy |]] [] CRet |]
    let code, patches, offsets = emit blocks labels (Set.singleton 2)
    let correct =
        code = [| 0x90uy; 0x91uy; 0xC3uy; 0x92uy; 0xC3uy |]
        && List.isEmpty patches
        && offsets = Map.ofList ["entry", 0; "reachable", 1; "alias", 1; "root", 3; "diagnostic", -1]
        && labels.["reachable"] = 1 && labels.["root"] = 2 && labels.["diagnostic"] = 3
    labels.["reachable"] <- 3
    expect "placement roots, diagnostic labels, aliases and independent offsets" (correct && offsets.["reachable"] = 1)

let private testRelocations () =
    let labels = Dictionary<string, int>()
    labels.Add("entry", 0)
    labels.Add("target", 1)
    let callTarget = 0x123456789ABCDEFL
    let movTarget = 0x23456789ABCDEFL
    let blocks =
        [| block [CCallLabel 1; CLeaLabel(Reg.R9, 1); CCallAddr callTarget; CMovAddrSlot(Reg.R10, movTarget)] [1] CRet
           block [CRaw [| 0x90uy |]] [] CRet |]
    let code, patches, offsets = emit blocks labels Set.empty
    // rel32 and RIP-relative LEA displacements are relative to the end of their immediate.
    let callEnd = 5
    let leaEnd = 12
    let callDisp = BitConverter.ToInt32(code, 1)
    let leaDisp = BitConverter.ToInt32(code, 8)
    let callSlot = Array.concat [X64.movImm64 Reg.RAX (uint64 callTarget); X64.callReg Reg.RAX]
    let movSlot = X64.movImm64 Reg.R10 (uint64 movTarget)
    let expected =
        Array.concat [ [| 0xE8uy |]; BitConverter.GetBytes(offsets.["target"] - callEnd)
                       [| 0x4Cuy; 0x8Duy; 0x0Duy |]; BitConverter.GetBytes(offsets.["target"] - leaEnd)
                       callSlot; movSlot; [| 0xC3uy; 0x90uy; 0xC3uy |] ]
    let patchCorrect =
        match patches with
        | [callPatch; movPatch] ->
            callPatch.Offset = leaEnd && callPatch.Target = callTarget && callPatch.Kind = CallRaxSlot
            && movPatch.Offset = leaEnd + callSlot.Length && movPatch.Target = movTarget
            && movPatch.Kind = MovRegSlot Reg.R10
        | _ -> false
    expect "internal call and LEA displacements and external address patches"
        (code = expected && offsets.["entry"] = 0 && offsets.["target"] = code.Length - 2
         && callEnd + callDisp = offsets.["target"] && leaEnd + leaDisp = offsets.["target"] && patchCorrect)

let private testManyAliases () =
    let labels = Dictionary<string, int>()
    for i in 0 .. 29999 do
        labels.Add(sprintf "label-%05d" i, i % 3)
    let blocks =
        [| block [CRaw [| 0x90uy |]] [] (CJmp 1)
           block [CRaw [| 0x91uy |]] [] CRet
           block [CRaw [| 0x92uy |]] [] CRet |]
    let code, patches, offsets = emit blocks labels Set.empty
    let mutable correct = code = [| 0x90uy; 0x91uy; 0xC3uy |] && List.isEmpty patches && offsets.Count = labels.Count
    for i in 0 .. 29999 do
        let name = sprintf "label-%05d" i
        let index = i % 3
        let expectedOffset = if index = 2 then -1 else index
        if labels.[name] <> index || offsets.[name] <> expectedOffset then correct <- false
    expect "many aliases retain block indices and independent byte offsets" correct

let private shortDestination (code: byte[]) pos =
    let displacement = int code.[pos + 1]
    pos + 2 + (if displacement >= 128 then displacement - 256 else displacement)

let private nearDestination (code: byte[]) pos opcodeSize =
    pos + opcodeSize + 4 + BitConverter.ToInt32(code, pos + opcodeSize)

let private testForwardBranchesAndBackwardJumps () =
    let run padding expectedLength trueOffset falseJumpPos backwardPos endOffset near =
        let labels = Dictionary<string, int>()
        labels.Add("entry", 0)
        labels.Add("false", 1)
        labels.Add("true", 2)
        labels.Add("end", 3)
        // The reference places the true block between the false block and its jump target.
        let blocks =
            [| block [] [] (CJcc(CZero Reg.RAX, 2, 1))
               block [CRaw (Array.create padding 0x90uy)] [2] (CJmp 3)
               block [CRaw [| 0x91uy |]] [] (CJmp 0)
               { (block [] [] CRet) with Term = None } |]
        let code, patches, offsets = emit blocks labels Set.empty
        let condEnd = if near then 9 else 5
        code.Length = expectedLength && List.isEmpty patches
        && offsets = Map.ofList ["entry", 0; "false", condEnd; "true", trueOffset; "end", endOffset]
        && code.[0..2] = [| 0x48uy; 0x85uy; 0xC0uy |]
        && (if near then
                code.[3] = 0x0Fuy && code.[4] = 0x84uy && nearDestination code 3 2 = trueOffset
            else
                code.[3] = 0x74uy && shortDestination code 3 = trueOffset)
        && code.[condEnd..falseJumpPos - 1] = Array.create padding 0x90uy
        && code.[falseJumpPos] = 0xEBuy && shortDestination code falseJumpPos = endOffset
        && code.[trueOffset] = 0x91uy
        && (if near then
                code.[backwardPos] = 0xE9uy && nearDestination code backwardPos 1 = 0
            else
                code.[backwardPos] = 0xEBuy && shortDestination code backwardPos = 0)
        && code.[endOffset] = 0xC3uy
    // A 110-byte body fits rel8 in both directions; 130 requires rel32.
    expect "forward conditional and backward unconditional short/near branches"
        (run 110 121 117 115 118 120 false
         && run 130 148 141 139 142 147 true)

let private testBackwardConditionalBranches () =
    let run padding expectedLength branchPos endOffset near =
        let labels = Dictionary<string, int>()
        labels.Add("entry", 0)
        labels.Add("loop", 1)
        labels.Add("exit", 2)
        let blocks =
            [| block [CRaw [| 0x91uy |]] [] (CJmp 1)
               block [CRaw (Array.create padding 0x90uy)] [] (CJcc(CNotZero Reg.RAX, 0, 2))
               block [] [] CRet |]
        let code, patches, offsets = emit blocks labels Set.empty
        code.Length = expectedLength && List.isEmpty patches
        && offsets = Map.ofList ["entry", 0; "loop", 1; "exit", endOffset]
        && code.[0] = 0x91uy
        && code.[1..padding] = Array.create padding 0x90uy
        && code.[branchPos - 3..branchPos - 1] = [| 0x48uy; 0x85uy; 0xC0uy |]
        && (if near then
                code.[branchPos] = 0x0Fuy && code.[branchPos + 1] = 0x85uy
                && nearDestination code branchPos 2 = 0
            else
                code.[branchPos] = 0x75uy && shortDestination code branchPos = 0)
        && code.[endOffset] = 0xC3uy
    // The short backward displacement is -126; the longer body crosses -128.
    expect "backward conditional short/near branches and false fallthrough"
        (run 120 127 124 126 false && run 130 141 134 140 true)

let private testExplicitFalseAndForwardNearJump () =
    let labels = Dictionary<string, int>()
    labels.Add("entry", 0)
    labels.Add("true", 1)
    labels.Add("false", 2)
    let blocks =
        [| block [] [1] (CJcc(CEqualImm32(Reg.RAX, 0x12345678), 1, 2))
           block [CRaw [| 0x91uy |]] [] CRet
           { (block [] [] CRet) with Term = None } |]
    let code, patches, offsets = emit blocks labels Set.empty
    let conditional =
        code.Length = 14 && List.isEmpty patches
        && offsets = Map.ofList ["entry", 0; "true", 11; "false", 13]
        && code.[0..6] = [| 0x48uy; 0x81uy; 0xF8uy; 0x78uy; 0x56uy; 0x34uy; 0x12uy |]
        && code.[7] = 0x74uy && shortDestination code 7 = 11
        && code.[9] = 0xEBuy && shortDestination code 9 = 13
        && code.[11..13] = [| 0x91uy; 0xC3uy; 0xC3uy |]
    let jumpLabels = Dictionary<string, int>()
    jumpLabels.Add("entry", 0)
    jumpLabels.Add("middle", 1)
    jumpLabels.Add("target", 2)
    let jumpBlocks =
        [| block [] [1] (CJmp 2)
           block [CRaw (Array.create 130 0x90uy)] [] CRet
           block [CRaw [| 0x91uy |]] [] CRet |]
    let jumpCode, jumpPatches, jumpOffsets = emit jumpBlocks jumpLabels Set.empty
    let forwardNear =
        jumpCode.Length = 138 && List.isEmpty jumpPatches
        && jumpOffsets = Map.ofList ["entry", 0; "middle", 5; "target", 136]
        && jumpCode.[0] = 0xE9uy && nearDestination jumpCode 0 1 = 136
        && jumpCode.[5..134] = Array.create 130 0x90uy
        && jumpCode.[135..137] = [| 0xC3uy; 0x91uy; 0xC3uy |]
    expect "explicit false jump, seven-byte condition, implicit return and forward near jump"
        (conditional && forwardNear)

let private testCompactedInstructions () =
    let labels = Dictionary<string, int>()
    labels.Add("entry", 0)
    labels.Add("target", 1)
    labels.Add("alias", 1)
    let blocks () =
        [| block [CRaw [| 0x90uy |]; CRaw [| 0x91uy |]; CCallLabel 1
                  CRaw [| 0x92uy |]; CRaw [| 0x93uy |]
                  CMovAddrSlot(Reg.R10, 0x12345678L); CRaw [| 0x94uy |]] [1] CRet
           block [CRaw [| 0x95uy |]; CRaw [| 0x96uy |]] [] CRet |]
    let expected = emit (blocks ()) labels Set.empty
    let compacted = blocks ()
    for b in compacted do compactBlockInstructions b
    let actual = emit compacted labels Set.empty
    expect "compacted raw encodings preserve calls, patches and label offsets"
        (actual = expected)

let runAll () =
    printfn "\n  Structured Assembly Tests"
    [ testPlacementAndLabels; testRelocations; testManyAliases
      testForwardBranchesAndBackwardJumps; testBackwardConditionalBranches; testExplicitFalseAndForwardNearJump
      testCompactedInstructions ]
    |> List.sumBy (fun test -> test ())
