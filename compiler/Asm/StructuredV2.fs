/// Structured assembly with scoped control flow
/// No manual label management - structure enforces correctness
module Js.Asm.StructuredV2

open System.Collections.Generic
open Js.Asm.Encoding
open Js.Asm.BinaryWriter

/// Condition code for comparisons
type Condition =
    | Equal         // ZF=1
    | NotEqual      // ZF=0
    | Below         // CF=1 (unsigned <)
    | BelowEqual    // CF=1 or ZF=1
    | Above         // CF=0 and ZF=0
    | AboveEqual    // CF=0

/// Atomic instruction (doesn't create scopes)
type AtomicInstr =
    | MovRegReg of dst:Reg * src:Reg
    | MovRegImm64 of dst:Reg * imm:uint64
    | MovRegImm32 of dst:Reg * imm:uint32
    | AddRegReg of dst:Reg * src:Reg
    | SubImm32 of dst:Reg * imm:int32
    | AddImm32 of dst:Reg * imm:int32
    | XorRegReg of dst:Reg * src:Reg
    | CmpRegReg of a:Reg * b:Reg
    | TestRegReg of a:Reg * b:Reg
    | Push of Reg
    | Pop of Reg
    | Ret
    | CallReg of Reg
    | Raw of byte[]

/// Structured control flow (creates scopes with auto labels)
type StructuredInstr =
    | Atomic of AtomicInstr
    | Seq of StructuredInstr list
    | If of cond:Condition * thenBlock:StructuredInstr * elseBlock:StructuredInstr option
    | While of cond:Condition * body:StructuredInstr
    | Block of StructuredInstr  // Named block for breaks
    | Break  // Break out of nearest enclosing block/loop
    | Continue  // Continue to next iteration of nearest loop

/// Assembler with label generation
type StructuredAssembler() =
    let mutable labelCounter = 0
    let code = ResizeArray<byte>()
    let breakTargets = Stack<int option ref>()  // Stack of break targets (None = forward ref)
    let continueTargets = Stack<int>()  // Stack of continue targets

    let freshLabel() =
        labelCounter <- labelCounter + 1
        labelCounter

    let emitCondJumpPlaceholder condCode =
        let pos = code.Count
        code.Add(0x0Fuy)
        match condCode with
        | Equal -> code.Add(0x84uy)
        | NotEqual -> code.Add(0x85uy)
        | Below -> code.Add(0x82uy)
        | BelowEqual -> code.Add(0x86uy)
        | Above -> code.Add(0x87uy)
        | AboveEqual -> code.Add(0x83uy)
        code.Add(0uy); code.Add(0uy); code.Add(0uy); code.Add(0uy)  // placeholder
        pos

    let patchCondJump pos target =
        let offset = target - (pos + 6)
        code.[pos + 2] <- byte offset
        code.[pos + 3] <- byte (offset >>> 8)
        code.[pos + 4] <- byte (offset >>> 16)
        code.[pos + 5] <- byte (offset >>> 24)

    let emitJumpRel32 offset =
        code.Add(0xE9uy)
        code.Add(byte offset)
        code.Add(byte (offset >>> 8))
        code.Add(byte (offset >>> 16))
        code.Add(byte (offset >>> 24))

    let patchJump pos target =
        let offset = target - (pos + 5)
        code.[pos + 1] <- byte offset
        code.[pos + 2] <- byte (offset >>> 8)
        code.[pos + 3] <- byte (offset >>> 16)
        code.[pos + 4] <- byte (offset >>> 24)

    let invertCondition = function
        | Equal -> NotEqual
        | NotEqual -> Equal
        | Below -> AboveEqual
        | BelowEqual -> Above
        | Above -> BelowEqual
        | AboveEqual -> Below

    let rec emit = function
        | Atomic instr ->
            match instr with
            | MovRegReg(dst, src) -> code.AddRange(X64.movRegReg dst src)
            | MovRegImm64(dst, imm) -> code.AddRange(X64.movImm64 dst imm)
            | MovRegImm32(dst, imm) -> code.AddRange(X64.movImm32 dst imm)
            | AddRegReg(dst, src) -> code.AddRange(X64.addRegReg dst src)
            | SubImm32(dst, imm) -> code.AddRange(X64.subImm32 dst imm)
            | AddImm32(dst, imm) -> code.AddRange(X64.addImm32 dst imm)
            | XorRegReg(dst, src) -> code.AddRange(X64.xorRegReg dst src)
            | CmpRegReg(a, b) -> code.AddRange(X64.cmpRegReg a b)
            | TestRegReg(a, b) ->
                let rexByte = rex 1 (Reg.rexBit b) 0 (Reg.rexBit a)
                code.Add(rexByte)
                code.Add(0x85uy)
                code.Add(modrm 0b11 (Reg.low3 b) (Reg.low3 a))
            | Push r -> code.AddRange(X64.push r)
            | Pop r -> code.AddRange(X64.pop r)
            | Ret -> code.AddRange(X64.ret())
            | CallReg r -> code.AddRange(X64.callReg r)
            | Raw bytes -> code.AddRange(bytes)

        | Seq instrs ->
            for instr in instrs do
                emit instr

        | If(cond, thenBlock, elseBlockOpt) ->
            // Jump to else/end if condition is false
            let jumpPos = emitCondJumpPlaceholder (invertCondition cond)

            // Then block
            emit thenBlock

            match elseBlockOpt with
            | Some elseBlock ->
                // Jump over else block
                let jumpToEndPos = code.Count
                emitJumpRel32 0  // Placeholder

                // Patch jump to else
                let elseStart = code.Count
                patchCondJump jumpPos elseStart

                // Else block
                emit elseBlock

                // Patch jump to end
                let endPos = code.Count
                patchJump jumpToEndPos endPos

            | None ->
                // Patch jump to end
                let endPos = code.Count
                patchCondJump jumpPos endPos

        | While(cond, body) ->
            let loopStart = code.Count

            // Push continue target (loop start)
            continueTargets.Push(loopStart)

            // Break target (forward reference)
            let breakTarget = ref None
            breakTargets.Push(breakTarget)

            // Jump to end if condition is false
            let jumpToEndPos = emitCondJumpPlaceholder (invertCondition cond)

            // Body
            emit body

            // Jump back to loop start
            let offset = loopStart - (code.Count + 5)
            emitJumpRel32 offset

            // Patch jump to end
            let endPos = code.Count
            patchCondJump jumpToEndPos endPos

            // Set break target
            breakTarget := Some endPos

            // Pop targets
            continueTargets.Pop() |> ignore
            breakTargets.Pop() |> ignore

        | Block body ->
            // Block creates a break target
            let breakTarget = ref None
            breakTargets.Push(breakTarget)

            emit body

            // Set break target to end of block
            let endPos = code.Count
            breakTarget := Some endPos

            breakTargets.Pop() |> ignore

        | Break ->
            if breakTargets.Count = 0 then
                failwith "Break outside of loop/block"
            let target = breakTargets.Peek()
            match !target with
            | Some pos ->
                // Target already known
                let offset = pos - (code.Count + 5)
                emitJumpRel32 offset
            | None ->
                // Forward reference - will be patched
                emitJumpRel32 0
                // TODO: Need to record this for patching

        | Continue ->
            if continueTargets.Count = 0 then
                failwith "Continue outside of loop"
            let target = continueTargets.Peek()
            let offset = target - (code.Count + 5)
            emitJumpRel32 offset

    member _.Emit(instr) = emit instr
    member _.ToArray() = code.ToArray()

/// Helper to create structured assembly
let inline asm (instr: StructuredInstr) =
    let a = StructuredAssembler()
    a.Emit(instr)
    a.ToArray()

/// Helper functions for building structured assembly
module S =
    let inline seq instrs = Seq instrs
    let inline if' cond thenBlock elseBlock = If(cond, thenBlock, elseBlock)
    let inline ifThen cond thenBlock = If(cond, thenBlock, None)
    let inline while' cond body = While(cond, body)
    let inline block body = Block body
    let break' = Break
    let continue' = Continue

    // Atomic instructions
    let inline mov dst src = Atomic(MovRegReg(dst, src))
    let inline movi64 dst imm = Atomic(MovRegImm64(dst, imm))
    let inline movi32 dst imm = Atomic(MovRegImm32(dst, imm))
    let inline add dst src = Atomic(AddRegReg(dst, src))
    let inline sub dst imm = Atomic(SubImm32(dst, imm))
    let inline addi dst imm = Atomic(AddImm32(dst, imm))
    let inline xor dst src = Atomic(XorRegReg(dst, src))
    let inline cmp a b = Atomic(CmpRegReg(a, b))
    let inline test a b = Atomic(TestRegReg(a, b))
    let inline push r = Atomic(Push r)
    let inline pop r = Atomic(Pop r)
    let ret = Atomic(Ret)
    let inline call r = Atomic(CallReg r)
    let inline raw bytes = Atomic(Raw bytes)
