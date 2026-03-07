/// Code generation for linear CPS with stack-based register allocation
module Js.IR.LinearCodeGen

open System.Collections.Generic
open Js.IR.Types
open Js.IR.Ident
open Js.IR.LinearCps
open Js.Asm.Encoding
open Js.Asm.StructuredAsm
open Js.Asm.BackendInterface
open Js.Asm.X64Codec

/// Physical registers (simplified - use x64 regs)
/// Map virtual reg IDs to physical x64 registers
let physicalReg (vr: int) : Reg =
    match vr with
    | 0 -> Reg.RAX
    | 1 -> Reg.RBX
    | 2 -> Reg.RCX
    | 3 -> Reg.RDX
    | 4 -> Reg.RSI
    | 5 -> Reg.RDI
    | 6 -> Reg.R8
    | 7 -> Reg.R9
    | _ -> failwithf "Virtual register %d has no physical mapping" vr

/// Compilation context with stack-based register allocation
type Context = {
    /// Stack of available virtual registers
    mutable FreeRegs: int list
    /// Variable to location mapping
    VarLoc: Dictionary<Ident, Location>
    /// Stack offset for spills
    mutable NextStackOffset: int
    /// Counter for generating unique label names
    mutable NextLabelId: int
}

/// Allocate register or stack slot for variable
let allocate (ctx: Context) (var: Ident) : Location =
    match ctx.FreeRegs with
    | r :: rest ->
        // Use free register
        ctx.FreeRegs <- rest
        let loc = InReg r
        ctx.VarLoc.[var] <- loc
        loc
    | [] ->
        // Spill to stack
        let offset = ctx.NextStackOffset
        ctx.NextStackOffset <- ctx.NextStackOffset - 8
        let loc = Stack offset
        ctx.VarLoc.[var] <- loc
        loc

/// Free variable's location (after single use)
let free (ctx: Context) (var: Ident) : unit =
    match ctx.VarLoc.TryGetValue(var) with
    | true, InReg r ->
        // Push register back onto free stack
        ctx.FreeRegs <- r :: ctx.FreeRegs
        ctx.VarLoc.Remove(var) |> ignore
    | true, Stack _ ->
        // Stack slots don't get reused in this simple version
        ctx.VarLoc.Remove(var) |> ignore
    | false, _ ->
        () // Variable not tracked

/// Load value into RAX
let loadValue (ctx: Context) (value: Value) : S =
    match value with
    | Const n ->
        Instr(X64.movImm64 Reg.RAX (uint64 n))

    | Var x ->
        match ctx.VarLoc.TryGetValue(x) with
        | true, InReg r ->
            // Load from register
            let phys = physicalReg r
            Instr(X64.movRegReg Reg.RAX phys)
        | true, Stack offset ->
            // Load from stack: mov rax, [rbp+offset]
            if offset >= -128 && offset <= 127 then
                Instr(movRegMemDisp8 Reg.RAX Reg.RBP (int8 offset))
            else
                Instr(movRegMemDisp32 Reg.RAX Reg.RBP offset)
        | false, _ ->
            failwithf "Variable %s not allocated" (Ident.toLabel x)

/// Store RAX to location
let storeToLoc (ctx: Context) (loc: Location) : S =
    match loc with
    | InReg r ->
        let phys = physicalReg r
        Instr(X64.movRegReg phys Reg.RAX)

    | Stack offset ->
        // mov [rbp+offset], rax
        if offset >= -128 && offset <= 127 then
            Instr(movMemDisp8Reg Reg.RBP (int8 offset) Reg.RAX)
        else
            Instr(movMemDisp32Reg Reg.RBP offset Reg.RAX)

/// Load a value to a specific register
let loadToReg (ctx: Context) (value: Value) (dest: Reg) : S =
    match value with
    | Const n ->
        Instr(X64.movImm64 dest (uint64 n))

    | Var x ->
        match ctx.VarLoc.TryGetValue(x) with
        | true, InReg r ->
            let src = physicalReg r
            if src = dest then
                Nil  // Already there!
            else
                Instr(X64.movRegReg dest src)
        | true, Stack offset ->
            // Load from stack: mov dest, [rbp+offset]
            if offset >= -128 && offset <= 127 then
                Instr(movRegMemDisp8 dest Reg.RBP (int8 offset))
            else
                Instr(movRegMemDisp32 dest Reg.RBP offset)
        | false, _ ->
            failwithf "Variable %s not allocated" (Ident.toLabel x)

/// Compile primitive operation using actual allocated locations
let compilePrim (ctx: Context) (prim: Prim) (args: Value list) : S =
    // Helper to free variables after use
    let freeArgs argList =
        for arg in argList do
            match arg with Var v -> free ctx v | _ -> ()

    match prim, args with
    // Sized arithmetic operations
    | POp(IAdd _), [a; b] ->
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            Instr(X64.addRegReg Reg.RAX Reg.RCX)
        ]
        freeArgs args; result

    | POp(ISub _), [a; b] ->
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            Instr(subRegReg Reg.RAX Reg.RCX)
        ]
        freeArgs args; result

    | POp(IMul _), [a; b] ->
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            Instr(X64.imulRegReg Reg.RAX Reg.RCX)
        ]
        freeArgs args; result

    | POp(IDiv _), [a; b] ->
        let did = ctx.NextLabelId
        ctx.NextLabelId <- ctx.NextLabelId + 1
        let dl s = sprintf "%s_%d" s did
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            LabelBlock [
                (dl "idiv_chk", Br(Cond.CZero(Reg.RCX), dl "idiv_zero", dl "idiv_ok"))
                (dl "idiv_zero", seqList [Instr(X64.xorRegReg Reg.RAX Reg.RAX); Goto(dl "idiv_done")])
                (dl "idiv_ok", seqList [Instr(cqo()); Instr(idivReg Reg.RCX)])
                (dl "idiv_done", Nil)
            ]
        ]
        freeArgs args; result

    // Bitwise operations
    | POp(IAnd _), [a; b] ->
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            Instr(andRegReg Reg.RAX Reg.RCX)
        ]
        freeArgs args; result

    | POp(IOr _), [a; b] ->
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            Instr(orRegReg Reg.RAX Reg.RCX)
        ]
        freeArgs args; result

    | POp(IXor _), [a; b] ->
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            Instr(xorRegReg Reg.RAX Reg.RCX)
        ]
        freeArgs args; result

    | POp(IShl _), [a; b] ->
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            Instr(shlRegCl Reg.RAX)
        ]
        freeArgs args; result

    | POp(IShr _), [a; b] ->
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            Instr(shrRegCl Reg.RAX)
        ]
        freeArgs args; result

    | POp(IShrU _), [a; b] ->
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            Instr(shrRegCl Reg.RAX)
        ]
        freeArgs args; result

    // Comparison operations
    | POp(ICmp(_, cmpOp)), [a; b] ->
        let setccBytes =
            match cmpOp with
            | Eq -> sete Reg.RAX
            | Ne -> setne Reg.RAX
            | Lt -> setl Reg.RAX
            | Le -> setle Reg.RAX
            | Gt -> setg Reg.RAX
            | Ge -> setge Reg.RAX
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            Instr(X64.cmpRegReg Reg.RAX Reg.RCX)
            Instr setccBytes
            Instr(movzxRegByte Reg.RAX Reg.RAX)
        ]
        freeArgs args; result

    // CPU-level intrinsics
    | PIntrinsic(MemBarrier), [] ->
        Instr(mfence())

    // Builtins (runtime calls)
    | PBuiltin("NewArray"), [size; init] ->
        let result = seqList [
            loadToReg ctx size Reg.RCX
            loadToReg ctx init Reg.RDX
            Instr(shlRegImm8 Reg.RCX 3uy)
            Instr(X64.movRegReg Reg.RAX Reg.RSP)
            Instr(subRegReg Reg.RSP Reg.RCX)
        ]
        freeArgs args; result

    | PBuiltin("ArrayGet"), [arr; idx] ->
        let result = seqList [
            loadToReg ctx arr Reg.RAX
            loadToReg ctx idx Reg.RCX
            Instr(shlRegImm8 Reg.RCX 3uy)
            Instr(X64.addRegReg Reg.RCX Reg.RAX)
            Instr(movRegMem Reg.RAX Reg.RCX)
        ]
        freeArgs args; result

    | PBuiltin("NewRecord"), fields ->
        let fieldCount = List.length fields
        let storeOps =
            fields |> List.mapi (fun i field ->
                seqList [
                    loadToReg ctx field Reg.RCX
                    if i = 0 then
                        Instr(movMemReg Reg.RAX Reg.RCX)
                    else
                        let offset = i * 8
                        if offset <= 127 then
                            Instr(movMemDisp8Reg Reg.RAX (int8 offset) Reg.RCX)
                        else
                            Instr(movMemDisp32Reg Reg.RAX offset Reg.RCX)
                ])
        let result = seqList [
            Instr(X64.subImm32 Reg.RSP (fieldCount * 8))
            Instr(X64.movRegReg Reg.RAX Reg.RSP)
            seqList storeOps
        ]
        freeArgs fields; result

    | PBuiltin("FieldGet"), [record; Const idx] ->
        let offset = int idx * 8
        let result = seqList [
            loadToReg ctx record Reg.RAX
            if offset = 0 then
                Instr(movRegMem Reg.RAX Reg.RAX)
            elif offset <= 127 then
                Instr(movRegMemDisp8 Reg.RAX Reg.RAX (int8 offset))
            else
                Instr(movRegMemDisp32 Reg.RAX Reg.RAX offset)
        ]
        freeArgs args; result

    | PBuiltin("FieldGet"), [record; fieldIdx] ->
        let result = seqList [
            loadToReg ctx record Reg.RAX
            loadToReg ctx fieldIdx Reg.RCX
            Instr(shlRegImm8 Reg.RCX 3uy)
            Instr(X64.addRegReg Reg.RAX Reg.RCX)
            Instr(movRegMem Reg.RAX Reg.RAX)
        ]
        freeArgs args; result

    | PBuiltin("FieldSet"), [record; Const idx; value] ->
        let offset = int idx * 8
        let result = seqList [
            loadToReg ctx record Reg.RAX
            loadToReg ctx value Reg.RCX
            if offset = 0 then
                Instr(movMemReg Reg.RAX Reg.RCX)
            elif offset <= 127 then
                Instr(movMemDisp8Reg Reg.RAX (int8 offset) Reg.RCX)
            else
                Instr(movMemDisp32Reg Reg.RAX offset Reg.RCX)
            Instr(xorRegReg Reg.RAX Reg.RAX)
        ]
        freeArgs args; result

    | PBuiltin("ArraySet"), [array; index; value] ->
        let result = seqList [
            loadToReg ctx array Reg.RAX
            loadToReg ctx index Reg.RCX
            loadToReg ctx value Reg.RDX
            Instr(shlRegImm8 Reg.RCX 3uy)
            Instr(X64.addRegReg Reg.RAX Reg.RCX)
            Instr(movMemReg Reg.RAX Reg.RDX)
            Instr(xorRegReg Reg.RAX Reg.RAX)
        ]
        freeArgs args; result

    // JS semantics operations - Smi fast path (TODO: add type checks and runtime fallback)
    // 3-bit tagging: Smi has tag 001, value is in upper bits
    | PJsOp(JsAdd), [a; b] ->
        // Smi add: (a + b - 1) preserves tag when both are Smi
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            Instr(X64.addRegReg Reg.RAX Reg.RCX)
            Instr(X64.subImm32 Reg.RAX 1)  // adjust for double tag
        ]
        freeArgs args; result

    | PJsOp(JsSub), [a; b] ->
        // Smi sub: (a - b + 1) preserves tag when both are Smi
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            Instr(subRegReg Reg.RAX Reg.RCX)
            Instr(X64.addImm32 Reg.RAX 1)  // adjust for lost tag
        ]
        freeArgs args; result

    | PJsOp(JsMul), [a; b] ->
        // Smi mul: untag both, multiply, retag
        // ((a >> 3) * (b >> 3)) << 3 | 1
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            Instr(X64.movsxd Reg.RAX)
            Instr(X64.sarImm Reg.RAX 3)           // untag a
            Instr(X64.movsxd Reg.RCX)
            Instr(X64.sarImm Reg.RCX 3)           // untag b
            Instr(X64.imulRegReg Reg.RAX Reg.RCX) // multiply
            Instr(X64.shlImm Reg.RAX 3)           // shift left
            Instr(X64.orImm32 Reg.RAX 1)          // add tag
        ]
        freeArgs args; result

    | PJsOp(JsDiv), [a; b] ->
        // Smi div: untag both, divide, retag
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            Instr(X64.movsxd Reg.RAX)
            Instr(X64.sarImm Reg.RAX 3)      // untag a
            Instr(X64.movsxd Reg.RCX)
            Instr(X64.sarImm Reg.RCX 3)      // untag b
        ]
        let did = ctx.NextLabelId
        ctx.NextLabelId <- ctx.NextLabelId + 1
        let dl s = sprintf "%s_%d" s did
        let result2 = LabelBlock [
            (dl "jsdiv_chk", Br(Cond.CZero(Reg.RCX), dl "jsdiv_zero", dl "jsdiv_ok"))
            (dl "jsdiv_zero", seqList [Instr(X64.movImm64 Reg.RAX 1UL); Goto(dl "jsdiv_done")])
            (dl "jsdiv_ok", seqList [
                Instr(cqo())
                Instr(idivReg Reg.RCX)
                Instr(X64.shlImm Reg.RAX 3)
                Instr(X64.orImm32 Reg.RAX 1)
            ])
            (dl "jsdiv_done", Nil)
        ]
        freeArgs args; seqList [result; result2]

    | PJsOp(JsMod), [a; b] ->
        // Smi mod: untag both, divide, get remainder, retag
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            Instr(X64.movsxd Reg.RAX)
            Instr(X64.sarImm Reg.RAX 3)      // untag a
            Instr(X64.movsxd Reg.RCX)
            Instr(X64.sarImm Reg.RCX 3)      // untag b
        ]
        let mid = ctx.NextLabelId
        ctx.NextLabelId <- ctx.NextLabelId + 1
        let ml s = sprintf "%s_%d" s mid
        let result2 = LabelBlock [
            (ml "jsmod_chk", Br(Cond.CZero(Reg.RCX), ml "jsmod_zero", ml "jsmod_ok"))
            (ml "jsmod_zero", seqList [Instr(X64.movImm64 Reg.RAX 1UL); Goto(ml "jsmod_done")])
            (ml "jsmod_ok", seqList [
                Instr(cqo())
                Instr(idivReg Reg.RCX)
                Instr(X64.movRegReg Reg.RAX Reg.RDX)
                Instr(X64.shlImm Reg.RAX 3)
                Instr(X64.orImm32 Reg.RAX 1)
            ])
            (ml "jsmod_done", Nil)
        ]
        freeArgs args; seqList [result; result2]

    | PJsOp(JsStrictEq), [a; b] ->
        // Strict equality: compare raw tagged values, return tagged bool
        // Result: 4 (false) or 5 (true) = 4 + (0 or 1)
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            Instr(X64.cmpRegReg Reg.RAX Reg.RCX)
            Instr(sete Reg.RAX)
            Instr(movzxRegByte Reg.RAX Reg.RAX)
            Instr(X64.addImm32 Reg.RAX 4)     // 0->4 (false), 1->5 (true)
        ]
        freeArgs args; result

    | PJsOp(JsStrictNe), [a; b] ->
        // Strict inequality: compare raw tagged values, return tagged bool
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            Instr(X64.cmpRegReg Reg.RAX Reg.RCX)
            Instr(setne Reg.RAX)
            Instr(movzxRegByte Reg.RAX Reg.RAX)
            Instr(X64.addImm32 Reg.RAX 4)     // 0->4 (false), 1->5 (true)
        ]
        freeArgs args; result

    | PJsOp(JsEq), [a; b] ->
        // Loose equality (for now, same as strict - TODO: type coercion)
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            Instr(X64.cmpRegReg Reg.RAX Reg.RCX)
            Instr(sete Reg.RAX)
            Instr(movzxRegByte Reg.RAX Reg.RAX)
            Instr(X64.addImm32 Reg.RAX 4)
        ]
        freeArgs args; result

    | PJsOp(JsNe), [a; b] ->
        // Loose inequality (for now, same as strict - TODO: type coercion)
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            Instr(X64.cmpRegReg Reg.RAX Reg.RCX)
            Instr(setne Reg.RAX)
            Instr(movzxRegByte Reg.RAX Reg.RAX)
            Instr(X64.addImm32 Reg.RAX 4)
        ]
        freeArgs args; result

    | PJsOp(JsLt), [a; b] ->
        // Less than (Smi comparison works directly since tag is same)
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            Instr(X64.cmpRegReg Reg.RAX Reg.RCX)
            Instr(setl Reg.RAX)
            Instr(movzxRegByte Reg.RAX Reg.RAX)
            Instr(X64.addImm32 Reg.RAX 4)     // 0->4 (false), 1->5 (true)
        ]
        freeArgs args; result

    | PJsOp(JsLe), [a; b] ->
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            Instr(X64.cmpRegReg Reg.RAX Reg.RCX)
            Instr(setle Reg.RAX)
            Instr(movzxRegByte Reg.RAX Reg.RAX)
            Instr(X64.addImm32 Reg.RAX 4)
        ]
        freeArgs args; result

    | PJsOp(JsGt), [a; b] ->
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            Instr(X64.cmpRegReg Reg.RAX Reg.RCX)
            Instr(setg Reg.RAX)
            Instr(movzxRegByte Reg.RAX Reg.RAX)
            Instr(X64.addImm32 Reg.RAX 4)
        ]
        freeArgs args; result

    | PJsOp(JsGe), [a; b] ->
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            Instr(X64.cmpRegReg Reg.RAX Reg.RCX)
            Instr(setge Reg.RAX)
            Instr(movzxRegByte Reg.RAX Reg.RAX)
            Instr(X64.addImm32 Reg.RAX 4)
        ]
        freeArgs args; result

    | PJsOp(JsNeg), [a] ->
        // Smi negate: 2 - x (when x has tag 001, result has tag 001)
        let result = seqList [
            loadToReg ctx a Reg.RCX
            Instr(X64.movImm64 Reg.RAX 2UL)
            Instr(subRegReg Reg.RAX Reg.RCX)
        ]
        freeArgs args; result

    | PJsOp(JsNot), [a] ->
        // Logical not: returns true (5) if falsy, false (4) if truthy
        // Falsy immediates: Smi 0 (1), null (2), undefined (3), false (4) = values 1-4
        // value < 5 (signed) catches all four
        let result = seqList [
            loadToReg ctx a Reg.RAX
            Instr(X64.cmpImm32 Reg.RAX 5)
            Instr(setl Reg.RAX)
            Instr(movzxRegByte Reg.RAX Reg.RAX)
            Instr(X64.addImm32 Reg.RAX 4)
        ]
        freeArgs args; result

    | PJsOp(JsAnd), [a; b] ->
        // Logical AND: returns a if falsy (value < 5), else b
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            Instr(X64.cmpImm32 Reg.RAX 5)
            Instr(X64.cmovge Reg.RAX Reg.RCX)
        ]
        freeArgs args; result

    | PJsOp(JsOr), [a; b] ->
        // Logical OR: returns a if truthy (value >= 5), else b
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            Instr(X64.cmpImm32 Reg.RAX 5)
            Instr(X64.cmovl Reg.RAX Reg.RCX)
        ]
        freeArgs args; result

    | PJsOp(JsNullCoalesce), [a; b] ->
        // Nullish coalescing: returns a unless a is null(2) or undefined(3)
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            Instr(X64.cmpImm32 Reg.RAX 2)
            Instr(X64.cmove Reg.RAX Reg.RCX)
            Instr(X64.cmpImm32 Reg.RAX 3)
            Instr(X64.cmove Reg.RAX Reg.RCX)
        ]
        freeArgs args; result

    | PJsOp(jsOp), _ ->
        failwithf "JsOp %A not yet implemented in LinearCodeGen" jsOp

    | _, _ ->
        failwithf "Invalid primitive: %A with %d args" prim (List.length args)

/// Compile linear CPS to StructuredAsm
let rec compile (ctx: Context) (expr: Expr) : S =
    match expr with
    | LetVal(var, value, body) ->
        seqList [
            loadValue ctx value
            // Allocate location for var
            let loc = allocate ctx var
            storeToLoc ctx loc
            // Free source if it's a variable
            (match value with Var v -> free ctx v; Nil | _ -> Nil)
            compile ctx body
        ]

    | LetPrim(var, op, args, body) ->
        seqList [
            compilePrim ctx op args  // Args are freed inside
            // Allocate location for result
            let loc = allocate ctx var
            storeToLoc ctx loc
            compile ctx body
        ]

    | LetDup(var1, var2, source, body) ->
        seqList [
            loadValue ctx source
            // Allocate two locations
            let loc1 = allocate ctx var1
            let loc2 = allocate ctx var2
            // Store to both (RAX still contains the value)
            storeToLoc ctx loc1
            storeToLoc ctx loc2
            // Free source
            (match source with Var v -> free ctx v; Nil | _ -> Nil)
            compile ctx body
        ]

    | Drop(var, body) ->
        seqList [
            Nil  // Value already dead, just free location
            (free ctx var; Nil)
            compile ctx body
        ]

    | LetCont(name, params, cbody, body) ->
        let nameLabel = Ident.toLabel name
        LabelBlock [
            ("after_" + nameLabel, compile ctx body)
            (nameLabel,
                seqList [
                    // Parameters passed: first in RAX, rest on stack
                    match params with
                    | [] -> Nil
                    | [p] ->
                        // Single param in RAX
                        let loc = allocate ctx p
                        storeToLoc ctx loc
                    | p1 :: rest ->
                        // First param in RAX
                        let loc1 = allocate ctx p1
                        storeToLoc ctx loc1
                        // Rest from stack (passed in reverse order)
                        rest |> List.rev |> List.iteri (fun i p ->
                            let loc = allocate ctx p
                            // Pop from stack into location
                            // TODO: implement stack parameter passing
                            // For now, only support single-param continuations
                            failwith "Multi-param continuations not yet implemented in codegen"
                        )
                        Nil
                    compile ctx cbody
                ])
        ]

    | AppCont(cont, args) ->
        let contLabel = Ident.toLabel cont
        match args with
        | [] ->
            Goto contLabel
        | [arg] ->
            seqList [
                loadValue ctx arg
                (match arg with Var v -> free ctx v; Nil | _ -> Nil)
                Goto contLabel
            ]
        | _ ->
            // Multiple args: first in RAX, rest on stack
            // TODO: implement multi-arg passing
            failwith "Multi-arg continuations not yet implemented in codegen"

    | If(cond, thn, els) ->
        // With 3-bit tagging, false=4, true=5
        // Compare against false (4): if not equal to false, it's truthy
        seqList [
            loadValue ctx cond
            (match cond with Var v -> free ctx v; Nil | _ -> Nil)
            Instr(X64.movImm64 Reg.RCX 4UL)  // Load false value
            LabelBlock [
                ("test", Br(CNotEqual(Reg.RAX, Reg.RCX), "then", "else"))
                ("then", compile ctx thn)
                ("else", compile ctx els)
            ]
        ]

    | Halt(value) ->
        seqList [
            loadValue ctx value
            (match value with Var v -> free ctx v; Nil | _ -> Nil)
            Instr(X64.movRegReg Reg.RSP Reg.RBP)
            Instr(X64.pop Reg.RBP)
            Ret
        ]

/// Top-level compilation
let compileToBytes (backend: IBackend) (expr: Expr) : byte[] =
    let ctx = {
        // RAX (reg 0) is used for intermediate results, so don't allocate it
        // All other registers (1-7) are allocatable: RBX, RCX, RDX, RSI, RDI, R8, R9
        FreeRegs = [1; 2; 3; 4; 5; 6; 7]  // 7 allocatable registers!
        VarLoc = Dictionary()
        NextStackOffset = -8  // Start at -8 because [RBP+0] holds saved RBP
        NextLabelId = 0
    }

    let body = compile ctx expr

    let full = seqList [
        Instr(X64.push Reg.RBP)
        Instr(X64.movRegReg Reg.RBP Reg.RSP)
        Instr(X64.subImm32 Reg.RSP 256)
        body
    ]

    Js.Asm.StructuredAsm.compile backend "<main>" full
