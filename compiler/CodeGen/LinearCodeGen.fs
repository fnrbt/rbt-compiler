/// Code generation for linear CPS with stack-based register allocation
module Js.IR.LinearCodeGen

open System.Collections.Generic
open Js.IR.Types
open Js.IR.LinearCps
open Js.Asm.Encoding
open Js.Asm.StructuredAsm
open Js.Asm.BackendInterface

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
    VarLoc: Dictionary<string, Location>
    /// Stack offset for spills
    mutable NextStackOffset: int
}

/// Allocate register or stack slot for variable
let allocate (ctx: Context) (var: string) : Location =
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
let free (ctx: Context) (var: string) : unit =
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
            // Load from stack
            if offset >= -128 && offset <= 127 then
                Instr [| 0x48uy; 0x8Buy; 0x45uy; byte offset |]
            else
                Instr [|
                    0x48uy; 0x8Buy; 0x85uy
                    byte offset; byte (offset >>> 8)
                    byte (offset >>> 16); byte (offset >>> 24)
                |]
        | false, _ ->
            failwithf "Variable %s not allocated" x

/// Store RAX to location
let storeToLoc (ctx: Context) (loc: Location) : S =
    match loc with
    | InReg r ->
        let phys = physicalReg r
        Instr(X64.movRegReg phys Reg.RAX)

    | Stack offset ->
        if offset >= -128 && offset <= 127 then
            Instr [| 0x48uy; 0x89uy; 0x45uy; byte offset |]
        else
            Instr [|
                0x48uy; 0x89uy; 0x85uy
                byte offset; byte (offset >>> 8)
                byte (offset >>> 16); byte (offset >>> 24)
            |]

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
            // Load from stack
            if offset >= -128 && offset <= 127 then
                Instr [| 0x48uy; 0x8Buy; byte (0x40 + (Reg.low3 dest <<< 3) + 5); byte offset |]
            else
                Instr [|
                    0x48uy; 0x8Buy; byte (0x80 + (Reg.low3 dest <<< 3) + 5)
                    byte offset; byte (offset >>> 8)
                    byte (offset >>> 16); byte (offset >>> 24)
                |]
        | false, _ ->
            failwithf "Variable %s not allocated" x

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
            Instr [| 0x48uy; 0x29uy; 0xC8uy |]  // sub rax, rcx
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
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            Instr [| 0x48uy; 0x99uy |]  // cqo
            Instr [| 0x48uy; 0xF7uy; 0xF9uy |]  // idiv rcx
        ]
        freeArgs args; result

    // Bitwise operations
    | POp(IAnd _), [a; b] ->
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            Instr [| 0x48uy; 0x21uy; 0xC8uy |]  // and rax, rcx
        ]
        freeArgs args; result

    | POp(IOr _), [a; b] ->
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            Instr [| 0x48uy; 0x09uy; 0xC8uy |]  // or rax, rcx
        ]
        freeArgs args; result

    | POp(IXor _), [a; b] ->
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            Instr [| 0x48uy; 0x31uy; 0xC8uy |]  // xor rax, rcx
        ]
        freeArgs args; result

    | POp(IShl _), [a; b] ->
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            Instr [| 0x48uy; 0xD3uy; 0xE0uy |]  // shl rax, cl
        ]
        freeArgs args; result

    | POp(IShr _), [a; b] ->
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            Instr [| 0x48uy; 0xD3uy; 0xE8uy |]  // shr rax, cl
        ]
        freeArgs args; result

    // Comparison operations
    | POp(ICmp(_, cmpOp)), [a; b] ->
        let setcc = match cmpOp with
                    | Eq -> [| 0x0Fuy; 0x94uy; 0xC0uy |]  // sete al
                    | Ne -> [| 0x0Fuy; 0x95uy; 0xC0uy |]  // setne al
                    | Lt -> [| 0x0Fuy; 0x9Cuy; 0xC0uy |]  // setl al
                    | Le -> [| 0x0Fuy; 0x9Euy; 0xC0uy |]  // setle al
                    | Gt -> [| 0x0Fuy; 0x9Fuy; 0xC0uy |]  // setg al
                    | Ge -> [| 0x0Fuy; 0x9Duy; 0xC0uy |]  // setge al
        let result = seqList [
            loadToReg ctx a Reg.RAX
            loadToReg ctx b Reg.RCX
            Instr(X64.cmpRegReg Reg.RAX Reg.RCX)
            Instr setcc
            Instr [| 0x48uy; 0x0Fuy; 0xB6uy; 0xC0uy |]  // movzx rax, al
        ]
        freeArgs args; result

    // CPU-level intrinsics
    | PIntrinsic(MemRead64), [ptr; offset] ->
        let result = seqList [
            loadToReg ctx ptr Reg.RAX
            loadToReg ctx offset Reg.RCX
            Instr(X64.addRegReg Reg.RAX Reg.RCX)
            Instr [| 0x48uy; 0x8Buy; 0x00uy |]  // mov rax, [rax]
        ]
        freeArgs args; result

    | PIntrinsic(MemWrite64), [ptr; offset; value] ->
        let result = seqList [
            loadToReg ctx ptr Reg.RAX
            loadToReg ctx offset Reg.RCX
            loadToReg ctx value Reg.RDX
            Instr(X64.addRegReg Reg.RAX Reg.RCX)
            Instr [| 0x48uy; 0x89uy; 0x10uy |]  // mov [rax], rdx
            Instr [| 0x48uy; 0x31uy; 0xC0uy |]  // xor rax, rax
        ]
        freeArgs args; result

    | PIntrinsic(MemBarrier), [] ->
        Instr [| 0x0Fuy; 0xAEuy; 0xF0uy |]  // mfence

    // Builtins (runtime calls)
    | PBuiltin("NewArray"), [size; init] ->
        let result = seqList [
            loadToReg ctx size Reg.RCX
            loadToReg ctx init Reg.RDX
            Instr [| 0x48uy; 0xC1uy; 0xE1uy; 0x03uy |]  // shl rcx, 3
            Instr(X64.movRegReg Reg.RAX Reg.RSP)
            Instr [| 0x48uy; 0x29uy; 0xCCuy |]  // sub rsp, rcx
        ]
        freeArgs args; result

    | PBuiltin("ArrayGet"), [arr; idx] ->
        let result = seqList [
            loadToReg ctx arr Reg.RAX
            loadToReg ctx idx Reg.RCX
            Instr [| 0x48uy; 0xC1uy; 0xE1uy; 0x03uy |]  // shl rcx, 3
            Instr(X64.addRegReg Reg.RCX Reg.RAX)
            Instr [| 0x48uy; 0x8Buy; 0x01uy |]  // mov rax, [rcx]
        ]
        freeArgs args; result

    | PBuiltin("NewRecord"), fields ->
        let fieldCount = List.length fields
        let storeOps =
            fields |> List.mapi (fun i field ->
                seqList [
                    loadToReg ctx field Reg.RCX
                    if i = 0 then
                        Instr [| 0x48uy; 0x89uy; 0x08uy |]  // mov [rax], rcx
                    else
                        let offset = i * 8
                        if offset <= 127 then
                            Instr [| 0x48uy; 0x89uy; 0x48uy; byte offset |]
                        else
                            Instr [| 0x48uy; 0x89uy; 0x88uy; byte offset; byte (offset >>> 8); byte (offset >>> 16); byte (offset >>> 24) |]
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
                Instr [| 0x48uy; 0x8Buy; 0x00uy |]  // mov rax, [rax]
            elif offset <= 127 then
                Instr [| 0x48uy; 0x8Buy; 0x40uy; byte offset |]
            else
                Instr [| 0x48uy; 0x8Buy; 0x80uy; byte offset; byte (offset >>> 8); byte (offset >>> 16); byte (offset >>> 24) |]
        ]
        freeArgs args; result

    | PBuiltin("FieldGet"), [record; fieldIdx] ->
        let result = seqList [
            loadToReg ctx record Reg.RAX
            loadToReg ctx fieldIdx Reg.RCX
            Instr [| 0x48uy; 0xC1uy; 0xE1uy; 0x03uy |]  // shl rcx, 3
            Instr(X64.addRegReg Reg.RAX Reg.RCX)
            Instr [| 0x48uy; 0x8Buy; 0x00uy |]  // mov rax, [rax]
        ]
        freeArgs args; result

    | PBuiltin("FieldSet"), [record; Const idx; value] ->
        let offset = int idx * 8
        let result = seqList [
            loadToReg ctx record Reg.RAX
            loadToReg ctx value Reg.RCX
            if offset = 0 then
                Instr [| 0x48uy; 0x89uy; 0x08uy |]  // mov [rax], rcx
            elif offset <= 127 then
                Instr [| 0x48uy; 0x89uy; 0x48uy; byte offset |]
            else
                Instr [| 0x48uy; 0x89uy; 0x88uy; byte offset; byte (offset >>> 8); byte (offset >>> 16); byte (offset >>> 24) |]
            Instr [| 0x48uy; 0x31uy; 0xC0uy |]  // xor rax, rax
        ]
        freeArgs args; result

    | PBuiltin("ArraySet"), [array; index; value] ->
        let result = seqList [
            loadToReg ctx array Reg.RAX
            loadToReg ctx index Reg.RCX
            loadToReg ctx value Reg.RDX
            Instr [| 0x48uy; 0xC1uy; 0xE1uy; 0x03uy |]  // shl rcx, 3
            Instr(X64.addRegReg Reg.RAX Reg.RCX)
            Instr [| 0x48uy; 0x89uy; 0x10uy |]  // mov [rax], rdx
            Instr [| 0x48uy; 0x31uy; 0xC0uy |]  // xor rax, rax
        ]
        freeArgs args; result

    // JS semantics operations - call runtime
    | PJsOp(jsOp), args ->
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
        LabelBlock [
            ("after_" + name, compile ctx body)
            (name,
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
        match args with
        | [] ->
            Goto cont
        | [arg] ->
            seqList [
                loadValue ctx arg
                (match arg with Var v -> free ctx v; Nil | _ -> Nil)
                Goto cont
            ]
        | _ ->
            // Multiple args: first in RAX, rest on stack
            // TODO: implement multi-arg passing
            failwith "Multi-arg continuations not yet implemented in codegen"

    | If(cond, thn, els) ->
        seqList [
            loadValue ctx cond
            (match cond with Var v -> free ctx v; Nil | _ -> Nil)
            LabelBlock [
                ("test", Br(CNotZero Reg.RAX, "then", "else"))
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
    }

    let body = compile ctx expr

    let full = seqList [
        Instr(X64.push Reg.RBP)
        Instr(X64.movRegReg Reg.RBP Reg.RSP)
        Instr(X64.subImm32 Reg.RSP 256)
        body
    ]

    Js.Asm.StructuredAsm.compile backend "main" full
