/// Bridges from native scalar entry points to the compiler's stack-only calling convention.
module Js.Native.SharedExports

open System.Text
open Rbt.Compiler.FSharpFrontend.TypedLower

let private sysvArgs = [| "rdi"; "rsi"; "rdx"; "rcx"; "r8"; "r9" |]
let private winArgs = [| "rcx"; "rdx"; "r8"; "r9" |]
let private sysvSaved = [| "rbx"; "r12"; "r13"; "r14"; "r15" |]
let private winSaved = Array.append sysvSaved [| "rsi"; "rdi" |]

/// What an entry sets up for the code it calls.
[<RequireQualifiedAccess>]
type EntrySetup =
    /// Acquire and release the library's heap (SharedRuntime).
    | Heap
    /// The code uses no runtime context.
    | Bare
    /// The code reads a context but has no heap (SharedNoHeap): R14 selects a shared one that is all
    /// zero and read-only, so a write would fault rather than race.
    | ZeroContext

let emit (windows: bool) (setup: EntrySetup) (defaultAbi: string) (specs: NativeExportSpec list) : string =
    let code = StringBuilder()
    let asm fmt = Printf.kprintf (fun s -> code.AppendLine(s) |> ignore) fmt
    // Narrow C arguments have unspecified high bits. RBT uses a full word per scalar.
    let extend = function
        | "i8" -> asm " movsbq %%al, %%rax"
        | "u8" -> asm " movzbq %%al, %%rax"
        | "i16" -> asm " movswq %%ax, %%rax"
        | "u16" -> asm " movzwq %%ax, %%rax"
        | "i32" -> asm " movslq %%eax, %%rax"
        | "u32" -> asm " movl %%eax, %%eax"
        | "i64" | "u64" -> ()
        | kind -> failwithf "Unsupported native integer kind '%s'" kind

    if setup = EntrySetup.ZeroContext then
        asm "%s" (if windows then ".section .rdata,\"dr\"" else ".section .rodata,\"a\",@progbits")
        asm ".p2align 3"
        asm ".Lrbt_zero_context:"
        asm " .zero %d" Js.IR.JitConvention.Context.size
    asm ".text"
    for spec in specs do
        let name = if spec.Public then spec.ExportName else SharedObject.symbol spec.ExportName
        let win64 =
            match (if spec.Abi = "" then defaultAbi else spec.Abi) with
            | "win64" -> true
            | "sysv" -> false
            | "" -> windows
            | abi -> failwithf "Unknown ABI '%s' for native export '%s'" abi name
        let saved = if win64 then winSaved else sysvSaved
        let gpRegs = if win64 then winArgs else sysvArgs
        // Low to high: outgoing args (also result spill), XMM saves, stack anchor
        // (for Heap entries), alignment word (odd number of GP saves), saved GP
        // registers, saved rbp.
        let xmmOffset = ((max 1 spec.ParamKinds.Length + 1) / 2) * 16
        let anchorOffset = xmmOffset + (if win64 then 160 else 0)
        let anchorBytes = if setup = EntrySetup.Heap then SharedRuntime.anchorBytes else 0
        let frameSize = anchorOffset + anchorBytes + 8
        asm ".p2align 4"
        if spec.Public then asm ".globl %s" name
        if windows then asm ".seh_proc %s" name else asm ".type %s,@function" name
        asm "%s:" name
        let push reg =
            asm " pushq %%%s" reg
            if windows then asm " .seh_pushreg %%%s" reg
        push "rbp"
        asm " movq %%rsp, %%rbp"
        for reg in saved do push reg
        asm " subq $%d, %%rsp" frameSize
        if windows then asm " .seh_stackalloc %d" frameSize
        if win64 then
            for reg = 6 to 15 do
                let offset = xmmOffset + (reg - 6) * 16
                asm " movaps %%xmm%d, %d(%%rsp)" reg offset
                if windows then asm " .seh_savexmm %%xmm%d, %d" reg offset
        if windows then asm " .seh_endprologue"

        // Win64 shares four positions across GP and SSE, then spills above the
        // caller's 32-byte home area. SysV exhausts two independent banks.
        let mutable gp = 0
        let mutable fp = 0
        let mutable stack = if win64 then 48 else 16
        let stackArg () =
            let offset = stack
            stack <- stack + 8
            sprintf "%d(%%rbp)" offset
        let mutable dst = 0
        for kind in spec.ParamKinds do
            let slot = gp + fp
            match kind with
            | "unit" -> asm " movq $0, %d(%%rsp)" dst
            | "f32" | "f64" ->
                let idx = if win64 then slot else fp
                let inReg = idx < (if win64 then 4 else 8)
                fp <- fp + 1
                let src = if inReg then sprintf "%%xmm%d" idx else stackArg ()
                if kind = "f32" then
                    // The frontend represents both F# float types as double bits.
                    // A stack FP argument can occur only after xmm0 is consumed.
                    asm " cvtss2sd %s, %%xmm0" src
                    asm " movq %%xmm0, %d(%%rsp)" dst
                elif inReg then asm " movq %s, %d(%%rsp)" src dst
                else
                    asm " movq %s, %%rax" src
                    asm " movq %%rax, %d(%%rsp)" dst
            | _ ->
                let idx = if win64 then slot else gp
                gp <- gp + 1
                let src = if idx < gpRegs.Length then "%" + gpRegs[idx] else stackArg ()
                asm " movq %s, %%rax" src
                extend kind
                asm " movq %%rax, %d(%%rsp)" dst
            dst <- dst + 8

        // These calls use internal conventions, without Win64 shadow space.
        match setup with
        | EntrySetup.Heap ->
            asm " leaq %d(%%rsp), %%r14" anchorOffset
            asm " callq __rbt_enter"
        | EntrySetup.Bare -> ()
        // The heap base is the end of the context.
        | EntrySetup.ZeroContext -> asm " leaq .Lrbt_zero_context+%d(%%rip), %%r14" Js.IR.JitConvention.Context.size
        asm " callq %s" (SharedObject.symbol spec.InternalLabel)
        if setup = EntrySetup.Heap then
            if spec.RetKind <> "unit" then asm " movq %%rax, (%%rsp)"
            asm " callq __rbt_leave"
            if spec.RetKind <> "unit" then asm " movq (%%rsp), %%rax"
        match spec.RetKind with
        | "unit" -> ()
        | "f32" ->
            asm " movq %%rax, %%xmm0"
            asm " cvtsd2ss %%xmm0, %%xmm0"
        | "f64" -> asm " movq %%rax, %%xmm0"
        | kind -> extend kind
        if win64 then
            for reg = 6 to 15 do
                asm " movaps %d(%%rsp), %%xmm%d" (xmmOffset + (reg - 6) * 16) reg
        asm " addq $%d, %%rsp" frameSize
        for i = saved.Length - 1 downto 0 do asm " popq %%%s" saved[i]
        asm " popq %%rbp"
        asm " retq"
        if windows then asm ".seh_endproc" else asm ".size %s, .-%s" name name
    code.ToString()
