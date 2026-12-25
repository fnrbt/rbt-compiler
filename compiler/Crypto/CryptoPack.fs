/// The crypto language pack: fsc's crypto_* routines (Crypto*.fs, x86-64 machine code from the
/// CryptoAsm mini assembler) as builtins.
///
/// The routines are SysV functions: arguments in rdi, rsi, rdx, rcx, r8, r9, then the stack;
/// rbx/rbp/r12-r15 preserved; xmm registers and the other GPRs clobbered; result in rax. They never
/// allocate, never call back, never reach a safepoint, and use only rip-relative constant data, so a
/// call needs no stack map.
///
/// A call site is an inline builtin that makes that SysV call from JIT code:
///   * it saves the allocatable registers SysV lets the callee clobber (rsi, rdi, r8-r11; rax/rcx/rdx
///     are inline scratch, float registers hold nothing across a primop);
///   * it aligns rsp to 16, stages every argument through the stack (so no argument register is
///     overwritten before it is read) and pops the first six into their registers;
///   * the target is, by link mode:
///       JitAbsolute  - the routine in a process-wide executable blob (all routines, linked once,
///                      on first use);
///       AotSymbolic  - an external symbol of the routine's own name (`CallExternalSym`); the image
///                      linker places the routines with `linkRoutines` and resolves those symbols.
///
/// x86-64 only.
module Js.CryptoBackend.Pack

open Rbt.Crypto.CodeGen
open Js.IR
open Js.IR.LowCodeGen
open Js.IR.BuiltinMetadata
open Js.IR.CompileTarget
open Js.Asm
open Js.Asm.StructuredAsm
open Js.Asm.Machine

/// The routines callable from source: every `crypto_*` routine and alias, with its argument count.
let routines : (string * int) list =
    let arity = Crypto.routines |> List.map (fun (n, argc, _) -> n, argc) |> Map.ofList
    [ for (n, argc, _) in Crypto.routines do if n.StartsWith "crypto_" then yield n, argc
      for (alias, target) in Crypto.aliases -> alias, arity.[target] ]

let private arityOf = Map.ofList routines

/// Link routines (and everything they call) into one position-independent blob: the code and each
/// routine's offset in it. Each routine starts 64-byte aligned. For image linkers.
let linkRoutines (roots: string seq) : byte[] * Map<string, int> = Crypto.linkAll roots

/// The routines as a relocatable AOT module, for image linkers that work on modules
/// (`AotObject.linkStatic`, .rbo files): `roots` and every routine they reach, one `.text` unit per
/// routine (its code followed by its rip-relative constants), each 64-byte aligned in the module.
/// Calls between routines are `CallRel` relocations against the callee's name, so the linker keeps
/// the helpers a root needs and drops the rest. `crypto_*` names are exported; helpers are not.
/// The constants are 16-byte aligned relative to the routine start (legacy SSE operands require
/// it), so every unit carries `Align = 64` (fsc's routine alignment), which the linker honours.
let routinesModule (roots: string list) : AotObject.AotModule =
    let names = Crypto.closure roots
    let text = ResizeArray<byte>()
    let symbols = ResizeArray<AotObject.SymbolDef>()
    let relocs = ResizeArray<AotObject.SymbolReloc>()
    for name in names do
        while text.Count % 64 <> 0 do text.Add 0xCCuy
        let off = text.Count
        let code, calls = Crypto.assembleCached name
        text.AddRange code
        symbols.Add { Name = name; Section = ".text"; Offset = off; Size = code.Length; IsExported = name.StartsWith "crypto_"; IsNoAllocSysV = false; IsNoAllocSysVHelper = false; Align = 64 }
        for (pos, callee) in calls do
            // pos is the rel32 field of a one-byte-opcode call/jmp (E8 / E9)
            relocs.Add { Offset = off + pos - 1
                         Site = { Kind = BackendInterface.LongBranch; Pos = off + pos }
                         Kind = AotObject.CallRel
                         Symbol = callee
                         Addend = 0L }
    { AotObject.emptyModule Target.X64 with
        Text = text.ToArray()
        Symbols = symbols.ToArray()
        Relocations = relocs.ToArray() }

/// The JIT blob: every public routine, in executable memory, linked on first use.
let private jitBlob =
    lazy (
        let code, offsets = linkRoutines (routines |> List.map fst)
        let mem = Memory.allocateExecutable code.Length
        Memory.copyCode code mem
        int64 mem, offsets)

/// The absolute address of a routine in the JIT blob.
let jitAddress (name: string) : int64 =
    let baseAddr, offsets = jitBlob.Force()
    baseAddr + int64 offsets.[name]

// push/pop of the SysV caller-saved registers JIT code may keep values in: rsi rdi r8 r9 r10 r11
let private saveCallerSaved = [| 0x56uy; 0x57uy; 0x41uy; 0x50uy; 0x41uy; 0x51uy; 0x41uy; 0x52uy; 0x41uy; 0x53uy |]
let private restoreCallerSaved = [| 0x41uy; 0x5Buy; 0x41uy; 0x5Auy; 0x41uy; 0x59uy; 0x41uy; 0x58uy; 0x5Fuy; 0x5Euy |]
/// mov rax, rsp ; and rsp, -16 ; push rax ; push rax   ([rsp] = the unaligned rsp, rsp 16-aligned)
let private alignStack = [| 0x48uy; 0x89uy; 0xE0uy; 0x48uy; 0x83uy; 0xE4uy; 0xF0uy; 0x50uy; 0x50uy |]
/// pop rsp  (back to the unaligned rsp saved by alignStack)
let private unalignStack = [| 0x5Cuy |]
let private pushRax = [| 0x50uy |]
/// sub rsp, 8
let private subRsp8 = [| 0x48uy; 0x83uy; 0xECuy; 0x08uy |]
/// add rsp, imm8 (the stack arguments and their padding: at most a few words)
let private addRsp (n: int) =
    if n <= 0 || n > 127 then failwithf "crypto call: %d bytes of stack arguments" n
    [| 0x48uy; 0x83uy; 0xC4uy; byte n |]
/// pop rdi / rsi / rdx / rcx / r8 / r9
let private popArg =
    [| [| 0x5Fuy |]; [| 0x5Euy |]; [| 0x5Auy |]; [| 0x59uy |]; [| 0x41uy; 0x58uy |]; [| 0x41uy; 0x59uy |] |]

/// The SysV call of routine `name` with the given arguments. Result in RAX.
let sysvCall (a: InlineEmitArgs) (name: string) : S =
    if Target.current <> Target.X64 then
        failwithf "crypto builtin '%s' is x86-64 only (target is %A)" name Target.current
    let n = a.Args.Length
    match Map.tryFind name arityOf with
    | Some argc when argc <> n -> failwithf "crypto builtin '%s' expects %d argument(s), got %d" name argc n
    | _ -> ()
    let stackArgs = max 0 (n - 6)
    let pad = if stackArgs % 2 = 1 then 8 else 0
    let args = Array.ofList a.Args
    let target =
        match (CompileTarget.current ()).Link with
        | AotSymbolic -> CallExternalSym name
        | JitAbsolute -> CallAddr(jitAddress name)
    seqList [
        Instr saveCallerSaved
        Instr alignStack
        (if pad <> 0 then Instr subRsp8 else Nil)
        // Stack arguments first (the last one deepest), then the register arguments, all read before
        // any argument register is written.
        seqList [ for i in n - 1 .. -1 .. 0 -> seqList [ loadAtomTo a.Ctx args.[i] Reg.R0; Instr pushRax ] ]
        seqList [ for i in 0 .. min n 6 - 1 -> Instr popArg.[i] ]
        target
        (if stackArgs > 0 then Instr(addRsp (8 * stackArgs + pad)) else Nil)
        Instr unalignStack
        Instr restoreCallerSaved ]

let inlineBuiltins : InlineBuiltin list =
    [ for (name, _) in routines ->
        { Name = name; IsPrefix = false
          Emit = (fun a -> Some(sysvCall a name))
          EmitEffectOnly = (fun a -> Some(sysvCall a name))
          EmitBranch = (fun _ _ -> None)
          IsInlineOnly = (fun _ -> true)
          ReturnsScalarBool = false; AsciiPredicate = None; StringLitPredicate = None
          NeverSafepoints = true; Allocates = false
          CallSafepoint = (fun _ _ -> Some false) } ]

/// Raw arguments (pointers and lengths into caller memory) and a raw int result; opaque effects.
let facts : (string * PackBuiltinFacts) list =
    [ for (name, _) in routines ->
        name, { packBuiltinFactsOf SemanticDomains.MachineSemantics with Result = ResultIsNonRoot } ]

let pack : Backend.LanguagePack =
    { Backend.generic with
        Name = "crypto-x64"
        SourceInputs = [ "compiler/Crypto" ]
        BuiltinFacts = facts
        InlineBuiltins = inlineBuiltins }
