/// The machine-intrinsics pack (compiler/Machine): an encoding check for every builtin, a run of the
/// unprivileged ones through the F# front end (intrinsic stubs) against unmanaged memory, and the
/// refusal of x86-64-only builtins on another target.
module TestNative.MachineIntrinsicsTests

open System
open System.Runtime.InteropServices
open Js.IR
open Js.IR.Types
open Js.IR.CompileTarget
open Js.Asm

module HL = Js.IR.HighLang
module MI = Js.MachineBackend.Intrinsics

let private hex (s: string) =
    s.Split(' ', StringSplitOptions.RemoveEmptyEntries) |> Array.map (fun b -> Convert.ToByte(b, 16))

let private contains (code: byte[]) (pat: byte[]) =
    let mutable found = false
    let mutable i = 0
    while not found && i <= code.Length - pat.Length do
        let mutable j = 0
        while j < pat.Length && code.[i + j] = pat.[j] do j <- j + 1
        if j = pat.Length then found <- true
        i <- i + 1
    found

let private lit (n: int64) = HL.Lit(HL.LInt n)

let private lowBytes low =
    let code, _, _ =
        CompileTarget.withTarget { Arch = Target.current; Gc = GcPolicy.semispaceCheney; Link = JitAbsolute } (fun () ->
            LowCodeGen.compileProgramToBytesWithSitesAndFrameSizes
                (Backend.current ()) BuiltinRegistry.empty low false ValueNone)
    code

/// The native code of `main = name(args)`.
let private codeOf (name: string) (args: int64 list) : byte[] =
    let main = HL.semanticBuiltin SemanticDomains.MachineSemantics name (args |> List.map lit)
    let cps = Pipeline.compile { HL.Module.Main = main }
    LowerToLowIR.lowerProgram (Linearity.linearizeProgram cps) false false |> lowBytes

/// name, argument count, x86-64 byte sequences the code must contain (in order of appearance not
/// required). Encodings from the Intel SDM / AMD APM, written out independently of the pack.
let private encodings : (string * int * string list) list =
    [ "ptr_read8", 1, [ "0F B6 00" ]                    // movzx eax, byte [rax]
      "ptr_read16", 1, [ "0F B7 00" ]                   // movzx eax, word [rax]
      "ptr_read32", 1, [ "8B 00" ]                      // mov eax, [rax]
      "ptr_read64", 1, [ "48 8B 00" ]                   // mov rax, [rax]
      "ptr_write8", 2, [ "88 08" ]                      // mov [rax], cl
      "ptr_write16", 2, [ "66 89 08" ]                  // mov [rax], cx
      "ptr_write32", 2, [ "89 08" ]                     // mov [rax], ecx
      "ptr_write64", 2, [ "48 89 08" ]                  // mov [rax], rcx
      "ptr_read32_off", 2, [ "8B 80 08 10 00 00" ]     // mov eax, [rax+0x1008]
      "ptr_read32_idx", 4, [ "48 0F AF CA"; "8B 84 08 08 10 00 00" ] // scale 0x1018 needs a multiply
      "ptr_write32_off", 3, [ "89 90 08 10 00 00" ]
      "ptr_write32_idx", 5, [ "48 0F AF CA"; "89 94 08 08 10 00 00" ]
      "mem_copy_words", 3, [ "48 C1 E1 03"; "F3 A4" ]   // shl rcx, 3 ; rep movsb
      "mem_fill32", 3, [ "57 48 89 D7 F3 AB 5F" ]       // preserve rdi around rep stosd
      "cpu_or64", 2, [ "F0 48 09 01" ]                  // lock or [rcx], rax
      "struct_at", 1, []
      "port_in8", 1, [ "EC 0F B6 C0" ]                  // in al, dx ; movzx eax, al
      "port_in16", 1, [ "66 ED 0F B7 C0" ]              // in ax, dx ; movzx eax, ax
      "port_in32", 1, [ "ED" ]
      "port_out8", 2, [ "EE" ]
      "port_out16", 2, [ "66 EF" ]
      "port_out32", 2, [ "EF" ]
      "cpu_hlt", 0, [ "F4" ]
      "cpu_ud2", 0, [ "0F 0B" ]
      "cpu_sti", 0, [ "FB" ]
      "cpu_cli", 0, [ "FA" ]
      "cpu_pause", 0, [ "F3 90" ]
      "cpu_mfence", 0, [ "0F AE F0" ]
      "cpu_sfence", 0, [ "0F AE F8" ]
      "cpu_wbinvd", 0, [ "0F 09" ]
      "cpu_swapgs", 0, [ "0F 01 F8" ]
      "cpu_clflush", 1, [ "0F AE 38" ]                  // clflush [rax]
      "cpu_clflushopt", 1, [ "66 0F AE 38" ]
      "cpu_rdtsc", 0, [ "0F 31 48 C1 E2 20 48 09 D0" ]  // rdtsc ; shl rdx, 32 ; or rax, rdx
      "cpu_read_rsp", 0, [ "48 89 E0" ]
      "cpu_read_cs", 0, [ "48 8C C8" ]
      "cpu_read_flags", 0, [ "9C 58" ]                  // pushfq ; pop rax
      "cpu_read_rbp", 0, [ "48 89 E8" ]                 // mov rax, rbp
      "cpu_lidt", 1, [ "0F 01 18" ]
      "cpu_lgdt", 1, [ "0F 01 10" ]
      "cpu_ltr", 1, [ "0F 00 D8" ]
      "cpu_xchg64", 2, [ "48 87 01" ]                   // xchg [rcx], rax
      "cpu_cmpxchg64", 3, [ "F0 48 0F B1 11" ]          // lock cmpxchg [rcx], rdx
      "cpu_read_cr0", 0, [ "0F 20 C0" ]
      "cpu_read_cr3", 0, [ "0F 20 D8" ]
      "cpu_read_cr4", 0, [ "0F 20 E0" ]
      "cpu_write_cr0", 1, [ "0F 22 C0" ]
      "cpu_write_cr3", 1, [ "0F 22 D8" ]
      "cpu_write_cr4", 1, [ "0F 22 E0" ]
      "cpu_read_msr", 1, [ "0F 32 48 C1 E2 20 48 09 D0" ]
      "cpu_write_msr", 2, [ "48 89 C2 48 C1 EA 20 0F 30" ] // mov rdx, rax ; shr rdx, 32 ; wrmsr
      // push rbx ; xor ecx, ecx ; cpuid ; mov rax, rcx ; pop rbx
      "cpu_cpuid", 1, [ "53 31 C9 0F A2 48 89 C8 5B" ]
      // push rbx ; push rdx ; cpuid ; push rdx ; mov rdx, [rsp+8] ; mov [rdx], eax ; mov [rdx+4], ebx ;
      // mov [rdx+8], ecx ; pop rcx ; mov [rdx+12], ecx ; add rsp, 8 ; pop rbx
      "cpu_cpuid_regs", 3, [ "53 52 0F A2 52 48 8B 54 24 08 89 02 89 5A 04 89 4A 08 59 89 4A 0C 48 83 C4 08 5B" ]
      // push rax ; mov rax, rsp ; vmxon [rax] ; pop rcx ; setbe al ; movzx eax, al
      "cpu_vmxon", 1, [ "50 48 89 E0 F3 0F C7 30 59 0F 96 C0 0F B6 C0" ]
      "cpu_vmptrld", 1, [ "50 48 89 E0 0F C7 30 59 0F 96 C0" ]
      "cpu_vmclear", 1, [ "50 48 89 E0 66 0F C7 30 59 0F 96 C0" ]
      "cpu_vmwrite", 2, [ "0F 79 C1 0F 96 C0" ]         // vmwrite rax(field), rcx(value)
      "cpu_vmread", 1, [ "0F 78 C8" ]                   // vmread rax, rcx(field)
      "cpu_vmlaunch", 0, [ "0F 01 C2 B8 01 00 00 00" ]
      "cpu_vmresume", 0, [ "0F 01 C3 B8 01 00 00 00" ]
      "cpu_invept", 2, [ "66 0F 38 80 01 0F 96 C0" ]    // invept rax, [rcx]
      // guest R15 loaded from and stored to [save+0x78]; guest RCX loaded last; vmrun
      "cpu_vmrun_regs", 2, [ "4C 8B 79 78"; "48 8B 49 08 0F 01 D8"; "4C 89 78 78" ]
      "cpu_vmrun", 1, [ "0F 01 D8"; "4C 89 78 78" ]
      "cpu_vmload", 1, [ "0F 01 DA" ]
      "cpu_vmsave", 1, [ "0F 01 DB" ]
      "cpu_clgi", 0, [ "0F 01 DD" ]
      "cpu_stgi", 0, [ "0F 01 DC" ] ]

open Js.IR.LowIR

let private fusedAccessChecks () =
    let i n = VReg.stated n ValueKind.Int
    let addr n = VReg.stated n ValueKind.RawAddr
    let compile body = lowBytes { Functions = []; Main = body }
    let atIndex tail =
        LetPrim(i 0, LowOp(IMul W64), [Lit 3L; Lit 4L],
            LetPrim(addr 1, LowOp(IAdd W64), [Lit 4096L; Vreg(i 0)],
                LetPtrAdd(addr 2, Vreg(addr 1), Lit -16L, tail)))
    let write tail =
        LetPrim(i 3, semanticLowBuiltin SemanticDomains.MachineSemantics "ptr_write32",
                [Vreg(addr 2); Lit 42L], tail)
    let read = compile (atIndex (LetLoad(i 3, W64, Vreg(addr 2), Return(Vreg(i 3)))))
    let dead = compile (atIndex (write (Return(Lit 7L))))
    let kept = compile (atIndex (write (Return(Vreg(i 3)))))
    let shared = compile (atIndex (write (Return(Vreg(addr 2)))))
    let store = hex "89 54 88 F0"   // mov [rax+rcx*4-16],edx
    if contains read (hex "48 8B 44 88 F0")
       && contains dead store && not (contains dead (hex "89 54 88 F0 48 31 C0"))
       && contains kept (hex "89 54 88 F0 48 31 C0")
       && not (contains shared store) then
        printfn "  PASS: folded ALU/load and effectful native write; shared address kept"
        0
    else
        printfn "  FAIL: folded memory operands or write-result liveness"
        1

let private addressingChecks () =
    let scaledRead = codeOf "ptr_read32_idx" [0x1000L; -16L; 3L; 8L]
    let scaledWrite = codeOf "ptr_write32_idx" [0x1000L; 124L; 5L; 4L; 42L]
    if contains scaledRead (hex "8B 44 C8 F0") && contains scaledWrite (hex "89 54 88 7C")
       && not (contains scaledRead (hex "48 0F AF CA") || contains scaledWrite (hex "48 0F AF CA")) then
        printfn "  PASS: scaled read/write use signed displacement and index without a multiply"
        0
    else
        printfn "  FAIL: scaled read/write addressing"
        1

let private encodingChecks () =
    let mutable failures = 0
    let covered = encodings |> List.map (fun (n, _, _) -> n) |> Set.ofList
    for name in MI.names do
        if not (covered.Contains name) then
            printfn "  FAIL: no encoding check for machine intrinsic %s" name
            failures <- failures + 1
    for (name, argc, pats) in encodings do
        try
            let code = codeOf name (List.init argc (fun i -> 0x1000L + int64 i * 8L))
            let missing = pats |> List.filter (fun p -> not (contains code (hex p)))
            if missing.IsEmpty then printfn "  PASS: encoding %s" name
            else
                printfn "  FAIL: encoding %s: missing [%s] in %s" name (String.concat "; " missing)
                    (code |> Array.map (sprintf "%02X") |> String.concat " ")
                failures <- failures + 1
        with ex ->
            printfn "  FAIL: encoding %s: %s" name (ex.Message.Split('\n').[0])
            failures <- failures + 1
    failures

/// The unprivileged intrinsics, run through intrinsic stubs. `main` returns a bit set of failed checks.
let private runSource =
    String.concat "\n"
        [ "module MachineRun"
          "type CompilerIntrinsicAttribute(name: string) ="
          "    inherit System.Attribute()"
          "[<CompilerIntrinsic(\"ptr_read8\")>]"
          "let ptrRead8 (a: int64) : int = 0"
          "[<CompilerIntrinsic(\"ptr_read16\")>]"
          "let ptrRead16 (a: int64) : int = 0"
          "[<CompilerIntrinsic(\"ptr_read32\")>]"
          "let ptrRead32 (a: int64) : int = 0"
          "[<CompilerIntrinsic(\"ptr_read32\")>]"
          "let ptrRead32U (a: int64) : uint32 = 0u"
          "[<CompilerIntrinsic(\"ptr_read64\")>]"
          "let ptrRead64 (a: int64) : int64 = 0L"
          "[<CompilerIntrinsic(\"ptr_write8\")>]"
          "let ptrWrite8 (a: int64) (v: int) : unit = ()"
          "[<CompilerIntrinsic(\"ptr_write16\")>]"
          "let ptrWrite16 (a: int64) (v: int) : unit = ()"
          "[<CompilerIntrinsic(\"ptr_write32\")>]"
          "let ptrWrite32 (a: int64) (v: int) : unit = ()"
          "[<CompilerIntrinsic(\"ptr_write64\")>]"
          "let ptrWrite64 (a: int64) (v: int64) : unit = ()"
          "[<CompilerIntrinsic(\"ptr_read32_off\")>]"
          "let ptrRead32Off (b: int64) (o: int64) : int = 0"
          "[<CompilerIntrinsic(\"ptr_read32_idx\")>]"
          "let ptrRead32Idx (b: int64) (o: int64) (i: int64) (s: int64) : int = 0"
          "[<CompilerIntrinsic(\"ptr_write32_off\")>]"
          "let ptrWrite32Off (b: int64) (o: int64) (v: int) : unit = ()"
          "[<CompilerIntrinsic(\"ptr_write32_idx\")>]"
          "let ptrWrite32Idx (b: int64) (o: int64) (i: int64) (s: int64) (v: int) : unit = ()"
          "[<CompilerIntrinsic(\"mem_copy_words\")>]"
          "let memCopyWords (d: int64) (s: int64) (n: int64) : unit = ()"
          "[<CompilerIntrinsic(\"cpu_xchg64\")>]"
          "let cpuXchg64 (a: int64) (v: int64) : int64 = 0L"
          "[<CompilerIntrinsic(\"cpu_cmpxchg64\")>]"
          "let cpuCmpxchg64 (a: int64) (e: int64) (d: int64) : int64 = 0L"
          "[<CompilerIntrinsic(\"cpu_rdtsc\")>]"
          "let cpuRdtsc () : int64 = 0L"
          "[<CompilerIntrinsic(\"cpu_cpuid\")>]"
          "let cpuCpuid (leaf: int) : int = 0"
          "[<CompilerIntrinsic(\"cpu_read_cs\")>]"
          "let cpuReadCs () : int64 = 0L"
          "[<CompilerIntrinsic(\"cpu_cpuid_regs\")>]"
          "let cpuCpuidRegs (leaf: int) (sub: int) (dst: int64) : int = 0"
          "[<CompilerIntrinsic(\"cpu_read_flags\")>]"
          "let cpuReadFlags () : int64 = 0L"
          "[<CompilerIntrinsic(\"cpu_read_rbp\")>]"
          "let cpuReadRbp () : int64 = 0L"
          "[<CompilerIntrinsic(\"cpu_read_rsp\")>]"
          "let cpuReadRsp () : int64 = 0L"
          "[<CompilerIntrinsic(\"cpu_pause\")>]"
          "let cpuPause () : unit = ()"
          "[<CompilerIntrinsic(\"cpu_mfence\")>]"
          "let cpuMfence () : unit = ()"
          "[<CompilerIntrinsic(\"cpu_sfence\")>]"
          "let cpuSfence () : unit = ()"
          "[<CompilerIntrinsic(\"cpu_clflush\")>]"
          "let cpuClflush (a: int64) : unit = ()"
          "[<CompilerIntrinsic(\"struct_at\")>]"
          "let structAtRaw (a: int64) : int64 = 0L"
          "let check (bit: int) (ok: bool) = if ok then 0L else (1L <<< bit)"
          "let main (b: int64) : int64 ="
          "    ptrWrite64 b 0x1122334455667788L"
          "    ptrWrite8 (b + 8L) 0x1FF"                          // low byte only
          "    ptrWrite16 (b + 10L) 0x12345"                      // low 16 bits only
          "    ptrWrite32 (b + 12L) (-1)"
          "    let mutable fails = 0L"
          "    fails <- fails ||| check 0 (ptrRead64 b = 0x1122334455667788L)"
          "    fails <- fails ||| check 1 (ptrRead8 (b + 8L) = 0xFF)"            // zero-extended
          "    fails <- fails ||| check 2 (ptrRead16 (b + 10L) = 0x2345)"
          "    fails <- fails ||| check 3 (ptrRead32 (b + 12L) = -1)"            // int: the bit pattern
          "    fails <- fails ||| check 4 (ptrRead32U (b + 12L) = 0xFFFFFFFFu)"
          "    fails <- fails ||| check 5 (ptrRead8 (b + 9L) = 0)"               // the byte write stayed one byte
          "    fails <- fails ||| check 6 (ptrRead32Off b 4L = 0x11223344)"
          "    ptrWrite32Off b 16L 77"
          "    ptrWrite32Idx b 20L 3L 4L 99"                                     // b + 20 + 12 = b + 32
          "    fails <- fails ||| check 7 (ptrRead32 (b + 16L) = 77 && ptrRead32Idx b 20L 3L 4L = 99 && ptrRead32 (b + 32L) = 99)"
          "    memCopyWords (b + 64L) b 3L"
          "    fails <- fails ||| check 8 (ptrRead64 (b + 64L) = ptrRead64 b && ptrRead64 (b + 72L) = ptrRead64 (b + 8L) && ptrRead64 (b + 80L) = ptrRead64 (b + 16L) && ptrRead64 (b + 88L) = 0L)"
          "    ptrWrite64 (b + 128L) 5L"
          "    let old = cpuXchg64 (b + 128L) 6L"
          "    fails <- fails ||| check 9 (old = 5L && ptrRead64 (b + 128L) = 6L)"
          "    let seen = cpuCmpxchg64 (b + 128L) 6L 7L"
          "    let miss = cpuCmpxchg64 (b + 128L) 6L 8L"
          "    fails <- fails ||| check 10 (seen = 6L && miss = 7L && ptrRead64 (b + 128L) = 7L)"
          "    let t0 = cpuRdtsc ()"
          "    cpuPause (); cpuMfence (); cpuSfence (); cpuClflush b"
          "    let t1 = cpuRdtsc ()"
          "    fails <- fails ||| check 11 (t0 > 0L && t1 >= t0)"
          "    let vendor = cpuCpuid 0"                           // ECX of leaf 0: \"ntel\" or \"cAMD\"
          "    fails <- fails ||| check 12 (vendor = 0x6C65746E || vendor = 0x444D4163)"
          "    fails <- fails ||| check 13 (cpuReadCs () &&& 3L = 3L)"         // user mode: RPL 3
          "    let sp = cpuReadRsp ()"
          "    fails <- fails ||| check 14 (sp <> 0L && sp &&& 7L = 0L)"
          "    fails <- fails ||| check 15 (structAtRaw (b + 40L) = b + 40L)"
          "    let maxLeaf = cpuCpuidRegs 0 0 (b + 256L)"       // EBX EDX ECX of leaf 0 = the vendor string
          "    fails <- fails ||| check 16 (maxLeaf = ptrRead32 (b + 256L) && maxLeaf > 0 && ptrRead32 (b + 264L) = vendor && (ptrRead32 (b + 260L) = 0x756E6547 || ptrRead32 (b + 260L) = 0x68747541))"
          "    let fl = cpuReadFlags ()"                           // bit 1 is always set; IF (bit 9) in user mode
          "    fails <- fails ||| check 17 (fl &&& 2L = 2L && fl &&& 0x200L = 0x200L)"
          "    let fp = cpuReadRbp ()"                             // a frame pointer above the stack pointer
          "    fails <- fails ||| check 18 (fp &&& 7L = 0L && fp > sp - 65536L && fp < sp + 1048576L && ptrRead64 (fp + 8L) <> 0L)"
          // A CAS increment loop (the shape of the OS layer's kCas64 retry loops): 1000 steps.
          "    ptrWrite64 (b + 136L) 0L"
          "    let mutable steps = 0"
          "    let mutable misses = 0"
          "    while steps < 1000 do"
          "        let cur = ptrRead64 (b + 136L)"
          "        if cpuCmpxchg64 (b + 136L) cur (cur + 3L) = cur then steps <- steps + 1 else misses <- misses + 1"
          "    fails <- fails ||| check 19 (ptrRead64 (b + 136L) = 3000L && misses = 0 && cpuCmpxchg64 (b + 136L) 2999L 0L = 3000L)"
          "    fails"
          "" ]

let private runChecks () =
    let size = 4096un
    let buf = NativeMemory.AlignedAlloc(size, 64un)
    try
        NativeMemory.Clear(buf, size)
        let addr = int64 (NativeInterop.NativePtr.toNativeInt (NativeInterop.NativePtr.ofVoidPtr<byte> buf))
        try
            let fails = FrontendNativeTests.runSource "machine" runSource addr
            if fails = 0L then
                printfn "  PASS: machine intrinsics run (ptr*, _off/_idx, mem_copy_words, xchg64, cmpxchg64 (hit, miss, 1000-step CAS loop), rdtsc, cpuid, cpuid_regs, read_cs/rsp/rbp/flags, fences, clflush, struct_at)"
                0
            else
                printfn "  FAIL: machine intrinsics run: failed checks bit set 0x%x" fails
                1
        with ex ->
            printfn "  FAIL: machine intrinsics run: %s" (ex.Message.Split('\n').[0])
            1
    finally
        NativeMemory.AlignedFree buf

let private targetChecks () =
    // x86-64-only entries refuse another target before they look at their arguments; the
    // portable ones are written with target-neutral Masm.
    let saved = Target.current
    try
        Target.current <- Target.Arm64
        let refused =
            MI.entries
            |> List.filter (fun e -> not e.Portable)
            |> List.forall (fun e ->
                try e.Emit Unchecked.defaultof<_> |> ignore; false
                with ex -> ex.Message.Contains "x86-64 only")
        let portable = MI.entries |> List.filter _.Portable |> List.map _.Name
        if refused && portable.Length = 21 then
            printfn "  PASS: x86-64-only intrinsics refuse arm64 (%d portable)" portable.Length
            0
        else
            printfn "  FAIL: target checks: refused=%b portable=%A" refused portable
            1
    finally
        Target.current <- saved

let runAll () : int =
    printfn "\n  Machine intrinsics pack"
    Backend.install Js.MachineBackend.Pack.pack
    if Target.host <> Target.X64 then
        printfn "  SKIP: x86-64 encodings and runs (host is %A)" Target.host
        targetChecks ()
    else
        encodingChecks () + addressingChecks () + fusedAccessChecks () + runChecks () + targetChecks ()
