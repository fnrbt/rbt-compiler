/// Machine intrinsics: raw memory access, x86 port I/O and x86-64 CPU instructions as inline
/// builtins, for freestanding code (kernels, drivers, hypervisors, bare-metal tools).
///
/// A source reaches them through intrinsic stubs (`[<CompilerIntrinsic("ptr_read32")>]`, see the F#
/// front end's `tryIntrinsicBuiltin`) or through HighLang `SemanticBuiltin(MachineSemantics, ...)`.
/// The names and semantics are those of the fsc compiler's prelude, so fsc sources keep their meaning.
///
/// Contract of every entry (JitConvention's inline-builtin contract):
///   * arguments are loaded into the inline scratch registers R0/R1/R2 only (RAX/RCX/RDX on x64);
///   * the result is the full 64-bit RAX (writes and other effects leave 0);
///   * any other register an instruction clobbers is saved and restored around it (CPUID: RBX;
///     rep movs: RSI/RDI; VMRUN: every register but RAX/RCX/RDX/RSP);
///   * every entry is opaque to the optimizer: never CSE'd, never dropped (a read of a device
///     register is an effect), never a safepoint, never allocates.
///
/// The ptr_* family and mem_copy_words are written with target-neutral Masm operations and work on
/// every target. Everything else emits x86-64 machine code and is refused on another target.
module Js.MachineBackend.Intrinsics

open Js.IR
open Js.IR.LowCodeGen
open Js.Asm
open Js.Asm.StructuredAsm
open Js.Asm.Machine

module HC = Js.IR.HeapCodegen

let private rax, rcx, rdx = Reg.R0, Reg.R1, Reg.R2

let private requireX64 (name: string) =
    if Target.current <> Target.X64 then
        failwithf "machine intrinsic '%s' is x86-64 only (target is %A)" name Target.current

// ----------------------------------------------------------------------------
// x86-64 encodings (fixed registers, as in fsc's X64Codec)
// ----------------------------------------------------------------------------
module X64 =
    let hlt = [| 0xF4uy |]
    let ud2 = [| 0x0Fuy; 0x0Buy |]
    let sti = [| 0xFBuy |]
    let cli = [| 0xFAuy |]
    let pause = [| 0xF3uy; 0x90uy |]
    let mfence = [| 0x0Fuy; 0xAEuy; 0xF0uy |]
    let sfence = [| 0x0Fuy; 0xAEuy; 0xF8uy |]
    let wbinvd = [| 0x0Fuy; 0x09uy |]
    /// clflush [rax]
    let clflushRax = [| 0x0Fuy; 0xAEuy; 0x38uy |]
    /// clflushopt [rax]
    let clflushoptRax = [| 0x66uy; 0x0Fuy; 0xAEuy; 0x38uy |]
    let rdtsc = [| 0x0Fuy; 0x31uy |]
    /// shl rdx, 32 ; or rax, rdx  (EDX:EAX -> RAX)
    let combineEdxEax = [| 0x48uy; 0xC1uy; 0xE2uy; 0x20uy; 0x48uy; 0x09uy; 0xD0uy |]
    /// mov rax, rsp
    let movRaxRsp = [| 0x48uy; 0x89uy; 0xE0uy |]
    /// pushfq ; pop rax
    let readFlags = [| 0x9Cuy; 0x58uy |]
    /// mov rax, rbp
    let movRaxRbp = [| 0x48uy; 0x89uy; 0xE8uy |]
    /// CPUID with EAX = leaf, ECX = subleaf, RDX = destination; stores EAX, EBX, ECX, EDX as four
    /// dwords at the destination and leaves EAX (zero-extended) in RAX. RBX is preserved:
    ///   push rbx ; push rdx ; cpuid ; push rdx ; mov rdx, [rsp+8] ; mov [rdx], eax ;
    ///   mov [rdx+4], ebx ; mov [rdx+8], ecx ; pop rcx ; mov [rdx+12], ecx ; add rsp, 8 ; pop rbx
    let cpuidRegs =
        [| 0x53uy; 0x52uy; 0x0Fuy; 0xA2uy; 0x52uy; 0x48uy; 0x8Buy; 0x54uy; 0x24uy; 0x08uy
           0x89uy; 0x02uy; 0x89uy; 0x5Auy; 0x04uy; 0x89uy; 0x4Auy; 0x08uy; 0x59uy; 0x89uy; 0x4Auy; 0x0Cuy
           0x48uy; 0x83uy; 0xC4uy; 0x08uy; 0x5Buy |]
    /// mov rax, cs
    let movRaxCs = [| 0x48uy; 0x8Cuy; 0xC8uy |]
    /// lidt [rax] / lgdt [rax]
    let lidtRax = [| 0x0Fuy; 0x01uy; 0x18uy |]
    let lgdtRax = [| 0x0Fuy; 0x01uy; 0x10uy |]
    /// ltr ax
    let ltrAx = [| 0x0Fuy; 0x00uy; 0xD8uy |]
    let swapgs = [| 0x0Fuy; 0x01uy; 0xF8uy |]
    /// xchg [rcx], rax
    let xchgRcxMemRax = [| 0x48uy; 0x87uy; 0x01uy |]
    /// lock cmpxchg [rcx], rdx  (rax = expected; old value -> rax)
    let lockCmpxchgRcxMemRdx = [| 0xF0uy; 0x48uy; 0x0Fuy; 0xB1uy; 0x11uy |]
    /// mov rax, cr0 / cr3 / cr4 ; mov cr0 / cr3 / cr4, rax
    let movRaxCr0 = [| 0x0Fuy; 0x20uy; 0xC0uy |]
    let movRaxCr3 = [| 0x0Fuy; 0x20uy; 0xD8uy |]
    let movRaxCr4 = [| 0x0Fuy; 0x20uy; 0xE0uy |]
    let movCr0Rax = [| 0x0Fuy; 0x22uy; 0xC0uy |]
    let movCr3Rax = [| 0x0Fuy; 0x22uy; 0xD8uy |]
    let movCr4Rax = [| 0x0Fuy; 0x22uy; 0xE0uy |]
    let rdmsr = [| 0x0Fuy; 0x32uy |]
    let wrmsr = [| 0x0Fuy; 0x30uy |]
    /// mov rdx, rax ; shr rdx, 32  (RAX -> EDX:EAX)
    let splitRaxToEdx = [| 0x48uy; 0x89uy; 0xC2uy; 0x48uy; 0xC1uy; 0xEAuy; 0x20uy |]
    let cpuid = [| 0x0Fuy; 0xA2uy |]
    let pushRbx = [| 0x53uy |]
    let popRbx = [| 0x5Buy |]
    /// xor ecx, ecx
    let xorEcxEcx = [| 0x31uy; 0xC9uy |]
    /// mov rax, rcx
    let movRaxRcx = [| 0x48uy; 0x89uy; 0xC8uy |]
    // port I/O: port in DX, data in AL/AX/EAX
    let inAlDx = [| 0xECuy |]
    let inAxDx = [| 0x66uy; 0xEDuy |]
    let inEaxDx = [| 0xEDuy |]
    let outDxAl = [| 0xEEuy |]
    let outDxAx = [| 0x66uy; 0xEFuy |]
    let outDxEax = [| 0xEFuy |]
    /// movzx eax, al / movzx eax, ax
    let movzxEaxAl = [| 0x0Fuy; 0xB6uy; 0xC0uy |]
    let movzxEaxAx = [| 0x0Fuy; 0xB7uy; 0xC0uy |]
    // VMX (memory operands are [rax])
    let vmxonRax = [| 0xF3uy; 0x0Fuy; 0xC7uy; 0x30uy |]
    let vmptrldRax = [| 0x0Fuy; 0xC7uy; 0x30uy |]
    let vmclearRax = [| 0x66uy; 0x0Fuy; 0xC7uy; 0x30uy |]
    /// vmwrite rax, rcx  (VMWRITE r64, r/m64: field = reg operand RAX, value = r/m operand RCX)
    let vmwriteRaxRcx = [| 0x0Fuy; 0x79uy; 0xC1uy |]
    /// vmread rax, rcx  (VMREAD r/m64, r64: field = reg operand RCX -> r/m operand RAX)
    let vmreadRaxRcx = [| 0x0Fuy; 0x78uy; 0xC8uy |]
    let vmlaunch = [| 0x0Fuy; 0x01uy; 0xC2uy |]
    let vmresume = [| 0x0Fuy; 0x01uy; 0xC3uy |]
    /// invept rax, [rcx]
    let inveptRaxRcxMem = [| 0x66uy; 0x0Fuy; 0x38uy; 0x80uy; 0x01uy |]
    /// push rax ; mov rax, rsp   (an m64 operand holding RAX, addressed through RAX)
    let pushRaxAsOperand = [| 0x50uy; 0x48uy; 0x89uy; 0xE0uy |]
    /// pop rcx  (drop it again)
    let popRcx = [| 0x59uy |]
    /// VMfail status: setbe al ; movzx eax, al  -> 1 if CF (VMfailInvalid) or ZF (VMfailValid), else 0
    let vmFailStatus = [| 0x0Fuy; 0x96uy; 0xC0uy; 0x0Fuy; 0xB6uy; 0xC0uy |]
    /// mov eax, 1
    let movEax1 = [| 0xB8uy; 0x01uy; 0x00uy; 0x00uy; 0x00uy |]
    // SVM (operand rax)
    let vmrun = [| 0x0Fuy; 0x01uy; 0xD8uy |]
    let vmload = [| 0x0Fuy; 0x01uy; 0xDAuy |]
    let vmsave = [| 0x0Fuy; 0x01uy; 0xDBuy |]
    let clgi = [| 0x0Fuy; 0x01uy; 0xDDuy |]
    let stgi = [| 0x0Fuy; 0x01uy; 0xDCuy |]

    /// Registers VMRUN can leave holding guest values: everything but RAX (the VMCB address,
    /// restored by #VMEXIT), RSP (host-saved) and the inline scratch RCX/RDX.
    let vmrunSaved = [ Reg.R3; Reg.FP; Reg.R6; Reg.R7; Reg.R8; Reg.R9; Reg.R10; Reg.R11; Reg.R12; Reg.R13; Reg.R14; Reg.R15 ]

    /// The guest-GPR save area (16 x 8 bytes, [0]=RAX [8]=RCX [16]=RDX [24]=RBX [32]=RSP [40]=RBP
    /// [48]=RSI [56]=RDI [64..120]=R8..R15): which register is stored at which offset after #VMEXIT.
    /// Guest RAX/RSP live in the VMCB and are not stored.
    let vmexitStores =
        [ Reg.R1, 8; Reg.R2, 16; Reg.R3, 24; Reg.FP, 40; Reg.R6, 48; Reg.R7, 56
          Reg.R8, 64; Reg.R9, 72; Reg.R10, 80; Reg.R11, 88; Reg.R12, 96; Reg.R13, 104; Reg.R14, 112; Reg.R15, 120 ]

// ----------------------------------------------------------------------------
// Entries
// ----------------------------------------------------------------------------

/// The names provided, in one place (the pack's facts and the tests read it).
type Entry = {
    Name: string
    /// Emits the code, given the call's arguments. Result in R0.
    Emit: InlineEmitArgs -> S
    /// A zero-result operation can omit materializing zero when only the effect is used.
    Effect: (InlineEmitArgs -> S) option
    RawMemory: BuiltinMetadata.RawMemoryAccess option
    /// Written with target-neutral Masm (works on every target).
    Portable: bool
}

let private zero = Instr(HC.Mc.xorR rax rax)

let private argsTo (a: InlineEmitArgs) (regs: Reg list) =
    if a.Args.Length <> regs.Length then
        failwithf "machine intrinsic '%s' expects %d argument(s), got %d" a.Name regs.Length a.Args.Length
    List.zip a.Args regs |> List.map (fun (atom, r) -> loadAtomTo a.Ctx atom r) |> seqList

let private bytes (b: byte[]) = Instr b

let private portable name emit =
    { Name = name; Portable = true; Emit = emit; Effect = None; RawMemory = None }

let private x64 name (emit: InlineEmitArgs -> S) =
    { portable name (fun a -> requireX64 name; emit a) with Portable = false }

let private writes entry =
    { entry with Effect = Some entry.Emit; Emit = fun a -> seqList [ entry.Emit a; zero ] }

let private memory access entry = { entry with RawMemory = Some access }

/// No argument: one instruction, result 0.
let private simple name (code: byte[]) =
    x64 name (fun a -> seqList [ argsTo a []; bytes code ]) |> writes

/// One argument in RAX: one instruction, result 0.
let private onRax name (code: byte[]) =
    x64 name (fun a -> seqList [ argsTo a [ rax ]; bytes code ]) |> writes

/// No argument: the instruction leaves the result in RAX.
let private reads name (code: byte[]) =
    x64 name (fun a -> seqList [ argsTo a []; bytes code ])

let private irWidth = function
    | W8 -> Types.W8 | W16 -> Types.W16 | W32 -> Types.W32 | W64 -> Types.W64

let private ptrRead name (w: Width) =
    portable name (fun a -> seqList [ argsTo a [ rax ]; Instr(Masm.load w false rax (Mem.at rax 0)) ])
    |> memory (BuiltinMetadata.RawRead(irWidth w))

let private ptrWrite name (w: Width) =
    portable name (fun a -> seqList [ argsTo a [ rax; rcx ]; Instr(Masm.store w (Mem.at rax 0) rcx) ])
    |> writes
    |> memory (BuiltinMetadata.RawWrite(irWidth w))

/// Both _off and _idx use base + displacement + index * scale. When the
/// displacement or scale isn't encodable, compute just that part in scratch.
let private indexed32 (a: InlineEmitArgs) write indexed =
    let access b off index value =
        let address, prep =
            match off, index with
            | LowIR.Lit d, None when int64 (int32 d) = d ->
                Mem.at rax (int d), Nil
            | _, None ->
                Mem.idx rax rcx 1 0, loadAtomTo a.Ctx off rcx
            | _, Some(i, scale) ->
                let multiplier, product =
                    match scale with
                    | LowIR.Lit ((1L | 2L | 4L | 8L) as n) -> int n, Nil
                    | _ -> 1, seqList [ loadAtomTo a.Ctx scale rdx; Instr(Masm.alu Mul W64 rcx rcx (Rg rdx)) ]
                let disp, adjust =
                    match off with
                    | LowIR.Lit d when int64 (int32 d) = d -> int d, Nil
                    | _ -> 0, seqList [ loadAtomTo a.Ctx off rdx; Instr(HC.Mc.add rax rdx) ]
                Mem.idx rax rcx multiplier disp, seqList [ loadAtomTo a.Ctx i rcx; product; adjust ]
        seqList [
            loadAtomTo a.Ctx b rax
            prep
            match value with
            | None -> Instr(Masm.load W32 false rax address)
            | Some v -> seqList [ loadAtomTo a.Ctx v rdx; Instr(Masm.store W32 address rdx) ]
        ]
    match write, indexed, a.Args with
    | false, false, [b; off] -> access b off None None
    | true, false, [b; off; v] -> access b off None (Some v)
    | false, true, [b; off; i; scale] -> access b off (Some(i, scale)) None
    | true, true, [b; off; i; scale; v] -> access b off (Some(i, scale)) (Some v)
    | _ -> failwithf "machine intrinsic '%s': invalid argument count %d" a.Name a.Args.Length

/// VMX instruction on an m64 operand that holds the argument (a physical address): result 1 on
/// VMfail (CF or ZF set), 0 on success.
let private vmxOnPointer name (code: byte[]) =
    x64 name (fun a ->
        seqList [ argsTo a [ rax ]; bytes X64.pushRaxAsOperand; bytes code; bytes X64.popRcx; bytes X64.vmFailStatus ])

/// SVM VMRUN with guest GPR save/restore through `saveArea` (see X64.vmexitStores): every guest GPR
/// but RAX/RSP (which live in the VMCB) is loaded from the save area before VMRUN and stored back
/// after #VMEXIT. Every host register the allocator may use is preserved across it. (fsc loaded only
/// guest RSI/RDI; this is a full GPR world switch.)
let private vmrunWith (a: InlineEmitArgs) (loadSave: S) (loadVmcb: S) =
    seqList [
        Instr(Masm.push X64.vmrunSaved)
        // Arguments are loaded while FP (spill slots) and the argument registers are intact.
        loadSave
        Instr(Masm.push [ rax ])                       // [rsp] = save area
        loadVmcb                                       // rax = VMCB
        Instr(HC.Mc.ld64 rcx Reg.SP 0)
        // Every guest GPR but RAX/RSP (those live in the VMCB) from the save area; RCX last.
        seqList [ for (r, off) in X64.vmexitStores do if r <> rcx then Instr(HC.Mc.ld64 r rcx off) ]
        Instr(HC.Mc.ld64 rcx rcx 8)
        bytes X64.vmrun
        Instr(Masm.push [ rax ])                       // VMCB
        Instr(HC.Mc.ld64 rax Reg.SP 8)                 // save area
        seqList [ for (r, off) in X64.vmexitStores -> Instr(HC.Mc.st64 rax off r) ]
        Instr(Masm.pop [ rax ])
        Instr(Masm.adjustSp 8)                         // drop the save area pointer
        Instr(Masm.pop X64.vmrunSaved) ]

let entries : Entry list =
    [ // ---- raw memory (portable) ----
      ptrRead "ptr_read8" W8
      ptrRead "ptr_read16" W16
      ptrRead "ptr_read32" W32
      ptrRead "ptr_read64" W64
      ptrWrite "ptr_write8" W8
      ptrWrite "ptr_write16" W16
      ptrWrite "ptr_write32" W32
      ptrWrite "ptr_write64" W64
      portable "ptr_read32_off" (fun a -> indexed32 a false false)
      portable "ptr_read32_idx" (fun a -> indexed32 a false true)
      portable "ptr_write32_off" (fun a -> indexed32 a true false) |> writes
      portable "ptr_write32_idx" (fun a -> indexed32 a true true) |> writes
      // mem_copy_words(dst, src, nWords): nWords 8-byte words, forward.
      portable "mem_copy_words" (fun a ->
          // Masm.copyBytes saves and restores whatever string registers it borrows (x64: RDI/RSI).
          seqList [
              argsTo a [ rax; rdx; rcx ]
              Instr(HC.Mc.shlImm rcx 3)
              Instr(Masm.copyBytes rax rdx rcx) ]) |> writes
      // Preserve the allocator's RDI. The native ABI keeps DF clear, including
      // on interrupts; never set it for a memory operation.
      portable "mem_fill32" (fun a ->
          match Target.current with
          | Target.X64 ->
              seqList [ argsTo a [ rdx; rax; rcx ]
                        // push rdi; mov rdi,rdx; rep stosd; pop rdi
                        bytes [| 0x57uy; 0x48uy; 0x89uy; 0xD7uy; 0xF3uy; 0xABuy; 0x5Fuy |] ]
          | Target.Arm64 ->
              // rdx=X2 (dst), rax=X8 (val), rcx=X3 (count)
              let code =
                  [| Arm64Asm.cbz true 3 20
                     Arm64Asm.ldstUImm Arm64Asm.LdSt.Store 4 8 2 0
                     Arm64Asm.addImm true 2 2 4
                     Arm64Asm.subsImm true 3 3 1
                     Arm64Asm.bcond Arm64Asm.Cond.NE (-12) |]
                  |> Array.collect Arm64Asm.word
              seqList [ argsTo a [ rdx; rax; rcx ]; bytes code ]
          | other -> failwithf "machine intrinsic 'mem_fill32' is not supported on %A" other) |> writes
      portable "cpu_or64" (fun a ->
          match Target.current with
          | Target.X64 ->
              // lock or [rcx],rax
              seqList [ argsTo a [ rcx; rax ]; bytes [| 0xF0uy; 0x48uy; 0x09uy; 0x01uy |] ]
          | Target.Arm64 ->
              // rcx=X3 (addr), rax=X8 (mask); ARMv8.0 LL/SC using X15/X16 scratch
              let code =
                  [| Arm64Asm.ldaxr 8 15 3
                     Arm64Asm.orrReg true 15 15 8
                     Arm64Asm.stlxr 8 16 15 3
                     Arm64Asm.cbnz false 16 (-12) |]
                  |> Array.collect Arm64Asm.word
              seqList [ argsTo a [ rcx; rax ]; bytes code ]
          | other -> failwithf "machine intrinsic 'cpu_or64' is not supported on %A" other) |> writes
      // struct_at(addr): the address is the overlay value.
      portable "struct_at" (fun a -> argsTo a [ rax ])

      // ---- port I/O ----
      x64 "port_in8" (fun a -> seqList [ argsTo a [ rdx ]; bytes X64.inAlDx; bytes X64.movzxEaxAl ])
      x64 "port_in16" (fun a -> seqList [ argsTo a [ rdx ]; bytes X64.inAxDx; bytes X64.movzxEaxAx ])
      x64 "port_in32" (fun a -> seqList [ argsTo a [ rdx ]; bytes X64.inEaxDx ])
      x64 "port_out8" (fun a -> seqList [ argsTo a [ rdx; rax ]; bytes X64.outDxAl ]) |> writes
      x64 "port_out16" (fun a -> seqList [ argsTo a [ rdx; rax ]; bytes X64.outDxAx ]) |> writes
      x64 "port_out32" (fun a -> seqList [ argsTo a [ rdx; rax ]; bytes X64.outDxEax ]) |> writes

      // ---- CPU control ----
      simple "cpu_hlt" X64.hlt
      simple "cpu_ud2" X64.ud2
      simple "cpu_sti" X64.sti
      simple "cpu_cli" X64.cli
      portable "cpu_pause" (fun a ->
          let code =
              match Target.current with
              | Target.X64 -> X64.pause
              | Target.Arm64 -> Arm64Asm.word 0xD503203Fu // yield
              | Target.Ppc64BE | Target.Ppc32BE -> [| 0x60uy; 0x00uy; 0x00uy; 0x00uy |] // ori 0,0,0 (nop)
          seqList [ argsTo a []; bytes code ]) |> writes
      portable "cpu_mfence" (fun a ->
          let code =
              match Target.current with
              | Target.X64 -> X64.mfence
              | Target.Arm64 -> Arm64Asm.word 0xD5033F9Fu // dsb sy
              | Target.Ppc64BE | Target.Ppc32BE -> [| 0x7Cuy; 0x00uy; 0x04uy; 0xACuy |] // sync
          seqList [ argsTo a []; bytes code ]) |> writes
      simple "cpu_sfence" X64.sfence
      simple "cpu_wbinvd" X64.wbinvd
      simple "cpu_swapgs" X64.swapgs
      onRax "cpu_clflush" X64.clflushRax
      onRax "cpu_clflushopt" X64.clflushoptRax
      portable "cpu_rdtsc" (fun a ->
          let code =
              match Target.current with
              | Target.X64 -> Array.append X64.rdtsc X64.combineEdxEax
              | Target.Arm64 -> Arm64Asm.word 0xD53BE048u // mrs x8, cntvct_el0 (R0 = x8)
              | other -> failwithf "machine intrinsic 'cpu_rdtsc' is not supported on %A" other
          seqList [ argsTo a []; bytes code ])
      reads "cpu_read_rsp" X64.movRaxRsp
      reads "cpu_read_cs" X64.movRaxCs
      // RFLAGS, and the frame pointer of the calling compiled function (stack walks: [rbp] = the
      // caller's RBP, [rbp+8] = the return address)
      reads "cpu_read_flags" X64.readFlags
      reads "cpu_read_rbp" X64.movRaxRbp
      onRax "cpu_lidt" X64.lidtRax
      onRax "cpu_lgdt" X64.lgdtRax
      onRax "cpu_ltr" X64.ltrAx
      // xchg64(addr, value) -> old value
      portable "cpu_xchg64" (fun a ->
          match Target.current with
          | Target.X64 -> seqList [ argsTo a [ rcx; rax ]; bytes X64.xchgRcxMemRax ]
          | Target.Arm64 ->
              // rcx=X3 (addr), rdx=X2 (new value), result old -> rax=X8 (ARMv8.0 LL/SC)
              let code =
                  [| Arm64Asm.ldaxr 8 8 3
                     Arm64Asm.stlxr 8 16 2 3
                     Arm64Asm.cbnz false 16 (-8) |]
                  |> Array.collect Arm64Asm.word
              seqList [ argsTo a [ rcx; rdx ]; bytes code ]
          | other -> failwithf "machine intrinsic 'cpu_xchg64' is not supported on %A" other)
      // cmpxchg64(addr, expected, desired) -> old value (= expected when it swapped)
      portable "cpu_cmpxchg64" (fun a ->
          match Target.current with
          | Target.X64 -> seqList [ argsTo a [ rcx; rax; rdx ]; bytes X64.lockCmpxchgRcxMemRdx ]
          | Target.Arm64 ->
              // rcx=X3 (addr), rax=X8 (expected -> result old), rdx=X2 (desired)
              let code =
                  [| Arm64Asm.movReg true 15 8
                     Arm64Asm.ldaxr 8 8 3
                     Arm64Asm.cmpReg true 8 15
                     Arm64Asm.bcond Arm64Asm.Cond.NE 16
                     Arm64Asm.stlxr 8 16 2 3
                     Arm64Asm.cbnz false 16 (-16)
                     Arm64Asm.b 8
                     0xD5033F5Fu |] // clrex
                  |> Array.collect Arm64Asm.word
              seqList [ argsTo a [ rcx; rax; rdx ]; bytes code ]
          | other -> failwithf "machine intrinsic 'cpu_cmpxchg64' is not supported on %A" other)
      reads "cpu_read_cr0" X64.movRaxCr0
      reads "cpu_read_cr3" X64.movRaxCr3
      reads "cpu_read_cr4" X64.movRaxCr4
      onRax "cpu_write_cr0" X64.movCr0Rax
      onRax "cpu_write_cr3" X64.movCr3Rax
      onRax "cpu_write_cr4" X64.movCr4Rax
      // read_msr(msr) -> EDX:EAX as one 64-bit value
      x64 "cpu_read_msr" (fun a -> seqList [ argsTo a [ rcx ]; bytes X64.rdmsr; bytes X64.combineEdxEax ])
      // write_msr(msr, value)
      x64 "cpu_write_msr" (fun a -> seqList [ argsTo a [ rcx; rax ]; bytes X64.splitRaxToEdx; bytes X64.wrmsr ]) |> writes
      // cpuid(leaf) -> ECX of subleaf 0. CPUID clobbers RBX, an allocatable register: saved around it.
      x64 "cpu_cpuid" (fun a ->
          seqList [ argsTo a [ rax ]; bytes X64.pushRbx; bytes X64.xorEcxEcx; bytes X64.cpuid
                    bytes X64.movRaxRcx; bytes X64.popRbx ])
      // cpuid_regs(leaf, subleaf, dst): EAX, EBX, ECX, EDX -> dwords dst+0/4/8/12; result EAX
      x64 "cpu_cpuid_regs" (fun a -> seqList [ argsTo a [ rax; rcx; rdx ]; bytes X64.cpuidRegs ])

      // ---- Intel VMX: results are 1 on VMfail, 0 on success ----
      vmxOnPointer "cpu_vmxon" X64.vmxonRax
      vmxOnPointer "cpu_vmptrld" X64.vmptrldRax
      vmxOnPointer "cpu_vmclear" X64.vmclearRax
      // vmwrite(field, value). VMWRITE r64(field), r/m64(value): 0F 79 C1 = field RAX, value RCX.
      // (fsc loaded them the other way round, writing the field number into the field named by the value.)
      x64 "cpu_vmwrite" (fun a -> seqList [ argsTo a [ rax; rcx ]; bytes X64.vmwriteRaxRcx; bytes X64.vmFailStatus ])
      // vmread(field) -> value
      x64 "cpu_vmread" (fun a -> seqList [ argsTo a [ rcx ]; bytes X64.vmreadRaxRcx ])
      // Returns only on failure (1).
      x64 "cpu_vmlaunch" (fun a -> seqList [ argsTo a []; bytes X64.vmlaunch; bytes X64.movEax1 ])
      x64 "cpu_vmresume" (fun a -> seqList [ argsTo a []; bytes X64.vmresume; bytes X64.movEax1 ])
      // invept(type, descriptorAddr)
      x64 "cpu_invept" (fun a -> seqList [ argsTo a [ rax; rcx ]; bytes X64.inveptRaxRcxMem; bytes X64.vmFailStatus ])

      // ---- AMD SVM ----
      // vmrun_regs(vmcb, saveArea)
      x64 "cpu_vmrun_regs" (fun a ->
          match a.Args with
          | [ vmcb; save ] -> vmrunWith a (loadAtomTo a.Ctx save rax) (loadAtomTo a.Ctx vmcb rax)
          | _ -> argsTo a [ rax; rcx ]) |> writes
      // vmrun(vmcb): as vmrun_regs with the save area at physical 0xE00 (fsc's legacy form).
      x64 "cpu_vmrun" (fun a ->
          match a.Args with
          | [ vmcb ] -> vmrunWith a (Instr(HC.Mc.movImm rax 0xE00L)) (loadAtomTo a.Ctx vmcb rax)
          | _ -> argsTo a [ rax ]) |> writes
      onRax "cpu_vmload" X64.vmload
      onRax "cpu_vmsave" X64.vmsave
      simple "cpu_clgi" X64.clgi
      simple "cpu_stgi" X64.stgi ]

let names = entries |> List.map _.Name

/// The inline builtins, for a LanguagePack.
let inlineBuiltins : InlineBuiltin list =
    [ for e in entries ->
        { Name = e.Name; IsPrefix = false
          Emit = (fun a -> Some(e.Emit a))
          EmitEffectOnly = (fun a -> e.Effect |> Option.map (fun emit -> emit a))
          EmitBranch = (fun _ _ -> None)
          IsInlineOnly = (fun _ -> true)
          ReturnsScalarBool = false; AsciiPredicate = None; StringLitPredicate = None
          NeverSafepoints = true; Allocates = false
          CallSafepoint = (fun _ _ -> Some false) } ]
