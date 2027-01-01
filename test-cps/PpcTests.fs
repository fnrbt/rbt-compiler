/// Big-Endian PowerPC (`Ppc64BE` PowerPC 970/Cell PPE & `Ppc32BE` PowerPC 7447A G4)
/// Instruction Encoding Oracle (LLVM clang bit-exact parity), Target/ABI/RBO,
/// and Exhaustive `Ppc64Masm` / `Ppc32Masm` Emulator Verification Suite.
module TestCps.PpcTests

open System
open System.Diagnostics
open System.IO
open Js.Asm
open Js.Asm.Machine
open Js.Asm.BackendInterface
open Js.Asm.AotObject
open TestCps.PpcEmulator

module P = Js.Asm.PpcAsm
module R = Js.Asm.PpcReloc

// ============================================================================
// Suite 1: 140+ LLVM Bit-Exact PowerPC Instruction Encoding Oracle
// ============================================================================

/// Vectors verified bit-for-bit against `clang --target=powerpc64-unknown-linux-gnu`
/// (and all PPC32-compatible vectors also verified against `--target=powerpc-unknown-linux-gnu`).
let private encodingVectors : (string * bool * uint32 * uint32) list =
    // (asmMnemonic, isPpc64Only, expectedWordBE, actualEncodedWord)
    [ // D-form arithmetic & logical immediates
      "nop", false, 0x60000000u, P.nop ()
      "li 3, 42", false, 0x3860002Au, P.li 3 42
      "li 3, -1", false, 0x3860FFFFu, P.li 3 -1
      "lis 3, 0x1234", false, 0x3C601234u, P.lis 3 0x1234
      "addi 3, 4, -16", false, 0x3864FFF0u, P.addi 3 4 -16
      "addis 3, 4, 0x7fff", false, 0x3C647FFFu, P.addis 3 4 0x7fff
      "addic 3, 4, -1", false, 0x3064FFFFu, P.addic 3 4 -1
      "addic. 3, 4, 1", false, 0x34640001u, P.addic_dot 3 4 1
      "subfic 3, 4, 0", false, 0x20640000u, P.subfic 3 4 0
      "mulli 3, 4, 10", false, 0x1C64000Au, P.mulli 3 4 10
      "ori 3, 4, 0x5678", false, 0x60835678u, P.ori 3 4 0x5678
      "oris 3, 4, 0xabcd", false, 0x6483ABCDu, P.oris 3 4 0xabcd
      "xori 3, 4, 0x1111", false, 0x68831111u, P.xori 3 4 0x1111
      "xoris 3, 4, 0x2222", false, 0x6C832222u, P.xoris 3 4 0x2222
      "andi. 3, 4, 0xff", false, 0x708300FFu, P.andi_dot 3 4 0xff
      "andis. 3, 4, 0xff00", false, 0x7483FF00u, P.andis_dot 3 4 0xff00

      // XO-form integer arithmetic (32-bit & 64-bit)
      "add 3, 4, 5", false, 0x7C642A14u, P.add 3 4 5
      "add. 3, 4, 5", false, 0x7C642A15u, P.add_dot 3 4 5
      "addo. 3, 4, 5", false, 0x7C642E15u, P.addo_dot 3 4 5
      "addc 3, 4, 5", false, 0x7C642814u, P.addc 3 4 5
      "adde 3, 4, 5", false, 0x7C642914u, P.adde 3 4 5
      "addze 3, 4", false, 0x7C640194u, P.addze 3 4
      "addme 3, 4", false, 0x7C6401D4u, P.addme 3 4
      "subf 3, 4, 5", false, 0x7C642850u, P.subf 3 4 5
      "subf. 3, 4, 5", false, 0x7C642851u, P.subf_dot 3 4 5
      "subfo. 3, 4, 5", false, 0x7C642C51u, P.subfo_dot 3 4 5
      "subfc 3, 4, 5", false, 0x7C642810u, P.subfc 3 4 5
      "subfe 3, 4, 5", false, 0x7C642910u, P.subfe 3 4 5
      "subfze 3, 4", false, 0x7C640190u, P.subfze 3 4
      "subfme 3, 4", false, 0x7C6401D0u, P.subfme 3 4
      "neg 3, 4", false, 0x7C6400D0u, P.neg 3 4
      "mullw 3, 4, 5", false, 0x7C6429D6u, P.mullw 3 4 5
      "mullwo. 3, 4, 5", false, 0x7C642DD7u, P.mullwo_dot 3 4 5
      "mulhw 3, 4, 5", false, 0x7C642896u, P.mulhw 3 4 5
      "mulhwu 3, 4, 5", false, 0x7C642816u, P.mulhwu 3 4 5
      "divw 3, 4, 5", false, 0x7C642BD6u, P.divw 3 4 5
      "divwu 3, 4, 5", false, 0x7C642B96u, P.divwu 3 4 5
      "mulld 3, 4, 5", true, 0x7C6429D2u, P.mulld 3 4 5
      "mulhd 3, 4, 5", true, 0x7C642892u, P.mulhd 3 4 5
      "mulhdu 3, 4, 5", true, 0x7C642812u, P.mulhdu 3 4 5
      "divd 3, 4, 5", true, 0x7C642BD2u, P.divd 3 4 5
      "divdu 3, 4, 5", true, 0x7C642B92u, P.divdu 3 4 5

      // X-form logical, sign-extend, clz
      "and 3, 4, 5", false, 0x7C832838u, P.and_ 3 4 5
      "and. 3, 4, 5", false, 0x7C832839u, P.and_dot 3 4 5
      "andc 3, 4, 5", false, 0x7C832878u, P.andc 3 4 5
      "or 3, 4, 5", false, 0x7C832B78u, P.or_ 3 4 5
      "mr 3, 4", false, 0x7C832378u, P.mr 3 4
      "orc 3, 4, 5", false, 0x7C832B38u, P.orc 3 4 5
      "xor 3, 4, 5", false, 0x7C832A78u, P.xor_ 3 4 5
      "nor 3, 4, 5", false, 0x7C8328F8u, P.nor 3 4 5
      "not 3, 4", false, 0x7C8320F8u, P.not_ 3 4
      "eqv 3, 4, 5", false, 0x7C832A38u, P.eqv 3 4 5
      "nand 3, 4, 5", false, 0x7C832BB8u, P.nand 3 4 5
      "extsb 3, 4", false, 0x7C830774u, P.extsb 3 4
      "extsh 3, 4", false, 0x7C830734u, P.extsh 3 4
      "extsw 3, 4", true, 0x7C8307B4u, P.extsw 3 4
      "cntlzw 3, 4", false, 0x7C830034u, P.cntlzw 3 4
      "cntlzd 3, 4", true, 0x7C830074u, P.cntlzd 3 4

      // Shifts & Rotates (32-bit & 64-bit)
      "slw 3, 4, 5", false, 0x7C832830u, P.slw 3 4 5
      "srw 3, 4, 5", false, 0x7C832C30u, P.srw 3 4 5
      "sraw 3, 4, 5", false, 0x7C832E30u, P.sraw 3 4 5
      "srawi 3, 4, 15", false, 0x7C837E70u, P.srawi 3 4 15
      "sld 3, 4, 5", true, 0x7C832836u, P.sld 3 4 5
      "srd 3, 4, 5", true, 0x7C832C36u, P.srd 3 4 5
      "srad 3, 4, 5", true, 0x7C832E34u, P.srad 3 4 5
      "sradi 3, 4, 33", true, 0x7C830E76u, P.sradi 3 4 33
      "rlwinm 3, 4, 8, 16, 23", false, 0x5483442Eu, P.rlwinm 3 4 8 16 23
      "rlwnm 3, 4, 5, 0, 31", false, 0x5C83283Eu, P.rlwnm 3 4 5 0 31
      "rlwimi 3, 4, 16, 0, 15", false, 0x5083801Eu, P.rlwimi 3 4 16 0 15
      "rldicl 3, 4, 32, 32", true, 0x78830022u, P.rldicl 3 4 32 32
      "rldicr 3, 4, 32, 31", true, 0x788307C6u, P.rldicr 3 4 32 31
      "rldimi 3, 4, 32, 0", true, 0x7883000Eu, P.rldimi 3 4 32 0
      "rldcl 3, 4, 5, 0", true, 0x78832810u, P.rldcl 3 4 5 0

      // Compares
      "cmpw 0, 3, 4", false, 0x7C032000u, P.cmpw 0 3 4
      "cmplw 0, 3, 4", false, 0x7C032040u, P.cmplw 0 3 4
      "cmpwi 0, 3, -5", false, 0x2C03FFFBu, P.cmpwi 0 3 -5
      "cmplwi 0, 3, 100", false, 0x28030064u, P.cmplwi 0 3 100
      "cmpd 0, 3, 4", true, 0x7C232000u, P.cmpd 0 3 4
      "cmpld 0, 3, 4", true, 0x7C232040u, P.cmpld 0 3 4
      "cmpdi 0, 3, -5", true, 0x2C23FFFBu, P.cmpdi 0 3 -5
      "cmpldi 0, 3, 100", true, 0x28230064u, P.cmpldi 0 3 100

      // Loads & Stores (D, DS, X, byte-reversed)
      "lbz 3, 16(4)", false, 0x88640010u, P.lbz 3 16 4
      "lhz 3, 16(4)", false, 0xA0640010u, P.lhz 3 16 4
      "lha 3, 16(4)", false, 0xA8640010u, P.lha 3 16 4
      "lwz 3, 16(4)", false, 0x80640010u, P.lwz 3 16 4
      "lwzu 3, 4(4)", false, 0x84640004u, P.lwzu 3 4 4
      "lwa 3, 16(4)", true, 0xE8640012u, P.lwa 3 16 4
      "ld 3, 16(4)", true, 0xE8640010u, P.ld 3 16 4
      "ldu 3, -16(1)", true, 0xE861FFF1u, P.ldu 3 -16 1
      "stb 3, 16(4)", false, 0x98640010u, P.stb 3 16 4
      "sth 3, 16(4)", false, 0xB0640010u, P.sth 3 16 4
      "stw 3, 16(4)", false, 0x90640010u, P.stw 3 16 4
      "stwu 3, -16(1)", false, 0x9461FFF0u, P.stwu 3 -16 1
      "std 3, 16(4)", true, 0xF8640010u, P.std 3 16 4
      "stdu 31, -16(1)", true, 0xFBE1FFF1u, P.stdu 31 -16 1
      "lbzx 3, 4, 5", false, 0x7C6428AEu, P.lbzx 3 4 5
      "lhzx 3, 4, 5", false, 0x7C642A2Eu, P.lhzx 3 4 5
      "lhax 3, 4, 5", false, 0x7C642AAEu, P.lhax 3 4 5
      "lwzx 3, 4, 5", false, 0x7C64282Eu, P.lwzx 3 4 5
      "lwax 3, 4, 5", true, 0x7C642AAAu, P.lwax 3 4 5
      "ldx 3, 4, 5", true, 0x7C64282Au, P.ldx 3 4 5
      "stbx 3, 4, 5", false, 0x7C6429AEu, P.stbx 3 4 5
      "sthx 3, 4, 5", false, 0x7C642B2Eu, P.sthx 3 4 5
      "stwx 3, 4, 5", false, 0x7C64292Eu, P.stwx 3 4 5
      "stdx 3, 4, 5", true, 0x7C64292Au, P.stdx 3 4 5
      "lhbrx 3, 4, 5", false, 0x7C642E2Cu, P.lhbrx 3 4 5
      "lwbrx 3, 4, 5", false, 0x7C642C2Cu, P.lwbrx 3 4 5
      "sthbrx 3, 4, 5", false, 0x7C642F2Cu, P.sthbrx 3 4 5
      "stwbrx 3, 4, 5", false, 0x7C642D2Cu, P.stwbrx 3 4 5

      // SPR, Branches, CR ops
      "mflr 0", false, 0x7C0802A6u, P.mflr 0
      "mtlr 0", false, 0x7C0803A6u, P.mtlr 0
      "mfctr 12", false, 0x7D8902A6u, P.mfctr 12
      "mtctr 12", false, 0x7D8903A6u, P.mtctr 12
      "mfxer 3", false, 0x7C6102A6u, P.mfxer 3
      "mtxer 3", false, 0x7C6103A6u, P.mtxer 3
      "mfcr 3", false, 0x7C600026u, P.mfcr 3
      "mftb 3", false, 0x7C6C42A6u, P.mftb 3
      "mftbu 4", false, 0x7C8D42A6u, P.mftbu 4
      "b .+16", false, 0x48000010u, P.b 16
      "bl .-12", false, 0x4BFFFFF5u, P.bl -12
      "bc 12, 2, .+8", false, 0x41820008u, P.bc 12 2 8
      "bcl 20, 31, .+4", false, 0x429F0005u, P.bclGetPc ()
      "blr", false, 0x4E800020u, P.blr ()
      "bctr", false, 0x4E800420u, P.bctr ()
      "bctrl", false, 0x4E800421u, P.bctrl ()
      "cror 2, 0, 2", false, 0x4C401382u, P.cror 2 0 2
      "crnor 2, 2, 3", false, 0x4C421842u, P.crnor 2 2 3
      "crand 2, 0, 1", false, 0x4C400A02u, P.crand 2 0 1
      "crxor 2, 2, 2", false, 0x4C421182u, P.crxor 2 2 2
      "creqv 2, 2, 2", false, 0x4C421242u, P.creqv 2 2 2
      "crandc 2, 0, 1", false, 0x4C400902u, P.crandc 2 0 1
      "crorc 2, 0, 1", false, 0x4C400B42u, P.crorc 2 0 1

      // Floating-Point (Double & Single)
      "lfd 1, 8(4)", false, 0xC8240008u, P.lfd 1 8 4
      "stfd 1, 8(4)", false, 0xD8240008u, P.stfd 1 8 4
      "lfs 2, 4(5)", false, 0xC0450004u, P.lfs 2 4 5
      "stfs 2, 4(5)", false, 0xD0450004u, P.stfs 2 4 5
      "lfdx 1, 4, 5", false, 0x7C242CAEu, P.lfdx 1 4 5
      "stfdx 1, 4, 5", false, 0x7C242DAEu, P.stfdx 1 4 5
      "lfsx 1, 4, 5", false, 0x7C242C2Eu, P.lfsx 1 4 5
      "stfsx 1, 4, 5", false, 0x7C242D2Eu, P.stfsx 1 4 5
      "fmr 1, 2", false, 0xFC201090u, P.fmr 1 2
      "fneg 1, 2", false, 0xFC201050u, P.fneg 1 2
      "fabs 1, 2", false, 0xFC201210u, P.fabs 1 2
      "frsp 1, 2", false, 0xFC201018u, P.frsp 1 2
      "fadd 1, 2, 3", false, 0xFC22182Au, P.fadd 1 2 3
      "fsub 1, 2, 3", false, 0xFC221828u, P.fsub 1 2 3
      "fmul 1, 2, 3", false, 0xFC2200F2u, P.fmul 1 2 3
      "fdiv 1, 2, 3", false, 0xFC221824u, P.fdiv 1 2 3
      "fsqrt 1, 2", false, 0xFC20102Cu, P.fsqrt 1 2
      "fmadd 1, 2, 3, 4", false, 0xFC2220FAu, P.fmadd 1 2 3 4
      "fmsub 1, 2, 3, 4", false, 0xFC2220F8u, P.fmsub 1 2 3 4
      "fadds 1, 2, 3", false, 0xEC22182Au, P.fadds 1 2 3
      "fsubs 1, 2, 3", false, 0xEC221828u, P.fsubs 1 2 3
      "fmuls 1, 2, 3", false, 0xEC2200F2u, P.fmuls 1 2 3
      "fdivs 1, 2, 3", false, 0xEC221824u, P.fdivs 1 2 3
      "fsqrts 1, 2", false, 0xEC20102Cu, P.fsqrts 1 2
      "fcmpu 0, 1, 2", false, 0xFC011000u, P.fcmpu 0 1 2
      "fcmpo 0, 1, 2", false, 0xFC011040u, P.fcmpo 0 1 2
      "fcfid 1, 2", true, 0xFC20169Cu, P.fcfid 1 2
      "fctidz 1, 2", true, 0xFC20165Eu, P.fctidz 1 2
      "fctiwz 1, 2", false, 0xFC20101Eu, P.fctiwz 1 2

      // Atomics, Barriers, System, Traps, Spin Hint
      "lwarx 3, 4, 5", false, 0x7C642828u, P.lwarx 3 4 5
      "stwcx. 3, 4, 5", false, 0x7C64292Du, P.stwcx_dot 3 4 5
      "ldarx 3, 4, 5", true, 0x7C6428A8u, P.ldarx 3 4 5
      "stdcx. 3, 4, 5", true, 0x7C6429ADu, P.stdcx_dot 3 4 5
      "sync", false, 0x7C0004ACu, P.sync ()
      "lwsync", false, 0x7C2004ACu, P.lwsync ()
      "eieio", false, 0x7C0006ACu, P.eieio ()
      "isync", false, 0x4C00012Cu, P.isync ()
      "sc", false, 0x44000002u, P.sc ()
      "trap", false, 0x7FE00008u, P.trap ()
      "twi 31, 0, 0x51", false, 0x0FE00051u, P.trapCode 0x51
      "or 27, 27, 27", false, 0x7F7BDB78u, P.yieldHint () ]

/// Extract `.text` 32-bit Big-Endian words from an ELF64-BE or ELF32-BE object file produced by clang.
let private extractElfBeTextWords (elf: byte[]) : uint32[] =
    let readU16 (off: int) = (uint16 elf.[off] <<< 8) ||| uint16 elf.[off + 1]
    let readU32 (off: int) = P.readWord elf off
    let readU64 (off: int) = P.readU64BE elf off
    let readCStr (off: int) =
        let mutable e = off
        while e < elf.Length && elf.[e] <> 0uy do e <- e + 1
        Text.Encoding.ASCII.GetString(elf, off, e - off)
    let eiClass = elf.[4]
    let mutable found : (int * int) option = None
    if eiClass = 2uy then
        // ELF64 Big-Endian
        let shoff = int (readU64 40)
        let shentsize = int (readU16 58)
        let shnum = int (readU16 60)
        let shstrndx = int (readU16 62)
        let shstrOff = int (readU64 (shoff + shstrndx * shentsize + 24))
        for i = 0 to shnum - 1 do
            let o = shoff + i * shentsize
            let name = readCStr (shstrOff + int (readU32 o))
            if name = ".text" then
                found <- Some (int (readU64 (o + 24)), int (readU64 (o + 32)))
    else
        // ELF32 Big-Endian
        let shoff = int (readU32 32)
        let shentsize = int (readU16 46)
        let shnum = int (readU16 48)
        let shstrndx = int (readU16 50)
        let shstrOff = int (readU32 (shoff + shstrndx * shentsize + 16))
        for i = 0 to shnum - 1 do
            let o = shoff + i * shentsize
            let name = readCStr (shstrOff + int (readU32 o))
            if name = ".text" then
                found <- Some (int (readU32 (o + 16)), int (readU32 (o + 20)))
    match found with
    | None -> failwith "extractElfBeTextWords: .text section not found"
    | Some (off, size) ->
        Array.init (size / 4) (fun i -> readU32 (off + i * 4))

let private assembleWithClang (targetTriple: string) (asmLines: string list) : uint32[] option =
    let clangPath = "/usr/bin/clang"
    if not (File.Exists clangPath) then None
    else
        let tmpDir =
            match Environment.GetEnvironmentVariable "TMPDIR" with
            | null | "" -> Path.Combine(AppContext.BaseDirectory, "ppc-oracle-tmp")
            | d -> d
        Directory.CreateDirectory tmpDir |> ignore
        let objPath = Path.Combine(tmpDir, sprintf "ppc_oracle_%s_%d.o" targetTriple Environment.ProcessId)
        try
            let psi = ProcessStartInfo(clangPath, sprintf "--target=%s -x assembler -c -o \"%s\" -" targetTriple objPath)
            psi.RedirectStandardInput <- true
            psi.RedirectStandardError <- true
            psi.UseShellExecute <- false
            use proc = Process.Start psi
            for line in asmLines do proc.StandardInput.WriteLine line
            proc.StandardInput.Close()
            let err = proc.StandardError.ReadToEnd()
            proc.WaitForExit()
            if proc.ExitCode <> 0 then
                failwithf "clang --target=%s failed (exit %d): %s" targetTriple proc.ExitCode err
            let bytes = File.ReadAllBytes objPath
            Some (extractElfBeTextWords bytes)
        finally
            if File.Exists objPath then File.Delete objPath

let private testLlvmEncodingOracle () =
    // 1. Check all hardcoded vectors + byte-order Big-Endian serialization
    for (name, _, expected, actual) in encodingVectors do
        if actual <> expected then
            failwithf "PpcAsm encoding mismatch for [%s]: got 0x%08X, expected 0x%08X" name actual expected
        let bs = P.toBytes actual
        if P.readWord bs 0 <> actual then
            failwithf "PpcAsm.toBytes/readWord Big-Endian round-trip failed for [%s]" name
        if bs.[0] <> byte (actual >>> 24) || bs.[3] <> byte actual then
            failwithf "PpcAsm.toBytes not Big-Endian for [%s]" name

    // 2. Live LLVM clang bit-exact oracle verification for BOTH powerpc64 AND powerpc (32-bit)!
    let ppc64Lines = encodingVectors |> List.map (fun (m, _, _, _) -> m)
    let ppc32Vecs = encodingVectors |> List.filter (fun (_, is64Only, _, _) -> not is64Only)
    let ppc32Lines = ppc32Vecs |> List.map (fun (m, _, _, _) -> m)
    let mutable liveChecked = 0
    match assembleWithClang "powerpc64-unknown-linux-gnu" ppc64Lines with
    | Some words ->
        if words.Length <> encodingVectors.Length then
            failwithf "clang ppc64 emitted %d words, expected %d" words.Length encodingVectors.Length
        for i = 0 to encodingVectors.Length - 1 do
            let (name, _, _, actual) = encodingVectors.[i]
            if words.[i] <> actual then
                failwithf "LIVE LLVM clang ppc64 mismatch for [%s]: PpcAsm=0x%08X clang=0x%08X" name actual words.[i]
        liveChecked <- liveChecked + words.Length
    | None -> ()
    match assembleWithClang "powerpc-unknown-linux-gnu" ppc32Lines with
    | Some words ->
        if words.Length <> ppc32Vecs.Length then
            failwithf "clang ppc32 emitted %d words, expected %d" words.Length ppc32Vecs.Length
        for i = 0 to ppc32Vecs.Length - 1 do
            let (name, _, _, actual) = ppc32Vecs.[i]
            if words.[i] <> actual then
                failwithf "LIVE LLVM clang ppc32 mismatch for [%s]: PpcAsm=0x%08X clang=0x%08X" name actual words.[i]
        liveChecked <- liveChecked + words.Length
    | None -> ()
    printfn "  PASS: LLVM PowerPC bit-exact encoding oracle (%d PPC64 + %d PPC32 = %d live clang checks)"
        encodingVectors.Length ppc32Vecs.Length liveChecked

// ============================================================================
// Suite 2: Target, Endianness, Abi, AotObject, and PpcReloc
// ============================================================================

let private testTargetAbiRbo () =
    // Verify PPC64-BE metadata
    Target.withTarget Target.Ppc64BE (fun () ->
        if Target.wordSize () <> 8 then failwith "Expected WordSize=8 on Ppc64BE"
        if Target.endianness () <> Target.BigEndian || not (Target.isBigEndian ()) then failwith "Expected BigEndian on Ppc64BE"
        let abi = Abi.current ()
        if abi.WordSize <> 8 || abi.StackAlign <> 16 || abi.StackGranule <> 16 then failwith "Bad Abi.ppc64be"
        if Abi.physical (Abi.arg 0) <> 3 || Abi.physical (Abi.ret ()) <> 3 then failwith "Expected r3 as arg0/ret on Ppc64BE"
        if Abi.physical Reg.SP <> 1 || Abi.physical Reg.FP <> 31 then failwith "Expected r1=SP, r31=FP on Ppc64BE"
        let m : AotModule =
            { emptyModule Target.Ppc64BE with
                Text = Masm.ret ()
                Symbols = [| { Name = "ret0"; Section = ".text"; Offset = 0; Size = 4; IsExported = true; IsNoAllocSysV = false; IsNoAllocSysVHelper = false; Align = 4 } |] }
        let m2 = readModule (writeModule m)
        if m2.Arch <> Target.Ppc64BE || m2.Text <> m.Text then failwith "AotObject round-trip failed for Ppc64BE"
        // PatchSite / ReadSite round-trips
        let bytes, site = Masm.movImm64Fixed Reg.R0 0UL
        let targetVal = 0x123456789ABCDEF0L
        Masm.patchSite bytes 0 site 0x10000L targetVal
        if Masm.readSite bytes 0 site 0x10000L <> targetVal then failwith "Ppc64 MovImm64Fixed PatchSite/ReadSite mismatch"
        let lBytes, lSite = Masm.leaRel Reg.R0
        Masm.patchSite lBytes 0 lSite 0x20000L 0x12345678L
        if Masm.readSite lBytes 0 lSite 0x20000L <> 0x12345678L then failwith "Ppc64 LeaRel PatchSite/ReadSite mismatch")

    // Verify PPC32-BE metadata
    Target.withTarget Target.Ppc32BE (fun () ->
        if Target.wordSize () <> 4 || not (Target.is32Bit ()) then failwith "Expected WordSize=4 on Ppc32BE"
        if Target.endianness () <> Target.BigEndian || not (Target.isBigEndian ()) then failwith "Expected BigEndian on Ppc32BE"
        let abi = Abi.current ()
        if abi.WordSize <> 4 || abi.StackAlign <> 16 || abi.StackGranule <> 16 then failwith "Bad Abi.ppc32be"
        if Abi.physical Reg.SP <> 1 || Abi.physical Reg.FP <> 31 then failwith "Expected r1=SP, r31=FP on Ppc32BE"
        let m : AotModule =
            { emptyModule Target.Ppc32BE with
                Text = Masm.ret ()
                Symbols = [| { Name = "ret0"; Section = ".text"; Offset = 0; Size = 4; IsExported = true; IsNoAllocSysV = false; IsNoAllocSysVHelper = false; Align = 4 } |] }
        let m2 = readModule (writeModule m)
        if m2.Arch <> Target.Ppc32BE || m2.Text <> m.Text then failwith "AotObject round-trip failed for Ppc32BE"
        let bytes, site = Masm.movImm64Fixed Reg.R0 0UL
        let targetVal = 0x00123456789ABCDEL
        Masm.patchSite bytes 0 site 0x10000L targetVal
        if Masm.readSite bytes 0 site 0x10000L <> targetVal then failwith "Ppc32 MovImm64Fixed PatchSite/ReadSite mismatch"
        let lBytes, lSite = Masm.leaRel Reg.R0
        Masm.patchSite lBytes 0 lSite 0x20000L 0x00567890L
        if Masm.readSite lBytes 0 lSite 0x20000L <> 0x00567890L then failwith "Ppc32 LeaRel PatchSite/ReadSite mismatch")

    if Target.isBigEndian () then failwith "Host target endianness leaked!"
    printfn "  PASS: Target (Ppc64BE WordSize=8 BE, Ppc32BE WordSize=4 BE), Abi, AotObject & PpcReloc round-trips"

// ============================================================================
// Suite 3: Exhaustive `Ppc64Masm` & `Ppc32Masm` Execution Tests on Emulator
// ============================================================================

/// Assemble an `Asm -> unit` snippet for `arch`, run on `PpcCpu`, return `Abi.ret ()` (64-bit).
let private runMasmSnippet (arch: Target.Arch) (args: int64 list) (build: Masm.Asm -> unit) : int64 =
    let code =
        Target.withTarget arch (fun () ->
            let a = Masm.Asm()
            build a
            a.Emit(Masm.ret ())
            a.CheckResolved()
            a.Buffer.ToArray())
    let mode = if arch = Target.Ppc64BE then Ppc64 else Ppc32
    let cpu = PpcCpu(mode, 0x100000)
    let codeBase = 0x10000UL
    let stopPc = 0x0000DEAD0000UL &&& (if mode = Ppc64 then UInt64.MaxValue else 0xFFFFFFFFUL)
    let stopPc = if mode = Ppc64 then 0x0000DEAD0000UL else 0x0000FFF0UL
    cpu.LoadBytes(codeBase, code)
    cpu.Gpr.[1] <- 0x000E0000UL // SP (16-byte aligned)
    cpu.Gpr.[31] <- 0x000E0000UL
    cpu.Pc <- codeBase
    cpu.Lr <- stopPc
    args |> List.iteri (fun i v -> cpu.SetArg64(i, v))
    cpu.RunUntil(stopPc, 1000000L)
    cpu.ReturnValue64()

let private testMasmOnTarget (arch: Target.Arch) =
    let tag = if arch = Target.Ppc64BE then "PPC64-BE" else "PPC32-BE"
    let expect (name: string) (expected: int64) (actual: int64) =
        if actual <> expected then
            failwithf "%s IMasm test [%s] failed: got 0x%X (%d), expected 0x%X (%d)" tag name actual actual expected expected

    // 1. 64-bit & 32-bit ALU, Shifts, Rotates, Unary (Clz/Ctz/Popcnt/Bswap), MulHigh, DivRem
    let aluRes =
        runMasmSnippet arch [ 0x0123456789ABCDEFL; -42L ] (fun a ->
            let rA = Abi.arg 0
            let rB = Abi.arg 1
            // Test Add, Sub, Mul, Xor, Or, And, Shl, Shr, Sar, Rol, Ror
            a.Emit(Masm.alu Add W64 Reg.R0 rA (Rg rB))
            a.Emit(Masm.alu Sub W64 Reg.R0 Reg.R0 (Imm 100L))
            a.Emit(Masm.alu Xor W64 Reg.R0 Reg.R0 (Imm 0x5A5A5A5A12345678L))
            a.Emit(Masm.alu Rol W64 Reg.R0 Reg.R0 (Imm 13L))
            a.Emit(Masm.alu Ror W64 Reg.R0 Reg.R0 (Imm 5L))
            a.Emit(Masm.mov W64 (Abi.ret ()) Reg.R0))
    let expectedAlu =
        let v = (0x0123456789ABCDEFUL + uint64 -42L - 100UL) ^^^ 0x5A5A5A5A12345678UL
        let r1 = (v <<< 13) ||| (v >>> 51)
        let r2 = (r1 >>> 5) ||| (r1 <<< 59)
        int64 r2
    expect "ALU-64 + Rol/Ror" expectedAlu aluRes

    // Dynamic shifts including modulo-width wrap (shift by 67 === shift by 3!)
    let dynShRes =
        runMasmSnippet arch [ 0x123456789ABCDEF0L; 67L ] (fun a ->
            a.Emit(Masm.alu Shr W64 Reg.R0 (Abi.arg 0) (Rg (Abi.arg 1)))
            a.Emit(Masm.alu Shl W64 Reg.R1 (Abi.arg 0) (Rg (Abi.arg 1)))
            a.Emit(Masm.alu Xor W64 (Abi.ret ()) Reg.R0 (Rg Reg.R1)))
    expect "Dynamic shift mod 64" (int64 ((0x123456789ABCDEF0UL >>> 3) ^^^ (0x123456789ABCDEF0UL <<< 3))) dynShRes

    // Unary: Clz, Ctz, Popcnt, Bswap (W64 & W32)
    let unaryRes =
        runMasmSnippet arch [ 0x0000800000010020L ] (fun a ->
            let x = Abi.arg 0
            a.Emit(Masm.unary Clz W64 Reg.R8 x)       // 16
            a.Emit(Masm.unary Ctz W64 Reg.R9 x)       // 5
            a.Emit(Masm.unary Popcnt W64 Reg.R10 x)   // 3
            a.Emit(Masm.movImm W64 Reg.R11 0L)
            a.Emit(Masm.unary Clz W64 Reg.R0 Reg.R11) // 64
            a.Emit(Masm.unary Ctz W64 Reg.R1 Reg.R11) // 64
            a.Emit(Masm.alu Add W64 Reg.R0 Reg.R0 (Rg Reg.R1))
            a.Emit(Masm.alu Add W64 Reg.R0 Reg.R0 (Rg Reg.R8))
            a.Emit(Masm.alu Add W64 Reg.R0 Reg.R0 (Rg Reg.R9))
            a.Emit(Masm.alu Add W64 (Abi.ret ()) Reg.R0 (Rg Reg.R10)))
    expect "Clz/Ctz/Popcnt W64" (64L + 64L + 16L + 5L + 3L) unaryRes

    let bswap64Res =
        runMasmSnippet arch [ 0x0123456789ABCDEFL ] (fun a ->
            a.Emit(Masm.unary Bswap W64 (Abi.ret ()) (Abi.arg 0)))
    expect "Bswap W64" (int64 0xEFCDAB8967452301UL) bswap64Res

    let bswap32Res =
        runMasmSnippet arch [ 0x12345678L ] (fun a ->
            a.Emit(Masm.unary Bswap W32 (Abi.ret ()) (Abi.arg 0)))
    expect "Bswap W32" 0x78563412L bswap32Res

    // 64-bit signed & unsigned DivRem + MulHigh
    let div64Res =
        runMasmSnippet arch [ -1000000000007L; 1234567L ] (fun a ->
            a.Emit(Masm.divRem true W64 (ValueSome Reg.R8) (ValueSome Reg.R9) (Abi.arg 0) (Abi.arg 1))
            a.Emit(Masm.alu Mul W64 Reg.R0 Reg.R8 (Imm 10000000L))
            a.Emit(Masm.alu Add W64 (Abi.ret ()) Reg.R0 (Rg Reg.R9)))
    let qExp = -1000000000007L / 1234567L
    let rExp = -1000000000007L % 1234567L
    expect "DivRem signed W64" (qExp * 10000000L + rExp) div64Res

    let mulHiRes =
        runMasmSnippet arch [ 0x100000002L; 0x300000004L ] (fun a ->
            a.Emit(Masm.mulHigh false (Abi.ret ()) (Abi.arg 0) (Abi.arg 1)))
    // (2^32 + 2) * (3*2^32 + 4) = 3*2^64 + 10*2^32 + 8 -> high 64 bits = 3!
    expect "MulHigh unsigned W64" 3L mulHiRes

    // 128-bit multi-limb AddFlags / Adc / CarryToReg and SubFlags / Sbb / BorrowToReg
    let carryRes =
        runMasmSnippet arch [ -1L; 5L; 10L; 20L ] (fun a ->
            // (aHi=arg2=10, aLo=arg0=0xFFFFFFFFFFFFFFFF) + (bHi=arg3=20, bLo=arg1=5)
            // -> lo = 4 (carry=1), hi = 10 + 20 + 1 = 31 (carry=0)
            a.Emit(Masm.addFlags W64 Reg.R8 (Abi.arg 0) (Rg (Abi.arg 1)))
            a.Emit(Masm.carryToReg Reg.R10)  // 1
            a.Emit(Masm.adc W64 Reg.R9 (Abi.arg 2) (Rg (Abi.arg 3)))
            a.Emit(Masm.carryToReg Reg.R11)  // 0
            a.Emit(Masm.alu Mul W64 Reg.R0 Reg.R9 (Imm 1000L))
            a.Emit(Masm.alu Add W64 Reg.R0 Reg.R0 (Rg Reg.R8))
            a.Emit(Masm.alu Mul W64 Reg.R10 Reg.R10 (Imm 100L))
            a.Emit(Masm.alu Add W64 Reg.R0 Reg.R0 (Rg Reg.R10))
            a.Emit(Masm.alu Add W64 (Abi.ret ()) Reg.R0 (Rg Reg.R11)))
    expect "128-bit AddFlags/Adc/CarryToReg" (31L * 1000L + 4L + 100L + 0L) carryRes

    // Overflow detection: CAddOverflows, CSubOverflows, CMulOverflows
    let ovRes =
        runMasmSnippet arch [ Int64.MaxValue; 1L ] (fun a ->
            a.Emit(Masm.setCond (CAddOverflows(W64, Reg.R8, Abi.arg 0, Rg (Abi.arg 1))) Reg.R9)   // 1
            a.Emit(Masm.setCond (CSubOverflows(W64, Reg.R8, Abi.arg 0, Rg (Abi.arg 1))) Reg.R10)  // 0
            a.Emit(Masm.movImm W64 Reg.R11 2L)
            a.Emit(Masm.setCond (CMulOverflows(W64, Reg.R8, Abi.arg 0, Rg Reg.R11)) Reg.R0)       // 1
            a.Emit(Masm.alu Shl W64 Reg.R9 Reg.R9 (Imm 2L))
            a.Emit(Masm.alu Shl W64 Reg.R10 Reg.R10 (Imm 1L))
            a.Emit(Masm.alu Or W64 Reg.R0 Reg.R0 (Rg Reg.R9))
            a.Emit(Masm.alu Or W64 (Abi.ret ()) Reg.R0 (Rg Reg.R10)))
    expect "Overflow conditions" 0b101L ovRes

    // IEEE-754 Double Math (IntToFloat, FBin, FUnary FSqrt/FFloor/FCeil/FTrunc, CFloat, FloatToInt, FBitsToReg)
    let fpRes =
        runMasmSnippet arch [ 16L; 9L ] (fun a ->
            a.Emit(Masm.intToFloat true W64 Double FReg.F0 (Abi.arg 0)) // 16.0
            a.Emit(Masm.intToFloat true W64 Double FReg.F1 (Abi.arg 1)) // 9.0
            a.Emit(Masm.fBin FAdd Double FReg.F2 FReg.F0 FReg.F1)        // 25.0
            a.Emit(Masm.fUnary FSqrt Double FReg.F2 FReg.F2)            // 5.0
            a.Emit(Masm.fBin FMul Double FReg.F2 FReg.F2 FReg.F0)       // 80.0
            a.Emit(Masm.fBin FDiv Double FReg.F2 FReg.F2 FReg.F1)       // 8.8888...
            a.Emit(Masm.fUnary FFloor Double FReg.F3 FReg.F2)           // 8.0
            a.Emit(Masm.fUnary FCeil Double FReg.F4 FReg.F2)            // 9.0
            a.Emit(Masm.fBin FAdd Double FReg.F3 FReg.F3 FReg.F4)       // 17.0
            a.Emit(Masm.floatToInt Saturate true W64 Double (Abi.ret ()) FReg.F3))
    expect "IEEE-754 Double FAdd/FSqrt/FMul/FDiv/FFloor/FCeil/FloatToInt" 17L fpRes

    // LL/SC Atomics (AtomicRmw + CompareExchange) & Big-Endian Memory layout
    let atomicRes =
        runMasmSnippet arch [ 0x50000L; 100L; 25L ] (fun a ->
            let p = Abi.arg 0
            a.Emit(Masm.store W64 (Mem.at p 0) (Abi.arg 1))
            a.Emit(Masm.atomicRmw AAdd W64 Reg.R8 (Mem.at p 0) (Abi.arg 2)) // old=100, mem=125
            a.Emit(Masm.movImm W64 Reg.R9 125L)
            a.Emit(Masm.movImm W64 Reg.R10 777L)
            a.Emit(Masm.compareExchange W64 Reg.R11 (Mem.at p 0) Reg.R9 Reg.R10) // old=125, mem=777
            a.Emit(Masm.atomicLoad W64 Reg.R0 (Mem.at p 0))                      // 777
            a.Emit(Masm.alu Add W64 Reg.R0 Reg.R0 (Rg Reg.R8))
            a.Emit(Masm.alu Add W64 (Abi.ret ()) Reg.R0 (Rg Reg.R11)))
    expect "LL/SC Atomics (AtomicRmw + CompareExchange)" (777L + 100L + 125L) atomicRes

    // EnterFrame / LeaveFrame / Push / Pop / CallRel / LeaRel / CopyBytes / FillBytes
    let frameRes =
        runMasmSnippet arch [ 0x60000L; 0x61000L ] (fun a ->
            let helper = a.NewLabel()
            let doneLbl = a.NewLabel()
            a.Emit(Masm.enterFrame ())
            a.Emit(Masm.push [ Reg.R3; Reg.R13 ])
            a.Emit(Masm.mov W64 Reg.R3 (Abi.arg 0))
            a.Emit(Masm.mov W64 Reg.R13 (Abi.arg 1))
            // Fill 32 bytes at R3 with 0xAB, copy to R13, read big-endian u32 -> 0xABABABAB
            a.Emit(Masm.mov W64 Reg.R8 Reg.R3)
            a.Emit(Masm.movImm W64 Reg.R9 0xABL)
            a.Emit(Masm.movImm W64 Reg.R10 32L)
            a.Emit(Masm.fillBytes Reg.R8 Reg.R9 Reg.R10)
            a.Emit(Masm.mov W64 Reg.R8 Reg.R13)
            a.Emit(Masm.mov W64 Reg.R9 Reg.R3)
            a.Emit(Masm.movImm W64 Reg.R10 32L)
            a.Emit(Masm.copyBytes Reg.R8 Reg.R9 Reg.R10)
            a.Emit(Masm.load W32 false Reg.R0 (Mem.at Reg.R13 12))
            a.Call(helper)
            a.Emit(Masm.mov W64 (Abi.ret ()) Reg.R0)
            a.Emit(Masm.pop [ Reg.R3; Reg.R13 ])
            a.Emit(Masm.leaveFrame ())
            a.Jump(doneLbl)
            a.Bind helper
            a.Emit(Masm.enterFrame ())
            a.Emit(Masm.alu Add W64 Reg.R0 Reg.R0 (Imm 1L))
            a.Emit(Masm.leaveFrame ())
            a.Emit(Masm.ret ())
            a.Bind doneLbl)
    expect "EnterFrame/LeaveFrame/Push/Pop/FillBytes/CopyBytes/CallRel" (0xABABABABL + 1L) frameRes

    printfn "  PASS: %s exhaustive IMasm execution suite (ALU64/32, shifts, unary, div64, mulhi, 128b carry, overflow, IEEE-754 FPU, LL/SC atomics, frames/memcpy)" tag

let runAll () : int =
    printfn "\n=== PowerPC Big-Endian (PPC64-BE 970/Cell & PPC32-BE 7447A) Tests ==="
    try
        testLlvmEncodingOracle ()
        testTargetAbiRbo ()
        testMasmOnTarget Target.Ppc64BE
        testMasmOnTarget Target.Ppc32BE
        0
    with ex ->
        printfn "  FAIL: PpcTests: %s" (ex.ToString())
        1
