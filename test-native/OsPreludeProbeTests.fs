/// The OS intrinsic prelude (a copy of the fsc tree's os/rbt_prelude.fs, OsPrelude.fs.txt) against
/// the machine-x64 pack, through its REAL signatures: `int` offsets, indexes and values, `int64`
/// addresses, `int` results that carry a raw 32-bit pattern.
///   * run: the unprivileged intrinsics on a host buffer (natively, through the F# front end);
///     int arguments that are negative or the result of wrapped int arithmetic, ptrRead32 returning
///     the raw bits as an int, writes that keep only their width, an overlay record through
///     structAt, a buffer address above 4 GiB when the host allocates there;
///   * AOT: the same program, with every privileged intrinsic called from a branch that never runs,
///     compiled by AotFrontDoor; its text must hold each privileged instruction's encoding and its
///     only undefined symbols are the runtime's.
module TestNative.OsPreludeProbeTests

open System
open System.IO
open System.Runtime.InteropServices
open Js.IR
open Js.IR.Types
open Js.Runtime

module HL = Js.IR.HighLang
module TL = Rbt.Compiler.FSharpFrontend.TypedLower
module FD = Js.Native.AotFrontDoor

let private probe =
    String.concat "\n"
        [ "module OsProbe"
          "type RawOverlayAttribute() ="
          "    inherit System.Attribute()"
          "[<Struct; RawOverlay>]"
          "type Desc = { mutable Addr: int64; mutable Len: int; [<Bits 4>] mutable Kind: int; [<Bits 28>] mutable Rest: int }"
          "let check (bit: int) (ok: bool) = if ok then 0L else (1L <<< bit)"
          // Compiled, never run (main calls it only for b = 1).
          "let privileged (b: int64) : int64 ="
          "    portOut8 0x80 1"
          "    portOut16 0x80 2"
          "    portOut32 0xCF8 3"
          "    let p = portIn8 0x60 + portIn16 0x1F0 + portIn32 0xCFC"
          "    cpuHlt ()"
          "    cpuCli ()"
          "    cpuSti ()"
          "    cpuWbinvd ()"
          "    cpuSwapgs ()"
          "    cpuUd2 ()"
          "    cpuLidt b"
          "    cpuLgdt b"
          "    cpuLtr 0x28"
          "    cpuWriteCr0 (cpuReadCr0 ())"
          "    cpuWriteCr3 (cpuReadCr3 ())"
          "    cpuWriteCr4 (cpuReadCr4 ())"
          "    cpuWriteMsr 0xC0000080 (cpuReadMsr 0xC0000080)"
          "    cpuWrmsr 0x10 (cpuRdmsr 0x10)"
          "    let v = cpuVmxon b + cpuVmptrld b + cpuVmclear b + cpuVmwrite 0x6C00 (cpuVmread 0x6C00) + cpuVmlaunch () + cpuVmresume () + cpuInvept 1 b"
          "    cpuVmrun b"
          "    cpuVmrunRegs b (b + 64L)"
          "    cpuVmload b"
          "    cpuVmsave b"
          "    cpuClgi ()"
          "    cpuStgi ()"
          "    cpuClflushopt b"
          "    int64 (p + v)"
          "let main (b: int64) : int64 ="
          "    let mutable fails = 0L"
          "    if b = 1L then fails <- privileged b"
          "    fails <- fails ||| check 0 (b > 0xFFFFFFFFL)"
          "    ptrWrite64 b 0x1122334455667788L"
          "    fails <- fails ||| check 1 (ptrRead64 b = 0x1122334455667788L)"
          "    ptrWrite8 (b + 8L) 0x1FF"
          "    ptrWrite8 (b + 9L) 0x80"
          "    fails <- fails ||| check 2 (ptrRead8 (b + 8L) = 255 && ptrRead8 (b + 9L) = 128 && ptrRead8 (b + 10L) = 0)"
          "    ptrWrite16 (b + 10L) 0x1FFFF"
          "    fails <- fails ||| check 3 (ptrRead16 (b + 10L) = 65535 && ptrRead8 (b + 12L) = 0)"
          "    ptrWrite32 (b + 16L) (-1)"
          "    let r = ptrRead32 (b + 16L)"
          "    fails <- fails ||| check 4 (r = -1 && int64 r = -1L && uint32 r = 0xFFFFFFFFu && int64 (r + 1) = 0L && ptrRead32 (b + 20L) = 0)"
          "    ptrWrite32 (b + 24L) 0x80000000"
          "    fails <- fails ||| check 5 (ptrRead32 (b + 24L) = System.Int32.MinValue && ptrRead32 (b + 24L) < 0)"
          "    ptrWrite32 (b + 60L) 4242"
          "    fails <- fails ||| check 6 (ptrRead32Off (b + 64L) (-4) = 4242)"
          // int arithmetic the compiler cannot fold (b >>> 62 is 0 at run time): it wraps through
          // Int32.MinValue, so a register that kept the carry would make a wrong address.
          "    let k = int (b >>> 62) + 0x7FFFFFFF + 9"
          "    let o = k + 0x7FFFFFF8 + 4"
          "    let neg = int (b >>> 62) - 3"
          "    fails <- fails ||| check 7 (o = 4 && ptrRead32Off (b + 56L) o = 4242)"
          "    fails <- fails ||| check 8 (ptrRead32Idx (b + 64L) 0 (-1) 4 = 4242)"
          "    ptrWrite32Idx (b + 64L) 8 neg 4 77"
          "    ptrWrite32Off (b + 72L) (-8) 78"
          "    fails <- fails ||| check 9 (ptrRead32 (b + 60L) = 77 && ptrRead32 (b + 64L) = 78)"
          "    let mutable n = 1"
          "    n <- n + 1"
          "    memCopyWords (b + 128L) b n"
          "    fails <- fails ||| check 10 (ptrRead64 (b + 128L) = ptrRead64 b && ptrRead64 (b + 136L) = ptrRead64 (b + 8L) && ptrRead64 (b + 144L) = 0L)"
          "    ptrWrite64 (b + 192L) 5L"
          "    let old = cpuXchg64 (b + 192L) -9L"
          "    fails <- fails ||| check 11 (old = 5L && ptrRead64 (b + 192L) = -9L)"
          "    let t0 = cpuRdtsc ()"
          "    cpuPause ()"
          "    cpuMfence ()"
          "    cpuSfence ()"
          "    cpuClflush b"
          "    let t1 = cpuRdtsc ()"
          "    fails <- fails ||| check 12 (t0 > 0L && t1 >= t0 && ptrRead64 b = 0x1122334455667788L)"
          "    let vendor = cpuCpuid 0"
          "    fails <- fails ||| check 13 (vendor = 0x6C65746E || vendor = 0x444D4163)"
          "    let sp = cpuReadRsp ()"
          "    fails <- fails ||| check 14 (cpuReadCS () &&& 3 = 3 && sp <> 0L && sp &&& 7L = 0L)"
          "    let mutable d = structAt<Desc> (b + 256L)"
          "    d.Addr <- b"
          "    d.Len <- -5"
          "    d.Kind <- 0x1F"
          "    d.Rest <- 0x1234567"
          "    fails <- fails ||| check 15 (d.Addr = b && d.Len = -5 && d.Kind = 15 && d.Rest = 0x1234567 && ptrRead32 (b + 268L) = ((0x1234567 <<< 4) ||| 0xF))"
          "    fails"
          "" ]

let private writeSources (dir: string) =
    let prelude = Path.Combine(dir, "rbt_prelude.fs")
    File.Copy(Path.Combine(AppContext.BaseDirectory, "OsPrelude.fs.txt"), prelude, true)
    let probePath = Path.Combine(dir, "probe.fs")
    File.WriteAllText(probePath, probe)
    [ prelude; probePath ]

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

let private checkNames =
    [| "buffer above 4 GiB"; "ptrRead64/ptrWrite64"; "ptrWrite8 keeps one byte, ptrRead8 zero-extends"
       "ptrWrite16/ptrRead16"; "ptrRead32 = raw bits as int (-1)"; "ptrRead32 of 0x80000000 = Int32.MinValue"
       "ptrRead32Off, negative int offset"; "ptrRead32Off, offset from wrapped int arithmetic"
       "ptrRead32Idx, negative int index"; "ptrWrite32Idx / ptrWrite32Off, negative int index/offset"
       "memCopyWords with an int count"; "cpuXchg64"; "rdtsc, pause, fences, clflush"; "cpuid leaf 0 vendor"
       "cpuReadCS / cpuReadRsp"; "overlay record through structAt (fields + bitfields)" |]

let private runProbe (dir: string) : int =
    let size = 4096un
    let buf = NativeMemory.AlignedAlloc(size, 64un)
    try
        NativeMemory.Clear(buf, size)
        let p = NativeInterop.NativePtr.toNativeInt (NativeInterop.NativePtr.ofVoidPtr<byte> buf)
        let addr = int64 p
        let high = addr > 0xFFFFFFFFL
        try
            let sources = writeSources dir
            TL.setSourcePaths sources
            let main = TL.buildEntryMain "main" [ HL.Lit(HL.LInt addr) ]
            use table = new NativeFuncTable.NativeFuncTable(1024)
            let low =
                NativeFuncTable.withLoweringHooks table (fun () ->
                    let m : HL.Module = HighLangOptimize.optimizeModule { Main = main }
                    let cps = Pipeline.compile m
                    LowerToLowIR.lowerProgram (Linearity.linearizeProgram cps) false false)
            let fails, _, _ = SemispaceRuntime.compileAndRunNative (1 <<< 20) true None BuiltinRegistry.empty table low
            let fails = if high then fails else fails &&& ~~~1L
            if not high then printfn "  NOTE: host buffer at 0x%x is below 4 GiB; the above-4-GiB check is not exercised" addr
            let failed = checkNames |> Array.indexed |> Array.filter (fun (i, _) -> fails &&& (1L <<< i) <> 0L)
            // The host's view of the bytes the program wrote.
            let bytesOk =
                Marshal.ReadInt32(p, 16) = -1 && Marshal.ReadInt32(p, 20) = 0
                && Marshal.ReadByte(p, 8) = 0xFFuy && Marshal.ReadByte(p, 9) = 0x80uy
                && Marshal.ReadInt16(p, 10) = -1s && Marshal.ReadByte(p, 12) = 0uy
                && Marshal.ReadInt32(p, 60) = 77 && Marshal.ReadInt32(p, 64) = 78
                && Marshal.ReadInt64(p, 256) = addr && Marshal.ReadInt32(p, 264) = -5
                && Marshal.ReadInt32(p, 268) = ((0x1234567 <<< 4) ||| 0xF)
            if failed.Length = 0 && bytesOk then
                printfn "  PASS: OS prelude probe run (%d checks%s, host-side bytes)" checkNames.Length (if high then ", buffer above 4 GiB" else "")
                0
            else
                for (_, name) in failed do printfn "  FAIL: OS prelude probe run: %s" name
                if not bytesOk then printfn "  FAIL: OS prelude probe run: host-side bytes differ"
                1
        with ex ->
            printfn "  FAIL: OS prelude probe run: %s" (ex.Message.Split('\n').[0])
            1
    finally
        NativeMemory.AlignedFree buf

/// Privileged instructions the AOT text must contain (Intel SDM / AMD APM encodings, as the
/// machine pack emits them with its fixed registers).
let private privilegedEncodings =
    [ "in al, dx", "EC"; "in ax, dx", "66 ED"; "out dx, al", "EE"; "out dx, ax", "66 EF"; "out dx, eax", "EF"
      "wbinvd", "0F 09"; "swapgs", "0F 01 F8"; "ud2", "0F 0B"
      "lidt [rax]", "0F 01 18"; "lgdt [rax]", "0F 01 10"; "ltr ax", "0F 00 D8"
      "mov rax, cr0", "0F 20 C0"; "mov cr0, rax", "0F 22 C0"; "mov rax, cr3", "0F 20 D8"; "mov cr3, rax", "0F 22 D8"
      "mov rax, cr4", "0F 20 E0"; "mov cr4, rax", "0F 22 E0"; "rdmsr", "0F 32"; "wrmsr", "0F 30"
      "vmxon [rax]", "F3 0F C7 30"; "vmptrld [rax]", "0F C7 30"; "vmclear [rax]", "66 0F C7 30"
      "vmwrite rax, rcx", "0F 79 C1"; "vmread rax, rcx", "0F 78 C8"; "vmlaunch", "0F 01 C2"; "vmresume", "0F 01 C3"
      "invept rax, [rcx]", "66 0F 38 80 01"; "vmrun", "0F 01 D8"; "vmload", "0F 01 DA"; "vmsave", "0F 01 DB"
      "clgi", "0F 01 DD"; "stgi", "0F 01 DC"; "clflushopt [rax]", "66 0F AE 38" ]

let private aotProbe (dir: string) : int =
    try
        let sources = writeSources dir
        let m = FD.compile (FD.defaultOptions sources "main")
        let missing = privilegedEncodings |> List.filter (fun (_, pat) -> not (contains m.Text (hex pat)))
        let undefined = FD.undefinedSymbols m |> List.filter (fun s -> s <> "rt_gc" && s <> "rt_oom")
        if missing.IsEmpty && undefined.IsEmpty then
            printfn "  PASS: OS prelude probe AOT: %d privileged instructions encoded, only runtime symbols undefined" privilegedEncodings.Length
            0
        else
            for (name, pat) in missing do printfn "  FAIL: OS prelude probe AOT: no %s (%s) in the text" name pat
            if not undefined.IsEmpty then printfn "  FAIL: OS prelude probe AOT: undefined %s" (String.concat ", " undefined)
            1
    with ex ->
        printfn "  FAIL: OS prelude probe AOT: %s" (ex.Message.Split('\n').[0])
        1

let runAll () : int =
    printfn "\n  OS intrinsic prelude probe (rbt_prelude.fs signatures x machine-x64)"
    Backend.install Js.MachineBackend.Pack.pack
    if Js.Asm.Target.host <> Js.Asm.Target.X64 then
        printfn "  SKIP: x86-64 only"
        0
    else
        let dir = Path.Combine(AppContext.BaseDirectory, sprintf "osprelude-%d" Environment.ProcessId)
        Directory.CreateDirectory dir |> ignore
        try runProbe dir + aotProbe dir
        finally try Directory.Delete(dir, true) with _ -> ()
