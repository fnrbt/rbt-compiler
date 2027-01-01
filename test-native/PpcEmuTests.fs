/// End-to-End Big-Endian PowerPC (`ppc64-be` PowerPC 970/Cell PPE & `ppc32-be` PowerPC 7447A G4)
/// Real F# Compilation & Emulator Execution Proofs.
///
/// Compiles 6 non-trivial F# programs through `AotFrontDoor.compile` (exact same pipeline as
/// `rbtc --target ppc64` and `rbtc --target ppc32`), links the `.rbo` modules (program +
/// runtime builtins incl. `rt_gc_collect` + kernel stubs) in Big-Endian memory, and executes
/// them bit-for-bit on `TestCps.PpcEmulator` (enforcing pure 32-bit ISA in PPC32 mode!).
module TestNative.PpcEmuTests

open System
open System.IO
open Js.Asm
open Js.Asm.AotObject
open Js.Native
open Js.Runtime.NativeHostLayout
open TestCps.PpcEmulator

module Ctx = Js.IR.JitConvention.Context
module NH = Js.Runtime.NativeHostLayout.NativeHost
module Stubs = Js.NativeHostBackend.Stubs

/// Compile an F# source string for `arch` (`Ppc64BE` or `Ppc32BE`), link with companion runtime
/// builtins (incl. `rt_gc_collect`) and `rt_gc`/`rt_oom` stubs, set up a Big-Endian semispace
/// heap + `RuntimeContext` + stack in `PpcEmulator`, execute `<main>(ctx)`, and return
/// `(returnValue, linkedImage, ctxAddr)`.
let private compileAndRunFSharp
    (arch: Target.Arch)
    (name: string)
    (source: string)
    (entryArgs: int64 list)
    (semispaceBytes: int)
    (maxSteps: int64) : int64 * LinkedImage * uint64 =

    let tmpDir =
        let baseTmp =
            match Environment.GetEnvironmentVariable "TMPDIR" with
            | null | "" -> Path.Combine(AppContext.BaseDirectory, "ppc-emu-tmp")
            | d -> Path.Combine(d, sprintf "ppc-emu-%d" Environment.ProcessId)
        Directory.CreateDirectory baseTmp |> ignore
        baseTmp
    let srcPath = Path.Combine(tmpDir, sprintf "%s_%A.fs" name arch)
    File.WriteAllText(srcPath, source)

    let mainMod, kernelMod, runtimeModOpt =
        Target.withTarget arch (fun () ->
            let opts = { AotFrontDoor.defaultOptions [ srcPath ] "main" with EntryArgs = entryArgs }
            let m = AotFrontDoor.compile opts
            // Round-trip through on-disk `.rbo` format to verify full RBTAOTM1 serialization!
            let mRt = readModule (writeModule m)
            if mRt.Arch <> arch then failwithf "%s: .rbo round-trip arch mismatch" name
            let k = readModule (writeModule (AotFrontDoor.kernelRuntime ()))
            let r =
                AotFrontDoor.runtimeBuiltinsForAll opts [ mRt; k ]
                |> Option.map (fun rm -> readModule (writeModule rm))
            mRt, k, r)

    let mods = mainMod :: kernelMod :: Option.toList runtimeModOpt
    let provided = mods |> Seq.collect (fun m -> m.Symbols) |> Seq.map (fun s -> s.Name) |> Set.ofSeq
    let undefs =
        mods
        |> List.collect AotFrontDoor.undefinedSymbols
        |> List.filter (fun s -> not (provided.Contains s))
        |> List.distinct
    if not undefs.IsEmpty then
        failwithf "%s (%A): unexpected undefined symbols: %A" name arch undefs

    let memSize = 4 * 1024 * 1024 // 4 MiB Big-Endian RAM
    let img = linkModulesIntoCpu arch memSize mods
    let cpu = img.Cpu

    // Lay out heap window after dataEnd (4 KiB aligned)
    let winBase = (img.DataEnd + 4095UL) &&& ~~~4095UL
    let ctxSize = uint64 Js.IR.RuntimeContextLayout.ContextSize
    let heapBase = winBase + 4096UL
    let ctxAddr = heapBase - ctxSize

    // Copy Big-Endian heap literals to PermanentAreaOffset
    let litSizeAddr = img.Symbols.[AotFrontDoor.HeapLiteralsSizeSymbol]
    let litAddr = img.Symbols.[AotFrontDoor.HeapLiteralsSymbol]
    let litSize = cpu.ReadU64BE(litSizeAddr)
    let permStart = heapBase + uint64 PermanentAreaOffset
    for i = 0 to int litSize - 1 do
        cpu.WriteU8(permStart + uint64 i, cpu.ReadU8(litAddr + uint64 i))
    let permEnd = (permStart + litSize + 7UL) &&& ~~~7UL

    let semiSize = uint64 semispaceBytes
    let fromBase = permEnd
    let toBase = fromBase + semiSize
    let youngLimit = (toBase + semiSize) - heapBase
    let tablesBase = toBase + semiSize
    let cleanerCap = 64UL
    let rootCount = 32UL
    let cleanerBase = tablesBase
    let firedBase = cleanerBase + cleanerCap * 16UL
    let rootBase = firedBase + cleanerCap * 8UL

    // Populate Big-Endian RuntimeContext + NativeHost block
    cpu.WriteU64BE(ctxAddr + uint64 Ctx.AllocPtr, fromBase)
    cpu.WriteU64BE(ctxAddr + uint64 Ctx.AllocEnd, fromBase + semiSize)
    cpu.WriteU64BE(ctxAddr + uint64 Ctx.YoungFromBase, fromBase)
    cpu.WriteU64BE(ctxAddr + uint64 Ctx.YoungToBase, toBase)
    cpu.WriteU64BE(ctxAddr + uint64 Ctx.YoungSize, semiSize)
    cpu.WriteU64BE(ctxAddr + uint64 Ctx.YoungLimit, youngLimit)
    cpu.WriteU64BE(ctxAddr + uint64 Ctx.HeapBase, heapBase)

    cpu.WriteU64BE(ctxAddr + uint64 NH.Magic, uint64 NH.MagicValue)
    cpu.WriteU64BE(ctxAddr + uint64 NH.CleanerBase, cleanerBase)
    cpu.WriteU64BE(ctxAddr + uint64 NH.CleanerCap, cleanerCap)
    cpu.WriteU64BE(ctxAddr + uint64 NH.FiredBase, firedBase)
    cpu.WriteU64BE(ctxAddr + uint64 NH.RootBase, rootBase)
    cpu.WriteU64BE(ctxAddr + uint64 NH.RootCount, rootCount)
    cpu.WriteU64BE(ctxAddr + uint64 NH.PermStart, permStart)
    cpu.WriteU64BE(ctxAddr + uint64 NH.PermEnd, permEnd)

    // Stack at top of RAM (16-byte aligned)
    let stackTop = uint64 (memSize - 0x1000)
    let stopPc = if arch = Target.Ppc64BE then 0x0000DEAD0000UL else 0x0000FFF0UL
    cpu.Gpr.[1] <- stackTop
    cpu.Gpr.[31] <- 0UL
    cpu.Lr <- stopPc
    cpu.SetArg64(0, int64 ctxAddr)
    cpu.Pc <- img.Symbols.[AotFrontDoor.EntrySymbol]

    cpu.RunUntil(stopPc, maxSteps)
    cpu.ReturnValue64(), img, ctxAddr

// ============================================================================
// Program 1: Recursive Fib + Ackermann + Closures + Higher-Order List.map/fold
// ============================================================================

let private prog1Source = """module PpcProg1

let rec fib n =
    if n <= 1 then n
    else fib (n - 1) + fib (n - 2)

let rec ack m n =
    if m = 0 then n + 1
    elif n = 0 then ack (m - 1) 1
    else ack (m - 1) (ack m (n - 1))

let rec myMap (f: int -> int) (xs: int list) : int list =
    match xs with
    | [] -> []
    | h :: t -> f h :: myMap f t

let rec myFold (f: int -> int -> int) (acc: int) (xs: int list) : int =
    match xs with
    | [] -> acc
    | h :: t -> myFold f (f acc h) t

let makeAdder (k: int) =
    let scale = k + 2
    fun (x: int) -> x * scale + k

let main (n: int) =
    let f12 = fib n                       // fib 12 = 144
    let a33 = ack 3 3                     // ack(3,3) = 61
    let fn = makeAdder 3                  // x -> x * 5 + 3
    let xs = [ 1; 2; 3; 4; 5; 6 ]
    let mapped = myMap fn xs              // [8; 13; 18; 23; 28; 33] -> sum = 123
    let folded = myFold (fun a b -> a + b) 0 mapped
    // 144 * 10000 + 61 * 100 + 123 = 1446223
    f12 * 10000 + a33 * 100 + folded
"""

// ============================================================================
// Program 2: Discriminated Unions + Pattern Matching + Arrays + Strings + Records
// ============================================================================

let private prog2Source = """module PpcProg2

type Expr =
    | Lit of int
    | Add of Expr * Expr
    | Mul of Expr * Expr
    | Neg of Expr

type Stats = { Name: string; mutable Score: int; Weights: int[] }

let rec eval e =
    match e with
    | Lit n -> n
    | Add(a, b) -> eval a + eval b
    | Mul(a, b) -> eval a * eval b
    | Neg x -> -(eval x)

let mutable globalCounter = 7L

let main () =
    let tree = Add(Mul(Lit 6, Lit 7), Neg(Add(Lit 2, Lit 3))) // 42 - 5 = 37
    let v = eval tree
    let s = "PowerPC-BE!"
    let mutable charSum = 0
    for i = 0 to s.Length - 1 do
        charSum <- charSum + int s.[i]
    let arr = [| 10; 20; 30; 40; 50 |]
    let st = { Name = s; Score = v; Weights = arr }
    st.Score <- st.Score + st.Weights.[2] + st.Weights.[4] // 37 + 30 + 50 = 117
    globalCounter <- globalCounter + 5L                    // 12
    // Verify string length (11), Big-Endian UTF-16 code units ('P'=80, '!'=33), charSum
    // "PowerPC-BE!" ASCII sum = 80+111+119+101+114+80+67+45+66+69+33 = 885
    if st.Name.Length <> 11 || int st.Name.[0] <> 80 || int st.Name.[10] <> 33 then -1L
    else int64 st.Score * 10000L + int64 charSum * 100L + globalCounter
"""

// ============================================================================
// Program 3: IEEE-754 Double Math (Dot Product + Newton-Raphson Sqrt)
// ============================================================================

let private prog3Source = """module PpcProg3

let dotProduct (a: float[]) (b: float[]) : float =
    let mutable acc = 0.0
    for i = 0 to a.Length - 1 do
        acc <- acc + a.[i] * b.[i]
    acc

let newtonSqrt (x: float) : float =
    let mutable g = x * 0.5
    for _ = 1 to 12 do
        g <- 0.5 * (g + x / g)
    g

let main () =
    let a = [| 1.5; -2.25; 3.5; 4.0 |]
    let b = [| 2.0;  4.0;  2.0; 1.25 |]
    // dot = 3.0 - 9.0 + 7.0 + 5.0 = 6.0
    let d = dotProduct a b
    // newtonSqrt(144.0) = 12.0, newtonSqrt(2.0) ~= 1.4142135623730951
    let s1 = newtonSqrt 144.0
    let s2 = newtonSqrt 2.0
    let scaled = int64 (s2 * 1000000.0) // 1414213
    let total = int64 (d * 10.0 + s1) * 10000000L + scaled // 72 * 10_000_000 + 1414213 = 721414213
    total
"""

// ============================================================================
// Program 4: Cheney Two-Space GC Stress Test (Multiple Big-Endian GC Cycles!)
// ============================================================================

let private prog4Source = """module PpcProg4

type CompilerIntrinsicAttribute(name: string) =
    inherit System.Attribute()

module Native =
    [<CompilerIntrinsic("ctx_self_addr")>]
    let ctxSelfAddr () : int64 = 0L
    [<CompilerIntrinsic("ctx_read64")>]
    let ctxRead64 (off: int64) : int64 = 0L
    [<CompilerIntrinsic("ctx_write64")>]
    let ctxWrite64 (off: int64) (v: int64) : unit = ()
    [<CompilerIntrinsic("cleaner_add")>]
    let cleanerAdd (o: int list) (cookie: int64) : int64 = 0L
    [<CompilerIntrinsic("gc_collect")>]
    let gcCollect () : int64 = 0L

type Node = { Id: int; Payload: string; Next: Node option }

let rec sumNodes (acc: int) (n: Node option) =
    match n with
    | None -> acc
    | Some node -> sumNodes (acc + node.Id + node.Payload.Length) node.Next

let main () =
    // Build a live linked structure + register a live cleaner and a dead cleaner
    let mutable live : Node option = None
    for i = 1 to 20 do
        live <- Some { Id = i; Payload = "PPC-GC"; Next = live }
    let liveList = [ 10; 20; 30 ]
    Native.cleanerAdd liveList 0x1111L |> ignore
    let deadList = [ 99; 88 ]
    Native.cleanerAdd deadList 0x2222L |> ignore

    // Allocate lots of short-lived garbage arrays to trigger multiple automatic Cheney GC cycles
    // in a 32 KiB semispace!
    let mutable churn = 0
    for round = 1 to 120 do
        let garbage = Array.zeroCreate<byte> 1024
        garbage.[0] <- byte (round &&& 0xFF)
        garbage.[1023] <- byte ((round * 3) &&& 0xFF)
        churn <- churn + int garbage.[0] + int garbage.[1023]

    // Trigger one explicit collection as well
    let liveBytes = Native.gcCollect ()
    // Verify live graph survived every GC cycle intact!
    // sum(1..20) = 210; 20 * len("PPC-GC") = 120 -> nodeSum = 330
    let nodeSum = sumNodes 0 live
    let listSum =
        match liveList with
        | [ a; b; c ] -> a + b + c
        | _ -> -999
    if liveBytes <= 0L || nodeSum <> 330 || listSum <> 60 then -1L
    else int64 (nodeSum * 1000 + listSum)
"""

// ============================================================================
// Program 5: Real ChaCha20 RFC 8439 §2.3.2 & §2.4.2 Test Vector (Straight F#!)
// ============================================================================

let private prog5Source = """module PpcProg5

let inline rotl32 (x: uint32) (n: int) : uint32 =
    (x <<< n) ||| (x >>> (32 - n))

let quarterRound (s: uint32[]) (a: int) (b: int) (c: int) (d: int) =
    s.[a] <- s.[a] + s.[b]; s.[d] <- rotl32 (s.[d] ^^^ s.[a]) 16
    s.[c] <- s.[c] + s.[d]; s.[b] <- rotl32 (s.[b] ^^^ s.[c]) 12
    s.[a] <- s.[a] + s.[b]; s.[d] <- rotl32 (s.[d] ^^^ s.[a]) 8
    s.[c] <- s.[c] + s.[d]; s.[b] <- rotl32 (s.[b] ^^^ s.[c]) 7

let chacha20Block (key: uint32[]) (counter: uint32) (nonce: uint32[]) (out: uint32[]) =
    let s = Array.zeroCreate<uint32> 16
    s.[0] <- 0x61707865u
    s.[1] <- 0x3320646eu
    s.[2] <- 0x79622d32u
    s.[3] <- 0x6b206574u
    for i = 0 to 7 do s.[4 + i] <- key.[i]
    s.[12] <- counter
    s.[13] <- nonce.[0]
    s.[14] <- nonce.[1]
    s.[15] <- nonce.[2]
    let w = Array.zeroCreate<uint32> 16
    for i = 0 to 15 do w.[i] <- s.[i]
    for _ = 1 to 10 do
        quarterRound w 0 4 8 12
        quarterRound w 1 5 9 13
        quarterRound w 2 6 10 14
        quarterRound w 3 7 11 15
        quarterRound w 0 5 10 15
        quarterRound w 1 6 11 12
        quarterRound w 2 7 8 13
        quarterRound w 3 4 9 14
    for i = 0 to 15 do out.[i] <- w.[i] + s.[i]

let main () =
    // RFC 8439 §2.3.2 key = 00:01:02:...:1f (as 8 little-endian uint32 words)
    let key =
        [| 0x03020100u; 0x07060504u; 0x0b0a0908u; 0x0f0e0d0cu
           0x13121110u; 0x17161514u; 0x1b1a1918u; 0x1f1e1d1cu |]
    // RFC 8439 §2.3.2 nonce = 00:00:00:09:00:00:00:4a:00:00:00:00, counter = 1
    let nonce232 = [| 0x09000000u; 0x4a000000u; 0x00000000u |]
    let expected232 =
        [| 0xe4e7f110u; 0x15593bd1u; 0x1fdd0f50u; 0xc47120a3u
           0xc7f4d1c7u; 0x0368c033u; 0x9aaa2204u; 0x4e6cd4c3u
           0x466482d2u; 0x09aa9f07u; 0x05d7c214u; 0xa2028bd9u
           0xd19c12b5u; 0xb94e16deu; 0xe883d0cbu; 0x4e3c50a2u |]
    let out = Array.zeroCreate<uint32> 16
    chacha20Block key 1u nonce232 out
    let mutable mismatches = 0
    for i = 0 to 15 do
        if out.[i] <> expected232.[i] then mismatches <- mismatches + 1

    // Also verify RFC 8439 §2.4.2 first 4 ciphertext bytes ("Ladies and Gentlemen..." XOR keystream)
    // nonce = 00:00:00:00:00:00:00:4a:00:00:00:00, counter = 1
    // Plaintext[0..3] = "Ladi" = 0x4C 0x61 0x64 0x69 (LE u32 = 0x6964614Cu)
    // Expected ciphertext[0..3] = 0x6e 0x2e 0x35 0x9a (LE u32 = 0x9a352e6eu)
    let nonce242 = [| 0x00000000u; 0x4a000000u; 0x00000000u |]
    chacha20Block key 1u nonce242 out
    let ct0 = out.[0] ^^^ 0x6964614Cu
    if mismatches <> 0 then int64 (-mismatches)
    elif ct0 <> 0x9a352e6eu then -1000L
    else int64 ct0
"""

// ============================================================================
// Program 6: Freestanding Open Firmware / G5 / G4 Bare-Metal Kernel Entry Stub
// ============================================================================

let private prog6KernelSource = """module PpcKernelStub

type CompilerIntrinsicAttribute(name: string) =
    inherit System.Attribute()

module Native =
    [<CompilerIntrinsic("ctx_self_addr")>]
    let ctxSelfAddr () : int64 = 0L
    [<CompilerIntrinsic("ctx_read64")>]
    let ctxRead64 (off: int64) : int64 = 0L
    [<CompilerIntrinsic("ctx_write64")>]
    let ctxWrite64 (off: int64) (v: int64) : unit = ()
    [<CompilerIntrinsic("gc_collect")>]
    let gcCollect () : int64 = 0L

let write64 (addr: int64) (v: int64) =
    Native.ctxWrite64 (addr - Native.ctxSelfAddr ()) v

let main () =
    // Read BootInfo pointer from NativeHost.BootInfo (-320 from ctx? No: BootInfo offset = NativeHost.BootInfo)
    // Verify we have a live heap, Big-Endian string literal, and working Cheney GC!
    let banner = "RBT-OS/PowerPC-OF"
    let arr = [| 100L; 200L; 300L |]
    let live = Native.gcCollect ()
    // Write proof magic + checksum to fixed scratch address 0x00008000 in emulator RAM!
    let proofAddr = 0x8000L
    let check = int64 banner.Length * 1000L + arr.[0] + arr.[1] + arr.[2] + (if live > 0L then 1L else 0L)
    // 17 * 1000 + 600 + 1 = 17601
    write64 proofAddr 0x5242545050434245L // "RBTPPCBE"
    write64 (proofAddr + 8L) check
    check
"""

let private runKernelBootProof (arch: Target.Arch) =
    let tag = if arch = Target.Ppc64BE then "PPC64-BE (G5 970 / Cell PPE)" else "PPC32-BE (G4 7447A)"
    let tmpDir =
        let baseTmp =
            match Environment.GetEnvironmentVariable "TMPDIR" with
            | null | "" -> Path.Combine(AppContext.BaseDirectory, "ppc-emu-tmp")
            | d -> Path.Combine(d, sprintf "ppc-emu-%d" Environment.ProcessId)
        Directory.CreateDirectory baseTmp |> ignore
        baseTmp
    let srcPath = Path.Combine(tmpDir, sprintf "kernel_stub_%A.fs" arch)
    File.WriteAllText(srcPath, prog6KernelSource)

    // Use a 256 KiB stack window so the total boot window fits easily in 4 MiB RAM!
    let win : Stubs.KernelWindow = { StackBytes = 0x20000L; CleanerCap = 64L; RootCount = 32L }

    let mainMod, kernelMod, runtimeModOpt =
        Target.withTarget arch (fun () ->
            let opts = AotFrontDoor.defaultOptions [ srcPath ] "main"
            let m = readModule (writeModule (AotFrontDoor.compile opts))
            let k = readModule (writeModule (Stubs.runtimeModule win (Some "rt_gc_collect")))
            let r =
                AotFrontDoor.runtimeBuiltinsForAll opts [ m; k ]
                |> Option.map (fun rm -> readModule (writeModule rm))
            m, k, r)

    let mods = mainMod :: kernelMod :: Option.toList runtimeModOpt
    let provided = mods |> Seq.collect (fun m -> m.Symbols) |> Seq.map (fun s -> s.Name) |> Set.ofSeq
    let undefs =
        mods
        |> List.collect AotFrontDoor.undefinedSymbols
        |> List.filter (fun s -> not (provided.Contains s))
        |> List.distinct
    if not undefs.IsEmpty then
        failwithf "Kernel boot (%s): unexpected undefined symbols: %A" tag undefs

    let memSize = 4 * 1024 * 1024
    let img = linkModulesIntoCpu arch memSize mods
    let cpu = img.Cpu

    // Open Firmware BootInfo struct at 0x4000 with WindowBase (+0x90) & WindowBytes (+0x98) in Big-Endian!
    let bootInfoAddr = 0x4000UL
    let winBase = (img.DataEnd + 4095UL) &&& ~~~4095UL
    let winBytes = 0x100000UL // 1 MiB boot heap+stack window
    cpu.WriteU64BE(bootInfoAddr + uint64 Stubs.BootInfo.WindowBase, winBase)
    cpu.WriteU64BE(bootInfoAddr + uint64 Stubs.BootInfo.WindowBytes, winBytes)

    // Enter bare-metal `rt_kernel_start(bootInfoAddr, <main>)`!
    cpu.Gpr.[1] <- 0xF000UL
    cpu.SetArg64(0, int64 bootInfoAddr)
    cpu.SetArg64(1, int64 img.Symbols.[AotFrontDoor.EntrySymbol])
    cpu.Pc <- img.Symbols.["rt_kernel_start"]

    let mutable haltedTrap = -1
    try
        cpu.RunUntil(0xDEAD0000UL, 5000000L)
    with :? TrapException as tx ->
        haltedTrap <- tx.Code

    if haltedTrap <> 0x53 then
        failwithf "Kernel boot (%s): expected clean halt trap 0x53, got 0x%X" tag haltedTrap

    let magic = cpu.ReadU64BE(0x8000UL)
    let check = cpu.ReadU64BE(0x8008UL)
    if magic <> 0x5242545050434245UL || check <> 17601UL then
        failwithf "Kernel boot (%s): proof mismatch magic=0x%X check=%d (expected 0x5242545050434245, 17601)" tag magic check

    // Also verify NativeHost.Magic was initialized inside the boot window in Big-Endian!
    let ctxSize = uint64 Js.IR.RuntimeContextLayout.ContextSize
    let ctxAddr = winBase + 4096UL - ctxSize
    let hostMagic = cpu.ReadU64BE(ctxAddr + uint64 NH.Magic)
    if hostMagic <> uint64 NH.MagicValue then
        failwithf "Kernel boot (%s): NativeHost.Magic mismatch: 0x%X" tag hostMagic

    printfn "  PASS: [%s] Freestanding Open Firmware rt_kernel_start boot (0 undefs, trap=0x53, magic=RBTPPCBE, check=%d, %d insns)"
        tag check cpu.Steps

let private runAllForArch (arch: Target.Arch) =
    let tag = if arch = Target.Ppc64BE then "PPC64-BE" else "PPC32-BE"

    // Program 1: Fib + Ackermann + Closures + List.map/fold
    let r1, img1, _ = compileAndRunFSharp arch "prog1_fib_ack_closures" prog1Source [ 12L ] (128 * 1024) 20000000L
    if r1 <> 1446223L then failwithf "%s Program 1 failed: got %d, expected 1446223" tag r1
    printfn "  PASS: [%s] Program 1: Fib(12)+Ack(3,3)+Closures+List.map/fold = %d (%d insns)" tag r1 img1.Cpu.Steps

    // Program 2: DUs + Pattern Matching + Arrays + Strings + Records + Static Globals
    let r2, img2, _ = compileAndRunFSharp arch "prog2_du_str_arr" prog2Source [] (128 * 1024) 10000000L
    if r2 <> 1258512L then failwithf "%s Program 2 failed: got %d, expected 1258512" tag r2
    printfn "  PASS: [%s] Program 2: DUs+Match+Arrays+BE Strings+Records+Statics = %d (%d insns)" tag r2 img2.Cpu.Steps

    // Program 3: IEEE-754 Double Math (Dot Product + Newton Sqrt)
    let r3, img3, _ = compileAndRunFSharp arch "prog3_ieee754_double" prog3Source [] (128 * 1024) 10000000L
    if r3 <> 721414213L then failwithf "%s Program 3 failed: got %d, expected 721414213" tag r3
    printfn "  PASS: [%s] Program 3: IEEE-754 Double DotProduct+NewtonSqrt = %d (%d insns)" tag r3 img3.Cpu.Steps

    // Program 4: Cheney Two-Space GC Stress Test (32 KiB semispace -> forces 4+ automatic GC cycles!)
    let r4, img4, ctx4 = compileAndRunFSharp arch "prog4_cheney_gc" prog4Source [] (32 * 1024) 50000000L
    let gcCount = img4.Cpu.ReadU64BE(ctx4 + uint64 NH.GcCount)
    let firedCount = img4.Cpu.ReadU64BE(ctx4 + uint64 NH.FiredCount)
    let cleanerCount = img4.Cpu.ReadU64BE(ctx4 + uint64 NH.CleanerCount)
    if r4 <> 330060L then failwithf "%s Program 4 failed: got %d, expected 330060" tag r4
    if gcCount < 4UL then failwithf "%s Program 4: expected >= 4 Cheney GC cycles, got %d" tag gcCount
    if cleanerCount <> 1UL || firedCount <> 1UL then
        failwithf "%s Program 4: expected 1 surviving cleaner + 1 fired dead cleaner, got live=%d fired=%d" tag cleanerCount firedCount
    printfn "  PASS: [%s] Program 4: Cheney Two-Space GC Stress (%d BE GC cycles, liveCleaners=%d, fired=%d, result=%d, %d insns)"
        tag gcCount cleanerCount firedCount r4 img4.Cpu.Steps

    // Program 5: Real ChaCha20 RFC 8439 §2.3.2 (all 16 words) & §2.4.2 Test Vector
    let r5, img5, _ = compileAndRunFSharp arch "prog5_chacha20_rfc8439" prog5Source [] (128 * 1024) 20000000L
    if r5 <> int64 0x9a352e6eu then failwithf "%s Program 5 (ChaCha20) failed: got 0x%X, expected 0x9A352E6E" tag r5
    printfn "  PASS: [%s] Program 5: ChaCha20 RFC 8439 §2.3.2 (16/16 words) & §2.4.2 (ct0=0x%08X) bit-exact (%d insns)"
        tag (uint32 r5) img5.Cpu.Steps

    // Program 6: Open Firmware / G5 / G4 bare-metal kernel entry stub boot
    runKernelBootProof arch

let runAll () : int =
    printfn "\n=== PowerPC Big-Endian End-to-End F# Execution Proofs (PPC64-BE & PPC32-BE) ==="
    try
        runAllForArch Target.Ppc64BE
        runAllForArch Target.Ppc32BE
        0
    with ex ->
        printfn "  FAIL: PpcEmuTests: %s" (ex.ToString())
        1
