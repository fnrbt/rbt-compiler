/// The crypto pack (compiler/Crypto): every crypto_* builtin is a SysV call from JIT code into the
/// linked routine blob. Each case runs natively and compares against .NET (System.Security.Cryptography)
/// or a published test vector, on the software paths (feat = 0) and the hardware paths (feat = what
/// crypto_cpu_features reports). One case goes through intrinsic stubs and the F# front end, with
/// computed (register) arguments and stack arguments.
module TestNative.CryptoPackTests

open System
open System.Runtime.InteropServices
open System.Security.Cryptography
open Js.IR
open Js.IR.Types
open Js.IR.CompileTarget
open Js.Runtime

module HL = Js.IR.HighLang

let private lit (n: int64) = HL.Lit(HL.LInt n)
let private call name (args: int64 list) = HL.semanticBuiltin SemanticDomains.MachineSemantics name (args |> List.map lit)

/// Run `main` (straight-line builtin calls) natively; its result.
let private run (main: HL.Expr) : int64 =
    use table = new NativeFuncTable.NativeFuncTable(64)
    let low =
        NativeFuncTable.withLoweringHooks table (fun () ->
            let cps = Pipeline.compile { HL.Module.Main = main }
            LowerToLowIR.lowerProgram (Linearity.linearizeProgram cps) false false)
    let r, _, _ = SemispaceRuntime.compileAndRunNative (1 <<< 20) true None BuiltinRegistry.empty table low
    r

let private calls (xs: HL.Expr list) = List.reduceBack (fun a b -> HL.Seq(a, b)) xs

/// A bump arena of unmanaged memory for inputs and outputs.
type private Arena(size: int) =
    let mem = NativeMemory.AlignedAlloc(unativeint size, 64un)
    let baseAddr = int64 (NativeInterop.NativePtr.toNativeInt (NativeInterop.NativePtr.ofVoidPtr<byte> mem))
    let mutable next = 0L
    do NativeMemory.Clear(mem, unativeint size)
    member _.Alloc(n: int) =
        let p = baseAddr + next
        next <- (next + int64 n + 63L) &&& ~~~63L
        if next > int64 size then failwith "arena full"
        p
    member this.Put(bytes: byte[]) =
        let p = this.Alloc(max 1 bytes.Length)
        Marshal.Copy(bytes, 0, nativeint p, bytes.Length)
        p
    member _.Get(p: int64, n: int) =
        let b = Array.zeroCreate<byte> n
        Marshal.Copy(nativeint p, b, 0, n)
        b
    member _.Reset() =
        NativeMemory.Clear(mem, unativeint size)
        next <- 0L
    interface IDisposable with
        member _.Dispose() = NativeMemory.AlignedFree mem

let private bytesOf (seed: int) (n: int) = Array.init n (fun i -> byte ((i * 131 + seed * 17 + 7) &&& 0xFF))
let private unhex (s: string) = Convert.FromHexString(s.Replace(" ", ""))

type private Case = { Name: string; Run: Arena -> int64 -> bool }

let private hashCases : Case list =
    [ for (alg, name, expected, outLen) in
            [ 1L, "SHA-1", (fun (d: byte[]) -> SHA1.HashData d), 20
              3L, "SHA-256", (fun d -> SHA256.HashData d), 32
              4L, "SHA-384", (fun d -> SHA384.HashData d), 48
              5L, "SHA-512", (fun d -> SHA512.HashData d), 64 ] ->
        { Name = "crypto_hash " + name
          Run = fun ar feat ->
            let data = bytesOf 1 1000
            let d, out = ar.Put data, ar.Alloc outLen
            run (call "crypto_hash" [ alg; out; d; 1000L; feat ]) |> ignore
            ar.Get(out, outLen) = expected data } ]

let private macCases : Case list =
    [ { Name = "crypto_hash_init/update/final (streaming SHA-256)"
        Run = fun ar feat ->
            let data = bytesOf 2 777
            let d, ctx, out = ar.Put data, ar.Alloc 224, ar.Alloc 32
            run (calls [ call "crypto_hash_init" [ ctx; 3L ]
                         call "crypto_hash_update" [ ctx; d; 100L; feat ]
                         call "crypto_hash_update" [ ctx; d + 100L; 677L; feat ]
                         call "crypto_hash_final" [ ctx; out; feat ] ]) |> ignore
            ar.Get(out, 32) = SHA256.HashData data }
      { Name = "crypto_hmac SHA-256"
        Run = fun ar feat ->
            let key, msg = bytesOf 3 40, bytesOf 4 200
            let k, m, out = ar.Put key, ar.Put msg, ar.Alloc 32
            run (call "crypto_hmac" [ 3L; out; k; 40L; m; 200L; feat ]) |> ignore
            ar.Get(out, 32) = HMACSHA256.HashData(key, msg) }
      { Name = "crypto_hkdf_extract/expand SHA-256"
        Run = fun ar feat ->
            let ikm, salt, info = bytesOf 5 22, bytesOf 6 13, bytesOf 7 10
            let i, s, f, prk, okm = ar.Put ikm, ar.Put salt, ar.Put info, ar.Alloc 32, ar.Alloc 42
            run (calls [ call "crypto_hkdf_extract" [ 3L; prk; s; 13L; i; 22L; feat ]
                         call "crypto_hkdf_expand" [ 3L; okm; 42L; prk; 32L; f; 10L; feat ] ]) |> ignore
            ar.Get(okm, 42) = HKDF.DeriveKey(HashAlgorithmName.SHA256, ikm, 42, salt, info) } ]

let private aesCases : Case list =
    [ for keyLen in [ 16; 32 ] ->
        { Name = sprintf "crypto_aes_init + ecb/cbc encrypt and decrypt (AES-%d)" (keyLen * 8)
          Run = fun ar feat ->
            let key, iv, pt = bytesOf 8 keyLen, bytesOf 9 16, bytesOf 10 64
            let k, v, p = ar.Put key, ar.Put iv, ar.Put pt
            let ctx, ecb, cbc, back = ar.Alloc 1472, ar.Alloc 64, ar.Alloc 64, ar.Alloc 64
            let rounds =
                run (call "crypto_aes_init" [ ctx; k; int64 keyLen; feat ])
            run (calls [ call "crypto_aes_ecb_encrypt" [ ctx; p; ecb; 4L; feat ]
                         call "crypto_aes_cbc_encrypt" [ ctx; v; p; cbc; 4L; feat ]
                         call "crypto_aes_ecb_decrypt" [ ctx; ecb; back; 4L; feat ] ]) |> ignore
            use aes = Aes.Create()
            aes.Key <- key
            rounds = (if keyLen = 16 then 10L else 14L)
            && ar.Get(ecb, 64) = aes.EncryptEcb(pt, PaddingMode.None)
            && ar.Get(cbc, 64) = aes.EncryptCbc(pt, iv, PaddingMode.None)
            && ar.Get(back, 64) = pt } ]

let private otherCases : Case list =
    [ { Name = "crypto_aes_gcm_encrypt/decrypt (AES-256, 11 args: 5 on the stack)"
        Run = fun ar feat ->
            let key, iv, aad, pt = bytesOf 11 32, bytesOf 12 12, bytesOf 13 20, bytesOf 14 100
            let k, v, a, p = ar.Put key, ar.Put iv, ar.Put aad, ar.Put pt
            let ctx, ct, tag, back = ar.Alloc 1472, ar.Alloc 100, ar.Alloc 16, ar.Alloc 100
            let ok =
                run (calls [ call "crypto_aes_init" [ ctx; k; 32L; feat ]
                             call "crypto_aes_gcm_encrypt" [ ctx; v; 12L; a; 20L; p; ct; 100L; tag; 16L; feat ]
                             call "crypto_aes_gcm_decrypt" [ ctx; v; 12L; a; 20L; ct; back; 100L; tag; 16L; feat ] ])
            let refCt, refTag = Array.zeroCreate<byte> 100, Array.zeroCreate<byte> 16
            use gcm = new AesGcm(key, 16)
            gcm.Encrypt(iv, pt, refCt, refTag, aad)
            ar.Get(ct, 100) = refCt && ar.Get(tag, 16) = refTag && ar.Get(back, 100) = pt && ok = 1L }
      { Name = "crypto_chacha20_poly1305_encrypt (8 args: 2 on the stack)"
        Run = fun ar _ ->
            let key, nonce, aad, pt = bytesOf 15 32, bytesOf 16 12, bytesOf 17 9, bytesOf 18 75
            let k, n, a, p = ar.Put key, ar.Put nonce, ar.Put aad, ar.Put pt
            let ct, tag = ar.Alloc 75, ar.Alloc 16
            run (call "crypto_chacha20_poly1305_encrypt" [ k; n; a; 9L; p; ct; 75L; tag ]) |> ignore
            if not ChaCha20Poly1305.IsSupported then
                printfn "  (.NET has no ChaCha20Poly1305 here: ran without a reference comparison)"
                true
            else
                let refCt, refTag = Array.zeroCreate<byte> 75, Array.zeroCreate<byte> 16
                use c = new ChaCha20Poly1305(key)
                c.Encrypt(nonce, pt, refCt, refTag, aad)
                ar.Get(ct, 75) = refCt && ar.Get(tag, 16) = refTag }
      { Name = "crypto_x25519 (RFC 7748 5.2 vector 1)"
        Run = fun ar _ ->
            let s = ar.Put(unhex "a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4")
            let u = ar.Put(unhex "e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c")
            let out = ar.Alloc 32
            let ok = run (call "crypto_x25519" [ out; s; u ])
            ok = 1L && ar.Get(out, 32) = unhex "c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552" }
      { Name = "crypto_ed25519_pubkey (RFC 8032 test 1)"
        Run = fun ar feat ->
            let sk = ar.Put(unhex "9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60")
            let pk = ar.Alloc 32
            run (call "crypto_ed25519_pubkey" [ pk; sk; feat ]) |> ignore
            ar.Get(pk, 32) = unhex "d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a" }
      { Name = "crypto_p256_base_mul (against .NET ECDsa)"
        Run = fun ar _ ->
            let d = bytesOf 19 32
            d.[0] <- 0x5Auy   // below the group order
            let s, out = ar.Put d, ar.Alloc 64
            run (call "crypto_p256_base_mul" [ out; s ]) |> ignore
            use ec = ECDsa.Create(ECParameters(Curve = ECCurve.NamedCurves.nistP256, D = d))
            let q = ec.ExportParameters(false).Q
            ar.Get(out, 64) = Array.append q.X q.Y }
      { Name = "crypto_ct_eq"
        Run = fun ar _ ->
            let a, b, c = ar.Put(bytesOf 20 33), ar.Put(bytesOf 20 33), ar.Put(Array.append (bytesOf 20 32) [| 0uy |])
            run (call "crypto_ct_eq" [ a; b; 33L ]) = 1L && run (call "crypto_ct_eq" [ a; c; 33L ]) = 0L }
      { Name = "crypto_rand_fill (RDRAND, when present)"
        Run = fun ar feat ->
            if feat &&& 8L = 0L then true
            else
                let out = ar.Alloc 64
                run (call "crypto_rand_fill" [ out; 64L; 0L ]) = 1L && ar.Get(out, 64) |> Array.exists (fun b -> b <> 0uy) } ]

let private cases = hashCases @ macCases @ aesCases @ otherCases

/// Intrinsic stubs through the F# front end: computed arguments, 11 of them.
let private stubSource =
    String.concat "\n"
        [ "module CryptoStubs"
          "type CompilerIntrinsicAttribute(name: string) ="
          "    inherit System.Attribute()"
          "[<CompilerIntrinsic(\"crypto_aes_init\")>]"
          "let aesInit (ctx: int64) (key: int64) (keyLen: int) (feat: int) : int = 0"
          "[<CompilerIntrinsic(\"crypto_aes_gcm_encrypt\")>]"
          "let gcmEncrypt (ctx: int64) (iv: int64) (ivLen: int) (aad: int64) (aadLen: int) (inp: int64) (out: int64) (len: int) (tag: int64) (tagLen: int) (feat: int) : int = 0"
          "[<CompilerIntrinsic(\"crypto_cpu_features\")>]"
          "let cpuFeatures () : int = 0"
          // b: key 32 @0, iv 12 @64, aad 20 @128, pt 100 @192, ctx @512, ct @2048, tag @2304
          "let main (b: int64) : int64 ="
          "    let feat = cpuFeatures ()"
          "    let mutable total = 0"
          "    for i in 0 .. 1 do"
          "        let f = if i = 0 then 0 else feat"
          "        let r = aesInit (b + 512L) b 32 f"
          "        total <- total + r + gcmEncrypt (b + 512L) (b + 64L) 12 (b + 128L) 20 (b + 192L) (b + 2048L + int64 (i * 128)) 100 (b + 2304L + int64 (i * 16)) 16 f"
          "    int64 total"
          "" ]

let private stubCase () =
    use ar = new Arena(1 <<< 16)
    let key, iv, aad, pt = bytesOf 11 32, bytesOf 12 12, bytesOf 13 20, bytesOf 14 100
    let b = ar.Alloc 4096
    for (off, data) in [ 0, key; 64, iv; 128, aad; 192, pt ] do Marshal.Copy(data, 0, nativeint (b + int64 off), data.Length)
    let got = FrontendNativeTests.runSource "crypto" stubSource b
    let refCt, refTag = Array.zeroCreate<byte> 100, Array.zeroCreate<byte> 16
    use gcm = new AesGcm(key, 16)
    gcm.Encrypt(iv, pt, refCt, refTag, aad)
    // aesInit returns 14 rounds twice; gcm encrypt returns its status (counted, not checked here)
    let okRounds = got >= 28L
    okRounds
    && [ 0; 1 ] |> List.forall (fun i ->
        ar.Get(b + 2048L + int64 (i * 128), 100) = refCt && ar.Get(b + 2304L + int64 (i * 16), 16) = refTag)

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private Fn4 = delegate of int64 * int64 * int64 * int64 -> int64
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private Fn11 =
    delegate of int64 * int64 * int64 * int64 * int64 * int64 * int64 * int64 * int64 * int64 * int64 -> int64

/// AOT: a crypto call is a relocation against the routine's own symbol. `routinesModule` built from
/// the module's undefined crypto_* symbols resolves all of them under `linkStatic`, linked after a
/// module whose only function has an odd size; every routine starts 64-byte aligned, and the linked
/// routines (internal helper calls patched by the linker) still produce the AES-GCM reference.
let private aotCase (features: int64) =
    let low =
        let cps =
            Pipeline.compile
                { HL.Module.Main =
                    calls [ call "crypto_aes_init" [ 0x1000L; 0x2000L; 32L; 0L ]
                            call "crypto_aes_gcm_encrypt" [ 0x1000L; 0x2000L; 12L; 0x3000L; 20L; 0x4000L; 0x5000L; 100L; 0x6000L; 16L; 0L ] ] }
        LowerToLowIR.lowerProgram (Linearity.linearizeProgram cps) false false
    let opts : LowCodeGen.AotCompileOptions =
        { Target = { Arch = Js.Asm.Target.current; Gc = GcPolicy.semispaceCheney; Link = AotSymbolic }
          ExportedSymbols = Set.ofList [ "<main>" ]; ExternalBuiltinSymbols = Map.empty
          GcTrampolineSymbol = Some "rt_gc"; HeapExhaustedSymbol = Some "rt_oom"; OldAllocSymbol = None
          DropUnreachableFunctions = true }
    let m = LowCodeGen.compileProgramToAotModule BuiltinRegistry.empty low false opts
    let defined = m.Symbols |> Array.map _.Name |> Set.ofArray
    let roots =
        m.Relocations |> Array.map _.Symbol
        |> Array.filter (fun s -> s.StartsWith "crypto_" && not (defined.Contains s)) |> Array.distinct |> List.ofArray
    let r = Js.CryptoBackend.Pack.routinesModule roots
    let odd : Js.Asm.AotObject.AotModule =
        { Js.Asm.AotObject.emptyModule Js.Asm.Target.X64 with
            Text = [| 0x90uy; 0x90uy; 0xC3uy |]
            Symbols = [| { Name = "odd_fn"; Section = ".text"; Offset = 0; Size = 3; IsExported = true; Align = 0 } |] }
    let linked = Js.Asm.AotObject.linkStatic [ odd; m; r ] [ "odd_fn"; "<main>" ]
    // And through the file format.
    let linked = Js.Asm.AotObject.readModule (Js.Asm.AotObject.writeModule linked)
    let unresolved = linked.Relocations |> Array.filter (fun x -> x.Symbol.StartsWith "crypto_") |> Array.map _.Symbol
    let routineSyms =
        let names = r.Symbols |> Array.map _.Name |> Set.ofArray
        linked.Symbols |> Array.filter (fun s -> names.Contains s.Name)
    let aligned = routineSyms |> Array.forall (fun s -> s.Offset % 64 = 0 && s.Align = 64)
    let offsetOf name = (linked.Symbols |> Array.find (fun s -> s.Name = name)).Offset
    // Run the linked routines from executable memory (page-aligned, so 64-alignment is absolute).
    let mem = Js.Asm.Memory.allocateExecutable linked.Text.Length
    try
        Js.Asm.Memory.copyCode linked.Text mem
        let fn4 = Marshal.GetDelegateForFunctionPointer<Fn4>(mem + nativeint (offsetOf "crypto_aes_init"))
        let fn11 = Marshal.GetDelegateForFunctionPointer<Fn11>(mem + nativeint (offsetOf "crypto_aes_gcm_encrypt"))
        use ar = new Arena(1 <<< 16)
        let key, iv, aad, pt = bytesOf 11 32, bytesOf 12 12, bytesOf 13 20, bytesOf 14 100
        let refCt, refTag = Array.zeroCreate<byte> 100, Array.zeroCreate<byte> 16
        use gcm = new AesGcm(key, 16)
        gcm.Encrypt(iv, pt, refCt, refTag, aad)
        let runsOk =
            List.distinct [ 0L; features ] |> List.forall (fun feat ->
                ar.Reset()
                let k, v, a, p = ar.Put key, ar.Put iv, ar.Put aad, ar.Put pt
                let ctx, ct, tag = ar.Alloc 1472, ar.Alloc 100, ar.Alloc 16
                let rounds = fn4.Invoke(ctx, k, 32L, feat)
                fn11.Invoke(ctx, v, 12L, a, 20L, p, ct, 100L, tag, 16L, feat) |> ignore
                rounds = 14L && ar.Get(ct, 100) = refCt && ar.Get(tag, 16) = refTag)
        if not (unresolved.Length = 0 && aligned && runsOk && routineSyms.Length > 2) then
            printfn "  (aot: unresolved=%A aligned=%b runs=%b routines=%d)" unresolved aligned runsOk routineSyms.Length
        unresolved.Length = 0 && aligned && runsOk && routineSyms.Length > 2
    finally
        Js.Asm.Memory.freeExecutable mem linked.Text.Length

let runAll () : int =
    printfn "\n  Crypto pack"
    if Js.Asm.Target.host <> Js.Asm.Target.X64 then
        printfn "  SKIP: crypto routines are x86-64 (host is %A)" Js.Asm.Target.host
        0
    else
    Backend.install Js.CryptoBackend.Pack.pack
    let features = run (call "crypto_cpu_features" [])
    printfn "  crypto_cpu_features = 0x%x" features
    use ar = new Arena(1 <<< 20)
    let mutable failures = 0
    for c in cases do
        for feat in List.distinct [ 0L; features ] do
            ar.Reset()
            let label = sprintf "%s [feat 0x%x]" c.Name feat
            try
                if c.Run ar feat then printfn "  PASS: %s" label
                else
                    printfn "  FAIL: %s" label
                    failures <- failures + 1
            with ex ->
                printfn "  FAIL: %s: %s" label (ex.Message.Split('\n').[0])
                failures <- failures + 1
    try
        if aotCase features then
            printfn "  PASS: crypto AOT: routinesModule resolves every crypto_* reloc under linkStatic (after an odd-sized unit), routines 64-aligned, linked AES-GCM matches .NET"
        else
            printfn "  FAIL: crypto AOT relocation / linkRoutines"
            failures <- failures + 1
    with ex ->
        printfn "  FAIL: crypto AOT: %s" (ex.Message.Split('\n').[0])
        failures <- failures + 1
    try
        if stubCase () then printfn "  PASS: crypto stubs through the front end (GCM, computed + stack args, feat 0 and hw)"
        else
            printfn "  FAIL: crypto stubs through the front end"
            failures <- failures + 1
    with ex ->
        printfn "  FAIL: crypto stubs through the front end: %s" (ex.Message.Split('\n').[0])
        failures <- failures + 1
    failures
