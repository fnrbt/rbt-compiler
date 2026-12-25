/// The JS-free runtime builtins (compiler/Runtime/NativeBuiltins.fs, compiler/FSharp/FSharpNativeRuntime.fs):
/// called from HighLang programs run natively in SemispaceRuntime, compiled into an AOT module, and
/// the string object layout the AOT literal area uses.
module TestNative.NativeBuiltinsTests

open System
open System.Runtime.InteropServices
open Js.IR
open Js.IR.Types
open Js.IR.CompileTarget
open Js.Runtime

module HL = Js.IR.HighLang

let private lit (n: int64) = HL.Lit(HL.LInt n)

/// Compile `main` (a HighLang expression) with the installed runtime packs and run it natively in
/// semispaces of `semispaceBytes`; returns the result and the number of collections.
let private runIn (semispaceBytes: int) (main: HL.Expr) : int64 * int =
    use table = new NativeFuncTable.NativeFuncTable(64)
    let low =
        NativeFuncTable.withLoweringHooks table (fun () ->
            let cps = Pipeline.compile { Main = main }
            LowerToLowIR.lowerProgram (Linearity.linearizeProgram cps) false false)
    let runtimeBuiltins jit registry = NativeBuiltins.compileJit (Js.Asm.Backend.current ()) jit registry
    let result, collections, _ =
        SemispaceRuntime.compileAndRunNativeWith semispaceBytes true None BuiltinRegistry.empty runtimeBuiltins table low
    result, collections

/// Compile `main` (a HighLang expression) with the installed runtime packs and run it natively.
let private run (main: HL.Expr) : int64 =
    use table = new NativeFuncTable.NativeFuncTable(64)
    let low =
        NativeFuncTable.withLoweringHooks table (fun () ->
            let cps = Pipeline.compile { Main = main }
            LowerToLowIR.lowerProgram (Linearity.linearizeProgram cps) false false)
    let runtimeBuiltins jit registry = NativeBuiltins.compileJit (Js.Asm.Backend.current ()) jit registry
    let result, _, _ =
        SemispaceRuntime.compileAndRunNativeWith (1 <<< 20) true None BuiltinRegistry.empty runtimeBuiltins table low
    result

let private check (name: string) (ok: bool) (detail: string) =
    if ok then
        printfn "  PASS: %s" name
        0
    else
        printfn "  FAIL: %s: %s" name detail
        1

/// UTF-8 bytes -> fsharp_string_from_utf8 -> fsharp_string_utf8_encode into a buffer of `cap`
/// bytes; returns (bytes written, the buffer's first bytes written, fsharp_string_utf8_length).
let private roundTrip (input: byte[]) (cap: int) : int * byte[] * int64 =
    let src = Marshal.AllocHGlobal(max 1 input.Length)
    let dst = Marshal.AllocHGlobal(max 1 cap)
    try
        Marshal.Copy(input, 0, src, input.Length)
        let s = Ident.genStated "s" ValueKind.Ref
        let fromUtf8 = HL.fsharpBuiltin "fsharp_string_from_utf8" [ lit (int64 src); lit (int64 input.Length) ]
        let written =
            run (HL.Let([ s ], fromUtf8,
                    HL.Return [ HL.fsharpBuiltin "fsharp_string_utf8_encode" [ HL.Var s; lit (int64 dst); lit (int64 cap) ] ]))
        let length =
            run (HL.Let([ s ], fromUtf8, HL.Return [ HL.fsharpBuiltin "fsharp_string_utf8_length" [ HL.Var s ] ]))
        let out = Array.zeroCreate<byte> (int written)
        if written > 0L && written <= int64 cap then Marshal.Copy(dst, out, 0, int written)
        int written, out, length
    finally
        Marshal.FreeHGlobal src
        Marshal.FreeHGlobal dst

let private utf8Cases () =
    let enc (s: string) = Text.Encoding.UTF8.GetBytes s
    let fffd = enc "�"
    [ "ascii", enc "hello, world", enc "hello, world"
      "two- and three-byte", enc "héllo €", enc "héllo €"
      "surrogate pair (4 bytes)", enc "a\U0001F600b", enc "a\U0001F600b"
      "empty", [||], [||]
      // One U+FFFD per invalid byte (a stray continuation, 0xFF, an overlong 0xC0 0x80).
      "invalid bytes", [| 0xFFuy; 0x41uy; 0x80uy; 0xC0uy; 0x80uy |],
          Array.concat [ fffd; [| 0x41uy |]; fffd; fffd; fffd ]
      // An encoded surrogate (ED A0 80) is invalid: three U+FFFD.
      "encoded surrogate", [| 0xEDuy; 0xA0uy; 0x80uy |], Array.concat [ fffd; fffd; fffd ]
      "truncated sequence", [| 0x61uy; 0xE2uy; 0x82uy |], Array.concat [ [| 0x61uy |]; fffd; fffd ] ]

let runAll () : int =
    printfn "\n  Native runtime builtins (NativeBuiltins + FSharp NativeRuntime)"
    let mutable failures = 0
    let fail n = failures <- failures + n
    for name, input, expected in utf8Cases () do
        try
            let written, out, length = roundTrip input 256
            fail (check (sprintf "utf8 round trip: %s" name)
                      (written = expected.Length && out = expected && length = int64 expected.Length)
                      (sprintf "wrote %d bytes %A (length %d), expected %A" written out length expected))
        with ex ->
            fail (check (sprintf "utf8 round trip: %s" name) false (ex.Message.Split('\n').[0]))
    try
        // "a€" is 1 + 3 bytes: a buffer of 3 takes only the whole code point that fits.
        let written, out, _ = roundTrip (Text.Encoding.UTF8.GetBytes "a€") 3
        fail (check "utf8 encode stops at a code point that does not fit" (written = 1 && out = [| 0x61uy |])
                  (sprintf "wrote %d bytes %A" written out))
    with ex ->
        fail (check "utf8 encode stops at a code point that does not fit" false (ex.Message.Split('\n').[0]))
    try
        // Several thousand strings in 1 MiB semispaces: the allocator collects; the last one is intact.
        let text = Text.Encoding.UTF8.GetBytes(String.replicate 200 "xé")
        let src = Marshal.AllocHGlobal text.Length
        try
            Marshal.Copy(text, 0, src, text.Length)
            let s = Ident.genStated "s" ValueKind.Ref
            let i = Ident.gen "i"
            let fromUtf8 = HL.fsharpBuiltin "fsharp_string_from_utf8" [ lit (int64 src); lit (int64 text.Length) ]
            let loop =
                HL.Let([ s ], fromUtf8,
                    HL.Let([ i ], lit 0L,
                        HL.Seq(
                            HL.rawBoolWhileLoop
                                (HL.Op(ICmp(W64, Lt), [ HL.Var i; lit 5000L ]))
                                (HL.Seq(HL.Set(s, fromUtf8), HL.Set(i, HL.Op(IAdd W64, [ HL.Var i; lit 1L ])))),
                            HL.Return [ HL.fsharpBuiltin "fsharp_string_utf8_length" [ HL.Var s ] ])))
            let got = run loop
            fail (check "strings across collections" (got = int64 text.Length) (sprintf "length %d, expected %d" got text.Length))
        finally
            Marshal.FreeHGlobal src
    with ex ->
        fail (check "strings across collections" false (ex.Message.Split('\n').[0]))
    try
        // Substrings (QuoteLang Str.sub, written at the allocation pointer) in 64 KiB semispaces,
        // ~1.8 KB each: the allocation pointer reaches the last bytes of the semispace again and
        // again. A block that does not fit is allocated (collecting) instead of being written past
        // AllocEnd, where the next collection's copies overwrote it (the JS runtime's nursery
        // reserve hid this). Each substring is checked twice, the second time after the next one
        // was made: it is found in the source at its start.
        let text = Text.Encoding.UTF8.GetBytes(String.replicate 100 "abcdefghij")
        let mem = Marshal.AllocHGlobal text.Length
        try
            Marshal.Copy(text, 0, mem, text.Length)
            let smi (e: HL.Expr) = HL.Op(IOr W64, [ HL.Op(IShl W64, [ e; lit 3L ]); lit 1L ])
            let src = Ident.genStated "src" ValueKind.Ref
            let t = Ident.genStated "t" ValueKind.Ref
            let prev = Ident.genStated "prev" ValueKind.Ref
            let i = Ident.gen "i"
            let bad = Ident.gen "bad"
            let start = Ident.gen "start"
            let prevStart = Ident.gen "prevStart"
            let iterations = 3000L
            let add a b = HL.Op(IAdd W64, [ a; b ])
            let modulo a n = HL.Op(IRem W64, [ a; lit n ])
            // bad += 1 unless index_of(src, s) = start (index_of returns a Smi).
            let checkAt (s: Ident.Ident) (at: HL.Expr) =
                HL.IfRawBool(
                    HL.Op(ICmp(W64, Eq), [ HL.fsharpBuiltin "fsharp_string_index_of" [ HL.Var src; HL.Var s; smi (lit 0L) ]; smi at ]),
                    lit 0L,
                    HL.Set(bad, add (HL.Var bad) (lit 1L)))
            let substring (at: HL.Expr) (len: HL.Expr) =
                HL.fsharpBuiltin "fsharp_string_substring" [ HL.Var src; smi at; smi (add at len) ]
            let body =
                HL.Seq(HL.Set(start, modulo (HL.Var i) 7L),
                    HL.Seq(HL.Set(t, substring (HL.Var start) (add (lit 890L) (modulo (HL.Var i) 11L))),
                        HL.Seq(checkAt prev (HL.Var prevStart),
                            HL.Seq(checkAt t (HL.Var start),
                                HL.Seq(HL.Set(prev, HL.Var t),
                                    HL.Seq(HL.Set(prevStart, HL.Var start),
                                        HL.Set(i, add (HL.Var i) (lit 1L))))))))
            let prog =
                HL.Let([ src ], HL.fsharpBuiltin "fsharp_string_from_utf8" [ lit (int64 mem); lit (int64 text.Length) ],
                    HL.Let([ prev ], substring (lit 0L) (lit 900L),
                        HL.Let([ t ], HL.Var prev,
                            HL.Let([ i ], lit 0L, HL.Let([ bad ], lit 0L, HL.Let([ start ], lit 0L, HL.Let([ prevStart ], lit 0L,
                                HL.Seq(
                                    HL.rawBoolWhileLoop (HL.Op(ICmp(W64, Lt), [ HL.Var i; lit iterations ])) body,
                                    HL.Return [ HL.Var bad ]))))))))
            let result, collections = runIn (64 * 1024) prog
            fail (check "substrings filling 64 KiB semispaces to the edge" (result = 0L && collections > 50)
                      (sprintf "%d bad substrings, %d collections" result collections))
        finally
            Marshal.FreeHGlobal mem
    with ex ->
        fail (check "substrings filling 64 KiB semispaces to the edge" false (ex.Message.Split('\n').[0]))
    // Contains / IndexOf (also the exception type test: "|A|B|" contains "|B|").
    let searchCases =
        [ "|Ns.Bad|System.Exception|", "|System.Exception|", 5L, 7L
          "|Ns.Bad|System.Exception|", "|Ns.Other|", 4L, -1L
          "h\u00E9llo \U0001F600!", "\U0001F600", 5L, 6L
          "abc", "", 5L, 0L ]
    for hay, needle, contains, index in searchCases do
        let name = sprintf "string contains/index_of %A in %A" needle hay
        try
            let hb = Text.Encoding.UTF8.GetBytes hay
            let nb = Text.Encoding.UTF8.GetBytes needle
            let mem = Marshal.AllocHGlobal(hb.Length + nb.Length + 1)
            try
                Marshal.Copy(hb, 0, mem, hb.Length)
                Marshal.Copy(nb, 0, mem + nativeint hb.Length, nb.Length)
                let h = Ident.genStated "h" ValueKind.Ref
                let n = Ident.genStated "n" ValueKind.Ref
                let call (body: HL.Expr) =
                    run (HL.Let([ h ], HL.fsharpBuiltin "fsharp_string_from_utf8" [ lit (int64 mem); lit (int64 hb.Length) ],
                            HL.Let([ n ], HL.fsharpBuiltin "fsharp_string_from_utf8" [ lit (int64 mem + int64 hb.Length); lit (int64 nb.Length) ],
                                HL.Return [ body ])))
                let c = call (HL.fsharpBuiltin "fsharp_string_contains" [ HL.Var h; HL.Var n ])
                let i = call (HL.fsharpBuiltin "fsharp_string_index_of" [ HL.Var h; HL.Var n; lit 1L ])
                // index_of returns a Smi ((i <<< 3) ||| 1); contains a JS bool (5 / 4).
                fail (check name (c = contains && (i >>> 3) = index) (sprintf "contains %d, index_of %d" c (i >>> 3)))
            finally
                Marshal.FreeHGlobal mem
        with ex ->
            fail (check name false (ex.Message.Split('\n').[0]))
    // str_concat / str_eq (the shared-ABI builtins of string `+` and `=`), with a null operand.
    try
        let ab = Text.Encoding.UTF8.GetBytes "h\u00E9llo, \U0001F600"
        let mem = Marshal.AllocHGlobal(ab.Length + 64)
        try
            Marshal.Copy(ab, 0, mem, ab.Length)
            let x = Ident.genStated "x" ValueKind.Ref
            let y = Ident.genStated "y" ValueKind.Ref
            let c = Ident.genStated "c" ValueKind.Ref
            let fromUtf8 (off: int) (len: int) = HL.fsharpBuiltin "fsharp_string_from_utf8" [ lit (int64 mem + int64 off); lit (int64 len) ]
            let dst = int64 mem + int64 ab.Length
            // "h\u00E9llo, " is 8 bytes; the rest the emoji.
            // The shared-ABI results state no kind: bound to an identifier stated a JS value, as the
            // front end does (LayoutEmit.strConcat).
            let r = Ident.genStated "r" ValueKind.Value
            let prog (body: HL.Expr) =
                HL.Let([ x ], fromUtf8 0 8,
                    HL.Let([ y ], fromUtf8 8 (ab.Length - 8),
                        HL.Let([ c ], HL.sharedAbiBuiltin "str_concat" [ HL.Var x; HL.Var y ],
                            HL.Let([ r ], body, HL.Return [ HL.Var r ]))))
            let whole = Ident.genStated "w" ValueKind.Ref
            let written = run (prog (HL.fsharpBuiltin "fsharp_string_utf8_encode" [ HL.Var c; lit dst; lit 64L ]))
            let out = Array.zeroCreate<byte> (int written)
            Marshal.Copy(nativeint dst, out, 0, int written)
            let eqWhole =
                run (HL.Let([ whole ], fromUtf8 0 ab.Length, prog (HL.sharedAbiBuiltin "str_eq" [ HL.Var c; HL.Var whole ])))
            let eqPart = run (prog (HL.sharedAbiBuiltin "str_eq" [ HL.Var c; HL.Var x ]))
            let nc = Ident.genStated "nc" ValueKind.Value
            let nullConcat =
                run (prog (HL.Let([ nc ], HL.sharedAbiBuiltin "str_concat" [ lit 0L; HL.Var y ],
                               HL.fsharpBuiltin "fsharp_string_utf8_length" [ HL.Var nc ])))
            fail (check "str_concat / str_eq"
                      (out = ab && eqWhole = 5L && eqPart = 4L && nullConcat = int64 (ab.Length - 8))
                      (sprintf "concat %A, eq %d / %d, null concat length %d" out eqWhole eqPart nullConcat))
        finally
            Marshal.FreeHGlobal mem
    with ex ->
        fail (check "str_concat / str_eq" false (ex.Message.Split('\n').[0]))
    // The literal-area encoding: header tag 1 | length << 8, UTF-16 code units, 8-byte padding.
    let bytes = Js.QuoteLang.TypedPtr.StringObject.encode "hé!"
    fail (check "StringObject.encode layout"
              (bytes = [| 0x01uy; 0x03uy; 0uy; 0uy; 0x68uy; 0uy; 0xE9uy; 0uy; 0x21uy; 0uy; 0uy; 0uy; 0uy; 0uy; 0uy; 0uy |])
              (sprintf "%A" bytes))
    try
        let opts : LowCodeGen.AotCompileOptions =
            { Target = { Arch = Js.Asm.Target.current; Gc = GcPolicy.semispaceCheney; Link = AotSymbolic }
              ExportedSymbols = Set.empty
              ExternalBuiltinSymbols = Map.empty
              GcTrampolineSymbol = Some "rt_gc"
              HeapExhaustedSymbol = Some "rt_oom"
              OldAllocSymbol = None
              DropUnreachableFunctions = false
              NoAllocSysVExports = [] }
        let m = NativeBuiltins.compileAot "fsharp-runtime" opts
        let exported = m.Symbols |> Array.filter (fun s -> s.IsExported) |> Array.map (fun s -> s.Name) |> Set.ofArray
        let wanted =
            [ "heap_slots_alloc"; "heap_bytes_alloc"; "fsharp_array_alloc_root"; "fsharp_array_alloc_raw"
              "fsharp_byte_array_alloc"; "fsharp_string_utf8_encode"; "fsharp_string_utf8_length"
              "fsharp_string_from_utf8"; "fsharp_string_contains"; "fsharp_string_index_of"; "str_concat"; "str_eq" ]
        let externals = m.Relocations |> Array.map (fun r -> r.Symbol) |> Set.ofArray
        let missing = wanted |> List.filter (fun n -> not (exported.Contains n))
        fail (check "AOT runtime module exports every builtin, no <main>, only rt_* externals"
                  (missing.IsEmpty && not (exported.Contains "<main>")
                   && externals |> Set.forall (fun s -> s = "rt_gc" || s = "rt_oom" || m.Symbols |> Array.exists (fun d -> d.Name = s)))
                  (sprintf "missing %A, exported %A, externals %A" missing exported externals))
    with ex ->
        fail (check "AOT runtime module" false (ex.Message.Split('\n').[0]))
    try
        // A front-end program that allocates arrays, compiled AOT: its array builtins are external
        // symbols, and a runtime module built for exactly those roots defines and exports them.
        let dir = IO.Path.Combine(AppContext.BaseDirectory, sprintf "native-builtins-%d" Environment.ProcessId)
        IO.Directory.CreateDirectory dir |> ignore
        try
            let path = IO.Path.Combine(dir, "aot.fs")
            IO.File.WriteAllText(path, "module A1\ntype P = { X: int }\nlet main (x: int) : int =\n    let a : int[] = Array.zeroCreate (x + 20)\n    let ps : P[] = Array.zeroCreate (x + 20)\n    let bs : byte[] = Array.zeroCreate (x + 20)\n    a.Length + ps.Length + bs.Length\n")
            Rbt.Compiler.FSharpFrontend.TypedLower.setSourcePaths [ path ]
            let main = Rbt.Compiler.FSharpFrontend.TypedLower.buildEntryMain "main" [ lit 1L ]
            use table = new NativeFuncTable.NativeFuncTable(64)
            let low =
                NativeFuncTable.withLoweringHooks table (fun () ->
                    let cps = Pipeline.compile (HighLangOptimize.optimizeModule { Main = main })
                    LowerToLowIR.lowerProgram (Linearity.linearizeProgram cps) false false)
            let opts : LowCodeGen.AotCompileOptions =
                { Target = { Arch = Js.Asm.Target.current; Gc = GcPolicy.semispaceCheney; Link = AotSymbolic }
                  ExportedSymbols = Set.empty
                  ExternalBuiltinSymbols = Map.empty
                  GcTrampolineSymbol = Some "rt_gc"
                  HeapExhaustedSymbol = Some "rt_oom"
                  OldAllocSymbol = None
                  DropUnreachableFunctions = true
                  NoAllocSysVExports = [] }
            let prog = LowCodeGen.compileProgramToAotModule BuiltinRegistry.empty low false opts
            let defined = prog.Symbols |> Array.map (fun d -> d.Name) |> Set.ofArray
            let undefinedBuiltins =
                prog.Relocations |> Array.map (fun r -> r.Symbol)
                |> Array.filter (fun n -> not (defined.Contains n) && NativeBuiltins.isDefined n) |> Set.ofArray
            let rt = NativeBuiltins.compileAotRoots undefinedBuiltins "fsharp-runtime" opts
            let exported = rt.Symbols |> Array.filter (fun d -> d.IsExported) |> Array.map (fun d -> d.Name) |> Set.ofArray
            let wanted = set [ "fsharp_array_alloc_raw"; "fsharp_array_alloc_root"; "fsharp_byte_array_alloc" ]
            fail (check "AOT program's array builtins resolved by a rooted runtime module"
                      (Set.isSubset wanted undefinedBuiltins && Set.isSubset undefinedBuiltins exported
                       && not (exported.Contains "fsharp_string_from_utf8"))
                      (sprintf "undefined %A, runtime exports %A" undefinedBuiltins exported))
        finally
            try IO.Directory.Delete(dir, true) with _ -> ()
    with ex ->
        fail (check "AOT program's array builtins resolved by a rooted runtime module" false (ex.Message.Split('\n').[0]))
    failures
