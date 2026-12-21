/// Moving-GC-safe array-backed Span/ReadOnlySpan/Memory/ReadOnlyMemory, MemoryExtensions,
/// ArrayPool<T>, and ArrayBufferWriter<T> lowered natively and verified under forced GC compaction.
module TestNative.SpanMemoryTests

open System
open System.IO
open Js.IR
open Js.IR.Types
open Js.Runtime

module HL = Js.IR.HighLang
module TL = Rbt.Compiler.FSharpFrontend.TypedLower
module TF = Rbt.Compiler.FSharpFrontend.TypedFrontend

/// name, semispaceBytes, requireMinCollections, source lines (after `module`), arg, expected result.
let private cases : (string * int * int * string list * int64 * int64) list =
    [ "constructors, Empty, Length, IsEmpty, Item get/set, Slice, Memory.Span",
      1 <<< 20, 0,
      [ "open System"
        "let main (x: int) : int ="
        "    let arr = [| 10uy; 20uy; 30uy; 40uy; 50uy; 60uy |]"
        "    let s1 = Span<byte>(arr)"
        "    let s2 = Span<byte>(arr, 1, 4)"
        "    let r1 = ReadOnlySpan<byte>(arr)"
        "    let r2 = ReadOnlySpan<byte>(arr, 2, 3)"
        "    let m1 = Memory<byte>(arr)"
        "    let m2 = Memory<byte>(arr, 1, 4)"
        "    let rm1 = ReadOnlyMemory<byte>(arr)"
        "    let rm2 = ReadOnlyMemory<byte>(arr, 2, 3)"
        "    s2.[0] <- byte (20 + x)"
        "    m2.Span.[2] <- byte (40 + x)"
        "    let eS = Span<byte>.Empty"
        "    let eR = ReadOnlySpan<byte>.Empty"
        "    let eM = Memory<byte>.Empty"
        "    let eRM = ReadOnlyMemory<byte>.Empty"
        "    let emptyOk ="
        "        eS.Length = 0 && eS.IsEmpty && eR.Length = 0 && eR.IsEmpty"
        "        && eM.Length = 0 && eM.IsEmpty && eRM.Length = 0 && eRM.IsEmpty"
        "        && eS.ToArray().Length = 0 && eR.ToArray().Length = 0"
        "        && eM.ToArray().Length = 0 && eRM.ToArray().Length = 0"
        "        && eS.Slice(0).IsEmpty && eR.Slice(0, 0).IsEmpty"
        "    let sliced = s1.Slice(1).Slice(1, 2)"
        "    let rsliced = r1.Slice(2).Slice(0, 3)"
        "    let msliced = m1.Slice(1, 4).Slice(2, 1)"
        "    let rmsliced = rm1.Slice(2).Slice(1)"
        "    if not emptyOk then -1"
        "    elif s1.Length <> 6 || s2.Length <> 4 || r2.Length <> 3 || m2.Length <> 4 || rm2.Length <> 3 then -2"
        "    elif int arr.[1] <> 20 + x || int arr.[3] <> 40 + x then -3"
        "    elif int sliced.[0] <> 30 || int sliced.[1] <> 40 + x then -4"
        "    elif int rsliced.[0] <> 30 || int rsliced.[1] <> 40 + x || int rsliced.[2] <> 50 then -5"
        "    elif int msliced.Span.[0] <> 40 + x then -6"
        "    elif int rmsliced.Span.[0] <> 40 + x || int rmsliced.Span.[1] <> 50 || int rmsliced.Span.[2] <> 60 then -7"
        "    else int s2.[0] + int r2.[1] + int m2.Span.[2] + int rm2.Span.[0]" ],
      3L, int64 (23 + 43 + 43 + 30)

      "AsSpan/AsMemory on arrays and strings, ToArray, IndexOf, op_Implicit",
      1 <<< 20, 0,
      [ "open System"
        "let readRO (r: ReadOnlySpan<byte>) (idx: int) : int = int r.[idx]"
        "let readROM (m: ReadOnlyMemory<byte>) : int = int m.Span.[0] + m.Length * 100"
        "let main (x: int) : int ="
        "    let arr = [| 5uy; 11uy; 22uy; 33uy; 22uy; 44uy |]"
        "    let a0 = arr.AsSpan()"
        "    let a1 = arr.AsSpan(2)"
        "    let a2 = arr.AsSpan(1, 3)"
        "    let m0 = arr.AsMemory()"
        "    let m1 = arr.AsMemory(3)"
        "    let m2 = arr.AsMemory(2, 2)"
        "    let copy = a2.ToArray()"
        "    let mcopy = m2.ToArray()"
        "    let i0 = a0.IndexOf(22uy)"
        "    let i1 = a1.IndexOf(22uy)"
        "    let i2 = a1.IndexOf(99uy)"
        "    let i3 = ReadOnlySpan<byte>.Empty.IndexOf(5uy)"
        "    let i4 = MemoryExtensions.IndexOf(ReadOnlySpan<byte>(arr, 2, 3), 33uy)"
        "    let impRO : ReadOnlySpan<byte> = arr"
        "    let impS : Span<byte> = arr"
        "    let impRO2 : ReadOnlySpan<byte> = impS"
        "    let impM : Memory<byte> = arr"
        "    let impRM : ReadOnlyMemory<byte> = impM"
        "    let impRM2 : ReadOnlyMemory<byte> = arr"
        "    let str = \"hello world\""
        "    let cs0 = str.AsSpan()"
        "    let cs1 = str.AsSpan(6)"
        "    let cs2 = str.AsSpan(1, 4)"
        "    let cm0 = str.AsMemory()"
        "    let cm1 = str.AsMemory(6)"
        "    let cm2 = str.AsMemory(2, 3)"
        "    let csArr = cs2.ToArray()"
        "    let cmArr = cm2.ToArray()"
        "    if copy.Length <> 3 || copy.[0] <> 11uy || copy.[1] <> 22uy || copy.[2] <> 33uy then -1"
        "    elif mcopy.Length <> 2 || mcopy.[0] <> 22uy || mcopy.[1] <> 33uy then -2"
        "    elif i0 <> 2 || i1 <> 0 || i2 <> -1 || i3 <> -1 || i4 <> 1 then -3"
        "    elif readRO impRO 3 <> 33 || readRO impRO2 4 <> 22 then -4"
        "    elif readROM impRM <> 605 || readROM impRM2 <> 605 then -5"
        "    elif m0.Length <> 6 || m1.Length <> 3 || int m1.Span.[0] <> 33 then -6"
        "    elif cs0.Length <> 11 || cs1.Length <> 5 || cs1.[0] <> 'w' then -7"
        "    elif csArr.Length <> 4 || csArr.[0] <> 'e' || csArr.[3] <> 'o' then -8"
        "    elif cm0.Length <> 11 || cm1.Span.[4] <> 'd' || cmArr.Length <> 3 || cmArr.[0] <> 'l' || cmArr.[2] <> 'o' then -9"
        "    else x + i0 + i4 + readRO (a2.Slice(1)) 0 + int copy.[0]" ],
      7L, int64 (7 + 2 + 1 + 22 + 11)

      "CopyTo handles non-overlapping and overlapping forward/backward slices",
      1 <<< 20, 0,
      [ "open System"
        "let main (_: int) : int ="
        "    // Non-overlapping"
        "    let src = [| 1uy; 2uy; 3uy; 4uy |]"
        "    let dst = Array.zeroCreate<byte> 6"
        "    ReadOnlySpan<byte>(src).CopyTo(dst.AsSpan(1, 4))"
        "    // Overlapping backward (dstOffset > srcOffset)"
        "    let b = [| 10uy; 20uy; 30uy; 40uy; 50uy; 60uy |]"
        "    b.AsSpan(0, 4).CopyTo(b.AsSpan(2, 4))"
        "    // Overlapping forward (dstOffset < srcOffset)"
        "    let f = [| 10uy; 20uy; 30uy; 40uy; 50uy; 60uy |]"
        "    f.AsSpan(2, 4).CopyTo(f.AsSpan(0, 4))"
        "    // Memory.CopyTo / ReadOnlyMemory.CopyTo"
        "    let mdst = Array.zeroCreate<byte> 4"
        "    ReadOnlyMemory<byte>(src).CopyTo(Memory<byte>(mdst))"
        "    if dst.[0] <> 0uy || dst.[1] <> 1uy || dst.[4] <> 4uy || dst.[5] <> 0uy then -1"
        "    elif b.[0] <> 10uy || b.[1] <> 20uy || b.[2] <> 10uy || b.[3] <> 20uy || b.[4] <> 30uy || b.[5] <> 40uy then -2"
        "    elif f.[0] <> 30uy || f.[1] <> 40uy || f.[2] <> 50uy || f.[3] <> 60uy || f.[4] <> 50uy || f.[5] <> 60uy then -3"
        "    elif mdst.[0] <> 1uy || mdst.[3] <> 4uy then -4"
        "    else 42" ],
      0L, 42L

      "bounds checks throw IndexOutOfRangeException / ArgumentOutOfRangeException / ArgumentException",
      1 <<< 20, 0,
      [ "open System"
        "let main (_: int) : int ="
        "    let arr = [| 1uy; 2uy; 3uy |]"
        "    let s = arr.AsSpan(1, 2)"
        "    let mutable hits = 0"
        "    try let _ = s.[-1] in () with :? IndexOutOfRangeException -> hits <- hits + 1"
        "    try let _ = s.[2] in () with :? IndexOutOfRangeException -> hits <- hits + 1"
        "    try let _ = ReadOnlySpan<byte>.Empty.[0] in () with :? IndexOutOfRangeException -> hits <- hits + 1"
        "    try s.[2] <- 9uy with :? IndexOutOfRangeException -> hits <- hits + 1"
        "    try let _ = s.Slice(-1) in () with :? ArgumentOutOfRangeException -> hits <- hits + 1"
        "    try let _ = s.Slice(3) in () with :? ArgumentOutOfRangeException -> hits <- hits + 1"
        "    try let _ = s.Slice(1, 2) in () with :? ArgumentOutOfRangeException -> hits <- hits + 1"
        "    try let _ = Span<byte>(arr, 2, 2) in () with :? ArgumentOutOfRangeException -> hits <- hits + 1"
        "    try s.CopyTo(Array.zeroCreate<byte>(1).AsSpan()) with :? ArgumentException -> hits <- hits + 1"
        "    hits" ],
      0L, 9L

      "ArrayPool<byte>.Shared Rent/Return with optional clear",
      1 <<< 20, 0,
      [ "open System"
        "open System.Buffers"
        "let main (_: int) : int ="
        "    let pool = ArrayPool<byte>.Shared"
        "    let a = pool.Rent(8)"
        "    a.[0] <- 77uy"
        "    a.[7] <- 99uy"
        "    pool.Return(a, false)"
        "    let kept = int a.[0] + int a.[7]"
        "    pool.Return(a, true)"
        "    let cleared = int a.[0] + int a.[7]"
        "    let b = pool.Rent(4)"
        "    b.[2] <- 5uy"
        "    pool.Return(b)"
        "    let mutBad = ref 0"
        "    try let _ = pool.Rent(-1) in () with :? ArgumentOutOfRangeException -> mutBad.Value <- 1"
        "    if a.Length < 8 || b.Length < 4 || kept <> 176 || cleared <> 0 || int b.[2] <> 5 || mutBad.Value <> 1 then -1"
        "    else 100" ],
      0L, 100L

      "ArrayBufferWriter<byte> write, grow, WrittenSpan, WrittenMemory, Clear, ResetWrittenCount",
      1 <<< 20, 0,
      [ "open System"
        "open System.Buffers"
        "let main (_: int) : int ="
        "    let w = ArrayBufferWriter<byte>(4)"
        "    let s0 = w.GetSpan(3)"
        "    s0.[0] <- 11uy"
        "    s0.[1] <- 22uy"
        "    s0.[2] <- 33uy"
        "    w.Advance(3)"
        "    let c0 = w.WrittenCount"
        "    let cap0 = w.Capacity"
        "    let free0 = w.FreeCapacity"
        "    // Trigger resize"
        "    let s1 = w.GetSpan(10)"
        "    for i in 0 .. 9 do s1.[i] <- byte (40 + i)"
        "    w.Advance(10)"
        "    let m2 = w.GetMemory(2)"
        "    m2.Span.[0] <- 90uy"
        "    m2.Span.[1] <- 91uy"
        "    w.Advance(2)"
        "    let ws = w.WrittenSpan"
        "    let wm = w.WrittenMemory"
        "    if c0 <> 3 || cap0 <> 4 || free0 <> 1 then -1"
        "    elif w.WrittenCount <> 15 || ws.Length <> 15 || wm.Length <> 15 then -2"
        "    elif ws.[0] <> 11uy || ws.[2] <> 33uy || ws.[3] <> 40uy || ws.[12] <> 49uy || wm.Span.[13] <> 90uy || wm.Span.[14] <> 91uy then -3"
        "    else"
        "        w.Clear()"
        "        let afterClear = w.WrittenCount"
        "        let s2 = w.GetSpan(2)"
        "        let zeroed = int s2.[0] + int s2.[1]"
        "        s2.[0] <- 7uy"
        "        w.Advance(1)"
        "        w.ResetWrittenCount()"
        "        if afterClear <> 0 || zeroed <> 0 || w.WrittenCount <> 0 then -4"
        "        else 55" ],
      0L, 55L

      "forced GC compaction while sliced Span/ReadOnlySpan/Memory/ReadOnlyMemory/ArrayBufferWriter are live",
      64 * 1024, 15,
      [ "open System"
        "open System.Buffers"
        "let churn (rounds: int) : int ="
        "    let mutable sink = 0"
        "    for i in 0 .. rounds - 1 do"
        "        let junk = Array.create 1024 (byte (i &&& 0xFF))"
        "        sink <- sink + int junk.[i % 1024]"
        "    sink"
        "let main (rounds: int) : int ="
        "    let backing = Array.init 64 (fun i -> byte (i * 3 + 1))"
        "    let sp = backing.AsSpan(10, 20).Slice(2, 12)"
        "    let ro = ReadOnlySpan<byte>(backing, 12, 12)"
        "    let mem = backing.AsMemory(8, 24).Slice(4, 12)"
        "    let rom = ReadOnlyMemory<byte>(backing, 12, 12)"
        "    let cspan = \"0123456789ABCDEF\".AsSpan(4, 6)"
        "    let cmem = \"0123456789ABCDEF\".AsMemory(10, 4)"
        "    let w = ArrayBufferWriter<byte>(8)"
        "    let ws0 = w.GetSpan(4)"
        "    ws0.[0] <- 71uy; ws0.[1] <- 72uy; ws0.[2] <- 73uy; ws0.[3] <- 74uy"
        "    w.Advance(4)"
        "    // Force many semispace collections while all views are live."
        "    let _ = churn rounds"
        "    // Mutate through the live Span AFTER compaction."
        "    sp.[5] <- 201uy"
        "    // Force another round of collections."
        "    let _ = churn rounds"
        "    let mutBad = ref 0"
        "    for i in 0 .. 11 do"
        "        let expected = if i = 5 then 201uy else byte ((12 + i) * 3 + 1)"
        "        if sp.[i] <> expected || ro.[i] <> expected || mem.Span.[i] <> expected || rom.Span.[i] <> expected then"
        "            mutBad.Value <- mutBad.Value + 1"
        "    if backing.[17] <> 201uy then mutBad.Value <- mutBad.Value + 100"
        "    if cspan.[0] <> '4' || cspan.[5] <> '9' || cmem.Span.[0] <> 'A' || cmem.Span.[3] <> 'D' then"
        "        mutBad.Value <- mutBad.Value + 1000"
        "    let written = w.WrittenSpan"
        "    if written.Length <> 4 || written.[0] <> 71uy || written.[3] <> 74uy then"
        "        mutBad.Value <- mutBad.Value + 10000"
        "    mutBad.Value" ],
      1000L, 0L ]

let private runCase (dir: string) (index: int) (semispaceBytes: int) (source: string) (arg: int64) : int64 * int =
    let path = Path.Combine(dir, sprintf "span%d.fs" index)
    File.WriteAllText(path, source)
    TL.setSourcePaths [ path ]
    TF.defines <- []
    let main = TL.buildEntryMain "main" [ HL.Lit(HL.LInt arg) ]
    use table = new NativeFuncTable.NativeFuncTable(1024)
    let pool = Js.Native.AotFrontDoor.LiteralPool(8L, Js.QuoteLang.TypedPtr.StringObject.encode)
    let savedLow, savedCps = LowerToLowIR.allocPermanentString, CpsEmit.allocPermanentString
    LowerToLowIR.allocPermanentString <- pool.Intern
    CpsEmit.allocPermanentString <- pool.Intern
    let low =
        try
            NativeFuncTable.withLoweringHooks table (fun () ->
                let m : HL.Module = HighLangOptimize.optimizeModule { Main = main }
                let cps = Pipeline.compile m
                LowerToLowIR.lowerProgram (Linearity.linearizeProgram cps) false false)
        finally
            LowerToLowIR.allocPermanentString <- savedLow
            CpsEmit.allocPermanentString <- savedCps
    let runtimeBuiltins jit registry = NativeBuiltins.compileJit (Js.Asm.Backend.current ()) jit registry
    let result, collections, _ =
        SemispaceRuntime.compileAndRunNativeWithLiterals semispaceBytes true None BuiltinRegistry.empty runtimeBuiltins pool.Bytes table low
    int64 (int32 result), collections

let runAll () : int =
    printfn "\n  Span/ReadOnlySpan/Memory/ReadOnlyMemory + ArrayPool + ArrayBufferWriter (moving-GC-safe)"
    let dir = Path.Combine(AppContext.BaseDirectory, sprintf "span-cases-%d" Environment.ProcessId)
    Directory.CreateDirectory dir |> ignore
    try
        cases
        |> List.mapi (fun i (name, semispaceBytes, minGc, lines, arg, expected) ->
            try
                let source = sprintf "module SpanCase%d\n%s\n" i (String.concat "\n" lines)
                let got, collections = runCase dir i semispaceBytes source arg
                if got = expected && collections >= minGc then
                    if minGc > 0 then
                        printfn "  PASS: %s (main %d = %d, %d collections)" name arg got collections
                    else
                        printfn "  PASS: %s (main %d = %d)" name arg got
                    0
                elif got <> expected then
                    printfn "  FAIL: %s: main %d = %d, expected %d (%d collections)" name arg got expected collections
                    1
                else
                    printfn "  FAIL: %s: expected >= %d collections, got %d" name minGc collections
                    1
            with ex ->
                printfn "  FAIL: %s: %s" name (ex.Message.Split('\n').[0])
                1)
        |> List.sum
    finally
        try Directory.Delete(dir, true) with _ -> ()
