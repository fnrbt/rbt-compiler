/// Raw overlay records ([<RawOverlay>] records and [<Bits N>] bitfields, compiler/FSharpFrontend/RawOverlay.fs):
/// the layout rules on their own, then F# programs that read and write host memory through an
/// overlay, run natively (front end -> HighLang -> LowIR -> native code). The host allocates the
/// memory, passes its address to `main`, and checks the bytes afterwards.
module TestNative.RawOverlayTests

open System
open System.IO
open System.Runtime.InteropServices
open Js.IR
open Js.IR.Types
open Js.Runtime

module HL = Js.IR.HighLang
module TL = Rbt.Compiler.FSharpFrontend.TypedLower
module RO = Rbt.Compiler.FSharpFrontend.RawOverlay

// ---------------------------------------------------------------------------
// Layout
// ---------------------------------------------------------------------------

/// (name, offset, width, bitOffset, bitWidth)
let private layoutCases : (string * (string * int * int option) list * (string * int * int * int * int) list) list =
    [ "int fields are sequential",
      [ "a", 4, None; "b", 4, None; "c", 4, None ],
      [ "a", 0, 4, 0, 0; "b", 4, 4, 0, 0; "c", 8, 4, 0, 0 ]
      "mixed widths are naturally aligned",
      [ "x", 1, None; "y", 2, None; "z", 4, None; "w", 8, None ],
      [ "x", 0, 1, 0, 0; "y", 2, 2, 0, 0; "z", 4, 4, 0, 0; "w", 8, 8, 0, 0 ]
      "padding before an int64 and after a byte",
      [ "b", 1, None; "q", 8, None; "c", 1, None; "s", 2, None ],
      [ "b", 0, 1, 0, 0; "q", 8, 8, 0, 0; "c", 16, 1, 0, 0; "s", 18, 2, 0, 0 ]
      "adjacent bitfields share a container, a plain field follows it",
      [ "lo", 4, Some 4; "hi", 4, Some 4; "full", 4, None ],
      [ "lo", 0, 4, 0, 4; "hi", 0, 4, 4, 4; "full", 4, 4, 0, 0 ]
      "a bitfield that does not fit starts a new word",
      [ "a", 4, Some 20; "b", 4, Some 8; "c", 4, Some 8; "d", 4, None ],
      [ "a", 0, 4, 0, 20; "b", 0, 4, 20, 8; "c", 4, 4, 0, 8; "d", 8, 4, 0, 0 ]
      "a bitfield after a byte starts a 4-aligned word",
      [ "x", 1, None; "y", 4, Some 3; "z", 1, None ],
      [ "x", 0, 1, 0, 0; "y", 4, 4, 0, 3; "z", 8, 1, 0, 0 ]
      "a full container is followed by a new one",
      [ "a", 4, Some 16; "b", 4, Some 16; "c", 4, Some 1 ],
      [ "a", 0, 4, 0, 16; "b", 0, 4, 16, 16; "c", 4, 4, 0, 1 ]
      "xHCI slot context (fsc os/xhci.fs)",
      [ "routeString", 4, Some 20; "speed", 4, Some 4; "rsvd0", 4, Some 1; "mtt", 4, Some 1; "hub", 4, Some 1
        "ctxEntries", 4, Some 5; "maxExitLatency", 4, Some 16; "rootHubPort", 4, Some 8; "numPorts", 4, Some 8
        "dw2", 4, None ],
      [ "routeString", 0, 4, 0, 20; "speed", 0, 4, 20, 4; "rsvd0", 0, 4, 24, 1; "mtt", 0, 4, 25, 1; "hub", 0, 4, 26, 1
        "ctxEntries", 0, 4, 27, 5; "maxExitLatency", 4, 4, 0, 16; "rootHubPort", 4, 4, 16, 8; "numPorts", 4, 4, 24, 8
        "dw2", 8, 4, 0, 0 ] ]

let private runLayoutCases () =
    layoutCases
    |> List.sumBy (fun (name, input, expected) ->
        let got =
            RO.computeLayout input
            |> List.map (fun f -> f.Name, f.Offset, f.Width, f.BitOffset, f.BitWidth)
        if got = expected then
            printfn "  PASS: layout: %s" name
            0
        else
            printfn "  FAIL: layout: %s: got %A" name got
            1)

// ---------------------------------------------------------------------------
// Programs
// ---------------------------------------------------------------------------

let private prelude =
    String.concat "\n"
        [ "type RawOverlayAttribute() ="
          "    inherit System.Attribute()"
          "type BitsAttribute(n: int) ="
          "    inherit System.Attribute()"
          "type CompilerIntrinsicAttribute(name: string) ="
          "    inherit System.Attribute()"
          "[<CompilerIntrinsic(\"struct_at\")>]"
          "let structAt<'T> (addr: int64) : 'T = Unchecked.defaultof<'T>"
          "[<CompilerIntrinsic(\"overlay_size_of\")>]"
          "let overlaySizeOf<'T> () : int = 0"
          "" ]

let private memBytes = 64

/// name, body (after `module` and the prelude), setup of the memory, expected main result,
/// check of the memory afterwards (None: passes).
type private ProgramCase =
    { Name: string
      Source: string list
      Setup: nativeint -> unit
      Expected: int64
      Check: nativeint -> string option
      /// Compile with `RawOverlay.structRecordsAreOverlays` set (every [<Struct>] record is an overlay).
      StructDialect: bool }

let private noSetup (_: nativeint) = ()

let private bytesAre (expected: (int * byte list) list) (p: nativeint) =
    expected
    |> List.tryPick (fun (offset, bytes) ->
        let got = bytes |> List.mapi (fun i _ -> Marshal.ReadByte(p, offset + i))
        if got = bytes then None else Some(sprintf "bytes at %d: %A, expected %A" offset got bytes))

let private u32At (offset: int) (expected: uint32) (p: nativeint) =
    let got = uint32 (Marshal.ReadInt32(p, offset))
    if got = expected then None else Some(sprintf "word at %d: 0x%08X, expected 0x%08X" offset got expected)

let private programCases : ProgramCase list =
    [ { StructDialect = false
        Name = "int fields (fsc test_struct)"
        Source =
          [ "[<Struct; RawOverlay>]"
            "type TestStruct = { mutable fieldA: int; mutable fieldB: int; mutable fieldC: int }"
            "let main (addr: int64) : int ="
            "    let mutable s = structAt<TestStruct> addr"
            "    s.fieldA <- 42"
            "    s.fieldB <- 100"
            "    s.fieldC <- 999"
            "    s.fieldA + s.fieldB + s.fieldC" ]
        Setup = noSetup
        Expected = 1141L
        Check = bytesAre [ 0, [ 42uy; 0uy; 0uy; 0uy ]; 4, [ 100uy; 0uy; 0uy; 0uy ]; 8, [ 0xE7uy; 3uy; 0uy; 0uy ]; 12, [ 0uy ] ] }
      { StructDialect = false
        Name = "mixed widths: byte, int16, int, int64 (fsc test_struct)"
        Source =
          [ "[<Struct; RawOverlay>]"
            "type Mixed = { mutable x: byte; mutable y: int16; mutable z: int; mutable w: int64 }"
            "let main (addr: int64) : int64 ="
            "    let mutable m = structAt<Mixed> addr"
            "    m.x <- 171uy"
            "    m.y <- 4660s"
            "    m.z <- 57005"
            "    m.w <- 0x1122334455667788L"
            "    if m.x = 171uy && m.y = 4660s && m.z = 57005 then m.w else -1L" ]
        Setup = (fun p -> Marshal.WriteByte(p, 1, 0xEEuy)) // the padding byte is left alone
        Expected = 0x1122334455667788L
        Check =
          bytesAre
              [ 0, [ 171uy; 0xEEuy; 0x34uy; 0x12uy; 0xADuy; 0xDEuy; 0uy; 0uy ]
                8, [ 0x88uy; 0x77uy; 0x66uy; 0x55uy; 0x44uy; 0x33uy; 0x22uy; 0x11uy ]
                16, [ 0uy ] ] }
      { StructDialect = false
        Name = "reads extend by the field type (sbyte, byte, int16, uint16, int, uint32)"
        Source =
          [ "[<Struct; RawOverlay>]"
            "type S = { sb: sbyte; b: byte; i16: int16; u16: uint16; i: int; u: uint32 }"
            "let main (addr: int64) : int64 ="
            "    let s = structAt<S> addr"
            "    let mutable score = 0L"
            "    if s.sb = -1y then score <- score + 1L"
            "    if s.b = 255uy then score <- score + 2L"
            "    if int s.i16 = -2 then score <- score + 4L"
            "    if int s.u16 = 65534 then score <- score + 8L"
            "    if s.i = -3 then score <- score + 16L"
            "    if int64 s.u = 4294967293L then score <- score + 32L"
            "    score" ]
        Setup = (fun p -> for i in 0 .. 11 do Marshal.WriteByte(p, i, 0xFFuy)
                          Marshal.WriteInt16(p, 2, -2s); Marshal.WriteInt16(p, 4, -2s)
                          Marshal.WriteInt32(p, 8, -3); Marshal.WriteInt32(p, 12, -3))
        Expected = 63L
        Check = fun _ -> None }
      { StructDialect = false
        Name = "bitfields share a container (fsc test_bitfield)"
        Source =
          [ "[<Struct; RawOverlay>]"
            "type BitTest = { [<Bits 4>] mutable lo: int; [<Bits 4>] mutable hi: int; mutable full: int }"
            "let main (addr: int64) : int ="
            "    let mutable t = structAt<BitTest> addr"
            "    t.lo <- 0xA"
            "    t.hi <- 0x5"
            "    t.full <- 42"
            "    t.lo * 1000 + t.hi * 100 + t.full" ]
        Setup = noSetup
        Expected = 10542L
        Check = fun p -> u32At 0 0x5Au p |> Option.orElse (u32At 4 42u p) }
      { StructDialect = false
        Name = "bitfield read-modify-write keeps neighbouring bits; too-wide values are masked"
        Source =
          [ "[<Struct; RawOverlay>]"
            "type R = { [<Bits 3>] mutable a: int; [<Bits 5>] mutable b: int; [<Bits 24>] mutable c: int }"
            "let main (addr: int64) : int ="
            "    let mutable r = structAt<R> addr"
            "    r.b <- 0"
            "    let before = r.a + r.c"
            "    r.a <- 0x5D"
            "    before + r.a" ]
        Setup = (fun p -> Marshal.WriteInt32(p, 0, -1))
        Expected = int64 (7 + 0xFFFFFF + 5)
        Check = u32At 0 0xFFFFFF05u }
      { StructDialect = false
        Name = "a bitfield overflows into the next word; a plain field follows"
        Source =
          [ "[<Struct; RawOverlay>]"
            "type O = { [<Bits 20>] mutable a: int; [<Bits 8>] mutable b: int; [<Bits 8>] mutable c: int; mutable d: int }"
            "let main (addr: int64) : int ="
            "    let mutable o = structAt<O> addr"
            "    o.a <- 0xABCDE"
            "    o.b <- 0x12"
            "    o.c <- 0x34"
            "    o.d <- 7"
            "    if o.a = 0xABCDE && o.b = 0x12 && o.c = 0x34 then o.d else -1" ]
        Setup = noSetup
        Expected = 7L
        Check = fun p -> u32At 0 0x012ABCDEu p |> Option.orElse (u32At 4 0x34u p) |> Option.orElse (u32At 8 7u p) }
      { StructDialect = false
        Name = "a 32-bit bitfield reads back signed; uint32 bitfields stay unsigned"
        Source =
          [ "[<Struct; RawOverlay>]"
            "type W = { [<Bits 32>] mutable s: int; [<Bits 31>] mutable u: uint32; [<Bits 1>] mutable top: uint32 }"
            "let main (addr: int64) : int64 ="
            "    let mutable w = structAt<W> addr"
            "    w.s <- -5"
            "    w.u <- 0xFFFFFFFFu"
            "    w.top <- 1u"
            "    int64 w.s * 10L + (if w.u = 0x7FFFFFFFu && w.top = 1u then 1L else 0L)" ]
        Setup = noSetup
        Expected = -49L
        Check = fun p -> u32At 0 0xFFFFFFFBu p |> Option.orElse (u32At 4 0xFFFFFFFFu p) }
      { StructDialect = false
        Name = "bool and float fields"
        Source =
          [ "[<Struct; RawOverlay>]"
            "type F = { mutable ok: bool; mutable x: float }"
            "let main (addr: int64) : int ="
            "    let mutable f = structAt<F> addr"
            "    let wasOk = f.ok"
            "    f.x <- f.x * 2.0"
            "    f.ok <- false"
            "    (if wasOk then 100 else 0) + int f.x + (if f.ok then 1000 else 0)" ]
        Setup = (fun p -> Marshal.WriteByte(p, 0, 2uy); Marshal.WriteInt64(p, 8, BitConverter.DoubleToInt64Bits 1.75))
        Expected = 103L
        Check = fun p ->
            if Marshal.ReadByte(p, 0) <> 0uy then Some "bool not cleared"
            elif BitConverter.Int64BitsToDouble(Marshal.ReadInt64(p, 8)) <> 3.5 then Some "float not doubled"
            else None }
      { StructDialect = false
        Name = "overlays passed to functions, through a generic constructor wrapper, and by address arithmetic"
        Source =
          [ "[<Struct; RawOverlay>]"
            "type Entry = { mutable key: int; mutable value: int }"
            "let at<'T> (a: int64) : 'T = structAt<'T> a"
            "let fill (e: Entry) (k: int) ="
            "    let mutable e = e"
            "    e.key <- k"
            "    e.value <- k * k"
            "let sum (e: Entry) = e.key + e.value"
            "let main (addr: int64) : int ="
            "    let mutable total = 0"
            "    for i in 0 .. 3 do fill (at<Entry> (addr + int64 (i * 8))) (i + 1)"
            "    for i in 0 .. 3 do total <- total + sum (at<Entry> (addr + int64 (i * 8)))"
            "    total" ]
        Setup = noSetup
        Expected = int64 ((1 + 1) + (2 + 4) + (3 + 9) + (4 + 16))
        Check = fun p -> u32At 24 4u p |> Option.orElse (u32At 28 16u p) }
      { StructDialect = false
        Name = "an ordinary [<Struct>] record keeps value semantics"
        Source =
          [ "[<Struct>]"
            "type P = { X: int; Y: int }"
            "let swap (p: P) = { X = p.Y; Y = p.X }"
            "let main (addr: int64) : int ="
            "    let q = swap { X = 3; Y = 4 }"
            "    q.X * 10 + q.Y" ]
        Setup = noSetup
        Expected = 43L
        Check = fun _ -> None }
      { StructDialect = false
        Name = "overlaySizeOf<'T>: a constant, per specialization through generic helpers"
        Source =
          [ "[<Struct; RawOverlay>]"
            "type R = { mutable A: int64; [<Bits 3>] mutable B: int; mutable C: byte }"
            "[<Struct; RawOverlay>]"
            "type E = { mutable key: int; mutable value: int }"
            "let sizeVia<'T> () = overlaySizeOf<'T> ()"
            "let at<'T> (a: int64) (i: int) : 'T = structAt<'T> (a + int64 (i * overlaySizeOf<'T> ()))"
            "let main (addr: int64) : int ="
            "    let mutable e = at<E> addr 2"
            "    e.value <- 77"
            "    overlaySizeOf<R> () * 100 + sizeVia<E> ()" ]
        Setup = noSetup
        Expected = 1308L
        Check = fun p -> u32At 20 77u p }
      { StructDialect = false
        Name = "overlaySizeOf: alignment padding and a bitfield container before a byte"
        Source =
          [ "[<Struct; RawOverlay>]"
            "type A = { mutable a: int; mutable b: int64 }"
            "[<Struct; RawOverlay>]"
            "type B = { [<Bits 3>] mutable x: int; [<Bits 5>] mutable y: int; mutable z: byte }"
            "let main (addr: int64) : int = overlaySizeOf<A> () * 100 + overlaySizeOf<B> ()" ]
        Setup = noSetup
        Expected = 1605L
        Check = fun _ -> None }
      { StructDialect = false
        Name = "unit-of-measure fields take their primitive's width and sign (int<m>, int16<m>, int64<m>)"
        Source =
          [ "[<Measure>] type sid"
            "[<Measure>] type kva"
            "[<Struct; RawOverlay>]"
            "type M = { mutable a: int<sid>; mutable b: int16<sid>; mutable c: int64<kva>; mutable d: byte }"
            "let main (addr: int64) : int ="
            "    let mutable m = structAt<M> addr"
            "    m.a <- -7<sid>"
            "    m.b <- -2s<sid>"
            "    m.c <- 0x1122334455667788L<kva>"
            "    m.d <- 9uy"
            "    if int m.a = -7 && int m.b = -2 && int64 m.c = 0x1122334455667788L then overlaySizeOf<M> () else -1" ]
        Setup = noSetup
        Expected = 17L
        Check = fun p -> u32At 0 0xFFFFFFF9u p |> Option.orElse (u32At 4 0xFFFEu p) |> Option.orElse (u32At 8 0x55667788u p) |> Option.orElse (u32At 16 9u p) }
      { StructDialect = true
        Name = "dialect knob: every [<Struct>] record is an overlay"
        Source =
          [ "[<Struct>]"
            "type XhciIntr = { mutable iman: int; mutable imod: int; [<Bits 16>] mutable lo: int; [<Bits 16>] mutable hi: int }"
            "let main (addr: int64) : int ="
            "    let mutable r = structAt<XhciIntr> addr"
            "    r.imod <- 4000"
            "    r.hi <- 0xBEEF"
            "    r.imod + r.lo" ]
        Setup = (fun p -> Marshal.WriteInt32(p, 8, 0x1234))
        Expected = 4000L + 0x1234L
        Check = fun p -> u32At 4 4000u p |> Option.orElse (u32At 8 0xBEEF1234u p) } ]

let private runProgram (dir: string) (index: int) (case: ProgramCase) (address: nativeint) : int64 =
    let path = Path.Combine(dir, sprintf "overlay%d.fs" index)
    File.WriteAllText(path, sprintf "module Overlay%d\n%s%s\n" index prelude (String.concat "\n" case.Source))
    TL.setSourcePaths [ path ]
    let main = TL.buildEntryMain "main" [ HL.Lit(HL.LInt(int64 address)) ]
    use table = new NativeFuncTable.NativeFuncTable(1024)
    let low =
        NativeFuncTable.withLoweringHooks table (fun () ->
            let m : HL.Module = HighLangOptimize.optimizeModule { Main = main }
            let cps = Pipeline.compile m
            LowerToLowIR.lowerProgram (Linearity.linearizeProgram cps) false false)
    let result, _, _ = SemispaceRuntime.compileAndRunNative (1 <<< 20) true None BuiltinRegistry.empty table low
    result

let private runProgramCases () =
    let dir = Path.Combine(AppContext.BaseDirectory, sprintf "overlay-cases-%d" Environment.ProcessId)
    Directory.CreateDirectory dir |> ignore
    try
        programCases
        |> List.mapi (fun i case ->
            let p = NativeInterop.NativePtr.toNativeInt (NativeInterop.NativePtr.ofVoidPtr<byte> (NativeMemory.AllocZeroed(unativeint memBytes)))
            try
                try
                    case.Setup p
                    RO.structRecordsAreOverlays <- case.StructDialect
                    let got = try runProgram dir i case p finally RO.structRecordsAreOverlays <- false
                    if got <> case.Expected then
                        printfn "  FAIL: %s: main = %d, expected %d" case.Name got case.Expected
                        1
                    else
                        match case.Check p with
                        | Some problem ->
                            printfn "  FAIL: %s: %s" case.Name problem
                            1
                        | None ->
                            printfn "  PASS: %s" case.Name
                            0
                with ex ->
                    printfn "  FAIL: %s: %s" case.Name (ex.Message.Split('\n').[0])
                    1
            finally
                NativeMemory.Free(NativeInterop.NativePtr.toVoidPtr (NativeInterop.NativePtr.ofNativeInt<byte> p)))
        |> List.sum
    finally
        try Directory.Delete(dir, true) with _ -> ()

/// overlaySizeOf of a type that is not an overlay is a compile error naming the type.
let private runSizeOfRejects () =
    let dir = Path.Combine(AppContext.BaseDirectory, sprintf "overlay-reject-%d" Environment.ProcessId)
    Directory.CreateDirectory dir |> ignore
    let case =
        { StructDialect = false
          Name = "overlaySizeOf of a non-overlay type"
          Source = [ "[<Struct>]"; "type P = { X: int; Y: int }"; "let main (addr: int64) : int = overlaySizeOf<P> ()" ]
          Setup = noSetup
          Expected = 0L
          Check = fun _ -> None }
    try
        try
            runProgram dir 0 case 0n |> ignore
            printfn "  FAIL: %s: compiled" case.Name
            1
        with ex when ex.Message.Contains "not a [<RawOverlay>] record" ->
            printfn "  PASS: %s is a compile error" case.Name
            0
    finally
        try Directory.Delete(dir, true) with _ -> ()

let runAll () : int =
    printfn "\n  Raw overlay records and bitfields"
    runLayoutCases () + runProgramCases () + runSizeOfRejects ()
