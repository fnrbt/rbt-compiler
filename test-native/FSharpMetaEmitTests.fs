/// Unit tests for Zero-Codegen Shape-Based F# (.rbo) <-> Dinah Interop ("FSM1") metadata emission.
module TestNative.FSharpMetaEmitTests

open System
open System.IO
open Js.Asm.AotObject
open Js.FSharpBackend
open Js.FSharpBackend.MetaEmit
open Js.Native

let mutable private passed = 0
let mutable private failed = 0

let private check (name: string) (cond: bool) (detail: string) =
    if cond then passed <- passed + 1
    else
        failed <- failed + 1
        printfn "  FAIL [FSharpMetaEmit]: %s -- %s" name detail

let private tempDir () =
    let root =
        match Environment.GetEnvironmentVariable "TMPDIR" with
        | null | "" -> Path.GetTempPath()
        | d -> d
    let dir = Path.Combine(root, "rbtc_fsm1_test_" + Guid.NewGuid().ToString("N"))
    Directory.CreateDirectory dir |> ignore
    dir

let private compileWithMeta (src: string) (extraExports: string list) : AotModule * MetaEmit.MetaModule =
    let dir = tempDir ()
    try
        let path = Path.Combine(dir, "TestMod.fs")
        File.WriteAllText(path, src)
        let opts =
            { AotFrontDoor.defaultOptions [ path ] "main" with
                DynamicRbo = true
                EmitFSharpMeta = true
                ExtraExports = extraExports }
        let m = AotFrontDoor.compile opts
        let sym =
            m.Symbols
            |> Array.tryFind (fun s -> s.Name = MetaEmit.MetaSymbol && s.Section = ".rodata" && s.IsExported)
        match sym with
        | None -> failwith "missing exported __rbt_fsharp_meta symbol in .rodata"
        | Some s ->
            let slice = Array.sub m.Rodata s.Offset s.Size
            m, MetaEmit.decode slice
    finally
        try Directory.Delete(dir, true) with _ -> ()

let private testRecordLayoutAndOffsets () =
    let src = """
module GeomLib

type Rect =
    { X: int
      Y: int
      W: int
      H: int
      Label: string
      mutable Scale: float
      BigId: int64 }

let makeRect (x: int) (y: int) (w: int) (h: int) (label: string) (scale: float) (bigId: int64) : Rect =
    { X = x; Y = y; W = w; H = h; Label = label; Scale = scale; BigId = bigId }

let area (r: Rect) : int = r.W * r.H
"""
    let m, meta = compileWithMeta src []
    check "magic/version/flags" (meta.Flags = MetaEmit.FlagExactCaseSelectors) (sprintf "flags=%d" meta.Flags)
    check "module abiHash 32B" (meta.AbiHash.Length = 32 && Array.exists ((<>) 0uy) meta.AbiHash) "empty module abiHash"

    let rectOpt =
        meta.Types
        |> Array.tryPick (function
            | MetaEmit.TypeDesc.Record(nameStr, hash, gcHdr, allocB, flags, fields) when meta.Strings.[int nameStr] = "Rect" ->
                Some(hash, gcHdr, allocB, flags, fields)
            | _ -> None)
    match rectOpt with
    | None -> check "Rect descriptor present" false "Rect not found in TypeTable"
    | Some(hash, gcHdr, allocB, _flags, fields) ->
        check "Rect abiHash 32B" (hash.Length = 32 && Array.exists ((<>) 0uy) hash) "empty Rect hash"
        check "Rect exact field count" (fields.Length = 7) (sprintf "got %d" fields.Length)
        let fieldByName n = fields |> Array.find (fun f -> meta.Strings.[int f.NameStr] = n)
        // Exact F# field names preserved (never lowercased/renamed):
        let fX = fieldByName "X"
        let fY = fieldByName "Y"
        let fW = fieldByName "W"
        let fH = fieldByName "H"
        let fLabel = fieldByName "Label"
        let fScale = fieldByName "Scale"
        let fBigId = fieldByName "BigId"
        // Slots: X=0(+8), Y=1(+12), W=2(+16), H=3(+20), Label=4(+24, root), Scale=5..6(+28, 2 raw slots), BigId=7..8(+36, 2 raw slots)
        // Total slots = 9 -> allocBytes = align8(8 + 9*4) = align8(44) = 48
        // Root mask = bit 4 = 0x10
        check "X byteOff = 8" (fX.ByteOff = 8us && meta.Types.[int fX.TypeId] = MetaEmit.TypeDesc.Int32) (sprintf "off=%d" fX.ByteOff)
        check "Y byteOff = 12" (fY.ByteOff = 12us) (sprintf "off=%d" fY.ByteOff)
        check "W byteOff = 16" (fW.ByteOff = 16us) (sprintf "off=%d" fW.ByteOff)
        check "H byteOff = 20" (fH.ByteOff = 20us) (sprintf "off=%d" fH.ByteOff)
        check "Label byteOff = 24 String" (fLabel.ByteOff = 24us && meta.Types.[int fLabel.TypeId] = MetaEmit.TypeDesc.String) (sprintf "off=%d" fLabel.ByteOff)
        check "Scale byteOff = 28 Float64 mutable" (fScale.ByteOff = 28us && meta.Types.[int fScale.TypeId] = MetaEmit.TypeDesc.Float64 && (fScale.Flags &&& MetaEmit.FieldFlagMutable) <> 0uy) (sprintf "off=%d flags=%d" fScale.ByteOff fScale.Flags)
        check "BigId byteOff = 36 Int64" (fBigId.ByteOff = 36us && meta.Types.[int fBigId.TypeId] = MetaEmit.TypeDesc.Int64) (sprintf "off=%d" fBigId.ByteOff)
        let expHdr, expBytes = MetaEmit.computeRecordHeaderAndSize 9 0x10u
        check "Rect gcHeader exact match" (gcHdr = expHdr) (sprintf "got 0x%016X expected 0x%016X" gcHdr expHdr)
        check "Rect allocBytes = 48" (allocB = expBytes && allocB = 48u) (sprintf "got %d" allocB)

    // Verify zero synthetic binding thunks in .text
    let textSyms = m.Symbols |> Array.filter (fun s -> s.Section = ".text" && s.IsExported) |> Array.map (fun s -> s.Name)
    let hasSynthetic = textSyms |> Array.exists (fun s -> s.Contains("isRect") || s.Contains("asRect") || s.Contains("thunk"))
    check "zero synthetic binding thunks in .text" (not hasSynthetic) (sprintf "exports=%A" textSyms)
    let areaFn = meta.Funcs |> Array.tryFind (fun f -> meta.Strings.[int f.NameStr] = "area")
    check "area exported with valid symIdx" (areaFn.IsSome && areaFn.Value.SymIdx <> MetaEmit.NoFuncSymIdx) (sprintf "areaFn=%A" areaFn)

let private testUnionNullaryAndResultOption () =
    let src = """
module UnionLib

type Rect = { X: int; Y: int; W: int; H: int }
type Hit =
    | Inside of Rect
    | Edge of int * string
    | Outside

let hitTest (r: Rect) (px: int) (py: int) : Hit =
    if px >= r.X && px < r.X + r.W && py >= r.Y && py < r.Y + r.H then Inside r
    elif px = r.X || py = r.Y then Edge(px, "border")
    else Outside

let tryFind (x: int) : string option =
    if x > 0 then Some "yes" else None

let parseCode (x: int) : Result<int, string> =
    if x >= 0 then Ok (x * 2) else Error "neg"
"""
    let _m, meta = compileWithMeta src []
    let hitOpt =
        meta.Types
        |> Array.tryPick (function
            | MetaEmit.TypeDesc.Union(nameStr, hash, tagOff, cases) when meta.Strings.[int nameStr] = "Hit" ->
                Some(hash, tagOff, cases)
            | _ -> None)
    match hitOpt with
    | None -> check "Hit DU present" false "Hit not found"
    | Some(hash, tagOff, cases) ->
        check "Hit abiHash 32B" (hash.Length = 32) "bad hash"
        check "Hit tagByteOff = 8" (tagOff = 8us) (sprintf "got %d" tagOff)
        check "Hit 3 cases" (cases.Length = 3) (sprintf "got %d" cases.Length)
        let cIn = cases.[0]
        let cEdge = cases.[1]
        let cOut = cases.[2]
        check "Inside tag=0 non-singleton 1 field at +12"
            (meta.Strings.[int cIn.NameStr] = "Inside" && cIn.Tag = 0us && cIn.IsSingleton = 0uy && cIn.Fields.Length = 1 && cIn.Fields.[0].ByteOff = 12us)
            (sprintf "Inside=%A" cIn)
        // Inside: slot 0 = tag (raw), slot 1 = Rect (root) => rootMask = 0b10 = 2, allocBytes = align8(8 + 2*4) = 16
        let expInHdr, expInBytes = MetaEmit.computeRecordHeaderAndSize 2 2u
        check "Inside gcHeader & allocBytes=16" (cIn.GcHeader = expInHdr && cIn.AllocBytes = expInBytes) (sprintf "hdr=0x%X bytes=%d" cIn.GcHeader cIn.AllocBytes)
        // Edge: slot 0 = tag (raw), slot 1 = int (raw), slot 2 = string (root) => rootMask = 0b100 = 4, allocBytes = align8(8 + 3*4) = 24
        let expEdgeHdr, expEdgeBytes = MetaEmit.computeRecordHeaderAndSize 3 4u
        check "Edge gcHeader & allocBytes=24"
            (meta.Strings.[int cEdge.NameStr] = "Edge" && cEdge.Tag = 1us && cEdge.Fields.Length = 2 && cEdge.GcHeader = expEdgeHdr && cEdge.AllocBytes = expEdgeBytes)
            (sprintf "Edge=%A" cEdge)
        // Outside: nullary singleton
        check "Outside tag=2 isSingleton=1 allocBytes=0"
            (meta.Strings.[int cOut.NameStr] = "Outside" && cOut.Tag = 2us && cOut.IsSingleton = 1uy && cOut.AllocBytes = 0u && cOut.Fields.Length = 0)
            (sprintf "Outside=%A" cOut)

    let hasOptStr =
        meta.Types |> Array.exists (function MetaEmit.TypeDesc.Option inner -> meta.Types.[int inner] = MetaEmit.TypeDesc.String | _ -> false)
    check "Option<string> descriptor present" hasOptStr "Option<string> missing"

    let hasRes =
        meta.Types |> Array.exists (function
            | MetaEmit.TypeDesc.Union(nameStr, _, 8us, cases) when meta.Strings.[int nameStr].StartsWith("Result<") && cases.Length = 2 ->
                meta.Strings.[int cases.[0].NameStr] = "Ok" && meta.Strings.[int cases.[1].NameStr] = "Error"
            | _ -> false)
    check "Result<int,string> concrete Union descriptor" hasRes "Result<int,string> missing"

let private testCapabilityClosuresAndGenerics () =
    let src = """
module CapAndGenericLib

type CanvasCap =
    { Fill: int -> int -> int
      Label: string }

let makeCap (bias: int) : CanvasCap =
    { Fill = (fun a b -> a + b + bias); Label = "canvas" }

let applyTwice (f: int -> int) (x: int) : int = f (f x)

let identity (x: 'a) : 'a = x

let mapBox (f: 'a -> 'b) (x: 'a) : 'b = f x
"""
    let _m, meta = compileWithMeta src []
    let capRec =
        meta.Types |> Array.tryPick (function
            | MetaEmit.TypeDesc.Record(nameStr, _, _, _, _, fields) when meta.Strings.[int nameStr] = "CanvasCap" -> Some fields
            | _ -> None)
    match capRec with
    | None -> check "CanvasCap record present" false "missing CanvasCap"
    | Some fields ->
        let fillF = fields |> Array.find (fun f -> meta.Strings.[int f.NameStr] = "Fill")
        match meta.Types.[int fillF.TypeId] with
        | MetaEmit.TypeDesc.Closure(ps, ret, _) ->
            check "CanvasCap.Fill is Closure(Int32, Int32 -> Int32)"
                (ps.Length = 2 && meta.Types.[int ps.[0]] = MetaEmit.TypeDesc.Int32 && meta.Types.[int ps.[1]] = MetaEmit.TypeDesc.Int32 && meta.Types.[int ret] = MetaEmit.TypeDesc.Int32)
                (sprintf "ps=%A ret=%A" ps ret)
        | other -> check "CanvasCap.Fill is Closure" false (sprintf "got %A" other)

    let idFn = meta.Funcs |> Array.tryFind (fun f -> meta.Strings.[int f.NameStr] = "identity")
    match idFn with
    | None -> check "generic identity exported" false "identity missing"
    | Some f ->
        check "identity instantiated at DynVal -> DynVal"
            (f.ParamTypes.Length = 1 && meta.Types.[int f.ParamTypes.[0]] = MetaEmit.TypeDesc.DynVal && meta.Types.[int f.RetType] = MetaEmit.TypeDesc.DynVal)
            (sprintf "idFn=%A" f)

    let mapFn = meta.Funcs |> Array.tryFind (fun f -> meta.Strings.[int f.NameStr] = "mapBox")
    match mapFn with
    | None -> check "generic mapBox exported" false "mapBox missing"
    | Some f ->
        let p0IsClos =
            match meta.Types.[int f.ParamTypes.[0]] with
            | MetaEmit.TypeDesc.Closure(ps, r, _) -> ps.Length = 1 && meta.Types.[int ps.[0]] = MetaEmit.TypeDesc.DynVal && meta.Types.[int r] = MetaEmit.TypeDesc.DynVal
            | _ -> false
        check "mapBox has Closure(DynVal->DynVal) * DynVal -> DynVal"
            (p0IsClos && meta.Types.[int f.ParamTypes.[1]] = MetaEmit.TypeDesc.DynVal && meta.Types.[int f.RetType] = MetaEmit.TypeDesc.DynVal)
            (sprintf "mapFn=%A" f)

let private testCrossRboAbiHashDeterminism () =
    let srcA = """
module LibA
type Rect = { X: int; Y: int; W: int; H: int }
let makeRect (x: int) (y: int) (w: int) (h: int) : Rect = { X = x; Y = y; W = w; H = h }
"""
    let srcB = """
module LibB
type Extra = { Tag: string }
type Rect = { X: int; Y: int; W: int; H: int }
let rectArea (r: Rect) : int = r.W * r.H
"""
    let srcC = """
module LibC
type Rect = { X: int; Y: int; W: int; H: int64 }
let rectArea (r: Rect) : int = r.W
"""
    let _, metaA = compileWithMeta srcA []
    let _, metaA2 = compileWithMeta srcA []
    let _, metaB = compileWithMeta srcB []
    let _, metaC = compileWithMeta srcC []

    let rectHashOf (meta: MetaEmit.MetaModule) =
        meta.Types |> Array.pick (function
            | MetaEmit.TypeDesc.Record(nameStr, h, _, _, _, _) when meta.Strings.[int nameStr] = "Rect" -> Some h
            | _ -> None)

    let hA = rectHashOf metaA
    let hA2 = rectHashOf metaA2
    let hB = rectHashOf metaB
    let hC = rectHashOf metaC
    check "module AbiHash deterministic across builds" (metaA.AbiHash = metaA2.AbiHash) "module AbiHash non-deterministic"
    check "Rect AbiHash identical across LibA & LibB (even with different TypeIds/StringIds)" (hA = hB) "LibA/LibB Rect hash mismatch"
    check "Rect AbiHash differs when field type changes (int vs int64)" (hA <> hC) "LibA/LibC Rect hash unexpectedly equal"

let private testSrtpDiagnostic () =
    let src = """
module SrtpLib
type DinahExportAttribute() = inherit System.Attribute()
[<DinahExport>]
let inline addAny (a: ^T) (b: ^T) : ^T = a + b
let main () = 0L
"""
    let mutable threw = false
    try
        compileWithMeta src [] |> ignore
    with ex ->
        threw <- ex.Message.Contains("SRTP") || ex.Message.Contains("constraint")
    check "[<DinahExport>] SRTP function emits compile-time diagnostic" threw "did not fail with SRTP diagnostic"

let private testEncodeDecodeRoundTrip () =
    let raw : MetaEmit.MetaModule =
        { Flags = MetaEmit.FlagExactCaseSelectors
          AbiHash = Array.zeroCreate 32
          Strings = [| "Mod"; "Pt"; "X"; "Y"; "makePt" |]
          Types =
            [| MetaEmit.TypeDesc.Int32
               MetaEmit.TypeDesc.Record(1us, Array.zeroCreate 32, fst (MetaEmit.computeRecordHeaderAndSize 2 0u), snd (MetaEmit.computeRecordHeaderAndSize 2 0u), 0uy,
                 [| { NameStr = 2us; ByteOff = 8us; TypeId = 0us; Flags = 0uy }
                    { NameStr = 3us; ByteOff = 12us; TypeId = 0us; Flags = MetaEmit.FieldFlagMutable } |]) |]
          Funcs =
            [| { ModNameStr = 0us; NameStr = 4us; SymNameStr = 4us; SymIdx = 7u; ParamTypes = [| 0us; 0us |]; RetType = 1us; CallFlags = 0us } |] }
        |> MetaEmit.finalizeHashes
    let bytes = MetaEmit.encode raw
    let decoded = MetaEmit.decode bytes
    check "encode/decode roundtrip AbiHash" (decoded.AbiHash = raw.AbiHash) "AbiHash mismatch"
    check "encode/decode roundtrip Strings" (decoded.Strings = raw.Strings) "Strings mismatch"
    check "encode/decode roundtrip Types" (decoded.Types = raw.Types) "Types mismatch"
    check "encode/decode roundtrip Funcs" (decoded.Funcs = raw.Funcs) "Funcs mismatch"

let runAll () : int =
    passed <- 0
    failed <- 0
    testEncodeDecodeRoundTrip ()
    testRecordLayoutAndOffsets ()
    testUnionNullaryAndResultOption ()
    testCapabilityClosuresAndGenerics ()
    testCrossRboAbiHashDeterminism ()
    testSrtpDiagnostic ()
    printfn "FSharpMetaEmitTests: %d passed, %d failed" passed failed
    if failed = 0 then 0 else 1
