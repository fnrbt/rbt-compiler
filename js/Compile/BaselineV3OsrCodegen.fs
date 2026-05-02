module Js.Compile.BaselineV3OsrCodegen

open Js.Asm.Backend
open Js.Asm.BackendInterface
module Linearity = Js.IR.Linearity
module LowerToLowIR = Js.IR.LowerToLowIR
module Low = Js.IR.LowIR
module Rewrite = Js.Compile.BaselineV3OsrLinearityRewrite

let private findAddr (codeBase: nativeint) (labelOffsets: Map<string, int>) (label: string) =
    match Map.tryFind label labelOffsets with
    | Some off -> int64 codeBase + int64 off
    | None ->
        labelOffsets
        |> Map.toSeq
        |> Seq.tryFind (fun (candidate, _) -> candidate.Contains(label))
        |> Option.map (fun (_, off) -> int64 codeBase + int64 off)
        |> Option.defaultValue 0L

type CompiledOsrProgram = {
    CodeBase: nativeint
    ContAddress: int64
    WrapperAddress: int64
    FunctionTableIndices: Map<string, int>
}

let compileAwaitResumeProgram
    (writeCode: byte[] -> nativeint)
    (patchFuncTable: int -> int64 -> unit)
    (builtinRegistry: Js.IR.Types.BuiltinRegistry)
    (dumpLowPath: string option)
    (neededFunctionLabels: Set<string>)
    (contLabel: string)
    (wrapperLabel: string)
    (osrLinearProg: Linearity.LProgram) =

    let neededFunctionLabels = Rewrite.closeOverDirectCalls neededFunctionLabels osrLinearProg
    let loweredOsrProg = LowerToLowIR.lowerProgram { osrLinearProg with Main = Linearity.LHalt(Linearity.LConst 0L) } true false
    let lowProg = {
        loweredOsrProg with
            Functions = loweredOsrProg.Functions |> List.filter (fun f -> Set.contains f.Name neededFunctionLabels)
            Main = Low.Return(Low.Lit 0L)
    }
    match dumpLowPath with
    | None -> ()
    | Some path ->
        try System.IO.File.WriteAllText(path, sprintf "%A" lowProg)
        with ex -> eprintfn "[blv3-osr-real-dump-lowir] failed: %s" ex.Message

    let backend = X64Backend() :> IBackend
    let (code, labelOffsets) = Js.IR.LowCodeGen.compileProgramToBytesWithLabels backend builtinRegistry lowProg true
    let codeBase = writeCode code
    let linearityFtIndices = LowerToLowIR.getLinearityFuncTableIndices()
    for kv in linearityFtIndices do
        match Map.tryFind kv.Key labelOffsets with
        | Some byteOffset -> patchFuncTable kv.Value (int64 codeBase + int64 byteOffset)
        | None -> ()
    let ftIndexMap =
        linearityFtIndices
        |> Seq.map (fun kv -> kv.Key, kv.Value)
        |> Map.ofSeq
    { CodeBase = codeBase
      ContAddress = findAddr codeBase labelOffsets contLabel
      WrapperAddress = findAddr codeBase labelOffsets wrapperLabel
      FunctionTableIndices = ftIndexMap }
