module Rbt.Compiler.FSharpFrontend.SnapshotEntry

open System
open System.IO
open System.Xml.Linq
open Js.Asm.Backend
open Js.Asm.BackendInterface
open Js.IR
open Js.IR.Types
open Js.IR.SemanticDomains
open Rbt.Compiler.FSharpFrontend.LayoutEmit

module HL = Js.IR.HighLang

let private requireFSharpSemanticBoundary context expr =
    HL.requireSemantics HL.strictFSharpSemanticValidationOptions context expr

let requireFSharpHighLangModule context (module': HL.Module) =
    { module' with Main = requireFSharpSemanticBoundary context module'.Main }

let envFlagEnabled name =
    match Environment.GetEnvironmentVariable name with
    | "1" | "true" | "TRUE" -> true
    | _ -> false

let expandFSharpInputPaths paths =
    let visitedProjects = System.Collections.Generic.HashSet<string>(StringComparer.OrdinalIgnoreCase)
    let seenSources = System.Collections.Generic.HashSet<string>(StringComparer.OrdinalIgnoreCase)
    let expanded = ResizeArray<string>()
    let expandProjectReferences =
        match Environment.GetEnvironmentVariable("JS_FSHARP_EXPAND_PROJECT_REFERENCES") with
        | "1" | "true" | "TRUE" -> true
        | _ -> false
    let xname name = XName.Get name
    let attr name (element: XElement) =
        let value = element.Attribute(xname name)
        if isNull value then None else Some value.Value
    let msbuildPath (path: string) =
        path.Replace('\\', Path.DirectorySeparatorChar).Replace('/', Path.DirectorySeparatorChar)
    let addSource path =
        let fullPath = Path.GetFullPath path
        if seenSources.Add fullPath then
            expanded.Add fullPath
    let addSourcePackages (pkgs: ProjectResolve.SourcePackage list) =
        ProjectResolve.recordSourcePackages pkgs
        for pkg in pkgs do
            for source in pkg.Sources do
                addSource source
    // A project contributes its own files only after all referenced projects.
    let work = System.Collections.Generic.Stack<Choice<string, string, string>>()
    for path in List.rev paths do work.Push(Choice1Of3 path)
    while work.Count <> 0 do
        match work.Pop() with
        | Choice3Of3 path ->
            let resolved = ProjectResolve.resolve path
            ProjectResolve.recordInputProject resolved
            addSourcePackages resolved.SourcePackages
            for source in resolved.Sources do addSource source
        | Choice1Of3 path when path.StartsWith("package:", StringComparison.Ordinal) ->
            addSourcePackages (ProjectResolve.sourcePackagesOf (path.Substring 8))
        | Choice1Of3 path ->
            let fullPath = Path.GetFullPath path
            if fullPath.EndsWith(".fsproj", StringComparison.OrdinalIgnoreCase) then work.Push(Choice2Of3 fullPath)
            else addSource fullPath
        | Choice2Of3 projectPath ->
            let fullPath = Path.GetFullPath projectPath
            if visitedProjects.Add fullPath then
                work.Push(Choice3Of3 fullPath)
                if expandProjectReferences then
                    let projectDir = Path.GetDirectoryName fullPath |> Option.ofObj |> Option.defaultValue "."
                    let doc = XDocument.Load fullPath
                    let references =
                        doc.Descendants()
                        |> Seq.filter (fun element -> element.Name.LocalName = "ProjectReference")
                        |> Seq.choose (attr "Include")
                        |> Seq.filter (String.IsNullOrWhiteSpace >> not)
                        |> Seq.toArray
                    for i = references.Length - 1 downto 0 do
                        work.Push(Choice2Of3(Path.Combine(projectDir, msbuildPath references[i])))
    expanded |> Seq.toList

/// Records the corpus (source files, or projects expanded to their sources) that the typed
/// front-end checks and lowers.
let setFSharpSources paths =
    TypedLower.setSourcePaths (expandFSharpInputPaths paths)

/// The entry-based front door: `entryName args` over the corpus `setFSharpSources` recorded.
let buildHighLangEntryWith persistentModule entryName args =
    let module': HL.Module = { Main = TypedLower.buildEntryMainWith persistentModule entryName args }
    let module' = HighLangOptimize.optimizeModule module'
    let context = sprintf "entry:%s" entryName
    if TypedLower.usedJsInterop () then
        let options =
            { HL.fsharpSemanticValidationOptions with
                AllowedDomains = Set.add JavaScriptSemantics HL.fsharpSemanticValidationOptions.AllowedDomains }
        { module' with Main = HL.requireSemantics options context module'.Main }
    else requireFSharpHighLangModule context module'

let buildHighLangEntry entryName args = buildHighLangEntryWith false entryName args

let private isPinnedFSharpEntry (name: string) =
    name = "documentMain"
    || name = "renderStaticOracle"
    || name.StartsWith("fsharp_js_export", StringComparison.Ordinal)

let fsharpOptimizationContract wholeProgram =
    { Js.IR.Types.ProgramOptimizationContract.openWorld with
        WholeProgram = wholeProgram
        IsPinnedRuntimeContract = Js.Runtime.BuiltinRegistry.isPinnedRuntimeContract
        IsPinnedFunction = isPinnedFSharpEntry }

let withFSharpWholeProgramGate f =
    let name = "JS_CPS_WHOLE_PROGRAM"
    let oldValue = Environment.GetEnvironmentVariable name
    let enabled =
        match oldValue with
        | "0" | "false" | "FALSE" -> false
        | _ -> true
    try
        Environment.SetEnvironmentVariable(name, if enabled then "1" else "0")
        f enabled
    finally
        Environment.SetEnvironmentVariable(name, oldValue)

/// Snapshot entry point: an entry of the corpus compiled into the running process's JIT, to be
/// saved in the runtime snapshot and called with no compiler present. The entry gets 1 as its
/// argument. An exception nothing caught makes the thunk return -1.
let compileEntryForSnapshot (inputs: string[]) (entryName: string) : int64 =
    setFSharpSources (List.ofArray inputs)
    // The module's values live in the world, as in .NET for the process: initialised at the
    // world's first call, not at every call (TypedLower, PERSISTENT MODULE STATE).
    let hl = buildHighLangEntryWith true entryName [ intLit 1L ]
    // What is thrown is a tagged value.
    let exnId = Js.IR.Ident.src "__uncaught_exception" |> Js.IR.Ident.withKind Js.IR.Types.ValueKind.Value
    let resultId = Js.IR.Ident.src "__entry_result"
    let guarded =
        HL.Let(
            [ resultId ],
            intLit 0L,
            HL.Seq(
                HL.Try(
                    HL.Seq(HL.Set(resultId, hl.Main), intLit 0L),
                    [ 0, [ exnId ], HL.Seq(HL.Set(resultId, intLit -1L), intLit 0L) ],
                    None),
                HL.Var resultId))
    let jit = Js.Program.ensureJitInitialized()
    Js.IR.Backend.ensureInstalled ()
    let backend = Js.Asm.Backend.current ()
    let addr =
        withFSharpWholeProgramGate (fun wholeProgram ->
            let optimizationContract = fsharpOptimizationContract wholeProgram
            if wholeProgram then
                let prevKeepLive = CpsOptimize.keepLive
                try
                    CpsOptimize.keepLive <- (fun (id: Js.IR.Ident.Ident) ->
                        (not (isNull id.Name) && isPinnedFSharpEntry id.Name) || prevKeepLive id)
                    Js.Compile.Compile.compileIRToMachineCodeWithOptimizationContractAndConvention optimizationContract backend jit true guarded
                finally
                    CpsOptimize.keepLive <- prevKeepLive
            else
                Js.Compile.Compile.compileIRToMachineCodeWithOptimizationContractAndConvention optimizationContract backend jit true guarded)
    int64 addr
