/// Resolve an MSBuild project the way the real F# compiler sees it.
///
/// Two facts about a `.fsproj` cannot be recovered by scraping its XML, and both of them
/// broke the typed front-end on the real engine corpus:
///
///   1. `<Compile>` items live inside CONDITIONAL ItemGroups. `engine/Engine.fsproj` puts
///      `InteractiveWindow.fs` in a `'$(TargetFramework)' == 'net10.0-windows'` group, so on
///      Linux the real build does not compile it. Scraping every `<Compile>` descendant picks
///      it up anyway, and it then fails to check against a `System.Windows.Forms` that is not
///      -- and should not be -- on the reference list.
///
///   2. The reference closure does not exist in the XML at all. `<ProjectReference>` names a
///      project, not an assembly; package references name a package, not a path. The engine
///      corpus binds against `Js`, `Wasm`, `Renderer`, `Platform` and 180-odd framework/package
///      assemblies. The legacy front-end never type-checks, so it silently ignores every type it
///      cannot see; the typed one cannot proceed without them.
///
/// So we ask MSBuild, which is the only thing that knows. `-getItem:Compile` returns the
/// EVALUATED compile list (conditions honoured, in order) and `-t:ResolveReferences
/// -getItem:ReferencePath` returns the resolved reference closure -- exactly the two lists the
/// real build hands to fsc.
///
/// `TargetPath` is the project's OWN output assembly. It is captured so that it can be kept OFF
/// the reference list: referencing `Engine.dll` while compiling `engine/*.fs` from source would
/// give every corpus type a second definition. This is the hazard that rules out the tempting
/// shortcut of wildcarding the harness's output directory.
module Rbt.Compiler.FSharpFrontend.ProjectResolve

open System
open System.Collections.Generic
open System.Diagnostics
open System.IO
open System.Text.Json

// ---------------------------------------------------------------------------
// PACKAGE SOURCES.
//
// The rendering engine's dependencies run in the VM too (docs/ARCHITECTURE-BOUNDARY.md: text
// shaping is in the VM), so the FCS compilation takes them from source, not from their package
// assembly. The rbt-text Core packages ship their F# sources and project file inside the package;
// they are compiled here as ordinary .NET F#, with FABLE_COMPILER NOT defined (their
// `#if FABLE_COMPILER` branches are for a different target). Which packages, and where their
// sources are, is decided here and nowhere else.
// ---------------------------------------------------------------------------

/// Where a package ships its sources: under `fable/` (that is only the folder the Fable library
/// convention puts them in; nothing here is Fable).
let packageSourcesFolder (packageDirectory: string) = Path.Combine(packageDirectory, "fable")

/// A package whose sources the VM compilation uses instead of its assembly.
type SourcePackage =
    { Id: string
      /// The restored package's directory (`<packages>/<id>/<version>`).
      Directory: string
      /// Its sources, in the compile order of the project file it ships.
      Sources: string list }

/// The packages the VM runs from source: the rendering engine's own family, when the restored
/// package ships its sources.
let private isVmSourcePackage (id: string) (directory: string) =
    id.StartsWith("Rbt.", StringComparison.Ordinal)
    && Directory.Exists(packageSourcesFolder directory)
    && not (Seq.isEmpty (Directory.EnumerateFiles(packageSourcesFolder directory, "*.fsproj")))

/// The compile list of the project file a package ships. Its conditional items are not
/// evaluated, so a project with one is refused rather than guessed at.
let private packageCompileItems (directory: string) : string list =
    let folder = packageSourcesFolder directory
    let fsproj = Directory.EnumerateFiles(folder, "*.fsproj") |> Seq.head
    let doc = System.Xml.Linq.XDocument.Load fsproj
    let local (e: System.Xml.Linq.XElement) = e.Name.LocalName
    let hasCondition (e: System.Xml.Linq.XElement) = not (isNull (e.Attribute(System.Xml.Linq.XName.Get "Condition")))
    [ for item in doc.Descendants() do
        if local item = "Compile" then
            if hasCondition item || hasCondition item.Parent then
                failwithf "project-resolve: %s has a conditional Compile item; package sources are not evaluated by MSBuild" fsproj
            match item.Attribute(System.Xml.Linq.XName.Get "Include") with
            | null -> ()
            | inc -> yield Path.GetFullPath(Path.Combine(folder, inc.Value.Replace('\\', Path.DirectorySeparatorChar))) ]

/// One restored package: its directory and the ids it depends on.
type private RestoredPackage = { Directory: string; Dependencies: string list }

/// Packages that must stay assemblies even when they ship sources: the dependencies, direct or
/// not, of every package of the compilation (reachable from `roots`) that is referenced as an
/// assembly. Such a package's assembly refers to their types by assembly identity, so the same
/// types compiled from source would be different types to it (FS0074 "defined in an assembly
/// that is not referenced").
let private assemblyPinnedPackages (packages: IDictionary<string, RestoredPackage>) (roots: string list) : HashSet<string> =
    let reachable = HashSet<string>(StringComparer.OrdinalIgnoreCase)
    let work = Stack<string>()
    let addClosure (seen: HashSet<string>) ids =
        for id in List.rev ids do work.Push id
        while work.Count <> 0 do
            let id = work.Pop()
            if seen.Add id then
                match packages.TryGetValue id with
                | true, pkg -> for dep in List.rev pkg.Dependencies do work.Push dep
                | _ -> ()
    addClosure reachable roots
    let pinned = HashSet<string>(StringComparer.OrdinalIgnoreCase)
    for id in reachable do
        match packages.TryGetValue id with
        | true, pkg when not (isVmSourcePackage id pkg.Directory) -> addClosure pinned pkg.Dependencies
        | _ -> ()
    pinned

/// The source packages reachable from `roots` through source packages, dependencies first.
let private sourcePackageClosure (packages: IDictionary<string, RestoredPackage>) (roots: string list) : SourcePackage list =
    let visited = HashSet<string>(StringComparer.OrdinalIgnoreCase)
    let pinned = assemblyPinnedPackages packages roots
    let result = ResizeArray<SourcePackage>()
    let work = Stack<string * RestoredPackage option>()
    for root in List.rev roots do work.Push(root, None)
    while work.Count <> 0 do
        match work.Pop() with
        | id, Some pkg ->
            result.Add { Id = id; Directory = pkg.Directory; Sources = packageCompileItems pkg.Directory }
        | id, None ->
            match packages.TryGetValue id with
            | true, pkg when isVmSourcePackage id pkg.Directory && visited.Add id ->
                if pinned.Contains id then
                    eprintfn "[project-resolve] warning: %s ships sources but is referenced as its assembly: a package of this compilation that ships no sources depends on it (its types would differ from the source build's)" id
                else
                    work.Push(id, Some pkg)
                    for dep in List.rev pkg.Dependencies do work.Push(dep, None)
            | _ -> ()
    List.ofSeq result

/// Isolated gate for dependency-before-owner publication, cycles, repeated
/// roots and transitive pinning. All nodes share one real package manifest.
let checkPackageStack depth directory =
    let folder = packageSourcesFolder directory
    Directory.CreateDirectory folder |> ignore
    File.WriteAllText(Path.Combine(folder, "Package.fsproj"), "<Project><ItemGroup><Compile Include='Component.fs'/></ItemGroup></Project>")
    File.WriteAllText(Path.Combine(folder, "Component.fs"), "module StackPackage.Component\n")
    let ids = Array.init depth (sprintf "Rbt.Stack.%d")
    let graph = Dictionary<string, RestoredPackage>(StringComparer.OrdinalIgnoreCase)
    for i = 0 to depth - 1 do
        let next = ids[(i + 1) % depth]
        graph[ids[i]] <- { Directory = directory; Dependencies = [next; next] }
    let fromSource = sourcePackageClosure graph [ids[0]; ids[0]]
    if fromSource.Length <> depth then failwith "duplicate or omitted source package"
    fromSource |> List.iteri (fun i pkg ->
        if pkg.Id <> ids[depth - i - 1] || pkg.Sources <> [Path.Combine(folder, "Component.fs")] then
            failwithf "wrong dependency publication at %d" i)
    graph["AssemblyOnly"] <- { Directory = directory; Dependencies = [ids[0]] }
    let pinned = assemblyPinnedPackages graph ["AssemblyOnly"]
    if pinned.Count <> depth || ids |> Array.exists (pinned.Contains >> not) then failwith "incomplete transitive pin set"
    if not (sourcePackageClosure graph [ids[0]; "AssemblyOnly"]).IsEmpty then failwith "pinned package compiled from source"

let private packageRoot () =
    match Environment.GetEnvironmentVariable "NUGET_PACKAGES" with
    | null | "" -> Path.Combine(Environment.GetFolderPath Environment.SpecialFolder.UserProfile, ".nuget", "packages")
    | dir -> dir

/// The packages of a project's restore output (`obj/project.assets.json`), and its direct ones.
let private restoredFromAssets (assetsPath: string) : IDictionary<string, RestoredPackage> * string list =
    use doc = JsonDocument.Parse(File.ReadAllText assetsPath)
    let root = doc.RootElement
    let folder =
        root.GetProperty("packageFolders").EnumerateObject() |> Seq.map (fun p -> p.Name) |> Seq.tryHead
        |> Option.defaultWith packageRoot
    let libraries = root.GetProperty "libraries"
    let packages = Dictionary<string, RestoredPackage>(StringComparer.OrdinalIgnoreCase)
    for target in root.GetProperty("targets").EnumerateObject() do
        if not (target.Name.Contains "/") then
            for lib in target.Value.EnumerateObject() do
                let id = lib.Name.Substring(0, lib.Name.IndexOf '/')
                match lib.Value.TryGetProperty "type" with
                | true, t when t.GetString() = "package" && not (packages.ContainsKey id) ->
                    let deps =
                        match lib.Value.TryGetProperty "dependencies" with
                        | true, d -> d.EnumerateObject() |> Seq.map (fun p -> p.Name) |> List.ofSeq
                        | _ -> []
                    let path = libraries.GetProperty(lib.Name).GetProperty("path").GetString()
                    packages[id] <- { Directory = Path.Combine(folder, path); Dependencies = deps }
                | _ -> ()
    let direct =
        [ for fw in root.GetProperty("project").GetProperty("frameworks").EnumerateObject() do
            match fw.Value.TryGetProperty "dependencies" with
            | true, d -> for p in d.EnumerateObject() do yield p.Name
            | _ -> () ]
    packages :> IDictionary<_, _>, List.distinct direct

/// The packages of this application's own restore output (its .deps.json), for inputs that name
/// a package rather than a project (`package:Rbt.Text.Engine`).
let private restoredFromDeps () : IDictionary<string, RestoredPackage> =
    let depsPath =
        Path.Combine(AppContext.BaseDirectory, Path.GetFileNameWithoutExtension(Reflection.Assembly.GetEntryAssembly().Location) + ".deps.json")
    use doc = JsonDocument.Parse(File.ReadAllText depsPath)
    let root = doc.RootElement
    let libraries = root.GetProperty "libraries"
    let packages = Dictionary<string, RestoredPackage>(StringComparer.OrdinalIgnoreCase)
    for target in root.GetProperty("targets").EnumerateObject() do
        for lib in target.Value.EnumerateObject() do
            let id = lib.Name.Substring(0, lib.Name.IndexOf '/')
            match libraries.TryGetProperty lib.Name with
            | true, info when info.GetProperty("type").GetString() = "package" && not (packages.ContainsKey id) ->
                let deps =
                    match lib.Value.TryGetProperty "dependencies" with
                    | true, d -> d.EnumerateObject() |> Seq.map (fun p -> p.Name) |> List.ofSeq
                    | _ -> []
                packages[id] <- { Directory = Path.Combine(packageRoot (), info.GetProperty("path").GetString()); Dependencies = deps }
            | _ -> ()
    packages :> IDictionary<_, _>

/// The source packages behind a `package:<id>` input, dependencies first.
let sourcePackagesOf (id: string) : SourcePackage list =
    let packages = restoredFromDeps ()
    if not (packages.ContainsKey id) then failwithf "project-resolve: package %s is not in this application's restore output" id
    match sourcePackageClosure packages [ id ] with
    | [] -> failwithf "project-resolve: package %s ships no sources (%s)" id (packageSourcesFolder packages[id].Directory)
    | pkgs -> pkgs

/// Packages compiled from source in the current compilation: their assemblies are not referenced.
let private sourcePackageDirectories = HashSet<string>(StringComparer.OrdinalIgnoreCase)

let recordSourcePackages (pkgs: SourcePackage list) =
    for p in pkgs do sourcePackageDirectories.Add(Path.GetFullPath p.Directory) |> ignore

/// The compile list and reference closure of one project, as MSBuild evaluates it.
type ResolvedProject =
    { /// Absolute path of the .fsproj.
      ProjectPath: string
      /// This project's own output assembly. NEVER referenced when it is built from source.
      TargetPath: string
      /// Absolute source paths, in compile order. Excludes AppEntryPoint (see below).
      Sources: string list
      /// An Exe project's application entry-point file, if it has an implicit module.
      AppEntryPoint: string option
      /// Absolute assembly paths: project references, package references, framework ref pack.
      References: string list
      /// The project's direct package references that the VM compiles from source, with their
      /// source dependencies, dependencies first (see PACKAGE SOURCES).
      SourcePackages: SourcePackage list }

[<Literal>]
let private Configuration = "Debug"

[<Literal>]
let private TargetFramework = "net10.0"

let private cache = Dictionary<string, ResolvedProject>(StringComparer.OrdinalIgnoreCase)

/// Projects the CURRENT compilation is building FROM SOURCE, in input order.
let private inputProjects = ResizeArray<ResolvedProject>()

let private runMsbuild (projectPath: string) =
    let resultFile = Path.GetTempFileName()
    try
        let psi = ProcessStartInfo("dotnet")
        // -p:BuildProjectReferences=false: the referenced projects are already built (the harness
        // itself project-references them), and we only want the LISTS, not a rebuild.
        for a in
            [ "msbuild"
              projectPath
              "-t:ResolveReferences"
              "-getItem:Compile"
              "-getItem:ReferencePath"
              "-getProperty:TargetPath"
              "-getProperty:OutputType"
              "-getProperty:ProjectAssetsFile"
              "-getResultOutputFile:" + resultFile
              "-p:Configuration=" + Configuration
              "-p:TargetFramework=" + TargetFramework
              "-p:BuildProjectReferences=false"
              "-nologo"
              "-v:quiet" ] do
            psi.ArgumentList.Add a
        psi.RedirectStandardOutput <- true
        psi.RedirectStandardError <- true
        use proc = Process.Start psi
        let stdout = proc.StandardOutput.ReadToEnd()
        let stderr = proc.StandardError.ReadToEnd()
        proc.WaitForExit()
        if proc.ExitCode <> 0 then
            eprintfn "[project-resolve] msbuild failed for %s (exit %d)" projectPath proc.ExitCode
            eprintfn "%s" stdout
            eprintfn "%s" stderr
            failwithf "project-resolve: msbuild could not evaluate %s" projectPath
        File.ReadAllText resultFile
    finally
        try File.Delete resultFile with _ -> ()

let private itemIdentities (doc: JsonDocument) (name: string) =
    match doc.RootElement.TryGetProperty "Items" with
    | true, items ->
        match items.TryGetProperty name with
        | true, arr ->
            arr.EnumerateArray()
            |> Seq.map (fun e -> e.GetProperty("Identity").GetString())
            |> List.ofSeq
        | _ -> []
    | _ -> []

/// True when a file opens with a `namespace`/`module` declaration. A file that does NOT is an
/// IMPLICIT-module file, which F# permits only as the last source of an application (FS0222).
let private hasModuleDeclaration (path: string) =
    let mutable inBlockComment = false
    let mutable verdict = ValueNone
    let lines = File.ReadLines path
    use e = lines.GetEnumerator()
    while verdict.IsNone && e.MoveNext() do
        let line = e.Current.Trim()
        if inBlockComment then
            if line.Contains "*)" then inBlockComment <- false
        elif line.StartsWith "(*" then
            if not (line.Contains "*)") then inBlockComment <- true
        elif line = "" || line.StartsWith "//" || line.StartsWith "#" || line.StartsWith "[<" then
            ()
        else
            verdict <- ValueSome(line.StartsWith "namespace " || line.StartsWith "module ")
    match verdict with
    | ValueSome v -> v
    | ValueNone -> false

/// Resolve a project through MSBuild. Cached per process: the sweep's project-backed rows
/// pay this once (~1.8s), not once per source file.
let resolve (projectPath: string) : ResolvedProject =
    let full = Path.GetFullPath projectPath
    match cache.TryGetValue full with
    | true, cached -> cached
    | _ ->
        let projectDir =
            Path.GetDirectoryName full |> Option.ofObj |> Option.defaultValue "."
        use doc = JsonDocument.Parse(runMsbuild full)
        let property name =
            match doc.RootElement.TryGetProperty "Properties" with
            | true, props ->
                match props.TryGetProperty(name: string) with
                | true, v -> v.GetString()
                | _ -> ""
            | _ -> ""
        let targetPath = property "TargetPath"
        let outputType = property "OutputType"
        // Compile identities are relative to the project directory; references are absolute.
        let absolute (p: string) =
            if Path.IsPathRooted p then Path.GetFullPath p
            else Path.GetFullPath(Path.Combine(projectDir, p))
        let allSources = itemIdentities doc "Compile" |> List.map absolute
        let references = itemIdentities doc "ReferencePath" |> List.map absolute
        if List.isEmpty allSources then
            failwithf "project-resolve: %s evaluated to zero Compile items" full
        if List.isEmpty references then
            failwithf "project-resolve: %s evaluated to zero ReferencePath items" full
        // An application's LAST source may omit its module declaration - that is its entry point
        // (`[<EntryPoint>] let main`). We are not building that application: the harness compiles
        // a NAMED entry out of a library corpus, and it always splices its own bench sources
        // after the project's. Spliced after, an implicit-module file is FS0222 - and it defines
        // nothing the corpus can reference anyway. Drop it, and only it: a last file that DOES
        // declare a module is ordinary code and is kept.
        let last = List.last allSources
        let isAppEntryPoint =
            String.Equals(outputType, "Exe", StringComparison.OrdinalIgnoreCase)
            && not (hasModuleDeclaration last)
        let sources, appEntryPoint =
            if isAppEntryPoint then allSources |> List.take (allSources.Length - 1), Some last
            else allSources, None
        let assetsFile = property "ProjectAssetsFile"
        let sourcePackages =
            if String.IsNullOrWhiteSpace assetsFile || not (File.Exists assetsFile) then []
            else
                let packages, direct = restoredFromAssets assetsFile
                sourcePackageClosure packages direct
        let resolved =
            { SourcePackages = sourcePackages
              ProjectPath = full
              TargetPath = (if String.IsNullOrWhiteSpace targetPath then "" else Path.GetFullPath targetPath)
              Sources = sources
              AppEntryPoint = appEntryPoint
              References = references }
        cache[full] <- resolved
        resolved

/// Called by the input expansion for every .fsproj on the command line.
let recordInputProject (resolved: ResolvedProject) =
    if inputProjects |> Seq.forall (fun p -> not (String.Equals(p.ProjectPath, resolved.ProjectPath, StringComparison.OrdinalIgnoreCase))) then
        inputProjects.Add resolved

let hasInputProjects () = inputProjects.Count > 0

/// The reference set for the corpus currently being compiled: the union of every input
/// project's resolved closure, MINUS the output assembly of every project we are compiling from
/// source. Without that subtraction a project that references another project we ALSO build from
/// source (e.g. Bidi.Core.fsproj -> Unicode.Core.fsproj, both passed to the text rows) would
/// supply a binary second definition of every type in it.
let corpusReferences () : string list =
    let selfOutputs =
        inputProjects
        |> Seq.map (fun p -> p.TargetPath)
        |> Seq.filter (String.IsNullOrWhiteSpace >> not)
        |> fun xs -> HashSet<string>(xs, StringComparer.OrdinalIgnoreCase)
    let fromSourcePackage (r: string) =
        sourcePackageDirectories
        |> Seq.exists (fun dir -> r.StartsWith(dir.TrimEnd(Path.DirectorySeparatorChar) + string Path.DirectorySeparatorChar, StringComparison.OrdinalIgnoreCase))
    inputProjects
    |> Seq.collect (fun p -> p.References)
    |> Seq.filter (fun r -> not (selfOutputs.Contains r) && not (fromSourcePackage r))
    |> Seq.distinctBy (fun r -> r.ToLowerInvariant())
    |> List.ofSeq
