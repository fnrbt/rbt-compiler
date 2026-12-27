/// Typed FCS front-end scaffolding (migration steps T1 + T2).
///
/// It provides:
///   * `parseAndCheckFSharpMany` - a real type-checked project (keepAssemblyContents=true)
///     yielding `FSharpImplementationFileContents` / `FSharpExpr` typed trees.
///   * a node census over the typed corpus (risk inventory for the migration).
module Rbt.Compiler.FSharpFrontend.TypedFrontend

open System
open System.IO
open System.Collections.Generic
open FSharp.Compiler.CodeAnalysis
open FSharp.Compiler.Diagnostics
open FSharp.Compiler.Symbols
open FSharp.Compiler.Symbols.FSharpExprPatterns
open FSharp.Compiler.Syntax
open FSharp.Compiler.Text

/// PLATFORM assemblies for a corpus of BARE .fs FILES (no .fsproj on the command line): things
/// such a corpus binds against but never defines, so referencing them cannot shadow anything we
/// are compiling from source.
///
/// The legacy front-end never type-checks, so it simply ignores a type it cannot see
/// (`engine/DrawOp.fs` says `type ImageBitmap = Renderer.Types.Framebuffer`). The typed one must
/// resolve it or the whole compilation unit fails to check - so the assembly has to be on the
/// reference list. It is deliberately NOT a wildcard over the harness's output directory:
/// referencing Engine.dll while compiling engine/*.fs from source would give every corpus type
/// two definitions. Anything missing shows up as a LOUD type error naming the type.
///
/// When the corpus IS backed by projects, this list is not used at all: the reference closure is
/// derived from the projects themselves (ProjectResolve.corpusReferences), which is both exact
/// and self-maintaining.
let private platformAssemblyNames = [ "Renderer.dll" ]

let private platformAssemblyReferences () =
    let baseDir = AppContext.BaseDirectory
    platformAssemblyNames
    |> List.choose (fun name ->
        let path = Path.Combine(baseDir, name)
        if File.Exists path then Some("-r:" + path) else None)

let private isReferenceOption (o: string) =
    o.StartsWith("-r:", StringComparison.Ordinal)
    || o.StartsWith("--reference:", StringComparison.Ordinal)

/// Conditional-compilation symbols for the checked sources: each becomes `--define:X`, so `#if X`
/// blocks are taken. Empty by default. Set before checking; part of the checked-project cache key.
let mutable defines : string list = []

/// Build project options from the same inputs the existing harness takes.
///
/// Reference resolution has two modes, chosen by what is actually on the command line:
///
///   * A corpus backed by one or more .fsproj: the references are the union of those projects'
///     MSBuild-resolved closures, minus the output assembly of every project we compile from
///     source (ProjectResolve.corpusReferences). That closure already contains the framework ref
///     pack, FSharp.Core and every package, so it REPLACES the script-derived reference set
///     rather than being appended to it - two FSharp.Core paths on one command line is its own
///     failure mode. Non-reference flags from script resolution (target profile, langversion,
///     --noframework) are kept.
///
///   * A corpus of bare .fs files: script resolution supplies the framework set, plus the
///     platform assemblies above.
let private projectOptionsFor (checker: FSharpChecker) (paths: string list) =
    let paths = paths |> List.map Path.GetFullPath
    match paths with
    | [] -> failwith "typed-frontend: no source files"
    | first :: _ ->
        let text = SourceText.ofString (File.ReadAllText first)
        let opts, diagnostics =
            checker.GetProjectOptionsFromScript(
                first,
                text,
                assumeDotNetFramework = false,
                useSdkRefs = true)
            |> Async.RunSynchronously
        for d in diagnostics do
            eprintfn "[typed-frontend] script-options: %s" d.Message
        let projectDir =
            Path.GetDirectoryName first
            |> Option.ofObj
            |> Option.defaultValue "."
        let otherOptions =
            if ProjectResolve.hasInputProjects () then
                let flags = opts.OtherOptions |> Array.filter (isReferenceOption >> not)
                let flags =
                    if flags |> Array.exists (fun o -> o = "--noframework") then flags
                    else Array.append flags [| "--noframework" |]
                let refs =
                    ProjectResolve.corpusReferences ()
                    |> List.map (fun r -> "-r:" + r)
                    |> Array.ofList
                Array.append flags refs
            else
                Array.append opts.OtherOptions (Array.ofList (platformAssemblyReferences ()))
        let otherOptions =
            Array.append otherOptions (defines |> List.map (fun d -> "--define:" + d) |> Array.ofList)
        { opts with
            ProjectFileName = Path.Combine(projectDir, "TypedFrontend.fsproj")
            SourceFiles = Array.ofList paths
            OtherOptions = otherOptions
            UseScriptResolutionRules = false
            IsIncompleteTypeCheckEnvironment = false }

/// A checked project is an FCS object graph (implementation bodies, symbols and checker
/// state), not a reusable piece of representation metadata. Keep it only inside callers
/// deliberately lowering several entries of the same corpus in one operation.
let mutable private checkedProjects: Dictionary<string, FSharpCheckProjectResults * (range -> range -> bool)> option = None

let withCachedProjects (f: unit -> 'T) : 'T =
    match checkedProjects with
    | Some _ -> f () // Nested uses share their outer scope; only its owner releases the graph.
    | None ->
        checkedProjects <- Some(Dictionary<_, _>())
        try f ()
        finally checkedProjects <- None

// For `array.[i] a b`, FCS exposes the same nested unary Applications as
// `(array.[i] a) b`. Only the original syntax still knows whether a and b
// must both be evaluated before entering the closure. Index adjacent arguments
// on demand from the project's cached parse, never from text or column gaps.
let private adjacentArguments (checker: FSharpChecker) (opts: FSharpProjectOptions) =
    let files = Dictionary<string, HashSet<struct (range * range)>>()
    let rec argumentRange = function
        | SynExpr.Paren(inner, _, _, _) -> argumentRange inner
        | expr -> expr.Range
    let index path =
        let pairs = HashSet<struct (range * range)>()
        // Generated expressions and #line directives can name non-project
        // files. Without matching syntax, retain the typed boundaries.
        if Array.contains path opts.SourceFiles then
            let parsed = checker.GetBackgroundParseResultsForFileInProject(path, opts) |> Async.RunSynchronously
            parsed.ParseTree |> ParsedInput.fold (fun () _ node ->
                match node with
                | SyntaxNode.SynExpr(SynExpr.App(_, false, SynExpr.App(_, false, _, left, _), right, _)) ->
                    pairs.Add(struct (argumentRange left, argumentRange right)) |> ignore
                | _ -> ()) ()
        files.Add(path, pairs)
        pairs
    fun (left: range) (right: range) ->
        let pairs =
            match files.TryGetValue left.FileName with
            | true, cached -> cached
            | _ -> index left.FileName
        pairs.Contains(struct (left, right))

let rec internal parseAndCheckWithApplications (paths: string list) =
    match checkedProjects with
    | None -> parseAndCheckFSharpManyUncached paths
    | Some cache ->
        let key = String.concat "\n" (paths @ (defines |> List.map (fun d -> "--define:" + d)))
        match cache.TryGetValue key with
        | true, results -> results
        | _ ->
            let results = parseAndCheckFSharpManyUncached paths
            cache[key] <- results
            results

and private parseAndCheckFSharpManyUncached (paths: string list) =
    let checker = FSharpChecker.Create(keepAssemblyContents = true)
    let opts = projectOptionsFor checker paths
    let results = checker.ParseAndCheckProject opts |> Async.RunSynchronously
    let errors =
        results.Diagnostics
        |> Array.filter (fun d -> d.Severity = FSharpDiagnosticSeverity.Error)
    if errors.Length > 0 then
        eprintfn "[typed-frontend] %d type error(s):" errors.Length
        let shown = 60
        for d in errors |> Array.truncate shown do
            eprintfn "  %s(%d,%d): FS%04d: %s" d.FileName d.StartLine d.StartColumn d.ErrorNumber d.Message
        if errors.Length > shown then
            eprintfn "  ... %d more (set JS_FSHARP_TYPED_ALL_DIAGNOSTICS=1 for all)" (errors.Length - shown)
            if Environment.GetEnvironmentVariable "JS_FSHARP_TYPED_ALL_DIAGNOSTICS" = "1" then
                for d in errors |> Array.skip shown do
                    eprintfn "  %s(%d,%d): FS%04d: %s" d.FileName d.StartLine d.StartColumn d.ErrorNumber d.Message
        failwithf "typed-frontend: type check failed with %d error(s)" errors.Length
    results, adjacentArguments checker opts

let parseAndCheckFSharpMany paths = parseAndCheckWithApplications paths |> fst

// ---------------------------------------------------------------------------
// Typed tree traversal
// ---------------------------------------------------------------------------

/// FSharpExpr nodes are wrapped in DebugPoint; peel them off.
let rec stripDebugPoints (e: FSharpExpr) =
    match e with
    | DebugPoint(_, inner) -> stripDebugPoints inner
    | _ -> e

/// Immediate children. ImmediateSubExpressions is the general source of truth,
/// but we handle the nested-body shapes explicitly so no body is missed.
let private childrenOf (e: FSharpExpr) : FSharpExpr list =
    match e with
    | DebugPoint(_, inner) -> [ inner ]
    | ObjectExpr(_, baseCall, overrides, interfaceImpls) ->
        [ yield baseCall
          for o in overrides -> o.Body
          for (_, os) in interfaceImpls do
              for o in os -> o.Body ]
    | DecisionTree(decision, targets) ->
        [ yield decision
          for (_, target) in targets -> target ]
    | _ -> List.ofSeq e.ImmediateSubExpressions

/// Node kind name. Uses single-wildcard patterns so it is immune to
/// version-specific active-pattern arities.
let nodeKind (e: FSharpExpr) =
    match e with
    | DebugPoint _ -> "DebugPoint"
    // NOTE: in FCS both |Call| and |CallWithWitnesses| match EVERY call node;
    // CallWithWitnesses merely also surfaces the witness list, which is empty for
    // ordinary calls. Only a non-empty witness list means a real SRTP witness call.
    | CallWithWitnesses(_, _, _, _, witnesses, _) when not (List.isEmpty witnesses) -> "CallWithWitnesses"
    | Call _ -> "Call"
    | WitnessArg _ -> "WitnessArg"
    | TraitCall _ -> "TraitCall"
    | ObjectExpr _ -> "ObjectExpr"
    | ILAsm _ -> "ILAsm"
    | ILFieldGet _ -> "ILFieldGet"
    | ILFieldSet _ -> "ILFieldSet"
    | AddressOf _ -> "AddressOf"
    | AddressSet _ -> "AddressSet"
    | DecisionTree _ -> "DecisionTree"
    | DecisionTreeSuccess _ -> "DecisionTreeSuccess"
    | FastIntegerForLoop _ -> "FastIntegerForLoop"
    | WhileLoop _ -> "WhileLoop"
    | TypeLambda _ -> "TypeLambda"
    | Coerce _ -> "Coerce"
    | TypeTest _ -> "TypeTest"
    | NewObject _ -> "NewObject"
    | NewDelegate _ -> "NewDelegate"
    | NewRecord _ -> "NewRecord"
    | NewAnonRecord _ -> "NewAnonRecord"
    | AnonRecordGet _ -> "AnonRecordGet"
    | NewUnionCase _ -> "NewUnionCase"
    | NewTuple _ -> "NewTuple"
    | NewArray _ -> "NewArray"
    | TupleGet _ -> "TupleGet"
    | UnionCaseGet _ -> "UnionCaseGet"
    | UnionCaseSet _ -> "UnionCaseSet"
    | UnionCaseTag _ -> "UnionCaseTag"
    | UnionCaseTest _ -> "UnionCaseTest"
    | FSharpFieldGet _ -> "FSharpFieldGet"
    | FSharpFieldSet _ -> "FSharpFieldSet"
    | Lambda _ -> "Lambda"
    | Application _ -> "Application"
    | Let _ -> "Let"
    | LetRec _ -> "LetRec"
    | IfThenElse _ -> "IfThenElse"
    | Sequential _ -> "Sequential"
    | TryFinally _ -> "TryFinally"
    | TryWith _ -> "TryWith"
    | ValueSet _ -> "ValueSet"
    | DefaultValue _ -> "DefaultValue"
    | Const _ -> "Const"
    | Value _ -> "Value"
    | ThisValue _ -> "ThisValue"
    | BaseValue _ -> "BaseValue"
    | Quote _ -> "Quote"
    | _ -> "OTHER/UNMATCHED"

let private walkExpr (visit: FSharpExpr -> unit) (e: FSharpExpr) =
    let pending = Stack<FSharpExpr>()
    pending.Push e
    while pending.Count <> 0 do
        let node = pending.Pop()
        visit node
        for child in List.rev (childrenOf node) do pending.Push child

/// Visit declarations in file order, descending through every nested entity.
let iterLeafDeclarations visit declarations =
    let pending = Stack<FSharpImplementationFileDeclaration>(List.rev declarations)
    while pending.Count <> 0 do
        match pending.Pop() with
        | FSharpImplementationFileDeclaration.Entity(_, children) ->
            for child in List.rev children do pending.Push child
        | declaration -> visit declaration

/// The enclosing member of an expression. The typed tree contains members that do
/// not exist in the untyped AST at all - notably the auto-generated structural
/// Equals / GetHashCode / CompareTo of every record & union - so the census must
/// attribute nodes to their owner to avoid inflating the migration risk.
let private walkDeclOwned (visit: FSharpMemberOrFunctionOrValue option -> FSharpExpr -> unit) d =
    match d with
    | FSharpImplementationFileDeclaration.Entity _ -> ()
    | FSharpImplementationFileDeclaration.MemberOrFunctionOrValue(mfv, _, body) ->
        walkExpr (visit (Some mfv)) body
    | FSharpImplementationFileDeclaration.InitAction e -> walkExpr (visit None) e

let private walkResultsOwned visit (results: FSharpCheckProjectResults) =
    for file in results.AssemblyContents.ImplementationFiles do
        iterLeafDeclarations (walkDeclOwned visit) file.Declarations

/// True when the enclosing member is compiler-generated (structural equality,
/// comparison, hashing, ...). Such members have no source AST counterpart, so the
/// typed front-end will simply not lower them.
let private isGenerated (owner: FSharpMemberOrFunctionOrValue option) =
    match owner with
    | Some mfv ->
        try
            mfv.IsCompilerGenerated
            || (mfv.IsMember
                && (match mfv.CompiledName with
                    | "Equals" | "GetHashCode" | "CompareTo" | "ToString" -> true
                    | _ -> false))
        with _ -> false
    | None -> false

// ---------------------------------------------------------------------------
// Node census (T1)
// ---------------------------------------------------------------------------

/// Kinds whose presence is a migration risk: they have no analogue in the
/// current untyped lowering and must be handled or fail fast.
let private riskyKinds =
    set [ "ObjectExpr"; "TraitCall"; "CallWithWitnesses"; "WitnessArg"
          "ILAsm"; "ILFieldGet"; "ILFieldSet"; "AddressOf"; "AddressSet"
          "Quote"; "OTHER/UNMATCHED" ]

let runNodeCensus (paths: string list) =
    let results = parseAndCheckFSharpMany paths
    // counts.[kind] = (nodes in real user code, nodes in compiler-generated members)
    let counts = Dictionary<string, int * int>()
    let riskySites = Dictionary<string, ResizeArray<string>>()
    let mutable total = 0
    let mutable totalGenerated = 0

    results
    |> walkResultsOwned (fun owner e ->
        total <- total + 1
        let gen = isGenerated owner
        if gen then totalGenerated <- totalGenerated + 1
        let kind = nodeKind e
        let user, generated =
            match counts.TryGetValue kind with
            | true, v -> v
            | _ -> (0, 0)
        counts[kind] <- (if gen then (user, generated + 1) else (user + 1, generated))
        // Only real user-code sites are a migration risk; generated members are not lowered.
        if riskyKinds.Contains kind && not gen then
            let sites =
                match riskySites.TryGetValue kind with
                | true, s -> s
                | _ ->
                    let s = ResizeArray<string>()
                    riskySites[kind] <- s
                    s
            let r = e.Range
            sites.Add(sprintf "%s:%d-%d" (Path.GetFileName r.FileName) r.StartLine r.EndLine))

    printfn ""
    printfn "=== typed node census ==="
    printfn "files=%d  exprNodes=%d  (userCode=%d, compilerGenerated=%d)"
        (List.length results.AssemblyContents.ImplementationFiles) total (total - totalGenerated) totalGenerated
    printfn ""
    printfn "compiler-generated members (auto Equals/GetHashCode/CompareTo of every record & union)"
    printfn "have NO counterpart in the untyped AST and will not be lowered - they are excluded"
    printfn "from the risk columns below."
    printfn ""
    printfn "%-24s %12s %12s %10s" "kind" "userCode" "generated" "total"
    printfn "%s" (String('-', 62))
    for KeyValue(kind, (user, generated)) in counts |> Seq.sortByDescending (fun kv -> fst kv.Value + snd kv.Value) do
        let flag =
            if riskyKinds.Contains kind && user > 0 then "  <-- RISK"
            elif riskyKinds.Contains kind then "  (generated only)"
            else ""
        printfn "%-24s %12d %12d %10d%s" kind user generated (user + generated) flag
    printfn "%s" (String('-', 62))
    printfn "%-24s %12d %12d %10d" "TOTAL" (total - totalGenerated) totalGenerated total

    printfn ""
    printfn "=== risky-kind sites (USER CODE ONLY) ==="
    if riskySites.Count = 0 then
        printfn "(none in user code)"
    else
        for KeyValue(kind, sites) in riskySites |> Seq.sortBy (fun kv -> kv.Key) do
            printfn ""
            printfn "%s (%d user-code nodes):" kind sites.Count
            let grouped =
                sites
                |> Seq.countBy id
                |> Seq.sortByDescending snd
                |> Seq.toList
            for (site, n) in grouped |> List.truncate 40 do
                printfn "    %s%s" site (if n > 1 then sprintf "  x%d" n else "")
            if grouped.Length > 40 then
                printfn "    ... and %d more distinct site(s)" (grouped.Length - 40)

// ---------------------------------------------------------------------------
// Typed tree dump (T1)
// ---------------------------------------------------------------------------

let dumpTypedTree (entry: string) (paths: string list) =
    let results = parseAndCheckFSharpMany paths
    let mutable found = false

    let rec dump depth (e: FSharpExpr) =
        let pad = String(' ', depth * 2)
        let r = e.Range
        let extra =
            match e with
            | CallWithWitnesses(_, mfv, _, _, _, _) -> sprintf " -> %s" mfv.FullName
            | Call(_, mfv, _, _, _) -> sprintf " -> %s" mfv.FullName
            | Value v -> sprintf " %s" v.DisplayName
            | TraitCall(_, name, _, _, _, _) -> sprintf " trait %s" name
            | _ -> ""
        printfn "%s%s [%d:%d] : %s%s" pad (nodeKind e) r.StartLine r.StartColumn (e.Type.Format(FSharpDisplayContext.Empty)) extra
        if depth < 40 then
            for c in childrenOf e do
                dump (depth + 1) c

    let find (d: FSharpImplementationFileDeclaration) =
        match d with
        | FSharpImplementationFileDeclaration.Entity _ -> ()
        | FSharpImplementationFileDeclaration.MemberOrFunctionOrValue(mfv, ps, body) ->
            if mfv.CompiledName = entry || mfv.DisplayName = entry then
                found <- true
                printfn ""
                printfn "=== typed tree: %s ===" mfv.FullName
                printfn "declared: %s:%d" mfv.DeclarationLocation.FileName mfv.DeclarationLocation.StartLine
                // The DECLARED parameter groups. These are what the call sites must agree with:
                // FCS flattens a tuple-typed top-level parameter into one arg per element, so a
                // `Score -> Score -> Score` can arrive here as EIGHT ints.
                printfn
                    "params: %s"
                    (ps
                     |> List.map (fun g ->
                         g
                         |> List.map (fun (p: FSharpMemberOrFunctionOrValue) ->
                             sprintf "%s:%s" p.CompiledName (p.FullType.Format FSharpDisplayContext.Empty))
                         |> String.concat ", ")
                     |> List.map (sprintf "(%s)")
                     |> String.concat " ")
                printfn ""
                dump 0 body
        | FSharpImplementationFileDeclaration.InitAction _ -> ()

    for file in results.AssemblyContents.ImplementationFiles do
        iterLeafDeclarations find file.Declarations

    if not found then
        failwithf "typed-frontend: no top-level binding named '%s' in corpus" entry

// ---------------------------------------------------------------------------
// T2: identity differential
// ---------------------------------------------------------------------------

type CallIdentity =
    { File: string
      StartLine: int
      StartCol: int
      EndLine: int
      EndCol: int
      /// Compiled name of the resolved symbol.
      CompiledName: string
      /// Declaring entity's full name (the checker's ground truth for "who is this").
      Entity: string
      /// True when the symbol is declared inside the corpus we compiled (a source
      /// binding); false when it comes from FSharp.Core / BCL / another assembly.
      IsCorpusSource: bool
      Kind: string }
