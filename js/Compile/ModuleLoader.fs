/// Module resolution and loading for ES modules
/// Resolves module graph from entry point, returns modules in topological order
module Js.Compile.ModuleLoader

open Js.Lang.Ast

/// A resolved module with its AST and import/export metadata
type ResolvedModule = {
    Path: string
    Source: SourceType
    Ast: Stmt list
    Imports: (string * ImportClause) list       // (sourcePath, clause)
    Exports: Map<string, string>                // externalName -> internalName
    DefaultExport: Expr option                  // export default expr
    ReExportFrom: (string * (string * string) list) list  // (resolvedPath, [(localName, exportedName)])
    ReExportStar: string list                              // resolved paths for export * from
}

/// Extract import metadata from a parsed module
let private extractImports (stmts: Stmt list) : (string * ImportClause) list =
    stmts |> List.choose (fun s ->
        match s with
        | SImport(clause, path) -> Some (path, clause)
        | _ -> None)

/// Extract export metadata from a parsed module
let private extractExports (stmts: Stmt list) : Map<string, string> * Expr option =
    let mutable exports = Map.empty
    let mutable defaultExport = None
    for s in stmts do
        match s with
        | SExport(ExportNames names) ->
            for (local, exported) in names do
                exports <- Map.add exported local exports
        | SExport(ExportDecl decl) ->
            match decl with
            | SFunction(name, _, _) | SAsyncFunction(name, _, _) | SGeneratorFunction(name, _, _) ->
                exports <- Map.add name name exports
            | SVar(name, _) | SLet(name, _) ->
                exports <- Map.add name name exports
            | SConst(name, _) ->
                exports <- Map.add name name exports
            | SBlock stmts | SSeq stmts ->
                // A declaration may expand into multiple statements (a class; a
                // destructuring, whose declarations may sit in an iterator guard).
                let pending = System.Collections.Generic.Stack<Stmt>(List.rev stmts)
                while pending.Count > 0 do
                    match pending.Pop() with
                    | SVar(name, _) | SLet(name, _) | SConst(name, _) ->
                        exports <- Map.add name name exports
                    | SFunction(name, _, _) ->
                        exports <- Map.add name name exports
                    | SSeq inner | SIteratorGuard(inner, _) -> for x in List.rev inner do pending.Push x
                    | _ -> ()
            | _ -> ()
        | SExportDefault expr ->
            defaultExport <- Some expr
            exports <- Map.add "default" "default" exports
        | _ -> ()
    (exports, defaultExport)

/// Extract re-export specifiers from a parsed module
let private extractReExports (stmts: Stmt list) : (string * (string * string) list) list * string list =
    let mutable reExportFrom = []
    let mutable reExportStar = []
    for s in stmts do
        match s with
        | SExport(ExportFrom(names, path)) ->
            reExportFrom <- (path, names) :: reExportFrom
        | SExport(ExportAllFrom path) ->
            reExportStar <- path :: reExportStar
        | _ -> ()
    (List.rev reExportFrom, List.rev reExportStar)

/// Resolve a module path relative to the importing module's directory
let private resolvePath (importerPath: string) (specifier: string) : string =
    if specifier.StartsWith("./") || specifier.StartsWith("../") then
        let dir = System.IO.Path.GetDirectoryName(importerPath)
        let resolved = System.IO.Path.Combine(dir, specifier)
        let resolved =
            if System.IO.File.Exists(resolved) then resolved
            elif System.IO.File.Exists(resolved + ".js") then resolved + ".js"
            elif System.IO.File.Exists(resolved + ".mjs") then resolved + ".mjs"
            else resolved
        System.IO.Path.GetFullPath(resolved)
    else
        // Bare specifier (e.g. "react") — not supported yet
        failwithf "Bare module specifier '%s' not supported (no node_modules resolution)" specifier

// Store the edge cursor with the unpublished module. Resolve a specifier only
// when reaching its edge: resolution (and not just fetching) can fail.
type private ModuleFrame = {
    Module: ResolvedModule
    mutable Edges: string list
}

let private resolveGraph resolve parseUrl load onCycle onFailure entryPath entrySource =
    let published = System.Collections.Generic.HashSet<string>()
    let visiting = System.Collections.Generic.HashSet<string>()
    let order = ResizeArray<ResolvedModule>()
    let stack = System.Collections.Generic.Stack<ModuleFrame>()
    let enter path source =
        if not (visiting.Add path) then onCycle path
        else
            let ast = Js.Lang.Parser.parseModule (parseUrl path) source
            let imports = extractImports ast
            let exports, defaultExport = extractExports ast
            let named, stars = extractReExports ast
            let m = {
                Path = path; Source = classifySource ast; Ast = ast
                Imports = imports; Exports = exports; DefaultExport = defaultExport
                ReExportFrom = named; ReExportStar = stars
            }
            stack.Push { Module = m; Edges = (List.map fst imports) @ (List.map fst named) @ stars }
    enter entryPath entrySource
    while stack.Count > 0 do
        let frame = stack.Peek()
        let m = frame.Module
        let resolveEdge = resolve m.Path
        try
            match frame.Edges with
            | spec :: rest ->
                frame.Edges <- rest
                let path = resolveEdge spec
                if not (published.Contains path) then
                    try
                        // The URL loader fetches even a back-edge before
                        // reporting its cycle. The file loader rejects it first.
                        load visiting path |> enter path
                    with ex -> onFailure path ex
            | [] ->
                let finished =
                    { m with
                        Imports = m.Imports |> List.map (fun (s,c) -> resolveEdge s, c)
                        ReExportFrom = m.ReExportFrom |> List.map (fun (s,n) -> resolveEdge s, n)
                        ReExportStar = m.ReExportStar |> List.map resolveEdge }
                order.Add finished
                published.Add m.Path |> ignore
                visiting.Remove m.Path |> ignore
                stack.Pop() |> ignore
        with ex ->
            // A dependency visit was inside the importing edge's handler.
            // Entry errors escape; failed dependencies remain in visiting,
            // as they did in the recursive loader.
            stack.Pop() |> ignore
            if stack.Count = 0 then reraise()
            onFailure m.Path ex
    List.ofSeq order

/// Resolve module graph starting from entry point (dependencies first).
let resolveModules (entryPath: string) : ResolvedModule list =
    let path = System.IO.Path.GetFullPath entryPath
    let cycle p = failwithf "Circular module dependency detected: %s" p
    let load (visiting: System.Collections.Generic.HashSet<string>) p =
        if visiting.Contains p then cycle p
        System.IO.File.ReadAllText p
    resolveGraph resolvePath (fun p -> System.Uri(p).AbsoluteUri) load cycle
        (fun _ ex -> System.Runtime.ExceptionServices.ExceptionDispatchInfo.Throw ex)
        path (System.IO.File.ReadAllText path)

/// Resolve a module graph from a URL entry point. The host resolves specifiers:
/// `resolveSpecifier baseUrl specifier` returns the module's URL or throws (for a web page, HTML
/// "resolve a module specifier" with the page's import map, engine/ImportMap.fs). The base URL is
/// `entryBaseUrl` for the entry's own imports (the document base URL of an inline module script)
/// and each module's URL for its imports. `fetchSource` returns a module's source text.
let resolveModulesFromUrl
    (resolveSpecifier: string -> string -> string)
    (entryUrl: string) (entryBaseUrl: string) (entrySource: string)
    (fetchSource: string -> string) : ResolvedModule list =
    let resolve importer specifier =
        resolveSpecifier (if importer = entryUrl then entryBaseUrl else importer) specifier
    resolveGraph resolve id (fun _ url -> fetchSource url)
        (eprintfn "[module] Circular dependency: %s")
        (fun url ex -> eprintfn "[module] Failed to fetch %s: %s" url ex.Message)
        entryUrl entrySource
