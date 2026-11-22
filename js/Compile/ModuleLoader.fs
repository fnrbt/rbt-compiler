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
            | SBlock stmts ->
                // Multi-decl: export let a = 1, b = 2
                for inner in stmts do
                    match inner with
                    | SVar(name, _) | SLet(name, _) | SConst(name, _) ->
                        exports <- Map.add name name exports
                    | SFunction(name, _, _) ->
                        exports <- Map.add name name exports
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

/// Resolve module graph starting from entry point.
/// Returns modules in topological order (dependencies first).
let resolveModules (entryPath: string) : ResolvedModule list =
    let entryPath = System.IO.Path.GetFullPath(entryPath)
    let resolved = System.Collections.Generic.Dictionary<string, ResolvedModule>()
    let visiting = System.Collections.Generic.HashSet<string>()
    let order = ResizeArray<string>()

    let rec visit (path: string) =
        if resolved.ContainsKey(path) then ()
        elif visiting.Contains(path) then
            failwithf "Circular module dependency detected: %s" path
        else
            visiting.Add(path) |> ignore
            let source = System.IO.File.ReadAllText(path)
            let ast = Js.Lang.Parser.parseModule (System.Uri(path).AbsoluteUri) source
            let srcType = classifySource ast
            let imports = extractImports ast
            let (exports, defaultExport) = extractExports ast
            let (reExportFrom, reExportStar) = extractReExports ast

            // Recursively resolve dependencies
            for (specifier, _) in imports do
                let depPath = resolvePath path specifier
                visit depPath

            // Also resolve re-export dependencies
            for (specifier, _) in reExportFrom do
                let depPath = resolvePath path specifier
                visit depPath
            for specifier in reExportStar do
                let depPath = resolvePath path specifier
                visit depPath

            let m = {
                Path = path
                Source = srcType
                Ast = ast
                Imports = imports |> List.map (fun (spec, clause) -> (resolvePath path spec, clause))
                Exports = exports
                DefaultExport = defaultExport
                ReExportFrom = reExportFrom |> List.map (fun (spec, names) -> (resolvePath path spec, names))
                ReExportStar = reExportStar |> List.map (fun spec -> resolvePath path spec)
            }
            resolved.[path] <- m
            visiting.Remove(path) |> ignore
            order.Add(path)

    visit entryPath
    order |> Seq.toList |> List.map (fun p -> resolved.[p])

/// Resolve a URL-relative module specifier
let private resolveUrl (importerUrl: string) (specifier: string) : string =
    if specifier.StartsWith("./") || specifier.StartsWith("../") then
        let baseUri = System.Uri(importerUrl)
        System.Uri(baseUri, specifier).AbsoluteUri
    elif specifier.StartsWith("/") then
        let baseUri = System.Uri(importerUrl)
        let root = sprintf "%s://%s" baseUri.Scheme baseUri.Authority
        root + specifier
    elif specifier.StartsWith("http://") || specifier.StartsWith("https://") then
        specifier
    else
        // Bare specifier — not supported for URL resolution
        failwithf "Bare module specifier '%s' not supported" specifier

/// Resolve module graph from a URL entry point using a fetcher function.
/// fetchSource is called with a URL and should return the JS source text.
let resolveModulesFromUrl (entryUrl: string) (entrySource: string) (fetchSource: string -> string) : ResolvedModule list =
    let resolved = System.Collections.Generic.Dictionary<string, ResolvedModule>()
    let visiting = System.Collections.Generic.HashSet<string>()
    let order = ResizeArray<string>()

    let rec visit (url: string) (source: string) =
        if resolved.ContainsKey(url) then ()
        elif visiting.Contains(url) then
            eprintfn "[module] Circular dependency: %s" url
        else
            visiting.Add(url) |> ignore
            let ast = Js.Lang.Parser.parseModule url source
            let srcType = classifySource ast
            let imports = extractImports ast
            let (exports, defaultExport) = extractExports ast
            let (reExportFrom, reExportStar) = extractReExports ast

            for (specifier, _) in imports do
                let depUrl = resolveUrl url specifier
                if not (resolved.ContainsKey(depUrl)) then
                    try
                        let depSource = fetchSource depUrl
                        visit depUrl depSource
                    with ex ->
                        eprintfn "[module] Failed to fetch %s: %s" depUrl ex.Message

            // Also resolve re-export dependencies
            for (specifier, _) in reExportFrom do
                let depUrl = resolveUrl url specifier
                if not (resolved.ContainsKey(depUrl)) then
                    try
                        let depSource = fetchSource depUrl
                        visit depUrl depSource
                    with ex ->
                        eprintfn "[module] Failed to fetch %s: %s" depUrl ex.Message
            for specifier in reExportStar do
                let depUrl = resolveUrl url specifier
                if not (resolved.ContainsKey(depUrl)) then
                    try
                        let depSource = fetchSource depUrl
                        visit depUrl depSource
                    with ex ->
                        eprintfn "[module] Failed to fetch %s: %s" depUrl ex.Message

            let m = {
                Path = url
                Source = srcType
                Ast = ast
                Imports = imports |> List.map (fun (spec, clause) -> (resolveUrl url spec, clause))
                Exports = exports
                DefaultExport = defaultExport
                ReExportFrom = reExportFrom |> List.map (fun (spec, names) -> (resolveUrl url spec, names))
                ReExportStar = reExportStar |> List.map (fun spec -> resolveUrl url spec)
            }
            resolved.[url] <- m
            visiting.Remove(url) |> ignore
            order.Add(url)

    visit entryUrl entrySource
    order |> Seq.toList |> List.map (fun p -> resolved.[p])
