/// Module resolution and loading for ES modules
/// Resolves module graph from entry point, returns modules in topological order
module Js.Compile.ModuleLoader

open Js.Lang.Ast

/// A resolved module with its AST and import/export metadata
type ResolvedModule = {
    Path: string
    SourceLength: int
    Source: SourceType
    Ast: Stmt list
    Imports: (string * ImportClause) list       // (sourcePath, clause)
    Exports: Map<string, string>                // externalName -> internalName
    DefaultExport: Expr option                  // export default expr
    ReExportFrom: (string * (string * string) list) list  // (resolvedPath, [(localName, exportedName)])
    ReExportStar: string list                              // resolved paths for export * from
    /// An `await` outside every function: the module body is evaluated as an async function.
    HasTopLevelAwait: bool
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
            | SFunction(name, _, _) | SAsyncFunction(name, _, _) | SGeneratorFunction(name, _, _) | SAsyncGeneratorFunction(name, _, _) ->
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

type private ModuleFrame = {
    Module: ResolvedModule
    mutable Edges: string list
}

let private resolveGraph resolve parse load entryPath entrySource =
    let published = System.Collections.Generic.HashSet<string>()
    let visiting = System.Collections.Generic.HashSet<string>()
    let order = ResizeArray<ResolvedModule>()
    let stack = System.Collections.Generic.Stack<ModuleFrame>()
    let enter path (source: string) =
        visiting.Add path |> ignore
        let ast = parse path source
        let hasTopLevelAwait = Js.Lang.Parser.lastModuleHasTopLevelAwait
        let resolveEdge = resolve path
        let exports, defaultExport = extractExports ast
        let named, stars = extractReExports ast
        let m = {
            Path = path; SourceLength = source.Length; Source = classifySource ast; Ast = ast
            Imports = extractImports ast |> List.map (fun (s,c) -> resolveEdge s, c)
            Exports = exports; DefaultExport = defaultExport
            ReExportFrom = named |> List.map (fun (s,n) -> resolveEdge s, n)
            ReExportStar = stars |> List.map resolveEdge
            HasTopLevelAwait = hasTopLevelAwait
        }
        stack.Push { Module = m; Edges = (List.map fst m.Imports) @ (List.map fst m.ReExportFrom) @ m.ReExportStar }
    enter entryPath entrySource
    while stack.Count > 0 do
        let frame = stack.Peek()
        match frame.Edges with
        | path :: rest ->
            frame.Edges <- rest
            if visiting.Contains path then failwithf "Circular module dependency detected: %s" path
            if not (published.Contains path) then enter path (load path)
        | [] ->
            order.Add frame.Module
            published.Add frame.Module.Path |> ignore
            visiting.Remove frame.Module.Path |> ignore
            stack.Pop() |> ignore
    List.ofSeq order

/// Resolve module graph starting from entry point (dependencies first).
let resolveModules (entryPath: string) : ResolvedModule list =
    let path = System.IO.Path.GetFullPath entryPath
    let parse p = Js.Lang.Parser.parseModule (System.Uri(p).AbsoluteUri)
    resolveGraph resolvePath parse System.IO.File.ReadAllText path (System.IO.File.ReadAllText path)

/// Resolve a module graph from a URL entry point. The host resolves specifiers:
/// `resolveSpecifier baseUrl specifier` returns the module's URL or throws (for a web page, HTML
/// "resolve a module specifier" with the page's import map, engine/ImportMap.fs). The base URL is
/// `entryBaseUrl` for the entry's own imports (the document base URL of an inline module script)
/// and each module's URL for its imports. `fetchSource` returns a module's source text.
let resolveModulesFromUrl
    (resolveSpecifier: string -> string -> string)
    (entryUrl: string) (entryBaseUrl: string) (entrySource: string)
    (fetchSource: string -> string) : ResolvedModule list =
    let importBase url = if url = entryUrl then entryBaseUrl else url
    let resolve url = resolveSpecifier (importBase url)
    let parse url = Js.Lang.Parser.parseModuleWithImportBase url (importBase url)
    resolveGraph resolve parse fetchSource entryUrl entrySource
