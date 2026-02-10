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
            let ast = Js.Lang.Parser.parse source
            let srcType = classifySource ast
            let imports = extractImports ast
            let (exports, defaultExport) = extractExports ast

            // Recursively resolve dependencies
            for (specifier, _) in imports do
                let depPath = resolvePath path specifier
                visit depPath

            let m = {
                Path = path
                Source = srcType
                Ast = ast
                Imports = imports |> List.map (fun (spec, clause) -> (resolvePath path spec, clause))
                Exports = exports
                DefaultExport = defaultExport
            }
            resolved.[path] <- m
            visiting.Remove(path) |> ignore
            order.Add(path)

    visit entryPath
    order |> Seq.toList |> List.map (fun p -> resolved.[p])
