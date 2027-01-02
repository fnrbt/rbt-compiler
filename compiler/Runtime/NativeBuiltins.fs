/// Runtime builtins for hosts without the JS engine: QuoteLang definitions compiled as one batch,
/// either into a JIT region (a BuiltinRegistry for SemispaceRuntime and other in-process hosts)
/// or into a relocatable AOT module that exports each builtin under its own name.
///
/// This is the JS-free counterpart of js/Runtime/BuiltinRegistry's define / defineBuiltins /
/// compileAllPending. A pack is a named set of definitions; installing it adds it to the
/// process-wide list that `compileJit` / `compileAot` compile. Every installed pack is compiled
/// in the same batch, so a definition can call any other one (by its QuoteLang marker or, inside
/// a group, by name). Calls from compiled programs reach them as registered builtins (JIT) or as
/// external symbols (AOT), with the internal direct convention.
module Js.Runtime.NativeBuiltins

open System
open Microsoft.FSharp.Quotations
open Microsoft.FSharp.Quotations.Patterns
open Js.IR
open Js.IR.Types

module HL = Js.IR.HighLang
module QLang = Js.QuoteLang.Compile

/// One compiled builtin: its name, the identifier of its function in the batch (which states
/// the kind of its result), its parameters, the HighLang body, and whether calls to it may
/// reach a safepoint (false only for definitions that neither allocate nor collect).
type Definition = {
    Name: string
    FunctionId: Ident.Ident
    Parameters: Ident.Ident list
    Body: HL.Expr
    MaySafepoint: bool
}

/// The definitions of one pack, in order. A later definition of the same name replaces an
/// earlier one (also across packs: the last installed wins).
type Batch() =
    let defs = ResizeArray<Definition>()
    member _.Definitions = defs :> seq<Definition>
    member _.Add(d: Definition) = defs.Add d

/// A named set of builtin definitions. `Define` is called once per compilation.
type Pack = {
    Name: string
    Define: Batch -> unit
}

let private extractParams (expr: Expr) : Ident.Ident list * Expr =
    let rec go acc e =
        match e with
        | Lambda(v, body) -> go (QLang.parameterIdent v :: acc) body
        | _ -> (List.rev acc, e)
    go [] expr

let private extractGroupDefs (expr: Expr) : (string * Expr) list =
    let rec go acc e =
        match e with
        | Let(v, (Lambda(_, _) as lambdaExpr), body) -> go ((v.Name, lambdaExpr) :: acc) body
        | _ -> List.rev acc
    go [] expr

let private markersRegistered = lazy (
    // The [<QuoteBuiltin>] markers of the compiler assembly (heap_slots_alloc, ...): a call of
    // one in a quotation is a builtin call, not an F# function to inline.
    QLang.registerBuiltinAssembly typeof<Js.QuoteLang.QuoteLang.QuoteBuiltinAttribute>.Assembly)

let private defineWith (mode: QLang.BuiltinMode option) (maySafepoint: bool) (batch: Batch) (name: string) (quotation: Expr) =
    markersRegistered.Force()
    let parameters, body = extractParams quotation
    let hlBody =
        match mode with
        | Some m -> QLang.compileBuiltinQuotationOnCompilerStack m name body
        | None -> QLang.compileTypedQuotationOnCompilerStack name body
    batch.Add
        { Name = name
          FunctionId = QLang.builtinNameIdent name body.Type
          Parameters = parameters
          Body = hlBody
          MaySafepoint = maySafepoint }

let private defineGroupWith (compileMode: QLang.BuiltinMode option) (maySafepoint: bool) (batch: Batch) (quotation: Expr) =
    markersRegistered.Force()
    let defs = extractGroupDefs quotation
    if List.isEmpty defs then
        failwithf "NativeBuiltins: expected let-bound functions in a builtin group, got: %A" quotation
    let localFuncNames = defs |> List.map fst |> Set.ofList
    let funcFreeVars = defs |> List.map (fun (name, _) -> name, []) |> Map.ofList
    for (name, lambdaExpr) in defs do
        let parameters, body = extractParams lambdaExpr
        let paramEnv : QLang.TypeEnv =
            { Types = parameters |> List.map (fun p -> Ident.name p, QLang.TInt64) |> Map.ofList
              VarIds = Map.empty
              NameIds = parameters |> List.map (fun p -> Ident.name p, p) |> Map.ofList
              Functions = Set.empty }
        let ctx : QLang.CompileCtx =
            { TypeEnv = paramEnv
              LocalFuncs = localFuncNames
              FuncFreeVars = funcFreeVars }
        let stmt, _ =
            match compileMode with
            | Some m -> QLang.compileStmtWithCtxOnCompilerStackWithMode m name ctx body
            | None -> QLang.compileStmtWithCtxOnCompilerStack name ctx body
        batch.Add
            { Name = name
              FunctionId = QLang.builtinNameIdent name body.Type
              Parameters = parameters
              Body = stmt
              MaySafepoint = maySafepoint }

/// Define one builtin from a quotation `fun a b -> ...` (raw-memory QuoteLang). Calls of it may
/// collect.
let define (batch: Batch) (name: string) (quotation: Expr<'T>) =
    defineWith None true batch name quotation.Raw

/// `define` for a builtin over raw memory that never allocates or collects: a call has no
/// safepoint.
let defineNoGc (batch: Batch) (name: string) (quotation: Expr<'T>) =
    defineWith None false batch name quotation.Raw

/// `defineNoGc` compiled in QuoteLang's low-level mode (typed pointers, the Str/Arr accessors; no
/// raw loads and stores), as js/Runtime/BuiltinRegistry's defineLowLevel.
let defineLowLevel (batch: Batch) (name: string) (quotation: Expr<'T>) =
    defineWith (Some QLang.LowLevelNoGc) false batch name quotation.Raw

/// Define a group of sibling functions `let f .. = ..  let g .. = ..  f` compiled as one unit;
/// each may call the others by name. Every one becomes a builtin.
let defineGroup (batch: Batch) (quotation: Expr) =
    defineGroupWith None true batch quotation

/// `defineGroup` for functions that never allocate or collect.
let defineGroupNoGc (batch: Batch) (quotation: Expr) =
    defineGroupWith None false batch quotation

let private installed = ResizeArray<Pack>()
let private installLock = obj ()
let mutable private definedNamesCache : (string list * Set<string>) option = None

/// Add a pack to the process-wide list `compileJit` / `compileAot` compile by default. A pack of
/// the same name is installed once.
let install (pack: Pack) =
    lock installLock (fun () ->
        if not (installed |> Seq.exists (fun p -> p.Name = pack.Name)) then
            installed.Add pack)

/// The installed packs, in installation order.
let installedPacks () : Pack list =
    lock installLock (fun () -> List.ofSeq installed)

/// Rewrite calls of builtins defined in the batch into direct calls of their batch functions
/// (name resolution inside the batch, as js/Runtime/BuiltinRegistry does for its own).
let rec private rewriteBatchReferences (names: Set<string>) (expr: HL.Expr) : HL.Expr =
    match expr with
    | HL.SemanticBuiltin(builtin, args) when Set.contains builtin.Name names ->
        HL.RuntimeCall(HL.Var(Ident.gen builtin.Name), List.map (rewriteBatchReferences names) args)
    | _ -> HL.mapImmediate (rewriteBatchReferences names) expr

/// The definitions of `packs`, deduplicated by name (the last wins), in first-definition order.
let definitionsOf (packs: Pack list) : Definition list =
    let all = ResizeArray<Definition>()
    for pack in packs do
        let batch = Batch()
        pack.Define batch
        all.AddRange batch.Definitions
    let lastIndex = Collections.Generic.Dictionary<string, int>(StringComparer.Ordinal)
    for i = 0 to all.Count - 1 do
        lastIndex.[all.[i].Name] <- i
    [ for i = 0 to all.Count - 1 do
          if lastIndex.[all.[i].Name] = i then yield all.[i] ]

/// The batch of `defs` lowered to a LowIR program: one function per builtin (its label is
/// `labelOf name`) and a `<main>` that returns 0.
let lowerDefinitions (defs: Definition list) : LowIR.Program =
    let names = defs |> List.map (fun d -> d.Name) |> Set.ofList
    let bindings =
        defs
        |> List.map (fun d -> d.FunctionId, HL.Params.plain d.Parameters, None, rewriteBatchReferences names d.Body)
    let m : HL.Module = { Main = HL.LetRec(bindings, HL.Return [ HL.Const 0L ]) }
    // With its own lowering tables: the batch is often lowered between the lowering of a program
    // and the patching of that program's function-table slots (NativeFuncTable.patchFromLabels
    // reads the tables of the most recent lowering).
    LowerToLowIR.isolatedProgramTables (fun () ->
        // Runtime builtin packs expose every definition as an external entry point;
        // never run closed-world whole-program dead-function stripping on them.
        let savedWp = Js.IR.CpsOptimize.wholeProgramActive
        Js.IR.CpsOptimize.wholeProgramActive <- false
        try
            let cps = Pipeline.compile m
            LowerToLowIR.lowerProgram (Linearity.linearizeProgram cps) false false
        finally
            Js.IR.CpsOptimize.wholeProgramActive <- savedWp)

/// The code label of builtin `name` in a lowered batch.
let labelOf (name: string) = Ident.toLabel (Ident.gen name)

/// The call effect of each definition, for a BuiltinRegistry.
let private effectOf (d: Definition) =
    if d.MaySafepoint then BuiltinCallEffect.MaySafepoint else BuiltinCallEffect.NoSafepoint

/// Compile `packs` into `jit` and return a registry of their entry points layered over `baseRegistry`
/// (whose builtins the batch may call). Code is generated with the GC trampoline and heap-exhausted
/// handler currently configured in LowCodeGen, so call this inside the same setup as the program
/// that will call the builtins (e.g. SemispaceRuntime.compileAndRunNativeWith).
let compileJitPacks (packs: Pack list) (backend: Js.Asm.BackendInterface.IBackend) (jit: Js.Asm.Jit.JitCompiler) (baseRegistry: BuiltinRegistry) : BuiltinRegistry =
    let defs = definitionsOf packs
    if List.isEmpty defs then baseRegistry
    else
        let low = lowerDefinitions defs
        let code, sites, labels = LowCodeGen.compileProgramToBytesWithSites backend baseRegistry low false
        let codeBase = int64 (jit.WriteCodeWithSites(code, sites))
        let infos =
            defs
            |> List.map (fun d ->
                match Map.tryFind (labelOf d.Name) labels with
                | Some off -> d.Name, ({ Address = codeBase + int64 off; Effect = effectOf d } : BuiltinInfo)
                | None -> failwithf "NativeBuiltins: label of builtin %s missing" d.Name)
            |> Map.ofList
        { TryGetAddress = fun name ->
            match Map.tryFind name infos with
            | Some info -> Some info.Address
            | None -> baseRegistry.TryGetAddress name
          TryGetEffect = fun name ->
            match Map.tryFind name infos with
            | Some info -> Some info.Effect
            | None -> baseRegistry.TryGetEffect name }

/// `compileJitPacks` of the installed packs.
let compileJit (backend: Js.Asm.BackendInterface.IBackend) (jit: Js.Asm.Jit.JitCompiler) (baseRegistry: BuiltinRegistry) : BuiltinRegistry =
    compileJitPacks (installedPacks ()) backend jit baseRegistry

/// The effects of the builtins of `packs` (no addresses): for compiling a program against an AOT
/// runtime module, so calls of NoGc builtins get no safepoint.
let effectsOf (packs: Pack list) : Map<string, BuiltinCallEffect> =
    definitionsOf packs |> List.map (fun d -> d.Name, effectOf d) |> Map.ofList

/// Compile `packs` into a relocatable AOT module. Each builtin is exported under its own name
/// (an alias of its batch label), so a program compiled with `compileProgramToAotModule` (whose
/// builtin calls are external symbols named by the builtin) links against it. The batch's
/// `<main>` is renamed `<main>$<moduleName>` and not exported.
/// `roots`: when given, only those builtins (and what they call) are compiled and exported, e.g.
/// the builtin symbols a program module leaves undefined; a root no pack defines is an error.
let compileAotPacksWithRoots (packs: Pack list) (roots: Set<string> option) (moduleName: string) (options: LowCodeGen.AotCompileOptions) : Js.Asm.AotObject.AotModule =
    let defs = definitionsOf packs
    let exportedDefs =
        match roots with
        | None -> defs
        | Some roots ->
            let defined = defs |> List.map (fun d -> d.Name) |> Set.ofList
            let unknown = Set.difference roots defined
            if not unknown.IsEmpty then
                failwithf "NativeBuiltins: no installed pack defines %s" (String.Join(", ", unknown))
            defs |> List.filter (fun d -> roots.Contains d.Name)
    let low = lowerDefinitions defs
    let labelSet = exportedDefs |> List.map (fun d -> labelOf d.Name) |> Set.ofList
    let options =
        { options with
            ExportedSymbols = Set.union options.ExportedSymbols labelSet
            DropUnreachableFunctions = options.DropUnreachableFunctions || roots.IsSome }
    let m = LowCodeGen.compileProgramToAotModule BuiltinRegistry.empty low false options
    let byLabel = exportedDefs |> List.map (fun d -> labelOf d.Name, d.Name) |> Map.ofList
    let symbols =
        [| for s in m.Symbols do
               if s.Name = "<main>" then
                   yield { s with Name = "<main>$" + moduleName; IsExported = false }
               else
                   yield s
                   match Map.tryFind s.Name byLabel with
                   | Some name when name <> s.Name -> yield { s with Name = name; IsExported = true }
                   | _ -> () |]
    { m with Symbols = symbols }

/// Compile `packs` into a relocatable AOT module exporting every builtin they define.
let compileAotPacks (packs: Pack list) (moduleName: string) (options: LowCodeGen.AotCompileOptions) : Js.Asm.AotObject.AotModule =
    compileAotPacksWithRoots packs None moduleName options

/// `compileAotPacks` of the installed packs.
let compileAot (moduleName: string) (options: LowCodeGen.AotCompileOptions) : Js.Asm.AotObject.AotModule =
    compileAotPacks (installedPacks ()) moduleName options

/// `compileAotPacksWithRoots` of the installed packs: only the builtins in `roots` and their callees.
let compileAotRoots (roots: Set<string>) (moduleName: string) (options: LowCodeGen.AotCompileOptions) : Js.Asm.AotObject.AotModule =
    compileAotPacksWithRoots (installedPacks ()) (Some roots) moduleName options

/// Whether an installed pack defines builtin `name` (e.g. to tell which undefined symbols of a
/// program module a runtime module resolves).
/// The names are computed once per set of installed packs (defining a pack compiles its quotations).
let isDefined (name: string) : bool =
    let packs = installedPacks ()
    let key = packs |> List.map (fun p -> p.Name)
    let names =
        lock installLock (fun () ->
            match definedNamesCache with
            | Some (k, names) when k = key -> names
            | _ ->
                let names = definitionsOf packs |> List.map (fun d -> d.Name) |> Set.ofList
                definedNamesCache <- Some (key, names)
                names)
    names.Contains name

/// The reason code the native allocators pass to the heap-exhausted handler for a block size no
/// block can have (negative, or past TypedPtr.Offsets.MaxBlockPayloadBytes); the JS runtime throws
/// the RangeError there instead. 1-4 are the collector's (js/Runtime/Builtins gc_heap_exhausted).
[<Literal>]
let InvalidBlockSizeReason = 5L

/// The checked allocators of the backend's storage primitives (docs/HEAP-LAYOUTS.md, layouts in
/// TypedPtr.Offsets): `heap_slots_alloc count` (a zero-filled slots block of traced 32-bit slots)
/// and `heap_bytes_alloc count width` (a zero-filled bytes block of 1/2/4/8-byte elements). The
/// bodies are js/Runtime/BuiltinRegistry's, except that an impossible size calls the
/// heap-exhausted handler (InvalidBlockSizeReason, aux = count) instead of throwing the JS
/// RangeError.
let heapPack : Pack =
    { Name = "heap"
      Define = fun batch ->
        let slotsBlockHeader = int32 Js.QuoteLang.TypedPtr.Offsets.SlotsBlockHeader
        let blockLengthOff = Js.QuoteLang.TypedPtr.Offsets.BlockLength
        let blockDataOff = Js.QuoteLang.TypedPtr.Offsets.BlockData
        let maxBlockPayload = Js.QuoteLang.TypedPtr.Offsets.MaxBlockPayloadBytes
        let bytesBlockTag = Js.QuoteLang.TypedPtr.Offsets.BytesBlockTag
        let invalidSize = InvalidBlockSizeReason
        define batch "heap_slots_alloc" <@ fun (count: int64) ->
            if count < 0L || count > maxBlockPayload / 4L then
                Js.QuoteLang.QuoteLang.heapExhausted invalidSize count |> ignore
                0
            else
                let a = Js.QuoteLang.QuoteLang.allocBytes ((blockDataOff + count * 4L + 7L) &&& ~~~7L)
                Js.QuoteLang.QuoteLang.store32i a slotsBlockHeader |> ignore
                Js.QuoteLang.QuoteLang.store32i (a + blockLengthOff) (int32 count) |> ignore
                int32 (Js.QuoteLang.QuoteLang.heapRef a)
        @>
        define batch "heap_bytes_alloc" <@ fun (count: int64) (width: int64) ->
            if (width <> 1L && width <> 2L && width <> 4L && width <> 8L)
               || count < 0L || count > maxBlockPayload / width then
                Js.QuoteLang.QuoteLang.heapExhausted invalidSize count |> ignore
                0
            else
                let a = Js.QuoteLang.QuoteLang.allocBytes ((blockDataOff + count * width + 7L) &&& ~~~7L)
                Js.QuoteLang.QuoteLang.store32i a (int32 (bytesBlockTag ||| (width <<< 8))) |> ignore
                Js.QuoteLang.QuoteLang.store32i (a + blockLengthOff) (int32 count) |> ignore
                int32 (Js.QuoteLang.QuoteLang.heapRef a)
        @> }
