module Js.CompilerWorker.Entry

open System
open System.Collections.Generic
open System.Text
open Js.CompilerWorker.RjsAbi
open Js.Compile

// Pure extracted ES module graph lowering from js/Compile/Compile.fs:4427-4559
// (NativeAOT-clean: zero sprintf/failwithf reflection).
let private buildDirectBaselineModuleProgram (cacheEntry: bool) (modules: Js.Compile.ModuleLoader.ResolvedModule list) : Js.Lang.Ast.Program =
    let openModule = Js.Lang.Ast.EIntrinsic Js.Lang.Ast.EvaluateModule
    let modVar (idx: int) = "%module_" + string idx
    let defaultVar = "%module_default"
    let moduleIndex = modules |> List.mapi (fun i m -> m.Path, i) |> Map.ofList
    let exported = Array.create modules.Length Map.empty<string, Js.Lang.Ast.Expr>
    let depRef path = Js.Lang.Ast.EVar(modVar moduleIndex.[path])
    let importExprUnchecked path name = Js.Lang.Ast.EProperty(depRef path, name)
    let importName path name =
        if not (Map.containsKey name exported.[moduleIndex.[path]]) then
            failwith ("Module '" + path + "' does not provide an export named '" + name + "'")
        importExprUnchecked path name
    let entryIndex = modules.Length - 1
    let namedImportsPerMod =
        modules
        |> List.map (fun m ->
            m.Imports |> List.collect (fun (path, clause) ->
                let depIdx = moduleIndex.[path]
                match clause with
                | Js.Lang.Ast.ImportNamed specs -> specs |> List.map (fun (name, local) -> local, depIdx, path, Some name, importExprUnchecked path name)
                | Js.Lang.Ast.ImportDefault local -> [local, depIdx, path, Some "default", importExprUnchecked path "default"]
                | Js.Lang.Ast.ImportNamespace local -> [local, depIdx, path, None, depRef path]
                | Js.Lang.Ast.ImportSideEffect -> []))
        |> Array.ofList
    let ownPropsPerMod =
        modules
        |> List.mapi (fun idx m ->
            let importValues =
                namedImportsPerMod.[idx]
                |> List.map (fun (local, _, _, _, expr) -> local, expr)
                |> Map.ofList
            let mutable props =
                m.Exports |> Map.map (fun name binding ->
                    if name = "default" && binding = "default" then Js.Lang.Ast.EVar defaultVar
                    else
                        match importValues.TryFind binding with
                        | Some expr -> expr
                        | None -> Js.Lang.Ast.EVar binding)
            for path, names in m.ReExportFrom do
                for local, name in names do
                    props <- Map.add name (importExprUnchecked path local) props
            props)
        |> Array.ofList
    for idx = 0 to modules.Length - 1 do
        exported.[idx] <- ownPropsPerMod.[idx]
    let ambiguousPerMod = Array.init modules.Length (fun _ -> HashSet<string>())
    let mutable changed = true
    while changed do
        changed <- false
        for idx = 0 to modules.Length - 1 do
            let explicit = ownPropsPerMod.[idx]
            let mutable props = exported.[idx]
            let ambiguous = ambiguousPerMod.[idx]
            for path in modules.[idx].ReExportStar do
                for KeyValue(name, _) in exported.[moduleIndex.[path]] do
                    if name <> "default" && not (Map.containsKey name explicit) && not (ambiguous.Contains name) then
                        let value = importExprUnchecked path name
                        match Map.tryFind name props with
                        | None ->
                            props <- Map.add name value props
                            changed <- true
                        | Some previous when previous = value -> ()
                        | Some _ ->
                            props <- Map.remove name props
                            ambiguous.Add name |> ignore
                            changed <- true
            exported.[idx] <- props
    for idx = 0 to modules.Length - 1 do
        for (_, depIdx, path, optName, _) in namedImportsPerMod.[idx] do
            match optName with
            | Some name when not (Map.containsKey name exported.[depIdx]) ->
                failwith ("Module '" + path + "' does not provide an export named '" + name + "'")
            | _ -> ()
        for path, names in modules.[idx].ReExportFrom do
            for local, _ in names do
                ignore (importName path local)
    let moduleVarDecls =
        [ for idx = 0 to modules.Length - 1 do
            yield Js.Lang.Ast.SVar(modVar idx, None) ]
    let definitions =
        modules |> List.mapi (fun idx m ->
            let props = exported.[idx]
            let nsVar = "%module_ns"
            let getters =
                props |> Map.toList |> List.map (fun (name, value) ->
                    Js.Lang.Ast.PropGetter name, Js.Lang.Ast.EFunction(None, [], [Js.Lang.Ast.SReturn(Some value)]))
            let namespaceObject = Js.Lang.Ast.EObject((Js.Lang.Ast.PropProto, Js.Lang.Ast.ENull) :: getters)
            let rawBody =
                m.Ast |> List.choose (function
                    | Js.Lang.Ast.SImport _ -> None
                    | Js.Lang.Ast.SExport(Js.Lang.Ast.ExportDecl decl) -> Some decl
                    | Js.Lang.Ast.SExport _ -> None
                    | Js.Lang.Ast.SExportDefault expr -> Some(Js.Lang.Ast.SSyntheticDecl(defaultVar, expr))
                    | stmt -> Some stmt)
            let importTargets =
                namedImportsPerMod.[idx]
                |> List.map (fun (local, depIdx, _, optName, _) ->
                    if depIdx = idx && optName.IsNone then local, (nsVar, None)
                    else local, (modVar depIdx, optName))
                |> Map.ofList
            let body = Js.Lang.Ast.rewriteModuleImports Js.Lang.Parser.parseDeferredBody importTargets rawBody
            let nsInit = [
                Js.Lang.Ast.SConst(nsVar, namespaceObject)
                Js.Lang.Ast.SExpr(Js.Lang.Ast.EAssign(Js.Lang.Ast.EVar(modVar idx), Js.Lang.Ast.EVar nsVar))
            ]
            let evaluateBody =
                Js.Lang.Ast.SUseStrict ::
                (nsInit @ body @ [Js.Lang.Ast.SReturn(Some(Js.Lang.Ast.EVar nsVar))])
            let evaluate =
                if m.HasTopLevelAwait then Js.Lang.Ast.EAsyncFunction(None, [], evaluateBody)
                else Js.Lang.Ast.EFunction(None, [], evaluateBody)
            let cacheKey =
                if idx = entryIndex && not cacheEntry then Js.Lang.Ast.EUndefined
                else Js.Lang.Ast.EString m.Path
            let evalModule = Js.Lang.Ast.ECall(openModule, [cacheKey; evaluate])
            let evalModule = if m.HasTopLevelAwait then Js.Lang.Ast.EAwait evalModule else evalModule
            let assignMod = Js.Lang.Ast.SExpr(Js.Lang.Ast.EAssign(Js.Lang.Ast.EVar(modVar idx), evalModule))
            let tail =
                if idx = entryIndex then [Js.Lang.Ast.SReturn(Some(Js.Lang.Ast.EVar(modVar idx)))]
                else []
            assignMod :: tail)
        |> List.concat
    let runGraph =
        if modules |> List.exists (fun m -> m.HasTopLevelAwait) then
            Js.Lang.Ast.EAsyncFunction(None, [], Js.Lang.Ast.SUseStrict :: (moduleVarDecls @ definitions))
        else Js.Lang.Ast.EFunction(None, [], Js.Lang.Ast.SUseStrict :: (moduleVarDecls @ definitions))
    [Js.Lang.Ast.SReturn(Some(Js.Lang.Ast.ECall(runGraph, [])))]

let private errorResponse (status: uint32) (msg: string) : byte[] =
    encodeResponse {
        Status = status
        ErrorMessage = msg
        UnsupportedCount = 0u
        WordCount = 0u
        EntryVa = 0UL
        EntryCodeOffset = 0u
        NewPermFreeCursor = 0u
        NewNextFuncIdx = 0u
        NewNextSourceId = 0u
        NewNextIcSlotIndex = 0u
        NewNextSymbolId = 0u
        NewNextShapeCounter = 0UL
        CodeInShm = false
        CodeByteLength = 0u
        CodeBytes = Array.empty
        RoDataBytes = Array.empty
        PermBytes = Array.empty
        Relocs = Array.empty
        FuncSlots = Array.empty
        NameSymbols = Array.empty
        IcSlots = Array.empty
        Shapes = Array.empty
        ShapeProps = Array.empty
        ImportSlots = Array.empty
        WordCache = Array.empty
        GlobalIcs = Array.empty
        LazyStubs = Array.empty
        CodeBlocks = Array.empty
        PosEntries = Array.empty
        ModuleExports = Array.empty
    }

let mutable private lastCodeVaEnd = 0UL

let private decodeModuleSource (req: RjsCompileRequest) (srcShmBase: nativeint) (srcShmBytes: int) (m: RjsModuleEntry) : string =
    if (req.Flags &&& ReqFlagSourceInShm) <> 0u && m.ShmSourceLength > 0u then
        let off64 = int64 m.ShmSourceOffset
        let len64 = int64 m.ShmSourceLength
        if srcShmBase = 0n then
            failwith "ReqFlagSourceInShm set but no source ShmCap mapped"
        if off64 < 0L || len64 < 0L || off64 > int64 srcShmBytes || len64 > int64 srcShmBytes - off64 then
            failwith ("Module SHM source slice out of bounds: off=" + string m.ShmSourceOffset + " len=" + string m.ShmSourceLength + " shmBytes=" + string srcShmBytes)
        let p = IntPtr.Add(srcShmBase, int off64)
        let span = ReadOnlySpan<byte>(p.ToPointer(), int len64)
        Encoding.UTF8.GetString(span)
    else
        Encoding.UTF8.GetString m.SourceUtf8

let private parseRequest (req: RjsCompileRequest) srcShmBase srcShmBytes =
    let decode m = decodeModuleSource req srcShmBase srcShmBytes m |> RjsSession.bindSource m
    let cacheEntry = (req.Flags &&& ReqFlagCacheEntry) <> 0u

    let ast : Js.Lang.Ast.Program =
        if req.Kind = KindEsModuleGraph then
            let byUrl = Dictionary<string, RjsModuleEntry>(StringComparer.Ordinal)
            for m in req.Modules do
                byUrl.[m.Url] <- m
            let edgeMap = Dictionary<string * string, string>()
            for e in req.Edges do
                let impMod = req.Modules.[int e.ImporterIdx]
                let tgt = req.Modules.[int e.TargetIdx].Url
                edgeMap.[(impMod.Url, e.Specifier)] <- tgt
                if not (String.IsNullOrEmpty impMod.BaseUrl) then
                    edgeMap.[(impMod.BaseUrl, e.Specifier)] <- tgt
            let entryMod = req.Modules.[int req.EntryModuleIndex]
            let entryUrl = entryMod.Url
            let entryBase = if String.IsNullOrEmpty entryMod.BaseUrl then entryUrl else entryMod.BaseUrl
            let entrySrc = decode entryMod
            let resolveSpec (fromPath: string) (spec: string) =
                match edgeMap.TryGetValue((fromPath, spec)) with
                | true, tgt -> tgt
                | false, _ ->
                    if byUrl.ContainsKey spec then spec
                    else failwith ("Unresolved module import '" + spec + "' from '" + fromPath + "'")
            let readSrc (path: string) =
                decode byUrl.[path]
            let resolved = Js.Compile.ModuleLoader.resolveModulesFromUrl resolveSpec entryUrl entryBase entrySrc readSrc
            for i = 0 to resolved.Length - 1 do
                let m = resolved.[i]
                for KeyValue(extName, localName) in m.Exports do
                    RjsSession.moduleExportsOut.Add {
                        ModuleIdx = uint32 i
                        ExtName = extName
                        LocalName = localName
                    }
            buildDirectBaselineModuleProgram cacheEntry resolved
        else
            if req.Modules.Length = 0 then
                failwith "No script source provided in RjsCompileRequest"
            let m = req.Modules.[0]
            Js.Lang.Parser.parsePage (req.Flags &&& ReqFlagDeferFunctionBodies <> 0u) (decode m)
    ast

let private tiering flags : BaselineV4.TieringOptions option =
    if flags &&& ReqFlagTierProbes = 0u then None
    else
        let calls, loops = BaselineV4.pageTierThresholds ()
        if calls = 0 && loops = 0 then None
        else
            Some {
                CallThreshold = calls; BackedgeThreshold = loops
                Trace = Environment.GetEnvironmentVariable "JS_TIER_TRACE" = "1"
                PrepareFunction = fun heap fn globals locals parents witness valid ->
                    PageTier.prepareWorker (RjsJitCompiler()) heap fn.Parameters.Length witness valid (fun () ->
                        JsIRToHL.tryCompileTierFunctionWithEnvs globals locals parents fn)
                PrepareLoop = fun (heap, fn, loop, names, globals, locals, parents, witness, valid) ->
                    let arity = names.Length + (if locals.IsEmpty then 0 else 1)
                    PageTier.prepareWorker (RjsJitCompiler()) heap arity witness valid (fun () ->
                        JsIRToHL.tryCompileTierLoopWithEnvs globals locals parents fn loop names)
            }

let mutable private sessionShapeReg = Js.Object.Shape.ShapeRegistry()

let private compileRequestCore (req: RjsCompileRequest) (srcShmBase: nativeint) (srcShmBytes: int) (codeInShm: bool) : RjsCompileResponse =
    // Tier requests can be speculative. A concurrent baseline request may
    // overtake one; never rewind the session or cache speculative addresses.
    let speculative = req.Kind = KindTierSite
    if not speculative && ((req.Flags &&& ReqFlagResetCaches) <> 0u || lastCodeVaEnd = 0UL || req.CodeVaCursor < lastCodeVaEnd) then
        BaselineV4.resetProcessLocalCachesForTesting ()
        PageTier.resetWorkerRoutines ()
        JsIRToHL.Feedback.reset (req.Flags &&& ReqFlagCallFeedback <> 0u)
        sessionShapeReg <- Js.Object.Shape.ShapeRegistry()
    RjsSession.beginRequest req
    let jit = RjsJitCompiler()

    let startShapeCounter = int64 req.NextShapeCounter
    let shapeReg = sessionShapeReg
    if shapeReg.NextCounter > startShapeCounter then
        shapeReg.ResetCounter(startShapeCounter)
    shapeReg.SyncCounter(startShapeCounter)
    Js.Object.Shape.registry <- shapeReg
    let mutable succeeded = false
    try
      let entryVa, unsupported, words =
        match req.Kind with
        | KindLazyFunctionBody ->
            uint64 (BaselineV4.compileWorkerLazyBody jit shapeReg (int req.EntryModuleIndex)), 0u, 0u
        | KindTierSite ->
            match BaselineV4.prepareWorkerTier (int req.EntryModuleIndex) with
            | Ok publish -> uint64 (publish ()), 0u, 0u
            | Error reason -> failwith reason
        | KindClassicScript | KindPageScript | KindEsModuleGraph ->
            let opts = {
                BaselineV4.defaultCompileOptions with
                    ShapeRegistry = Some shapeReg
                    DeferFunctionBodies = req.Flags &&& ReqFlagDeferFunctionBodies <> 0u
                    Tiering = tiering req.Flags
            }
            let ir = JsAstToJsIR.compileProgram (parseRequest req srcShmBase srcShmBytes)
            let result = BaselineV4.compileProgramWithOptions jit opts ir
            let addr = jit.WriteCodeWithSites(result.Code, result.Sites)
            Js.Runtime.FuncTable.registerCodePositions (int64 addr) result.Code.Length "" (ResizeArray result.Positions)
            uint64 addr, uint32 result.UnsupportedCount, uint32 result.WordCount
        | kind -> failwithf "unknown compiler request kind %d" kind
      let entryOff =
        if entryVa >= RjsSession.codeVaCursor then uint32 (entryVa - RjsSession.codeVaCursor)
        else 0u
      for sh in shapeReg.ShapesFromCounter(startShapeCounter) do
        let firstPropIdx = uint32 RjsSession.shapePropsOut.Count
        for KeyValue(propName, slotIdx) in sh.PropertyMap do
            let struct (symId, strBits, propHash) = RjsSession.internNameInfo propName
            RjsSession.shapePropsOut.Add {
                NameHash = propHash
                SlotIndex = int32 slotIdx
                NameStrBits = uint32 strBits
                NameSymbol = symId
            }
        RjsSession.shapesOut.Add {
            ShapeId = sh.Id
            TableIndex = uint32 (sh.Id >>> 8)
            Flags = (if sh.HasProto then 1u else 0u) ||| (if sh.IsProxy then 2u else 0u)
            SlotCount = uint32 sh.SlotCount
            PropCount = uint32 sh.PropertyMap.Count
            FirstPropIdx = firstPropIdx
            OverflowStart = 0u
        }
      let funcPatches = RjsSession.buildFuncSlotPatches ()
      let totalCodeLen = RjsSession.codeLen
      if not speculative && Environment.GetEnvironmentVariable "JS_TIER_TRACE" = "1" then
        Console.Error.WriteLine($"[base-code] {totalCodeLen} {RjsSession.lazyStubsOut.Count}")
      if not speculative then lastCodeVaEnd <- req.CodeVaCursor + uint64 totalCodeLen
      let useShmCode = codeInShm && totalCodeLen > 0
      succeeded <- true
      {
        Status = StatusOk
        ErrorMessage = ""
        UnsupportedCount = unsupported
        WordCount = words
        EntryVa = entryVa
        EntryCodeOffset = entryOff
        NewPermFreeCursor = RjsSession.permFreeCursor + uint32 RjsSession.permBuf.Count
        NewNextFuncIdx = uint32 RjsSession.nextFuncIdx
        NewNextSourceId = uint32 RjsSession.nextSourceId
        NewNextIcSlotIndex = uint32 RjsSession.nextIcSlotIndex
        NewNextSymbolId = uint32 RjsSession.nextSymbolId
        NewNextShapeCounter = uint64 shapeReg.NextCounter
        CodeInShm = useShmCode
        CodeByteLength = uint32 totalCodeLen
        CodeBytes = if useShmCode then Array.empty else RjsSession.codeToArray ()
        RoDataBytes = RjsSession.roDataBuf.ToArray()
        PermBytes = RjsSession.permBuf.ToArray()
        Relocs = RjsSession.relocs.ToArray()
        FuncSlots = funcPatches
        NameSymbols = RjsSession.nameSymbolsOut.ToArray()
        IcSlots = RjsSession.icSlots.ToArray()
        Shapes = RjsSession.shapesOut.ToArray()
        ShapeProps = RjsSession.shapePropsOut.ToArray()
        ImportSlots = RjsSession.newImportSlots.ToArray()
        WordCache = RjsSession.wordCacheOut.ToArray()
        GlobalIcs = Array.empty
        LazyStubs = RjsSession.lazyStubsOut.ToArray()
        CodeBlocks = RjsSession.codeBlocksOut.ToArray()
        PosEntries = RjsSession.posEntriesOut.ToArray()
        ModuleExports = RjsSession.moduleExportsOut.ToArray()
      }
    finally
      if speculative || not succeeded then
        shapeReg.ResetCounter(startShapeCounter)

let compileRequest (req: RjsCompileRequest) : RjsCompileResponse =
    compileRequestCore req 0n 0 false

let compileRequestWithShmSource (req: RjsCompileRequest) (srcShmBase: nativeint) (srcShmBytes: int) : RjsCompileResponse =
    compileRequestCore req srcShmBase srcShmBytes false

let private accept (req:RjsCompileRequest) bytes =
    if req.Kind = KindTierSite then
        JsIRToHL.Feedback.snapshot.Clear()
        if JsIRToHL.Feedback.enabled then
            readFeedback bytes (fun k v -> JsIRToHL.Feedback.snapshot.[k] <- v)
        if Environment.GetEnvironmentVariable "JS_TIER_TRACE" = "1" then
            Console.Error.WriteLine($"[feedback] site={req.EntryModuleIndex} count={JsIRToHL.Feedback.snapshot.Count}")

let compileRequestBytesToShmCode
    (reqBytes: byte[])
    (srcShmBase: nativeint)
    (srcShmBytes: int)
    (writeCodeShm: byte[] -> int -> Result<int64, string>)
    : byte[] * int64 =
    match decodeRequest reqBytes with
    | Error e -> (errorResponse StatusBadRequest e, 0L)
    | Ok req ->
        try
            accept req reqBytes
            let resp = compileRequestCore req srcShmBase srcShmBytes true
            if resp.CodeInShm && resp.CodeByteLength > 0u then
                match writeCodeShm RjsSession.codeArr RjsSession.codeLen with
                | Ok shmHandle ->
                    (encodeResponse resp, shmHandle)
                | Error shmErr ->
                    // Fallback to inline bytes if SHM allocation failed.
                    let inlineResp = { resp with CodeInShm = false; CodeBytes = RjsSession.codeToArray () }
                    ignore shmErr
                    (encodeResponse inlineResp, 0L)
            else
                (encodeResponse resp, 0L)
        with ex ->
            (errorResponse StatusInternalError (ex.ToString()), 0L)

[<Literal>]
let RjszEnvelopeMagic = 0x5A534A52u // "RJSZ"

let private encodeRjszEnvelope (codeLen: int) (metaOff: int) (metaLen: int) : byte[] =
    let b = Array.zeroCreate<byte> 16
    let wrU32 off (v: uint32) =
        b.[off] <- byte (v &&& 0xFFu)
        b.[off + 1] <- byte ((v >>> 8) &&& 0xFFu)
        b.[off + 2] <- byte ((v >>> 16) &&& 0xFFu)
        b.[off + 3] <- byte ((v >>> 24) &&& 0xFFu)
    wrU32 0 RjszEnvelopeMagic
    wrU32 4 (uint32 codeLen)
    wrU32 8 (uint32 metaOff)
    wrU32 12 (uint32 metaLen)
    b

let compileRequestBytesToShmEnvelope
    (reqBytes: byte[])
    (srcShmBase: nativeint)
    (srcShmBytes: int)
    (writeCodeAndMetaShm: byte[] -> int -> byte[] -> Result<int64 * int, string>)
    : byte[] * int64 =
    match decodeRequest reqBytes with
    | Error e -> (errorResponse StatusBadRequest e, 0L)
    | Ok req ->
        try
            accept req reqBytes
            let resp = compileRequestCore req srcShmBase srcShmBytes true
            let metaBytes = encodeResponse resp
            let codeLen = if resp.CodeInShm && resp.CodeByteLength > 0u then RjsSession.codeLen else 0
            if codeLen > 0 || metaBytes.Length > 65536 then
                match writeCodeAndMetaShm RjsSession.codeArr codeLen metaBytes with
                | Ok (shmHandle, metaOff) ->
                    (encodeRjszEnvelope codeLen metaOff metaBytes.Length, shmHandle)
                | Error shmErr ->
                    (errorResponse StatusInternalError ("SHM pack failed: " + shmErr), 0L)
            else
                (metaBytes, 0L)
        with ex ->
            (errorResponse StatusInternalError (ex.ToString()), 0L)

let compileRequestBytes (reqBytes: byte[]) : byte[] =
    match decodeRequest reqBytes with
    | Error e -> errorResponse StatusBadRequest e
    | Ok req ->
        try
            accept req reqBytes
            encodeResponse (compileRequest req)
        with ex ->
            errorResponse StatusInternalError (ex.ToString())
