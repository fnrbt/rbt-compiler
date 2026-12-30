// ============================================================================
// Pure in-memory host shims for Js.CompilerWorker (RJS_COMPILER_WORKER).
//
// Zero mmap, zero PROT_EXEC, zero Marshal.AllocHGlobal, zero GCHandle,
// zero delegate function pointers, zero Builtins.fs / Compile.fs / Snapshot.fs.
// Every table/address comes from the active RjsCompileRequest and every emitted
// byte/patch is collected for RjsCompileResponse.
// ============================================================================

namespace Js.Runtime

module Builtins =
    let mutable computedKeyWriteFlagAddr = 0L
    let mutable typedArrayFastCacheBase = 0L
    let mutable typedArrayCacheEpochAddr = 0L

namespace Js.CompilerWorker

open System
open System.Collections.Generic
open System.Text
open Js.CompilerWorker.RjsAbi

module RjsSession =
    do
        Js.Asm.Target.useExternalRuntime ()
        Js.IR.Backend.install Js.JavaScriptBackend.Pack.pack

    type CodeBlockRec = {
        StartVa: uint64
        Length: uint32
        Name: string
        FirstPosIdx: uint32
    }

    type PosEntryRec = {
        CodeOffset: uint32
        SourceId: uint32
        Line: uint32
        Column: uint32
    }

    let mutable private activeReq : RjsCompileRequest option = None

    let mutable codeArr = Array.zeroCreate<byte> 4096
    let mutable codeLen = 0
    let relocs = ResizeArray<RjsReloc>()
    let private veneers = Dictionary<int64, int64>()
    let roDataBuf = ResizeArray<byte>()
    let permBuf = ResizeArray<byte>()

    let funcSlots = ResizeArray<RjsFuncSlotPatch>()
    let private funcAddrByIdx = Dictionary<int, int64>()
    let private funcMetaByIdx = Dictionary<int, int32 * int32 * int32 * int32>()
    // The module parser visits dependencies in graph order, not wire order.
    // Associate each decoded source object with its already reserved guest ID.
    let private sourceIds = Dictionary<string,int>(HashIdentity.Reference)
    let private sources = Dictionary<int,string>()
    let private sourceAddresses = Dictionary<int,uint64 * uint32>()
    let mutable nextFuncIdx = 0
    let mutable nextSourceId = 0

    let nameSymbolsOut = ResizeArray<RjsNameSymbolOut>()
    let private unconfirmedNames = ResizeArray<string>()
    let private nameSymByText = Dictionary<string, struct (int32 * int32 * int64)>(StringComparer.Ordinal)
    let private internedNames = Dictionary<int64, string>()
    let private numberLiterals = Dictionary<int64, int64>()
    let mutable nextSymbolId = 1

    let icSlots = ResizeArray<RjsIcSlotPatch>()
    let private icSlotByAddr = Dictionary<int64, int>()
    let mutable nextIcSlotIndex = 0

    let shapesOut = ResizeArray<RjsShapeHeaderPatch>()
    let shapePropsOut = ResizeArray<RjsShapePropPatch>()

    let private importSlotByKey = Dictionary<string, uint32>(StringComparer.Ordinal)
    let newImportSlots = ResizeArray<RjsImportSlotEntry>()
    let mutable nextImportSlotIdx = 0u

    let private builtinByName = Dictionary<string, RjsBuiltinEntry>(StringComparer.Ordinal)
    let wordCacheOut = ResizeArray<RjsWordCacheEntry>()
    let installedWords () = activeReq.Value.WordCache
    let private globalIcOut = ResizeArray<RjsGlobalIcEntry>()
    let lazyStubsOut = ResizeArray<RjsLazyStubMeta>()
    let codeBlocksOut = ResizeArray<RjsCodeBlockPos>()
    let posEntriesOut = ResizeArray<RjsPosEntry>()
    let moduleExportsOut = ResizeArray<RjsModuleExport>()

    let private roDataCache = Dictionary<int64, ResizeArray<int32 list * int64>>()

    let mutable codeVaCursor = 0x460004000000UL
    let mutable dataVaCursor = 0x560008000000UL
    let mutable heapBaseVa = 0x500000000620UL
    let mutable permBaseVa = 0x500040000000UL
    let mutable permFreeCursor = 0u
    let mutable funcTableBaseVa = 0x520000000000UL
    let mutable funcMetaBaseVa = 0x528000000000UL
    let mutable activationCountVa = 0x500100014000UL
    let mutable icDataBaseVa = 0x560070000000UL
    let mutable shapeTableBaseVa = 0x560080000000UL
    let mutable importTableBaseVa = 0x530000400000UL
    let mutable globalLexicalEpochVa = 0x560090000000UL
    let mutable icSlowGetVa = 0UL
    let mutable typeErrorThrowVa = 0UL
    let mutable gcTrampolineVa = 0UL
    let mutable typeErrorDiagBaseVa = 0x500100000000UL
    let mutable initialShapeCounter = 0UL

    let hashText (text: string) : int64 =
        let mutable h = 0xcbf29ce484222325UL
        for c in text do
            h <- h ^^^ uint64 c
            h <- h * 0x100000001b3UL
        int64 h

    let private align8List (buf: ResizeArray<byte>) =
        while (buf.Count &&& 7) <> 0 do
            buf.Add 0uy

    let private align16List (buf: ResizeArray<byte>) =
        while (buf.Count &&& 15) <> 0 do
            buf.Add 0xCCuy

    let private addU16 (buf: ResizeArray<byte>) (v: uint16) =
        buf.Add(byte (v &&& 0xFFus))
        buf.Add(byte (v >>> 8))

    let private addI32 (buf: ResizeArray<byte>) (v: int32) =
        let u = uint32 v
        buf.Add(byte (u &&& 0xFFu))
        buf.Add(byte ((u >>> 8) &&& 0xFFu))
        buf.Add(byte ((u >>> 16) &&& 0xFFu))
        buf.Add(byte ((u >>> 24) &&& 0xFFu))

    let private ensureCodeCap (needed: int) =
        if needed > codeArr.Length then
            let mutable cap = max 4096 codeArr.Length
            while cap < needed do cap <- cap * 2
            let next = Array.zeroCreate<byte> cap
            if codeLen > 0 then
                Array.Copy(codeArr, 0, next, 0, codeLen)
            codeArr <- next

    let private align16Code () =
        let aligned = (codeLen + 15) &&& (~~~15)
        if aligned > codeLen then
            ensureCodeCap aligned
            for i = codeLen to aligned - 1 do
                codeArr.[i] <- 0xCCuy
            codeLen <- aligned

    let codeSpan () : ReadOnlySpan<byte> =
        ReadOnlySpan<byte>(codeArr, 0, codeLen)

    let codeToArray () : byte[] =
        let out = Array.zeroCreate<byte> codeLen
        if codeLen > 0 then
            Array.Copy(codeArr, 0, out, 0, codeLen)
        out

    let bindImportSlot (key: string) : int64 =
        let idx =
            match importSlotByKey.TryGetValue key with
            | true, existing -> existing
            | false, _ ->
                let fresh = nextImportSlotIdx
                nextImportSlotIdx <- nextImportSlotIdx + 1u
                importSlotByKey.[key] <- fresh
                newImportSlots.Add { Key = key; SlotIndex = fresh }
                fresh
        int64 (importTableBaseVa + uint64 idx * 8UL)

    let beginRequest (req: RjsCompileRequest) =
        activeReq <- Some req
        codeLen <- 0
        relocs.Clear()
        veneers.Clear()
        roDataBuf.Clear()
        permBuf.Clear()
        funcSlots.Clear()
        funcAddrByIdx.Clear()
        if (req.Flags &&& ReqFlagResetCaches) <> 0u then
            funcMetaByIdx.Clear()
            sourceAddresses.Clear()
        sources.Clear()
        sourceIds.Clear()
        nameSymbolsOut.Clear()
        let delta = req.Flags &&& ReqFlagSeedDelta <> 0u
        if delta then
            // A speculative response may never have been installed. Only
            // the next request's VM-supplied names are authoritative.
            for name in unconfirmedNames do nameSymByText.Remove name |> ignore
            for imp in newImportSlots do importSlotByKey.Remove imp.Key |> ignore
            nextImportSlotIdx <- nextImportSlotIdx - uint32 newImportSlots.Count
        else
            nameSymByText.Clear()
            importSlotByKey.Clear()
            builtinByName.Clear()
            nextImportSlotIdx <- 0u
        unconfirmedNames.Clear()
        internedNames.Clear()
        numberLiterals.Clear()
        icSlots.Clear()
        icSlotByAddr.Clear()
        shapesOut.Clear()
        shapePropsOut.Clear()
        newImportSlots.Clear()
        wordCacheOut.Clear()
        globalIcOut.Clear()
        lazyStubsOut.Clear()
        codeBlocksOut.Clear()
        posEntriesOut.Clear()
        moduleExportsOut.Clear()
        roDataCache.Clear()

        codeVaCursor <- req.CodeVaCursor
        dataVaCursor <- req.DataVaCursor
        heapBaseVa <- req.HeapBaseVa
        permBaseVa <- req.PermBaseVa
        permFreeCursor <- req.PermFreeCursor
        nextFuncIdx <- int req.NextFuncIdx
        nextSourceId <- int req.NextSourceId
        for m in req.Modules do nextSourceId <- max nextSourceId (int m.SourceId + 1)
        nextIcSlotIndex <- int req.NextIcSlotIndex
        nextSymbolId <- max 1 (int req.NextSymbolId)
        initialShapeCounter <- req.NextShapeCounter
        funcTableBaseVa <- req.FuncTableBaseVa
        funcMetaBaseVa <- req.FuncMetaBaseVa
        activationCountVa <- req.ActivationCountVa
        icDataBaseVa <- req.IcDataBaseVa
        shapeTableBaseVa <- req.ShapeTableBaseVa
        importTableBaseVa <- req.ImportTableBaseVa
        globalLexicalEpochVa <- req.GlobalLexicalEpochVa
        icSlowGetVa <- req.IcSlowGetVa
        typeErrorThrowVa <- req.TypeErrorThrowVa
        gcTrampolineVa <- req.GcTrampolineVa
        typeErrorDiagBaseVa <- req.TypeErrorDiagBaseVa
        Js.Runtime.Builtins.computedKeyWriteFlagAddr <- int64 req.ComputedKeyWriteFlagVa
        Js.Runtime.Builtins.typedArrayFastCacheBase <- int64 req.TypedArrayFastCacheVa
        Js.Runtime.Builtins.typedArrayCacheEpochAddr <- int64 req.TypedArrayFastCacheVa
        Js.IR.LowCodeGen.configureExternalRuntime typeErrorDiagBaseVa bindImportSlot
        Js.IR.LowCodeGen.setRuntimeContextAddress (int64 heapBaseVa - int64 Js.IR.RuntimeContextLayout.ContextSize)
        Js.IR.LowCodeGen.setGcTrampoline (int64 gcTrampolineVa)
        Js.IR.LowCodeGen.setICSlowPath (int64 icSlowGetVa)
        Js.IR.LowCodeGen.setTypeErrorThrow (int64 typeErrorThrowVa)

        for b in req.Builtins do
            builtinByName.[b.Name] <- b

        let mutable maxSlot = int nextImportSlotIdx - 1
        for imp in req.ImportSlots do
            importSlotByKey.[imp.Key] <- imp.SlotIndex
            if int imp.SlotIndex > maxSlot then maxSlot <- int imp.SlotIndex
        nextImportSlotIdx <- uint32 (maxSlot + 1)

        for sym in req.NameSymbols do
            nameSymByText.[sym.Name] <- struct (int32 sym.SymbolId, int32 sym.StringBits, sym.Hash)
            if int sym.SymbolId >= nextSymbolId then
                nextSymbolId <- int sym.SymbolId + 1

    let allocRoDataInt32s (values: int32 list) : int64 =
        align8List roDataBuf
        let off = roDataBuf.Count
        for v in values do
            addI32 roDataBuf v
        align8List roDataBuf
        int64 (dataVaCursor + uint64 off)

    let allocRoDataInt32sCached (values: int32 list) : int64 =
        let mutable hash = 1469598103934665603L
        for v in values do
            hash <- (hash ^^^ int64 v) * 1099511628211L
        match roDataCache.TryGetValue hash with
        | true, bucket ->
            match bucket |> Seq.tryFind (fun (known, _) -> known = values) with
            | Some (_, va) -> va
            | None ->
                let va = allocRoDataInt32s values
                bucket.Add(values, va)
                va
        | false, _ ->
            let va = allocRoDataInt32s values
            let bucket = ResizeArray<int32 list * int64>()
            bucket.Add(values, va)
            roDataCache.[hash] <- bucket
            va

    let allocRoDataUtf16 (text: string) : uint64 =
        align8List roDataBuf
        let off = roDataBuf.Count
        if not (String.IsNullOrEmpty text) then
            for i = 0 to text.Length - 1 do
                addU16 roDataBuf (uint16 text.[i])
        addU16 roDataBuf 0us
        addU16 roDataBuf 0us
        align8List roDataBuf
        dataVaCursor + uint64 off

    let allocPermStringBits (text: string) : int32 =
        align8List permBuf
        let off = permBuf.Count
        let len = if isNull text then 0 else text.Length
        let header = 1 ||| (len <<< 8) // HeapTags.String = 1, MagicShift = 8
        addI32 permBuf header
        if len > 0 then
            for i = 0 to len - 1 do
                addU16 permBuf (uint16 text.[i])
        align8List permBuf
        let absVa = permBaseVa + uint64 permFreeCursor + uint64 off
        int32 (int64 absVa - int64 heapBaseVa)

    let internNameInfo (text: string) : struct (int32 * int32 * int64) =
        let key = if isNull text then "" else text
        match nameSymByText.TryGetValue key with
        | true, info -> info
        | false, _ ->
            let symId = int32 nextSymbolId
            nextSymbolId <- nextSymbolId + 1
            let h = hashText key
            let bits = allocPermStringBits key
            let info = struct (symId, bits, h)
            nameSymByText.[key] <- info
            unconfirmedNames.Add key
            nameSymbolsOut.Add {
                SymbolId = uint32 symId
                StringBits = uint32 bits
                Hash = h
                Flags = 0u
            }
            info

    let allocInternedStringLiteral (text: string) =
        let struct (_, bits, _) = internNameInfo text
        let offset = int64 bits
        internedNames.[offset] <- text
        offset

    let tryInternedName offset =
        match internedNames.TryGetValue offset with
        | true, text -> Some text
        | _ -> None

    let allocPermanentNumberLiteral (value: float) =
        // Match Heap.AllocPermanentNumberBits, including the unaligned payload.
        let bits = BitConverter.DoubleToInt64Bits value
        match numberLiterals.TryGetValue bits with
        | true, offset -> offset
        | _ ->
            align8List permBuf
            let offset = int64 (int32 (permBaseVa + uint64 permFreeCursor + uint64 permBuf.Count - heapBaseVa))
            addI32 permBuf (int32 Js.QuoteLang.TypedPtr.HeapHeader.numberHeader)
            addI32 permBuf (int32 bits)
            addI32 permBuf (int32 (bits >>> 32))
            align8List permBuf
            numberLiterals.Add(bits, offset)
            offset

    let allocIcSlot () : int64 =
        let slotIdx = nextIcSlotIndex
        nextIcSlotIndex <- nextIcSlotIndex + 1
        let va = int64 (icDataBaseVa + uint64 slotIdx * 88UL)
        icSlotByAddr.[va] <- icSlots.Count
        icSlots.Add {
            SlotIndex = uint32 slotIdx
            NameMagic = 0u
            NameStrBits = 0u
            PropHash = 0L
        }
        va

    let writeNamedIcMeta (addr: int64) (name: string) =
        let struct (_, nameStr, propHash) = internNameInfo name
        match icSlotByAddr.TryGetValue addr with
        | true, idx ->
            let cur = icSlots.[idx]
            icSlots.[idx] <- {
                cur with
                    NameMagic = 0x344E4943u
                    NameStrBits = uint32 nameStr
                    PropHash = propHash
            }
        | false, _ -> invalidOp "Named IC slot does not belong to this request"
        propHash

    let setNamedIcMeta addr name = writeNamedIcMeta addr name |> ignore

    let tryGetBuiltin (name: string) : RjsBuiltinEntry option =
        match builtinByName.TryGetValue name with
        | true, b -> Some b
        | false, _ -> None

    let builtinAddress name =
        match tryGetBuiltin name with
        | Some b -> int64 b.AddressVa
        | None -> failwith ("Missing builtin address in RjsCompileRequest: " + name)

    let configureTier () =
        Js.IR.LowCodeGen.setFnApply (builtinAddress "fn_apply")
        Js.IR.LowCodeGen.setToPrimStr (builtinAddress "to_primitive_string")
        Js.IR.LowCodeGen.setToPrimNum (builtinAddress "to_primitive_number")
        Js.IR.LowCodeGen.setOldAllocHandler (builtinAddress "gc_old_alloc")
        Js.IR.LowCodeGen.setHeapExhaustedHandler (builtinAddress "rjs:heap_exhausted")
        Js.IR.LowCodeGen.setExternalExecIntervals
            (builtinAddress "rjs:exec_interval_count") (builtinAddress "rjs:exec_interval_table")

    let allocFuncSlot () : int =
        let idx = nextFuncIdx
        nextFuncIdx <- nextFuncIdx + 1
        funcAddrByIdx.[idx] <- 0L
        idx

    let patchFuncSlot (idx: int) (codeAddr: int64) =
        funcAddrByIdx.[idx] <- codeAddr

    let lookupFuncSlot (idx: int) : int64 =
        match funcAddrByIdx.TryGetValue idx with
        | true, addr -> addr
        | false, _ -> 0L

    let setFuncMeta (idx: int) (formalBits: int) (sourceId: int) (sourceStart: int) (sourceEnd: int) =
        funcMetaByIdx.[idx] <- (formalBits, sourceId, sourceStart, sourceEnd)

    let funcSource idx =
        match funcMetaByIdx.TryGetValue idx with
        | true, (_, sid, first, last) -> uint32 sid, uint32 first, uint32 last
        | _ -> UInt32.MaxValue, 0u, 0u

    let updateFuncMetaSlowConstruct (idx: int) (slowConstruct: bool) =
        let metaSlowConstruct = 0x80000
        match funcMetaByIdx.TryGetValue idx with
        | true, (f, sid, ss, se) ->
            let f' = if slowConstruct then f ||| metaSlowConstruct else f &&& (~~~metaSlowConstruct)
            funcMetaByIdx.[idx] <- (f', sid, ss, se)
        | false, _ ->
            let f' = if slowConstruct then metaSlowConstruct else 0
            funcMetaByIdx.[idx] <- (f', -1, 0, 0)

    let bindSource (m: RjsModuleEntry) (text: string) =
        let id = int m.SourceId
        sourceIds.[text] <- id
        sources.[id] <- text
        text

    let registerSource (text: string) : int =
        match sourceIds.TryGetValue text with
        | true, id -> id
        | _ ->
            let id = nextSourceId
            nextSourceId <- id + 1
            sources.[id] <- text
            id

    let buildFuncSlotPatches () : RjsFuncSlotPatch[] =
        let getSrcInfo sid =
            match sourceAddresses.TryGetValue sid with
            | true, info -> info
            | _ ->
                match sources.TryGetValue sid with
                | true, txt ->
                    let info = allocRoDataUtf16 txt, uint32 txt.Length
                    sourceAddresses.[sid] <- info
                    info
                | _ -> 0UL, 0u
        let out = ResizeArray<RjsFuncSlotPatch>()
        let keys = funcAddrByIdx.Keys |> Seq.sort
        for idx in keys do
            let codeVa = uint64 funcAddrByIdx.[idx]
            let (formalBits, sid, sStart, sEnd) =
                match funcMetaByIdx.TryGetValue idx with
                | true, m -> m
                | false, _ -> (0, -1, 0, 0)
            let (baseSrcVa, baseSrcLen) = if sid >= 0 then getSrcInfo sid else (0UL, 0u)
            let (srcVa, srcLen) =
                if baseSrcVa <> 0UL && sStart >= 0 && sEnd > sStart && sEnd <= int baseSrcLen then
                    (baseSrcVa + uint64 (sStart * 2), uint32 (sEnd - sStart))
                else
                    (baseSrcVa, baseSrcLen)
            out.Add {
                FtIdx = uint32 idx
                FormalLenFlags = int32 formalBits
                CodeVa = codeVa
                SourceLenUnits = srcLen
                SourceVa = srcVa
            }
        out.ToArray()

    let private appendCode (code: byte[]) length =
        align16Code ()
        let offset = codeLen
        ensureCodeCap (offset + length)
        Array.Copy(code, 0, codeArr, offset, length)
        codeLen <- offset + length
        offset

    let private patchSite offset (site: Js.Asm.BackendInterface.Site) target =
        let pos = offset + site.Pos
        let siteAddr = int64 codeVaCursor + int64 pos
        (Js.Asm.Masm.current ()).PatchSite(codeArr, offset, site, siteAddr, target)
        let kind =
            match site.Kind with
            | Js.Asm.BackendInterface.ShortBranch -> 0uy
            | Js.Asm.BackendInterface.LongBranch -> 1uy
            | Js.Asm.BackendInterface.AddressOf -> 2uy
            | Js.Asm.BackendInterface.Imm64 -> 3uy
        relocs.Add {
            SiteKind = kind
            TargetKind = 3uy // AbsoluteVa
            CodeOffset = uint32 pos
            TargetValue = uint64 target
        }

    // A guest code range may be outside direct-call reach of the runtime image.
    // Keep both the branch and the absolute jump in the response's relocations.
    let private patchExternal offset (ext: Js.Asm.Masm.ExternalSite) =
        let site = ext.Site
        let addr = int64 codeVaCursor + int64 (offset + site.Pos)
        let asm = Js.Asm.Masm.current ()
        let target =
            if site.Kind <> Js.Asm.BackendInterface.LongBranch || asm.SiteReaches(site, addr, ext.Target) then
                ext.Target
            else
                match veneers.TryGetValue ext.Target with
                | true, va when asm.SiteReaches(site, addr, va) -> va
                | _ ->
                    let bytes, jump = asm.JumpAbs()
                    let pos = appendCode bytes bytes.Length
                    patchSite pos jump ext.Target
                    let va = int64 codeVaCursor + int64 pos
                    veneers.[ext.Target] <- va
                    va
        patchSite offset site target

    let emitCodeWithSites (code: byte[]) (length: int) (sites: IReadOnlyList<Js.Asm.Masm.ExternalSite>) : nativeint =
        let offset = appendCode code length
        if not (isNull sites) then
            for i = 0 to sites.Count - 1 do patchExternal offset sites.[i]
        nativeint (codeVaCursor + uint64 offset)

    let emitCodeWithSiteList (code: byte[]) (sites: Js.Asm.Masm.ExternalSite list) =
        let offset = appendCode code code.Length
        for site in sites do patchExternal offset site
        nativeint (codeVaCursor + uint64 offset)

/// Writes into the response, never into an executable mapping in the worker.
type RjsJitCompiler() =
    member _.WriteCode(code: byte[]) : nativeint =
        RjsSession.emitCodeWithSites code code.Length null

    member _.WriteCodeSliceWithSites(code: byte[], length: int, sites: IReadOnlyList<Js.Asm.Masm.ExternalSite>) : nativeint =
        RjsSession.emitCodeWithSites code length sites

    member _.WriteCodeSliceWithSitesInPlace(code: byte[], length: int, sites: IReadOnlyList<Js.Asm.Masm.ExternalSite>) : nativeint =
        RjsSession.emitCodeWithSites code length sites

    member _.WriteCodeWithSites(code: byte[], sites: Js.Asm.Masm.ExternalSite list) : nativeint =
        RjsSession.emitCodeWithSiteList code sites

namespace Js.Runtime

open System.Runtime.InteropServices

module Context =
    let ContextSize = Js.IR.RuntimeContextLayout.ContextSize

    [<Struct; StructLayout(LayoutKind.Sequential)>]
    type PropDescriptor =
        val mutable NameHash: int64
        val mutable SlotIndex: int32
        val mutable NameStr: int32
        val mutable NameSymbol: int32
        val mutable Padding: int32

    [<Struct; StructLayout(LayoutKind.Sequential)>]
    type ShapeHeader =
        val mutable PropCount: int32
        val mutable ObjectSize: int32
        val mutable Flags: int32
        val mutable ValidityCellIdx: int32

    let ShapeBlockSize = 1024
    let ShapeDescriptorSlotsPerBlock = (ShapeBlockSize - 16) / 24
    let MaxPropsPerBlock = ShapeDescriptorSlotsPerBlock - 1
    let ShapeDescriptorSize = ShapeBlockSize

    [<Literal>]
    let ICDataSlotSize = 88
    [<Literal>]
    let ICDataNameStrOffset = 72
    [<Literal>]
    let ICDataNameMagicOffset = 76
    [<Literal>]
    let ICDataPropHashOffset = 80
    let MegaPropCacheOffset = Js.IR.RuntimeContextLayout.MegaPropCacheOffset
    let MegaPropCacheCapacity = Js.IR.RuntimeContextLayout.MegaPropCacheCapacity
    module ICState =
        [<Literal>]
        let Megamorphic = 3

    module BaselineFrame =
        [<Literal>]
        let Kind = -3L
        [<Literal>]
        let FramePointerOffset = 16L
        [<Literal>]
        let EvalEndOffset = 24L
        [<Literal>]
        let EnvDisp = -40
        [<Literal>]
        let EvalBaseDisp = -48
        [<Literal>]
        let LocalTableDisp = -56
        [<Literal>]
        let LocalCountDisp = -64

    module ICGuardSentinel =
        [<Literal>]
        let StringPrimitivePrototype = 0x53545201L
        [<Literal>]
        let ArrayPrototype = 0x41525201L
        [<Literal>]
        let OwnDynMapEntry = 0x444D5901L
        [<Literal>]
        let ComputedOwnShape = 0x434F5301L
        [<Literal>]
        let FunctionPrototype = 0x46504E01L
        [<Literal>]
        let OwnAccessor = 0x4F574101L
        [<Literal>]
        let WriteTransitionFlag = 0x40000000L
        [<Literal>]
        let WriteTransitionCellMask = 0x3FFFFFFFL
        [<Literal>]
        let InheritedEntryFlag = 0x80000000L
        [<Literal>]
        let InheritedAccessorFlag = 0x40000000L
        [<Literal>]
        let InheritedCellMask = 0x3FFFFFFFL

    module ContextOffsets =
        let AllocPtr = 0L
        let AllocEnd = 8L
        let ShapeTableBase = 16L
        let ShapeCount = 24L
        let ICDataBase = 32L
        let CardTableBase = 40L
        let HeapBase = 48L
        let ICSlotCount = 56L
        let YoungFromBase = 64L
        let YoungToBase = 72L
        let YoungSize = 80L
        let OldGenBase = 88L
        let OldAllocPtr = 96L
        let OldGenEnd = 104L
        let ExceptionHandlerChain = 112L
        let MicrotaskQueueHead = Js.IR.RuntimeContextLayout.MicrotaskQueueHead
        let MicrotaskQueueTail = Js.IR.RuntimeContextLayout.MicrotaskQueueTail
        let GlobalThis = 136L
        let ValidityCellBase = 144L
        let NextValidityCell = 152L
        let FunctionProtoAddr = 160L
        let EntryRBP = 168L
        let ExceptionValue = 192L
        let StringProtoAddr = 200L
        let NumberProtoAddr = 208L
        let BooleanProtoAddr = 216L
        let ArrayProtoAddr = 224L
        let TypeErrorNullValue = 232L
        let TypeErrorUndefinedValue = 240L
        let ObjectProtoAddr = 248L
        let AccessorGetterFn = 256L
        let AccessorThisObj = 264L
        let RegExpProtoAddr = 272L
        let ProxyTarget = 304L
        let ProxyPropKey = 312L
        let ProxyReceiver = 320L
        let GcRootSpillBase = 392L
        let GcRootSpillCount = 400L
        let CurrentBaselineFtIdx = 424L
        let NameTableBase = 512L
        let NameTableCount = 520L
        let NameTableCapacity = 528L
        let NameMapBase = 536L
        let NameMapCapacity = 544L
        let CurrentNameSymbol = 552L
        let StackLimit = 576L
        let RuntimeScratchRoot3 = 664L
        let ShapeTransitionBucketsBase = Js.IR.RuntimeContextLayout.ShapeTransitionBucketsBase
        let ShapeTransitionCount = Js.IR.RuntimeContextLayout.ShapeTransitionCount
        let HiddenSlotICEntriesBase = Js.IR.RuntimeContextLayout.HiddenSlotICEntriesBase
        let RuntimeScratchRoot4 = Js.IR.RuntimeContextLayout.RuntimeScratchRoot4

    let readCtx (_off: int) : int32 = 0
    let readCtx64 (_off: int) : int64 = 0L
    let writeCtx (_off: int) (_v: int32) : unit = ()
    let writeCtx64 (_off: int) (_v: int64) : unit = ()

module Promise =
    [<Literal>]
    let StateResolved = 0
    [<Literal>]
    let StatePending = 1
    [<Literal>]
    let StateRejected = 2

module StructuredClone =
    let registerPropertyNameWithHash (_hash: int64) (_name: string) : unit = ()

module NameSymbols =
    [<Literal>]
    let EntrySize = 16
    [<Literal>]
    let StringBitsOffset = 0
    [<Literal>]
    let FlagsOffset = 4
    [<Literal>]
    let HashOffset = 8

    let internNameInfo (text: string) : struct (int32 * int32 * int64) =
        Js.CompilerWorker.RjsSession.internNameInfo text

    let internName (text: string) : int32 =
        let struct (sym, _, _) = Js.CompilerWorker.RjsSession.internNameInfo text
        sym

module FuncTable =
    let metaNoPrototype = 0x10000
    let metaSloppyOrdinary = 0x20000
    let metaPresent = 0x40000

    let baseAddress () : nativeint =
        nativeint Js.CompilerWorker.RjsSession.funcTableBaseVa

    let activationCountAddress () : nativeint =
        nativeint Js.CompilerWorker.RjsSession.activationCountVa

    let allocSlot () : int =
        Js.CompilerWorker.RjsSession.allocFuncSlot ()

    let patch (idx: int) (codeAddr: int64) =
        Js.CompilerWorker.RjsSession.patchFuncSlot idx codeAddr

    let register (codeAddr: int64) =
        let idx = allocSlot ()
        patch idx codeAddr
        idx

    let lookup (idx: int) : int64 =
        Js.CompilerWorker.RjsSession.lookupFuncSlot idx

    let tierSiteAddress (site: int) : int64 =
        int64 Js.CompilerWorker.RjsSession.funcMetaBaseVa + int64 site * 16L

    let allocTierSite (_remaining: int64) : int =
        Js.CompilerWorker.RjsSession.allocFuncSlot ()

    let registerSource (text: string) : int =
        Js.CompilerWorker.RjsSession.registerSource text

    // URL and import base are installed from the host's module graph, not
    // from the parser's traversal order.
    let setSourceUrl (_sourceId: int) (_url: string) = ()
    let setSourceImportBase (_sourceId: int) (_baseUrl: string) = ()

    let setMeta (funcIdx: int) (formalBits: int) (sourceId: int) (sourceStart: int) (sourceEnd: int) =
        Js.CompilerWorker.RjsSession.setFuncMeta funcIdx formalBits sourceId sourceStart sourceEnd

    let metaConstructor = 0x100000

    let updateMetaSlowConstruct (funcIdx: int) (slowConstruct: bool) =
        Js.CompilerWorker.RjsSession.updateFuncMetaSlowConstruct funcIdx slowConstruct

    let engineErrorFramesImportKey = "error:engine_error_frames"
    let engineErrorFramesCallbackPtr () : int64 = 0L

    let registerCodePositions (startAddr: int64) (length: int) (name: string) (positions: ResizeArray<struct (int * int * int * int)>) : unit =
        let firstPosIdx = uint32 Js.CompilerWorker.RjsSession.posEntriesOut.Count
        let count = if isNull positions then 0 else positions.Count
        if count > 0 then
            for i = 0 to count - 1 do
                let struct (codeOff, srcId, line, col) = positions.[i]
                Js.CompilerWorker.RjsSession.posEntriesOut.Add {
                    CodeOffset = uint32 codeOff
                    SourceId = uint32 srcId
                    Line = uint32 line
                    Column = uint32 col
                }
        Js.CompilerWorker.RjsSession.codeBlocksOut.Add {
            StartVa = uint64 startAddr
            Length = uint32 length
            Name = if isNull name then "" else name
            FirstPosIdx = firstPosIdx
        }

module Heap =
    type DummyHeap() =
        member _.FreePtr() : int32 = 0
        member _.HeapBase : nativeint = nativeint Js.CompilerWorker.RjsSession.heapBaseVa
        member _.SyncWithNativeYoungState(_a: int32, _b: int32) : unit = ()

    let private instance = DummyHeap()
    let get () : DummyHeap = instance
    let syncWithJitAllocPtr (_v: int64) : unit = ()

module BuiltinRegistry =
    type BuiltinEntry = {
        Name: string
        Address: int64
        Mode: Js.QuoteLang.Compile.BuiltinMode option
    }

    let getAddress = Js.CompilerWorker.RjsSession.builtinAddress

    // A guarded miss uses the shared generic runtime entry directly.
    let private runtimeEntry = function
        | "tier_miss0" -> "fn_call0"
        | "tier_miss1" -> "fn_call1"
        | name -> name

    let backend : Js.IR.Types.BuiltinRegistry =
        { TryGetAddress = fun name ->
            Js.CompilerWorker.RjsSession.tryGetBuiltin (runtimeEntry name)
            |> Option.map (fun b -> int64 b.AddressVa)
          TryGetEffect = fun name ->
            Js.CompilerWorker.RjsSession.tryGetBuiltin (runtimeEntry name)
            |> Option.map (fun b ->
                if b.Flags &&& 1u <> 0u then Js.IR.Types.BuiltinCallEffect.NoSafepoint
                else Js.IR.Types.BuiltinCallEffect.MaySafepoint) }

    let tryGet (name: string) : BuiltinEntry option =
        match Js.CompilerWorker.RjsSession.tryGetBuiltin name with
        | Some b ->
            Some {
                Name = b.Name
                Address = int64 b.AddressVa
                Mode = Some (if (b.Flags &&& 1u) <> 0u then Js.QuoteLang.Compile.LowLevelNoGc else Js.QuoteLang.Compile.RuntimeGc)
            }
        | None -> None

namespace Js.Compile

module IcSlots =
    let allocICSlot () : nativeint =
        nativeint (Js.CompilerWorker.RjsSession.allocIcSlot ())

    let invalidateAllICSlots () : unit = ()
