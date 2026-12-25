// ============================================================================
// Pure in-memory host shims for Js.CompilerWorker (RJS_COMPILER_WORKER).
//
// Zero mmap, zero PROT_EXEC, zero Marshal.AllocHGlobal, zero GCHandle,
// zero delegate function pointers, zero Builtins.fs / Compile.fs / Snapshot.fs.
// Every table/address comes from the active RjsCompileRequest and every emitted
// byte/patch is collected for RjsCompileResponse.
// ============================================================================

namespace Js.CompilerWorker

open System
open System.Collections.Generic
open System.Text
open Js.CompilerWorker.RjsAbi

module RjsSession =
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
    let roDataBuf = ResizeArray<byte>()
    let permBuf = ResizeArray<byte>()

    let funcSlots = ResizeArray<RjsFuncSlotPatch>()
    let private funcAddrByIdx = Dictionary<int, int64>()
    let private funcMetaByIdx = Dictionary<int, int32 * int32 * int32 * int32>()
    let sources = ResizeArray<string * string * string>() // text, url, importBase
    let mutable nextFuncIdx = 0
    let mutable nextSourceId = 0

    let nameSymbolsOut = ResizeArray<RjsNameSymbolOut>()
    let private nameSymByText = Dictionary<string, struct (int32 * int32 * int64)>(StringComparer.Ordinal)
    let private nameTextBySym = Dictionary<int32, string>()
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
    let private wordCacheOut = ResizeArray<RjsWordCacheEntry>()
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
    let mutable computedKeyWriteFlagVa = 0x500100800130UL
    let mutable typedArrayFastCacheVa = 0x500122000000UL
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

    let beginRequest (req: RjsCompileRequest) =
        activeReq <- Some req
        codeLen <- 0
        relocs.Clear()
        roDataBuf.Clear()
        permBuf.Clear()
        funcSlots.Clear()
        funcAddrByIdx.Clear()
        funcMetaByIdx.Clear()
        sources.Clear()
        nameSymbolsOut.Clear()
        nameSymByText.Clear()
        nameTextBySym.Clear()
        icSlots.Clear()
        icSlotByAddr.Clear()
        shapesOut.Clear()
        shapePropsOut.Clear()
        importSlotByKey.Clear()
        newImportSlots.Clear()
        builtinByName.Clear()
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
        computedKeyWriteFlagVa <- req.ComputedKeyWriteFlagVa
        typedArrayFastCacheVa <- req.TypedArrayFastCacheVa

        for b in req.Builtins do
            builtinByName.[b.Name] <- b

        let mutable maxSlot = -1
        for imp in req.ImportSlots do
            importSlotByKey.[imp.Key] <- imp.SlotIndex
            if int imp.SlotIndex > maxSlot then maxSlot <- int imp.SlotIndex
        nextImportSlotIdx <- uint32 (maxSlot + 1)

        for sym in req.NameSymbols do
            nameSymByText.[sym.Name] <- struct (int32 sym.SymbolId, int32 sym.StringBits, sym.Hash)
            nameTextBySym.[int32 sym.SymbolId] <- sym.Name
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
            nameTextBySym.[symId] <- key
            nameSymbolsOut.Add {
                SymbolId = uint32 symId
                StringBits = uint32 bits
                Hash = h
                Flags = 0u
            }
            info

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

    let setNamedIcMeta (addr: int64) (name: string) =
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
        | false, _ -> ()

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

    let tryGetBuiltin (name: string) : RjsBuiltinEntry option =
        match builtinByName.TryGetValue name with
        | true, b -> Some b
        | false, _ -> None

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

    let updateFuncMetaSlowConstruct (idx: int) (slowConstruct: bool) =
        let metaSlowConstruct = 0x80000
        match funcMetaByIdx.TryGetValue idx with
        | true, (f, sid, ss, se) ->
            let f' = if slowConstruct then f ||| metaSlowConstruct else f &&& (~~~metaSlowConstruct)
            funcMetaByIdx.[idx] <- (f', sid, ss, se)
        | false, _ ->
            let f' = if slowConstruct then metaSlowConstruct else 0
            funcMetaByIdx.[idx] <- (f', -1, 0, 0)

    let registerSource (text: string) : int =
        let id = nextSourceId
        nextSourceId <- nextSourceId + 1
        sources.Add((if isNull text then "" else text), "", "")
        id

    let setSourceMeta (sourceId: int) (url: string) (importBase: string) =
        let rel = sourceId - (match activeReq with Some r -> int r.NextSourceId | None -> 0)
        if rel >= 0 && rel < sources.Count then
            let (txt, u, b) = sources.[rel]
            sources.[rel] <- (txt, (if isNull url then u else url), (if isNull importBase then b else importBase))

    let buildFuncSlotPatches () : RjsFuncSlotPatch[] =
        let srcVaCache = Dictionary<int, uint64 * uint32>()
        let baseSrcId = match activeReq with Some r -> int r.NextSourceId | None -> 0
        let getSrcInfo (sid: int) =
            match srcVaCache.TryGetValue sid with
            | true, v -> v
            | false, _ ->
                let rel = sid - baseSrcId
                if rel >= 0 && rel < sources.Count then
                    let (txt, _, _) = sources.[rel]
                    let va = allocRoDataUtf16 txt
                    let v = (va, uint32 txt.Length)
                    srcVaCache.[sid] <- v
                    v
                else
                    (0UL, 0u)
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

    let emitCodeWithSites (code: byte[]) (length: int) (sites: IReadOnlyList<Js.Asm.Masm.ExternalSite>) : nativeint =
        align16Code ()
        let blockOff = codeLen
        let blockVa = codeVaCursor + uint64 blockOff
        ensureCodeCap (blockOff + length)
        if length > 0 then
            Array.Copy(code, 0, codeArr, blockOff, length)
        if not (isNull sites) && sites.Count > 0 then
            let asm = Js.Asm.Masm.current ()
            for i = 0 to sites.Count - 1 do
                let ext = sites.[i]
                let site = ext.Site
                let siteAddr = int64 blockVa + int64 site.Pos
                asm.PatchSite(codeArr, blockOff, site, siteAddr, ext.Target)
                let sk =
                    match site.Kind with
                    | Js.Asm.BackendInterface.ShortBranch -> 0uy
                    | Js.Asm.BackendInterface.LongBranch -> 1uy
                    | Js.Asm.BackendInterface.AddressOf -> 2uy
                    | Js.Asm.BackendInterface.Imm64 -> 3uy
                relocs.Add {
                    SiteKind = sk
                    TargetKind = 3uy // AbsoluteVa
                    CodeOffset = uint32 (blockOff + site.Pos)
                    TargetValue = uint64 ext.Target
                }
        codeLen <- blockOff + length
        nativeint blockVa

// ---- Shim namespaces matching exact references from BaselineV4/Parser/JsIR ----

namespace Js.Asm.Memory

module ImportSlots =
    [<Literal>]
    let TableBase = 0x530000400000L

    let bind (key: string) (_target: int64) : int64 =
        Js.CompilerWorker.RjsSession.bindImportSlot key

namespace Js.Asm.Jit

open System.Collections.Generic

type JitCompiler() =
    member _.WriteCode(code: byte[]) : nativeint =
        Js.CompilerWorker.RjsSession.emitCodeWithSites code code.Length (ResizeArray<Js.Asm.Masm.ExternalSite>())

    member _.WriteCodeSliceWithSites(code: byte[], length: int, sites: IReadOnlyList<Js.Asm.Masm.ExternalSite>) : nativeint =
        Js.CompilerWorker.RjsSession.emitCodeWithSites code length sites

    member _.WriteCodeSliceWithSitesInPlace(code: byte[], length: int, sites: IReadOnlyList<Js.Asm.Masm.ExternalSite>) : nativeint =
        Js.CompilerWorker.RjsSession.emitCodeWithSites code length sites

    member this.WriteCodeWithSites(code: byte[], sites: Js.Asm.Masm.ExternalSite list) : nativeint =
        this.WriteCodeSliceWithSites(code, code.Length, ResizeArray<Js.Asm.Masm.ExternalSite>(sites))

namespace Js.QuoteLang.Compile

type BuiltinMode =
    | Normal
    | LowLevelNoGc

namespace Js.IR

module LowCodeGen =
    module State =
        let dummy = 0

    let typeErrorDiagPropHashAddr : uint64 =
        Js.CompilerWorker.RjsSession.typeErrorDiagBaseVa + 8UL
    let typeErrorDiagReasonAddr : uint64 =
        Js.CompilerWorker.RjsSession.typeErrorDiagBaseVa + 16UL
    let typeErrorDiagAuxAddr : uint64 =
        Js.CompilerWorker.RjsSession.typeErrorDiagBaseVa + 24UL
    let typeErrorDiagCallSiteAddr : uint64 =
        Js.CompilerWorker.RjsSession.typeErrorDiagBaseVa + 40UL

    let getTypeErrorThrow () : int64 =
        int64 Js.CompilerWorker.RjsSession.typeErrorThrowVa
    let getICSlowPath () : int64 =
        int64 Js.CompilerWorker.RjsSession.icSlowGetVa
    let getGcTrampoline () : int64 =
        int64 Js.CompilerWorker.RjsSession.gcTrampolineVa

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
    let metaBaseAddress : int64 = int64 Js.CompilerWorker.RjsSession.funcMetaBaseVa

    let baseAddress () : nativeint =
        nativeint Js.CompilerWorker.RjsSession.funcTableBaseVa

    let activationCountAddress () : nativeint =
        nativeint Js.CompilerWorker.RjsSession.activationCountVa

    let allocSlot () : int =
        Js.CompilerWorker.RjsSession.allocFuncSlot ()

    let patch (idx: int) (codeAddr: int64) =
        Js.CompilerWorker.RjsSession.patchFuncSlot idx codeAddr

    let lookup (idx: int) : int64 =
        Js.CompilerWorker.RjsSession.lookupFuncSlot idx

    let tierSiteAddress (site: int) : int64 =
        int64 Js.CompilerWorker.RjsSession.funcMetaBaseVa + int64 site * 16L

    let allocTierSite (_remaining: int64) : int =
        Js.CompilerWorker.RjsSession.allocFuncSlot ()

    let registerSource (text: string) : int =
        Js.CompilerWorker.RjsSession.registerSource text

    let setSourceUrl (sourceId: int) (url: string) =
        Js.CompilerWorker.RjsSession.setSourceMeta sourceId url null

    let setSourceImportBase (sourceId: int) (baseUrl: string) =
        Js.CompilerWorker.RjsSession.setSourceMeta sourceId null baseUrl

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

    let getAddress (name: string) : int64 =
        match Js.CompilerWorker.RjsSession.tryGetBuiltin name with
        | Some b -> int64 b.AddressVa
        | None -> failwith ("Missing builtin address in RjsCompileRequest: " + name)

    let tryGet (name: string) : BuiltinEntry option =
        match Js.CompilerWorker.RjsSession.tryGetBuiltin name with
        | Some b ->
            Some {
                Name = b.Name
                Address = int64 b.AddressVa
                Mode = Some (if (b.Flags &&& 1u) <> 0u then Js.QuoteLang.Compile.LowLevelNoGc else Js.QuoteLang.Compile.Normal)
            }
        | None -> None

module Builtins =
    let computedKeyWriteFlagAddr : int64 =
        int64 Js.CompilerWorker.RjsSession.computedKeyWriteFlagVa
    let typedArrayFastCacheBase : int64 =
        int64 Js.CompilerWorker.RjsSession.typedArrayFastCacheVa
    let typedArrayCacheEpochAddr : int64 =
        int64 Js.CompilerWorker.RjsSession.typedArrayFastCacheVa

namespace Js.Compile

module IcSlots =
    let allocICSlot () : nativeint =
        nativeint (Js.CompilerWorker.RjsSession.allocIcSlot ())

    let invalidateAllICSlots () : unit = ()

module JsIRToHL =
    let isTierLoopWorthProbing _maxNodes _threshold _siteId _fn = false
    let canExtractTierLoopTail _siteId _body = false
    let checkTierLoopPreEligibilityWithEnvs _maxNodes _allowed _local _parent _fn _loop _names : Result<unit, string> =
        Error "tier disabled in worker"
    let isTierLoopPreEligibleWithEnvs _maxNodes _allowed _local _parent _fn _loop _names = false
    let isTierCallWorthProbing _maxNodes _threshold _fn = false
    let checkTierFunctionPreEligibilityForThresholdWithEnvs _maxNodes _threshold _allowed _local _parent _fn : Result<unit, string> =
        Error "tier disabled in worker"
    let isTierFunctionPreEligibleForThresholdWithEnvs _maxNodes _threshold _allowed _local _parent _fn = false
