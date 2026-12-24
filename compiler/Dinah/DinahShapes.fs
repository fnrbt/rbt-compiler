/// Per-world Dinah selector table, template registry, composition-trie shape table,
/// and 4-way data PIC arena.
///
/// Each `DinahWorld` is completely self-contained (no process-global shape leakage
/// between Dinah instances). Multi-parent `extend a, b { ... }` flattens layers
/// right-to-left (`[self; layers(b)...; layers(a)...]`) and deduplicates derived
/// shape IDs by `(templateId, parentShapeIds)`.
///
/// Non-proxy shapes use flat O(1) method lookup. Shapes that contain any proxy
/// layer use layered right-to-left lookup so an earlier ancestor's method never
/// shadows a later ancestor's proxy.
module Dinah.Shapes

#nowarn "9"

open System
open System.Collections.Generic
open System.Runtime.InteropServices
open Dinah.Layout

/// One method or setter entry inside a `TemplateDef`.
type TemplateMethod = {
    SelectorId: int
    ArityFlags: uint32
    LiftedName: string
    mutable EntryAddr: int64
}

/// Immutable behavioral template for a syntactic `object`, `extend`, lambda, `fun`,
/// or built-in primitive/container type.
type TemplateDef = {
    TemplateId: int
    EnvSize: int
    HasProxy: bool
    IsInterceptor: bool
    Methods: TemplateMethod[]
    Fallback: (string * int64 ref) option
    /// Optional fixed interceptor entry address (used by `messages(handle)`).
    mutable InterceptorEntry: int64
    /// Optional static shape ID when this template has no `extend` parents.
    mutable StaticShapeId: int
}

/// Resolution result for a single `(shapeId, selectorId, arityFlags)` query.
[<Struct>]
type ResolveResult =
    | NormalHit of envByteOffset: int * entryAddr: int64
    | ProxyHop of proxyByteOffset: int
    | SlowDispatch of kind: int
    | MissingMethod
    | ArityMismatch

/// One layer in a flattened shape.
type ShapeLayer = {
    Template: TemplateDef
    LayerIndex: int
}

type FlatMethod =
    | FlatNormal of layerIdx: int * arityFlags: uint32 * methodRef: TemplateMethod
    | FlatProxy of layerIdx: int
    | FlatFallback of layerIdx: int * fallbackRef: int64 ref
    | FlatInterceptor of layerIdx: int * templateRef: TemplateDef

/// Flattened shape entry stored in `DinahWorld.Shapes.[shapeId]`.
type ShapeEntry = {
    ShapeId: int
    TemplateId: int
    ParentShapeIds: int[]
    Layers: ShapeLayer[]
    HasAnyProxy: bool
    /// Total number of 32-bit slots in a Dinah object instance of this shape:
    /// `1 + 2 * Layers.Length`.
    ObjectSlotCount: int
    /// Flat O(1) lookup table populated only when `not HasAnyProxy`.
    /// Stores an array so overloaded arities on the same selector (e.g. unary `-` and binary `-`) coexist.
    FlatTable: Dictionary<struct (int * bool), FlatMethod[]> option
    /// True when this shape (or any layer) has a `case ... else` fallback.
    HasFallback: bool
    /// First fallback layer (for method-only miss fallback).
    FirstFallback: (int * int64 ref) option
    /// True when this shape has a `messages(handle)` interceptor layer.
    HasInterceptor: bool
    /// First interceptor layer index (if any).
    FirstInterceptor: int
}

/// Native unmanaged arena storing 72-byte 4-way PIC slots.
type DinahPicArena(initialCapacity: int) =
    let mutable slots : nativeint =
        let bytes = unativeint (initialCapacity * PicSlotSize)
        let raw = NativeMemory.AlignedAlloc(bytes, 16un)
        NativeMemory.Clear(raw, bytes)
        nativeint (Microsoft.FSharp.NativeInterop.NativePtr.toNativeInt (Microsoft.FSharp.NativeInterop.NativePtr.ofVoidPtr<byte> raw))
    let mutable capacity = initialCapacity
    let mutable count = 0
    let mutable disposed = false

    // For a growing arena we keep secondary chunks so previously handed-out
    // absolute slot addresses never move or dangle.
    let chunks = ResizeArray<nativeint>()
    let chunkCounts = ResizeArray<int>()
    do
        chunks.Add slots
        chunkCounts.Add 0

    member _.AllocSlot() : int64 =
        if disposed then invalidOp "DinahPicArena is disposed"
        if count >= capacity then
            chunkCounts.[chunkCounts.Count - 1] <- count
            let newCap = max 256 capacity
            let bytes = unativeint (newCap * PicSlotSize)
            let raw = NativeMemory.AlignedAlloc(bytes, 16un)
            NativeMemory.Clear(raw, bytes)
            let p = nativeint (Microsoft.FSharp.NativeInterop.NativePtr.toNativeInt (Microsoft.FSharp.NativeInterop.NativePtr.ofVoidPtr<byte> raw))
            chunks.Add p
            chunkCounts.Add 0
            slots <- p
            capacity <- newCap
            count <- 0
        let addr = slots + nativeint (count * PicSlotSize)
        count <- count + 1
        chunkCounts.[chunkCounts.Count - 1] <- count
        int64 addr

    member _.InvalidateAll() =
        for i = 0 to chunks.Count - 1 do
            let chunk = chunks.[i]
            let n = if i = chunks.Count - 1 then count else chunkCounts.[i]
            if n > 0 then
                NativeMemory.Clear(chunk.ToPointer(), unativeint (n * PicSlotSize))

    member _.ClearDeadShapes(deadIds: HashSet<int>) : int =
        if deadIds.Count = 0 then 0
        else
            let mutable cleared = 0
            for i = 0 to chunks.Count - 1 do
                let chunk = chunks.[i]
                let n = if i = chunks.Count - 1 then count else chunkCounts.[i]
                for s = 0 to n - 1 do
                    let slotPtr = chunk + nativeint (s * PicSlotSize)
                    for w = 0 to PicWays - 1 do
                        let wayPtr = slotPtr + nativeint (PicWaysOffset + w * PicWaySize)
                        let sid = Marshal.ReadInt32(wayPtr, 0)
                        if sid > 0 && deadIds.Contains sid then
                            Marshal.WriteInt32(wayPtr, 0, 0)
                            Marshal.WriteInt32(wayPtr, 4, 0)
                            Marshal.WriteInt64(wayPtr, 8, 0L)
                            cleared <- cleared + 1
            cleared

    interface IDisposable with
        member _.Dispose() =
            if not disposed then
                disposed <- true
                for c in chunks do
                    NativeMemory.Free(c.ToPointer())
                chunks.Clear()

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private PicMissDelegate = delegate of int64 * int64 * int64 * int64 -> int64

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private InternExtendDelegate = delegate of int64 * int64 * int64 -> int64

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private ClassifyShapeDelegate = delegate of int64 * int64 -> int64

/// Self-contained Dinah runtime metadata world (selectors, templates, shapes, PIC arena).
type DinahWorld() =
    let selectorToId = Dictionary<string, int>(StringComparer.Ordinal)
    let idToSelector = ResizeArray<string>()
    let templates = ResizeArray<TemplateDef>()
    let shapes = ResizeArray<ShapeEntry>()
    let shapeCache = Dictionary<string, int>(StringComparer.Ordinal)
    let symbolToId = Dictionary<string, int>(StringComparer.Ordinal)
    let idToSymbol = ResizeArray<string>()
    let picArena = new DinahPicArena(1024)
    let deadShapes = HashSet<int>()
    let pinnedShapes = HashSet<int>()
    let mutable pendingExtendShapeId = -1
    let mutable shapesReclaimed = 0L
    let mutable picWaysCleared = 0L
    let mutable disposed = false

    // Diagnostic counters for verifying PIC fast path & proxy trampoline behavior.
    let mutable picMissCalls = 0L
    let mutable picNormalFills = 0L
    let mutable picProxyFills = 0L
    let mutable picSlowFills = 0L

    let mutable missDel : PicMissDelegate = Unchecked.defaultof<_>
    let mutable internDel : InternExtendDelegate = Unchecked.defaultof<_>
    let mutable missPin : GCHandle = Unchecked.defaultof<_>
    let mutable internPin : GCHandle = Unchecked.defaultof<_>

    let internSelectorRaw (name: string) : int =
        match selectorToId.TryGetValue name with
        | true, id -> id
        | false, _ ->
            let id = idToSelector.Count + 1
            idToSelector.Add name
            selectorToId.[name] <- id
            id

    let makeEmptyPlaceholder (id: int) : ShapeEntry =
        { ShapeId = id
          TemplateId = -1
          ParentShapeIds = [||]
          Layers = [||]
          HasAnyProxy = false
          ObjectSlotCount = 1
          FlatTable = None
          HasFallback = false
          FirstFallback = None
          HasInterceptor = false
          FirstInterceptor = -1 }

    let buildShapeEntry (shapeId: int) (tmpl: TemplateDef) (parentIds: int[]) : ShapeEntry =
        let layers = ResizeArray<ShapeLayer>()
        // Layer 0 is self.
        layers.Add { Template = tmpl; LayerIndex = 0 }
        // Right-to-left ancestor precedence matching native/runtime.dinah:
        // stop after including the rightmost parent chain containing a proxy.
        // If self also has a proxy and an ancestor had a proxy (`localOnly`), drop parents.
        let mutable sawParentProxy = false
        let mutable i = parentIds.Length - 1
        let parentLayers = ResizeArray<ShapeLayer>()
        while i >= 0 && not sawParentProxy do
            let pid = parentIds.[i]
            if pid < 0 || pid >= shapes.Count then
                failwithf "DinahWorld: invalid parent shape ID %d" pid
            if deadShapes.Contains pid then
                failwithf "DinahWorld: parent shape ID %d was already reclaimed" pid
            let parentShape = shapes.[pid]
            if parentShape.HasAnyProxy then
                sawParentProxy <- true
            for pl in parentShape.Layers do
                parentLayers.Add pl
            i <- i - 1
        if not (sawParentProxy && tmpl.HasProxy) then
            for pl in parentLayers do
                layers.Add { Template = pl.Template; LayerIndex = layers.Count }
        let layerArr = layers.ToArray()
        let hasAnyProxy = layerArr |> Array.exists (fun l -> l.Template.HasProxy)
        let mutable firstFb : (int * int64 ref) option = None
        let mutable firstInt = -1
        for l in layerArr do
            if firstFb.IsNone && l.Template.Fallback.IsSome then
                firstFb <- Some (l.LayerIndex, snd l.Template.Fallback.Value)
            if firstInt < 0 && l.Template.IsInterceptor then
                firstInt <- l.LayerIndex
        let flat =
            if hasAnyProxy then None
            else
                let tbl = Dictionary<struct (int * bool), ResizeArray<FlatMethod>>()
                for l in layerArr do
                    for m in l.Template.Methods do
                        let key = struct (m.SelectorId, arityIsSetter m.ArityFlags)
                        let bucket =
                            match tbl.TryGetValue key with
                            | true, b -> b
                            | false, _ ->
                                let b = ResizeArray<FlatMethod>()
                                tbl.[key] <- b
                                b
                        if not (bucket |> Seq.exists (function
                            | FlatNormal(_, existingFlags, _) -> existingFlags = m.ArityFlags
                            | _ -> false)) then
                            bucket.Add(FlatNormal (l.LayerIndex, m.ArityFlags, m))
                let frozen = Dictionary<struct (int * bool), FlatMethod[]>(tbl.Count)
                for kv in tbl do
                    frozen.[kv.Key] <- kv.Value.ToArray()
                Some frozen
        { ShapeId = shapeId
          TemplateId = tmpl.TemplateId
          ParentShapeIds = parentIds
          Layers = layerArr
          HasAnyProxy = hasAnyProxy
          ObjectSlotCount = 1 + 2 * layerArr.Length
          FlatTable = flat
          HasFallback = firstFb.IsSome
          FirstFallback = firstFb
          HasInterceptor = firstInt >= 0
          FirstInterceptor = firstInt }

    let shapeKey (templateId: int) (parentIds: int[]) : string =
        if parentIds.Length = 0 then
            string templateId
        else
            let sb = System.Text.StringBuilder()
            sb.Append(templateId) |> ignore
            for p in parentIds do
                sb.Append(':').Append(p) |> ignore
            sb.ToString()

    let arityMatches (methodArityFlags: uint32) (callArityFlags: uint32) : bool =
        let mSetter = arityIsSetter methodArityFlags
        let cSetter = arityIsSetter callArityFlags
        if mSetter <> cSetter then false
        else
            let mCount = arityCount methodArityFlags
            let cCount = arityCount callArityFlags
            if arityHasRest methodArityFlags then cCount >= mCount
            else cCount = mCount

    let lookupMethodInTemplate (tmpl: TemplateDef) (selectorId: int) (callArityFlags: uint32) : struct (TemplateMethod * bool) voption =
        let isSetter = arityIsSetter callArityFlags
        let mutable firstSame = ValueNone
        let mutable exact = ValueNone
        let mutable i = 0
        while i < tmpl.Methods.Length && exact.IsNone do
            let m = tmpl.Methods.[i]
            if m.SelectorId = selectorId && arityIsSetter m.ArityFlags = isSetter then
                if arityMatches m.ArityFlags callArityFlags then
                    exact <- ValueSome (struct (m, true))
                elif firstSame.IsNone then
                    firstSame <- ValueSome (struct (m, false))
            i <- i + 1
        if exact.IsSome then exact else firstSame

    let resolveInternal (shapeId: int) (selectorId: int) (callArityFlags: uint32) : ResolveResult =
        if shapeId <= 0 || shapeId >= shapes.Count || deadShapes.Contains shapeId || shapes.[shapeId].TemplateId < 0 then
            MissingMethod
        else
            let s = shapes.[shapeId]
            let isSetter = arityIsSetter callArityFlags
            let callCount = arityCount callArityFlags
            if not s.HasAnyProxy then
                match s.FlatTable with
                | Some tbl ->
                    match tbl.TryGetValue(struct (selectorId, isSetter)) with
                    | true, entries ->
                        let mutable matched = ValueNone
                        let mutable i = 0
                        while i < entries.Length && matched.IsNone do
                            match entries.[i] with
                            | FlatNormal(layerIdx, mFlags, mRef) when arityMatches mFlags callArityFlags ->
                                if arityHasRest mFlags || mRef.EntryAddr = 0L then
                                    matched <- ValueSome (SlowDispatch 1)
                                else
                                    matched <- ValueSome (NormalHit(layerEnvOffset layerIdx, mRef.EntryAddr))
                            | _ -> ()
                            i <- i + 1
                        match matched with
                        | ValueSome r -> r
                        | ValueNone -> ArityMismatch
                    | _ ->
                        if s.HasInterceptor then
                            SlowDispatch 2
                        elif not isSetter && s.HasFallback then
                            SlowDispatch 3
                        else
                            MissingMethod
                | None -> MissingMethod
            else
                // Layered right-to-left lookup matching native/runtime.dinah:
                // inspect all layers for explicit method / interceptor / fallback first,
                // recording the winning (first seen) proxy slot; only forward if nothing matched.
                let mutable result = ValueNone
                let mutable proxyLayerIdx = -1
                let mutable i = 0
                while i < s.Layers.Length && result.IsNone do
                    let l = s.Layers.[i]
                    match lookupMethodInTemplate l.Template selectorId callArityFlags with
                    | ValueSome (struct (m, arityOk)) ->
                        if not arityOk then
                            result <- ValueSome ArityMismatch
                        elif arityHasRest m.ArityFlags || m.EntryAddr = 0L then
                            result <- ValueSome (SlowDispatch 1)
                        else
                            result <- ValueSome (NormalHit(layerEnvOffset l.LayerIndex, m.EntryAddr))
                    | ValueNone ->
                        if l.Template.IsInterceptor then
                            result <- ValueSome (SlowDispatch 2)
                        elif not isSetter && l.Template.Fallback.IsSome then
                            result <- ValueSome (SlowDispatch 3)
                        elif proxyLayerIdx < 0 && l.Template.HasProxy then
                            proxyLayerIdx <- l.LayerIndex
                    i <- i + 1
                match result with
                | ValueSome r -> r
                | ValueNone ->
                    ignore callCount
                    if proxyLayerIdx >= 0 then
                        ProxyHop(layerProxyOffset proxyLayerIdx)
                    else
                        MissingMethod

    let handlePicMiss (shapeId64: int64) (picSiteAddr: int64) (selectorId64: int64) (arityFlags64: int64) : int64 =
        picMissCalls <- picMissCalls + 1L
        let shapeId = int shapeId64
        let selectorId = int selectorId64
        let arityFlags = uint32 arityFlags64
        let sitePtr = nativeint picSiteAddr
        let writeWay (offsetFlags: uint32) (entryAddr: int64) =
            let cursor = Marshal.ReadInt32(sitePtr, PicCursorOffset)
            let wayPtr = sitePtr + nativeint (PicWaysOffset + cursor)
            Marshal.WriteInt32(wayPtr, 0, shapeId)
            Marshal.WriteInt32(wayPtr, 4, int32 offsetFlags)
            Marshal.WriteInt64(wayPtr, 8, entryAddr)
            let nextCursor = (cursor + PicWaySize) &&& ((PicWays * PicWaySize) - 1)
            Marshal.WriteInt32(sitePtr, PicCursorOffset, nextCursor)
        match resolveInternal shapeId selectorId arityFlags with
        | NormalHit(envOff, entry) ->
            picNormalFills <- picNormalFills + 1L
            writeWay (uint32 envOff) entry
            PicMissRetry
        | ProxyHop proxyOff ->
            picProxyFills <- picProxyFills + 1L
            writeWay (uint32 proxyOff ||| PicWayProxyBit) 0L
            PicMissRetry
        | SlowDispatch _ ->
            picSlowFills <- picSlowFills + 1L
            writeWay PicWaySlowBit 0L
            PicMissSlow
        | MissingMethod ->
            PicMissNotFound
        | ArityMismatch ->
            PicMissArity

    let handleInternExtendShape (heapBase: int64) (templateId64: int64) (parentsRef64: int64) : int64 =
        let templateId = int templateId64
        let parentsRef = uint32 parentsRef64
        let writeSlots (sid: int) =
            pendingExtendShapeId <- sid
            let slotCount = shapes.[sid].ObjectSlotCount
            Marshal.WriteInt64(nativeint (heapBase + int64 PicStatusContextDisp), int64 slotCount)
            mkSmi (int64 sid)
        if parentsRef = 0u || (parentsRef &&& 7u) <> 0u then
            writeSlots templates.[templateId].StaticShapeId
        else
            let parentsAddr = heapBase + int64 parentsRef
            let len = Marshal.ReadInt32(nativeint (parentsAddr + BlockLengthOffset))
            let parentShapeIds = Array.zeroCreate<int> len
            for i = 0 to len - 1 do
                let pRef = uint32 (Marshal.ReadInt32(nativeint (parentsAddr + BlockDataOffset + int64 (i * 4))))
                let pAddr = heapBase + int64 pRef
                // Classify parent object shape ID
                let hdr = uint32 (Marshal.ReadInt32(nativeint pAddr))
                let tag = int64 (hdr &&& 0xFFu)
                if tag = SlotsBlockTag then
                    let sSmi = int64 (Marshal.ReadInt32(nativeint (pAddr + int64 ObjShapeIdOffset)))
                    parentShapeIds.[i] <- int (decodeSmi sSmi)
                else
                    parentShapeIds.[i] <- ShapeInvalid
            let key = shapeKey templateId parentShapeIds
            match shapeCache.TryGetValue key with
            | true, sid -> writeSlots sid
            | false, _ ->
                let sid = shapes.Count
                let entry = buildShapeEntry sid templates.[templateId] parentShapeIds
                shapes.Add entry
                shapeCache.[key] <- sid
                writeSlots sid

    do
        // Reserve shape IDs 0..ShapeUserStart-1 for invalid & built-in/primitive shapes.
        for i = 0 to ShapeUserStart - 1 do
            shapes.Add (makeEmptyPlaceholder i)

        // Pre-intern core selectors used by syntax lowering and standard protocols.
        for sel in [
            "call"; "=="; "+"; "-"; "*"; "/"; "//"; "%"; "<"; "<="; ">"; ">="
            "&"; "|"; "^"; "<<"; ">>"; "[]"; "[]="; "size"; "push"; "iterate"
            "visit"; "has"; "delete"; "get"; "bind"; "name"; "setter"; "args"
            "read"; "write"; "codePointAt"; "slice"; "~"; "toString"; "!"
            "unsigned"; "signed"; "utf8"; "hash"
        ] do
            ignore (internSelectorRaw sel)

        let md = PicMissDelegate(fun s p sel a -> handlePicMiss s p sel a)
        let idel = InternExtendDelegate(fun hb t pr -> handleInternExtendShape hb t pr)
        missDel <- md
        internDel <- idel
        missPin <- GCHandle.Alloc md
        internPin <- GCHandle.Alloc idel

    member _.PicArena = picArena
    member _.PicMissCallbackAddress = int64 (Marshal.GetFunctionPointerForDelegate missDel)
    member _.InternExtendShapeAddress = int64 (Marshal.GetFunctionPointerForDelegate internDel)

    member _.PicMissCalls = picMissCalls
    member _.PicNormalFills = picNormalFills
    member _.PicProxyFills = picProxyFills
    member _.PicSlowFills = picSlowFills
    member _.ShapeCount = shapes.Count
    member _.ShapesReclaimed = shapesReclaimed
    member _.PicWaysCleared = picWaysCleared

    member _.PinShape(sid: int) =
        if sid >= ShapeUserStart && sid < shapes.Count then
            pinnedShapes.Add sid |> ignore

    member _.UnpinShape(sid: int) =
        pinnedShapes.Remove sid |> ignore

    member _.ClearPendingExtendShape() =
        pendingExtendShapeId <- -1

    member _.IsShapeDead(sid: int) =
        deadShapes.Contains sid

    /// Reclaim user shapes unreachable from live heap objects, pinned shapes,
    /// and transitive parent chains, and weakly clear matching PIC ways.
    member _.SweepDeadShapes(liveHeapShapes: HashSet<int>) : int =
        let reachable = HashSet<int>()
        let work = Stack<int>()
        let mark sid =
            if sid >= 0 && sid < shapes.Count && not (deadShapes.Contains sid) && reachable.Add sid then
                work.Push sid
        for sid = 0 to min (ShapeUserStart - 1) (shapes.Count - 1) do
            mark sid
        for sid in liveHeapShapes do
            mark sid
        for sid in pinnedShapes do
            mark sid
        if pendingExtendShapeId >= ShapeUserStart then
            mark pendingExtendShapeId
        while work.Count > 0 do
            let sid = work.Pop()
            let entry = shapes.[sid]
            for pid in entry.ParentShapeIds do
                mark pid
        let newlyDead = HashSet<int>()
        for sid = ShapeUserStart to shapes.Count - 1 do
            if not (deadShapes.Contains sid) && not (reachable.Contains sid) then
                let entry = shapes.[sid]
                if entry.TemplateId >= 0 then
                    shapeCache.Remove(shapeKey entry.TemplateId entry.ParentShapeIds) |> ignore
                shapes.[sid] <- makeEmptyPlaceholder sid
                deadShapes.Add sid |> ignore
                newlyDead.Add sid |> ignore
        if newlyDead.Count > 0 then
            shapesReclaimed <- shapesReclaimed + int64 newlyDead.Count
            picWaysCleared <- picWaysCleared + int64 (picArena.ClearDeadShapes newlyDead)
        newlyDead.Count

    member _.ResetPicStats() =
        picMissCalls <- 0L
        picNormalFills <- 0L
        picProxyFills <- 0L
        picSlowFills <- 0L

    member _.InternSelector(name: string) : int = internSelectorRaw name
    member _.SelectorName(id: int) : string =
        if id > 0 && id <= idToSelector.Count then idToSelector.[id - 1]
        else sprintf "<sel:%d>" id

    member _.InternSymbol(name: string) : int =
        match symbolToId.TryGetValue name with
        | true, id -> id
        | false, _ ->
            let id = idToSymbol.Count + 1
            idToSymbol.Add name
            symbolToId.[name] <- id
            id

    member _.SymbolName(id: int) : string =
        if id > 0 && id <= idToSymbol.Count then idToSymbol.[id - 1]
        else ""

    member _.RegisterTemplate(envSize: int, hasProxy: bool, isInterceptor: bool, methods: TemplateMethod[], fallback: (string * int64 ref) option) : TemplateDef =
        let tid = templates.Count
        let tmpl =
            { TemplateId = tid
              EnvSize = envSize
              HasProxy = hasProxy
              IsInterceptor = isInterceptor
              Methods = methods
              Fallback = fallback
              InterceptorEntry = 0L
              StaticShapeId = -1 }
        templates.Add tmpl
        // Automatically intern its standalone (no-parent) shape for user objects.
        let sid = shapes.Count
        let entry = buildShapeEntry sid tmpl [||]
        shapes.Add entry
        shapeCache.[shapeKey tid [||]] <- sid
        tmpl.StaticShapeId <- sid
        tmpl

    /// Register a template at a reserved built-in shape ID (ShapeInt..ShapeExitToken).
    member _.RegisterBuiltinShape(shapeId: int, methods: TemplateMethod[]) : TemplateDef =
        if shapeId <= 0 || shapeId >= ShapeUserStart then
            invalidArg (nameof shapeId) "Must be a reserved built-in shape ID"
        let tid = templates.Count
        let tmpl =
            { TemplateId = tid
              EnvSize = 0
              HasProxy = false
              IsInterceptor = false
              Methods = methods
              Fallback = None
              InterceptorEntry = 0L
              StaticShapeId = shapeId }
        templates.Add tmpl
        shapes.[shapeId] <- buildShapeEntry shapeId tmpl [||]
        shapeCache.[shapeKey tid [||]] <- shapeId
        tmpl

    member _.GetTemplate(tid: int) = templates.[tid]
    member _.GetShape(sid: int) = shapes.[sid]
    member _.SelectorCount = idToSelector.Count
    member _.TemplateCount = templates.Count

    member _.InternExtendShape(templateId: int, parentShapeIds: int[]) : int =
        let key = shapeKey templateId parentShapeIds
        match shapeCache.TryGetValue key with
        | true, sid -> sid
        | false, _ ->
            let sid = shapes.Count
            let entry = buildShapeEntry sid templates.[templateId] parentShapeIds
            shapes.Add entry
            shapeCache.[key] <- sid
            sid

    member _.Resolve(shapeId: int, selectorId: int, arityFlags: uint32) : ResolveResult =
        resolveInternal shapeId selectorId arityFlags

    /// Bind compiled native method entry addresses after `jit.WriteCodeWithSites`.
    member _.PatchTemplateEntries(baseAddr: int64, labels: Map<string, int>) =
        for tmpl in templates do
            for m in tmpl.Methods do
                match Map.tryFind m.LiftedName labels with
                | Some off -> m.EntryAddr <- baseAddr + int64 off
                | None -> ()
            match tmpl.Fallback with
            | Some (fbName, fbRef) ->
                match Map.tryFind fbName labels with
                | Some off -> fbRef.Value <- baseAddr + int64 off
                | None -> ()
            | None -> ()

    /// Bind a single builtin method entry address directly.
    member _.SetMethodEntry(shapeId: int, selectorName: string, isSetter: bool, entryAddr: int64) =
        let selId = internSelectorRaw selectorName
        let s = shapes.[shapeId]
        let tmpl = templates.[s.TemplateId]
        for m in tmpl.Methods do
            if m.SelectorId = selId && arityIsSetter m.ArityFlags = isSetter then
                m.EntryAddr <- entryAddr

    /// Lookup exact method info for slow dispatch (rest params, fallback, interceptor).
    member _.TryFindSlowTarget(shapeId: int, selectorId: int, arityFlags: uint32) : Choice<int * uint32 * int64, int * int64, int * int64, int> =
        // Choice1Of4: (layerIdx, methodArityFlags, entryAddr) for normal/rest method
        // Choice2Of4: (layerIdx, fallbackEntryAddr) for case...else fallback
        // Choice3Of4: (layerIdx, interceptorEnvOffset) for messages(handle) interceptor
        // Choice4Of4: error (-1 missing, -2 arity)
        if shapeId <= 0 || shapeId >= shapes.Count || deadShapes.Contains shapeId || shapes.[shapeId].TemplateId < 0 then Choice4Of4 -1
        else
            let s = shapes.[shapeId]
            let isSetter = arityIsSetter arityFlags
            let mutable res : Choice<int * uint32 * int64, int * int64, int * int64, int> option = None
            let mutable i = 0
            while i < s.Layers.Length && res.IsNone do
                let l = s.Layers.[i]
                match lookupMethodInTemplate l.Template selectorId arityFlags with
                | ValueSome (struct (m, arityOk)) ->
                    if not arityOk then
                        res <- Some (Choice4Of4 -2)
                    else
                        res <- Some (Choice1Of4 (l.LayerIndex, m.ArityFlags, m.EntryAddr))
                | ValueNone ->
                    if l.Template.IsInterceptor then
                        res <- Some (Choice3Of4 (l.LayerIndex, int64 (layerEnvOffset l.LayerIndex)))
                    elif not isSetter && l.Template.Fallback.IsSome then
                        let (_, fbRef) = l.Template.Fallback.Value
                        res <- Some (Choice2Of4 (l.LayerIndex, fbRef.Value))
                i <- i + 1
            defaultArg res (Choice4Of4 -1)

    interface IDisposable with
        member _.Dispose() =
            if not disposed then
                disposed <- true
                if missPin.IsAllocated then missPin.Free()
                if internPin.IsAllocated then internPin.Free()
                (picArena :> IDisposable).Dispose()
