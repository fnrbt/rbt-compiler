/// The native-host runtime builtins, in QuoteLang (compiled by Js.Runtime.NativeBuiltins):
///
///   rt_gc_collect fp sp     the Cheney collector of the current heap (R14), entered from the
///                           `rt_gc` glue stub. Roots: the context's root words, the linked root
///                           frames of the compiled code (GcRootSpillBase), the host's strong
///                           root table. After the copy it processes the cleaner table: an
///                           entry whose object survived gets the new reference; an entry whose
///                           object died is dropped and its cookie appended to the fired list.
///                           No code runs inside a collection. The permanent area is never moved.
///   gc_collect ()           collect the current heap now (a safepoint: callable from compiled
///                           code), cleaner pass included; returns the live bytes.
///   rt_heap_window_init start total permSrc permBytes cleanerCap rootCount
///                           lay out a heap window in [start, start + total) (start 4 KiB aligned,
///                           memory owned by the caller): host block and context in the first
///                           page, heap base at start + 4096, the permanent area copied from
///                           `permSrc`, the cleaner table, fired list and root table carved from
///                           the end, the two semispaces in between. Returns the context address.
///   rt_copy_graph ref dstCtx moduleRec slotSet
///                           spawn copy (RC.md 9.3): the module record `moduleRec` (0: the current
///                           heap's EmbedderModuleRoot) reduced to the slots of `slotSet` (0: all;
///                           the front end passes a heap-entry root's set through the hidden
///                           argument read by heap_entry_slots);
///                           else the address of { u64 wordCount; u64 bits[wordCount] }, bit i =
///                           module slot i is copied, the rest are 0 in the copy), then the object
///                           graph reachable from `ref` (a reference of the current heap), copied
///                           into the current semispace of the heap of `dstCtx`; the module record
///                           copy becomes dst's EmbedderModuleRoot. Values outside the current
///                           from-space (literal area, statics, raw memory) are not copied
///                           (which must be idle), translating every reference. The source heap
///                           is not modified. Returns the new reference, or 0 when the
///                           destination has no room. Uses the destination's other semispace as
///                           its forwarding table. Adoption: every cleaner entry of the source whose
///                           object was copied is added to the destination's cleaner table (the
///                           copy, same cookie; up to its capacity), so the host can walk the new
///                           entries and adopt the resources they stand for.
///
/// All of them are NoGc: they neither allocate on the heap of the code that calls them nor
/// collect it, so a call is not a safepoint.
module Js.NativeHostBackend.Runtime

open Js.IR.Types
open Js.Runtime.NativeHostLayout
open Js.QuoteLang.QuoteLang
module NB = Js.Runtime.NativeBuiltins
module Ctx = Js.IR.JitConvention.Context

type private RuntimeMarker = class end

/// Marker of the group builtin rt_gc_collect, for calls from other quotations.
[<QuoteBuiltin>]
let rt_gc_collect (framePtr: int64) (stackPtr: int64) : int64 = 0L

/// Host-block "collector error" reason codes (NativeHost.OomReason).
[<Literal>]
let ToSpaceOverflow = 0x101L

[<Literal>]
let UnknownHeapTag = 0x102L

let pack : NB.Pack =
    { Name = "native-host-runtime"
      Define = fun batch ->
        Js.QuoteLang.Compile.registerBuiltinAssembly typeof<RuntimeMarker>.Assembly
        let contextSize = int64 Js.IR.RuntimeContextLayout.ContextSize
        let fromOff = int64 Ctx.YoungFromBase
        let toOff = int64 Ctx.YoungToBase
        let sizeOff = int64 Ctx.YoungSize
        let allocPtrOff = int64 Ctx.AllocPtr
        let allocEndOff = int64 Ctx.AllocEnd
        let heapBaseOff = int64 Ctx.HeapBase
        let youngLimitOff = int64 Ctx.YoungLimit
        let spillBaseOff = int64 Ctx.GcRootSpillBase
        let exnValueOff = int64 Ctx.ExceptionValue
        let embedderStateOff = Js.IR.RuntimeContextLayout.EmbedderStateRoot
        let embedderModuleOff = Js.IR.RuntimeContextLayout.EmbedderModuleRoot
        let gcActive = int64 NativeHost.GcActive
        let gcCount = int64 NativeHost.GcCount
        let liveBytes = int64 NativeHost.LiveBytes
        let cleanerBase = int64 NativeHost.CleanerBase
        let cleanerCount = int64 NativeHost.CleanerCount
        let cleanerCap = int64 NativeHost.CleanerCap
        let firedBase = int64 NativeHost.FiredBase
        let firedCount = int64 NativeHost.FiredCount
        let rootBase = int64 NativeHost.RootBase
        let rootCount = int64 NativeHost.RootCount
        let permStartOff = int64 NativeHost.PermStart
        let permEndOff = int64 NativeHost.PermEnd
        let gcFree = int64 NativeHost.GcFree
        let oomReason = int64 NativeHost.OomReason
        let oomAux = int64 NativeHost.OomAux
        let copyDst = int64 NativeHost.CopyDst
        let copyCap = int64 NativeHost.CopyCap
        let copyModule = int64 NativeHost.CopyModule
        let copySlots = int64 NativeHost.CopySlots
        let magicOff = int64 NativeHost.Magic
        let magic = NativeHost.MagicValue
        let hostSize = int64 NativeHost.Size
        let permOffset = PermanentAreaOffset
        let tagNumber = HeapTag.Number
        let tagString = HeapTag.String
        let tagFunction = HeapTag.Function
        let tagArray = HeapTag.Array
        let tagSymbol = HeapTag.Symbol
        let tagForwarded = HeapTag.Forwarded
        let tagAggregate = HeapTag.FSharpAggregate
        let weakHeader = tagAggregate ||| (Js.QuoteLang.TypedPtr.Offsets.WeakRecordMagic <<< 8)
        let tagSlots = HeapTag.SlotsBlock
        let tagBytes = HeapTag.BytesBlock
        let numberSize = int64 Js.IR.JitConvention.HeapNumber.size
        let toSpaceOverflow = ToSpaceOverflow
        let unknownTag = UnknownHeapTag

        NB.defineGroupNoGc batch <@
            // Size in bytes of the object at absolute address a.
            let rt_gc_size (a: int64) : int64 =
                let hdr = (int64 (load32int a)) &&& 0xFFFFFFFFL
                let tag = hdr &&& 0xFFL
                let mutable n = 8L
                if tag = tagNumber then n <- numberSize
                elif tag = tagString then n <- 4L + (hdr >>> 8) * 2L
                elif tag = tagFunction || tag = tagAggregate then n <- 4L + (hdr >>> 16) * 4L
                elif tag = tagArray then
                    let smallLen = hdr >>> 16
                    if smallLen = 0xFFFFL then
                        n <- 16L + ((int64 (load32int (a + 8L))) &&& 0xFFFFFFFFL) * 4L
                    else
                        let comp = (int64 (load32int (a + 4L))) &&& 0xFFFFFFFFL
                        let mutable cap = smallLen
                        if (comp &&& 7L) = 1L then cap <- comp >>> 3
                        if smallLen > cap then cap <- smallLen
                        n <- 8L + cap * 4L
                elif tag = tagSymbol then
                    let count = hdr >>> 16
                    if count > 1L then n <- 4L + count * 4L
                elif tag = tagSlots then n <- 8L + ((int64 (load32int (a + 4L))) &&& 0xFFFFFFFFL) * 4L
                elif tag = tagBytes then
                    n <- 8L + ((int64 (load32int (a + 4L))) &&& 0xFFFFFFFFL) * ((hdr >>> 8) &&& 0xFFL)
                else
                    let ctx = contextBase ()
                    store64i (ctx + oomReason) unknownTag |> ignore
                    store64i (ctx + oomAux) a |> ignore
                (n + 7L) &&& ~~~7L

            // The new value of a reference word during a collection: unchanged unless it is a
            // reference into from-space, else the reference of the to-space copy.
            // The new value of a reference word: unchanged unless it is a reference into the
            // current from-space. Collecting (CopyDst = 0): the reference of its to-space copy,
            // copied and forwarded on first sight. Copying a graph (CopyDst = the destination
            // context): the reference of its copy in the destination heap, found through the
            // hash table in the destination's to-space (the source is not modified).
            let rt_gc_forward (v: int64) : int64 =
                let ctx = contextBase ()
                let hb = ctx + contextSize
                let fromBase = load64i (ctx + fromOff)
                let fromEnd = fromBase + load64i (ctx + sizeOff)
                let dst = load64i (ctx + copyDst)
                let r = v &&& 0xFFFFFFFFL
                let mutable result = v
                if r <> 0L && (r &&& 7L) = 0L then
                    let a = hb + r
                    if a >= fromBase && a < fromEnd then
                        if dst = 0L then
                            let hdr = (int64 (load32int a)) &&& 0xFFFFFFFFL
                            if (hdr &&& 0xFFL) = tagForwarded then
                                result <- (int64 (load32int (a + 4L))) &&& 0xFFFFFFFFL
                            else
                                let size = rt_gc_size a
                                let free = load64i (ctx + gcFree)
                                let toEnd = load64i (ctx + toOff) + load64i (ctx + sizeOff)
                                if free + size > toEnd then
                                    store64i (ctx + oomReason) toSpaceOverflow |> ignore
                                    store64i (ctx + oomAux) size |> ignore
                                else
                                    let mutable i = 0L
                                    while i < size do
                                        store64i (free + i) (load64i (a + i)) |> ignore
                                        i <- i + 8L
                                    let newRef = free - hb
                                    store32i a (int32 tagForwarded) |> ignore
                                    store32i (a + 4L) (int32 newRef) |> ignore
                                    store64i (ctx + gcFree) (free + size) |> ignore
                                    result <- newRef
                        else
                            let dhb = dst + contextSize
                            let table = load64i (dst + toOff)
                            let cap = load64i (ctx + copyCap)
                            let mutable h = ((r >>> 3) * 0x9E3779B1L) &&& (cap - 1L)
                            let mutable searching = 1L
                            while searching = 1L do
                                let key = (int64 (load32int (table + h * 8L))) &&& 0xFFFFFFFFL
                                if key = r then
                                    result <- (int64 (load32int (table + h * 8L + 4L))) &&& 0xFFFFFFFFL
                                    searching <- 0L
                                elif key = 0L then
                                    searching <- 0L
                                    let size = rt_gc_size a
                                    let free = load64i (ctx + gcFree)
                                    if free + size > load64i (dst + allocEndOff) then
                                        store64i (ctx + oomReason) toSpaceOverflow |> ignore
                                        store64i (ctx + oomAux) size |> ignore
                                        result <- 0L
                                    else
                                        let mutable i = 0L
                                        while i < size do
                                            store64i (free + i) (load64i (a + i)) |> ignore
                                            i <- i + 8L
                                        let newRef = free - dhb
                                        // The module record: only the slots of the slot set.
                                        let slots = load64i (ctx + copySlots)
                                        if r = load64i (ctx + copyModule) && slots <> 0L then
                                            let fields = ((int64 (load32int free) &&& 0xFFFFFFFFL) >>> 16) - 1L
                                            let words = load64i slots
                                            let mutable fi = 0L
                                            while fi < fields do
                                                let wi = fi >>> 6
                                                let mutable keep = 0L
                                                if wi < words then
                                                    keep <- (load64i (slots + 8L + wi * 8L) >>> int32 (fi &&& 63L)) &&& 1L
                                                if keep = 0L then store32i (free + 8L + fi * 4L) 0 |> ignore
                                                fi <- fi + 1L
                                        store32i (table + h * 8L) (int32 r) |> ignore
                                        store32i (table + h * 8L + 4L) (int32 newRef) |> ignore
                                        store64i (ctx + gcFree) (free + size) |> ignore
                                        result <- newRef
                                else
                                    h <- (h + 1L) &&& (cap - 1L)
                result

            let rt_gc_slot32 (addr: int64) : int64 =
                let old = (int64 (load32int addr)) &&& 0xFFFFFFFFL
                let nv = rt_gc_forward old
                if nv <> old then store32i addr (int32 nv) |> ignore
                0L

            let rt_gc_slot64 (addr: int64) : int64 =
                let old = load64i addr
                let nv = rt_gc_forward old
                if nv <> old then store64i addr nv |> ignore
                0L

            // Rewrite the reference slots of the to-space object at a; returns its size.
            let rt_gc_scan (a: int64) : int64 =
                let hdr = (int64 (load32int a)) &&& 0xFFFFFFFFL
                let tag = hdr &&& 0xFFL
                if tag = tagSymbol then
                    let count = hdr >>> 16
                    if count <= 1L then rt_gc_slot32 (a + 4L) |> ignore
                    else
                        rt_gc_slot32 (a + 8L) |> ignore
                        rt_gc_slot32 (a + 12L) |> ignore
                        rt_gc_slot32 (a + 16L) |> ignore
                elif tag = tagFunction then
                    let slots = hdr >>> 16
                    let mutable i = 1L
                    while i < slots do
                        rt_gc_slot32 (a + 4L + i * 4L) |> ignore
                        i <- i + 1L
                elif tag = tagArray then
                    let smallLen = hdr >>> 16
                    if smallLen = 0xFFFFL then
                        let len = (int64 (load32int (a + 4L))) &&& 0xFFFFFFFFL
                        rt_gc_slot32 (a + 12L) |> ignore
                        let mutable i = 0L
                        while i < len do
                            rt_gc_slot32 (a + 16L + i * 4L) |> ignore
                            i <- i + 1L
                    else
                        rt_gc_slot32 (a + 4L) |> ignore
                        let mutable i = 0L
                        while i < smallLen do
                            rt_gc_slot32 (a + 8L + i * 4L) |> ignore
                            i <- i + 1L
                elif tag = tagAggregate then
                    let fieldCount = (hdr >>> 16) - 1L
                    let mask = (int64 (load32int (a + 4L))) &&& 0xFFFFFFFFL
                    let mutable i = 0L
                    while i < fieldCount do
                        if mask = 0xFFFFFFFFL || ((mask >>> int32 i) &&& 1L) <> 0L then
                            rt_gc_slot32 (a + 8L + i * 4L) |> ignore
                        i <- i + 1L
                elif tag = tagSlots then
                    let cap = (int64 (load32int (a + 4L))) &&& 0xFFFFFFFFL
                    let mutable i = 0L
                    while i < cap do
                        rt_gc_slot32 (a + 8L + i * 4L) |> ignore
                        i <- i + 1L
                rt_gc_size a

            // The identity table's weak records use the last field as a collector
            // link. Defer their keys until the Cheney walk has found all strong
            // paths. A graph copy consults the side table, not forwarding headers.
            let rt_gc_scan_graph (start: int64) (dst: int64) =
                let ctx = contextBase ()
                let hb = ctx + contextSize
                let target = if dst = 0L then hb else dst + contextSize
                let mutable weak = 0L
                let mutable scan = start
                while scan < load64i (ctx + gcFree) do
                    if load16i scan = weakHeader then
                        store32i (scan + 4L * load16i (scan + 2L)) (int32 weak) |> ignore
                        weak <- scan - target
                    scan <- scan + rt_gc_scan scan
                let first = load64i (ctx + fromOff)
                let limit = first + load64i (ctx + sizeOff)
                while weak <> 0L do
                    let entry = target + weak
                    let link = entry + 4L * load16i (entry + 2L)
                    weak <- int64 (load32int link) &&& 0xFFFFFFFFL
                    store32i link 0 |> ignore
                    let key = int64 (load32int (entry + 8L)) &&& 0xFFFFFFFFL
                    let a = hb + key
                    if key <> 0L && (key &&& 7L) = 0L && a >= first && a < limit then
                        let mutable next = 0
                        if dst = 0L then
                            if load8i a = tagForwarded then next <- load32int (a + 4L)
                        else
                            let table = load64i (dst + toOff)
                            let mask = load64i (ctx + copyCap) - 1L
                            let mutable h = ((key >>> 3) * 0x9E3779B1L) &&& mask
                            let mutable candidate = int64 (load32int (table + h * 8L)) &&& 0xFFFFFFFFL
                            while candidate <> 0L && candidate <> key do
                                h <- (h + 1L) &&& mask
                                candidate <- int64 (load32int (table + h * 8L)) &&& 0xFFFFFFFFL
                            if candidate = key then next <- load32int (table + h * 8L + 4L)
                        store32i (entry + 8L) next |> ignore
                0L

            let rt_gc_collect (framePtr: int64) (stackPtr: int64) : int64 =
                let ctx = contextBase ()
                if load64i (ctx + gcActive) = 0L then
                    store64i (ctx + gcActive) 1L |> ignore
                    let hb = ctx + contextSize
                    let fromBase = load64i (ctx + fromOff)
                    let toBase = load64i (ctx + toOff)
                    let size = load64i (ctx + sizeOff)
                    let fromEnd = fromBase + size
                    let toStart = if toBase = hb then toBase + 8L else toBase
                    store64i (ctx + gcFree) toStart |> ignore
                    // Context roots.
                    rt_gc_slot64 (ctx + exnValueOff) |> ignore
                    rt_gc_slot64 (ctx + embedderStateOff) |> ignore
                    rt_gc_slot64 (ctx + embedderModuleOff) |> ignore
                    // Root frames of the compiled code: exact bitmaps (-1), argument areas (-2).
                    let mutable node = load64i (ctx + spillBaseOff)
                    while node <> 0L do
                        let kind = load64i (node + 8L)
                        let fp = load64i (node + 16L)
                        if kind = -1L then
                            let baseOffset = load64i (node + 24L)
                            let slotCount = load64i (node + 32L)
                            let wordCount = load64i (node + 40L)
                            let mutable wi = 0L
                            while wi < wordCount do
                                let w = load64i (node + 48L + wi * 8L)
                                let mutable bit = 0L
                                while bit < 64L do
                                    if ((w >>> int32 bit) &&& 1L) <> 0L then
                                        let slotIdx = wi * 64L + bit
                                        if slotIdx < slotCount then
                                            rt_gc_slot64 (fp + baseOffset - slotIdx * 8L) |> ignore
                                    bit <- bit + 1L
                                wi <- wi + 1L
                        elif kind = -2L then
                            let argCount = load64i (node + 24L)
                            rt_gc_slot64 (fp + 16L) |> ignore
                            let mutable i = 0L
                            while i < argCount do
                                rt_gc_slot64 (fp + 32L + i * 8L) |> ignore
                                i <- i + 1L
                        node <- load64i node
                    // The host's strong roots.
                    let roots = load64i (ctx + rootBase)
                    let nRoots = load64i (ctx + rootCount)
                    let mutable ri = 0L
                    while ri < nRoots do
                        rt_gc_slot64 (roots + ri * 8L) |> ignore
                        ri <- ri + 1L
                    // Cheney scan.
                    rt_gc_scan_graph toStart 0L |> ignore
                    // Cleaners: forward the survivors, fire the dead.
                    let table = load64i (ctx + cleanerBase)
                    let n = load64i (ctx + cleanerCount)
                    let fired = load64i (ctx + firedBase)
                    let mutable nf = load64i (ctx + firedCount)
                    let mutable keep = 0L
                    let mutable ci = 0L
                    while ci < n do
                        let e = table + ci * 16L
                        let r = load64i e
                        let cookie = load64i (e + 8L)
                        if r <> 0L then
                            let a = hb + r
                            let mutable live = 1L
                            let mutable nr = r
                            if a >= fromBase && a < fromEnd then
                                if ((int64 (load32int a)) &&& 0xFFL) = tagForwarded then
                                    nr <- (int64 (load32int (a + 4L))) &&& 0xFFFFFFFFL
                                else
                                    live <- 0L
                            if live = 1L then
                                store64i (table + keep * 16L) nr |> ignore
                                store64i (table + keep * 16L + 8L) cookie |> ignore
                                keep <- keep + 1L
                            else
                                store64i (fired + nf * 8L) cookie |> ignore
                                nf <- nf + 1L
                        ci <- ci + 1L
                    store64i (ctx + cleanerCount) keep |> ignore
                    store64i (ctx + firedCount) nf |> ignore
                    // Flip.
                    let free = load64i (ctx + gcFree)
                    store64i (ctx + fromOff) toBase |> ignore
                    store64i (ctx + toOff) fromBase |> ignore
                    store64i (ctx + allocEndOff) (toBase + size) |> ignore
                    store64i (ctx + liveBytes) (free - toStart) |> ignore
                    store64i (ctx + gcCount) (load64i (ctx + gcCount) + 1L) |> ignore
                    store64i (ctx + gcActive) 0L |> ignore
                    // Last: the caller reloads its allocation pointer from here.
                    store64i (ctx + allocPtrOff) free |> ignore
                0L

            // Spawn copy: the graph of `root` into the idle heap `dst`, with the module record
            // `moduleRec` (0: the current heap's EmbedderModuleRoot) reduced to the slots of
            // `slotSet` (0: all). The copy of the module record becomes dst's EmbedderModuleRoot.
            let rt_copy_graph (root: int64) (dst: int64) (moduleRec: int64) (slotSetArg: int64) : int64 =
                let ctx = contextBase ()
                let mutable result = 0L
                let slotSet = slotSetArg
                if load64i (ctx + gcActive) = 0L && load64i (ctx + copyDst) = 0L then
                    // The destination's to-space is the forwarding table: a power of two of
                    // 8-byte entries (source reference, copy reference), zeroed.
                    let table = load64i (dst + toOff)
                    let mutable cap = 1L
                    while cap * 16L <= load64i (dst + sizeOff) do
                        cap <- cap * 2L
                    let mutable z = 0L
                    while z < cap * 8L do
                        store64i (table + z) 0L |> ignore
                        z <- z + 8L
                    let mutable modRef = moduleRec &&& 0xFFFFFFFFL
                    if modRef = 0L then modRef <- load64i (ctx + embedderModuleOff) &&& 0xFFFFFFFFL
                    store64i (ctx + copyCap) cap |> ignore
                    store64i (ctx + copyModule) modRef |> ignore
                    store64i (ctx + copySlots) slotSet |> ignore
                    store64i (ctx + copyDst) dst |> ignore
                    store64i (ctx + oomReason) 0L |> ignore
                    let start = load64i (dst + allocPtrOff)
                    store64i (ctx + gcFree) start |> ignore
                    let newModule = if modRef = 0L then 0L else rt_gc_forward modRef
                    let newRoot = rt_gc_forward root
                    rt_gc_scan_graph start dst |> ignore
                    if load64i (ctx + oomReason) = 0L then
                        store64i (dst + allocPtrOff) (load64i (ctx + gcFree)) |> ignore
                        store64i (dst + embedderModuleOff) newModule |> ignore
                        result <- newRoot
                        // Adoption: a cleaner entry of this heap whose owner was copied gets an
                        // entry in dst for the copy, with the same cookie (dst's table, up to its
                        // capacity). The host walks dst's table to adopt the resources.
                        let src = load64i (ctx + cleanerBase)
                        let n = load64i (ctx + cleanerCount)
                        let dtab = load64i (dst + cleanerBase)
                        let dcap = load64i (dst + cleanerCap)
                        let mutable dn = load64i (dst + cleanerCount)
                        let mutable ci = 0L
                        while ci < n do
                            let r = load64i (src + ci * 16L) &&& 0xFFFFFFFFL
                            if r <> 0L then
                                let mutable h = ((r >>> 3) * 0x9E3779B1L) &&& (cap - 1L)
                                let mutable searching = 1L
                                while searching = 1L do
                                    let key = (int64 (load32int (table + h * 8L))) &&& 0xFFFFFFFFL
                                    if key = r then
                                        searching <- 0L
                                        if dn < dcap then
                                            store64i (dtab + dn * 16L) ((int64 (load32int (table + h * 8L + 4L))) &&& 0xFFFFFFFFL) |> ignore
                                            store64i (dtab + dn * 16L + 8L) (load64i (src + ci * 16L + 8L)) |> ignore
                                            dn <- dn + 1L
                                    elif key = 0L then
                                        searching <- 0L
                                    else
                                        h <- (h + 1L) &&& (cap - 1L)
                            ci <- ci + 1L
                        store64i (dst + cleanerCount) dn |> ignore
                    store64i (ctx + copyDst) 0L |> ignore
                    store64i (ctx + copyModule) 0L |> ignore
                    store64i (ctx + copySlots) 0L |> ignore
                result

            rt_gc_collect
        @>

        // Collect now, from a safe point of compiled code (its roots are linked like at any
        // safepoint call): the collection and the cleaner pass. Returns the live bytes.
        NB.define batch "gc_collect" <@ fun () ->
            rt_gc_collect 0L 0L |> ignore
            load64i (contextBase () + liveBytes)
        @>

        NB.defineNoGc batch "rt_heap_window_init" <@ fun (start: int64) (total: int64) (permSrc: int64) (permBytes: int64) (cap: int64) (nRoots: int64) ->
            let hb = start + 4096L
            let ctx = hb - contextSize
            // Zero the header page and the null word.
            let mutable z = start
            while z < hb + permOffset do
                store64i z 0L |> ignore
                z <- z + 8L
            // Permanent area.
            let permStart = hb + permOffset
            let mutable i = 0L
            while i < permBytes do
                store8i (permStart + i) (load8i (permSrc + i)) |> ignore
                i <- i + 1L
            let permEnd = permStart + ((permBytes + 7L) &&& ~~~7L)
            // Tables at the end of the window.
            let tableBytes = cap * 24L + nRoots * 8L
            let tables = (start + total - tableBytes) &&& ~~~7L
            let mutable t = tables
            while t < start + total do
                store8i t 0L |> ignore
                t <- t + 1L
            let space = ((tables - permEnd) / 2L) &&& ~~~7L
            let spaceA = permEnd
            let spaceB = permEnd + space
            store64i (ctx + allocPtrOff) spaceA |> ignore
            store64i (ctx + allocEndOff) (spaceA + space) |> ignore
            store64i (ctx + heapBaseOff) hb |> ignore
            store64i (ctx + fromOff) spaceA |> ignore
            store64i (ctx + toOff) spaceB |> ignore
            store64i (ctx + sizeOff) space |> ignore
            store64i (ctx + youngLimitOff) (spaceB + space - hb) |> ignore
            store64i (ctx + magicOff) magic |> ignore
            store64i (ctx + cleanerBase) tables |> ignore
            store64i (ctx + cleanerCap) cap |> ignore
            store64i (ctx + firedBase) (tables + cap * 16L) |> ignore
            store64i (ctx + rootBase) (tables + cap * 24L) |> ignore
            store64i (ctx + rootCount) nRoots |> ignore
            store64i (ctx + permStartOff) permStart |> ignore
            store64i (ctx + permEndOff) permEnd |> ignore
            ignore hostSize
            ctx
        @> }

/// The native-host runtime as one relocatable AOT module (module name "native-host-runtime"):
/// exports rt_gc_collect (the collector behind the `rt_gc` stub: Stubs.runtimeModule with
/// Some "rt_gc_collect"), gc_collect, rt_heap_window_init, rt_copy_graph.
let aotModule (options: Js.IR.LowCodeGen.AotCompileOptions) : Js.Asm.AotObject.AotModule =
    NB.compileAotPacksWithRoots [ pack ] None "native-host-runtime" options
