/// Symmetric Continuation Tiering Core (Wave 31B)
///
/// Provides the shared transfer-site registry, thread-safe active-packet GC root
/// stack, pinned 2-register native trampoline `rbt_tier_transfer(siteId, packetPtr)`,
/// and stack-safe syntactic CPS combinators:
///   - `freeVarsCps`: deterministic left-to-right ordered FV(e)
///   - `prependPacketUnpack` / `makeResidualFunDef`: Γ = ∅ residual wrapper
///   - `liftLoopContinuation`: syntactic FV-based OSR-in lift of a OneShot `CpsLetCont`
///   - `inlineCalleeBeta`: stack-safe α-renaming β-reduction inlining (1 physical frame)
module Js.IR.TierTransferCore

#nowarn "9"

open System
open System.Collections.Generic
open System.Runtime.InteropServices
open System.Threading
open Microsoft.FSharp.NativeInterop
open Js.IR.Types
open Js.IR.Ident
open Js.IR.CpsConvert

// ============================================================================
// Types
// ============================================================================

type TransferDirection =
    | OsrUp
    | DeoptDown

type SlotAdjustment =
    | KeepRaw
    /// Raw int64 -> tagged Smi if in [-2^28, 2^28 - 1], else GC-safe HeapNumber(float v).
    | BoxJsInt
    /// Raw IEEE-754 float64 bits -> GC-safe HeapNumber.
    | BoxFloat64
    /// Raw bool (0 / non-zero) -> Tag.False (4L) / Tag.True (5L).
    | BoxBool
    /// Tagged Smi or exact-integer HeapNumber -> raw int64 (fails to FallbackSiteId on mismatch).
    | UnboxJsInt
    /// Tagged Smi or HeapNumber -> raw IEEE-754 float64 bits (fails to FallbackSiteId on mismatch).
    | UnboxJsFloat64
    /// Tagged JS bool (Tag.False / Tag.True) -> raw 0L / 1L (fails to FallbackSiteId on mismatch).
    | UnboxJsBool

type PacketSlot = {
    Name: Ident
    SourceKind: ValueKind
    TargetKind: ValueKind
    BoxMode: SlotAdjustment
}

type TransferSite = {
    SiteId: int
    Direction: TransferDirection
    Slots: PacketSlot[]
    ResidualBuilder: unit -> CpsFunDef
    OnTransfer: (int -> int64 -> unit) option
    AdaptPacket: (PacketSlot[] -> int64 -> unit) option
    CompileResidual: (CpsFunDef -> int64) option
    FallbackSiteId: int option
    mutable CompiledAddr: int64
    mutable HitCount: int64
}

// ============================================================================
// Transfer packet buffer & site registry
// ============================================================================

[<Literal>]
let MaxPacketSlots = 256

let private packetBufferBytes = unativeint (MaxPacketSlots * 8)
let private packetBufferLock = obj ()
let mutable private packetBufferMem : nativeint = 0n

/// Lazily allocate and return the pinned 2048-byte transfer packet buffer address.
let packetBufferAddress () : int64 =
    let cur = Volatile.Read(&packetBufferMem)
    if cur <> 0n then int64 cur
    else
        lock packetBufferLock (fun () ->
            if packetBufferMem = 0n then
                let ptr = NativeMemory.AllocZeroed(packetBufferBytes)
                packetBufferMem <- NativePtr.toNativeInt (NativePtr.ofVoidPtr<byte> ptr)
            int64 packetBufferMem)

let private siteLock = obj ()
let private sites = Dictionary<int, TransferSite>()
let private compileLocks = Dictionary<int, obj>()
let mutable private nextSiteId = 1

/// Allocate a fresh globally unique transfer-site id.
let allocSiteId () : int =
    Interlocked.Increment(&nextSiteId)

/// Register (or replace) a transfer site and return its SiteId.
let registerSite (site: TransferSite) : int =
    lock siteLock (fun () ->
        sites.[site.SiteId] <- site
        if not (compileLocks.ContainsKey site.SiteId) then
            compileLocks.[site.SiteId] <- obj ()
        site.SiteId)

let tryGetSite (siteId: int) : TransferSite option =
    lock siteLock (fun () ->
        match sites.TryGetValue siteId with
        | true, s -> Some s
        | false, _ -> None)

let unregisterSite (siteId: int) : unit =
    lock siteLock (fun () ->
        sites.Remove siteId |> ignore
        compileLocks.Remove siteId |> ignore)

let clearSitesForTesting () : unit =
    lock siteLock (fun () ->
        sites.Clear()
        compileLocks.Clear())

let private getCompileLock (siteId: int) : obj =
    lock siteLock (fun () ->
        match compileLocks.TryGetValue siteId with
        | true, lk -> lk
        | false, _ ->
            let lk = obj ()
            compileLocks.[siteId] <- lk
            lk)

/// Default residual compiler installed by the host (e.g. `TierTransferRuntime.withJitResidualCompiler`).
let mutable defaultResidualCompiler : (CpsFunDef -> int64) option = None

/// Default float64 boxer installed by the host (`rawBits -> tagged HeapNumber ref`).
let mutable defaultFloatBoxer : (int64 -> int64) option = None

/// Default heap-base provider installed by the host (required to inspect HeapNumber payloads during Unbox*).
let mutable defaultHeapBaseProvider : (unit -> int64) option = None

// ============================================================================
// GC-safe active transfer-packet root stack
// ============================================================================

let private activeRootsLocal = new ThreadLocal<Stack<struct (int64 * ValueKind[])>>(fun () -> Stack())

/// Visit every GC-traceable slot (`Value` or `Ref`) in all active transfer packets on this thread.
let visitActiveRoots (rewriteRoot64: int64 -> unit) : unit =
    if activeRootsLocal.IsValueCreated then
        let st = activeRootsLocal.Value
        if st.Count > 0 then
            for struct (pktPtr, slotKinds) in st do
                for i = 0 to slotKinds.Length - 1 do
                    let k = slotKinds.[i]
                    if k = ValueKind.Value || k = ValueKind.Ref then
                        rewriteRoot64 (pktPtr + int64 (i * 8))

// ============================================================================
// Two-phase validate-then-mutate packet adapter & pinned 2-register trampoline
// ============================================================================

[<Literal>]
let private SmiMin = -268435456L // -2^28

[<Literal>]
let private SmiMax = 268435455L  //  2^28 - 1

let private tryReadHeapNumberBits (taggedVal: int64) : int64 voption =
    if taggedVal = 0L || (taggedVal &&& Tag.Mask) <> Tag.Heap then ValueNone
    else
        let heapBase =
            match defaultHeapBaseProvider with
            | Some provider -> provider ()
            | None -> failwith "TierTransferCore: defaultHeapBaseProvider is not installed for HeapNumber unboxing"
        let objAddr = nativeint (heapBase + int64 (uint32 taggedVal))
        let hdr = uint32 (Marshal.ReadInt32 objAddr)
        if int64 (hdr &&& 0xFFu) = HeapTag.Number then
            ValueSome (Marshal.ReadInt64 (objAddr + 4n))
        else
            ValueNone

let private tryExactIntFromFloatBits (bits: int64) : int64 voption =
    let f = BitConverter.Int64BitsToDouble bits
    if Double.IsNaN f || Double.IsInfinity f then ValueNone
    elif f < -2147483648.0 || f > 2147483647.0 then ValueNone
    elif Math.Truncate f <> f then ValueNone
    else ValueSome (int64 f)

/// Two-phase validate-then-mutate packet adapter:
///   Phase 1 validates every `Unbox*` slot read-only. If any fails, returns `false`
///           without modifying a single byte in `pktPtr`.
///   Phase 2 applies all boxing/unboxing adjustments in place, updating `slotKinds.[i]`
///           immediately after each slot so any GC triggered while boxing subsequent
///           slots sees accurate rootness.
let private defaultAdaptPacket (slots: PacketSlot[]) (pktPtr: int64) (slotKinds: ValueKind[]) : bool =
    // Phase 1: read-only validation of all Unbox* slots
    let mutable valid = true
    let mutable i = 0
    while valid && i < slots.Length do
        let addr = nativeint (pktPtr + int64 (i * 8))
        let raw = Marshal.ReadInt64 addr
        match slots.[i].BoxMode with
        | KeepRaw | BoxJsInt | BoxFloat64 | BoxBool -> ()
        | UnboxJsInt ->
            if (raw &&& Tag.Mask) = Tag.Smi then ()
            else
                match tryReadHeapNumberBits raw with
                | ValueSome bits ->
                    if (tryExactIntFromFloatBits bits).IsNone then valid <- false
                | ValueNone -> valid <- false
        | UnboxJsFloat64 ->
            if (raw &&& Tag.Mask) = Tag.Smi then ()
            elif (tryReadHeapNumberBits raw).IsNone then valid <- false
        | UnboxJsBool ->
            if raw <> Tag.False && raw <> Tag.True then valid <- false
        i <- i + 1

    if not valid then false
    else
        // Phase 2: mutate in place, keeping slotKinds GC-accurate after each step
        for j = 0 to slots.Length - 1 do
            let slot = slots.[j]
            let addr = nativeint (pktPtr + int64 (j * 8))
            match slot.BoxMode with
            | KeepRaw ->
                slotKinds.[j] <- slot.TargetKind
            | BoxJsInt ->
                let raw = Marshal.ReadInt64 addr
                if raw >= SmiMin && raw <= SmiMax then
                    Marshal.WriteInt64(addr, (raw <<< 3) ||| Tag.Smi)
                else
                    let boxed =
                        match defaultFloatBoxer with
                        | Some boxer -> boxer (BitConverter.DoubleToInt64Bits(float raw))
                        | None -> failwith "TierTransferCore: defaultFloatBoxer is not installed for BoxJsInt overflow"
                    Marshal.WriteInt64(addr, boxed)
                slotKinds.[j] <- ValueKind.Value
            | BoxFloat64 ->
                let rawBits = Marshal.ReadInt64 addr
                let boxed =
                    match defaultFloatBoxer with
                    | Some boxer -> boxer rawBits
                    | None -> failwith "TierTransferCore: defaultFloatBoxer is not installed for BoxFloat64 slot"
                Marshal.WriteInt64(addr, boxed)
                // Update kind immediately so any GC triggered while boxing subsequent slots roots this slot.
                slotKinds.[j] <- ValueKind.Value
            | BoxBool ->
                let raw = Marshal.ReadInt64 addr
                Marshal.WriteInt64(addr, if raw <> 0L then Tag.True else Tag.False)
                slotKinds.[j] <- ValueKind.Value
            | UnboxJsInt ->
                let raw = Marshal.ReadInt64 addr
                let unboxed =
                    if (raw &&& Tag.Mask) = Tag.Smi then raw >>> 3
                    else
                        match tryReadHeapNumberBits raw |> ValueOption.bind tryExactIntFromFloatBits with
                        | ValueSome v -> v
                        | ValueNone -> failwithf "TierTransferCore: UnboxJsInt internal mismatch on slot %d" j
                Marshal.WriteInt64(addr, unboxed)
                slotKinds.[j] <- ValueKind.Int
            | UnboxJsFloat64 ->
                let raw = Marshal.ReadInt64 addr
                let bits =
                    if (raw &&& Tag.Mask) = Tag.Smi then BitConverter.DoubleToInt64Bits(float (raw >>> 3))
                    else
                        match tryReadHeapNumberBits raw with
                        | ValueSome b -> b
                        | ValueNone -> failwithf "TierTransferCore: UnboxJsFloat64 internal mismatch on slot %d" j
                Marshal.WriteInt64(addr, bits)
                slotKinds.[j] <- ValueKind.Int
            | UnboxJsBool ->
                let raw = Marshal.ReadInt64 addr
                Marshal.WriteInt64(addr, if raw = Tag.True then 1L else 0L)
                slotKinds.[j] <- ValueKind.Int
        true

/// Shared 2-register native trampoline: `rbt_tier_transfer(siteId, packetPtr) -> targetNativeAddr`.
let rec rbtTierTransfer (siteId: int64) (packetPtr: int64) : int64 =
    let sid = int siteId
    let site =
        match tryGetSite sid with
        | Some s -> s
        | None -> failwithf "TierTransferCore: unknown transfer site #%d" sid
    Interlocked.Increment(&site.HitCount) |> ignore
    let slotKinds = site.Slots |> Array.map (fun s -> s.SourceKind)
    let roots = activeRootsLocal.Value
    let mutable fallbackTarget : int option = None
    let mutable targetAddr = 0L
    roots.Push(struct (packetPtr, slotKinds))
    try
        match site.OnTransfer with
        | Some cb -> cb sid packetPtr
        | None -> ()
        let adaptOk =
            match site.AdaptPacket with
            | Some adapt ->
                adapt site.Slots packetPtr
                for i = 0 to site.Slots.Length - 1 do
                    slotKinds.[i] <- site.Slots.[i].TargetKind
                true
            | None ->
                defaultAdaptPacket site.Slots packetPtr slotKinds
        if not adaptOk then
            match site.FallbackSiteId with
            | Some fbId -> fallbackTarget <- Some fbId
            | None -> failwithf "TierTransferCore: packet validation failed at site #%d with no FallbackSiteId" sid
        else
            let existing = Volatile.Read(&site.CompiledAddr)
            if existing <> 0L then
                targetAddr <- existing
            else
                let lk = getCompileLock sid
                targetAddr <- lock lk (fun () ->
                    let again = Volatile.Read(&site.CompiledAddr)
                    if again <> 0L then again
                    else
                        let funDef = site.ResidualBuilder ()
                        let compiler =
                            match site.CompileResidual with
                            | Some c -> c
                            | None ->
                                match defaultResidualCompiler with
                                | Some c -> c
                                | None -> failwithf "TierTransferCore: no residual compiler registered for site #%d" sid
                        let addr = compiler funDef
                        if addr = 0L then
                            failwithf "TierTransferCore: residual compiler returned 0 for site #%d" sid
                        Volatile.Write(&site.CompiledAddr, addr)
                        addr)
    finally
        roots.Pop() |> ignore
    match fallbackTarget with
    | Some fbId -> rbtTierTransfer (int64 fbId) packetPtr
    | None -> targetAddr

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private TierTransferDelegate = delegate of int64 * int64 -> int64

let private trampolineDelegate = TierTransferDelegate(fun siteId pktPtr -> rbtTierTransfer siteId pktPtr)
let private trampolinePin = GCHandle.Alloc(trampolineDelegate)
let private trampolinePtr = int64 (Marshal.GetFunctionPointerForDelegate(trampolineDelegate))

/// Address of the pinned `rbt_tier_transfer(siteId, packetPtr) -> nativeAddr` C-ABI trampoline.
let trampolineAddress () : int64 = trampolinePtr

// ============================================================================
// Stack-safe syntactic CPS tiering combinators
// ============================================================================

/// Compute deterministic left-to-right ordered deduplicated free variables of `expr`,
/// excluding continuation names, locally bound variables/params, and `CpsLetRec` function names.
let freeVarsCps (expr: CpsExpr) : Ident list =
    let result = ResizeArray<Ident>()
    let seen = HashSet<Ident>()
    let work = Stack<struct (CpsExpr * Set<Ident>)>()
    let addFree (bound: Set<Ident>) (id: Ident) =
        if not (Set.contains id bound) && seen.Add id then
            result.Add id
    let addVal (bound: Set<Ident>) = function
        | CpsVar id -> addFree bound id
        | CpsConst _ -> ()
    let addVals (bound: Set<Ident>) (vs: CpsValue list) =
        for v in vs do addVal bound v
    let addMany (bound: Set<Ident>) (ids: Ident list) =
        ids |> List.fold (fun s id -> Set.add id s) bound

    work.Push(struct (expr, Set.empty))
    while work.Count > 0 do
        let mutable cur, bound =
            let struct (e, b) = work.Pop()
            e, b
        let mutable spinning = true
        while spinning do
            match cur with
            | CpsLetVal(v, rhs, body) ->
                addVal bound rhs
                bound <- Set.add v bound
                cur <- body
            | CpsLetPrim(v, _, args, body) ->
                addVals bound args
                bound <- Set.add v bound
                cur <- body
            | CpsLetLoad(v, _, _, ptr, body) ->
                addVal bound ptr
                bound <- Set.add v bound
                cur <- body
            | CpsStore(_, ptr, value, body) ->
                addVal bound ptr
                addVal bound value
                cur <- body
            | CpsLetAllocBox(v, initial, body) ->
                addVal bound initial
                bound <- Set.add v bound
                cur <- body
            | CpsLetLoadBox(v, box, body) ->
                addVal bound box
                bound <- Set.add v bound
                cur <- body
            | CpsStoreBox(box, value, body) ->
                addVal bound box
                addVal bound value
                cur <- body
            | CpsLetMakeClosure(v, _, caps, body) ->
                addVals bound caps
                bound <- Set.add v bound
                cur <- body
            | CpsLetEnvGet(v, _, body) ->
                bound <- Set.add v bound
                cur <- body
            | CpsLetJsPropGet(v, obj, _, body) ->
                addVal bound obj
                bound <- Set.add v bound
                cur <- body
            | CpsJsPropSet(obj, _, value, body) ->
                addVal bound obj
                addVal bound value
                cur <- body
            | CpsLetJsPropGetDyn(v, obj, key, body) ->
                addVal bound obj
                addVal bound key
                bound <- Set.add v bound
                cur <- body
            | CpsJsPropSetDyn(obj, key, value, body) ->
                addVal bound obj
                addVal bound key
                addVal bound value
                cur <- body
            | CpsLetJsNewArray(v, elems, body) ->
                addVals bound elems
                bound <- Set.add v bound
                cur <- body
            | CpsLetFuncAddr(v, _, body) ->
                bound <- Set.add v bound
                cur <- body
            | CpsLetICGet(v, obj, _, _, body) ->
                addVal bound obj
                bound <- Set.add v bound
                cur <- body
            | CpsPushCatch(_, body) ->
                cur <- body
            | CpsPopCatch body ->
                cur <- body
            | CpsGuard(cond, _, liveArgs, body) ->
                addVal bound cond
                addVals bound liveArgs
                cur <- body
            | CpsLetCont(_, pars, _, contBody, body) ->
                // Visit body first then contBody? Keep deterministic order: contBody first, then body.
                work.Push(struct (body, bound))
                bound <- addMany bound pars
                cur <- contBody
            | CpsIfTaggedBool(cond, thn, els)
            | CpsIfRawBool(cond, thn, els) ->
                addVal bound cond
                work.Push(struct (els, bound))
                cur <- thn
            | CpsAppCont(_, args) ->
                addVals bound args
                spinning <- false
            | CpsAppFun(_, args, _)
            | CpsAppJsFun(_, args, _) ->
                addVals bound args
                spinning <- false
            | CpsAppFunIndirect(addr, args, _)
            | CpsAppJsFunIndirect(addr, args, _)
            | CpsAppJsClosure(addr, args, _)
            | CpsAppInternalClosure(addr, args, _) ->
                addVal bound addr
                addVals bound args
                spinning <- false
            | CpsTry(body, catches, catchAll) ->
                catchAll |> Option.iter (fun h -> work.Push(struct (h, bound)))
                for _, pars, h in List.rev catches do
                    work.Push(struct (h, addMany bound pars))
                cur <- body
            | CpsThrow(_, payload) ->
                addVals bound payload
                spinning <- false
            | CpsTransfer(_, liveArgs) ->
                addVals bound liveArgs
                spinning <- false
            | CpsLetRec(funs, body) ->
                let bodyBound = funs |> List.fold (fun s f -> Set.add f.Name s) bound
                work.Push(struct (body, bodyBound))
                for f in List.rev funs do
                    work.Push(struct (f.Body, addMany bodyBound f.Params))
                spinning <- false
            | CpsHalt v ->
                addVal bound v
                spinning <- false
    List.ofSeq result

/// Prepend `CpsLetLoad` instructions unpacking `slots.[0..n-1]` from `[pktAddr + i*8]`.
let prependPacketUnpack (pktAddr: int64) (slots: (Ident * ValueKind) list) (body: CpsExpr) : CpsExpr =
    let arr = List.toArray slots
    let mutable acc = body
    for i = arr.Length - 1 downto 0 do
        let id, kind = arr.[i]
        let typedId = Ident.withKind kind id
        acc <- CpsLetLoad(typedId, W64, LoadKind.stated kind, CpsConst (pktAddr + int64 (i * 8)), acc)
    acc

/// Compiled syntactic CPS unbox-guard prologue (zero trampoline call on the hot Smi path):
/// for each `(taggedVar, unboxedIntVar)` in `unboxSpecs`, emits a tag check `tagged & Tag.Mask == Tag.Smi`,
/// guards to `fallbackSiteId` with `rawArgs`, and shifts right by 3 into `unboxedIntVar`.
let prependSmiUnboxGuardPrologue
    (fallbackSiteId: int)
    (rawArgs: Ident list)
    (unboxSpecs: (Ident * Ident) list)
    (body: CpsExpr)
    : CpsExpr =
    let rawVals = rawArgs |> List.map CpsVar
    let mutable acc = body
    let tagSeq = allocSiteId ()
    let arr = List.toArray unboxSpecs
    for i = arr.Length - 1 downto 0 do
        let taggedVar, unboxedIntVar = arr.[i]
        let maskVar = Ident.genStated (sprintf "__smi_mask_%d_%d" tagSeq i) ValueKind.Int
        let okVar = Ident.genStated (sprintf "__smi_ok_%d_%d" tagSeq i) ValueKind.Int
        let unboxedTyped = Ident.withKind ValueKind.Int unboxedIntVar
        acc <-
            CpsLetPrim(maskVar, CpsOp(IAnd W64), [CpsVar taggedVar; CpsConst Tag.Mask],
                CpsLetPrim(okVar, CpsOp(ICmp(W64, Eq)), [CpsVar maskVar; CpsConst Tag.Smi],
                    CpsGuard(CpsVar okVar, fallbackSiteId, rawVals,
                        CpsLetPrim(unboxedTyped, CpsOp(IShr W64), [CpsVar taggedVar; CpsConst 3L],
                            acc))))
    acc

/// Build a 0-param Γ = ∅ residual `CpsFunDef` that unpacks `slots` from the transfer packet buffer
/// and runs `residualBody`.
let makeResidualFunDef
    (siteId: int)
    (resultKind: ValueKind)
    (slots: (Ident * ValueKind) list)
    (residualBody: CpsExpr)
    : CpsFunDef =
    let fnName = Ident.genStated (sprintf "__tier_residual_%d" siteId) resultKind
    let pktAddr = packetBufferAddress ()
    { Name = fnName
      Params = []
      Conv = FunConv.plain
      Body = prependPacketUnpack pktAddr slots residualBody }

/// Syntactic FV-based OSR-in lift of a recursive `OneShot` `CpsLetCont(loopName, loopParams, OneShot, loopBody, _)`
/// found inside `sourceBody` into a standalone 0-param `CpsFunDef` unpacking `allParams` from the packet buffer.
let liftLoopContinuation
    (loopName: Ident)
    (resultKind: ValueKind)
    (sourceBody: CpsExpr)
    : (CpsFunDef * Ident list) option =
    let work = Stack<CpsExpr>()
    work.Push sourceBody
    let mutable found : (Ident list * CpsExpr) option = None
    while found.IsNone && work.Count > 0 do
        match work.Pop() with
        | CpsLetCont(n, pars, OneShot, contBody, body) ->
            if n = loopName then
                found <- Some (pars, contBody)
            else
                work.Push body
                work.Push contBody
        | CpsLetCont(_, _, _, contBody, body) ->
            work.Push body
            work.Push contBody
        | CpsLetVal(_, _, b) | CpsLetPrim(_, _, _, b) | CpsLetLoad(_, _, _, _, b)
        | CpsStore(_, _, _, b) | CpsLetAllocBox(_, _, b) | CpsLetLoadBox(_, _, b)
        | CpsStoreBox(_, _, b) | CpsLetMakeClosure(_, _, _, b) | CpsLetEnvGet(_, _, b)
        | CpsLetJsPropGet(_, _, _, b) | CpsJsPropSet(_, _, _, b)
        | CpsLetJsPropGetDyn(_, _, _, b) | CpsJsPropSetDyn(_, _, _, b)
        | CpsLetJsNewArray(_, _, b) | CpsLetFuncAddr(_, _, b) | CpsLetICGet(_, _, _, _, b)
        | CpsPushCatch(_, b) | CpsPopCatch b | CpsGuard(_, _, _, b) ->
            work.Push b
        | CpsIfRawBool(_, t, f) | CpsIfTaggedBool(_, t, f) ->
            work.Push f; work.Push t
        | CpsTry(b, cs, ca) ->
            ca |> Option.iter work.Push
            for _, _, h in List.rev cs do work.Push h
            work.Push b
        | CpsLetRec(fs, b) ->
            work.Push b
            for f in List.rev fs do work.Push f.Body
        | CpsAppCont _ | CpsAppFun _ | CpsAppFunIndirect _ | CpsAppJsFun _
        | CpsAppJsFunIndirect _ | CpsAppJsClosure _ | CpsAppInternalClosure _
        | CpsThrow _ | CpsTransfer _ | CpsHalt _ -> ()

    match found with
    | None -> None
    | Some (loopParams, loopBody) ->
        let entryExpr =
            CpsLetCont(loopName, loopParams, OneShot, loopBody, CpsAppCont(loopName, loopParams |> List.map CpsVar))
        let fv = freeVarsCps entryExpr
        let paramSet = HashSet<Ident>(loopParams)
        let extraFvs = fv |> List.filter (fun v -> not (paramSet.Contains v))
        let allParams = loopParams @ extraFvs
        // Give outer packet-unpack binders for loopParams fresh Idents so they never
        // shadow/collide with loopName's parameter Idents in LowerToLowIR's flat Vars table.
        let osrTag = allocSiteId ()
        let unpackMap = Dictionary<Ident, Ident>()
        let unpackLoopParams =
            loopParams |> List.mapi (fun idx p ->
                let freshP = Ident.renamed p (sprintf "%s_osr_%d_%d" (Ident.name p) osrTag idx) Ident.Gen
                unpackMap.[p] <- freshP
                freshP)
        let entryExprWithFreshInit =
            CpsLetCont(loopName, loopParams, OneShot, loopBody,
                CpsAppCont(loopName, unpackLoopParams |> List.map CpsVar))
        let slots =
            (unpackLoopParams @ extraFvs)
            |> List.map (fun id -> id, (match id.Kind with ValueSome k -> k | ValueNone -> ValueKind.Value))
        let pktAddr = packetBufferAddress ()
        let fnName = Ident.genStated (sprintf "__osr_lift_%s" (Ident.toLabel loopName)) resultKind
        let funDef =
            { Name = fnName
              Params = []
              Conv = FunConv.plain
              Body = prependPacketUnpack pktAddr slots entryExprWithFreshInit }
        Some (funDef, allParams)

// ============================================================================
// Stack-safe β-reduction inlining (α-renames locals + redirects CpsHalt -> kAfter)
// ============================================================================

type private BetaWorkItem =
    | BetaVisit of expr: CpsExpr * vm: Map<Ident, CpsValue> * cm: Map<Ident, Ident> * first: int
    | BetaFinish of head: CpsExpr * first: int

/// β-reduce `callee(args)` continuing into `kAfter`:
/// stack-safely α-renames all locally bound vars/conts in `callee.Body`, binds
/// `callee.Params` to `args` via `CpsLetVal`, and rewrites every `CpsHalt v` inside
/// `callee.Body` to `CpsAppCont(kAfter, [v])` (single physical frame).
let inlineCalleeBeta (callee: CpsFunDef) (args: CpsValue list) (kAfter: Ident) : CpsExpr =
    if callee.Params.Length <> args.Length then
        failwithf "inlineCalleeBeta: arity mismatch for %s (expected %d, got %d)"
            (Ident.toLabel callee.Name) callee.Params.Length args.Length
    let tag = "beta_" + string (allocSiteId ())
    let mutable freshSeq = 0
    let freshLike (id: Ident) =
        freshSeq <- freshSeq + 1
        Ident.renamed id (sprintf "%s_%s_%d" (Ident.name id) tag freshSeq) Ident.Gen
    let rVal (vm: Map<Ident, CpsValue>) = function
        | CpsVar x ->
            match Map.tryFind x vm with
            | Some v -> v
            | None -> CpsVar x
        | c -> c
    let rVals vm vs = vs |> List.map (rVal vm)
    let rCont (cm: Map<Ident, Ident>) k =
        match Map.tryFind k cm with
        | Some k' -> k'
        | None -> k
    let bindVar (vm: Map<Ident, CpsValue>) (v: Ident) =
        let v' = freshLike v
        v', Map.add v (CpsVar v') vm
    let bindVars (vm: Map<Ident, CpsValue>) (vs: Ident list) =
        let mutable cur = vm
        let out = vs |> List.map (fun v ->
            let v', nxt = bindVar cur v
            cur <- nxt
            v')
        out, cur

    let work = Stack<BetaWorkItem>()
    let results = ResizeArray<CpsExpr>()
    let truncate (n: int) =
        if results.Count > n then results.RemoveRange(n, results.Count - n)

    let pushOne (head: CpsExpr) (body: CpsExpr) vm cm =
        let f0 = results.Count
        work.Push(BetaFinish(head, f0))
        work.Push(BetaVisit(body, vm, cm, f0))

    let initialVm =
        List.fold2 (fun m p a -> Map.add p a m) Map.empty callee.Params args

    work.Push(BetaVisit(callee.Body, initialVm, Map.empty, 0))
    while work.Count > 0 do
        match work.Pop() with
        | BetaVisit(node, vm, cm, _) ->
            let f0 = results.Count
            match node with
            | CpsLetVal(v, value, body) ->
                let v', vm' = bindVar vm v
                pushOne (CpsLetVal(v', rVal vm value, body)) body vm' cm
            | CpsLetPrim(v, prim, pargs, body) ->
                let v', vm' = bindVar vm v
                pushOne (CpsLetPrim(v', prim, rVals vm pargs, body)) body vm' cm
            | CpsLetLoad(v, w, kind, ptr, body) ->
                let v', vm' = bindVar vm v
                pushOne (CpsLetLoad(v', w, kind, rVal vm ptr, body)) body vm' cm
            | CpsStore(w, ptr, value, body) ->
                pushOne (CpsStore(w, rVal vm ptr, rVal vm value, body)) body vm cm
            | CpsLetAllocBox(v, initial, body) ->
                let v', vm' = bindVar vm v
                pushOne (CpsLetAllocBox(v', rVal vm initial, body)) body vm' cm
            | CpsLetLoadBox(v, box, body) ->
                let v', vm' = bindVar vm v
                pushOne (CpsLetLoadBox(v', rVal vm box, body)) body vm' cm
            | CpsStoreBox(box, value, body) ->
                pushOne (CpsStoreBox(rVal vm box, rVal vm value, body)) body vm cm
            | CpsLetMakeClosure(v, fn, caps, body) ->
                let v', vm' = bindVar vm v
                pushOne (CpsLetMakeClosure(v', fn, rVals vm caps, body)) body vm' cm
            | CpsLetEnvGet(v, slot, body) ->
                let v', vm' = bindVar vm v
                pushOne (CpsLetEnvGet(v', slot, body)) body vm' cm
            | CpsLetJsPropGet(v, obj, prop, body) ->
                let v', vm' = bindVar vm v
                pushOne (CpsLetJsPropGet(v', rVal vm obj, prop, body)) body vm' cm
            | CpsJsPropSet(obj, prop, value, body) ->
                pushOne (CpsJsPropSet(rVal vm obj, prop, rVal vm value, body)) body vm cm
            | CpsLetJsPropGetDyn(v, obj, key, body) ->
                let v', vm' = bindVar vm v
                pushOne (CpsLetJsPropGetDyn(v', rVal vm obj, rVal vm key, body)) body vm' cm
            | CpsJsPropSetDyn(obj, key, value, body) ->
                pushOne (CpsJsPropSetDyn(rVal vm obj, rVal vm key, rVal vm value, body)) body vm cm
            | CpsLetJsNewArray(v, elems, body) ->
                let v', vm' = bindVar vm v
                pushOne (CpsLetJsNewArray(v', rVals vm elems, body)) body vm' cm
            | CpsLetFuncAddr(v, fn, body) ->
                let v', vm' = bindVar vm v
                pushOne (CpsLetFuncAddr(v', fn, body)) body vm' cm
            | CpsLetICGet(v, obj, ph, addr, body) ->
                let v', vm' = bindVar vm v
                pushOne (CpsLetICGet(v', rVal vm obj, ph, addr, body)) body vm' cm
            | CpsPushCatch(h, body) ->
                pushOne (CpsPushCatch(rCont cm h, body)) body vm cm
            | CpsPopCatch body ->
                pushOne (CpsPopCatch body) body vm cm
            | CpsGuard(cond, siteId, liveArgs, body) ->
                pushOne (CpsGuard(rVal vm cond, siteId, rVals vm liveArgs, body)) body vm cm
            | CpsLetCont(k, pars, kind, contBody, body) ->
                let k' = freshLike k
                let cm' = Map.add k k' cm
                let pars', vmCont = bindVars vm pars
                let head = CpsLetCont(k', pars', kind, contBody, body)
                work.Push(BetaFinish(head, f0))
                work.Push(BetaVisit(body, vm, cm', f0))
                work.Push(BetaVisit(contBody, vmCont, cm', f0))
            | CpsIfTaggedBool(cond, thn, els) ->
                let head = CpsIfTaggedBool(rVal vm cond, thn, els)
                work.Push(BetaFinish(head, f0))
                work.Push(BetaVisit(els, vm, cm, f0))
                work.Push(BetaVisit(thn, vm, cm, f0))
            | CpsIfRawBool(cond, thn, els) ->
                let head = CpsIfRawBool(rVal vm cond, thn, els)
                work.Push(BetaFinish(head, f0))
                work.Push(BetaVisit(els, vm, cm, f0))
                work.Push(BetaVisit(thn, vm, cm, f0))
            | CpsTry(body, catches, catchAll) ->
                let catchesRenamed =
                    catches |> List.map (fun (t, ps, h) ->
                        let ps', vmH = bindVars vm ps
                        t, ps', h, vmH)
                let head = CpsTry(body, catchesRenamed |> List.map (fun (t, ps', h, _) -> t, ps', h), catchAll)
                work.Push(BetaFinish(head, f0))
                catchAll |> Option.iter (fun h -> work.Push(BetaVisit(h, vm, cm, f0)))
                for _, _, h, vmH in List.rev catchesRenamed do
                    work.Push(BetaVisit(h, vmH, cm, f0))
                work.Push(BetaVisit(body, vm, cm, f0))
            | CpsLetRec(funs, body) ->
                let fnames = funs |> List.map _.Name
                let fnames', vmBody = bindVars vm fnames
                let funsInfo =
                    List.map2 (fun (f: CpsFunDef) fn' ->
                        let ps', vmF = bindVars vmBody f.Params
                        { f with Name = fn'; Params = ps' }, f.Body, vmF) funs fnames'
                let head = CpsLetRec(funsInfo |> List.map (fun (f', _, _) -> f'), body)
                work.Push(BetaFinish(head, f0))
                work.Push(BetaVisit(body, vmBody, cm, f0))
                for _, fbody, vmF in List.rev funsInfo do
                    work.Push(BetaVisit(fbody, vmF, cm, f0))
            | CpsAppCont(k, cargs) ->
                results.Add(CpsAppCont(rCont cm k, rVals vm cargs))
            | CpsAppFun(fn, fargs, k) ->
                results.Add(CpsAppFun(fn, rVals vm fargs, rCont cm k))
            | CpsAppFunIndirect(addr, fargs, k) ->
                results.Add(CpsAppFunIndirect(rVal vm addr, rVals vm fargs, rCont cm k))
            | CpsAppJsFun(fn, fargs, k) ->
                results.Add(CpsAppJsFun(fn, rVals vm fargs, rCont cm k))
            | CpsAppJsFunIndirect(addr, fargs, k) ->
                results.Add(CpsAppJsFunIndirect(rVal vm addr, rVals vm fargs, rCont cm k))
            | CpsAppJsClosure(clo, fargs, k) ->
                results.Add(CpsAppJsClosure(rVal vm clo, rVals vm fargs, rCont cm k))
            | CpsAppInternalClosure(clo, fargs, k) ->
                results.Add(CpsAppInternalClosure(rVal vm clo, rVals vm fargs, rCont cm k))
            | CpsThrow(t, payload) ->
                results.Add(CpsThrow(t, rVals vm payload))
            | CpsTransfer(siteId, liveArgs) ->
                results.Add(CpsTransfer(siteId, rVals vm liveArgs))
            | CpsHalt v ->
                results.Add(CpsAppCont(kAfter, [rVal vm v]))
        | BetaFinish(head, first) ->
            let mutable cursor = first
            let next () =
                let c = results.[cursor]
                cursor <- cursor + 1
                c
            let rebuilt =
                match head with
                | CpsLetVal(v, value, _) -> CpsLetVal(v, value, next ())
                | CpsLetPrim(v, prim, pargs, _) -> CpsLetPrim(v, prim, pargs, next ())
                | CpsLetLoad(v, w, kind, ptr, _) -> CpsLetLoad(v, w, kind, ptr, next ())
                | CpsStore(w, ptr, value, _) -> CpsStore(w, ptr, value, next ())
                | CpsLetAllocBox(v, initial, _) -> CpsLetAllocBox(v, initial, next ())
                | CpsLetLoadBox(v, box, _) -> CpsLetLoadBox(v, box, next ())
                | CpsStoreBox(box, value, _) -> CpsStoreBox(box, value, next ())
                | CpsLetMakeClosure(v, fn, caps, _) -> CpsLetMakeClosure(v, fn, caps, next ())
                | CpsLetEnvGet(v, slot, _) -> CpsLetEnvGet(v, slot, next ())
                | CpsLetJsPropGet(v, obj, prop, _) -> CpsLetJsPropGet(v, obj, prop, next ())
                | CpsJsPropSet(obj, prop, value, _) -> CpsJsPropSet(obj, prop, value, next ())
                | CpsLetJsPropGetDyn(v, obj, key, _) -> CpsLetJsPropGetDyn(v, obj, key, next ())
                | CpsJsPropSetDyn(obj, key, value, _) -> CpsJsPropSetDyn(obj, key, value, next ())
                | CpsLetJsNewArray(v, elems, _) -> CpsLetJsNewArray(v, elems, next ())
                | CpsLetFuncAddr(v, fn, _) -> CpsLetFuncAddr(v, fn, next ())
                | CpsLetICGet(v, obj, ph, addr, _) -> CpsLetICGet(v, obj, ph, addr, next ())
                | CpsPushCatch(h, _) -> CpsPushCatch(h, next ())
                | CpsPopCatch _ -> CpsPopCatch(next ())
                | CpsGuard(cond, siteId, liveArgs, _) -> CpsGuard(cond, siteId, liveArgs, next ())
                | CpsLetCont(k, pars, kind, _, _) ->
                    let cb = next ()
                    let b = next ()
                    CpsLetCont(k, pars, kind, cb, b)
                | CpsIfTaggedBool(cond, _, _) ->
                    let t = next ()
                    let e = next ()
                    CpsIfTaggedBool(cond, t, e)
                | CpsIfRawBool(cond, _, _) ->
                    let t = next ()
                    let e = next ()
                    CpsIfRawBool(cond, t, e)
                | CpsTry(_, catches, catchAll) ->
                    let b = next ()
                    let cs = catches |> List.map (fun (t, ps, _) -> t, ps, next ())
                    let ca = catchAll |> Option.map (fun _ -> next ())
                    CpsTry(b, cs, ca)
                | CpsLetRec(funs, _) ->
                    let fs = funs |> List.map (fun f -> { f with Body = next () })
                    let b = next ()
                    CpsLetRec(fs, b)
                | other -> other
            truncate first
            results.Add rebuilt
    results.[0]
