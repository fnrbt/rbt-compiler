module OsBench

// ============================================================================
// RBT-OS Native F# Compiler Benchmark Suite (benchmarks/os-bench/OsBench.fs)
//
// Self-contained, deterministic native F# kernels mirroring RBT-OS's hottest
// OS/service/driver/DBT patterns — specifically designed to track:
//   - Unboxed tuples (eliminating heap allocs for multi-value returns)
//   - Unboxed (tag, value) discriminated unions (Option, Result, ActorStep,
//     PollOutcome, CapReply, DbtInstr)
//   - Whole-program optimizations & [<InlineIfLambda>] bracket inlining
//   - Tight OS/graphics/buffer/DBT loop codegen & .text size
//
// Output layout written into `outBuf` (32 x int64 words, 4 words per bench):
//   word [b*4 + 0] = elapsed TSC cycles
//   word [b*4 + 1] = nursery bytes allocated (approximate, accounts for GC flips)
//   word [b*4 + 2] = GC collections during timed region
//   word [b*4 + 3] = deterministic checksum (prevents DCE)
//   word [24]      = iterations per bench (for benches 0..2, 5)
//   word [25]      = pixel/byte ops for benches 3..4
// ============================================================================

type CompilerIntrinsicAttribute(name: string) =
    inherit System.Attribute()
    member _.Name = name

[<CompilerIntrinsic("cpu_rdtsc")>]
let rdtsc () : int64 = 0L

[<CompilerIntrinsic("ctx_read64")>]
let ctxRead64 (_off: int) : int64 = 0L

[<CompilerIntrinsic("ptr_read8")>]
let ptrRd8 (_addr: int64) : int = 0

[<CompilerIntrinsic("ptr_write8")>]
let ptrWr8 (_addr: int64) (_v: int) : unit = ()

[<CompilerIntrinsic("ptr_read32")>]
let ptrRd32 (_addr: int64) : int = 0

[<CompilerIntrinsic("ptr_write32")>]
let ptrWr32 (_addr: int64) (_v: int) : unit = ()

[<CompilerIntrinsic("ptr_write64")>]
let ptrWr64 (_addr: int64) (_v: int64) : unit = ()

// R14 runtime context offsets (RuntimeContextLayout / NativeHostLayout):
//   0   = Context.AllocPtr (absolute nursery bump pointer)
//   8   = Context.AllocEnd (absolute nursery limit)
//  -24  = NativeHost.GcCount (monotone collection count)
let inline private readAllocPtr () : int64 = ctxRead64 0
let inline private readAllocEnd () : int64 = ctxRead64 8
let inline private readGcCount () : int64 = ctxRead64 -24

// ============================================================================
// Benchmark 0: CML Actor + ActorStep DU + Option Poll + State Tuple
// Mirrors os/actor.fs (`Actor.run`) hot dispatch loop.
// ============================================================================
type ActorStep<'S> =
    | Continue of 'S
    | Stop

type PollEvt =
    | EvMsg of int
    | EvTick
    | EvNone

let private pollSource (i: int) (acc: int64) : PollEvt option =
    let m = i &&& 7
    if m = 0 then Some EvTick
    elif m = 7 then None
    else Some (EvMsg (int (acc &&& 255L) + m))

let private stepActor (state: int64 * int) (ev: PollEvt option) : ActorStep<int64 * int> =
    let (acc, ticks) = state
    match ev with
    | None -> Continue (acc + 1L, ticks)
    | Some EvTick -> Continue (acc ^^^ 0x9E3779B9L, ticks + 1)
    | Some (EvMsg v) ->
        let nextAcc = ((acc * 33L) + int64 v) &&& 0x7FFFFFFFL
        Continue (nextAcc, ticks)

let private benchActorCmlDu (iters: int) : int64 =
    let mutable state = (17L, 0)
    let mutable i = 0
    while i < iters do
        let ev = pollSource i (fst state)
        match stepActor state ev with
        | Continue next -> state <- next
        | Stop -> i <- iters
        i <- i + 1
    let (acc, ticks) = state
    acc + int64 ticks

// ============================================================================
// Benchmark 1: Typed CapRpc Dispatch (Result<int64 * int, int> + CapReply DU)
// Mirrors os/cap_rpc.fs + PowerContract / CdnStoreContract typed IPC.
// ============================================================================
type CapReply =
    | OkWord of int64
    | OkPair of int64 * int
    | ErrCode of int

let private dispatchCapMethod (methodId: int) (arg0: int64) (arg1: int) : CapReply =
    match methodId with
    | 0 -> OkWord (arg0 + int64 arg1 * 7L)
    | 1 -> OkPair (arg0 ^^^ (int64 arg1 <<< 3), arg1 + 1)
    | 2 ->
        if (arg1 &&& 15) = 15 then ErrCode -11
        else OkWord ((arg0 * 13L + int64 arg1) &&& 0xFFFFFFFFL)
    | _ -> ErrCode -22

let private invokePowerContract (methodId: int) (a0: int64) (a1: int) : Result<int64 * int, int> =
    match dispatchCapMethod methodId a0 a1 with
    | OkWord w -> Ok (w, 1)
    | OkPair (w, n) -> Ok (w, n)
    | ErrCode e -> Error e

let private benchCapRpcResult (iters: int) : int64 =
    let mutable sum = 0L
    let mutable errs = 0
    let mutable i = 0
    while i < iters do
        match invokePowerContract (i &&& 3) (sum + int64 i) (i &&& 31) with
        | Ok (w, tag) -> sum <- (sum + w + int64 tag) &&& 0x7FFFFFFFL
        | Error code -> errs <- errs - code
        i <- i + 1
    sum + int64 errs

// ============================================================================
// Benchmark 2: Lexical Spinlock Bracket HOF ([<InlineIfLambda>]) + PollOutcome
// Mirrors os/sync.fs (`withSpinLock` + `pollSpin` returning `PollOutcome<'T>`).
// ============================================================================
type PollOutcome<'T> =
    | Ready of 'T
    | TimedOut
    | Failed of int

let inline private withFakeLock (cellAddr: int64) ([<InlineIfLambda>] body: unit -> 'T) : 'T =
    let prev = ptrRd32 cellAddr
    ptrWr32 cellAddr (prev + 1)
    let res = body ()
    ptrWr32 cellAddr prev
    res

let inline private pollBounded (limit: int) ([<InlineIfLambda>] probe: int -> 'T option) : PollOutcome<'T> =
    let mutable k = 0
    let mutable found : PollOutcome<'T> = TimedOut
    let mutable doneFlag = false
    while k < limit && not doneFlag do
        match probe k with
        | Some v ->
            found <- Ready v
            doneFlag <- true
        | None -> k <- k + 1
    found

let private benchSyncPollHof (lockCell: int64) (iters: int) : int64 =
    let mutable acc = 0L
    let mutable i = 0
    while i < iters do
        let target = (i &&& 3) + 1
        let outcome =
            withFakeLock lockCell (fun () ->
                pollBounded 5 (fun step ->
                    if step = target then Some (int64 (i + step) * 3L)
                    else None))
        match outcome with
        | Ready v -> acc <- (acc + v) &&& 0x7FFFFFFFL
        | TimedOut -> acc <- acc + 1L
        | Failed e -> acc <- acc + int64 e
        i <- i + 1
    acc

// ============================================================================
// Benchmark 3: Scatter-Gather OwnedBuf Chunk Cursor + Sub Filter + Adler/CRC32
// Mirrors user/sshd/sshd.fs (`OffBufView`) & os/owned_buf.fs hot byte loops.
// ============================================================================
let private benchOwnedBufSgCrc (bufBase: int64) (rounds: int) : int64 =
    // Two 4 KiB scatter-gather chunks (8 KiB total) inside caller's buffer.
    let c0 = bufBase + 1024L
    let c1 = bufBase + 1024L + 4096L
    let chunks = [| c0; c1 |]
    let len = 8192
    let mutable k = 0
    while k < len do
        let ci = k >>> 12
        let wi = k &&& 4095
        ptrWr8 (chunks.[ci] + int64 wi) ((k * 37 + 13) &&& 255)
        k <- k + 1

    let crcTbl = Array.zeroCreate<uint32> 256
    for n = 0 to 255 do
        let mutable c = uint32 n
        for _ = 0 to 7 do
            if (c &&& 1u) <> 0u then c <- 0xEDB88320u ^^^ (c >>> 1)
            else c <- c >>> 1
        crcTbl.[n] <- c

    let mutable total = 0L
    let mutable r = 0
    while r < rounds do
        let mutable crc = 0xFFFFFFFFu
        let mutable s1 = 1u
        let mutable s2 = 0u
        let mutable i = 0
        while i < len do
            let ci = i >>> 12
            let wi = i &&& 4095
            let b = ptrRd8 (chunks.[ci] + int64 wi)
            s1 <- s1 + uint32 b
            if s1 >= 65521u then s1 <- s1 - 65521u
            s2 <- s2 + s1
            if s2 >= 65521u then s2 <- s2 - 65521u
            let idx = int ((crc ^^^ uint32 b) &&& 0xFFu)
            crc <- crcTbl.[idx] ^^^ (crc >>> 8)
            i <- i + 1
        total <- (total * 31L) + int64 (crc ^^^ 0xFFFFFFFFu) + (int64 s2 <<< 16) + int64 s1
        r <- r + 1
    total

// ============================================================================
// Benchmark 4: 2D Compositor Dirty-Rect Tuples + Premultiplied Alpha Blend
// Mirrors services/graphics/gpu_comp.fs + rbt-composit tight pixel/rect math.
// ============================================================================
let private rectIntersect (ax0: int, ay0: int, ax1: int, ay1: int) (bx0: int, by0: int, bx1: int, by1: int) : (int * int * int * int) option =
    let x0 = if ax0 > bx0 then ax0 else bx0
    let y0 = if ay0 > by0 then ay0 else by0
    let x1 = if ax1 < bx1 then ax1 else bx1
    let y1 = if ay1 < by1 then ay1 else by1
    if x0 < x1 && y0 < y1 then Some (x0, y0, x1, y1) else None

let private blendPixel (dst: uint32) (src: uint32) : uint32 =
    let a = src >>> 24
    if a = 0u then dst
    elif a = 255u then src
    else
        let invA = 255u - a
        let r = ((src >>> 16) &&& 0xFFu) + ((((dst >>> 16) &&& 0xFFu) * invA + 127u) / 255u)
        let g = ((src >>> 8) &&& 0xFFu) + ((((dst >>> 8) &&& 0xFFu) * invA + 127u) / 255u)
        let b = (src &&& 0xFFu) + (((dst &&& 0xFFu) * invA + 127u) / 255u)
        let rr = if r > 255u then 255u else r
        let gg = if g > 255u then 255u else g
        let bb = if b > 255u then 255u else b
        0xFF000000u ||| (rr <<< 16) ||| (gg <<< 8) ||| bb

let private benchCompositorBlendRect (bufBase: int64) (rounds: int) : int64 =
    let fb = bufBase + 16384L // 64x64 XRGB = 16 KiB
    let mutable p = 0
    while p < 4096 do
        ptrWr32 (fb + int64 (p * 4)) (0xFF203040 + p)
        p <- p + 1

    let mutable check = 0L
    let mutable r = 0
    while r < rounds do
        let ox = r &&& 7
        let oy = (r >>> 3) &&& 7
        match rectIntersect (0, 0, 64, 64) (ox, oy, ox + 48, oy + 48) with
        | None -> ()
        | Some (x0, y0, x1, y1) ->
            let src = uint32 (0x80000000 ||| ((r * 17 &&& 0xFF) <<< 16) ||| ((r * 31 &&& 0xFF) <<< 8) ||| (r * 7 &&& 0xFF))
            let mutable y = y0
            while y < y1 do
                let rowOff = y * 64
                let mutable x = x0
                while x < x1 do
                    let addr = fb + int64 ((rowOff + x) * 4)
                    let d = uint32 (ptrRd32 addr)
                    let out = blendPixel d src
                    ptrWr32 addr (int out)
                    x <- x + 1
                y <- y + 1
            check <- check ^^^ int64 (ptrRd32 (fb + int64 ((y0 * 64 + x0) * 4)))
        r <- r + 1
    check

// ============================================================================
// Benchmark 5: EL0 x64->ARM64 DBT Decode/Emit Dispatch (Large DU + Tuples)
// Mirrors os/dbt/X64ToArm64.fs instruction decoder & ARM64 emitter dispatch.
// ============================================================================
type DbtInstr =
    | MovRR of int * int
    | AddRI of int * int
    | SubRI of int * int
    | LoadDisp of int * int * int
    | StoreDisp of int * int * int
    | CmpRR of int * int
    | JccRel of int * int
    | CallRel of int
    | PushR of int
    | Ret

let private decodeInstr (pc: int) : DbtInstr * int =
    let op = pc &&& 15
    let r0 = (pc >>> 2) &&& 15
    let r1 = (pc >>> 5) &&& 15
    let imm = (pc * 13) &&& 0xFF
    match op with
    | 0 | 1 -> (MovRR (r0, r1), 3)
    | 2 | 3 -> (AddRI (r0, imm), 4)
    | 4 -> (SubRI (r0, imm), 4)
    | 5 | 6 -> (LoadDisp (r0, r1, imm * 8), 4)
    | 7 | 8 -> (StoreDisp (r0, r1, imm * 8), 4)
    | 9 | 10 -> (CmpRR (r0, r1), 3)
    | 11 | 12 -> (JccRel (op &&& 7, imm - 64), 2)
    | 13 -> (CallRel (imm * 4), 5)
    | 14 -> (PushR r0, 1)
    | _ -> (Ret, 1)

let private emitArm64Word (ins: DbtInstr) : int64 * int =
    match ins with
    | MovRR (d, s) -> (0xAA0003E0L ||| (int64 s <<< 16) ||| int64 d, 1)
    | AddRI (d, imm) -> (0x91000000L ||| (int64 imm <<< 10) ||| (int64 d <<< 5) ||| int64 d, 1)
    | SubRI (d, imm) -> (0xD1000000L ||| (int64 imm <<< 10) ||| (int64 d <<< 5) ||| int64 d, 1)
    | LoadDisp (d, b, off) -> (0xF9400000L ||| (int64 ((off >>> 3) &&& 0xFFF) <<< 10) ||| (int64 b <<< 5) ||| int64 d, 1)
    | StoreDisp (s, b, off) -> (0xF9000000L ||| (int64 ((off >>> 3) &&& 0xFFF) <<< 10) ||| (int64 b <<< 5) ||| int64 s, 1)
    | CmpRR (a, b) -> (0xEB00001FL ||| (int64 b <<< 16) ||| (int64 a <<< 5), 1)
    | JccRel (cc, rel) -> (0x54000000L ||| (int64 (rel &&& 0x7FFFF) <<< 5) ||| int64 cc, 1)
    | CallRel rel -> (0x94000000L ||| int64 (rel &&& 0x3FFFFFF), 2)
    | PushR r -> (0xF81F8FE0L ||| int64 r, 1)
    | Ret -> (0xD65F03C0L, 1)

let private benchDbtDispatch (iters: int) : int64 =
    let mutable pc = 1
    let mutable hash = 0L
    let mutable emitted = 0
    let mutable i = 0
    while i < iters do
        let (ins, len) = decodeInstr pc
        let (word, words) = emitArm64Word ins
        hash <- ((hash <<< 5) ^^^ hash ^^^ word) &&& 0x7FFFFFFFFFFFFFFFL
        emitted <- emitted + words
        pc <- pc + len
        i <- i + 1
    hash ^^^ int64 emitted

// ============================================================================
// Runner: records (cycles, allocBytes, gcDelta, checksum) per benchmark
// ============================================================================
let inline private runMeasured (outBuf: int64) (slot: int) ([<InlineIfLambda>] warmup: unit -> int64) ([<InlineIfLambda>] timed: unit -> int64) : unit =
    let _ = warmup ()
    let gc0 = readGcCount ()
    let ap0 = readAllocPtr ()
    let end0 = readAllocEnd ()
    let t0 = rdtsc ()
    let chk = timed ()
    let t1 = rdtsc ()
    let ap1 = readAllocPtr ()
    let gc1 = readGcCount ()
    let gcDelta = gc1 - gc0
    // Exact bump bytes when no GC occurred; conservative lower bound using
    // semispace span when GC collections occurred during the timed region.
    let allocBytes =
        if gcDelta = 0L then
            if ap1 >= ap0 then ap1 - ap0 else 0L
        else
            let rem0 = if end0 > ap0 then end0 - ap0 else 0L
            rem0 + gcDelta * 524288L
    let baseOff = int64 (slot * 32)
    ptrWr64 (outBuf + baseOff + 0L) (t1 - t0)
    ptrWr64 (outBuf + baseOff + 8L) allocBytes
    ptrWr64 (outBuf + baseOff + 16L) gcDelta
    ptrWr64 (outBuf + baseOff + 24L) chk

let benchMain (outBuf: int64) : int64 =
    let iters = 200000
    let sgRounds = 200
    let compRounds = 120
    let lockCell = outBuf + 512L

    runMeasured outBuf 0 (fun () -> benchActorCmlDu 2000) (fun () -> benchActorCmlDu iters)
    runMeasured outBuf 1 (fun () -> benchCapRpcResult 2000) (fun () -> benchCapRpcResult iters)
    runMeasured outBuf 2 (fun () -> benchSyncPollHof lockCell 2000) (fun () -> benchSyncPollHof lockCell iters)
    runMeasured outBuf 3 (fun () -> benchOwnedBufSgCrc outBuf 4) (fun () -> benchOwnedBufSgCrc outBuf sgRounds)
    runMeasured outBuf 4 (fun () -> benchCompositorBlendRect outBuf 4) (fun () -> benchCompositorBlendRect outBuf compRounds)
    runMeasured outBuf 5 (fun () -> benchDbtDispatch 2000) (fun () -> benchDbtDispatch iters)

    ptrWr64 (outBuf + 24L * 8L) (int64 iters)
    ptrWr64 (outBuf + 25L * 8L) (int64 (sgRounds * 8192))
    ptrWr64 (outBuf + 26L * 8L) (int64 (compRounds * 48 * 48))
    0L
