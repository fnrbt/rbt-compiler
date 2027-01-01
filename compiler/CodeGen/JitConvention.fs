/// The JIT's own frame, register and heap-addressing convention.
///
/// This is NOT a native ABI. Inside JIT-compiled code the compiler chooses its
/// own register roles and frame layout. The contracts we owe the outside are:
///   * managed (.NET) -> JIT entry: the native callee-saved registers
///     (`Abi.calleeSaved ()`) survive, the context arrives in `Abi.arg 0`, the
///     result leaves in `Abi.ret ()` (see `managedPreserved`, `entryContext`);
///   * JIT -> native calls: ordinary `Abi` calls (args `Abi.arg i`, result
///     `Abi.ret ()`, aligned SP).
/// Everything else below is our own invention and is the SAME on every target:
/// all roles are abstract registers (`Machine.Reg`), all layouts are stated here
/// once, and every helper is a Masm operation.
///
/// Emitters never write a frame/context/heap displacement themselves: they ask
/// for `Frame.argSlot i`, `Context.mem Context.AllocPtr`, ...
module Js.IR.JitConvention

open Js.Asm.Machine
open Js.Asm.StructuredAsm
open System.Runtime.InteropServices

// ============================================================================
// Register roles (JIT-internal; identical on every target)
// ============================================================================

/// Bump-allocation pointer. Pinned across all JIT code; mirrored back into
/// RuntimeContext.AllocPtr whenever control can escape to managed code (GC,
/// throw-unwind, main-entry return).
let allocPtr = Reg.R12

/// Heap base. Every JS heap reference is a 32-bit offset from this register,
/// and the RuntimeContext sits immediately *below* it, at negative
/// displacements (see `Context`).
let heapBase = Reg.R14

/// Frame pointer and stack pointer.
let framePtr = Reg.FP
let stackPtr = Reg.SP

/// Result register of every JIT -> JIT call (JS functions, internal functions,
/// LowCodeGen/QuoteLang builtins, runtime stubs) on every target. NOT the
/// native return register: on AArch64 `Abi.ret ()` is x0 (= `Abi.arg 0`),
/// while this is abstract R0. Native entry stubs move `result` to `Abi.ret ()`
/// before returning; code after a native call moves `Abi.ret ()` to wherever
/// it needs the value.
let result = Reg.R0

/// Inline-builtin contract (LowCodeGen `InlineBuiltin` emitters, F# pack):
/// the result is produced in `inlineResult`; `inlineScratch1/2` are free
/// scratch inside an inline sequence (not live across it).
let inlineResult = Reg.R0
let inlineScratch1 = Reg.R1
let inlineScratch2 = Reg.R2
/// Float scratch inside an inline sequence (JIT code keeps no value in a float
/// register across primops, so every F register is free scratch there).
let inlineFScratch = FReg.F0

/// Registers every JIT -> JIT callee preserves (besides SP): the frame pointer,
/// the pinned `allocPtr`/`heapBase`, and R3 / R15, which JIT code saves before
/// using. Everything else (R0-R2, R6-R11, R13) is clobbered by a call.
let jitPreserved = [ Reg.R3; Reg.FP; Reg.R12; Reg.R14; Reg.R15 ]

/// The register holding the RuntimeContext pointer on entry from managed code:
/// the first native argument.
let entryContext () = Js.Asm.Abi.arg 0

/// Registers the managed (.NET) caller expects to survive a call into JIT
/// code: the native callee-saved set minus the frame pointer (which
/// `Frame.enter` saves). Saved by `Frame.saveManagedPreserved` with one batched
/// push, so register `i` lives at `Frame.managedSaveSlot i`.
let managedPreserved =
    Js.Asm.Abi.calleeSaved () |> List.filter (fun r -> r <> Reg.FP)

// ============================================================================
// Base + displacement access
// ============================================================================

/// mov dst, [base + disp]
let loadFromBaseBytes (dst: Reg) (baseReg: Reg) (disp: int) : byte[] =
    Js.Asm.Masm.load W64 false dst (Mem.at baseReg disp)

/// mov [base + disp], src
let storeToBaseBytes (baseReg: Reg) (disp: int) (src: Reg) : byte[] =
    Js.Asm.Masm.store W64 (Mem.at baseReg disp) src

let loadFromBase (dst: Reg) (baseReg: Reg) (disp: int) : S =
    Instr(loadFromBaseBytes dst baseReg disp)

// ============================================================================
// Frame
// ============================================================================

/// Frame layout, relative to `framePtr` after `Frame.enter` (Masm.enterFrame,
/// identical on every target):
///
///   [framePtr + 16 + 8k] = caller-pushed slot k. The caller pushes with ONE
///                          batched `Masm.push` (last listed = slot 0 = [SP]) or
///                          `adjustSp` + stores at [SP + 8k], and releases
///                          `Abi.pushSize n` bytes after the call. Any padding
///                          (AArch64) is ABOVE the last slot.
///       JS convention: slot 0 = this, slot 1 = argCount, slot 2+i = arg i
///       internal convention: slot i = argument i
///   [framePtr +  8]      = return address
///   [framePtr +  0]      = caller's framePtr
///   [framePtr - pushSize(n) + 8(n-1-i)] = managed-preserved register i (entry frames)
///   or, in a JS frame:
///   [framePtr -  8 - 8i] = local slot for declared parameter i
///   below that           = spill slots
///
/// An entry frame (managed -> JIT) uses the save-slot reading; a JS frame uses
/// the local-parameter reading. They never coexist.
/// ENTRY FRAME CONTRACT (binding; the ONLY entry-frame layout, every tier and
/// target — do not reimplement it, call these helpers):
///
///  * An *entry* frame is the frame of JIT code called from native code
///    (main / module entry, BaselineV4 entry). Its prologue is, in order:
///      `Frame.enter ()`                 -- [FP] = caller FP, [FP+8] = return address
///      `Frame.saveManagedPreserved ()`  -- ONE batched push of `managedPreserved`
///      frame allocation (spills from `Frame.firstSpillSlot ()` downward), sized
///        so SP is 16-byte aligned in the body (x64: + Abi.callAlignPad of the
///        save area, i.e. 8 bytes for the 5 saves; AArch64: 0)
///      store FP into RuntimeContext.EntryRBP when it is 0 (outermost entry only).
///  * RuntimeContext.EntryRBP holds that entry frame's FP (its `framePtr` after
///    `Frame.enter`), or 0 when no JS entry frame is active (protected/runtime
///    callback calls clear it).
///  * The saved registers are `managedPreserved` = Abi.calleeSaved () minus FP
///    = [R3; R12; R13; R14; R15], register i at `FP + managedSaveSlot i`:
///        reg    x64 (8-byte pushes)   AArch64 (pushSize rounds to 16)
///        R3        FP-8                  FP-16
///        R12       FP-16                 FP-24
///        R13       FP-24                 FP-32
///        R14       FP-32                 FP-40
///        R15       FP-40                 FP-48
///        (pad)     -                     FP-8
///        first spill (firstSpillSlot)  FP-48   FP-56
///    Always use `managedSaveSlot` / `firstSpillSlot`; the table is illustrative.
///  * Who restores: the entry's normal return (result moved to `Abi.ret ()`,
///    `Frame.restoreManagedPreserved ()`, `Frame.leave ()`, Ret), and the
///    uncaught-throw abort path from ANY depth: load EntryRBP into a register r,
///    `Frame.restoreManagedPreservedFrom r`, FP := r, `Frame.leave ()`, Ret —
///    which returns to the entry's native caller. Both rely on this exact layout.
///  * Internal (JIT-to-JIT) frames save nothing: `Frame.enter ()` only, spills
///    from `firstInternalSpillSlot`; `jitPreserved` registers are simply not
///    clobbered (or are pushed/popped around clobbering code).
module Frame =

    /// Displacement of the `index`'th slot the caller pushed before the call.
    let callerSlot (index: int) = 16 + index * 8

    /// JS convention: incoming `this`.
    let thisSlot = callerSlot 0

    /// JS convention: incoming argument count.
    let argCountSlot = callerSlot 1

    /// JS convention: incoming argument `index`.
    let argSlot (index: int) = callerSlot (index + 2)

    /// Internal convention: incoming argument `index` (no this/argCount header).
    let internalArgSlot (index: int) = callerSlot index

    /// Displacement of the local slot holding declared parameter `index`.
    let localParamSlot (index: int) = -8 - index * 8

    /// Displacement of the save slot for `managedPreserved.[index]` (index =
    /// length gives the first word below the save area).
    let managedSaveSlot (index: int) =
        let n = List.length managedPreserved
        -(Js.Asm.Abi.pushSize n) + 8 * (n - 1 - index)

    /// First displacement below the managed-preserved save area — where an
    /// *entry* frame's spill slots start.
    let firstSpillSlot () = managedSaveSlot (List.length managedPreserved)

    /// Where an *internal* function's spill slots start (no save area).
    let firstInternalSpillSlot = -8

    /// [framePtr + disp]
    let mem (disp: int) = Mem.at framePtr disp

    // ---- slot access -------------------------------------------------------

    let loadSlotBytes (dst: Reg) (disp: int) : byte[] = loadFromBaseBytes dst framePtr disp
    let loadSlot (dst: Reg) (disp: int) : S = Instr(loadSlotBytes dst disp)

    let storeSlotBytes (disp: int) (src: Reg) : byte[] = storeToBaseBytes framePtr disp src
    let storeSlot (disp: int) (src: Reg) : S = Instr(storeSlotBytes disp src)

    let loadArgCountBytes (dst: Reg) : byte[] = loadSlotBytes dst argCountSlot
    let loadArgCount (dst: Reg) : S = loadSlot dst argCountSlot

    let loadArg (dst: Reg) (index: int) : S = loadSlot dst (argSlot index)
    let storeLocalParam (index: int) (src: Reg) : S = storeSlot (localParamSlot index) src

    // ---- prologue / epilogue ----------------------------------------------

    let enterBytes () = Js.Asm.Masm.enterFrame ()
    let leaveBytesOne () = Js.Asm.Masm.leaveFrame ()

    /// Establish the frame (see the layout above).
    let enter () : S = Instr(Js.Asm.Masm.enterFrame ())

    /// Undo `enter` (SP := framePtr, restore the caller's framePtr / return address).
    let leave () : S = Instr(Js.Asm.Masm.leaveFrame ())

    /// Byte form of `leave`, for emitters that append raw instructions.
    /// (A lazily re-evaluated sequence: encoded for the current target on each use.)
    let leaveBytes : seq<byte[]> = seq { yield Js.Asm.Masm.leaveFrame () }

    /// Save the registers the managed caller expects to survive (one batched
    /// push; defines `managedSaveSlot`).
    let saveManagedPreserved () : S = Instr(Js.Asm.Masm.push managedPreserved)

    /// Reload the managed-preserved registers from the save area of the frame
    /// based at `frameBase` (`framePtr`, or the entry frame recorded in
    /// RuntimeContext.EntryRBP on the throw-unwind path). Does not move SP.
    let restoreManagedPreservedFromBytes (frameBase: Reg) : byte[] list =
        managedPreserved
        |> List.mapi (fun i reg -> loadFromBaseBytes reg frameBase (managedSaveSlot i))
        |> List.rev

    let restoreManagedPreservedFrom (frameBase: Reg) : S =
        seqList [ for bytes in restoreManagedPreservedFromBytes frameBase -> Instr bytes ]

    let restoreManagedPreserved () : S = restoreManagedPreservedFrom framePtr

// ============================================================================
// Exception catch frames
// ============================================================================

/// A catch frame is a three-word record reserved at the stack top and linked
/// into RuntimeContext.ExceptionHandlerChain. The unwinder walks the chain,
/// reloads `SavedFramePtr` and `HandlerAddr` out of the frame it stops at, and
/// sets the stack pointer back to the frame base.
module CatchFrame =

    /// Bytes of stack reserved for one frame (24 rounded to the stack granule:
    /// 24 on x64, 32 on AArch64). Slots are at the same offsets on both.
    let size () = Js.Asm.Abi.roundStack 24

    /// [frameBase + 0] — previous frame in the handler chain.
    let prevSlot = 0

    /// [frameBase + 8] — address of the handler stub to jump to.
    let handlerSlot = 8

    /// [frameBase + 16] — the frame pointer to restore before jumping.
    let savedFramePtrSlot = 16

    /// Reserve / release a frame at the stack top.
    let reserveBytes () = Js.Asm.Masm.adjustSp (-(size ()))
    let releaseBytes () = Js.Asm.Masm.adjustSp (size ())

    /// The frame under construction is addressed through the stack pointer.
    let storeAtStackTopBytes (slot: int) (src: Reg) : byte[] =
        storeToBaseBytes stackPtr slot src

    let storeAtStackTop (slot: int) (src: Reg) : S = Instr(storeAtStackTopBytes slot src)

    /// Once found by the unwinder, the frame is addressed through a scratch reg.
    let loadFromBytes (dst: Reg) (frameReg: Reg) (slot: int) : byte[] =
        loadFromBaseBytes dst frameReg slot

    let loadFrom (dst: Reg) (frameReg: Reg) (slot: int) : S =
        Instr(loadFromBytes dst frameReg slot)

// ============================================================================
// Executable-address interval table
// ============================================================================

/// The indirect-call guard walks a table of executable [start, end) intervals
/// to decide whether a computed call target is a legal address to jump to.
module ExecInterval =

    /// Bytes per table entry.
    let entrySize = 16

    /// [entry + 0] — first address of the interval.
    let startSlot = 0

    /// [entry + 8] — one past the last address of the interval.
    let endSlot = 8

    let loadStartBytes (dst: Reg) (entryReg: Reg) : byte[] = loadFromBaseBytes dst entryReg startSlot
    let loadEndBytes (dst: Reg) (entryReg: Reg) : byte[] = loadFromBaseBytes dst entryReg endSlot

    /// Step the cursor to the next entry.
    let advanceBytes (entryReg: Reg) : byte[] =
        Js.Asm.Masm.alu Add W64 entryReg entryReg (Imm(int64 entrySize))

// ============================================================================
// Heap addressing
// ============================================================================

/// A JS heap reference is a 32-bit offset from `heapBase`. These are the only
/// operations that convert between a reference and a machine address.
module Heap =

    /// dst = heapBase + offsetReg  (heap reference -> absolute address)
    let absFromOffsetBytes (dst: Reg) (offsetReg: Reg) : byte[] =
        Js.Asm.Masm.lea dst (Mem.idx heapBase offsetReg 1 0)

    let absFromOffset (dst: Reg) (offsetReg: Reg) : S =
        Instr(absFromOffsetBytes dst offsetReg)

    /// [heapBase + offsetReg + disp]: a field of the object referenced by offsetReg.
    let field (offsetReg: Reg) (disp: int) = Mem.idx heapBase offsetReg 1 disp

    /// reg += heapBase  (heap reference -> absolute address, in place)
    let addBaseBytes (reg: Reg) : byte[] = Js.Asm.Masm.alu Add W64 reg reg (Rg heapBase)
    let addBase (reg: Reg) : S = Instr(addBaseBytes reg)

    /// reg -= heapBase  (absolute address -> heap reference, in place)
    let subBaseBytes (reg: Reg) : byte[] = Js.Asm.Masm.alu Sub W64 reg reg (Rg heapBase)
    let subBase (reg: Reg) : S = Instr(subBaseBytes reg)

// ============================================================================
// Boxed float (HeapNumber)
// ============================================================================

/// A boxed float — the JS HeapNumber. Sixteen bytes:
///
///   [abs + 0] : uint32 header word (0x4200); its low byte is the heap type
///               tag, and `HeapTag.Number` (0) is what says "boxed float"
///   [abs + 4] : float64 payload      <- note: offset FOUR, not eight
///   [abs + 12]: 4 bytes of slack to the 16-byte object size
///
/// `Heap.allocNumber` (js/Runtime/Heap.fs), the `Num.create`/`Num.bits`
/// lowering (compiler/QuoteLang/Compile.fs) and the emitters here agree on it.
module HeapNumber =

    /// Displacement of the float64 payload from the object's absolute address.
    let bitsSlot = 4

    /// Total size in bytes.
    let size = 16

    /// dst := the header's heap type tag (low byte of the 32-bit header word).
    let loadTagByte (dst: Reg) (absReg: Reg) : S =
        let off = if Js.Asm.Target.isBigEndian () then 3 else 0
        Instr(Js.Asm.Masm.load W8 false dst (Mem.at absReg off))

    /// dst := the float64 payload bits.
    let loadBits (dst: Reg) (absReg: Reg) : S = loadFromBase dst absReg bitsSlot

// ============================================================================
// Bump allocation
// ============================================================================

/// The nursery bump pointer. Objects are written at `[allocPtr + n]` and the
/// pointer is advanced; the resulting object is handed back as a heap
/// reference (i.e. relative to `heapBase`), never as an absolute address.
module Alloc =

    /// dword [allocPtr + disp] := src  — write a 32-bit header word.
    let storeHeaderWord32 (disp: int) (src: Reg) : S =
        Instr(Js.Asm.Masm.store W32 (Mem.at allocPtr disp) src)

    /// dst = allocPtr - heapBase — the heap reference for the object just
    /// written at the bump pointer.
    let takeRefBytes (dst: Reg) : byte[] = Js.Asm.Masm.alu Sub W64 dst allocPtr (Rg heapBase)
    let takeRef (dst: Reg) : S = Instr(takeRefBytes dst)

    /// allocPtr += size
    let bumpBytes (size: int) : byte[] = Js.Asm.Masm.alu Add W64 allocPtr allocPtr (Imm(int64 size))
    let bump (size: int) : S = Instr(bumpBytes size)

// ============================================================================
// RuntimeContext
// ============================================================================

/// The RuntimeContext sits immediately below the heap base, so field `f` is at
/// `[heapBase + (f - ContextSize)]` — a negative displacement. These offsets
/// mirror `ContextOffsets` in js/Runtime/Context.fs; only the fields the code
/// generator actually touches are named here.
module Context =

    let size = RuntimeContextLayout.ContextSize

    let AllocPtr = 0
    let AllocEnd = 8
    let HeapBase = 48
    let CardTableBase = 40
    let YoungFromBase = 64
    let YoungToBase = 72
    let YoungSize = 80
    let OldGenBase = 88
    let OldAllocPtr = 96
    let OldGenEnd = 104
    let CardSummaryBase = 376
    let YoungLimit = 384
    let GcYoungSurvivorEnd = int RuntimeContextLayout.GcYoungSurvivorEnd
    let CardShift = RuntimeContextLayout.CardShift
    let CardSummaryShift = RuntimeContextLayout.CardSummaryShift
    let GcOldCurBase = int RuntimeContextLayout.GcOldCurBase
    let GcPendingLarge = int RuntimeContextLayout.GcPendingLarge
    let ExceptionHandlerChain = 112
    let EntryRBP = 168
    let ExceptionValue = 192
    let StringProtoAddr = 200
    let ArrayProtoAddr = 224
    let AccessorGetterFn = 256
    let AccessorThisObj = 264
    let ProxyTarget = 304
    let ProxyPropKey = 312
    let ProxyReceiver = 320
    let GcRootSpillBase = 392
    let GcRootSpillCount = 400
    let ShapeTransitionBucketsBase = int RuntimeContextLayout.ShapeTransitionBucketsBase
    let PreemptPending = int RuntimeContextLayout.PreemptPending
    let PreemptHandler = int RuntimeContextLayout.PreemptHandler

    /// Displacement from `heapBase` of RuntimeContext field at `offset`.
    let disp (offset: int) = offset - size

    /// The memory operand of RuntimeContext field `offset`.
    let mem (offset: int) = Mem.at heapBase (disp offset)

    /// dst := [context field]
    let loadFieldBytes (dst: Reg) (offset: int) : byte[] =
        loadFromBaseBytes dst heapBase (disp offset)

    let loadField (dst: Reg) (offset: int) : S = Instr(loadFieldBytes dst offset)

    /// [context field] := src
    let storeFieldBytes (offset: int) (src: Reg) : byte[] =
        storeToBaseBytes heapBase (disp offset) src

    let storeField (offset: int) (src: Reg) : S = Instr(storeFieldBytes offset src)

    /// dst := address of the RuntimeContext (heapBase - ContextSize).
    let addressBytes (dst: Reg) : byte[] = Js.Asm.Masm.lea dst (Mem.at heapBase (-size))

    /// Mirror the pinned bump pointer back into the context. Emitted wherever
    /// control can leave JIT code and the managed side may walk the heap.
    let syncAllocPtr () : S = storeField AllocPtr allocPtr

    /// Reload the pinned bump pointer from the context. Emitted after any call
    /// that may itself have allocated, so the caller's `allocPtr` is not stale.
    let reloadAllocPtr () : S = loadField allocPtr AllocPtr
    let reloadAllocPtrBytes () : byte[] = loadFieldBytes allocPtr AllocPtr

    // ---- entry stub --------------------------------------------------------

    /// Load the pinned registers from the RuntimeContext pointer the managed
    /// caller passed in `ctxReg` (displacements off the raw context pointer).
    let loadPinnedRegsFrom (ctxReg: Reg) : S =
        seqList [
            loadFromBase heapBase ctxReg HeapBase
            loadFromBase allocPtr ctxReg AllocPtr
        ]

// ============================================================================
// Static stack-map table layout (shared by LowCodeGen, Compile, Builtins,
// SemispaceRuntime, NativeHostRuntime, and Snapshot v18)
// ============================================================================

module StaticStackMap =
    /// Bytes per `NativeSafepointEntry` (two fit per 64-byte cache line).
    [<Literal>]
    let EntrySize = 32
    /// Bytes per `TableHeader`.
    [<Literal>]
    let HeaderSize = 24
    /// `Flags` bit 0: caller-pushed JS argument area is live at this safepoint
    /// (`[FP + Frame.thisSlot]`, `[FP + Frame.argCountSlot]`, `[FP + Frame.argSlot i]`).
    [<Literal>]
    let FlagArgsArea = 1us
    /// `Flags` bit 1: bitmap fits in a single 64-bit word stored in `BitmapLo`.
    /// When clear, `BitmapLo` is `wordCount` and `BitmapOff` is the byte offset into `BitmapPoolPtr`.
    [<Literal>]
    let FlagInlineBitmap = 2us

    [<Literal>]
    let ReturnIpOff = 0
    [<Literal>]
    let BaseOffsetOff = 8
    [<Literal>]
    let SlotCountOff = 12
    [<Literal>]
    let FlagsOff = 14
    [<Literal>]
    let BitmapLoOff = 16
    [<Literal>]
    let BitmapOffOff = 24

    /// Sorted per-safepoint record (32 bytes, naturally aligned).
    [<StructLayout(LayoutKind.Sequential)>]
    type NativeSafepointEntry =
        struct
            val mutable ReturnIp: uint64
            val mutable BaseOffset: int32
            val mutable SlotCount: uint16
            val mutable Flags: uint16
            val mutable BitmapLo: uint64
            val mutable BitmapOff: uint64
        end

    /// Unmanaged header pointing at the sorted entry array and overflow bitmap pool (24 bytes).
    [<StructLayout(LayoutKind.Sequential)>]
    type TableHeader =
        struct
            val mutable EntriesPtr: nativeint
            val mutable EntryCount: int64
            val mutable BitmapPoolPtr: nativeint
        end

    /// Immutable unmanaged static stack-map table built for one or more JIT segments.
    type UnmanagedTable = {
        Header: TableHeader
        EntriesPtr: nativeint
        EntryCount: int
        BitmapPoolPtr: nativeint
        BitmapPoolWords: int
    }

    /// Release unmanaged buffers owned by `t`.
    let freeTable (t: UnmanagedTable) =
        if t.EntriesPtr <> 0n then Marshal.FreeHGlobal(t.EntriesPtr)
        if t.BitmapPoolPtr <> 0n then Marshal.FreeHGlobal(t.BitmapPoolPtr)

    /// Build a sorted unmanaged table from `(returnIp, baseOffset, slotCount, bitmapWords, argsArea)` records.
    let buildTable (records: (uint64 * int * int * uint64[] * bool)[]) : UnmanagedTable =
        if records.Length = 0 then
            { Header = Unchecked.defaultof<TableHeader>
              EntriesPtr = 0n
              EntryCount = 0
              BitmapPoolPtr = 0n
              BitmapPoolWords = 0 }
        else
            let sorted = Array.copy records
            Array.sortInPlaceBy (fun (retIp, _, _, _, _) -> retIp) sorted
            let pool = ResizeArray<uint64>()
            let entriesPtr = Marshal.AllocHGlobal(sorted.Length * EntrySize)
            for i = 0 to sorted.Length - 1 do
                let retIp, baseOffset, slotCount, bitmapWords, argsArea = sorted.[i]
                if slotCount < 0 || slotCount > int System.UInt16.MaxValue then
                    failwithf "StaticStackMap: slotCount %d out of uint16 range for returnIp 0x%x" slotCount retIp
                let isInline = slotCount <= 64 && bitmapWords.Length <= 1
                let mutable flags = if argsArea then FlagArgsArea else 0us
                let bitmapLo, bitmapOff =
                    if isInline then
                        flags <- flags ||| FlagInlineBitmap
                        let w0 = if bitmapWords.Length = 1 then bitmapWords.[0] else 0UL
                        w0, 0UL
                    else
                        let offBytes = uint64 pool.Count * 8UL
                        for w in bitmapWords do pool.Add(w)
                        uint64 bitmapWords.Length, offBytes
                let p = entriesPtr + nativeint (i * EntrySize)
                Marshal.WriteInt64(p + nativeint ReturnIpOff, int64 retIp)
                Marshal.WriteInt32(p + nativeint BaseOffsetOff, baseOffset)
                Marshal.WriteInt16(p + nativeint SlotCountOff, int16 (uint16 slotCount))
                Marshal.WriteInt16(p + nativeint FlagsOff, int16 flags)
                Marshal.WriteInt64(p + nativeint BitmapLoOff, int64 bitmapLo)
                Marshal.WriteInt64(p + nativeint BitmapOffOff, int64 bitmapOff)
            let poolPtr =
                if pool.Count = 0 then 0n
                else
                    let ptr = Marshal.AllocHGlobal(pool.Count * 8)
                    for i = 0 to pool.Count - 1 do
                        Marshal.WriteInt64(ptr + nativeint (i * 8), int64 pool.[i])
                    ptr
            let mutable header = Unchecked.defaultof<TableHeader>
            header.EntriesPtr <- entriesPtr
            header.EntryCount <- int64 sorted.Length
            header.BitmapPoolPtr <- poolPtr
            { Header = header
              EntriesPtr = entriesPtr
              EntryCount = sorted.Length
              BitmapPoolPtr = poolPtr
              BitmapPoolWords = pool.Count }
