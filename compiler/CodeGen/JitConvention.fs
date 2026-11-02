/// The JIT's own frame, register and heap-addressing convention.
///
/// This is NOT an ABI. Inside JIT-compiled code the compiler chooses its own
/// register roles and its own frame layout, and is bound by nothing external.
/// The single contract we owe anyone is at the managed(.NET) -> JIT boundary:
/// the registers the managed caller expects to survive a call must survive it
/// (see `managedPreserved`). Everything below that line is our own invention.
///
/// The point of this module is that the code generator never writes a raw
/// `Reg.RBP`, `Reg.R12`, `Reg.R14` or a bare byte displacement again. A
/// `movRegMemDisp8 dst Reg.RBP 24y` buried in an emitter is a layout fact
/// smuggled into an instruction, restated at every site and checkable at none.
/// `Frame.loadArgCount dst` is the same fact stated once — here.
///
/// Every helper is byte-for-byte the instruction the emitters used to write by
/// hand; this module adds names, not encodings.
module Js.IR.JitConvention

open Js.Asm.Encoding
open Js.Asm.StructuredAsm
open Js.Asm.X64Codec

// ============================================================================
// Register roles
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
let framePtr = Reg.RBP
let stackPtr = Reg.RSP

/// The register holding the RuntimeContext pointer on entry from managed code.
let entryContext = Reg.RDI

/// Registers the managed (.NET) caller expects to survive a call into JIT code.
/// This is the whole of our external register contract. Saved by
/// `Frame.saveManagedPreserved` in this order, so the register at index `i`
/// lives at `Frame.managedSaveSlot i`.
let managedPreserved = [ Reg.R12; Reg.R13; Reg.R14; Reg.R15 ]

// ============================================================================
// Displacement encoding
// ============================================================================

/// x64 picks the short (disp8) form when the displacement fits in a signed
/// byte. Every base+displacement accessor below routes through these two, so
/// the choice is made once rather than re-derived at each emission site.
let inline private fitsDisp8 (disp: int) = disp >= -128 && disp <= 127

/// mov dst, [base + disp]
let loadFromBaseBytes (dst: Reg) (baseReg: Reg) (disp: int) : byte[] =
    if fitsDisp8 disp then movRegMemDisp8 dst baseReg (int8 disp)
    else movRegMemDisp32 dst baseReg disp

/// mov [base + disp], src
let storeToBaseBytes (baseReg: Reg) (disp: int) (src: Reg) : byte[] =
    if fitsDisp8 disp then movMemDisp8Reg baseReg (int8 disp) src
    else movMemDisp32Reg baseReg disp src

let loadFromBase (dst: Reg) (baseReg: Reg) (disp: int) : S =
    Instr(loadFromBaseBytes dst baseReg disp)

// ============================================================================
// Frame
// ============================================================================

/// Frame layout, relative to `framePtr` after `Frame.enter`:
///
///   [framePtr + 32 + 8i] = JS call argument i        (pushed by the caller)
///   [framePtr + 24]      = JS call argument count
///   [framePtr + 16]      = JS call `this`
///   [framePtr +  8]      = return address
///   [framePtr +  0]      = caller's framePtr
///   [framePtr -  8]      = managed-preserved save slot 0  (entry frames)
///   [framePtr - 16]      = managed-preserved save slot 1
///   ...                                              (or, in a JS frame:)
///   [framePtr -  8 - 8i] = local slot for declared parameter i
///   below that           = spill slots (`loadSlot`/`storeSlot`)
///
/// An entry frame (managed -> JIT) uses the save-slot reading; a JS frame uses
/// the local-parameter reading. They never coexist: only entry stubs save the
/// managed-preserved registers.
module Frame =

    /// Displacement of the `index`'th slot the caller pushed before the call.
    /// Slot 0 sits just above the return address, at [framePtr + 16].
    ///
    /// Both calling conventions build on this:
    ///   internal  — slot i is argument i
    ///   JS        — slot 0 is `this`, slot 1 is argCount, slot 2+ are the args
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
    /// The JS prologue copies the incoming args down into these.
    let localParamSlot (index: int) = -8 - index * 8

    /// Displacement of the save slot for `managedPreserved.[index]`.
    let managedSaveSlot (index: int) = -8 * (index + 1)

    /// First displacement below the managed-preserved save area — where an
    /// *entry* frame's spill slots start.
    let firstSpillSlot = managedSaveSlot (List.length managedPreserved)

    /// Where an *internal* function's spill slots start. Internal frames save
    /// no registers — the managed-preserved save area exists only in entry
    /// frames — so the first free slot sits directly below the saved framePtr.
    let firstInternalSpillSlot = -8

    // ---- slot access -------------------------------------------------------

    /// mov dst, [framePtr + disp]
    let loadSlotBytes (dst: Reg) (disp: int) : byte[] = loadFromBaseBytes dst framePtr disp
    let loadSlot (dst: Reg) (disp: int) : S = Instr(loadSlotBytes dst disp)

    /// mov [framePtr + disp], src
    let storeSlotBytes (disp: int) (src: Reg) : byte[] = storeToBaseBytes framePtr disp src
    let storeSlot (disp: int) (src: Reg) : S = Instr(storeSlotBytes disp src)

    let loadArgCountBytes (dst: Reg) : byte[] = loadSlotBytes dst argCountSlot
    let loadArgCount (dst: Reg) : S = loadSlot dst argCountSlot

    let loadArg (dst: Reg) (index: int) : S = loadSlot dst (argSlot index)
    let storeLocalParam (index: int) (src: Reg) : S = storeSlot (localParamSlot index) src

    // ---- prologue / epilogue ----------------------------------------------

    /// push framePtr ; mov framePtr, stackPtr
    let enter : S =
        seqList [
            Instr(X64.push framePtr)
            Instr(X64.movRegReg framePtr stackPtr)
        ]

    /// mov stackPtr, framePtr ; pop framePtr
    let leave : S =
        seqList [
            Instr(X64.movRegReg stackPtr framePtr)
            Instr(X64.pop framePtr)
        ]

    /// Byte form of `leave`, for emitters that append raw instructions.
    let leaveBytes : byte[] list =
        [ X64.movRegReg stackPtr framePtr
          X64.pop framePtr ]

    /// Save the registers the managed caller expects to survive, in the order
    /// that defines `managedSaveSlot`.
    let saveManagedPreserved : S =
        seqList [ for reg in managedPreserved -> Instr(X64.push reg) ]

    /// Reload the managed-preserved registers from the save area of the frame
    /// based at `frameBase`. Emitted in reverse push order, mirroring the
    /// pops this replaces.
    ///
    /// `frameBase` is `framePtr` on a normal return, but the throw-unwind path
    /// restores through the *entry* frame recorded in RuntimeContext.EntryRBP,
    /// which by then lives in a scratch register — hence the parameter.
    let restoreManagedPreservedFromBytes (frameBase: Reg) : byte[] list =
        managedPreserved
        |> List.mapi (fun i reg -> loadFromBaseBytes reg frameBase (managedSaveSlot i))
        |> List.rev

    let restoreManagedPreservedFrom (frameBase: Reg) : S =
        seqList [ for bytes in restoreManagedPreservedFromBytes frameBase -> Instr bytes ]

    let restoreManagedPreserved : S = restoreManagedPreservedFrom framePtr

// ============================================================================
// Exception catch frames
// ============================================================================

/// A catch frame is a 24-byte record pushed on the stack and linked into
/// RuntimeContext.ExceptionHandlerChain. The unwinder walks the chain, reloads
/// `SavedFramePtr` and `HandlerAddr` out of the frame it stops at, and sets the
/// stack pointer back to the frame base.
module CatchFrame =

    /// Bytes of stack reserved for one frame.
    let size = 24

    /// [frameBase + 0] — previous frame in the handler chain.
    let prevSlot = 0

    /// [frameBase + 8] — address of the handler stub to jump to.
    let handlerSlot = 8

    /// [frameBase + 16] — the frame pointer to restore before jumping.
    let savedFramePtrSlot = 16

    /// The frame under construction is addressed through the stack pointer.
    let storeAtStackTopBytes (slot: int) (src: Reg) : byte[] =
        if slot = 0 then movMemReg stackPtr src
        else storeToBaseBytes stackPtr slot src

    let storeAtStackTop (slot: int) (src: Reg) : S = Instr(storeAtStackTopBytes slot src)

    /// Once found by the unwinder, the frame is addressed through a scratch reg.
    let loadFromBytes (dst: Reg) (frameReg: Reg) (slot: int) : byte[] =
        if slot = 0 then movRegMem dst frameReg
        else loadFromBaseBytes dst frameReg slot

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

    let loadStartBytes (dst: Reg) (entryReg: Reg) : byte[] = movRegMem dst entryReg
    let loadEndBytes (dst: Reg) (entryReg: Reg) : byte[] = loadFromBaseBytes dst entryReg endSlot

    /// Step the cursor to the next entry.
    let advanceBytes (entryReg: Reg) : byte[] = X64.addImmBest entryReg entrySize

// ============================================================================
// Heap addressing
// ============================================================================

/// A JS heap reference is a 32-bit offset from `heapBase`. These are the only
/// three operations that convert between a reference and a machine address.
module Heap =

    /// dst = heapBase + offsetReg  (heap reference -> absolute address)
    /// lea dst, [heapBase + offsetReg*1]
    let absFromOffsetBytes (dst: Reg) (offsetReg: Reg) : byte[] =
        leaRegSib dst heapBase offsetReg 1

    let absFromOffset (dst: Reg) (offsetReg: Reg) : S =
        Instr(absFromOffsetBytes dst offsetReg)

    /// reg += heapBase  (heap reference -> absolute address, in place)
    let addBaseBytes (reg: Reg) : byte[] = X64.addRegReg reg heapBase
    let addBase (reg: Reg) : S = Instr(addBaseBytes reg)

    /// reg -= heapBase  (absolute address -> heap reference, in place)
    let subBaseBytes (reg: Reg) : byte[] = subRegReg reg heapBase
    let subBase (reg: Reg) : S = Instr(subBaseBytes reg)

// ============================================================================
// Boxed float (HeapNumber)
// ============================================================================

/// A boxed float — the JS HeapNumber, and the representation an F# `float`
/// takes when it is not a raw f64 in a register. Sixteen bytes:
///
///   [abs + 0] : uint32 header word (0x4200); its low byte is the heap type
///               tag, and `HeapTag.Number` (0) is what says "boxed float"
///   [abs + 4] : float64 payload      <- note: offset FOUR, not eight
///   [abs + 12]: 4 bytes of slack to the 16-byte object size
///
/// Three sites already agree on this and must keep agreeing: `Heap.allocNumber`
/// (js/Runtime/Heap.fs), the `Num.create`/`Num.bits` lowering
/// (compiler/QuoteLang/Compile.fs), and the inline emitters here.
module HeapNumber =

    /// Displacement of the float64 payload from the object's absolute address.
    let bitsSlot = 4

    /// Total size in bytes.
    let size = 16

    /// movzx dst, byte [absReg]  — the header's heap type tag.
    let loadTagByte (dst: Reg) (absReg: Reg) : S = Instr(movzxRegMemByte dst absReg)

    /// mov dst, qword [absReg + 4]  — the float64 payload.
    let loadBits (dst: Reg) (absReg: Reg) : S = loadFromBase dst absReg bitsSlot

// ============================================================================
// Bump allocation
// ============================================================================

/// The nursery bump pointer. Objects are written at `[allocPtr + n]` and the
/// pointer is advanced; the resulting object is handed back as a heap
/// reference (i.e. relative to `heapBase`), never as an absolute address.
module Alloc =

    /// mov dword [allocPtr + disp], src  — write a 32-bit header word.
    /// Always the disp32 form, matching what the allocation emitters encode.
    let storeHeaderWord32 (disp: int) (src: Reg) : S =
        Instr(movMemDisp32Reg allocPtr disp src)

    /// dst = allocPtr - heapBase — the heap reference for the object just
    /// written at the bump pointer.
    let takeRef (dst: Reg) : S =
        seqList [
            Instr(X64.movRegReg dst allocPtr)
            Heap.subBase dst
        ]

    /// allocPtr += size
    let bump (size: int) : S = Instr(X64.addImmBest allocPtr size)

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
    let YoungSize = 80
    let OldGenBase = 88
    let OldGenEnd = 104
    let CardSummaryBase = 376
    let YoungLimit = 384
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

    /// Displacement from `heapBase` of RuntimeContext field at `offset`.
    let disp (offset: int) = offset - size

    /// mov dst, [heapBase + (offset - ContextSize)]
    let loadFieldBytes (dst: Reg) (offset: int) : byte[] =
        loadFromBaseBytes dst heapBase (disp offset)

    let loadField (dst: Reg) (offset: int) : S = Instr(loadFieldBytes dst offset)

    /// mov [heapBase + (offset - ContextSize)], src
    let storeFieldBytes (offset: int) (src: Reg) : byte[] =
        storeToBaseBytes heapBase (disp offset) src

    let storeField (offset: int) (src: Reg) : S = Instr(storeFieldBytes offset src)

    /// Mirror the pinned bump pointer back into the context. Emitted wherever
    /// control can leave JIT code and the managed side may walk the heap.
    let syncAllocPtr : S = storeField AllocPtr allocPtr

    /// Reload the pinned bump pointer from the context. Emitted after any call
    /// that may itself have allocated, so the caller's `allocPtr` is not stale.
    let reloadAllocPtr : S = loadField allocPtr AllocPtr
    let reloadAllocPtrBytes : byte[] = loadFieldBytes allocPtr AllocPtr

    // ---- entry stub --------------------------------------------------------

    /// Load the pinned registers from the RuntimeContext pointer the managed
    /// caller passed in `ctxReg`. Displacements here are off the raw context
    /// pointer, not off `heapBase` — at entry the pinned registers are exactly
    /// what we are in the middle of establishing.
    let loadPinnedRegsFrom (ctxReg: Reg) : S =
        seqList [
            loadFromBase heapBase ctxReg HeapBase
            loadFromBase allocPtr ctxReg AllocPtr
        ]
