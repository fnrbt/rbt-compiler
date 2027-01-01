/// Shared heap-layout code generation, built on Masm (target-neutral).
///
/// One definition of each heap/value layout fact the code generators emit
/// inline: value tags, Smi encoding, heap-reference <-> address conversion,
/// forwarding-header following, header tag loads and the write barrier. See
/// docs/HEAP-LAYOUTS.md for the layouts and docs/BACKENDS.md for the rules
/// (no x64 encoders, no byte literals, no hand-computed displacements).
///
/// Owners: the main part (up to the section markers) is LowCodeGen's; the
/// marked sections at the end belong to the named emitters, which append their
/// own helpers there.
module Js.IR.HeapCodegen

open Js.Asm
open Js.Asm.Machine
open Js.Asm.BackendInterface
open Js.Asm.Masm
open Js.IR.JitConvention

// ============================================================================
// Emission helpers
// ============================================================================

/// Assemble a self-contained, position-independent byte sequence with local
/// labels (the replacement for hand-rolled mini assemblers): every branch in
/// it targets a label bound inside it, and it records no external site.
let asmBytes (build: Asm -> unit) : byte[] =
    let a = Asm()
    build a
    a.CheckResolved()
    if not (List.isEmpty a.ExternalSites) then
        invalidOp "HeapCodegen.asmBytes: a self-contained sequence may not reference external addresses"
    a.Buffer.ToArray()

/// Short names for Masm operations on Machine types, for emitters whose own IR
/// shadows Machine's union cases (Js.IR.Types.Width W8..W64, CmpOp Eq..Ge).
/// Every function returns the bytes of one Masm operation.
module Mc =
    // ---- moves ----
    let mov (dst: Reg) (src: Reg) = Masm.mov Machine.W64 dst src
    /// dst := low 32 bits of src, zero-extended.
    let mov32 (dst: Reg) (src: Reg) = Masm.mov Machine.W32 dst src
    let movImm (dst: Reg) (value: int64) = Masm.movImm Machine.W64 dst value
    /// Fixed-size 64-bit immediate (same length whatever the value).
    let movImmFixed (dst: Reg) (value: uint64) = fst (Masm.movImm64Fixed dst value)
    // ---- memory: [base + disp] ----
    let ld64 (dst: Reg) (b: Reg) (disp: int) = Masm.load Machine.W64 false dst (Mem.at b disp)
    let ld32 (dst: Reg) (b: Reg) (disp: int) = Masm.load Machine.W32 false dst (Mem.at b disp)
    let ld32s (dst: Reg) (b: Reg) (disp: int) = Masm.load Machine.W32 true dst (Mem.at b disp)
    let ld16 (dst: Reg) (b: Reg) (disp: int) = Masm.load Machine.W16 false dst (Mem.at b disp)
    let ld8 (dst: Reg) (b: Reg) (disp: int) = Masm.load Machine.W8 false dst (Mem.at b disp)
    let st64 (b: Reg) (disp: int) (src: Reg) = Masm.store Machine.W64 (Mem.at b disp) src
    let st32 (b: Reg) (disp: int) (src: Reg) = Masm.store Machine.W32 (Mem.at b disp) src
    let st16 (b: Reg) (disp: int) (src: Reg) = Masm.store Machine.W16 (Mem.at b disp) src
    let st8 (b: Reg) (disp: int) (src: Reg) = Masm.store Machine.W8 (Mem.at b disp) src
    let st64Imm (b: Reg) (disp: int) (value: int64) = Masm.storeImm Machine.W64 (Mem.at b disp) value
    let st32Imm (b: Reg) (disp: int) (value: int64) = Masm.storeImm Machine.W32 (Mem.at b disp) value
    let st8Imm (b: Reg) (disp: int) (value: int64) = Masm.storeImm Machine.W8 (Mem.at b disp) value
    // ---- memory: [base + index * scale + disp] ----
    let ld64x (dst: Reg) (b: Reg) (i: Reg) (scale: int) (disp: int) = Masm.load Machine.W64 false dst (Mem.idx b i scale disp)
    let ld32x (dst: Reg) (b: Reg) (i: Reg) (scale: int) (disp: int) = Masm.load Machine.W32 false dst (Mem.idx b i scale disp)
    let ld16x (dst: Reg) (b: Reg) (i: Reg) (scale: int) (disp: int) = Masm.load Machine.W16 false dst (Mem.idx b i scale disp)
    let ld8x (dst: Reg) (b: Reg) (i: Reg) (scale: int) (disp: int) = Masm.load Machine.W8 false dst (Mem.idx b i scale disp)
    let st64x (b: Reg) (i: Reg) (scale: int) (disp: int) (src: Reg) = Masm.store Machine.W64 (Mem.idx b i scale disp) src
    let st32x (b: Reg) (i: Reg) (scale: int) (disp: int) (src: Reg) = Masm.store Machine.W32 (Mem.idx b i scale disp) src
    let st16x (b: Reg) (i: Reg) (scale: int) (disp: int) (src: Reg) = Masm.store Machine.W16 (Mem.idx b i scale disp) src
    let st8x (b: Reg) (i: Reg) (scale: int) (disp: int) (src: Reg) = Masm.store Machine.W8 (Mem.idx b i scale disp) src
    let lea (dst: Reg) (b: Reg) (disp: int) = Masm.lea dst (Mem.at b disp)
    let leax (dst: Reg) (b: Reg) (i: Reg) (scale: int) (disp: int) = Masm.lea dst (Mem.idx b i scale disp)
    // ---- integer ALU, 64-bit, two-address forms (r := r op x) ----
    let addImm (r: Reg) (n: int) = Masm.alu Add Machine.W64 r r (Imm(int64 n))
    let subImm (r: Reg) (n: int) = Masm.alu Sub Machine.W64 r r (Imm(int64 n))
    let andImm (r: Reg) (n: int) = Masm.alu And Machine.W64 r r (Imm(int64 n))
    let orImm (r: Reg) (n: int) = Masm.alu Or Machine.W64 r r (Imm(int64 n))
    let xorImm (r: Reg) (n: int) = Masm.alu Xor Machine.W64 r r (Imm(int64 n))
    let shlImm (r: Reg) (n: int) = Masm.alu Shl Machine.W64 r r (Imm(int64 n))
    let shrImm (r: Reg) (n: int) = Masm.alu Shr Machine.W64 r r (Imm(int64 n))
    let sarImm (r: Reg) (n: int) = Masm.alu Sar Machine.W64 r r (Imm(int64 n))
    let add (r: Reg) (b: Reg) = Masm.alu Add Machine.W64 r r (Rg b)
    let sub (r: Reg) (b: Reg) = Masm.alu Sub Machine.W64 r r (Rg b)
    let andR (r: Reg) (b: Reg) = Masm.alu And Machine.W64 r r (Rg b)
    let orR (r: Reg) (b: Reg) = Masm.alu Or Machine.W64 r r (Rg b)
    let xorR (r: Reg) (b: Reg) = Masm.alu Xor Machine.W64 r r (Rg b)
    let mul (r: Reg) (b: Reg) = Masm.alu Mul Machine.W64 r r (Rg b)
    /// r := 0
    let zero (r: Reg) = Masm.alu Xor Machine.W64 r r (Rg r)
    // ---- 32-bit forms (results zero-extended) ----
    let add32 (r: Reg) (b: Reg) = Masm.alu Add Machine.W32 r r (Rg b)
    let addImm32 (r: Reg) (n: int) = Masm.alu Add Machine.W32 r r (Imm(int64 n))
    let sub32 (r: Reg) (b: Reg) = Masm.alu Sub Machine.W32 r r (Rg b)
    let and32 (r: Reg) (b: Reg) = Masm.alu And Machine.W32 r r (Rg b)
    let or32 (r: Reg) (b: Reg) = Masm.alu Or Machine.W32 r r (Rg b)
    let xor32 (r: Reg) (b: Reg) = Masm.alu Xor Machine.W32 r r (Rg b)
    let mul32 (r: Reg) (b: Reg) = Masm.alu Mul Machine.W32 r r (Rg b)
    let orImm32 (r: Reg) (n: int) = Masm.alu Or Machine.W32 r r (Imm(int64 n))
    let shlImm32 (r: Reg) (n: int) = Masm.alu Shl Machine.W32 r r (Imm(int64 n))
    let shrImm32 (r: Reg) (n: int) = Masm.alu Shr Machine.W32 r r (Imm(int64 n))
    let sarImm32 (r: Reg) (n: int) = Masm.alu Sar Machine.W32 r r (Imm(int64 n))
    // ---- extensions ----
    /// dst := sign-extended low 32 bits of src.
    let sext32 (dst: Reg) (src: Reg) = Masm.extend true Machine.W32 dst src
    let zext8 (dst: Reg) (src: Reg) = Masm.extend false Machine.W8 dst src
    let zext16 (dst: Reg) (src: Reg) = Masm.extend false Machine.W16 dst src
    let sext8 (dst: Reg) (src: Reg) = Masm.extend true Machine.W8 dst src
    let sext16 (dst: Reg) (src: Reg) = Masm.extend true Machine.W16 dst src
    // ---- stack / control ----
    let push (regs: Reg list) = Masm.push regs
    let pop (regs: Reg list) = Masm.pop regs
    let adjustSp (delta: int) = Masm.adjustSp delta
    let alignSp () = Masm.alignSp ()
    let pushOps (ops: Operand list) = Masm.pushOps ops
    let callReg (r: Reg) = Masm.callReg r
    let jumpReg (r: Reg) = Masm.jumpReg r
    let setCond (c: Cond) (dst: Reg) = Masm.setCond c dst
    let select (c: Cond) (dst: Reg) (ifTrue: Reg) (ifFalse: Reg) = Masm.select c Machine.W64 dst ifTrue ifFalse

// ============================================================================
// Stack words
// ============================================================================

/// Push a batch of words (registers or immediates): `Masm.pushOps` (ops.[k]
/// at [SP + 8(n-1-k)], `Abi.pushSize n` bytes, padding above).
let pushWords (ops: Operand list) : byte[] =
    if List.isEmpty ops then [||] else Masm.pushOps ops

// ============================================================================
// Value representation (tagged 64-bit words; low 3 bits are the tag)
// ============================================================================

module Value =
    /// Low bits that hold the value tag.
    let tagMask = 7L
    /// A heap reference: nonzero, tag bits 0 (a 32-bit offset from heapBase).
    let heapRefTag = 0L
    /// A Smi: (n << smiShift) | smiTag.
    let smiTag = 1L
    let smiShift = 3
    let nullBits = 2L
    let undefinedBits = 3L
    let falseBits = 4L
    let trueBits = 5L

    /// The bits of Smi n.
    let smiBits (n: int64) = (n <<< smiShift) ||| smiTag

    /// dst := Smi(src) (src a 64-bit integer that fits).
    let smiEncode (dst: Reg) (src: Reg) : byte[] =
        Array.append
            (Masm.alu Shl Machine.W64 dst src (Imm(int64 smiShift)))
            (Masm.alu Or Machine.W64 dst dst (Imm smiTag))

    /// dst := integer of Smi src (arithmetic shift).
    let smiDecode (dst: Reg) (src: Reg) : byte[] =
        Masm.alu Sar Machine.W64 dst src (Imm(int64 smiShift))

    /// Branch to `notRef` unless `v` is a heap reference (nonzero, tag 0).
    let branchUnlessHeapRef (a: Asm) (v: Reg) (notRef: Label) =
        a.Branch(CZero v, notRef)
        a.Branch(CTest(false, Machine.W64, v, Imm tagMask), notRef)

    /// Short-branch variant for tiny local sequences (< 120 bytes to `notRef`).
    let branchUnlessHeapRefShort (a: Asm) (v: Reg) (notRef: Label) =
        a.Branch(CZero v, notRef, false)
        a.Branch(CTest(false, Machine.W64, v, Imm tagMask), notRef, false)

// ============================================================================
// Heap objects
// ============================================================================

module Obj =
    /// The forwarding header: [tag = HeapTag.Forwarded][forwarded ref : u32 at +4].
    let forwardedTag = Js.IR.Types.HeapTag.Forwarded
    let forwardedRefOffset = 4

    /// dst := heap type tag (low byte of the 32-bit header word) of the object at absReg.
    /// On Little-Endian the low byte sits at +0; on Big-Endian it sits at +3.
    let loadTag (dst: Reg) (absReg: Reg) : byte[] =
        let off = if Js.Asm.Target.isBigEndian () then 3 else 0
        Masm.load Machine.W8 false dst (Mem.at absReg off)

    /// dst := the 32-bit header word of the object at absReg.
    let loadHeader (dst: Reg) (absReg: Reg) : byte[] =
        Masm.load Machine.W32 false dst (Mem.at absReg 0)

    /// dst := heapBase + ref (absolute address of a heap reference).
    let absFromRef (dst: Reg) (refReg: Reg) : byte[] = Heap.absFromOffsetBytes dst refReg

    /// Follow forwarding headers: while the object at absReg is forwarded,
    /// absReg := address of its forwarded copy. On exit tmp holds the live
    /// object's header tag byte (part of the contract: callers test it).
    let followForwarding (a: Asm) (absReg: Reg) (tmp: Reg) =
        let check = a.NewLabel()
        let ok = a.NewLabel()
        a.Bind check
        a.Emit(loadTag tmp absReg)
        a.Branch(CCmp(Ne, Machine.W64, tmp, Imm forwardedTag), ok, false)
        a.Emit(Masm.load Machine.W32 false absReg (Mem.at absReg forwardedRefOffset))
        a.Emit(absFromRef absReg absReg)
        a.Jump(check, false)
        a.Bind ok

    let followForwardingBytes (absReg: Reg) (tmp: Reg) : byte[] =
        asmBytes (fun a -> followForwarding a absReg tmp)

// ============================================================================
// The write barrier
//
// A store of a heap reference into an old object must be remembered: a nursery
// collection does not walk the old generation. The barrier marks the card (and
// the card-summary byte) of the slot written. The test is on values, not types:
// an integer that looks like a young reference dirties a card, which costs a
// scan and is otherwise harmless.
//
// slot  = absolute address of the slot (preserved);
// value = the stored 32-bit value, zero- or sign-extended;
// tmp   = a free register, or the value register when the value is not needed
//         after the store (then it is clobbered).
// No other register changes (a scratch the barrier needs is saved and restored).
// ============================================================================

module Barrier =
    let private pickScratch (busy: Reg list) =
        [ Reg.R2; Reg.R1; Reg.R0; Reg.R6; Reg.R7 ]
        |> List.find (fun r -> not (List.contains r busy))

    /// Mark the card and card-summary bytes of `slot`. Clobbers tmp; needs one
    /// more register for the table base, saved and restored around the marking
    /// (this path runs only for an old slot receiving a young reference).
    let private markCards (a: Asm) (slot: Reg) (tmp: Reg) =
        let scratch = pickScratch [ slot; tmp ]
        a.Emit(Masm.push [ scratch ])
        let markOne (shift: int) (tableField: int) =
            a.Emit(Masm.alu Sub Machine.W64 tmp slot (Rg heapBase))
            a.Emit(Masm.alu Shr Machine.W64 tmp tmp (Imm(int64 shift)))
            a.Emit(Context.loadFieldBytes scratch tableField)
            a.Emit(Masm.storeImm Machine.W8 (Mem.idx scratch tmp 1 0) 1L)
        markOne Context.CardShift Context.CardTableBase
        markOne Context.CardSummaryShift Context.CardSummaryBase
        a.Emit(Masm.pop [ scratch ])

    /// slot < [ctx OldGenBase] || slot >= [ctx OldGenEnd] -> skip
    let private skipUnlessOldSlot (a: Asm) (slot: Reg) (skip: Label) =
        a.Branch(CCmpMem(LtU, Machine.W64, slot, Context.mem Context.OldGenBase), skip, false)
        a.Branch(CCmpMem(GeU, Machine.W64, slot, Context.mem Context.OldGenEnd), skip, false)

    /// Barrier for a 32-bit (single reference) store.
    let emit (a: Asm) (slot: Reg) (value: Reg) (tmp: Reg) =
        if (Js.IR.CompileTarget.GcPolicy.current ()).WriteBarrier = Js.IR.CompileTarget.NoBarrier then
            ()
        else
            let skip = a.NewLabel()
            a.Branch(CZero value, skip, false)
            a.Branch(CTest(false, Machine.W64, value, Imm Value.tagMask), skip, false)
            skipUnlessOldSlot a slot skip
            a.Branch(CCmpMem(GeU, Machine.W64, value, Context.mem Context.YoungLimit), skip, false)
            // From here the value is no longer needed: tmp may be the value register.
            markCards a slot tmp
            a.Bind skip

    /// Barrier for a 64-bit store: it can hold two slots, or anything, so only
    /// the target is tested.
    let emitWide (a: Asm) (slot: Reg) (tmp: Reg) =
        if (Js.IR.CompileTarget.GcPolicy.current ()).WriteBarrier = Js.IR.CompileTarget.NoBarrier then
            ()
        else
            let skip = a.NewLabel()
            skipUnlessOldSlot a slot skip
            markCards a slot tmp
            a.Bind skip

    let bytes (slot: Reg) (value: Reg) (tmp: Reg) : byte[] =
        if (Js.IR.CompileTarget.GcPolicy.current ()).WriteBarrier = Js.IR.CompileTarget.NoBarrier then
            [||]
        else
            asmBytes (fun a -> emit a slot value tmp)

    let wideBytes (slot: Reg) (tmp: Reg) : byte[] =
        if (Js.IR.CompileTarget.GcPolicy.current ()).WriteBarrier = Js.IR.CompileTarget.NoBarrier then
            [||]
        else
            asmBytes (fun a -> emitWide a slot tmp)

    /// Mark every card and card-summary byte spanning `[slot + startOff, slot + endOff]`
    /// with a single old-gen check on `slot`. Preserves all registers.
    let markRangeBytes (slot: Reg) (startOff: int) (endOff: int) : byte[] =
        if (Js.IR.CompileTarget.GcPolicy.current ()).WriteBarrier = Js.IR.CompileTarget.NoBarrier || endOff < startOff then
            [||]
        else
            asmBytes (fun a ->
                let skip = a.NewLabel()
                a.Branch(CCmpMem(LtU, Machine.W64, slot, Context.mem Context.OldGenBase), skip, true)
                a.Branch(CCmpMem(GeU, Machine.W64, slot, Context.mem Context.OldGenEnd), skip, true)
                let cur = pickScratch [ slot ]
                let last = pickScratch [ slot; cur ]
                let tbl = pickScratch [ slot; cur; last ]
                a.Emit(Masm.push [ cur; last; tbl ])
                let markOne (shift: int) (tableField: int) =
                    let loop = a.NewLabel()
                    a.Emit(Masm.alu Sub Machine.W64 cur slot (Rg heapBase))
                    a.Emit(Masm.alu Add Machine.W64 last cur (Imm(int64 endOff)))
                    if startOff <> 0 then
                        a.Emit(Masm.alu Add Machine.W64 cur cur (Imm(int64 startOff)))
                    a.Emit(Masm.alu Shr Machine.W64 cur cur (Imm(int64 shift)))
                    a.Emit(Masm.alu Shr Machine.W64 last last (Imm(int64 shift)))
                    a.Emit(Context.loadFieldBytes tbl tableField)
                    a.Bind loop
                    a.Emit(Masm.storeImm Machine.W8 (Mem.idx tbl cur 1 0) 1L)
                    a.Emit(Masm.alu Add Machine.W64 cur cur (Imm 1L))
                    a.Branch(CCmp(LeU, Machine.W64, cur, Rg last), loop, false)
                markOne Context.CardShift Context.CardTableBase
                markOne Context.CardSummaryShift Context.CardSummaryBase
                a.Emit(Masm.pop [ cur; last; tbl ])
                a.Bind skip)

    /// S form of `bytes`.
    let storeBarrier (slot: Reg) (value: Reg) (tmp: Reg) : StructuredAsm.S =
        let b = bytes slot value tmp
        if b.Length = 0 then StructuredAsm.Nil else StructuredAsm.Instr b

    let storeBarrierWide (slot: Reg) (tmp: Reg) : StructuredAsm.S =
        let b = wideBytes slot tmp
        if b.Length = 0 then StructuredAsm.Nil else StructuredAsm.Instr b

// ============================================================================
// Strings and storage blocks
// ============================================================================

/// Strings (docs/HEAP-LAYOUTS.md): header word [tag:8][length:24], then the
/// UTF-16 code units from +4.
module Str =
    let lengthShift = 8
    let dataOffset = int Js.QuoteLang.TypedPtr.Offsets.StringData

    /// dst := length (code units) of the string at absReg.
    let loadLength (dst: Reg) (absReg: Reg) : byte[] =
        Array.append
            (Obj.loadHeader dst absReg)
            (Masm.alu Shr Machine.W32 dst dst (Imm(int64 lengthShift)))

    /// The code unit at a register index.
    let charAt (absReg: Reg) (index: Reg) : Mem = Mem.idx absReg index 2 dataOffset

    /// The code unit at a constant index.
    let charAtConst (absReg: Reg) (index: int) : Mem = Mem.at absReg (dataOffset + 2 * index)

/// Storage blocks (docs/HEAP-LAYOUTS.md, "Slots" / "Bytes"): [header][length:32][elements],
/// the length at +4 and the elements at +8, for both kinds.
module Block =
    let slotsTag = Js.QuoteLang.TypedPtr.Offsets.SlotsBlockTag
    let bytesTag = Js.QuoteLang.TypedPtr.Offsets.BytesBlockTag
    let lengthOffset = int Js.QuoteLang.TypedPtr.Offsets.BlockLength
    let dataOffset = int Js.QuoteLang.TypedPtr.Offsets.BlockData

    /// dst := length (elements) of the block at absReg.
    let loadLength (dst: Reg) (absReg: Reg) : byte[] =
        Masm.load Machine.W32 false dst (Mem.at absReg lengthOffset)

    /// Element `index` (a register) of `elemBytes`-wide elements.
    let elem (absReg: Reg) (index: Reg) (elemBytes: int) : Mem = Mem.idx absReg index elemBytes dataOffset

// --- section: fsharp ---

module Ref =
    /// When `value` holds a heap reference, replace it by the reference of the
    /// live object (following forwarding headers); any other value is left as
    /// it is. Clobbers absReg and tmp.
    let normalizeBytes (value: Reg) (absReg: Reg) (tmp: Reg) : byte[] =
        asmBytes (fun a ->
            let out = a.NewLabel()
            Value.branchUnlessHeapRefShort a value out
            a.Emit(Obj.absFromRef absReg value)
            Obj.followForwarding a absReg tmp
            a.Emit(Masm.alu Sub Machine.W64 value absReg (Rg heapBase))
            a.Bind out)

// --- end section: fsharp ---

// --- section: jscompile ---
// --- end section: jscompile ---

// --- section: baselinev4 ---
// --- end section: baselinev4 ---

// --- section: wasm ---
// --- end section: wasm ---
