/// The macro-assembler front door: target-neutral code emission.
///
/// `Masm.current ()` is the IMasm of `Target.current`; the lowercase functions
/// below are shorthands for its members. Emitters use ONLY this module (and
/// `Asm` for label-based emission, `Abi` for roles); never Encoding/X64Codec
/// or Arm64Asm. See docs/BACKENDS.md.
module Js.Asm.Masm

open Js.Asm.Machine
open Js.Asm.BackendInterface

let forTarget (arch: Target.Arch) : IMasm =
    match arch with
    | Target.X64 -> X64Masm.instance
    | Target.Arm64 -> Arm64Masm.instance
    | Target.Ppc64BE -> PpcCodeGen.ppc64Instance
    | Target.Ppc32BE -> PpcCodeGen.ppc32Instance

let inline current () : IMasm = forTarget Target.current

let name () = (current ()).Name
let mov w dst src = (current ()).Mov(w, dst, src)
let movImm w dst imm = (current ()).MovImm(w, dst, imm)
let movImm64Fixed dst imm = (current ()).MovImm64Fixed(dst, imm)
let load w signed dst mem = (current ()).Load(w, signed, dst, mem)
let store w mem src = (current ()).Store(w, mem, src)
let storeImm w mem imm = (current ()).StoreImm(w, mem, imm)
let lea dst mem = (current ()).Lea(dst, mem)
let aluMem op w mem b = (current ()).AluMem(op, w, mem, b)
let alu op w dst a b = (current ()).Alu(op, w, dst, a, b)
let unary op w dst src = (current ()).Unary(op, w, dst, src)
let mulHigh signed dst a b = (current ()).MulHigh(signed, dst, a, b)
let divRem signed w quot rem a b = (current ()).DivRem(signed, w, quot, rem, a, b)
let extend signed from dst src = (current ()).Extend(signed, from, dst, src)
let addFlags w dst a b = (current ()).AddFlags(w, dst, a, b)
let subFlags w dst a b = (current ()).SubFlags(w, dst, a, b)
let adc w dst a b = (current ()).Adc(w, dst, a, b)
let sbb w dst a b = (current ()).Sbb(w, dst, a, b)
let carryToReg dst = (current ()).CarryToReg(dst)
let borrowToReg dst = (current ()).BorrowToReg(dst)
let vMov dst src = (current ()).VMov(dst, src)
let vLoad dst mem = (current ()).VLoad(dst, mem)
let vStore mem src = (current ()).VStore(mem, src)
let vXor dst a b = (current ()).VXor(dst, a, b)
let vEor dst a b = (current ()).VXor(dst, a, b)
let vAnd dst a b = (current ()).VAnd(dst, a, b)
let vOr dst a b = (current ()).VOr(dst, a, b)
let vAdd32 dst a b = (current ()).VAdd32(dst, a, b)
let vAdd64 dst a b = (current ()).VAdd64(dst, a, b)
let vSub32 dst a b = (current ()).VSub32(dst, a, b)
let vSub64 dst a b = (current ()).VSub64(dst, a, b)
let vShl lane dst src count = (current ()).VShl(lane, dst, src, count)
let vShr lane dst src count = (current ()).VShr(lane, dst, src, count)
let vRotl32 dst src count = (current ()).VRotl32(dst, src, count)
let setCond cond dst = (current ()).SetCond(cond, dst)
let select cond w dst ifTrue ifFalse = (current ()).Select(cond, w, dst, ifTrue, ifFalse)
let fMov p dst src = (current ()).FMov(p, dst, src)
let fLoad p dst mem = (current ()).FLoad(p, dst, mem)
let fStore p mem src = (current ()).FStore(p, mem, src)
let fBin op p dst a b = (current ()).FBin(op, p, dst, a, b)
let fUnary op p dst src = (current ()).FUnary(op, p, dst, src)
let fConvert toPrec dst src = (current ()).FConvert(toPrec, dst, src)
let intToFloat signed w p dst src = (current ()).IntToFloat(signed, w, p, dst, src)
let floatToInt mode signed w p dst src = (current ()).FloatToInt(mode, signed, w, p, dst, src)
let fBitsToReg p dst src = (current ()).FBitsToReg(p, dst, src)
let regToFBits p dst src = (current ()).RegToFBits(p, dst, src)
let atomicLoad w dst mem = (current ()).AtomicLoad(w, dst, mem)
let atomicStore w mem src = (current ()).AtomicStore(w, mem, src)
let atomicRmw op w old mem src = (current ()).AtomicRmw(op, w, old, mem, src)
let compareExchange w old mem expected desired = (current ()).CompareExchange(w, old, mem, expected, desired)
let fence () = (current ()).Fence()

let atomicLoadOrdered (order: MemOrder) (w: Width) (dst: Reg) (mem: Mem) : byte[] =
    match Target.current with
    | Target.X64 -> X64Masm.atomicLoadOrdered order w dst mem
    | Target.Arm64 -> Arm64Masm.atomicLoadOrdered order w dst mem
    | Target.Ppc64BE | Target.Ppc32BE -> (current ()).AtomicLoad(w, dst, mem)

let atomicStoreOrdered (order: MemOrder) (w: Width) (mem: Mem) (src: Reg) : byte[] =
    match Target.current with
    | Target.X64 -> X64Masm.atomicStoreOrdered order w mem src
    | Target.Arm64 -> Arm64Masm.atomicStoreOrdered order w mem src
    | Target.Ppc64BE | Target.Ppc32BE -> (current ()).AtomicStore(w, mem, src)

let fenceOrdered (order: MemOrder) : byte[] =
    match Target.current with
    | Target.X64 -> X64Masm.fenceOrdered order
    | Target.Arm64 -> Arm64Masm.fenceOrdered order
    | Target.Ppc64BE | Target.Ppc32BE ->
        match order with
        | Relaxed -> [||]
        | _ -> (current ()).Fence()

let atomicRmwOrdered (order: MemOrder) (op: AtomicOp) (w: Width) (old: Reg) (mem: Mem) (src: Reg) : byte[] =
    match Target.current with
    | Target.Arm64 -> Arm64Masm.atomicRmwOrdered order op w old mem src
    | Target.X64 | Target.Ppc64BE | Target.Ppc32BE -> (current ()).AtomicRmw(op, w, old, mem, src)

let compareExchangeOrdered (order: MemOrder) (isWeak: bool) (w: Width) (old: Reg) (mem: Mem) (expected: Reg) (desired: Reg) : byte[] =
    match Target.current with
    | Target.Arm64 -> Arm64Masm.compareExchangeOrdered order isWeak w old mem expected desired
    | Target.X64 | Target.Ppc64BE | Target.Ppc32BE -> (current ()).CompareExchange(w, old, mem, expected, desired)
let push regs = (current ()).Push(regs)
let pushOps ops = (current ()).PushOps(ops)
let pop regs = (current ()).Pop(regs)
let adjustSp delta = (current ()).AdjustSp(delta)
let alignSp () = (current ()).AlignSp()
let enterFrame () = (current ()).EnterFrame()
let leaveFrame () = (current ()).LeaveFrame()
let callReg target = (current ()).CallReg(target)
let jumpReg target = (current ()).JumpReg(target)
let ret () = (current ()).Ret()
let branch cond long = (current ()).Branch(cond, long)
let jump long = (current ()).Jump(long)
let callRel () = (current ()).CallRel()
let callAbs () = (current ()).CallAbs()
let jumpAbs () = (current ()).JumpAbs()
let leaRel dst = (current ()).LeaRel(dst)
let patchSite code codeOffset site siteAddr targetAddr = (current ()).PatchSite(code, codeOffset, site, siteAddr, targetAddr)
let readSite code codeOffset site siteAddr = (current ()).ReadSite(code, codeOffset, site, siteAddr)
let siteReaches site siteAddr targetAddr = (current ()).SiteReaches(site, siteAddr, targetAddr)
let shortReach () = (current ()).ShortReach
let longReach () = (current ()).LongReach
let leaReach () = (current ()).LeaReach
let trap code = (current ()).Trap(code)
let breakpoint () = (current ()).Breakpoint()
let nops bytes = (current ()).Nops(bytes)
let instrAlign () = (current ()).InstrAlign
let spinHint () = (current ()).SpinHint()
let readCycleCounter dst = (current ()).ReadCycleCounter(dst)
let copyBytes dstPtr srcPtr count = (current ()).CopyBytes(dstPtr, srcPtr, count)
let fillBytes dstPtr value count = (current ()).FillBytes(dstPtr, value, count)

/// Target-idiomatic `dst = (~invertedSrc) & otherSrc`:
///   - x86_64: BMI1 `ANDN` when `Target.x64Bmi1Enabled`, safe `not+and` fallback otherwise.
///   - ARM64:  single `BIC dst, otherSrc, invertedSrc`.
///   - PPC:    fallback `not+and`.
let andn (w: Width) (dst: Reg) (invertedSrc: Reg) (otherSrc: Reg) : byte[] =
    match Target.current with
    | Target.X64 -> X64Masm.andn w dst invertedSrc otherSrc
    | Target.Arm64 -> Arm64Masm.bic w dst invertedSrc otherSrc
    | Target.Ppc64BE | Target.Ppc32BE ->
        let m = current ()
        if dst = otherSrc && dst <> invertedSrc then
            Array.concat [ m.Push [ otherSrc ]; m.Unary(Not, w, dst, invertedSrc); m.Alu(And, w, dst, dst, Rg otherSrc); m.Pop [ otherSrc ] ]
        else
            Array.concat [ m.Unary(Not, w, dst, invertedSrc); m.Alu(And, w, dst, dst, Rg otherSrc) ]

/// ARM64 fused multiply-add / multiply-sub (`dst = acc +/- mulA * mulB`).
/// Only call when `Target.isArm64 ()`.
let arm64MaddMsub (isSub: bool) (w: Width) (dst: Reg) (mulA: Reg) (mulB: Reg) (acc: Reg) : byte[] =
    Arm64Masm.maddMsub isSub w dst mulA mulB acc

/// ARM64 shifted-register ALU (`dst = a op (b shift #amt)`).
/// Only call when `Target.isArm64 ()`.
let arm64ShiftedAlu (op: AluOp) (w: Width) (dst: Reg) (a: Reg) (b: Reg) (sh: Arm64Asm.Shift) (amt: int) : byte[] =
    Arm64Masm.shiftedAlu op w dst a b sh amt

// ============================================================================
// Label-based emission
// ============================================================================

/// A code position inside one `Asm`, bound once.
type Label internal (id: int) =
    member val Pos = -1 with get, set
    member val internal Pending: System.Collections.Generic.List<Site> = null with get, set
    member _.Id = id
    member l.IsBound = l.Pos >= 0

/// A target the emitted code refers to that is outside the buffer (an absolute
/// address: a runtime routine, another code blob, a native function). Applied
/// when the code is written to its final address (JitCompiler).
[<Struct>]
type ExternalSite = { Site: Site; Target: int64 }

/// Imperative, label-based emitter over a CodeBuffer. Branches/calls/LEAs to
/// labels are patched by the backend when the label is bound (or immediately,
/// for bound labels); nobody computes displacements by hand.
///
///   let a = Asm(buf)
///   let slow = a.NewLabel()
///   a.Branch(CCmp(Eq, W64, Reg.R1, Imm 0L), slow)
///   a.Emit(Masm.alu Add W64 Reg.R0 Reg.R0 (Imm 1L))
///   a.Bind slow
type Asm(buf: Encoding.CodeBuffer) =
    let masm = current ()
#if RBT
    let direct = Target.isX64 ()
#else
    let direct = masm :? X64Masm.X64Masm
#endif
    let mutable nextId = 0
    let mutable unresolvedCount = 0
    let unresolvedLabels = System.Collections.Generic.List<Label>()
    let external = System.Collections.Generic.List<ExternalSite>()

    let place (bytes: byte[], site: Site) =
        let start = buf.Position
        buf.Emit bytes
        { site with Pos = start + site.Pos }

    let patch (site: Site) (target: int) =
        masm.PatchSite(buf.RawBuffer, 0, site, int64 site.Pos, int64 target)

    let refer (l: Label) (site: Site) =
        if l.IsBound then
            patch site l.Pos
        else
            let mutable q = l.Pending
            if isNull q then
                q <- System.Collections.Generic.List<Site>(2)
                l.Pending <- q
                unresolvedLabels.Add l
            q.Add site
            unresolvedCount <- unresolvedCount + 1

    new() = Asm(new Encoding.CodeBuffer())

    member _.Buffer = buf
    member _.Masm = masm
    member _.Position = buf.Position
    member _.Emit(bytes: byte[]) = buf.Emit bytes

    // Avoid a temporary instruction array when the backend can append to buf.
    member _.Mov(w, dst, src) =
        if direct then X64Masm.emitMov buf w dst src
        else buf.Emit(masm.Mov(w, dst, src))
    member _.MovImm(w, dst, imm) =
        if direct then X64Masm.emitMovImm buf w dst imm
        else buf.Emit(masm.MovImm(w, dst, imm))
    member _.Load(w, signed, dst, mem) =
        if direct then X64Masm.emitLoad buf w signed dst mem
        else buf.Emit(masm.Load(w, signed, dst, mem))
    member _.Store(w, mem, src) =
        if direct then X64Masm.emitStore buf w mem src
        else buf.Emit(masm.Store(w, mem, src))
    member _.StoreImm(w, mem, imm) =
        if direct then X64Masm.emitStoreImm buf w mem imm
        else buf.Emit(masm.StoreImm(w, mem, imm))
    member _.Lea(dst, mem) =
        if direct then X64Masm.emitLea buf dst mem
        else buf.Emit(masm.Lea(dst, mem))
    member _.Alu(op, w, dst, a, b) =
        if direct then X64Masm.emitAlu buf op w dst a b
        else buf.Emit(masm.Alu(op, w, dst, a, b))

    member _.NewLabel() =
        nextId <- nextId + 1
        Label(nextId)

    /// Bind `l` at the current position and resolve every reference to it.
    member _.Bind(l: Label) =
        if l.IsBound then invalidOp (sprintf "label %d bound twice" l.Id)
        l.Pos <- buf.Position
        let q = l.Pending
        if not (isNull q) then
            for i = 0 to q.Count - 1 do
                patch q.[i] l.Pos
            unresolvedCount <- unresolvedCount - q.Count
            l.Pending <- null

    /// Conditional branch to `l`. `long` = false uses the short reach
    /// (`IMasm.ShortReach`); use it only when the distance is known small.
    member _.Branch(cond: Cond, l: Label, ?long: bool) =
        refer l (place (masm.Branch(cond, defaultArg long true)))

    member _.Jump(l: Label, ?long: bool) =
        refer l (place (masm.Jump(defaultArg long true)))

    member _.Call(l: Label) = refer l (place (masm.CallRel()))

    /// dst := address of `l`.
    member _.LeaLabel(dst: Reg, l: Label) = refer l (place (masm.LeaRel dst))

    /// Call / jump to an absolute address, resolved when the code is written.
    member _.CallAbs(target: int64) = external.Add({ Site = place (masm.CallAbs()); Target = target })
    member _.JumpAbs(target: int64) = external.Add({ Site = place (masm.JumpAbs()); Target = target })

    /// dst := absolute address `value`, as a patchable fixed-size immediate
    /// recorded as an external site (relocated on snapshot reload / write).
    member _.MovAddr(dst: Reg, value: int64) =
        external.Add({ Site = place (masm.MovImm64Fixed(dst, uint64 value)); Target = value })

    /// Record a site the caller emitted itself, to be resolved to `target` at write time.
    member _.AddExternal(site: Site, target: int64) = external.Add({ Site = site; Target = target })

    member _.ExternalSites : ExternalSite list = List.ofSeq external
    member _.ExternalSitesList : System.Collections.Generic.IReadOnlyList<ExternalSite> = external

    /// Throws if a referenced label was never bound.
    member _.CheckResolved() =
        if unresolvedCount > 0 then
            let mutable firstLabelId = -1
            let mutable i = 0
            while firstLabelId < 0 && i < unresolvedLabels.Count do
                let l = unresolvedLabels.[i]
                if not l.IsBound then firstLabelId <- l.Id
                i <- i + 1
            failwithf "Asm: %d unresolved label reference(s) (first: label %d)" unresolvedCount firstLabelId
