module Js.Compile.BaselineV4

open System
open System.Collections.Generic
open System.Diagnostics
open System.Runtime.InteropServices
open System.Threading
open Js.Asm
open Js.Asm.Machine
open Js.Asm.BackendInterface
open Js.Asm.Jit
open Js.Compile.JsIR

// ============================================================================
// Target-neutral code generation for the baseline tier (docs/BACKENDS.md)
// ============================================================================
//
// Everything below emits through Masm (via `B4Asm`), never through an encoder:
// abstract registers, fused conditions, label/site patching by the backend.
//
// REGISTER ROLES (abstract registers; the same on every target)
//   evalSp   = R13  B4 eval-stack (operand stack) pointer: points one past the
//                   top value; the stack grows UP. Builtins do not preserve it,
//                   so every builtin call saves it in its argument batch.
//   heapBase = JitConvention.heapBase (R14): the RuntimeContext sits below it.
//   allocPtr = JitConvention.allocPtr (R12): bump-allocation pointer.
//   R0 / R2  stack cache (top / next of stack); R0 is also JitConvention.result
//            of every JIT-internal call (words, builtins, JS functions).
//   FP       the JS function frame (body code) or, inside a framed word, the
//            word's own frame record ([FP] = the JS frame).
//   Everything else (R1, R3, R6..R11, R15) is a temporary; R3/R15 survive
//   builtin calls (JitConvention.jitPreserved). R11 is the B4Asm scratch.
//
// OPERAND STACK DESIGN (why B4 is target-neutral on a 16-byte-granule SP)
//   The eval stack is NOT the machine stack. Each JS frame reserves, once, in
//   its prologue, a frame area of `frameBytes` (a multiple of 16) below its
//   locals: [SP_body, SP_body + frameBytes). The eval stack occupies it from
//   the bottom upward, addressed through `vsp` (R13): push = store [vsp]; vsp
//   += 8, pop = vsp -= 8; load [vsp]. Its maximum depth is known per function
//   (stmtListValueStackSlots, with headroom), so it never moves SP. The base
//   (SP_body) is recorded in the frame at EvalBaseDisp; the GC scans
//   [EvalBase, vsp + consumed) through the root descriptor (below), exactly as
//   before, on both targets.
//   The machine stack (SP) only moves by whole 16-byte granules on every target:
//     * the prologue/epilogue (enterFrame + Masm.push of 4 callee-saved regs:
//       32 bytes; frame reservation rounded to 16),
//     * handler records (64 bytes) at try entry/exit and catch entry,
//     * root descriptors (4 words, 32 bytes) published around call-outs,
//     * batched builtin-argument pushes (`Masm.push`, padded by the backend to
//       `Abi.pushSize`), with x64 call alignment from the tracked depth
//       (`B4Asm.Depth`, `Abi.callAlignPad`).
//   So SP stays 16-aligned in body code at every threaded call on both
//   targets; nothing ever pushes a single 8-byte word.
//
// THREADED WORDS
//   A word is a shared code blob called from function bodies (`CallAbs`).
//   A word that calls anything (builtin, collector, native) is FRAMED: it runs
//   `enterFrame` on entry (on AArch64 that saves the link register) and
//   `leaveFrame` before every return; inside it the JS frame pointer is [FP]
//   (`B4Asm.JsFp`). Leaf words are frameless and never touch SP.
//
//   Function bodies and the program body share one frame layout: enterFrame,
//   Masm.push [R12; R13; R14; R15] ([FP-8] .. [FP-32]), the frame-size
//   reservation (a patched immediate), the B4Frame slots below.
//   Epilogue: SP := FP - 32, pop, leaveFrame, ret.
//
// NATIVE BOUNDARY
//   Program entry (from .NET) and calls to .NET callbacks / native functions
//   use `Abi.arg i` / `Abi.ret ()` (on AArch64 `Abi.ret () = Abi.arg 0`), an
//   aligned SP, and no thunks. The program entry is a JitConvention ENTRY
//   frame (context in Abi.arg 0; JitConvention.managedPreserved saved with one
//   push; recorded in Context.EntryRBP) that calls the program body; every
//   uncaught-throw unwinder restores it with JitConvention.Frame helpers.
//   The GC trampoline and the lazy-compile / engine-frames callbacks are .NET
//   function pointers called like any native function.
//
// BRANCHES AND PATCHING
//   Conditions are fused (`Branch(Cond)`, `SetCond`, `MovIf`); nothing relies
//   on flags between instructions. In-buffer targets are Masm Sites patched by
//   the backend; out-of-buffer calls/jumps are Asm external sites resolved when
//   the code is written (JitCompiler.WriteCodeWithSites / ...SliceWithSites).
//   Values known only after the body (frame size, root table) are
//   MovImm64Fixed sites patched in the buffer.
// ============================================================================

type private MAsm = Js.Asm.Masm.Asm

/// How the code being emitted relates to the JS function frame.
type private B4FrameMode =
    /// Function body (or entry stub): FP is the JS frame.
    | BodyFrame
    /// A threaded word that calls nothing: FP is still the JS frame, the return
    /// address may be in a link register, SP must not move.
    | LeafWord
    /// A threaded word that has run enterFrame: [FP] is the JS frame.
    | FramedWord

/// Emission buffer for B4 code: a Masm `Asm` plus B4 conveniences. Every
/// member emits target-neutral Masm operations; positions are buffer offsets
/// and branch sites are patched by the backend (`IMasm.PatchSite`).
[<AllowNullLiteral>]
type private B4Asm(mode: B4FrameMode) =
    let a = MAsm()
    let m = Js.Asm.Masm.current ()
    /// Bytes the machine stack holds below the caller's call-aligned SP (every
    /// B4 buffer starts at a called entry: a function body, an entry stub or a
    /// word, so the return address is the first thing below it). Maintained by
    /// Push/Pop/AdjustSp/EnterFrame (the body's frame reservation is a multiple
    /// of 16 and not counted); used for x64 call alignment (Abi.callAlignPad).
    let mutable depth = (Abi.current ()).CallPushBytes
    let mutable frameMode = mode

    new() = B4Asm(BodyFrame)

    /// A threaded word's buffer. `callsOut`: the word calls something, so it is
    /// framed (enterFrame here, leaveFrame at every `Return`).
    static member Word(callsOut: bool) =
        let x = B4Asm(if callsOut then FramedWord else LeafWord)
        if callsOut then x.EnterFrame()
        x

    member _.Asm = a
    member _.Masm = m
    member _.Mode with get () = frameMode and set v = frameMode <- v
    member _.Depth with get () = depth and set v = depth <- v
    member _.Position = a.Position
    member _.Emit(bytes: byte[]) = a.Emit bytes
    member _.ToArray() = a.Buffer.ToArray()
    member _.ExternalSites : Js.Asm.Masm.ExternalSite list = a.ExternalSites
    member _.ExternalSitesList : System.Collections.Generic.IReadOnlyList<Js.Asm.Masm.ExternalSite> = a.ExternalSitesList

    // ---- moves ----
    /// In a framed word, Mov from FP reads the JS frame pointer ([FP]).
    member _.Mov(d: Reg, s: Reg) =
        if s = Reg.FP && frameMode = FramedWord then a.Emit(m.Load(W64, false, d, Mem.at Reg.FP 0))
        elif d <> s then a.Emit(m.Mov(W64, d, s))
    /// d := zero-extended low 32 bits of s.
    member _.Mov32(d: Reg, s: Reg) = a.Emit(m.Mov(W32, d, s))
    /// d := sign-extended low 32 bits of s.
    member _.Sext32(d: Reg, s: Reg) = a.Emit(m.Extend(true, W32, d, s))
    member _.MovImm(d: Reg, imm: int64) = a.Emit(m.MovImm(W64, d, imm))
    member _.MovImm32(d: Reg, imm: uint32) = a.Emit(m.MovImm(W32, d, int64 imm))
    member _.Zero(d: Reg) = a.Emit(m.MovImm(W32, d, 0L))

    // ---- memory ----
    // In a FRAMED word an FP base denotes the JS function frame, whose pointer
    // is [FP]: it is loaded into R11 first (R11 must then not be an operand).
    member private _.Base(b: Reg, users: Reg list) =
        if b = Reg.FP && frameMode = FramedWord then
            if List.contains Reg.R11 users then failwith "B4Asm: R11 used with a JS-frame operand in a framed word"
            a.Emit(m.Load(W64, false, Reg.R11, Mem.at Reg.FP 0))
            Reg.R11
        else b
    member x.Load(d: Reg, b: Reg, disp: int) = a.Emit(m.Load(W64, false, d, Mem.at (x.Base(b, [])) disp))
    member x.Load32(d: Reg, b: Reg, disp: int) = a.Emit(m.Load(W32, false, d, Mem.at (x.Base(b, [])) disp))
    member x.Load32s(d: Reg, b: Reg, disp: int) = a.Emit(m.Load(W32, true, d, Mem.at (x.Base(b, [])) disp))
    member x.Load16(d: Reg, b: Reg, disp: int) = a.Emit(m.Load(W16, false, d, Mem.at (x.Base(b, [])) disp))
    member x.Load8(d: Reg, b: Reg, disp: int) = a.Emit(m.Load(W8, false, d, Mem.at (x.Base(b, [])) disp))
    member x.Load8s(d: Reg, b: Reg, disp: int) = a.Emit(m.Load(W8, true, d, Mem.at (x.Base(b, [])) disp))
    member x.LoadX(w: Width, signed: bool, d: Reg, b: Reg, i: Reg, scale: int, disp: int) =
        a.Emit(m.Load(w, signed, d, Mem.idx (x.Base(b, [ i ])) i scale disp))
    member x.Store(b: Reg, disp: int, s: Reg) = a.Emit(m.Store(W64, Mem.at (x.Base(b, [ s ])) disp, s))
    member x.Store32(b: Reg, disp: int, s: Reg) = a.Emit(m.Store(W32, Mem.at (x.Base(b, [ s ])) disp, s))
    member x.Store16(b: Reg, disp: int, s: Reg) = a.Emit(m.Store(W16, Mem.at (x.Base(b, [ s ])) disp, s))
    member x.Store8(b: Reg, disp: int, s: Reg) = a.Emit(m.Store(W8, Mem.at (x.Base(b, [ s ])) disp, s))
    member x.StoreX(w: Width, b: Reg, i: Reg, scale: int, disp: int, s: Reg) =
        a.Emit(m.Store(w, Mem.idx (x.Base(b, [ i; s ])) i scale disp, s))
    member x.StoreImm(w: Width, b: Reg, disp: int, imm: int64) = a.Emit(m.StoreImm(w, Mem.at (x.Base(b, [])) disp, imm))
    member x.Lea(d: Reg, b: Reg, disp: int) = a.Emit(m.Lea(d, Mem.at (x.Base(b, [])) disp))
    member x.LeaX(d: Reg, b: Reg, i: Reg, scale: int, disp: int) = a.Emit(m.Lea(d, Mem.idx (x.Base(b, [ i ])) i scale disp))
    member x.FLoad(f: FReg, b: Reg, disp: int) = a.Emit(m.FLoad(Double, f, Mem.at (x.Base(b, [])) disp))
    member x.FStore(b: Reg, disp: int, f: FReg) = a.Emit(m.FStore(Double, Mem.at (x.Base(b, [])) disp, f))

    // ---- integer arithmetic (two-address conveniences; W64 unless suffixed 32) ----
    member _.Alu(op: AluOp, w: Width, d: Reg, x: Reg, y: Operand) = a.Emit(m.Alu(op, w, d, x, y))
    member x.Add(d: Reg, imm: int) = if imm <> 0 then x.Alu(Add, W64, d, d, Imm(int64 imm))
    member x.Sub(d: Reg, imm: int) = if imm <> 0 then x.Alu(Sub, W64, d, d, Imm(int64 imm))
    member x.And(d: Reg, imm: int) = x.Alu(And, W64, d, d, Imm(int64 imm))
    member x.Or(d: Reg, imm: int) = x.Alu(Or, W64, d, d, Imm(int64 imm))
    member x.Xor(d: Reg, imm: int) = x.Alu(Xor, W64, d, d, Imm(int64 imm))
    member x.Shl(d: Reg, n: int) = x.Alu(Shl, W64, d, d, Imm(int64 n))
    member x.Shr(d: Reg, n: int) = x.Alu(Shr, W64, d, d, Imm(int64 n))
    member x.Sar(d: Reg, n: int) = x.Alu(Sar, W64, d, d, Imm(int64 n))
    member x.AddR(d: Reg, s: Reg) = x.Alu(Add, W64, d, d, Rg s)
    member x.SubR(d: Reg, s: Reg) = x.Alu(Sub, W64, d, d, Rg s)
    member x.AndR(d: Reg, s: Reg) = x.Alu(And, W64, d, d, Rg s)
    member x.OrR(d: Reg, s: Reg) = x.Alu(Or, W64, d, d, Rg s)
    member x.XorR(d: Reg, s: Reg) = x.Alu(Xor, W64, d, d, Rg s)
    member x.MulR(d: Reg, s: Reg) = x.Alu(Mul, W64, d, d, Rg s)
    member x.Add32(d: Reg, imm: int) = x.Alu(Add, W32, d, d, Imm(int64 imm))
    member x.Sub32(d: Reg, imm: int) = x.Alu(Sub, W32, d, d, Imm(int64 imm))
    member x.And32(d: Reg, imm: int) = x.Alu(And, W32, d, d, Imm(int64 imm))
    member x.Or32(d: Reg, imm: int) = x.Alu(Or, W32, d, d, Imm(int64 imm))
    member x.Shl32(d: Reg, n: int) = x.Alu(Shl, W32, d, d, Imm(int64 n))
    member x.Shr32(d: Reg, n: int) = x.Alu(Shr, W32, d, d, Imm(int64 n))
    member x.Sar32(d: Reg, n: int) = x.Alu(Sar, W32, d, d, Imm(int64 n))
    member x.AddR32(d: Reg, s: Reg) = x.Alu(Add, W32, d, d, Rg s)
    member x.SubR32(d: Reg, s: Reg) = x.Alu(Sub, W32, d, d, Rg s)
    member x.AndR32(d: Reg, s: Reg) = x.Alu(And, W32, d, d, Rg s)
    member x.OrR32(d: Reg, s: Reg) = x.Alu(Or, W32, d, d, Rg s)
    member x.XorR32(d: Reg, s: Reg) = x.Alu(Xor, W32, d, d, Rg s)
    member x.MulR32(d: Reg, s: Reg) = x.Alu(Mul, W32, d, d, Rg s)
    member x.ShlR32(d: Reg, s: Reg) = x.Alu(Shl, W32, d, d, Rg s)
    member x.ShrR32(d: Reg, s: Reg) = x.Alu(Shr, W32, d, d, Rg s)
    member x.SarR32(d: Reg, s: Reg) = x.Alu(Sar, W32, d, d, Rg s)
    member _.Neg(w: Width, d: Reg) = a.Emit(m.Unary(Neg, w, d, d))
    member _.Not(w: Width, d: Reg) = a.Emit(m.Unary(Not, w, d, d))
    member _.SetCond(c: Cond, d: Reg) = a.Emit(m.SetCond(c, d))
    /// d := c ? s : d
    member _.MovIf(c: Cond, d: Reg, s: Reg) = a.Emit(m.Select(c, W64, d, s, d))

    // ---- branches: sites are patched by the backend ----
    member _.Place(bytes: byte[], site: Site) =
        let start = a.Position
        a.Emit bytes
        { site with Pos = start + site.Pos }
    /// Fill a branch / LeaRel site emitted into this buffer with a buffer position.
    member _.PatchTo(site: Site, target: int) =
        m.PatchSite(a.Buffer.RawBuffer, 0, site, int64 site.Pos, int64 target)
    member x.PatchHere(site: Site) = x.PatchTo(site, a.Position)
    member x.PatchAllHere(sites: seq<Site>) = for s in sites do x.PatchHere s
    member x.PatchAllTo(sites: seq<Site>, target: int) = for s in sites do x.PatchTo(s, target)
    /// Conditional branch (long reach) to be patched later.
    member x.Branch(c: Cond) : Site = x.Place(m.Branch(c, true))
    member x.Jump() : Site = x.Place(m.Jump(true))
    member x.BranchTo(c: Cond, target: int) = x.PatchTo(x.Branch c, target)
    member x.JumpTo(target: int) = x.PatchTo(x.Jump(), target)
    /// Trap (diagnostic) unless `c` holds.
    member x.TrapUnless(c: Cond) =
        let s = x.Place(m.Branch(c, false))
        a.Emit(m.Trap 0)
        x.PatchHere s
    member _.Trap() = a.Emit(m.Trap 0)
    /// d := address of a code position in this buffer, patched later.
    member x.LeaSite(d: Reg) : Site = x.Place(m.LeaRel d)

    // ---- calls ----
    /// Call an absolute address (runtime word, builtin, native function), resolved at write time.
    member _.CallAbs(target: int64) = a.CallAbs target
    member _.JumpAbs(target: int64) = a.JumpAbs target
    /// d := absolute address, recorded as an external site (relocatable).
    member _.MovAddr(d: Reg, target: int64) = a.MovAddr(d, target)
    member _.CallReg(r: Reg) = a.Emit(m.CallReg r)
    member _.JumpReg(r: Reg) = a.Emit(m.JumpReg r)
    /// Fixed-size 64-bit immediate whose value is filled later (`PatchImm`).
    member x.MovImmLater(d: Reg) : Site = x.Place(m.MovImm64Fixed(d, 0UL))
    member _.PatchImm(site: Site, value: int64) =
        m.PatchSite(a.Buffer.RawBuffer, 0, site, int64 site.Pos, value)

    // ---- machine stack (granule-aware, batched) ----
    member _.Push(regs: Reg list) =
        if not regs.IsEmpty then
            a.Emit(m.Push regs)
            depth <- depth + Abi.pushSize regs.Length
    member _.Pop(regs: Reg list) =
        if not regs.IsEmpty then
            a.Emit(m.Pop regs)
            depth <- depth - Abi.pushSize regs.Length
    member _.AdjustSp(delta: int) =
        if delta <> 0 then
            a.Emit(m.AdjustSp delta)
            depth <- depth - delta
    member _.EnterFrame() =
        a.Emit(m.EnterFrame())
        // A frame record is two words including the return address.
        depth <- depth + 16 - (Abi.current ()).CallPushBytes
    member _.LeaveFrame() =
        a.Emit(m.LeaveFrame())
        depth <- depth - 16 + (Abi.current ()).CallPushBytes
    /// Padding to subtract before pushing `n` argument words so SP is call-aligned.
    member _.CallPadFor(n: int) = Abi.callAlignPad (depth + Abi.pushSize n)
    member _.Ret() = a.Emit(m.Ret())

    /// dst := the JS function frame pointer.
    member x.JsFp(dst: Reg) =
        match frameMode with
        | FramedWord -> a.Emit(m.Load(W64, false, dst, Mem.at Reg.FP 0))
        | _ -> x.Mov(dst, Reg.FP)

    /// Return from the code being emitted (a framed word leaves its frame first).
    member x.Return() =
        match frameMode with
        | FramedWord -> x.LeaveFrame()
        | _ -> ()
        a.Emit(m.Ret())
        // Code after a return is reached by a branch from frame-state code.
        match frameMode with
        | FramedWord -> depth <- depth + 16 - (Abi.current ()).CallPushBytes
        | _ -> ()

/// Fused-condition shorthands (x64 cmp/test + jcc pairs become one of these).
/// Register roles. R12 / R14 are the JIT-wide allocation pointer and heap base
/// (JitConvention; the RuntimeContext sits just below the heap base, hence the
/// negative context displacements). R13 is B4's own eval-stack pointer.
let private allocPtr = Js.IR.JitConvention.allocPtr
let private heapBase = Js.IR.JitConvention.heapBase
let private evalSp = Reg.R13

[<Literal>]
let private heapMagicStandard = 0x42
[<Literal>]
let private heapMagicCallMeta = 0x43
[<Literal>]
let private heapTagNumber = 0
[<Literal>]
let private heapTagObject = 2
[<Literal>]
let private heapTagFunction = 3
[<Literal>]
let private heapTagArray = 4
[<Literal>]
let private heapTagProps = 8
[<Literal>]
let private jsArrayHeaderOffset = 0
[<Literal>]
let private jsArrayCapacityOffset = 4
[<Literal>]
let private jsArrayElementsOffset = 8

let private packedHeapHeader (tag: int) (magic: int) (slotCount: int) : int64 =
    int64 tag ||| (int64 magic <<< 8) ||| (int64 slotCount <<< 16)

let private packedHeapHeaderBase (tag: int) (magic: int) : int =
    tag ||| (magic <<< 8)

let private freshHeapNumberHeader : uint32 =
    uint32 (packedHeapHeaderBase heapTagNumber heapMagicStandard)

let private freshJsArrayHeaderBase : int =
    packedHeapHeaderBase heapTagArray heapMagicStandard

/// Initialize a freshly bump-allocated small JS array's header word (+0) and
/// explicit Smi-tagged capacity word (+4). Both `lengthReg` and `capacityReg`
/// are required so +4 capacity can never be omitted or left zero.
let private emitFreshJsArrayHeader
    (buf: B4Asm)
    (dstPtr: Reg)
    (lengthReg: Reg)
    (capacityReg: Reg)
    (scratch: Reg) =
    buf.Mov(scratch, lengthReg)
    buf.Shl(scratch, 16)
    buf.Or(scratch, freshJsArrayHeaderBase)
    buf.Store32(dstPtr, jsArrayHeaderOffset, scratch)  // gc-store: fresh
    buf.Mov(scratch, capacityReg)
    buf.Shl(scratch, 3)
    buf.Or(scratch, 1)
    buf.Store32(dstPtr, jsArrayCapacityOffset, scratch)  // gc-store: fresh

module private C =
    let cmpI (c: Cmp) (r: Reg) (imm: int) = CCmp(c, W64, r, Imm(int64 imm))
    let cmpI64 (c: Cmp) (r: Reg) (imm: int64) = CCmp(c, W64, r, Imm imm)
    let cmpR (c: Cmp) (x: Reg) (y: Reg) = CCmp(c, W64, x, Rg y)
    let cmpI32 (c: Cmp) (r: Reg) (imm: int) = CCmp(c, W32, r, Imm(int64 imm))
    let cmpR32 (c: Cmp) (x: Reg) (y: Reg) = CCmp(c, W32, x, Rg y)
    /// (x AND y) == 0 / != 0
    let testZ (x: Reg) (y: Reg) = CTest(true, W64, x, Rg y)
    let testNZ (x: Reg) (y: Reg) = CTest(false, W64, x, Rg y)
    let testIZ (x: Reg) (imm: int) = CTest(true, W64, x, Imm(int64 imm))
    let testINZ (x: Reg) (imm: int) = CTest(false, W64, x, Imm(int64 imm))
    let testZ32 (x: Reg) (y: Reg) = CTest(true, W32, x, Rg y)
    let testNZ32 (x: Reg) (y: Reg) = CTest(false, W32, x, Rg y)
    let testIZ32 (x: Reg) (imm: int) = CTest(true, W32, x, Imm(int64 imm))
    let testINZ32 (x: Reg) (imm: int) = CTest(false, W32, x, Imm(int64 imm))
    let isZero (r: Reg) = CTest(true, W64, r, Rg r)
    let notZero (r: Reg) = CTest(false, W64, r, Rg r)

type CompileProfile = {
    AnalyzeUs: int64
    StackSlotsUs: int64
    InitUs: int64
    HoistUs: int64
    BodyUs: int64
    FinishUs: int64
    NestedFunctionCount: int
    NestedFunctionBytes: int
    NestedFunctionWriteUs: int64
}

type CompileResult = {
    Code: byte[]
    /// Out-of-buffer call/jump/address sites: write with JitCompiler.WriteCodeWithSites.
    Sites: Js.Asm.Masm.ExternalSite list
    WordCount: int
    UnsupportedCount: int
    Profile: CompileProfile
    /// Where the code's statements start: (code offset, source id, line, column), for
    /// FuncTable.registerCodePositions once the code is written.
    Positions: struct(int * int * int * int) list
}

type private CompileProfileAccumulator = {
    mutable NestedFunctionCount: int
    mutable NestedFunctionBytes: int
    mutable NestedFunctionWriteTicks: int64
}

// First-call timings only. Preparation includes materializing cold syntax and
// its concrete layout, sizing the stack and setting up the emitter.
type private LazyBodyProfile = {
    mutable Prepared: int64
    mutable Emitted: int64
    mutable CodeBytes: int
}

let private profileLazyBodies = System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_LAZY_PROFILE") = "1"

let private emptyCompileProfile = {
    AnalyzeUs = 0L
    StackSlotsUs = 0L
    InitUs = 0L
    HoistUs = 0L
    BodyUs = 0L
    FinishUs = 0L
    NestedFunctionCount = 0
    NestedFunctionBytes = 0
    NestedFunctionWriteUs = 0L
}

let private ticksToUs ticks =
    ticks * 1000000L / Stopwatch.Frequency

let private measureTicks enabled (work: unit -> 'T) =
    if enabled then
        let start = Stopwatch.GetTimestamp()
        let result = work()
        result, Stopwatch.GetTimestamp() - start
    else
        work(), 0L

let private measureUnitTicks enabled (work: unit -> unit) =
    if enabled then
        let start = Stopwatch.GetTimestamp()
        work()
        Stopwatch.GetTimestamp() - start
    else
        work()
        0L

type private JumpTarget = {
    Patches: ResizeArray<Site>
    HandlerDepth: int
}

type private LoopControl = {
    BreakTarget: JumpTarget
    ContinueTarget: JumpTarget
}

type private LabelTarget = {
    BreakTarget: JumpTarget
    ContinueTarget: JumpTarget option
}

/// One `try ... finally` whose protected region (the try body and, if present, the
/// catch body) is being emitted. Every way of leaving that region records a
/// completion in two rooted frame temps and jumps to the single emitted copy of
/// the finally body; the dispatch after the body continues the completion.
type private FinallyScope = {
    /// ActiveExceptionHandlers outside the try. The finally body runs at this depth,
    /// and every jump target with HandlerDepth <= this lies outside the try.
    HandlerDepth: int
    /// Completion kind (tagged smi): 0 normal, 1 throw, 2 return, 3+i jump to JumpExits.[i].
    KindTemp: string
    /// Completion value: the return value or the exception.
    ValueTemp: string
    /// Jumps into the finally body, patched when it is emitted.
    EntryPatches: ResizeArray<Site>
    mutable HasReturn: bool
    /// break/continue targets outside the try that the protected region jumps to.
    JumpExits: ResizeArray<JumpTarget>
}

/// A handler record that is live in the frame while some region is emitted. A resume
/// stub re-pushes one record per live entry, so it needs the two code positions the
/// record points at. Both are known by the time the stubs are emitted.
type private HandlerRecordInfo = {
    mutable RestoreStubPos: int
    mutable TargetPos: int
}

/// One suspension site of a suspendable function (docs/SUSPENSION-DESIGN.md).
type private SuspendSite = {
    /// Handler records live at the site, outermost first.
    Handlers: HandlerRecordInfo list
    /// Where execution continues once the frame is restored.
    mutable ResumePos: int
}

/// Per-function state of the suspend/resume mechanism; present exactly for
/// suspendable functions.
type private SuspendState = {
    /// FuncTable index of the resume entry of this code blob.
    ResumeFuncIdx: int
    /// Site 0 is the start site; every yield adds one.
    Sites: ResizeArray<SuspendSite>
    /// Handler records live at the current emit position, innermost first.
    mutable HandlerStack: HandlerRecordInfo list
    /// An async function on activations (stage S4): the start site hands the
    /// activation to the async driver (`asyncStart`), which settles a promise,
    /// instead of the generator driver. Completion is the same for both: the driver
    /// calls the resume entry protected.
    Kind: FuncKind
}

type PreparedTierPublish = unit -> int64

type TieringOptions = {
    CallThreshold: int
    BackedgeThreshold: int
    Trace: bool
    /// The optional native cell is an execution witness, present only in trace mode.
    /// Produces a main-thread publisher (writes code, registers blocks/perfmap, returns entry addr).
    PrepareFunction: int64 -> FuncDef -> Set<string> -> Map<string, int * bool> -> Map<string, int * int * bool> -> int64 option -> (unit -> bool) -> Result<PreparedTierPublish, string>
    PrepareLoop: int64 -> FuncDef -> Stmt -> string list -> Set<string> -> Map<string, int * bool> -> Map<string, int * int * bool> -> int64 option -> (unit -> bool) -> Result<PreparedTierPublish, string>
}

type private ThreadedEmitter = {
    Jit: JitCompiler
    Buffer: B4Asm
    Locals: System.Collections.Generic.Dictionary<string, int32>
    Layout: FunctionLayout
    FunctionName: string
    FunctionIndex: int option
    GlobalLexicals: Set<string>
    Parameters: string list
    /// Canonical frame slot order, in JsIR declaration order (never name-sorted).
    SnapshotLocals: string list
    RestFrameReadNames: Set<string>
    PlainArgumentsNames: Set<string>
    /// Some for a suspendable function (a generator): its frame can be saved into an
    /// activation and restored through the resume entry.
    Suspend: SuspendState option
    ShapeRegistry: Js.Object.Shape.ShapeRegistry option
    SyncShapeTable: (Js.Object.Shape.ShapeRegistry -> unit) option
    DeferFunctionBodies: bool
    LazyStubBatch: ResizeArray<string * int> option
    mutable StackBytes: int
    StackSizePatches: ResizeArray<Site>
    LocalRootTablePatches: ResizeArray<Site>
    LocalRootCountPatches: ResizeArray<Site>
    /// Number of rooted slots the prologue gives a defined value: the frame's own
    /// (negative) displacements. Caller-pushed slots in the table - `this` - arrive
    /// initialised and must not be overwritten.
    LocalRootInitCountPatches: ResizeArray<Site>
    LocalRootDisps: HashSet<int32>
    /// Rest elements read by constant index without materialising the rest array:
    /// index -> the rooted frame slot the prologue copies the argument into.
    RestFrameReads: System.Collections.Generic.SortedDictionary<int, int32>
    /// Jump from the prologue to the rest-copy stub, patched when the stub is emitted.
    mutable RestFrameCopyJump: (Site * int) option
    ValueStackSlots: int
    ReturnPatches: ResizeArray<Site>
    Labels: System.Collections.Generic.Dictionary<string, LabelTarget>
    mutable WordCount: int
    mutable UnsupportedCount: int
    mutable NextLocalDisp: int32
    mutable ActiveExceptionHandlers: int
    mutable NextChildIndex: int
    Profile: CompileProfileAccumulator option
    mutable PendingLabel: string option
    mutable LoopStack: LoopControl list
    mutable BreakStack: JumpTarget list
    /// Enclosing try..finally scopes whose protected region we are inside, innermost first.
    mutable FinallyStack: FinallyScope list
    StackCacheEnabled: bool
    mutable StackCacheDepth: int
    /// Where the statements start in the code (Ast.StatementPositions): (code offset,
    /// source id, line, column), in code order. Read only to describe an Error's stack.
    Positions: ResizeArray<struct(int * int * int * int)>
}

and private BindingRef =
    | StackLocal
    | LocalEnv of slot: int
    | ParentEnv of depth: int * slot: int
    | Global

and private FunctionLayout = {
    Function: FuncDef option
    Tiering: TieringOptions option
    GlobalLexicals: Set<string>
    Locals: HashSet<string>
    ConstLocals: HashSet<string>
    CapturedLocals: HashSet<string>
    EnvSlots: System.Collections.Generic.Dictionary<string, int>
    ParentEnvs: (System.Collections.Generic.Dictionary<string, int> * HashSet<string>) list
    Bindings: System.Collections.Generic.Dictionary<string, BindingRef>
    Children: FunctionLayout array
    ChildByFunction: System.Collections.Generic.Dictionary<FuncDef, FunctionLayout>
    NeedsEnv: bool
    HasBodyDecls: bool
}

type ThreadedEmitter with
    member e.Tiering = e.Layout.Tiering

type CompileOptions = {
    ShapeRegistry: Js.Object.Shape.ShapeRegistry option
    SyncShapeTable: (Js.Object.Shape.ShapeRegistry -> unit) option
    DeferFunctionBodies: bool
    Tiering: TieringOptions option
}

let defaultCompileOptions = {
    ShapeRegistry = None
    SyncShapeTable = None
    DeferFunctionBodies = false
    Tiering = None
}

type private PendingLazyFunction = {
    LazyJit: JitCompiler
    Fn: FuncDef
    LazyLayout: FunctionLayout
    LazyShapeRegistry: Js.Object.Shape.ShapeRegistry option
    LazySyncShapeTable: (Js.Object.Shape.ShapeRegistry -> unit) option
    LazyDeferFunctionBodies: bool
}

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private BaselineV4LazyCompileDelegate = delegate of int32 -> unit

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private BaselineV4GcTrampolineFunc = delegate of int64 * int64 -> int64

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private TierCompileDelegate = delegate of int -> int64

/// Shared compilation lock serializing BaselineV4, lazy body compilation, and machine-code emission.
/// Background HL tier compilation uses `hlCompileLock` so it never blocks BaselineV4 on the main thread.
/// Lock ordering rule: `compileLock` -> `hlCompileLock` -> `asyncQueueLock` (never invert).
let compileLock = obj()
let hlCompileLock = obj()

[<Literal>]
let private maxAsyncPendingJobs = 32

[<Literal>]
let private compilerThreadStackSize = 16 * 1024 * 1024

type private PendingTierSite = {
    Site: int
    Threshold: int
    FuncId: int
    FtIdx: int
    LoopSite: int option
    Trace: bool
    PreCheck: unit -> Result<Set<string>, string>
    Prepare: int64 -> int64 option -> (unit -> bool) -> Result<PreparedTierPublish, string>
    Publish: int64 -> unit
    RejectSite: unit -> unit
}

type private AsyncTierJob = {
    Pending: PendingTierSite
    Generation: int64
    HeapBase: int64
    Witness: int64 option
}

type private CompletedTierJob = {
    Job: AsyncTierJob
    Outcome: Result<PreparedTierPublish, string>
}

let private tierCellAddress = Js.Runtime.FuncTable.tierSiteAddress
let inline private writeTierCell (addr: int64) (v: int64) =
#if RJS_COMPILER_WORKER
    ignore (addr, v)
#else
    Marshal.WriteInt64(nativeint addr, v)
#endif
let inline private readTierCell (addr: int64) : int64 =
#if RJS_COMPILER_WORKER
    ignore addr
    0L
#else
    Marshal.ReadInt64(nativeint addr)
#endif
let private asyncQueueLock = obj()
let private pendingTierSites = Dictionary<int, PendingTierSite>()
let private inFlightTierSites = HashSet<int>()
let private inFlightCallFtIdxs = HashSet<int>()
let private committedCallFtIdxs = HashSet<int>()
let private inFlightBackedgeFtIdxs = HashSet<int>()
let private committedBackedgeFtIdxs = HashSet<int>()
let private committedTierSites = ResizeArray<struct (int * int * int64)>()
let private tierWitnesses = ResizeArray<struct (int * int * int * int option)>()
let private asyncPendingQueue = Queue<AsyncTierJob>()
let private completedTierQueue = Queue<CompletedTierJob>()
let mutable private tierGeneration = 1L
let mutable private completedTierCount = 0
let mutable private compilerActive = false
let mutable private compilerThreadStarted = false

let private shouldTierSync (threshold: int) (_trace: bool) =
    match Environment.GetEnvironmentVariable "JS_HOT_TIER_SYNC" with
    | "1" | "true" | "True" | "TRUE" -> true
    | "0" | "false" | "False" | "FALSE" -> false
    | _ -> threshold <= 20

let private hotTierMaxNodes () =
    match Environment.GetEnvironmentVariable "JS_HOT_MAX_NODES" with
    | null | "" -> 2500
    | raw ->
        match Int32.TryParse raw with
        | true, n when n >= 0 -> n
        | _ -> 2500

let private preInternLock = obj()
let mutable private preInternedHeapBase = 0n
let private preInternedGlobals = HashSet<string>(StringComparer.Ordinal)
let private preInternedSets = HashSet<Set<string>>(HashIdentity.Reference)

let private preInternAllowedGlobals (allowedGlobals: Set<string>) =
    if not (Set.isEmpty allowedGlobals) then
        lock preInternLock (fun () ->
            let heapBase = Js.Runtime.Heap.get().HeapBase
            if preInternedHeapBase <> heapBase then
                preInternedGlobals.Clear()
                preInternedSets.Clear()
                preInternedHeapBase <- heapBase
            if preInternedSets.Add(allowedGlobals) then
                for name in allowedGlobals do
                    if preInternedGlobals.Add(name) then
                        Js.Runtime.NameSymbols.internName (sprintf "%s is not defined" name) |> ignore)

let private commitPublishedTier (pending: PendingTierSite) (addr: int64) : int64 =
    if addr = 0L then
        pending.RejectSite ()
        failwith "null optimized entry"
    let oldEntry = if Option.isNone pending.LoopSite then Js.Runtime.FuncTable.lookup pending.FtIdx else 0L
    lock asyncQueueLock (fun () ->
        committedTierSites.Add(struct (pending.Site, pending.FtIdx, oldEntry))
        if pending.Trace then
            tierWitnesses.Add(struct (pending.Site, pending.FuncId, pending.FtIdx, pending.LoopSite))
        if Option.isNone pending.LoopSite then
            inFlightCallFtIdxs.Remove(pending.FtIdx) |> ignore
            committedCallFtIdxs.Add(pending.FtIdx) |> ignore
            if pendingTierSites.Count > 0 then
                let siblings = ResizeArray<int>()
                for KeyValue(s, entry) in pendingTierSites do
                    if entry.FtIdx = pending.FtIdx then
                        siblings.Add s
                for s in siblings do
                    pendingTierSites.Remove s |> ignore
                    writeTierCell (tierCellAddress s) -1L
        else
            inFlightBackedgeFtIdxs.Remove(pending.FtIdx) |> ignore
            committedBackedgeFtIdxs.Add(pending.FtIdx) |> ignore
            if not pending.Trace && pendingTierSites.Count > 0 then
                let siblings = ResizeArray<int>()
                for KeyValue(s, entry) in pendingTierSites do
                    if entry.FtIdx = pending.FtIdx && Option.isSome entry.LoopSite then
                        siblings.Add s
                for s in siblings do
                    pendingTierSites.Remove s |> ignore
                    writeTierCell (tierCellAddress s) -1L)
    pending.Publish addr
#if !RJS_COMPILER_WORKER
    Marshal.WriteInt64(nativeint (tierCellAddress pending.Site) + 8n, addr)
    System.Threading.Thread.MemoryBarrier()
#endif
    writeTierCell (tierCellAddress pending.Site) 0L
    if pending.Trace then
        match pending.LoopSite with
        | Some loop -> eprintfn "[tier-up] backedge FuncId=%d siteId=%d ftIdx=%d" pending.FuncId loop pending.FtIdx
        | None -> eprintfn "[tier-up] call FuncId=%d ftIdx=%d" pending.FuncId pending.FtIdx
    addr

let private asyncCompilerLoop () =
    while true do
        let job =
            lock asyncQueueLock (fun () ->
                while asyncPendingQueue.Count = 0 do
                    Monitor.Wait(asyncQueueLock) |> ignore
                compilerActive <- true
                asyncPendingQueue.Dequeue())
        let outcomeOpt =
            try
                if Volatile.Read(&tierGeneration) <> job.Generation then
                    None
                else
                    lock hlCompileLock (fun () ->
                        if Volatile.Read(&tierGeneration) <> job.Generation then
                            None
                        else
                            Some (job.Pending.Prepare job.HeapBase job.Witness (fun () -> Volatile.Read(&tierGeneration) = job.Generation)))
            with ex ->
                Some (Error (ex.ToString()))
        lock asyncQueueLock (fun () ->
            match outcomeOpt with
            | Some outcome when Volatile.Read(&tierGeneration) = job.Generation ->
                completedTierQueue.Enqueue({ Job = job; Outcome = outcome })
                Volatile.Write(&completedTierCount, completedTierQueue.Count)
            | _ ->
                inFlightTierSites.Remove(job.Pending.Site) |> ignore
                if Option.isNone job.Pending.LoopSite then
                    inFlightCallFtIdxs.Remove(job.Pending.FtIdx) |> ignore
                else
                    inFlightBackedgeFtIdxs.Remove(job.Pending.FtIdx) |> ignore
            compilerActive <- false
            Monitor.PulseAll(asyncQueueLock))

let private ensureCompilerThreadStarted () =
    if not compilerThreadStarted then
        compilerThreadStarted <- true
        let t = Thread(ThreadStart(asyncCompilerLoop), compilerThreadStackSize)
        t.IsBackground <- true
        t.Name <- "js-page-tier-compiler"
        t.Start()

/// Drain any background-compiled page tiers whose generation is still current
/// and publish them on the JS main thread.
let drainCompletedPageTiers () =
    if Volatile.Read(&completedTierCount) <> 0 then
        let batch =
            lock asyncQueueLock (fun () ->
                let list = ResizeArray<CompletedTierJob>(completedTierQueue.Count)
                while completedTierQueue.Count > 0 do
                    list.Add(completedTierQueue.Dequeue())
                Volatile.Write(&completedTierCount, 0)
                list)
        if batch.Count > 0 then
            lock compileLock (fun () ->
                for item in batch do
                    let pending = item.Job.Pending
                    if Volatile.Read(&tierGeneration) = item.Job.Generation then
                        try
                            match item.Outcome with
                            | Error reason ->
                                let kind = if Option.isSome pending.LoopSite then "backedge" else "call"
                                if pending.Trace then
                                    eprintfn "[tier-skip] %s FuncId=%d ftIdx=%d: %s" kind pending.FuncId pending.FtIdx reason
                                pending.RejectSite ()
                            | Ok publishCode ->
                                let addr = publishCode ()
                                commitPublishedTier pending addr |> ignore
                        with ex ->
                            eprintfn "[tier-error] site=%d: %s" pending.Site (ex.ToString())
                            pending.RejectSite ()
                    lock asyncQueueLock (fun () ->
                        inFlightTierSites.Remove(pending.Site) |> ignore
                        if Option.isNone pending.LoopSite then
                            inFlightCallFtIdxs.Remove(pending.FtIdx) |> ignore
                        else
                            inFlightBackedgeFtIdxs.Remove(pending.FtIdx) |> ignore))

let hasPendingAsyncPageTiers () =
    lock asyncQueueLock (fun () ->
        asyncPendingQueue.Count > 0 || inFlightTierSites.Count > 0 || completedTierQueue.Count > 0 || compilerActive)

let waitForIdlePageTierCompilerForTesting (timeoutMs: int) : bool =
    let deadline = Stopwatch.GetTimestamp() + int64 timeoutMs * Stopwatch.Frequency / 1000L
    lock asyncQueueLock (fun () ->
        let mutable ok = true
        while ok && (asyncPendingQueue.Count > 0 || compilerActive) do
            let remainingTicks = deadline - Stopwatch.GetTimestamp()
            if remainingTicks <= 0L then
                ok <- false
            else
                let remainingMs = max 1 (int (remainingTicks * 1000L / Stopwatch.Frequency))
                Monitor.Wait(asyncQueueLock, remainingMs) |> ignore
        asyncPendingQueue.Count = 0 && not compilerActive)

/// Only the generated optimized entry can mark the spent countdown -1. Thus
/// compilation/publication without a native transfer cannot produce this line.
let reportEnteredPageTiers () =
    lock asyncQueueLock (fun () ->
        for i = tierWitnesses.Count - 1 downto 0 do
            let struct (site, id, ftIdx, loopSite) = tierWitnesses.[i]
            if readTierCell (tierCellAddress site) = -1L then
                match loopSite with
                | Some loop -> eprintfn "[tier-enter] backedge FuncId=%d siteId=%d ftIdx=%d" id loop ftIdx
                | None -> eprintfn "[tier-enter] call FuncId=%d ftIdx=%d" id ftIdx
                tierWitnesses.RemoveAt i)

let private registerTierSite threshold funcId ftIdx loopSite (rejectPatch: unit -> unit) trace preCheck prepare publish =
    // Even threshold 1 starts the function's first invocation in its B4 body.
    // A call probe counts *prior* entries; an OSR probe counts taken backedges.
    let remaining = int64 threshold + (if Option.isNone loopSite then 1L else 0L)
    let site = Js.Runtime.FuncTable.allocTierSite remaining
    let rejectSite () =
        writeTierCell (tierCellAddress site) -1L
        rejectPatch ()
    let entry = {
        Site = site
        Threshold = threshold
        FuncId = funcId
        FtIdx = ftIdx
        LoopSite = loopSite
        Trace = trace
        PreCheck = preCheck
        Prepare = prepare
        Publish = publish
        RejectSite = rejectSite
    }
    lock asyncQueueLock (fun () -> pendingTierSites.Add(site, entry))
    site

/// A world checkpoint rewinds heap literals and the shape tables, not machine
/// code. Revert published entries and disarm embedded sites before that rewind.
/// The old B4 body may still be reachable from another document checkpoint.
let invalidatePageTiers () =
    Interlocked.Increment(&tierGeneration) |> ignore
    lock preInternLock (fun () ->
        preInternedGlobals.Clear()
        preInternedSets.Clear()
        preInternedHeapBase <- 0n)
    lock compileLock (fun () ->
        lock hlCompileLock (fun () ->
            lock asyncQueueLock (fun () ->
                for KeyValue(site, _) in pendingTierSites do
                    writeTierCell (tierCellAddress site) 0L
                pendingTierSites.Clear()
                for site in inFlightTierSites do
                    writeTierCell (tierCellAddress site) 0L
#if !RJS_COMPILER_WORKER
                    Marshal.WriteInt64(nativeint (tierCellAddress site) + 8n, 0L)
#endif
                inFlightTierSites.Clear()
                inFlightCallFtIdxs.Clear()
                committedCallFtIdxs.Clear()
                inFlightBackedgeFtIdxs.Clear()
                committedBackedgeFtIdxs.Clear()
                asyncPendingQueue.Clear()
                completedTierQueue.Clear()
                Volatile.Write(&completedTierCount, 0)
                for struct (site, ftIdx, oldEntry) in committedTierSites do
                    writeTierCell (tierCellAddress site) 0L
#if !RJS_COMPILER_WORKER
                    Marshal.WriteInt64(nativeint (tierCellAddress site) + 8n, 0L)
#endif
                    if oldEntry <> 0L then Js.Runtime.FuncTable.patch ftIdx oldEntry
                committedTierSites.Clear()
                tierWitnesses.Clear())))

let private tierCompileDelegate = TierCompileDelegate(fun site ->
    drainCompletedPageTiers ()
    let pendingOpt, gen =
        lock asyncQueueLock (fun () ->
            let g = Volatile.Read(&tierGeneration)
            match pendingTierSites.TryGetValue site with
            | false, _ -> None, g
            | true, entry ->
                pendingTierSites.Remove site |> ignore
                Some entry, g)
    match pendingOpt with
    | None -> 0L
    | Some pending ->
        try
            match pending.PreCheck () with
            | Error reason ->
                if pending.Trace then
                    let kind = if Option.isSome pending.LoopSite then "backedge" else "call"
                    eprintfn "[tier-skip] %s FuncId=%d ftIdx=%d: %s" kind pending.FuncId pending.FtIdx reason
                pending.RejectSite ()
                0L
            | Ok allowedGlobals ->
            let heapBase = Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.HeapBase)
            let witness = if pending.Trace then Some (tierCellAddress site) else None
            if shouldTierSync pending.Threshold pending.Trace then
                let allocSlot = int Js.Runtime.Context.ContextOffsets.AllocPtr
                let heap = Js.Runtime.Heap.get()
                heap.SyncWithNativeYoungState(
                    Js.Runtime.Context.readCtx (int Js.Runtime.Context.ContextOffsets.YoungFromBase),
                    Js.Runtime.Context.readCtx allocSlot)
                try
                    let kind = if Option.isSome pending.LoopSite then "backedge" else "call"
                    match pending.Prepare heapBase witness (fun () -> Volatile.Read(&tierGeneration) = gen) with
                    | Error reason ->
                        if pending.Trace then eprintfn "[tier-skip] %s FuncId=%d ftIdx=%d: %s" kind pending.FuncId pending.FtIdx reason
                        pending.RejectSite ()
                        0L
                    | Ok publishCode ->
                        lock compileLock (fun () ->
                            if Volatile.Read(&tierGeneration) <> gen then 0L
                            else
                                let addr = publishCode ()
                                commitPublishedTier pending addr)
                finally Js.Runtime.Context.writeCtx allocSlot (heap.FreePtr())
            else
                preInternAllowedGlobals allowedGlobals
                let enqueued =
                    lock asyncQueueLock (fun () ->
                        let redundantBackedge =
                            not pending.Trace
                            && Option.isSome pending.LoopSite
                            && (inFlightCallFtIdxs.Contains pending.FtIdx
                                || committedCallFtIdxs.Contains pending.FtIdx
                                || inFlightBackedgeFtIdxs.Contains pending.FtIdx
                                || committedBackedgeFtIdxs.Contains pending.FtIdx)
                        if redundantBackedge
                           || Volatile.Read(&tierGeneration) <> gen
                           || asyncPendingQueue.Count >= maxAsyncPendingJobs then
                            false
                        else
                            // -2L marks an in-flight async compile; both call and backedge probes branch past <= 0.
                            writeTierCell (tierCellAddress site) -2L
                            inFlightTierSites.Add(site) |> ignore
                            if Option.isNone pending.LoopSite then
                                inFlightCallFtIdxs.Add(pending.FtIdx) |> ignore
                                if not pending.Trace && pendingTierSites.Count > 0 then
                                    let siblings = ResizeArray<int>()
                                    for KeyValue(s, entry) in pendingTierSites do
                                        if entry.FtIdx = pending.FtIdx then
                                            siblings.Add s
                                    for s in siblings do
                                        pendingTierSites.Remove s |> ignore
                                        writeTierCell (tierCellAddress s) -1L
                            else
                                inFlightBackedgeFtIdxs.Add(pending.FtIdx) |> ignore
                                if not pending.Trace && pendingTierSites.Count > 0 then
                                    let siblings = ResizeArray<int>()
                                    for KeyValue(s, entry) in pendingTierSites do
                                        if entry.FtIdx = pending.FtIdx && Option.isSome entry.LoopSite then
                                            siblings.Add s
                                    for s in siblings do
                                        pendingTierSites.Remove s |> ignore
                                        writeTierCell (tierCellAddress s) -1L
                            asyncPendingQueue.Enqueue({ Pending = pending; Generation = gen; HeapBase = heapBase; Witness = witness })
                            ensureCompilerThreadStarted ()
                            Monitor.PulseAll(asyncQueueLock)
                            true)
                if not enqueued then
                    if pending.Trace then
                        let kind = if Option.isSome pending.LoopSite then "backedge" else "call"
                        eprintfn "[tier-skip] %s FuncId=%d ftIdx=%d: async queue full" kind pending.FuncId pending.FtIdx
                    pending.RejectSite ()
                0L
        with ex ->
            eprintfn "[tier-error] site=%d: %s" site (ex.ToString())
            pending.RejectSite ()
            0L)

#if RJS_COMPILER_WORKER
let tierCompileImportKey = "baseline:tier_compile"
let tierCompileCallbackPtr () = 0L
#else
let private tierCompileHandle = System.Runtime.InteropServices.GCHandle.Alloc(tierCompileDelegate)
let tierCompileImportKey = "baseline:tier_compile"
let tierCompileCallbackPtr () = int64 (Marshal.GetFunctionPointerForDelegate tierCompileDelegate)
#endif

let private pendingLazyFunctions = Dictionary<int, PendingLazyFunction>()
/// JS_PERFMAP: optional sink to register a B4-compiled function's
/// (codeBase, size, labelOffsets) for the perf symbol map.  Set by the host
/// after compile-layer init to avoid a module-order dependency on
/// Js.Compile.Compile.  None = perfmap disabled (no overhead on the hot path).
let mutable recordCodeBlockForPerfMap : (int64 -> int -> Map<string, int> -> unit) option = None
let mutable private baselineV4LazyCompileDelegate: BaselineV4LazyCompileDelegate = null
let mutable private baselineV4LazyCompileHandle: System.Runtime.InteropServices.GCHandle option = None
let mutable private installLazyStubsImpl: JitCompiler -> ResizeArray<string * int> -> unit = fun _ _ -> ()

let private recordPerfMapBlock addr codeSize labelOffsets =
    match recordCodeBlockForPerfMap with
    | Some sink -> sink addr codeSize labelOffsets
    | None -> ()

let private writePerfMappedBuffer (jit: JitCompiler) label (buf: B4Asm) =
    let code = buf.ToArray()
    let addr = int64 (jit.WriteCodeWithSites(code, buf.ExternalSites))
    recordPerfMapBlock addr code.Length (Map.ofList [ label, 0 ])
    addr

let private builtinAddrCache = System.Collections.Generic.Dictionary<string, int64>(StringComparer.Ordinal)
let private binaryWordAddrCache = System.Collections.Generic.Dictionary<string * bool * bool, int64>()
let private unaryWordAddrCache = System.Collections.Generic.Dictionary<string, int64>(StringComparer.Ordinal)
let private nullaryWordAddrCache = System.Collections.Generic.Dictionary<string, int64>(StringComparer.Ordinal)
let private multiArgWordAddrCache = System.Collections.Generic.Dictionary<struct (string * int), int64>()
let private binaryCachedWordAddrCache = System.Collections.Generic.Dictionary<string * bool * bool * int, int64>()
let private unaryCachedWordAddrCache = System.Collections.Generic.Dictionary<string * int, int64>()
let private typeofCompareWordAddrCache = System.Collections.Generic.Dictionary<int * bool * int, int64>()
let private stackCacheWordAddrCache = System.Collections.Generic.Dictionary<string * int, int64>()
let private rootDispTableCache = Dictionary<int64, ResizeArray<int32 list * nativeint>>()

let [<Literal>] private typeofUndefinedCode = 0
let [<Literal>] private typeofObjectCode = 1
let [<Literal>] private typeofBooleanCode = 2
let [<Literal>] private typeofNumberCode = 3
let [<Literal>] private typeofStringCode = 4
let [<Literal>] private typeofFunctionCode = 5
let [<Literal>] private typeofSymbolCode = 6

let private tryTypeofLiteralCode = function
    | "undefined" -> Some typeofUndefinedCode
    | "object" -> Some typeofObjectCode
    | "boolean" -> Some typeofBooleanCode
    | "number" -> Some typeofNumberCode
    | "string" -> Some typeofStringCode
    | "function" -> Some typeofFunctionCode
    | "symbol" -> Some typeofSymbolCode
    | _ -> None

let private baselineV4ActivationStubsEnabled () =
    System.Environment.GetEnvironmentVariable("JS_LAZY_THRESHOLD") = "0"

let private baselineV4ProfileEnabled () =
    System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_PROFILE") = "1"

let private baselineV4StackCacheEnabled () =
    System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_STACK_CACHE") <> "0"



let private sanitizePerfMapLabelToken (value: string) =
    if String.IsNullOrEmpty value then
        "anon"
    else
        let maxLen = 120
        let sb = System.Text.StringBuilder(Math.Min(value.Length, maxLen))
        let mutable i = 0
        while i < value.Length && sb.Length < maxLen do
            let ch = value.[i]
            let ok =
                Char.IsLetterOrDigit(ch)
                || ch = '_'
                || ch = '.'
                || ch = '$'
                || ch = ':'
                || ch = '<'
                || ch = '>'
                || ch = '-'
            sb.Append(if ok then ch else '_') |> ignore
            i <- i + 1
        if sb.Length = 0 then "anon" else sb.ToString()

let private perfMapFunctionLabel funcIdx functionName =
    sprintf "b4_ft%d_%s" funcIdx (sanitizePerfMapLabelToken functionName)

let private contextSize = Js.Runtime.Context.ContextSize
let private globalThisDisp = int32 (Js.Runtime.Context.ContextOffsets.GlobalThis - int64 contextSize)
let private allocPtrDisp = int32 (Js.Runtime.Context.ContextOffsets.AllocPtr - int64 contextSize)
let private allocEndDisp = int32 (Js.Runtime.Context.ContextOffsets.AllocEnd - int64 contextSize)
let private youngFromBaseDisp = int32 (Js.Runtime.Context.ContextOffsets.YoungFromBase - int64 contextSize)
let private youngSizeDisp = int32 (Js.Runtime.Context.ContextOffsets.YoungSize - int64 contextSize)
let private oldGenEndDisp = int32 (Js.Runtime.Context.ContextOffsets.OldGenEnd - int64 contextSize)
let private exceptionValueDisp = int32 (Js.Runtime.Context.ContextOffsets.ExceptionValue - int64 contextSize)
let private entryRBPDisp = int32 (Js.Runtime.Context.ContextOffsets.EntryRBP - int64 contextSize)
let private exceptionHandlerChainDisp = int32 (Js.Runtime.Context.ContextOffsets.ExceptionHandlerChain - int64 contextSize)
let private stackLimitDisp = int32 (Js.Runtime.Context.ContextOffsets.StackLimit - int64 contextSize)
let private gcRootSpillBaseDisp = int32 (Js.Runtime.Context.ContextOffsets.GcRootSpillBase - int64 contextSize)
let private gcRootSpillCountDisp = int32 (Js.Runtime.Context.ContextOffsets.GcRootSpillCount - int64 contextSize)
let private nameTableBaseDisp = int32 (Js.Runtime.Context.ContextOffsets.NameTableBase - int64 contextSize)
let private currentNameSymbolDisp = int32 (Js.Runtime.Context.ContextOffsets.CurrentNameSymbol - int64 contextSize)
let private validityCellBaseDisp = int32 (Js.Runtime.Context.ContextOffsets.ValidityCellBase - int64 contextSize)
let private accessorGetterFnDisp = int32 (Js.Runtime.Context.ContextOffsets.AccessorGetterFn - int64 contextSize)
let private accessorThisObjDisp = int32 (Js.Runtime.Context.ContextOffsets.AccessorThisObj - int64 contextSize)
let private shapeTableBaseDisp = int32 (Js.Runtime.Context.ContextOffsets.ShapeTableBase - int64 contextSize)
let private objectProtoDisp = int32 (Js.Runtime.Context.ContextOffsets.ObjectProtoAddr - int64 contextSize)
let private currentBaselineFtIdxDisp = int32 (Js.Runtime.Context.ContextOffsets.CurrentBaselineFtIdx - int64 contextSize)
let private runtimeScratchRoot3Disp = int32 (Js.Runtime.Context.ContextOffsets.RuntimeScratchRoot3 - int64 contextSize)
let private runtimeScratchRoot4Disp = int32 (Js.Runtime.Context.ContextOffsets.RuntimeScratchRoot4 - int64 contextSize)
let private hiddenSlotICEntriesBaseDisp = int32 (Js.Runtime.Context.ContextOffsets.HiddenSlotICEntriesBase - int64 contextSize)
let private typedArrayIcByteOffset =
    int32 (int64 (Js.QuoteLang.TypedPtr.HiddenSlotICLayout.EntryCapacity
                  - Js.QuoteLang.TypedPtr.HiddenSlotICLayout.PrivateFieldEntries
                  - Js.QuoteLang.TypedPtr.HiddenSlotICLayout.TypedArrayEntries) * 24L)
let private nameEntryStringBitsOffset = Js.Runtime.NameSymbols.StringBitsOffset
/// Named IC payload layout. All four PolyIC entries are self-contained:
///   [icSlot+0]  entry count
///   [icSlot+4]  state
///   [icSlot+8]  entry0 (16B): [0:8]=ShapeId, [8:4]=ByteOffset, [12:4]=ProtoValidity
///   [icSlot+24] entry1 (16B)
///   [icSlot+40] entry2 (16B)
///   [icSlot+56] entry3 (16B)
/// For own-shape data, ShapeId is receiverShape32, ByteOffset is slot offset,
/// ProtoValidity is 0. For inherited / negative missing / inherited accessor,
/// ShapeId[0..31] is receiverShape32, ShapeId[32..63] is receiverProto32,
/// ByteOffset is cachedVal32 (3 for undefined, or getter fn if InheritedAccessorFlag),
/// and ProtoValidity is cellOffset ||| InheritedEntryFlag (||| InheritedAccessorFlag).
let private icSlotEntryCountOffset = 0
let private icSlotStateOffset = 4
let private icSlotShapeIdOffset = 8
let private icSlotByteOffsetOffset = 16
let private icSlotProtoValidityOffset = 20
let private icSlotEntrySize = 16
let private globalICVerifiedLexEpochOffset = 56 // entry3.ShapeId (unused by global ICs)
#if RJS_COMPILER_WORKER
let private globalLexicalEpochAddr () : int64 = int64 Js.CompilerWorker.RjsSession.globalLexicalEpochVa
let private symbolNameByIndex = Dictionary<int32, string>()
let private runtimeGlobalLexicals = HashSet<string>(StringComparer.Ordinal)
let private bumpGlobalLexicalEpoch () = ()
let globalLexicalEpochBumpImportKey = "baseline:global_lexical_epoch_bump"
let globalLexicalEpochBumpCallbackPtr () = 0L
#else
let private globalLexicalEpochAddr : int64 =
    let p = Marshal.AllocHGlobal(8)
    Marshal.WriteInt64(p, 1L)
    int64 p
let private symbolNameByIndex = Dictionary<int32, string>()
let private runtimeGlobalLexicals = HashSet<string>(StringComparer.Ordinal)

let private bumpGlobalLexicalEpoch () =
    let cur = Marshal.ReadInt64(nativeint globalLexicalEpochAddr)
    Marshal.WriteInt64(nativeint globalLexicalEpochAddr, cur + 1L)
    invalidatePageTiers ()

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private GlobalLexicalEpochBumpDelegate = delegate of int32 -> unit

let private globalLexicalEpochBumpDelegate = GlobalLexicalEpochBumpDelegate(fun sym ->
    match symbolNameByIndex.TryGetValue sym with
    | true, name -> runtimeGlobalLexicals.Add name |> ignore
    | false, _ -> ()
    bumpGlobalLexicalEpoch ())
let private globalLexicalEpochBumpHandle = System.Runtime.InteropServices.GCHandle.Alloc(globalLexicalEpochBumpDelegate)
let globalLexicalEpochBumpImportKey = "baseline:global_lexical_epoch_bump"
let globalLexicalEpochBumpCallbackPtr () = int64 (Marshal.GetFunctionPointerForDelegate globalLexicalEpochBumpDelegate)
#endif
let private stringPrimitiveProtoICGuardId = Js.Runtime.Context.ICGuardSentinel.StringPrimitivePrototype
let private arrayPrototypeICGuardId = int32 Js.Runtime.Context.ICGuardSentinel.ArrayPrototype
let private ownDynMapICGuardId = int32 Js.Runtime.Context.ICGuardSentinel.OwnDynMapEntry
let private computedOwnShapeICGuardId = int32 Js.Runtime.Context.ICGuardSentinel.ComputedOwnShape
let private ownAccessorICGuardId = int32 Js.Runtime.Context.ICGuardSentinel.OwnAccessor
let private functionPrototypeICGuardId = int32 Js.Runtime.Context.ICGuardSentinel.FunctionPrototype
let private inheritedEntryFlag = int32 Js.Runtime.Context.ICGuardSentinel.InheritedEntryFlag
let private inheritedAccessorFlag = int32 Js.Runtime.Context.ICGuardSentinel.InheritedAccessorFlag
let private inheritedCellMask = int32 Js.Runtime.Context.ICGuardSentinel.InheritedCellMask
let mutable private wordPushGlobalThisAddr = 0L
let mutable private wordLoadEnvSlotAddr = 0L
let mutable private wordDropAddr = 0L
let mutable private wordDropPushUndefinedAddr = 0L
let mutable private wordBuiltinCall1RaxAddr = 0L
let mutable private wordBuiltinCall3RdiRsiRdxAddr = 0L
let mutable private wordUnsupportedAddr = 0L
let mutable private wordHeapIsFalsyAddr = 0L
let mutable private wordSemanticReadAddr = 0L
let mutable private wordSemanticWriteAddr = 0L
let mutable private wordSemanticWriteICAddr = 0L
let mutable private wordSemanticNamedReadICAddr = 0L
let mutable private wordSemanticNamedWriteICAddr = 0L
// The strict-mode variants of the three write words (their slow paths refuse a store
// OrdinarySet would refuse with a TypeError: the `_strict` builtins).
let mutable private wordSemanticWriteStrictAddr = 0L
let mutable private wordSemanticWriteICStrictAddr = 0L
let mutable private wordSemanticNamedWriteICStrictAddr = 0L
let mutable private wordMethodNamedReadICAddr = 0L
let mutable private wordMethodValueReadAddr = 0L
let mutable private wordGlobalBindingReadICAddr = 0L
let mutable private wordGlobalBindingTypeofReadICAddr = 0L
let mutable private wordGlobalVarDeclareAddr = 0L
let mutable private wordSemanticGlobalNamedWriteICAddr = 0L
let private wordGlobalDeclarationAddrs = Array.zeroCreate<int64> 6
let mutable private wordGlobalLexicalInitAddr = 0L
let mutable private wordGlobalBindingDeleteAddr = 0L
let mutable private wordSemanticCallAddr = 0L
let mutable private wordCallFromStackAddr = 0L
let mutable private wordCallNoThisFromStackAddr = 0L
let mutable private wordConstructNoThisFromStackAddr = 0L
let mutable private wordSemanticObjectAddr = 0L
let mutable private wordSemanticArrayAddr = 0L
let mutable private wordArrayFromStackAddr = 0L
let mutable private wordObjectLiteralStaticAddr = 0L
let mutable private wordSemanticObjectSetAddr = 0L
let mutable private wordSemanticArrayPushAddr = 0L
let mutable private wordFunctionObjectAddr = 0L
let mutable private wordSemanticThrowAddr = 0L
let mutable private wordForInKeysAddr = 0L
let mutable private wordPropertyDeleteKeyAddr = 0L
let mutable private wordDeleteByValueKeyAddr = 0L
let mutable private wordAddAddr = 0L
let mutable private wordTypeofAddr = 0L
let mutable private wordPushNumberAddr = 0L
let mutable private wordForceMinorGcAddr = 0L
let mutable private wordCollectForInlineAllocationAddr = 0L
let mutable private wordCollectForProgramAllocationAddr = 0L
let mutable private wordRestoreSuspendFrameAddr = 0L
let mutable private wordObjectGetOwnPropertyDescriptorAddr = 0L

let private stackCacheActive (emitter: ThreadedEmitter) =
    emitter.StackCacheEnabled

let private emitFlushStackCache (emitter: ThreadedEmitter) =
    if stackCacheActive emitter then
        match emitter.StackCacheDepth with
        | depth when depth >= 2 ->
            emitter.Buffer.Store(evalSp, -16, Reg.R2)
            emitter.Buffer.Store(evalSp, -8, Reg.R0)
            emitter.StackCacheDepth <- 0
        | 1 ->
            emitter.Buffer.Store(evalSp, -8, Reg.R0)
            emitter.StackCacheDepth <- 0
        | _ ->
            emitter.StackCacheDepth <- 0
    else
        emitter.StackCacheDepth <- 0

module B4Frame = Js.Runtime.Context.BaselineFrame
/// Registers a function / root frame saves after enterFrame, at [FP-8] .. [FP-32]
/// (one batched push: R12 at [FP-8], R15 at [FP-32]); the frame slots
/// (B4Frame.EnvDisp = -40 ...) start below them. The uncaught-throw unwinder
/// reloads them from the entry frame at the same offsets.
let private savedFrameRegs = [ allocPtr; evalSp; heapBase; Reg.R15 ]
let private envFrameDisp = B4Frame.EnvDisp
let private valueStackBaseDisp = B4Frame.EvalBaseDisp
let private localRootTableDisp = B4Frame.LocalTableDisp
let private localRootCountDisp = B4Frame.LocalCountDisp
// JS_B4_STACK_CHECK=1 diagnostic: shadow copy of the body RSP. Threaded words
// must be RSP-neutral; the check at every threaded call site compares live RSP
// against this slot and ud2s on drift (perf-mapped rip names the call site).
// Re-saved at the legitimate inline RSP transitions (try push/pop, catch entry).
let private rspCheckDisp = -72
let private effectCheckDisp = -80

let private stackCheckEnabledLazy =
    lazy (System.Environment.GetEnvironmentVariable("JS_B4_STACK_CHECK") = "1")

let private effectCheckEnabledLazy =
    lazy (System.Environment.GetEnvironmentVariable("JS_B4_EFFECT_CHECK") = "1")

let private initialInternalLocalBytes () =
    if effectCheckEnabledLazy.Value then -effectCheckDisp else -rspCheckDisp

/// JS_B4_STACK_CHECK=1: re-save the body RSP into the shadow slot at a
/// legitimate inline RSP transition (prologue, try push/pop, catch entry).
let private emitRspCheckSave (buf: B4Asm) =
    if stackCheckEnabledLazy.Value then
        buf.Mov(Reg.R11, Reg.SP)
        buf.Store(Reg.FP, rspCheckDisp, Reg.R11)

/// JS_B4_STACK_CHECK=1, invariant I1 of docs/SUSPENSION-DESIGN.md: at a statement
/// boundary the eval stack is empty, i.e. R13 equals the value-stack base. Handler
/// records capture R13 and finally completions are entered by jumps from several
/// eval-stack contexts, so both rely on it. ud2 on violation.
let private emitValueStackAtBaseCheck (buf: B4Asm) =
    if stackCheckEnabledLazy.Value then
        buf.Load(Reg.R11, Reg.FP, valueStackBaseDisp)
        buf.TrapUnless(C.cmpR Eq evalSp Reg.R11)

let private emitValueStackDepthCheckCountedSlots (buf: B4Asm) fixedSlots countReg =
    if stackCheckEnabledLazy.Value then
        buf.Load(Reg.R11, Reg.FP, valueStackBaseDisp)
        buf.Mov(Reg.R9, countReg)
        if fixedSlots <> 0 then
            buf.Add(Reg.R9, fixedSlots)
        buf.Shl(Reg.R9, 3)
        buf.AddR(Reg.R11, Reg.R9)
        buf.TrapUnless(C.cmpR GeU evalSp Reg.R11)

let private emitThreadedCallUnchecked (emitter: ThreadedEmitter) (target: int64) =
    // Diagnostic: threaded words must be SP-neutral. Compare live SP against
    // the shadow slot; drift since the previous checkpoint dies HERE with a
    // perf-mapped trap instead of a delayed stack-collision crash.
    if stackCheckEnabledLazy.Value then
        let b = emitter.Buffer
        // R15 is a word-local temporary (words save it); body code never holds a value in it.
        b.Load(Reg.R11, Reg.FP, rspCheckDisp)
        b.Mov(Reg.R15, Reg.SP)
        b.TrapUnless(C.cmpR Eq Reg.R15 Reg.R11)
        // Value-stack underflow check: R13 must never sink below the value
        // stack base (body SP). Underflow means a word popped operands that
        // were never pushed on this control path - the next word's result
        // store would land in the frame's fixed slots.
        b.Load(Reg.R11, Reg.FP, valueStackBaseDisp)
        b.TrapUnless(C.cmpR GeU evalSp Reg.R11)
    emitter.Buffer.CallAbs target
    emitter.WordCount <- emitter.WordCount + 1

let private emitThreadedCallNoLiveCache (emitter: ThreadedEmitter) (target: int64) =
    if emitter.StackCacheDepth <> 0 then
        failwithf "threaded call with live stack cache depth %d; use emitThreadedCall or emitThreadedCallStackCacheAware" emitter.StackCacheDepth
    emitThreadedCallUnchecked emitter target

let private emitThreadedCallStackCacheAware (emitter: ThreadedEmitter) (target: int64) =
    // The callee is part of the stack-cache convention.  If it calls any raw or
    // allocating target, it must first materialize TOS/NOS into their homes.
    emitThreadedCallUnchecked emitter target

let private emitThreadedCall (emitter: ThreadedEmitter) (target: int64) =
    emitFlushStackCache emitter
    emitThreadedCallNoLiveCache emitter target

/// Record that the code from here on is that of statement `stmt` (when it has a source
/// position). Emits nothing.
let private notePosition (emitter: ThreadedEmitter) (stmt: obj) =
    match Js.Lang.Ast.StatementPositions.tryFind stmt with
    | null -> ()
    | position ->
        emitter.Positions.Add(struct(emitter.Buffer.Position, position.SourceId, position.Line, position.Column))

let private emitStoreCurrentBaselineFtIdxInline (emitter: ThreadedEmitter) (ftIdx: int) =
    emitter.Buffer.MovImm(Reg.R0, int64 (uint64 (int64 ftIdx)))
    emitter.Buffer.Store(heapBase, currentBaselineFtIdxDisp, Reg.R0)

let private emitValueStackEffectSave (emitter: ThreadedEmitter) =
    if effectCheckEnabledLazy.Value then
        emitter.Buffer.Store(Reg.FP, effectCheckDisp, evalSp)

let private emitValueStackEffectCheck (emitter: ThreadedEmitter) deltaBytes =
    if effectCheckEnabledLazy.Value then
        emitter.Buffer.Load(Reg.R11, Reg.FP, effectCheckDisp)
        if deltaBytes > 0 then
            emitter.Buffer.Add(Reg.R11, deltaBytes)
        elif deltaBytes < 0 then
            emitter.Buffer.Sub(Reg.R11, (-deltaBytes))
        emitter.Buffer.TrapUnless(C.cmpR Eq evalSp Reg.R11)

let private emitThreadedCallWithValueStackEffect (emitter: ThreadedEmitter) target deltaBytes emitOperands =
    emitFlushStackCache emitter
    emitValueStackEffectSave emitter
    emitOperands()
    emitThreadedCallNoLiveCache emitter target
    emitValueStackEffectCheck emitter deltaBytes

let private callerBaselineFtTemp = "$b4$callerFt"

/// Invariant I3 of docs/SUSPENSION-DESIGN.md: in a suspendable function every frame
/// slot except the caller's FuncTable index is rooted, because the saved frame of an
/// activation is exactly the GC root set. That includes the smi-valued loop temps
/// that ordinary functions leave unrooted.
let private localDisp (emitter: ThreadedEmitter) name =
    match emitter.Locals.TryGetValue name with
    | true, disp -> disp
    | false, _ ->
        emitter.NextLocalDisp <- emitter.NextLocalDisp + 8
        let disp = -emitter.NextLocalDisp
        emitter.Locals.[name] <- disp
        if emitter.Suspend.IsSome && name <> callerBaselineFtTemp then
            emitter.LocalRootDisps.Add disp |> ignore
        disp

let private rootDispTableFor (rootDisps: int32 list) =
#if RJS_COMPILER_WORKER
    nativeint (Js.CompilerWorker.RjsSession.allocRoDataInt32sCached rootDisps)
#else
    let mutable hash = 1469598103934665603L
    for disp in rootDisps do
        hash <- (hash ^^^ int64 disp) * 1099511628211L
    match rootDispTableCache.TryGetValue hash with
    | true, bucket ->
        match bucket |> Seq.tryFind (fun (known, _) -> known = rootDisps) with
        | Some(_, ptr) -> ptr
        | None ->
            let ptr = Marshal.AllocHGlobal(rootDisps.Length * 4)
            rootDisps |> List.iteri (fun i disp -> Marshal.WriteInt32(ptr + nativeint (i * 4), disp))
            bucket.Add(rootDisps, ptr)
            ptr
    | false, _ ->
        let ptr = Marshal.AllocHGlobal(rootDisps.Length * 4)
        rootDisps |> List.iteri (fun i disp -> Marshal.WriteInt32(ptr + nativeint (i * 4), disp))
        let bucket = ResizeArray<int32 list * nativeint>()
        bucket.Add(rootDisps, ptr)
        rootDispTableCache.[hash] <- bucket
        ptr
#endif

let private markLocalRootDisp (emitter: ThreadedEmitter) disp =
    emitter.LocalRootDisps.Add disp |> ignore

let private localRootDisp (emitter: ThreadedEmitter) name =
    let disp = localDisp emitter name
    markLocalRootDisp emitter disp
    disp

let private emitEnterCurrentBaselineFtIdxInline (emitter: ThreadedEmitter) (ftIdx: int) =
    let callerFtDisp = localDisp emitter callerBaselineFtTemp
    emitter.Buffer.Load(Reg.R0, heapBase, currentBaselineFtIdxDisp)
    emitter.Buffer.Store(Reg.FP, callerFtDisp, Reg.R0)
    emitStoreCurrentBaselineFtIdxInline emitter ftIdx

let private emitRestoreCurrentBaselineFtIdxInline (emitter: ThreadedEmitter) =
    match emitter.Locals.TryGetValue callerBaselineFtTemp with
    | true, callerFtDisp ->
        emitter.Buffer.Load(Reg.R11, Reg.FP, callerFtDisp)
        emitter.Buffer.Store(heapBase, currentBaselineFtIdxDisp, Reg.R11)
    | false, _ -> ()

let private align8 value = (value + 7) &&& ~~~7

let private objectLiteralStaticDescriptorHeaderBytes = 16

let private tryStaticObjectLiteralPropertyName key =
    match key with
    | Named name when name <> "__proto__" -> Some name
    | Computed(ELiteral(LString name)) when name <> "__proto__" -> Some name
    | _ -> None

let private tryStaticObjectLiteralNames props =
    let names = ResizeArray<string>()
    let mutable ok = true
    for key, _ in props do
        match tryStaticObjectLiteralPropertyName key with
        | Some name -> names.Add name
        | None -> ok <- false
    if ok then Some(List.ofSeq names) else None

let private allocateObjectLiteralStaticDescriptor (shape: Js.Object.Shape.Shape) (slotIndices: int list) =
#if RJS_COMPILER_WORKER
    let vals = [ yield int32 shape.Id; yield shape.SlotCount; yield slotIndices.Length; yield 0; yield! slotIndices ]
    Js.CompilerWorker.RjsSession.allocRoDataInt32s vals
#else
    let bytes = objectLiteralStaticDescriptorHeaderBytes + slotIndices.Length * 4
    let ptr = Marshal.AllocHGlobal(nativeint bytes)
    Marshal.WriteInt32(ptr, 0, int32 shape.Id)
    Marshal.WriteInt32(ptr, 4, shape.SlotCount)
    Marshal.WriteInt32(ptr, 8, slotIndices.Length)
    Marshal.WriteInt32(ptr, 12, 0)
    slotIndices
    |> List.iteri (fun i slot ->
        Marshal.WriteInt32(ptr, objectLiteralStaticDescriptorHeaderBytes + i * 4, slot))
    int64 ptr
#endif

let private tryCreateStaticObjectLiteralDescriptor (shapeRegistry: Js.Object.Shape.ShapeRegistry option) props =
    match shapeRegistry, tryStaticObjectLiteralNames props with
    | Some registry, Some names ->
        let shape, slotIndices = registry.GetOrCreateStaticShapeWithProto(names)
        Some(allocateObjectLiteralStaticDescriptor shape slotIndices)
    | _ -> None


// Both B4 descriptor kinds are four native words (32 bytes: two stack granules
// on every target): [SP+0] previous descriptor, [SP+8] kind, [SP+16] the JS frame
// pointer, [SP+24] eval end (kind -3) or argument count (kind -2). The caller has
// reserved the record and stored [SP+24]; publish only the completed record.
// R11 is the only scratch register, so all arguments and caller saves survive.
let private emitLinkRootDescriptor (buf: B4Asm) (kind: int64) =
    buf.JsFp(Reg.R11)
    buf.Store(Reg.SP, 16, Reg.R11)
    buf.MovImm(Reg.R11, kind)
    buf.Store(Reg.SP, 8, Reg.R11)
    buf.Store(heapBase, gcRootSpillCountDisp, Reg.R11)
    buf.Load(Reg.R11, heapBase, gcRootSpillBaseDisp)
    buf.Store(Reg.SP, 0, Reg.R11)
    buf.Mov(Reg.R11, Reg.SP)
    buf.Store(heapBase, gcRootSpillBaseDisp, Reg.R11)

let private rootDescriptorBytes = 32

let private emitPushValueStackRootFrame (buf: B4Asm) consumedBytes =
    // Threaded words can pop their operands before calling out. Include those
    // physical slots too; R13 itself can change after publication. No heap value
    // is copied or kept in a register by this descriptor.
    buf.AdjustSp(-rootDescriptorBytes)
    if consumedBytes = 0 then buf.Store(Reg.SP, 24, evalSp)
    else
        buf.Lea(Reg.R11, evalSp, consumedBytes)
        buf.Store(Reg.SP, 24, Reg.R11)
    emitLinkRootDescriptor buf B4Frame.Kind

let private emitPushJsArgsRootFrame (buf: B4Asm) =
    // Includes the closure, excludes the separate receiver; the -2 walker
    // traces both. Only valid for a JS call, never the managed program entry.
    buf.AdjustSp(-rootDescriptorBytes)
    buf.JsFp(Reg.R11)
    buf.Load(Reg.R11, Reg.R11, 24)
    buf.Store(Reg.SP, 24, Reg.R11)
    emitLinkRootDescriptor buf -2L

let private emitPopRootDescriptor (buf: B4Asm) =
    // Normal return: the collector updated the original slots. An exceptional
    // return restores the handler's saved link instead and needs no copy-back.
    buf.Load(Reg.R11, Reg.SP, 0)
    buf.Store(heapBase, gcRootSpillBaseDisp, Reg.R11)
    let noPrev = buf.Branch(C.isZero Reg.R11)
    buf.Load(Reg.R11, Reg.R11, 8)
    buf.PatchHere(noPrev)
    buf.Store(heapBase, gcRootSpillCountDisp, Reg.R11)
    buf.AdjustSp(rootDescriptorBytes)

/// Visit declarations in slot order: a catch parameter follows the protected
/// body and precedes its handler's locals. Never enter a nested function.
let private iterDeclarations varsOnly body add =
    Walk.run (Walk.body body) (fun push node ->
        match node with
        | Walk.Declaration d -> if not varsOnly || d.Kind = Var then add d.Name
        | Walk.Statement(SFunctionDecl(name, _)) -> if not varsOnly then add name
        | Walk.Catch c ->
            if not varsOnly then Option.iter add c.Binding
            Walk.body c.Body push
        | Walk.Statement _ -> Walk.children push node
        | _ -> ()
        true) |> ignore

let private tryRestFrameReadIndexExpr expr =
    match expr with
    | ELiteral(LNumber n)
        when not (Double.IsNaN n) &&
             not (Double.IsInfinity n) &&
             n >= 0.0 &&
             n <= 4095.0 &&
             Math.Floor n = n ->
        Some(int n)
    | ELiteral(LString s) ->
        match Int32.TryParse s with
        | true, index when index >= 0 && index <= 4095 -> Some index
        | _ -> None
    | _ -> None

let private computeRestCandidateSet (restName: string) (fn: FuncDef) =
    let directAliases =
        fn.Body
        |> Seq.collect (function
            | SVarDecl decls ->
                decls
                |> Seq.choose (fun decl ->
                    match decl.Value with
                    | Some(EVar name) when name = restName && decl.Name <> restName -> Some decl.Name
                    | _ -> None)
            | _ -> Seq.empty)
        |> Set.ofSeq
    Set.add restName directAliases

let private exprMentionsAny (names: Set<string>) (expr: Expr) =
    not (Walk.run (Walk.single (Walk.Expression expr)) (fun push node ->
        match node with
        | Walk.VariableRead name -> not (Set.contains name names)
        | Walk.Function _ -> true
        | _ -> Walk.children push node; true))

let private validateCandidateArgumentReads (candidates: Set<string>) (allowRead: Expr -> bool) (fn: FuncDef) =
    let valid =
        Walk.run (Walk.body fn.Body) (fun push node ->
            match node with
            | Walk.Expression e when allowRead e -> true
            // Making the Arguments object of an array that is never made.
            | Walk.Statement(SExpr(RealmIntrinsicCall Js.Lang.Ast.MakeArguments (EVar name :: _))) when Set.contains name candidates ->
                true
            // `r[0](x)` calls with the rest array as `this`: the array escapes,
            // so it must exist (the method-call emission reads the receiver).
            | Walk.Expression(ECall(ERead(EVar name, _, _), Some _, _, _, _)) when Set.contains name candidates ->
                false
            | Walk.VariableRead name | Walk.Statement(SFunctionDecl(name, _)) ->
                not (Set.contains name candidates)
            | Walk.Expression(EAssign(target, value)) ->
                push (Walk.Expression value)
                not (exprMentionsAny candidates target)
            | Walk.Declaration d when Set.contains d.Name candidates ->
                match d.Value with
                | Some(EVar name) ->
                    match fn.RestParameter with
                    | Some restName -> d.Name <> restName && name = restName
                    | None -> false
                | _ -> false
            | Walk.Catch c ->
                Walk.body c.Body push
                Option.forall (fun n -> not (Set.contains n candidates)) c.Binding
            | Walk.Function _ -> true
            | _ -> Walk.children push node; true)
    if valid then candidates else Set.empty

let private computeRestFrameReadNames (fn: FuncDef) =
    match fn.Kind, fn.RestParameter with
    | Ordinary, Some restName ->
        let candidates = computeRestCandidateSet restName fn
        let isAllowedRestRead = function
            | ERead(EVar name, Named "length", false) when Set.contains name candidates -> true
            | ERead(EVar name, Computed keyExpr, false) when Set.contains name candidates ->
                tryRestFrameReadIndexExpr keyExpr |> Option.isSome
            | _ -> false
        validateCandidateArgumentReads candidates isAllowedRestRead fn
    | _ -> Set.empty

[<Struct>]
type private FunctionChildRef = {
    DeclName: string option
    Fn: FuncDef
}

let private bodyChildRefs body =
    let refs = ResizeArray<FunctionChildRef>()
    Walk.run (Walk.body body) (fun push node ->
        match node with
        | Walk.Statement(SFunctionDecl(name, fn)) -> refs.Add { DeclName = Some name; Fn = fn }
        | Walk.Function fn -> refs.Add { DeclName = None; Fn = fn }
        | _ -> Walk.scopeChildren push node
        true) |> ignore
    refs

let private childFunctionReferencesAny names body =
    if Set.isEmpty names then false else
    let pending = Stack<FuncDef>()
    let addChildren body =
        let children = bodyChildRefs body
        for i = children.Count - 1 downto 0 do pending.Push children.[i].Fn
    addChildren body
    let mutable found = false
    while not found && pending.Count <> 0 do
        let fn = pending.Pop()
        found <- not (Walk.run (Walk.body fn.Body) (fun push node ->
            match node with
            | Walk.VariableRead name -> not (Set.contains name names)
            | Walk.Function _ -> true
            | _ -> Walk.children push node; true))
        if not found then addChildren fn.Body
    found

let private computeNumericLocals (excludedNames: Set<string>) (fn: FuncDef) =
    let banned = HashSet<string>(excludedNames, StringComparer.Ordinal)
    for p in fn.Parameters do banned.Add p |> ignore
    Option.iter (fun n -> banned.Add n |> ignore) fn.SelfBinding
    Option.iter (fun n -> banned.Add n |> ignore) fn.CalleeBinding
    let decls = HashSet<string>(StringComparer.Ordinal)
    let assigns = System.Collections.Generic.Dictionary<string, ResizeArray<Expr>>(StringComparer.Ordinal)
    let addAssign name expr =
        let list =
            match assigns.TryGetValue name with
            | true, l -> l
            | false, _ ->
                let l = ResizeArray<Expr>()
                assigns.[name] <- l
                l
        list.Add expr
    Walk.run (Walk.body fn.Body) (fun push node ->
        match node with
        | Walk.Statement(SLoop(_, (ForIn | ForOf), initOpt, condOpt, stepOpt, body)) ->
            Option.iter (fun initStmt ->
                Walk.run (Walk.single (Walk.Statement initStmt)) (fun push2 n2 ->
                    match n2 with
                    | Walk.Declaration d -> banned.Add d.Name |> ignore
                    | Walk.VariableRead n -> banned.Add n |> ignore
                    | Walk.Expression(EAssign(EVar n, _)) -> banned.Add n |> ignore
                    | Walk.Function _ -> ()
                    | _ -> Walk.children push2 n2
                    true) |> ignore) initOpt
            Option.iter (Walk.Expression >> push) condOpt
            Option.iter (Walk.Expression >> push) stepOpt
            Walk.body body push
        | Walk.Declaration d ->
            match d.Value with
            | Some value ->
                decls.Add d.Name |> ignore
                addAssign d.Name value
                push (Walk.Expression value)
            | None ->
                banned.Add d.Name |> ignore
        | Walk.Catch c ->
            Option.iter (fun n -> banned.Add n |> ignore) c.Binding
            Walk.body c.Body push
        | Walk.Expression(EAssign(target, value)) ->
            match target with
            | EVar n -> addAssign n value
            | _ -> ()
            push (Walk.Expression value)
        | Walk.Statement(SFunctionDecl(name, _)) ->
            banned.Add name |> ignore
        | Walk.Function _ -> ()
        | _ -> Walk.children push node
        true) |> ignore
    let nonBannedCandidates =
        decls
        |> Seq.filter (fun n -> not (banned.Contains n))
        |> Set.ofSeq
    let capturedByChild =
        if Set.isEmpty nonBannedCandidates then Set.empty
        else
            nonBannedCandidates
            |> Set.filter (fun n -> childFunctionReferencesAny (Set.singleton n) fn.Body)
    let mutSet = ref (Set.difference nonBannedCandidates capturedByChild)
    let rec isNumericExpr (nums: Set<string>) = function
        | ELiteral(LNumber _) -> true
        | EVar name -> Set.contains name nums
        | EUnary((Js.Lang.Ast.PreInc | Js.Lang.Ast.PreDec | Js.Lang.Ast.PostInc | Js.Lang.Ast.PostDec | Js.Lang.Ast.Pos | Js.Lang.Ast.Neg | Js.Lang.Ast.BitNot | Js.Lang.Ast.ToNumeric), inner) ->
            isNumericExpr nums inner
        | EBinary((Js.Lang.Ast.Add | Js.Lang.Ast.Sub | Js.Lang.Ast.Mul | Js.Lang.Ast.Div | Js.Lang.Ast.Mod | Js.Lang.Ast.Exp | Js.Lang.Ast.BitAnd | Js.Lang.Ast.BitOr | Js.Lang.Ast.BitXor | Js.Lang.Ast.Shl | Js.Lang.Ast.Shr | Js.Lang.Ast.UShr), a, b) ->
            isNumericExpr nums a && isNumericExpr nums b
        | EAssign(EVar _, rhs) -> isNumericExpr nums rhs
        | _ -> false
    let mutable changed = true
    while changed do
        changed <- false
        let current = mutSet.Value
        let next =
            current
            |> Set.filter (fun name ->
                match assigns.TryGetValue name with
                | true, rhss -> rhss |> Seq.forall (isNumericExpr current)
                | false, _ -> false)
        if next.Count <> current.Count then
            mutSet.Value <- next
            changed <- true
    mutSet.Value

let private isPlainNumericIndexExpr (numericLocals: Set<string>) =
    let rec isNumeric = function
        | ELiteral(LNumber _) -> true
        | EVar name -> Set.contains name numericLocals
        | EUnary((Js.Lang.Ast.PreInc | Js.Lang.Ast.PreDec | Js.Lang.Ast.PostInc | Js.Lang.Ast.PostDec | Js.Lang.Ast.Pos | Js.Lang.Ast.Neg | Js.Lang.Ast.BitNot | Js.Lang.Ast.ToNumeric), inner) ->
            isNumeric inner
        | EBinary((Js.Lang.Ast.Add | Js.Lang.Ast.Sub | Js.Lang.Ast.Mul | Js.Lang.Ast.Div | Js.Lang.Ast.Mod | Js.Lang.Ast.Exp | Js.Lang.Ast.BitAnd | Js.Lang.Ast.BitOr | Js.Lang.Ast.BitXor | Js.Lang.Ast.Shl | Js.Lang.Ast.Shr | Js.Lang.Ast.UShr), a, b) ->
            isNumeric a && isNumeric b
        | EAssign(EVar _, rhs) -> isNumeric rhs
        | _ -> false
    isNumeric

let private computePlainArgumentsNames (fn: FuncDef) (restFrameReadNames: Set<string>) =
    match fn.Kind, fn.RestParameter with
    | Ordinary, Some restName when Set.isEmpty restFrameReadNames ->
        let candidates = computeRestCandidateSet restName fn
        let numericLocals = computeNumericLocals candidates fn
        let isNumericIndex = isPlainNumericIndexExpr numericLocals
        let isAllowedPlainRead = function
            | ERead(EVar name, Named "length", false) when Set.contains name candidates -> true
            | ERead(EVar name, Computed keyExpr, false) when Set.contains name candidates ->
                isNumericIndex keyExpr && not (exprMentionsAny candidates keyExpr)
            | _ -> false
        validateCandidateArgumentReads candidates isAllowedPlainRead fn
    | _ -> Set.empty

let private collectEscapingFunctionRefs body =
    let mutable names = Set.empty
    Walk.run (Walk.body body) (fun push node ->
        match node with
        | Walk.VariableRead name -> names <- Set.add name names
        | Walk.Function _ -> ()
        | Walk.Expression(ECall(EVar _, receiver, args, _, _)) ->
            receiver |> Option.iter (Walk.Expression >> push)
            for arg in args do push (Walk.Expression arg)
        | _ -> Walk.children push node
        true) |> ignore
    names

let private hoistedFunctionDecls (body: Stmt list) =
    let children = bodyChildRefs body
    let hoisted = ResizeArray()
    for childIndex = 0 to children.Count - 1 do
        let child = children.[childIndex]
        match child.DeclName with
        | Some name -> hoisted.Add(name, child.Fn, childIndex)
        | None -> ()
    List.ofSeq hoisted

let private newNameHashSet () =
    HashSet<string>(StringComparer.Ordinal)

let private emptyNameHashSet () =
    newNameHashSet()

// Shared read-only empties for leaf/deferred nodes (must never be mutated).
let private emptyReadOnlyHashSet = HashSet<string>(StringComparer.Ordinal)
let private emptyReadOnlyEnvSlots = Dictionary<string, int>(StringComparer.Ordinal)
let private emptyReadOnlyBindings = Dictionary<string, BindingRef>(StringComparer.Ordinal)
let private emptyReadOnlyChildByFunction = Dictionary<FuncDef, FunctionLayout>(HashIdentity.Reference)
let private emptyFunctionLayouts = Array.empty<FunctionLayout>

let private isHeaderLocal (fn: FuncDef) (name: string) =
    match fn.SelfBinding, fn.CalleeBinding, fn.RestParameter with
    | Some s, _, _ when s = name -> true
    | _, Some c, _ when c = name -> true
    | _, _, Some r when r = name -> true
    | _ ->
        let rec loop = function
            | [] -> false
            | p :: rest -> p = name || loop rest
        loop fn.Parameters

let private differenceNameHashSet (left: HashSet<string>) (right: HashSet<string>) =
    let result = HashSet<string>(left, StringComparer.Ordinal)
    result.ExceptWith(right)
    result

let private collectLayoutBodyInfo (body: Stmt list) =
    let childFns = ResizeArray<FuncDef>()
    let refs = newNameHashSet()
    let decls = newNameHashSet()
    let mutable consts = emptyReadOnlyHashSet
    let collect node =
        match node with
        | Walk.Function fn -> childFns.Add fn
        | Walk.VariableRead name -> refs.Add name |> ignore
        | Walk.Declaration d ->
            decls.Add d.Name |> ignore
            if d.Kind = Const then
                if obj.ReferenceEquals(consts, emptyReadOnlyHashSet) then
                    consts <- newNameHashSet()
                consts.Add d.Name |> ignore
        | Walk.Statement(SFunctionDecl(name, _)) -> decls.Add name |> ignore
        | Walk.Catch c -> Option.iter (fun name -> decls.Add name |> ignore) c.Binding
        | _ -> ()
    // Small trees need no scratch array. At a fixed depth switch the whole
    // subtree to the worklist; both routes enumerate the same scope edges.
    let mutable depth = 0
    let rec scan node =
        collect node
        if depth < 16 then
            depth <- depth + 1
            Walk.scopeChildren scan node
            depth <- depth - 1
        else
            Walk.run (fun push -> Walk.scopeChildren push node) (fun push child ->
                collect child
                Walk.scopeChildren push child
                true) |> ignore
    Walk.body body scan
    childFns.ToArray(), refs, decls, consts

let private collectRootDecls (body: Stmt list) =
    let decls = newNameHashSet()
    let vars = newNameHashSet()
    Walk.run (Walk.body body) (fun push node ->
        match node with
        | Walk.Declaration d ->
            decls.Add d.Name |> ignore
            if d.Kind = Var then vars.Add d.Name |> ignore
        | Walk.Statement(SFunctionDecl(name, _)) -> decls.Add name |> ignore
        | Walk.Catch c ->
            Option.iter (fun name -> decls.Add name |> ignore) c.Binding
            Walk.body c.Body push
        | Walk.Statement _ -> Walk.children push node
        | _ -> ()
        true) |> ignore
    decls, vars


type private RawFunctionLayout = {
    Fn: FuncDef option
    Locals: HashSet<string>
    ConstLocals: HashSet<string>
    DirectRefs: HashSet<string>
    UpwardRefs: HashSet<string>
    CapturedLocals: HashSet<string>
    Children: RawFunctionLayout array
    IsDeferredStub: bool
    HasBodyDecls: bool
}
[<Struct>]
type private LayoutWork =
    | VisitLayout of RawFunctionLayout array * int * FuncDef option
    | FinishLayout of RawFunctionLayout

let private emptyRawChildren = Array.empty<RawFunctionLayout>

let private analyzeFunctionTree (rootFunction: FuncDef option) (locals: HashSet<string>) (body: Stmt list) =
    // Allocate the child array on entry; publish upward captures only on exit.
    let root = Array.zeroCreate<RawFunctionLayout> 1
    let work = Stack<LayoutWork>()
    work.Push(VisitLayout(root, 0, rootFunction))
    while work.Count > 0 do
        match work.Pop() with
        | VisitLayout(target, slot, fnOpt) ->
            match fnOpt with
            | Some fn when (match fn.Body with [SDeferredBody _] -> true | _ -> false) ->
                let refs =
                    match fn.Body with
                    | [SDeferredBody(r, _)] -> r
                    | _ -> []
                let mutable upwardRefs = emptyReadOnlyHashSet
                for name in refs do
                    if not (isHeaderLocal fn name) then
                        if obj.ReferenceEquals(upwardRefs, emptyReadOnlyHashSet) then
                            upwardRefs <- newNameHashSet()
                        upwardRefs.Add name |> ignore
                target.[slot] <- {
                    Fn = Some fn
                    Locals = emptyReadOnlyHashSet
                    ConstLocals = emptyReadOnlyHashSet
                    DirectRefs = emptyReadOnlyHashSet
                    UpwardRefs = upwardRefs
                    CapturedLocals = emptyReadOnlyHashSet
                    Children = emptyRawChildren
                    IsDeferredStub = true
                    HasBodyDecls = false
                }
            | _ ->
                let body = match fnOpt with Some fn -> fn.Body | None -> body
                let childFns, refs, bodyDecls, bodyConsts = collectLayoutBodyInfo body
                let hasBodyDecls = bodyDecls.Count > 0
                let locals =
                    match fnOpt with
                    | None -> locals
                    | Some fn ->
                        Option.iter (fun name -> bodyDecls.Add name |> ignore) fn.SelfBinding
                        Option.iter (fun name -> bodyDecls.Add name |> ignore) fn.CalleeBinding
                        for name in fn.Parameters do bodyDecls.Add name |> ignore
                        Option.iter (fun name -> bodyDecls.Add name |> ignore) fn.RestParameter
                        bodyDecls
                let directRefs = if fnOpt.IsNone && childFns.Length = 0 then emptyNameHashSet() else refs
                let children = if childFns.Length = 0 then emptyRawChildren else Array.zeroCreate childFns.Length
                let upwardRefs = newNameHashSet()
                for name in directRefs do
                    if not (locals.Contains name) then upwardRefs.Add name |> ignore
                let captured = if childFns.Length = 0 then emptyReadOnlyHashSet else newNameHashSet()
                let node = {
                    Fn = fnOpt; Locals = locals; ConstLocals = bodyConsts; DirectRefs = directRefs
                    UpwardRefs = upwardRefs; CapturedLocals = captured; Children = children
                    IsDeferredStub = false; HasBodyDecls = hasBodyDecls
                }
                target.[slot] <- node
                if childFns.Length > 0 then
                    work.Push(FinishLayout node)
                    for i = childFns.Length - 1 downto 0 do
                        work.Push(VisitLayout(children, i, Some childFns.[i]))
        | FinishLayout node ->
            for child in node.Children do
                for name in child.UpwardRefs do
                    if node.Locals.Contains name then node.CapturedLocals.Add name |> ignore
                    else node.UpwardRefs.Add name |> ignore
    root.[0]

let private buildFunctionLayouts tiering globalLexicals parentEnvs rootRaw =
    let root = Array.zeroCreate<FunctionLayout> 1
    let work = Stack<struct ((Dictionary<string, int> * HashSet<string>) list * RawFunctionLayout * FunctionLayout array * int * Dictionary<FuncDef,FunctionLayout> option)>()
    work.Push(struct (parentEnvs, rootRaw, root, 0, None))
    while work.Count > 0 do
        let struct (ancestors, raw, target, slot, parentIndex) = work.Pop()
        if raw.IsDeferredStub then
            let layout = {
                Function = raw.Fn
                Tiering = tiering
                GlobalLexicals = globalLexicals
                Locals = emptyReadOnlyHashSet
                ConstLocals = emptyReadOnlyHashSet
                CapturedLocals = emptyReadOnlyHashSet
                EnvSlots = emptyReadOnlyEnvSlots
                ParentEnvs = ancestors
                Bindings = emptyReadOnlyBindings
                Children = emptyFunctionLayouts
                ChildByFunction = emptyReadOnlyChildByFunction
                NeedsEnv = false
                HasBodyDecls = false
            }
            target.[slot] <- layout
            match raw.Fn, parentIndex with
            | Some fn, Some index -> index.[fn] <- layout
            | _ -> ()
        else
            let envSlots =
                if raw.CapturedLocals.Count = 0 then emptyReadOnlyEnvSlots
                else
                    let d = Dictionary<string, int>(raw.CapturedLocals.Count, StringComparer.Ordinal)
                    let mutable i = 0
                    for name in raw.CapturedLocals do
                        d.[name] <- i
                        i <- i + 1
                    d
            let resolve name =
                if raw.Locals.Contains name then
                    match envSlots.TryGetValue name with
                    | true, slot -> LocalEnv slot
                    | false, _ -> StackLocal
                else
                    let rec find depth (envs: (System.Collections.Generic.Dictionary<string, int> * HashSet<string>) list) =
                        match envs with
                        | [] -> Global
                        | (env, _) :: rest ->
                            match env.TryGetValue name with
                            | true, slot -> ParentEnv(depth, slot)
                            | false, _ -> find (depth + 1) rest
                    let firstParentDepth = if envSlots.Count > 0 then 1 else 0
                    find firstParentDepth ancestors
            let bindings =
                if raw.DirectRefs.Count = 0 && raw.UpwardRefs.Count = 0 then emptyReadOnlyBindings
                else
                    let d = Dictionary<string, BindingRef>(raw.DirectRefs.Count + raw.UpwardRefs.Count, StringComparer.Ordinal)
                    for name in raw.DirectRefs do
                        d.[name] <- resolve name
                    for name in raw.UpwardRefs do
                        if not (d.ContainsKey name) then
                            d.[name] <- resolve name
                    d
            // Only functions that actually allocate an environment object appear
            // in the runtime parent-env chain. No-env intermediate functions pass
            // their current env pointer straight through to child closures, so
            // counting an empty layout here shifts captured parent bindings by one
            // depth and breaks nested callbacks.
            let childAncestors =
                if envSlots.Count > 0 then (envSlots, raw.ConstLocals) :: ancestors else ancestors
            let children =
                if raw.Children.Length = 0 then emptyFunctionLayouts
                else Array.zeroCreate raw.Children.Length
            let childByFunction =
                if raw.Children.Length = 0 then emptyReadOnlyChildByFunction
                else Dictionary<FuncDef, FunctionLayout>(raw.Children.Length, HashIdentity.Reference)
            let layout = {
                Function = raw.Fn
                Tiering = tiering
                GlobalLexicals = globalLexicals
                Locals = raw.Locals
                ConstLocals = raw.ConstLocals
                CapturedLocals = raw.CapturedLocals
                EnvSlots = envSlots
                ParentEnvs = ancestors
                Bindings = bindings
                Children = children
                ChildByFunction = childByFunction
                NeedsEnv = envSlots.Count > 0
                HasBodyDecls = raw.HasBodyDecls
            }
            target.[slot] <- layout
            match raw.Fn, parentIndex with
            | Some fn, Some index -> index.[fn] <- layout
            | _ -> ()
            for i = raw.Children.Length - 1 downto 0 do
                work.Push(struct (childAncestors, raw.Children.[i], children, i, Some childByFunction))
    root.[0]

let private analyzeProgram tiering (program: Program) =
    let rootDecls, rootVars = collectRootDecls program.Body
    let globalLexicals =
        if program.Kind = Script then
            program.ScriptLexicalDecls |> Seq.map fst |> Set.ofSeq
        else
            Set.empty
    let rootGlobalVars =
        match program.Kind with
        | Script ->
            let globals = rootVars
            for name, _ in program.ScriptLexicalDecls do
                globals.Add name |> ignore
            for name in program.SyntheticLocals do
                globals.Remove name |> ignore
            globals
        | Module -> emptyNameHashSet()
    let rootLocals = differenceNameHashSet rootDecls rootGlobalVars
    let raw = analyzeFunctionTree None rootLocals program.Body
    buildFunctionLayouts tiering globalLexicals [] raw

/// Each operand runs above a known number of values already on the eval
/// stack. Propagate that offset downwards and take a single global maximum.
let private stmtListValueStackSlots (stmts: Stmt list) =
    let mutable high = 1
    let mutable pending : Stack<struct (int * Walk.Node)> = null
    let rec visitNode depth (n: int) (node: Walk.Node) =
        high <- max high (n + 1)
        if depth >= 32 then
            if isNull pending then pending <- Stack<struct (int * Walk.Node)>()
            pending.Push(struct (n, node))
        else
            let d1 = depth + 1
            let visitArgs offset items =
                let mutable i = 0
                for item in items do
                    visitNode d1 (offset + i) (Walk.Expression item)
                    i <- i + 1
            match node with
            | Walk.Expression e ->
                match e with
                | EVar _ | EThis | ELiteral _ | EFunction _ | EGlobalThis | EIntrinsic _ -> ()
                | ESequence vs -> for v in vs do visitNode d1 n (Walk.Expression v)
                | EBuiltinCall(_, vs) | EArray vs -> visitArgs n vs
                | EObject props ->
                    match tryStaticObjectLiteralNames props with
                    | Some _ ->
                        let mutable i = 0
                        for _, v in props do
                            visitNode d1 (n + i) (Walk.Expression v)
                            i <- i + 1
                    | None ->
                        for k, v in props do
                            match k with
                            | Computed key ->
                                visitNode d1 (n + 2) (Walk.Expression key)
                                visitNode d1 (n + 3) (Walk.Expression v)
                            | _ -> visitNode d1 (n + 2) (Walk.Expression v)
                | ERead(b,k,_) | EDelete(b,k) ->
                    visitNode d1 n (Walk.Expression b)
                    match k with Computed key -> visitNode d1 (n + 1) (Walk.Expression key) | _ -> ()
                | EWrite(b,k,v,_) ->
                    visitNode d1 n (Walk.Expression b)
                    match k with
                    | Computed key ->
                        visitNode d1 (n + 1) (Walk.Expression key)
                        visitNode d1 (n + 2) (Walk.Expression v)
                    | _ -> visitNode d1 (n + 1) (Walk.Expression v)
                | ECall(ERead(b,k,false), Some _, vs, Method, _) ->
                    visitNode d1 n (Walk.Expression b)
                    match k with Computed key -> visitNode d1 (n + 2) (Walk.Expression key) | _ -> ()
                    high <- max high (n + 2)
                    visitArgs (n + 2) vs
                | ECall(f,r,vs,_,_) ->
                    visitNode d1 n (Walk.Expression f)
                    match r with Some receiver -> visitNode d1 (n + 1) (Walk.Expression receiver) | None -> ()
                    high <- max high (n + 2)
                    visitArgs (n + 2) vs
                | EUnary(_,v) -> visitNode d1 n (Walk.Expression v)
                | EAwait(_,v) -> visitNode d1 (n + 3) (Walk.Expression v)
                | EYield(_,v) ->
                    high <- max high (n + 4)
                    match v with Some value -> visitNode d1 (n + 3) (Walk.Expression value) | None -> ()
                | EYieldStar(_,v) ->
                    high <- max high (n + 4)
                    visitNode d1 (n + 2) (Walk.Expression v)
                | EBinary((Js.Lang.Ast.And | Js.Lang.Ast.Or | Js.Lang.Ast.NullCoalesce), a, b) ->
                    visitNode d1 n (Walk.Expression a)
                    visitNode d1 n (Walk.Expression b)
                | EBinary(_,a,b) | EAssign(a,b) ->
                    visitNode d1 n (Walk.Expression a)
                    visitNode d1 (n + 1) (Walk.Expression b)
                | EConditional(c,t,f) ->
                    visitNode d1 n (Walk.Expression c)
                    visitNode d1 n (Walk.Expression t)
                    visitNode d1 n (Walk.Expression f)
            | Walk.Statement(SSwitch(e,cases)) ->
                visitNode d1 0 (Walk.Expression e)
                for c in cases do
                    match c.Test with Some t -> visitNode d1 1 (Walk.Expression t) | None -> ()
                    for s in c.Body do visitNode d1 0 (Walk.Statement s)
            | Walk.Statement(SLoop(_,ForOf,i,c,step,body)) ->
                high <- max high 4
                match i with Some s -> visitNode d1 0 (Walk.Statement s) | None -> ()
                match c with Some e -> visitNode d1 2 (Walk.Expression e) | None -> ()
                match step with Some e -> visitNode d1 0 (Walk.Expression e) | None -> ()
                for s in body do visitNode d1 0 (Walk.Statement s)
            | Walk.Statement(SFunctionDecl _) -> ()
            | _ -> Walk.children (fun child -> visitNode d1 0 child) node
    for s in stmts do visitNode 0 0 (Walk.Statement s)
    if not (isNull pending) then
        let expr offset e = pending.Push(struct (offset, Walk.Expression e))
        let stmt s = pending.Push(struct (0, Walk.Statement s))
        let args offset items = List.iteri (fun i e -> expr (offset + i) e) items
        while pending.Count > 0 do
            let struct (n, node) = pending.Pop()
            high <- max high (n + 1)
            match node with
            | Walk.Expression e ->
                match e with
                | EVar _ | EThis | ELiteral _ | EFunction _ | EGlobalThis | EIntrinsic _ -> ()
                | ESequence vs -> List.iter (expr n) vs
                | EBuiltinCall(_, vs) | EArray vs -> args n vs
                | EObject props ->
                    match tryStaticObjectLiteralNames props with
                    | Some _ -> props |> List.iteri (fun i (_, v) -> expr (n + i) v)
                    | None ->
                        for k, v in props do
                            match k with
                            | Computed key -> expr (n + 2) key; expr (n + 3) v
                            | _ -> expr (n + 2) v
                | ERead(b,k,_) | EDelete(b,k) ->
                    expr n b
                    match k with Computed key -> expr (n + 1) key | _ -> ()
                | EWrite(b,k,v,_) ->
                    expr n b
                    match k with
                    | Computed key -> expr (n + 1) key; expr (n + 2) v
                    | _ -> expr (n + 1) v
                | ECall(ERead(b,k,false), Some _, vs, Method, _) ->
                    expr n b
                    match k with Computed key -> expr (n + 2) key | _ -> ()
                    high <- max high (n + 2)
                    args (n + 2) vs
                | ECall(f,r,vs,_,_) ->
                    expr n f; Option.iter (expr (n + 1)) r
                    high <- max high (n + 2)
                    args (n + 2) vs
                | EUnary(_,v) -> expr n v
                | EAwait(_,v) -> expr (n + 3) v
                | EYield(_,v) -> high <- max high (n + 4); Option.iter (expr (n + 3)) v
                | EYieldStar(_,v) -> high <- max high (n + 4); expr (n + 2) v
                | EBinary((Js.Lang.Ast.And | Js.Lang.Ast.Or | Js.Lang.Ast.NullCoalesce), a, b) -> expr n a; expr n b
                | EBinary(_,a,b) | EAssign(a,b) -> expr n a; expr (n + 1) b
                | EConditional(c,t,f) -> expr n c; expr n t; expr n f
            | Walk.Statement(SSwitch(e,cases)) ->
                expr 0 e
                for c in cases do Option.iter (expr 1) c.Test; List.iter stmt c.Body
            | Walk.Statement(SLoop(_,ForOf,i,c,step,body)) ->
                high <- max high 4
                Option.iter stmt i; Option.iter (expr 2) c; Option.iter (expr 0) step; List.iter stmt body
            | Walk.Statement(SFunctionDecl _) -> ()
            | _ -> Walk.children (fun child -> pending.Push(struct (0,child))) node
    high

let private taggedLiteralBits = function
    | LUndefined -> Some(int64 Js.Value.Tagged.jsUndefined)
    | LNull -> Some(int64 Js.Value.Tagged.jsNull)
    | LBool value -> Some(int64 (Js.Value.Tagged.mkBool value))
    // -0 is integral and in range, but no Smi holds it: it is pushed as a heap number.
    | LNumber n when Double.IsFinite n && Math.Truncate n = n && n >= -268435456.0 && n <= 268435455.0
                     && not (n = 0.0 && Double.IsNegative n) ->
        Some(int64 (Js.Value.Tagged.mkSmi (int32 n)))
    // An elided array-literal element: the hole marker an array element slot holds.
    | LHole -> Some 7L
    | _ -> None

let private getNameSymbol (value: string) =
    // Keep the diagnostics hash table warm even when this name is used by a
    // non-IC property path.
    let struct(sym, _, hash) = Js.Runtime.NameSymbols.internNameInfo value
    symbolNameByIndex.[sym] <- value
    Js.Runtime.StructuredClone.registerPropertyNameWithHash hash value
    sym

let private getPropertyNameOffset (value: string) =
    let struct(_, bits, hash) = Js.Runtime.NameSymbols.internNameInfo value
    Js.Runtime.StructuredClone.registerPropertyNameWithHash hash value
    int64 bits

let private getInternedStringBits (value: string) =
    getPropertyNameOffset value

let private emitTypeErrorDiagFromICSlot (buf: B4Asm) (reason: int64) =
    buf.Load(Reg.R1, Reg.R9, Js.Runtime.Context.ICDataPropHashOffset)
    buf.MovImm(Reg.R2, int64 (Js.IR.LowCodeGen.typeErrorDiagPropHashAddr))
    buf.Store(Reg.R2, 0, Reg.R1)
    buf.MovImm(Reg.R2, int64 (Js.IR.LowCodeGen.typeErrorDiagReasonAddr))
    buf.MovImm(Reg.R1, int64 ((uint64 reason)))
    buf.Store(Reg.R2, 0, Reg.R1)
    buf.MovImm(Reg.R2, int64 (Js.IR.LowCodeGen.typeErrorDiagAuxAddr))
    buf.Store(Reg.R2, 0, Reg.R7)
    buf.MovImm(Reg.R2, int64 (Js.IR.LowCodeGen.typeErrorDiagCallSiteAddr))
    buf.Zero(Reg.R1)
    buf.Store(Reg.R2, 0, Reg.R1)

/// Global binding ICs are keyed by name within the active world. Ordinary
/// property ICs are allocated per emitted site below;
/// sharing one slot for all `obj.x` sites makes unrelated receiver shapes evict
/// each other.
let private globalICSlotByName =
    System.Collections.Generic.Dictionary<string, int64>(StringComparer.Ordinal)

let private allNamedICSlots = ResizeArray<int64>()

let private writeNamedICMetadata (name: string) (addr: int64) =
#if RJS_COMPILER_WORKER
    Js.CompilerWorker.RjsSession.setNamedIcMeta addr name
#else
    let struct(_, nameStr, propHash) = Js.Runtime.NameSymbols.internNameInfo name
    Js.Runtime.StructuredClone.registerPropertyNameWithHash propHash name
    Marshal.WriteInt32(nativeint addr + nativeint Js.Runtime.Context.ICDataNameStrOffset, int32 nameStr)
    Marshal.WriteInt32(nativeint addr + nativeint Js.Runtime.Context.ICDataNameMagicOffset, 0x344E4943)
    Marshal.WriteInt64(nativeint addr + nativeint Js.Runtime.Context.ICDataPropHashOffset, propHash)
#endif

let private allocEmptyICSlot () : int64 =
    let addr = int64 (Js.Compile.IcSlots.allocICSlot())
#if !RJS_COMPILER_WORKER
    Marshal.WriteInt32(nativeint addr + 0n, 0)
    Marshal.WriteInt32(nativeint addr + 4n, 0)
#endif
    allNamedICSlots.Add addr
    addr

let private allocNamedICSlot (name: string) : int64 =
    let addr = allocEmptyICSlot()
    writeNamedICMetadata name addr
    addr

/// Get or allocate the shared global-binding IC slot. Pre-loads metadata in
/// the arena tail; the 72-byte PolyICData payload stays available for cache
/// entries and can be invalidated without losing the stable property identity.
let private getOrAllocGlobalICSlot (name: string) : int64 =
    match globalICSlotByName.TryGetValue name with
    | true, addr -> addr
    | _ ->
        let addr = allocEmptyICSlot()
        writeNamedICMetadata name addr
        globalICSlotByName.[name] <- addr
        addr

/// Allocate one named property IC slot for this emitted read/write/method site.
let private allocNamedReadICSlot (name: string) : int64 =
    allocNamedICSlot name

let private allocNamedWriteICSlot (name: string) : int64 =
    allocNamedICSlot name

let private allocDynamicReadICSlot () : int64 =
    allocEmptyICSlot()

let private allocDynamicWriteICSlot () : int64 =
    allocEmptyICSlot()

let private allocCallICSlot () : int64 =
    allocEmptyICSlot()

/// Invalidate all monomorphic IC slots — called when the world is reset
/// (JS_RUNTEST_RESET_WORLD, navigation) since shape IDs get re-used and a
/// cached shape ID from the previous world can spuriously match a different
/// shape in the new one.  Poisons each slot's ShapeId field with the
/// 0xDEADBEEF sentinel and clears ProtoValidity while preserving the arena-tail
/// metadata used to recover the property key on slow path.
let invalidateAllICSlots () =
    // The arena-tail name string belongs to its world. Sharing a slot with code
    // compiled in another world would overwrite that identity even after its
    // shape payload was invalidated. Existing code keeps its original slots.
    runtimeGlobalLexicals.Clear()
    bumpGlobalLexicalEpoch ()
    globalICSlotByName.Clear()
    Js.Compile.IcSlots.invalidateAllICSlots ()

let resetProcessLocalCachesForTesting () =
    // FuncTable.reset has already cleared all code addresses and tier cells.
    invalidateAllICSlots ()
    lock compileLock (fun () ->
        pendingLazyFunctions.Clear()
        builtinAddrCache.Clear()
        binaryWordAddrCache.Clear()
        unaryWordAddrCache.Clear()
        nullaryWordAddrCache.Clear()
        multiArgWordAddrCache.Clear()
        binaryCachedWordAddrCache.Clear()
        unaryCachedWordAddrCache.Clear()
        typeofCompareWordAddrCache.Clear()
        stackCacheWordAddrCache.Clear()
        rootDispTableCache.Clear()
        symbolNameByIndex.Clear()
        allNamedICSlots.Clear()
        wordPushGlobalThisAddr <- 0L
        wordLoadEnvSlotAddr <- 0L
        wordDropAddr <- 0L
        wordDropPushUndefinedAddr <- 0L
        wordBuiltinCall1RaxAddr <- 0L
        wordBuiltinCall3RdiRsiRdxAddr <- 0L
        wordUnsupportedAddr <- 0L
        wordHeapIsFalsyAddr <- 0L
        wordSemanticReadAddr <- 0L
        wordSemanticWriteAddr <- 0L
        wordSemanticWriteICAddr <- 0L
        wordSemanticNamedReadICAddr <- 0L
        wordSemanticNamedWriteICAddr <- 0L
        wordSemanticWriteStrictAddr <- 0L
        wordSemanticWriteICStrictAddr <- 0L
        wordSemanticNamedWriteICStrictAddr <- 0L
        wordMethodNamedReadICAddr <- 0L
        wordMethodValueReadAddr <- 0L
        wordGlobalBindingReadICAddr <- 0L
        wordGlobalBindingTypeofReadICAddr <- 0L
        wordGlobalVarDeclareAddr <- 0L
        wordSemanticGlobalNamedWriteICAddr <- 0L
        Array.Clear(wordGlobalDeclarationAddrs, 0, wordGlobalDeclarationAddrs.Length)
        wordGlobalLexicalInitAddr <- 0L
        wordGlobalBindingDeleteAddr <- 0L
        wordSemanticCallAddr <- 0L
        wordCallFromStackAddr <- 0L
        wordCallNoThisFromStackAddr <- 0L
        wordConstructNoThisFromStackAddr <- 0L
        wordSemanticObjectAddr <- 0L
        wordSemanticArrayAddr <- 0L
        wordArrayFromStackAddr <- 0L
        wordObjectLiteralStaticAddr <- 0L
        wordSemanticObjectSetAddr <- 0L
        wordSemanticArrayPushAddr <- 0L
        wordFunctionObjectAddr <- 0L
        wordSemanticThrowAddr <- 0L
        wordForInKeysAddr <- 0L
        wordPropertyDeleteKeyAddr <- 0L
        wordDeleteByValueKeyAddr <- 0L
        wordAddAddr <- 0L
        wordTypeofAddr <- 0L
        wordPushNumberAddr <- 0L
        wordForceMinorGcAddr <- 0L
        wordCollectForInlineAllocationAddr <- 0L
        wordCollectForProgramAllocationAddr <- 0L
        wordRestoreSuspendFrameAddr <- 0L
        wordObjectGetOwnPropertyDescriptorAddr <- 0L)

let private getBuiltinAddr (name: string) =
    match builtinAddrCache.TryGetValue name with
    | true, addr -> addr
    | _ ->
        let addr = Js.Runtime.BuiltinRegistry.getAddress name
        builtinAddrCache.[name] <- addr
        addr

/// Call a JIT builtin (JIT-internal convention, JitConvention): its stack
/// arguments `args` are pushed in ONE batch so that args.[i] is the callee's
/// [FP + 16 + 8i] (`Frame.internalArgSlot i`), the result comes back in
/// `JitConvention.result` (R0). Builtins clobber R13 (the eval-stack pointer),
/// so it is saved in the same batch, above the arguments, and reloaded. SP is
/// call-aligned from the tracked depth (x64; always aligned on AArch64).
/// The code that emits the call must be framed (body, entry stub or framed word).
let private emitCallWithStackArgs (buf: B4Asm) (args: Reg list) (emitCall: unit -> unit) =
    if buf.Mode = LeafWord then failwith "B4: a call from a frameless (leaf) word"
    let pushed = evalSp :: List.rev args
    let pad = buf.CallPadFor pushed.Length
    buf.AdjustSp(-pad)
    buf.Push pushed
    emitCall ()
    buf.Load(evalSp, Reg.SP, 8 * args.Length)
    buf.AdjustSp(Abi.pushSize pushed.Length + pad)

let private emitRawCall (buf: B4Asm) (name: string) =
    if buf.Mode = LeafWord then failwith "B4: a call from a frameless (leaf) word"
    buf.CallAbs(getBuiltinAddr name)

let private emitRawCallNativeAddr (buf: B4Asm) (addr: int64) =
    if buf.Mode = LeafWord then failwith "B4: a call from a frameless (leaf) word"
    buf.CallAbs addr

let private emitRawCallReg (buf: B4Asm) (addrReg: Reg) =
    if buf.Mode = LeafWord then failwith "B4: a call from a frameless (leaf) word"
    buf.CallReg addrReg

/// Call builtin `builtinName` with the first `argCount` of R7, R6, R2, R1 as its
/// stack arguments, under a value-stack root frame. Result zero-extended in R0.
let private emitRootedRawBuiltinCall (buf: B4Asm) consumedBytes argCount builtinName =
    if argCount > 4 then
        failwithf "emitRootedRawBuiltinCall supports at most 4 register args, got %d for %s" argCount builtinName
    emitPushValueStackRootFrame buf consumedBytes
    let args = [ Reg.R7; Reg.R6; Reg.R2; Reg.R1 ] |> List.truncate argCount
    emitCallWithStackArgs buf args (fun () -> emitRawCall buf builtinName)
    buf.Mov32(Reg.R0, Reg.R0)
    emitPopRootDescriptor buf

/// Does a call of this runtime builtin have to run under a root frame?
///
/// A builtin can collect unless the registry says otherwise (BuiltinCallEffect:
/// NoSafepoint is what a builtin defined in the no-GC mode gets, and QuoteLang
/// rejects allocation in that mode). When it collects, everything this frame owns
/// - eval stack, env, rooted locals - moves, so the call must publish them.
/// The builtin words used to root only a hand-kept list of names
/// (the arithmetic slow paths and the push words); `a ** b`, `x >>> 0`, `a < b`
/// with a valueOf, and every `EBuiltinCall` ran unrooted.
///
/// The two names below are the hot operator helpers, kept raw: they compare or
/// test their operands and return an immediate - no allocation, no call-out.
let private builtinCallNeedsRootFrame (name: string) =
    match name with
    | "js_not"
    | "strictEqual" -> false
    | _ ->
        match Js.Runtime.BuiltinRegistry.tryGet name with
        | Some b -> b.Mode <> Some Js.QuoteLang.Compile.LowLevelNoGc
        | None -> true

let private emitInvokeAccessorGetterIfNeeded (buf: B4Asm) consumedBytes =
    let jneNotAccessorPatch = buf.Branch(C.cmpI Ne Reg.R0 0x7)
    buf.Mov(Reg.R7, Reg.R0)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitPushValueStackRootFrame buf consumedBytes
    emitCallWithStackArgs buf [ Reg.R7 ] (fun () -> emitRawCall buf "invoke_accessor_getter")
    buf.Mov32(Reg.R0, Reg.R0)
    emitPopRootDescriptor buf
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    buf.PatchHere(jneNotAccessorPatch)

let private compileBuiltinCall1RaxWord (jit: JitCompiler) =
    let buf = B4Asm.Word(true)
    // Target address arrives in R10 (kept in R15, which survives the call).
    buf.Push [Reg.R15]
    buf.Mov(Reg.R15, Reg.R10)
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitPushValueStackRootFrame buf 0
    buf.Sub(evalSp, 8)
    buf.Load(Reg.R0, evalSp, 0)
    emitCallWithStackArgs buf [ Reg.R0 ] (fun () -> emitRawCallReg buf Reg.R15)
    buf.Mov32(Reg.R0, Reg.R0)
    emitPopRootDescriptor buf
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    buf.Pop [Reg.R15]
    buf.Return()
    writePerfMappedBuffer jit "b4_compileBuiltinCall1RaxWord" buf

let private compileBuiltinCall3RdiRsiRdxWord (jit: JitCompiler) =
    let buf = B4Asm.Word(true)
    // Target address arrives in R10 (kept in R15, which survives the call).
    buf.Push [Reg.R15]
    buf.Mov(Reg.R15, Reg.R10)
    buf.Store(evalSp, 0, Reg.R7)
    buf.Store(evalSp, 8, Reg.R6)
    buf.Store(evalSp, 16, Reg.R2)
    buf.Add(evalSp, 24)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitPushValueStackRootFrame buf 0
    buf.Sub(evalSp, 24)
    buf.Load(Reg.R7, evalSp, 0)
    buf.Load(Reg.R6, evalSp, 8)
    buf.Load(Reg.R2, evalSp, 16)
    emitCallWithStackArgs buf [ Reg.R7; Reg.R6; Reg.R2 ] (fun () -> emitRawCallReg buf Reg.R15)
    buf.Mov32(Reg.R0, Reg.R0)
    emitPopRootDescriptor buf
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    buf.Pop [Reg.R15]
    buf.Return()
    writePerfMappedBuffer jit "b4_compileBuiltinCall3RdiRsiRdxWord" buf

let private getBuiltinCall1RaxWord jit =
    if wordBuiltinCall1RaxAddr = 0L then wordBuiltinCall1RaxAddr <- compileBuiltinCall1RaxWord jit
    wordBuiltinCall1RaxAddr

let private getBuiltinCall3RdiRsiRdxWord jit =
    if wordBuiltinCall3RdiRsiRdxAddr = 0L then wordBuiltinCall3RdiRsiRdxAddr <- compileBuiltinCall3RdiRsiRdxWord jit
    wordBuiltinCall3RdiRsiRdxAddr

/// Run a minor collection from inside a threaded word. Everything the frame owns -
/// the eval stack up to R13 + `consumedBytes`, env and the rooted locals - is
/// traced in place through the value-stack descriptor.
/// Clobbers the scratch registers (RAX, RCX, RDX, RSI, RDI, R8-R11); R12 is
/// reloaded from the context by the caller. Entered with RSP = 8 mod 16.
let private emitCollectFromWord (buf: B4Asm) (consumedBytes: int) =
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitPushValueStackRootFrame buf consumedBytes
    let gcTrampoline = Js.IR.LowCodeGen.getGcTrampoline()
    if gcTrampoline <> 0L then
        // Use the same native GC entry as CPS/optimizing: an ordinary native
        // function (args: the JS frame pointer, the root-descriptor chain).
        // It preserves the native callee-saved registers (R3, R12-R15, FP).
        buf.JsFp(Abi.arg 0)
        buf.Load(Abi.arg 1, heapBase, gcRootSpillBaseDisp)
        let pad = buf.CallPadFor 0
        buf.AdjustSp(-pad)
        buf.CallAbs gcTrampoline
        buf.AdjustSp(pad)
    else
        buf.Zero(Reg.R7)
        buf.Zero(Reg.R6)
        emitCallWithStackArgs buf [ Reg.R7; Reg.R6 ] (fun () -> emitRawCall buf "gc_collect_minor")
    emitPopRootDescriptor buf

/// Slow path of a word's inline bump allocation: the nursery has no room for it.
/// Collects (see emitCollectFromWord) and comes back with R12 = the new allocation
/// pointer; the word then allocates without a second check, which is the policy of
/// every allocation slow path in the engine (LowCodeGen structuredGcCheckForAllocation).
/// `preserve` are raw (non-heap) registers the word still needs - counts, sizes,
/// eval-stack addresses; heap values must be on the eval stack, where they are roots.
///
/// The words used to have no slow path: a call word that could not fit its
/// argument array passed `undefined` instead (the callee ran with no arguments),
/// and the array-literal word produced `undefined` for the array.
let private emitWordAllocationSlowPath (buf: B4Asm) (preserve: Reg list) =
    buf.Push preserve
    emitCollectFromWord buf 0
    buf.Pop preserve
    buf.Load(allocPtr, heapBase, allocPtrDisp)

/// Limit check of a word's fixed-size inline bump allocation: falls through with
/// room for `size` bytes at R12, collecting first if the nursery has none
/// (emitWordAllocationSlowPath). Must run before the word loads anything from the
/// heap into a register. Clobbers RAX, RCX and, on the slow path, every scratch
/// register that is not in `preserve`.
let private emitWordAllocationLimitCheck (buf: B4Asm) (size: int) (preserve: Reg list) =
    buf.Mov(Reg.R0, allocPtr)
    buf.Add(Reg.R0, size)
    buf.Load(Reg.R1, heapBase, allocEndDisp)
    let roomPatch = buf.Branch(C.cmpR Le Reg.R0 Reg.R1)
    emitWordAllocationSlowPath buf preserve
    buf.PatchHere(roomPatch)

/// The collection behind an INLINE bump allocation in a function body (env object,
/// per-iteration env copy, rest array): `call` this word when the allocation does
/// not fit, then allocate at R12. The function's prologue has run as far as
/// emitInitializeRootMetadata, so env, the rooted locals and `this` are roots; but
/// at function entry the parameters are still only in the caller-pushed argument
/// area, which no root table covers. An argument-area root frame (kind -2:
/// `[prev][-2][frame pointer][argument count]`, the collector updates `this` and
/// the slots from [rbp+32] in place) is pushed around the collection, so the
/// prologue reads current values afterwards. Clobbers the scratch registers.
///
/// `jsFrame` = false is the word for the top-level program frame, which was entered
/// from managed code: it has no argument area (and no arguments), so only the
/// frame's own roots are published.
let private compileCollectForInlineAllocationWord (jit: JitCompiler) (jsFrame: bool) =
    let buf = B4Asm.Word(true)
    if jsFrame then
        emitPushJsArgsRootFrame buf
    emitCollectFromWord buf 0
    if jsFrame then
        emitPopRootDescriptor buf
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    buf.Return()
    writePerfMappedBuffer jit (if jsFrame then "b4_compileCollectForInlineAllocationWord" else "b4_compileCollectForProgramAllocationWord") buf

/// The second check of an inline allocation whose size is not bounded (an array
/// literal, an argument list, a rest array): after the collection of the slow path,
/// `sizeReg + extraBytes` bytes at R12 must end inside the semispace - its real
/// end, not the allocation limit, which may be the stress limit. If they do not,
/// the heap is exhausted (gc_heap_exhausted does not return). Clobbers RAX, RCX, RDX.
let private emitAllocationHardLimitCheck (buf: B4Asm) (sizeReg: Reg) (extraBytes: int) =
    buf.Mov(Reg.R0, allocPtr)
    buf.AddR(Reg.R0, sizeReg)
    if extraBytes <> 0 then buf.Add(Reg.R0, extraBytes)
    buf.Load(Reg.R1, heapBase, youngFromBaseDisp)
    buf.Load(Reg.R2, heapBase, youngSizeDisp)
    buf.AddR(Reg.R1, Reg.R2)                    // rcx = end of the semispace
    let fitsPatch = buf.Branch(C.cmpR Le Reg.R0 Reg.R1)
    buf.MovImm(Reg.R0, 2L)
    emitCallWithStackArgs buf [ Reg.R0; Reg.R0 ] (fun () -> emitRawCall buf "gc_heap_exhausted")
    buf.PatchHere(fitsPatch)

let private compileForceMinorGcWord (jit: JitCompiler) =
    let buf = B4Asm.Word(true)
    emitCollectFromWord buf 0
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    buf.MovImm(Reg.R0, int64 ((uint64 Js.Value.Tagged.jsUndefined)))
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()
    writePerfMappedBuffer jit "b4_compileForceMinorGcWord" buf

/// Byte offset of slot `slot` of an activation (a small JS array) from its absolute address.
let private coroSlotDisp (slot: int64) =
    int32 (Js.QuoteLang.TypedPtr.Offsets.ArrayData + slot * 4L)

/// b4_restore_frame (docs/SUSPENSION-DESIGN.md): the inverse of `coro_save_frame`.
/// In: RAX = the saved frame array `[evalCount, eval..., env, localRoot...]`
/// (compressed ref), R13 = the value-stack base of a frame whose prologue has run.
/// Out: the eval slots are back on the value stack with R13 past them, env and every
/// rooted local hold the saved values. Nothing here allocates.
/// Invariant I5 is checked unconditionally: the array must be a small array of
/// exactly evalCount + 2 + rootCount elements for this frame's root table, else ud2.
let private compileRestoreSuspendFrameWord (jit: JitCompiler) =
    let buf = B4Asm.Word(false)
    let dataDisp = int Js.QuoteLang.TypedPtr.Offsets.ArrayData
    let firstSlotDisp = int (Js.QuoteLang.TypedPtr.Offsets.ArrayData + 4L)
    buf.AddR(Reg.R0, heapBase)
    buf.Load32(Reg.R1, Reg.R0, dataDisp)        // frame[0] = smi evalCount
    buf.Shr(Reg.R1, 3)
    buf.Load(Reg.R10, Reg.FP, localRootCountDisp)
    buf.Load32(Reg.R2, Reg.R0, 0)              // header: length in bits 16-31
    buf.Shr(Reg.R2, 16)
    buf.Mov(Reg.R9, Reg.R1)
    buf.AddR(Reg.R9, Reg.R10)
    buf.Add(Reg.R9, 2)
    buf.TrapUnless(C.cmpR Eq Reg.R2 Reg.R9)

    buf.Load(Reg.R11, Reg.FP, valueStackBaseDisp)
    buf.Zero(Reg.R9)
    let evalLoopPos = buf.Position
    let evalDonePatch = buf.Branch(C.cmpR Le Reg.R1 Reg.R9)
    buf.LoadX(W32, false, Reg.R2, Reg.R0, Reg.R9, 4, firstSlotDisp)
    buf.StoreX(W64, Reg.R11, Reg.R9, 8, 0, Reg.R2)
    buf.Add(Reg.R9, 1)
    buf.JumpTo(evalLoopPos)
    buf.PatchHere(evalDonePatch)
    buf.Mov(evalSp, Reg.R1)
    buf.Shl(evalSp, 3)
    buf.AddR(evalSp, Reg.R11)

    buf.LoadX(W32, false, Reg.R2, Reg.R0, Reg.R1, 4, firstSlotDisp)   // env
    buf.Store(Reg.FP, envFrameDisp, Reg.R2)

    buf.Load(Reg.R6, Reg.FP, localRootTableDisp)
    buf.Zero(Reg.R9)
    let localLoopPos = buf.Position
    let localDonePatch = buf.Branch(C.cmpR Le Reg.R10 Reg.R9)
    buf.Mov(Reg.R7, Reg.R1)
    buf.Add(Reg.R7, 1)
    buf.AddR(Reg.R7, Reg.R9)
    buf.LoadX(W32, false, Reg.R2, Reg.R0, Reg.R7, 4, firstSlotDisp)
    buf.LoadX(W32, true, Reg.R8, Reg.R6, Reg.R9, 4, 0)
    buf.StoreX(W64, Reg.FP, Reg.R8, 1, 0, Reg.R2)
    buf.Add(Reg.R9, 1)
    buf.JumpTo(localLoopPos)
    buf.PatchHere(localDonePatch)
    buf.Return()
    writePerfMappedBuffer jit "b4_compileRestoreSuspendFrameWord" buf

let private emitBuiltinCall1Rax (emitter: ThreadedEmitter) (addr: int64) =
    emitFlushStackCache emitter
    emitter.Buffer.MovImm(Reg.R10, int64 (uint64 addr))
    emitThreadedCallNoLiveCache emitter (getBuiltinCall1RaxWord emitter.Jit)

let private emitBuiltinCall3RdiRsiRdx (emitter: ThreadedEmitter) (addr: int64) =
    emitFlushStackCache emitter
    emitter.Buffer.MovImm(Reg.R10, int64 (uint64 addr))
    emitThreadedCallNoLiveCache emitter (getBuiltinCall3RdiRsiRdxWord emitter.Jit)

let private stableNameId (name: string) =
    let mutable h = 2166136261u
    for ch in name do
        h <- h ^^^ uint32 (int ch &&& 0xFFFF)
        h <- h * 16777619u
    int32 h

let private unaryOpcode = function
    | Js.Lang.Ast.Neg -> 0 | Js.Lang.Ast.Pos -> 1 | Js.Lang.Ast.Not -> 2 | Js.Lang.Ast.TypeOf -> 3
    | Js.Lang.Ast.BitNot -> 4 | Js.Lang.Ast.Void -> 5 | Js.Lang.Ast.Delete -> 6
    | Js.Lang.Ast.PreInc -> 7 | Js.Lang.Ast.PreDec -> 8 | Js.Lang.Ast.PostInc -> 9 | Js.Lang.Ast.PostDec -> 10
    | Js.Lang.Ast.ToNumeric -> 11

let private binaryOpcode = function
    | Js.Lang.Ast.Add -> 0 | Js.Lang.Ast.Sub -> 1 | Js.Lang.Ast.Mul -> 2 | Js.Lang.Ast.Div -> 3
    | Js.Lang.Ast.Mod -> 4 | Js.Lang.Ast.Exp -> 5 | Js.Lang.Ast.Lt -> 6 | Js.Lang.Ast.Gt -> 7
    | Js.Lang.Ast.Le -> 8 | Js.Lang.Ast.Ge -> 9 | Js.Lang.Ast.Eq -> 10 | Js.Lang.Ast.Ne -> 11
    | Js.Lang.Ast.StrictEq -> 12 | Js.Lang.Ast.StrictNe -> 13 | Js.Lang.Ast.And -> 14 | Js.Lang.Ast.Or -> 15
    | Js.Lang.Ast.NullCoalesce -> 16 | Js.Lang.Ast.BitAnd -> 17 | Js.Lang.Ast.BitOr -> 18 | Js.Lang.Ast.BitXor -> 19
    | Js.Lang.Ast.Shl -> 20 | Js.Lang.Ast.Shr -> 21 | Js.Lang.Ast.UShr -> 22 | Js.Lang.Ast.In -> 23
    | Js.Lang.Ast.InstanceOf -> 24
// The argument area is native stack storage. Also, a callee can materialize all
// its arguments in a small-layout rest array (0xffff is the large-layout sentinel).
let internal maxCallArgumentCount = int Js.QuoteLang.TypedPtr.Offsets.LargeArrayLengthSentinel - 1

// Snapshot-relocatable private adapter entry, not a JS intrinsic identifier.
let internal rootedStackCallEntry = "b4:call-rooted-stack"

let private propertyKeyOperand = function
    | Named name -> getNameSymbol name
    | Private id -> int32 id
    | Computed _ -> 0x40000000

let private propertyKeyBits = function
    | Named name -> getPropertyNameOffset name
    | Private id -> int64 (Js.Value.Tagged.mkSmi (int32 id))
    | Computed _ -> int64 (Js.Value.Tagged.mkSmi 0x40000000)

/// Call a native function whose current address lives in the import slot of `key`
/// (Js.Asm.Memory.ImportSlots: a fixed address, the same in every process, filled
/// with this process's target). Arguments are already in `Abi.arg i`; the result is
/// in `Abi.ret ()`. SP is aligned from the tracked depth.
let private emitNativeImportCall (buf: B4Asm) (key: string) (target: int64) =
    if buf.Mode = LeafWord then failwith "B4: a call from a frameless (leaf) word"
    let slot = Js.Asm.Memory.ImportSlots.bind key target
    buf.MovImm(Reg.R11, slot)
    buf.Load(Reg.R11, Reg.R11, 0)
    let pad = buf.CallPadFor 0
    buf.AdjustSp(-pad)
    buf.CallReg(Reg.R11)
    buf.AdjustSp(pad)

/// The caller has published every live JS value. The callback is an ordinary
/// native function (it preserves FP/R3/R12-R15); synchronize its allocator
/// frontier both ways. Result (the compiled entry or 0) in R0.
let private emitTierCompileCall (buf: B4Asm) site =
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    buf.MovImm(Abi.arg 0, int64 site)
    emitNativeImportCall buf tierCompileImportKey (tierCompileCallbackPtr ())
    buf.Mov(Reg.R0, Abi.ret ())
    buf.Load(allocPtr, heapBase, allocPtrDisp)

/// Entered inline at the start of a baseline function body when tiering is active.
/// Counts calls before the prologue so a transfer keeps the original JS call frame,
/// and falls straight through to `emitFramePrologue` without a separate stub allocation.
let private emitInlineTierEntryProbe (buf: B4Asm) (site: int) =
    buf.MovImm(Reg.R11, tierCellAddress site)
    buf.Load(Reg.R0, Reg.R11, 0)
    let disabled = buf.Branch(C.cmpI Le Reg.R0 0)
    buf.Sub(Reg.R0, 1)
    buf.Store(Reg.R11, 0, Reg.R0)
    let cold = buf.Branch(C.notZero Reg.R0)
    buf.EnterFrame()
    emitPushJsArgsRootFrame buf
    emitTierCompileCall buf site
    emitPopRootDescriptor buf
    buf.LeaveFrame()
    let unsupported = buf.Branch(C.isZero Reg.R0)
    buf.JumpReg(Reg.R0)
    buf.PatchAllHere([disabled; cold; unsupported])

let private compileActivationStub (jit: JitCompiler) (ftIdx: int) (actualAddr: int64) =
    let buf = B4Asm.Word(false)
    let ftSlotAddr = int64 (Js.Runtime.FuncTable.baseAddress()) + int64 (ftIdx * 8)
    let activationCounterAddr = int64 (Js.Runtime.FuncTable.activationCountAddress())
    buf.MovImm(Reg.R11, ftSlotAddr)
    buf.MovAddr(Reg.R0, actualAddr)
    buf.Store(Reg.R11, 0, Reg.R0)
    buf.MovImm(Reg.R11, activationCounterAddr)
    buf.Load(Reg.R0, Reg.R11, 0)
    buf.Add(Reg.R0, 1)
    buf.Store(Reg.R11, 0, Reg.R0)
    buf.JumpAbs actualAddr
    writePerfMappedBuffer jit (sprintf "b4_activation_stub_ft%d" ftIdx) buf

let private forceMinorGcInLazyCallbackForTesting () =
#if !RJS_COMPILER_WORKER
    if System.Environment.GetEnvironmentVariable("JS_BASELINE_V4_LAZY_FORCE_GC_IN_CALLBACK") = "1" then
        let gcAddr = Js.IR.LowCodeGen.getGcTrampoline()
        if gcAddr <> 0L then
            // The native lazy entry has published its incoming JS argument area
            // above the caller chain. Both remain live during this managed call.
            let del = Marshal.GetDelegateForFunctionPointer<BaselineV4GcTrampolineFunc>(nativeint gcAddr)
            del.Invoke(0L, 0L) |> ignore
            Js.Runtime.Heap.get().SyncWithNativeYoungState(
                Js.Runtime.Context.readCtx (int Js.Runtime.Context.ContextOffsets.YoungFromBase),
                Js.Runtime.Context.readCtx (int Js.Runtime.Context.ContextOffsets.AllocPtr))
#else
    ()
#endif

/// R0 := normalize_heap_value(R0), from inside a framed word: the value is
/// published on the eval stack (a root) for the duration of the call.
/// Preserves R2 and R10 (and the callee-saved R3, R12-R15).
let private emitNormalizeRaxForThreadedWord (buf: B4Asm) =
    buf.Push [Reg.R10; Reg.R2]
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitPushValueStackRootFrame buf 0
    buf.Sub(evalSp, 8)
    buf.Load(Reg.R0, evalSp, 0)
    emitCallWithStackArgs buf [ Reg.R0 ] (fun () -> emitRawCall buf "normalize_heap_value")
    buf.Mov32(Reg.R0, Reg.R0)
    emitPopRootDescriptor buf
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    buf.Pop [Reg.R10; Reg.R2]

let private compilePushGlobalThisWord (jit: JitCompiler) =
    let buf = B4Asm.Word(true)
    buf.Load32(Reg.R0, heapBase, globalThisDisp)
    emitNormalizeRaxForThreadedWord buf
    buf.Store(heapBase, globalThisDisp, Reg.R0)
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()
    writePerfMappedBuffer jit "b4_compilePushGlobalThisWord" buf

let private emitStackCachePushPrefix (buf: B4Asm) depth =
    match depth with
    | d when d >= 2 ->
        buf.Store(evalSp, -16, Reg.R2)
        buf.Mov(Reg.R2, Reg.R0)
    | 1 ->
        buf.Mov(Reg.R2, Reg.R0)
    | _ -> ()
    buf.Add(evalSp, 8)

let private compilePushGlobalThisCachedWord (jit: JitCompiler) depth =
    let buf = B4Asm.Word(true)
    emitStackCachePushPrefix buf depth
    buf.Load32(Reg.R0, heapBase, globalThisDisp)
    emitNormalizeRaxForThreadedWord buf
    buf.Store(heapBase, globalThisDisp, Reg.R0)
    buf.Return()
    writePerfMappedBuffer jit "b4_compilePushGlobalThisCachedWord" buf

let private compileLoadEnvSlotWord (jit: JitCompiler) =
    // Inputs: R10 = depth (uint32), R9 = slot (uint32). Entry RSP is 8 mod 16.
    // Two pushes (RBX, R15) preserve 8 mod 16 before emitNormalizeRaxForThreadedWord(..., true).
    let buf = B4Asm.Word(true)
    buf.Push [Reg.R3; Reg.R15]
    buf.Mov(Reg.R3, Reg.R10)
    buf.Mov(Reg.R15, Reg.R9)

    buf.Load32(Reg.R0, Reg.FP, envFrameDisp)
    emitNormalizeRaxForThreadedWord buf
    buf.Store32(Reg.FP, envFrameDisp, Reg.R0)
    buf.Mov(Reg.R2, Reg.R0)

    let loopPos = buf.Position
    let donePatch = buf.Branch(C.cmpI Le Reg.R3 0)
    buf.AddR(Reg.R2, heapBase)
    buf.Load32(Reg.R0, Reg.R2, 4)
    emitNormalizeRaxForThreadedWord buf
    buf.Mov(Reg.R2, Reg.R0)
    buf.Sub(Reg.R3, 1)
    buf.JumpTo(loopPos)
    buf.PatchHere(donePatch)

    buf.AddR(Reg.R2, heapBase)
    buf.LoadX(W32, false, Reg.R0, Reg.R2, Reg.R15, 4, 8)
    emitNormalizeRaxForThreadedWord buf
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Pop [Reg.R3; Reg.R15]
    buf.Return()
    writePerfMappedBuffer jit "b4_compileLoadEnvSlotWord" buf

let private compileFunctionObjectWord (jit: JitCompiler) =
    // Inputs: R10 = funcIdxSmiBits, R9 = nameBits. Entry RSP is 8 mod 16.
    let buf = B4Asm.Word(true)
    let slotCount = 4
    let objectSize = 24
    let headerBits = packedHeapHeader (int Js.Value.Tagged.HeapTag.Function) heapMagicStandard slotCount
    emitWordAllocationLimitCheck buf objectSize [Reg.R10; Reg.R9]
    buf.Mov(Reg.R15, Reg.R10)
    buf.Mov(Reg.R2, Reg.R9)

    buf.Load32(Reg.R0, Reg.FP, envFrameDisp)
    emitNormalizeRaxForThreadedWord buf
    buf.Store32(Reg.FP, envFrameDisp, Reg.R0)
    buf.Mov(Reg.R11, Reg.R0)

    buf.Mov(Reg.R0, allocPtr)
    buf.SubR(Reg.R0, heapBase)
    buf.MovImm(Reg.R1, int64 ((uint64 headerBits)))
    buf.Store32(allocPtr, 0, Reg.R1)  // gc-store: fresh
    buf.Store32(allocPtr, 4, Reg.R15)  // gc-store: fresh
    buf.MovImm(Reg.R1, int64 ((uint64 Js.Value.Tagged.jsUndefined)))
    buf.Store32(allocPtr, 8, Reg.R1)  // gc-store: fresh
    buf.Store32(allocPtr, 12, Reg.R2)  // gc-store: fresh
    buf.Store32(allocPtr, 16, Reg.R11)  // gc-store: fresh
    buf.Add(allocPtr, objectSize)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()
    writePerfMappedBuffer jit "b4_compileFunctionObjectWord" buf

let private compileDropWord (jit: JitCompiler) =
    let buf = B4Asm.Word(false)
    buf.Sub(evalSp, 8)
    buf.Load(Reg.R11, Reg.FP, valueStackBaseDisp)
    let inRangePatch = buf.Branch(C.cmpR Le Reg.R11 evalSp)
    buf.Mov(evalSp, Reg.R11)
    buf.PatchHere(inRangePatch)
    buf.Return()
    writePerfMappedBuffer jit "b4_compileDropWord" buf

let private compileDropPushUndefinedWord (jit: JitCompiler) =
    let buf = B4Asm.Word(false)
    buf.Sub(evalSp, 8)
    buf.Load(Reg.R11, Reg.FP, valueStackBaseDisp)
    let inRangePatch = buf.Branch(C.cmpR Le Reg.R11 evalSp)
    buf.Mov(evalSp, Reg.R11)
    buf.PatchHere(inRangePatch)
    buf.MovImm(Reg.R0, int64 ((uint64 Js.Value.Tagged.jsUndefined)))
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()
    writePerfMappedBuffer jit "b4_compileDropPushUndefinedWord" buf

let private compileUnsupportedWord (jit: JitCompiler) =
    let buf = B4Asm.Word(false)
    // Temporary runtime word while coverage is brought up: preserve stream
    // progress and make unsupported nodes visible through counters/tracing.
    buf.MovImm(Reg.R0, int64 ((uint64 Js.Value.Tagged.jsUndefined)))
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()
    writePerfMappedBuffer jit "b4_compileUnsupportedWord" buf

/// Out-of-line slow check for heap truthiness (`RAX` holds non-zero heap offset, preserved).
/// Preserves `RAX`, `RDX`, `R13`, `R12`, `RBP`, `R14`; returns `ECX = 1` if falsy, `0` if truthy.
let private compileHeapIsFalsyWord (jit: JitCompiler) =
    let buf = B4Asm.Word(true)
    buf.Mov(Reg.R11, Reg.R0)
    buf.Mov32(Reg.R11, Reg.R11)
    buf.AddR(Reg.R11, heapBase)
    buf.Load32(Reg.R1, Reg.R11, 0)
    buf.And(Reg.R1, 0xFF)
    // Ordinary JS objects, functions, and arrays are always truthy.
    let jeObj = buf.Branch(C.cmpI Eq Reg.R1 (int32 Js.Value.Tagged.HeapTag.Object))
    let jeFn = buf.Branch(C.cmpI Eq Reg.R1 (int32 Js.Value.Tagged.HeapTag.Function))
    let jeArr = buf.Branch(C.cmpI Eq Reg.R1 (int32 Js.Value.Tagged.HeapTag.Array))
    // Slow path for String, HeapNumber, BigInt, or forwarding header: call js_not(RAX).
    // Entry RSP is 8 mod 16 -> 3 pushes (24 bytes) leave RSP 0 mod 16 before raw call.
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    buf.Push [Reg.R2; Reg.R0]
    emitCallWithStackArgs buf [ Reg.R0 ] (fun () -> emitRawCall buf "js_not")
    buf.Mov32(Reg.R0, Reg.R0)
    buf.SetCond(C.cmpI Eq Reg.R0 (int32 Js.Value.Tagged.jsTrue), Reg.R1)
    buf.Pop [Reg.R2; Reg.R0]
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    buf.Return()
    let truthyPos = buf.Position
    buf.PatchTo(jeObj, truthyPos)
    buf.PatchTo(jeFn, truthyPos)
    buf.PatchTo(jeArr, truthyPos)
    buf.Zero(Reg.R1)
    buf.Return()
    writePerfMappedBuffer jit "b4_compileHeapIsFalsyWord" buf

let private emitSentinelProtoICLookup (buf: B4Asm) (sentinel: int32) (missPatches: ResizeArray<Site>) (emitHit: unit -> unit) =
    buf.Load32(Reg.R1, Reg.R9, (int32 icSlotEntryCountOffset))
    missPatches.Add(buf.Branch(C.cmpI Le Reg.R1 0))
    missPatches.Add(buf.Branch(C.cmpI Gt Reg.R1 4))
    buf.Lea(Reg.R10, Reg.R9, (int32 icSlotShapeIdOffset))
    let scanLoopPos = buf.Position
    buf.Load32(Reg.R11, Reg.R10, 0)
    let jeMatchPatch = buf.Branch(C.cmpI Eq Reg.R11 sentinel)
    buf.Add(Reg.R10, icSlotEntrySize)
    buf.Sub(Reg.R1, 1)
    let jContinuePatch = buf.Branch(C.notZero Reg.R1)
    buf.PatchTo(jContinuePatch, scanLoopPos)
    missPatches.Add(buf.Jump())
    buf.PatchHere(jeMatchPatch)
    buf.Load32(Reg.R2, Reg.R10, 12)
    missPatches.Add(buf.Branch(C.isZero Reg.R2))
    buf.Load(Reg.R11, heapBase, validityCellBaseDisp)
    buf.LoadX(W32, false, Reg.R11, Reg.R11, Reg.R2, 1, 0)
    missPatches.Add(buf.Branch(C.isZero Reg.R11))
    buf.Load32(Reg.R0, Reg.R10, 8)
    emitHit()

let private emitStringPrimitiveProtoICFastPath (buf: B4Asm) (emitHit: unit -> unit) =
    let missPatches = ResizeArray<Site>()

    let jneNotStringPatch = buf.Branch(C.cmpI Ne Reg.R2 1)

    emitSentinelProtoICLookup buf (int32 stringPrimitiveProtoICGuardId) missPatches emitHit

    let notStringPos = buf.Position
    buf.PatchTo(jneNotStringPatch, notStringPos)
    missPatches |> Seq.toList

let private emitArrayPrototypeICFastPath (buf: B4Asm) (emitHit: unit -> unit) =
    let missPatches = ResizeArray<Site>()
    let notPlainPatches = ResizeArray<Site>()

    notPlainPatches.Add(buf.Branch(C.cmpI Ne Reg.R2 4))

    // Plain array fast check: length bits in RCX must not be 0xFFFF with a heap MapRef,
    // and small-array Companion (+4) must be 0 or Smi capacity ((val & 7) == 1).
    buf.Mov(Reg.R10, Reg.R1)
    buf.Shr(Reg.R10, 16)
    let jeLargeArrayPatch = buf.Branch(C.cmpI Eq Reg.R10 0xFFFF)

    buf.Load32(Reg.R10, Reg.R8, 4)
    let jeSmallPlainPatch = buf.Branch(C.isZero Reg.R10)
    buf.And(Reg.R10, 7)
    notPlainPatches.Add(buf.Branch(C.cmpI Ne Reg.R10 1))
    let jmpCheckIcPatch = buf.Jump()

    buf.PatchHere(jeLargeArrayPatch)
    buf.Load32(Reg.R10, Reg.R8, (int32 Js.QuoteLang.TypedPtr.Offsets.LargeArrayMapRef))
    notPlainPatches.Add(buf.Branch(C.notZero Reg.R10))

    let checkIcPos = buf.Position
    buf.PatchTo(jeSmallPlainPatch, checkIcPos)
    buf.PatchTo(jmpCheckIcPatch, checkIcPos)

    emitSentinelProtoICLookup buf arrayPrototypeICGuardId missPatches emitHit

    let notArrayPos = buf.Position
    for patch in notPlainPatches do
        buf.PatchTo(patch, notArrayPos)
    missPatches |> Seq.toList

let private emitFunctionCompanionOwnICFastPath (buf: B4Asm) (emitHit: unit -> unit) =
    let missPatches = ResizeArray<Site>()
    let tryProtoPatches = ResizeArray<Site>()

    let jneNotFunctionPatch = buf.Branch(C.cmpI Ne Reg.R2 3)

    buf.Load32(Reg.R11, Reg.R8, 8)          // function companion
    tryProtoPatches.Add(buf.Branch(C.isZero Reg.R11))
    buf.Mov(Reg.R1, Reg.R11)
    buf.And(Reg.R1, 7)
    tryProtoPatches.Add(buf.Branch(C.notZero Reg.R1))

    buf.AddR(Reg.R11, heapBase)               // R11 = companion abs
    buf.Load32(Reg.R1, Reg.R11, 0)
    buf.Mov(Reg.R10, Reg.R1)
    buf.And(Reg.R10, 0xFF)
    missPatches.Add(buf.Branch(C.cmpI Ne Reg.R10 2))

    buf.Load32(Reg.R1, Reg.R11, 4)         // companion shape ID
    buf.Load32(Reg.R2, Reg.R9, (int32 icSlotEntryCountOffset))
    tryProtoPatches.Add(buf.Branch(C.cmpI Le Reg.R2 0))
    tryProtoPatches.Add(buf.Branch(C.cmpI Gt Reg.R2 4))

    buf.Lea(Reg.R10, Reg.R9, (int32 icSlotShapeIdOffset))
    let compLoopPos = buf.Position
    buf.Load32(Reg.R0, Reg.R10, 0)
    let jneShapeMismatchPatch = buf.Branch(C.cmpR32 Ne Reg.R1 Reg.R0)
    buf.Load32(Reg.R0, Reg.R10, 12)
    let jeFoundCompPatch = buf.Branch(C.isZero Reg.R0)
    buf.PatchHere(jneShapeMismatchPatch)
    buf.Add(Reg.R10, icSlotEntrySize)
    buf.Sub(Reg.R2, 1)
    let jCompNextPatch = buf.Branch(C.notZero Reg.R2)
    buf.PatchTo(jCompNextPatch, compLoopPos)
    tryProtoPatches.Add(buf.Jump())

    buf.PatchHere(jeFoundCompPatch)
    buf.Load32(Reg.R10, Reg.R10, 8)         // old object byteOffset = 8 + slot*4
    buf.Load32(Reg.R0, Reg.R11, 8)         // companion Props ref
    buf.AddR(Reg.R0, heapBase)               // RAX = props abs
    buf.Sub(Reg.R10, 4)                      // props slot offset = 4 + slot*4
    buf.LoadX(W32, false, Reg.R0, Reg.R0, Reg.R10, 1, 0)
    missPatches.Add(buf.Branch(C.cmpI Eq Reg.R0 7))
    emitHit()

    let tryProtoPos = buf.Position
    for patch in tryProtoPatches do
        buf.PatchTo(patch, tryProtoPos)
    buf.MovImm32(Reg.R2, 3u)
    let notFunctionPos = buf.Position
    buf.PatchTo(jneNotFunctionPatch, notFunctionPos)
    missPatches |> Seq.toList

let private emitFunctionPrototypeICFastPath (buf: B4Asm) (emitHit: unit -> unit) =
    let missPatches = ResizeArray<Site>()

    let jneNotFunctionPatch = buf.Branch(C.cmpI Ne Reg.R2 3)

    // Valid when the function has no heap companion, or only a plain FuncProtoCompanionShape
    // without a dynamic map (which only defines `prototype`).
    buf.Load32(Reg.R11, Reg.R8, 8)
    let jeNoCompanionPatch = buf.Branch(C.isZero Reg.R11)
    buf.Mov(Reg.R1, Reg.R11)
    buf.And(Reg.R1, 7)
    let jneNonHeapCompanionPatch = buf.Branch(C.notZero Reg.R1)
    buf.AddR(Reg.R11, heapBase)
    buf.Load32(Reg.R1, Reg.R11, 0)
    buf.And(Reg.R1, 0xFF)
    missPatches.Add(buf.Branch(C.cmpI Ne Reg.R1 2))
    buf.Load32(Reg.R1, Reg.R11, 4)
    missPatches.Add(buf.Branch(C.cmpI Ne Reg.R1 (int Js.Object.Shape.registry.FuncProtoCompanionShape.Id)))
    buf.Load32(Reg.R1, Reg.R11, int32 Js.QuoteLang.TypedPtr.Offsets.ObjDynMapRef)
    missPatches.Add(buf.Branch(C.notZero Reg.R1))
    let noHeapCompanionPos = buf.Position
    buf.PatchTo(jeNoCompanionPatch, noHeapCompanionPos)
    buf.PatchTo(jneNonHeapCompanionPatch, noHeapCompanionPos)

    emitSentinelProtoICLookup buf functionPrototypeICGuardId missPatches emitHit

    let notFunctionPos = buf.Position
    buf.PatchTo(jneNotFunctionPatch, notFunctionPos)
    missPatches |> Seq.toList

/// At a matching dynamic-map bucket, RCX holds its pair index (key slot).
/// The map's optional flags array has one entry per pair. Only data values
/// may be returned directly; accessors must take the semantic read path.
/// R8 is the receiver address; RDI and R9 remain intact for that path.
let private emitDynMapReadAccessorGuard
    (buf: B4Asm)
    (dynMissPatches: ResizeArray<Site>)
    (accessorSlowPatches: ResizeArray<Site>) =
    buf.Load32(Reg.R11, Reg.R8, (int32 Js.QuoteLang.TypedPtr.Offsets.ObjDynMapRef))
    buf.AddR(Reg.R11, heapBase)
    buf.Load32(Reg.R11, Reg.R11, (int32 Js.QuoteLang.TypedPtr.Offsets.DynMapFlags))
    let noFlagsPatch = buf.Branch(C.isZero Reg.R11)
    buf.Mov(Reg.R10, Reg.R11)
    buf.And(Reg.R10, 7)
    dynMissPatches.Add(buf.Branch(C.notZero Reg.R10))
    buf.AddR(Reg.R11, heapBase)
    buf.Mov(Reg.R10, Reg.R1)
    buf.Shr(Reg.R10, 1)
    buf.LoadX(W32, false, Reg.R11, Reg.R11, Reg.R10, 4, int Js.QuoteLang.TypedPtr.Offsets.ArrayData)
    // Encoded Smi flags have tag 1; legacy untagged flags use their low 7
    // bits. A zero entry is default data metadata (7).
    buf.Mov(Reg.R10, Reg.R11)
    buf.And(Reg.R10, 7)
    let rawFlagsPatch = buf.Branch(C.cmpI Ne Reg.R10 1)
    buf.Shr(Reg.R11, 3)
    buf.PatchHere(rawFlagsPatch)
    buf.And(Reg.R11, 24)
    accessorSlowPatches.Add(buf.Branch(C.notZero Reg.R11))
    buf.PatchHere(noFlagsPatch)

/// Self-contained 4-slot inherited/negative/accessor PolyIC hit after `entry`'s
/// ShapeId[0..31] matched and `(ProtoValidity &&& InheritedEntryFlag) <> 0`.
/// R2 holds `Entry[entry].ProtoValidity`; R0 (`symbol_idx`), R7 (`obj`), R8 (`objAbs`),
/// and R9 (`icSlotAddr`) are preserved across all bailouts. On bailout, resumes search
/// at `continueSearchPos entry` (reloading R2=EntryCount, R1=obj.shapeId) or branches
/// to `icMissPatches` for entry 3.
let private emitSelfContainedInheritedHit
    (buf: B4Asm)
    (entry: int)
    (entryShapeOffset: int -> int32)
    (entryByteOffset: int -> int32)
    (continueSearchPos: int -> int option)
    (icMissPatches: ResizeArray<Site>)
    (inheritedAccessorJumpPatches: ResizeArray<Site>)
    (emitDataTail: unit -> unit) =
    let objDynMapRefDisp = int32 Js.QuoteLang.TypedPtr.Offsets.ObjDynMapRef
    let dynMapTag = int32 Js.QuoteLang.TypedPtr.Offsets.DynMapTag
    let dynMapLiveCountSmiDisp = int32 (Marshal.OffsetOf<Js.QuoteLang.TypedPtr.JsDynMapHeader>("Reserved0"))
    let entryMissPatches = ResizeArray<Site>()

    // 1. Verify receiver [[Prototype]] against ShapeId[32..63] (`entry + 4`).
    buf.Load32(Reg.R11, Reg.R9, (entryShapeOffset entry + 4))
    entryMissPatches.Add(buf.Branch(C.isZero Reg.R11))
    buf.Load32(Reg.R1, Reg.R8, 8)
    entryMissPatches.Add(buf.Branch(C.isZero Reg.R1))
    buf.AddR(Reg.R1, heapBase)
    buf.Load32(Reg.R1, Reg.R1, 4)
    entryMissPatches.Add(buf.Branch(C.cmpR32 Ne Reg.R1 Reg.R11))

    // 2. Empty-DynMap Witness: ObjDynMapRef == 0 OR (DynMapTag && Reserved0 == 1 (Smi 0)).
    buf.Load32(Reg.R11, Reg.R8, objDynMapRefDisp)
    let jeNoDynMapPatch = buf.Branch(C.isZero Reg.R11)
    buf.Mov(Reg.R10, Reg.R11)
    buf.And(Reg.R10, 7)
    entryMissPatches.Add(buf.Branch(C.notZero Reg.R10))
    buf.AddR(Reg.R11, heapBase)
    buf.Load32(Reg.R10, Reg.R11, 0)
    buf.And(Reg.R10, 0xFF)
    entryMissPatches.Add(buf.Branch(C.cmpI Ne Reg.R10 dynMapTag))
    buf.Load32(Reg.R10, Reg.R11, dynMapLiveCountSmiDisp)
    entryMissPatches.Add(buf.Branch(C.cmpI Ne Reg.R10 1))
    buf.PatchHere(jeNoDynMapPatch)

    // 3. Validity cell check: validityCellBase[guard & InheritedCellMask] != 0.
    buf.Mov(Reg.R1, Reg.R2)
    buf.And32(Reg.R1, inheritedCellMask)
    entryMissPatches.Add(buf.Branch(C.isZero Reg.R1))
    buf.Load(Reg.R11, heapBase, validityCellBaseDisp)
    buf.LoadX(W32, false, Reg.R11, Reg.R11, Reg.R1, 1, 0)
    entryMissPatches.Add(buf.Branch(C.isZero Reg.R11))

    // 4. Accessor vs data value / negative missing (3).
    let jeDataPatch = buf.Branch(C.testIZ32 Reg.R2 inheritedAccessorFlag)
    buf.Store(heapBase, currentNameSymbolDisp, Reg.R0)
    buf.Load32(Reg.R0, Reg.R9, (entryByteOffset entry))
    buf.Store(heapBase, accessorGetterFnDisp, Reg.R0)
    buf.Store(heapBase, accessorThisObjDisp, Reg.R7)
    buf.MovImm32(Reg.R0, 7u)
    inheritedAccessorJumpPatches.Add(buf.Jump())

    buf.PatchHere(jeDataPatch)
    buf.Load32(Reg.R0, Reg.R9, (entryByteOffset entry))
    emitDataTail ()

    match continueSearchPos entry with
    | Some targetPos ->
        let resumeSearchPos = buf.Position
        for patch in entryMissPatches do
            buf.PatchTo(patch, resumeSearchPos)
        buf.Load32(Reg.R2, Reg.R9, (int32 icSlotEntryCountOffset))
        buf.Load32(Reg.R1, Reg.R8, 4)
        buf.JumpTo(targetPos)
    | None ->
        for patch in entryMissPatches do
            icMissPatches.Add patch

/// An own-accessor entry hit (ProtoValidity = OwnAccessor): the receiver (R8 abs, RDI
/// value) matched the entry's shape, whose slot at ByteOffset holds the getter. It is
/// read live from the slot, so a getter redefined in place is seen; anything but a
/// function reference there (undefined: a setter-only accessor) is a miss. A hit
/// publishes getter and receiver as ic_slow_get does and leaves EAX = 7 for the
/// caller's accessor call. RAX and RDI are kept for the slow path until the hit; clobbers
/// RDX, R10, R11. Returns the accessor jump patch.
let private emitOwnAccessorEntryLoad (buf: B4Asm) (byteOffsetDisp: int32) (missPatches: ResizeArray<Site>) =
    buf.Load32(Reg.R2, Reg.R9, byteOffsetDisp)
    buf.Load32(Reg.R11, Reg.R8, 8)
    buf.AddR(Reg.R11, heapBase)
    buf.Sub(Reg.R2, 4)
    buf.LoadX(W32, false, Reg.R11, Reg.R11, Reg.R2, 1, 0)
    missPatches.Add(buf.Branch(C.isZero Reg.R11))
    buf.Mov(Reg.R10, Reg.R11)
    buf.And(Reg.R10, 7)
    missPatches.Add(buf.Branch(C.notZero Reg.R10))
    buf.Store(heapBase, accessorGetterFnDisp, Reg.R11)
    buf.Store(heapBase, accessorThisObjDisp, Reg.R7)
    buf.MovImm32(Reg.R0, 7u)
    buf.Jump()

/// After a named write stored into an own shape slot (R8 = object abs, RCX = its
/// shape ID): if the shape carries a validity cell, zero it. Inherited read caches
/// keep a prototype's VALUE, guarded by the cell, so a write that bypasses the
/// setter builtin must invalidate as that builtin does. Clobbers R10 and R11.
let private emitInvalidateShapeValidityCell (buf: B4Asm) =
    buf.Mov(Reg.R11, Reg.R1)
    buf.Shr(Reg.R11, 8)
    buf.Shl(Reg.R11, (int (System.Math.Log2(float Js.Runtime.Context.ShapeDescriptorSize))))
    buf.Load(Reg.R10, heapBase, shapeTableBaseDisp)
    buf.AddR(Reg.R11, Reg.R10)
    buf.Load32(Reg.R11, Reg.R11, (int32 (Marshal.OffsetOf<Js.Runtime.Context.ShapeHeader>("ValidityCellIdx"))))
    let jeNoCellPatch = buf.Branch(C.isZero Reg.R11)
    buf.Load(Reg.R10, heapBase, validityCellBaseDisp)
    buf.AddR(Reg.R10, Reg.R11)
    buf.MovImm32(Reg.R11, 0u)
    buf.Store32(Reg.R10, 0, Reg.R11)  // gc-store: native
    buf.PatchHere(jeNoCellPatch)

/// IC-aware named-read word.  Call-stream layout after the call site:
///   <symbol_idx: 4 bytes>
///   <ic_slot_addr: 8 bytes>
/// Fast path: tag-check obj, compare its shape ID to the cached shape (low 32
/// bits at slot+8), require ProtoValidity==0 (own property), and read the
/// cached value at obj + ByteOffset (slot+16).  Slow path: call ic_slow_get,
/// which performs the property lookup AND updates the IC slot for next time.
/// The propHash needed by ic_slow_get is pre-baked into the IC slot's metadata
/// tail by allocNamedReadICSlot.
let private compileNamedReadICWord (jit: JitCompiler) =
    let buf = B4Asm.Word(true)
    let typeErrorThrowAddr = Js.IR.LowCodeGen.getTypeErrorThrow()
    let icSlowGetAddr = Js.IR.LowCodeGen.getICSlowPath()
    let lengthSymbol = getNameSymbol "length"
    let prototypeSymbol = getNameSymbol "prototype"
    let objDynMapRefDisp = int32 Js.QuoteLang.TypedPtr.Offsets.ObjDynMapRef
    let dynMapCapacitySmiDisp = int32 Js.QuoteLang.TypedPtr.Offsets.DynMapCapacitySmi
    let dynMapBucketsDisp = int32 Js.QuoteLang.TypedPtr.Offsets.DynMapBuckets
    let arrayDataDisp = int Js.QuoteLang.TypedPtr.Offsets.ArrayData
    let dynMapTag = int32 Js.QuoteLang.TypedPtr.Offsets.DynMapTag
    let largeArrayLengthSentinel = int32 Js.QuoteLang.TypedPtr.Offsets.LargeArrayLengthSentinel
    if icSlowGetAddr = 0L then
        failwith "BaselineV4 IC: ic_slow_get not yet compiled"

    // --- Inputs: RAX = symbol_idx, R9 = ic_slot_addr ---
    // Ordinary-object monomorphic hits never need `currentNameSymbolDisp` stored
    // upfront; it is populated only on non-ordinary receivers or IC/dynmap slow paths.

    // --- Pop obj from the value stack ---
    buf.Sub(evalSp, 8)
    buf.Load(Reg.R7, evalSp, 0)

    // --- TypeError for undefined / null ---
    let jeUndefinedPatch = buf.Branch(C.cmpI Eq Reg.R7 (int32 Js.Value.Tagged.jsUndefined))
    let jeNullPatch = buf.Branch(C.cmpI Eq Reg.R7 (int32 Js.Value.Tagged.jsNull))

    // --- Tag check: only heap objects use the inline cache. ---
    buf.Mov(Reg.R2, Reg.R7)
    buf.And(Reg.R2, 7)
    let jneNonHeapPatch = buf.Branch(C.notZero Reg.R2)

    // --- Heap: convert offset -> abs in R8.
    buf.Mov(Reg.R8, Reg.R7)
    buf.AddR(Reg.R8, heapBase)                // R8 = abs(obj)

    // Follow forwarding headers (heap tag 7).
    let fwdLoopPos = buf.Position
    buf.Load32(Reg.R1, Reg.R8, 0)          // RCX = header word
    buf.Mov(Reg.R2, Reg.R1)
    buf.And(Reg.R2, 0xFF)                       // RDX = heap tag
    let jneNotForwardedPatch = buf.Branch(C.cmpI Ne Reg.R2 7)
    buf.Load32s(Reg.R11, Reg.R8, 4)        // (forwarded offset)
    buf.Mov(Reg.R7, Reg.R11)               // live obj offset
    buf.Mov(Reg.R8, Reg.R11)
    buf.AddR(Reg.R8, heapBase)                // R8 = abs(live obj)
    buf.JumpTo(fwdLoopPos)
    buf.PatchHere(jneNotForwardedPatch)

    // Ordinary JS objects (heap tag 2) jump straight to the shape IC without checking
    // `length`/`prototype`/string/function guards or writing `currentNameSymbolDisp`.
    let jeOrdinaryObjectFastPatch = buf.Branch(C.cmpI Eq Reg.R2 2)

    // Arrays and strings do not use ordinary object shapes, but `length` is a
    // dominant hot read on large bundles. Keep all other receivers on the
    // existing semantic lookup path.
    let jneNotLengthFastPath = buf.Branch(C.cmpI Ne Reg.R0 lengthSymbol)
    let jneNotArrayLengthFastPath = buf.Branch(C.cmpI Ne Reg.R2 4)
    buf.Shr(Reg.R1, 16)
    // 0xFFFF length sentinel = large array; real 32-bit length is in the flat
    // large layout (+4). Jump to the inline large length path below.
    let jeArrayLengthSentinel = buf.Branch(C.cmpI Eq Reg.R1 0xFFFF)
    // Small array: length already in RCX.
    buf.Shl(Reg.R1, 3)
    buf.Or(Reg.R1, 1)
    buf.Mov(Reg.R0, Reg.R1)
    buf.Store(evalSp, 0, Reg.R1)
    buf.Add(evalSp, 8)
    buf.Return()
    // Large array: read 32-bit length from the flat layout (+4), smi-encode.
    buf.PatchHere(jeArrayLengthSentinel)
    buf.Load32(Reg.R1, Reg.R8, 4)
    buf.Shl(Reg.R1, 3)
    buf.Or(Reg.R1, 1)
    buf.Mov(Reg.R0, Reg.R1)
    buf.Store(evalSp, 0, Reg.R1)
    buf.Add(evalSp, 8)
    buf.Return()
    let notArrayLengthFastPath = buf.Position
    buf.PatchTo(jneNotArrayLengthFastPath, notArrayLengthFastPath)
    let jneNotStringLengthFastPath = buf.Branch(C.cmpI Ne Reg.R2 1)
    buf.Shr(Reg.R1, 8)
    buf.Shl(Reg.R1, 3)
    buf.Or(Reg.R1, 1)
    buf.Mov(Reg.R0, Reg.R1)
    buf.Store(evalSp, 0, Reg.R1)
    buf.Add(evalSp, 8)
    buf.Return()
    let notLengthFastPath = buf.Position
    buf.PatchTo(jneNotLengthFastPath, notLengthFastPath)
    buf.PatchTo(jneNotStringLengthFastPath, notLengthFastPath)
    buf.Store(heapBase, currentNameSymbolDisp, Reg.R0)

    let jePrototypeSkipCompanionICPatch = buf.Branch(C.cmpI Eq Reg.R0 prototypeSymbol)

    let stringProtoICMissPatches =
        emitStringPrimitiveProtoICFastPath buf (fun () ->
            buf.Store(evalSp, 0, Reg.R0)
            buf.Add(evalSp, 8)
            buf.Return())

    let arrayProtoICMissPatches =
        emitArrayPrototypeICFastPath buf (fun () ->
            buf.Store(evalSp, 0, Reg.R0)
            buf.Add(evalSp, 8)
            buf.Return())

    let functionCompanionICMissPatches =
        emitFunctionCompanionOwnICFastPath buf (fun () ->
            buf.Store(evalSp, 0, Reg.R0)
            buf.Add(evalSp, 8)
            buf.Return())
    let functionPrototypeICMissPatches =
        emitFunctionPrototypeICFastPath buf (fun () ->
            buf.Store(evalSp, 0, Reg.R0)
            buf.Add(evalSp, 8)
            buf.Return())
    buf.PatchHere(jePrototypeSkipCompanionICPatch)

    let jneNonOrdinaryHeapPatch = buf.Branch(C.cmpI Ne Reg.R2 2)
    buf.PatchHere(jeOrdinaryObjectFastPatch)
    buf.Load32(Reg.R1, Reg.R8, 4)          // RCX = shape ID (also kills tag=7 case)
    // Proxy objects use a private inline layout, not the ordinary object's
    // props/dyn-map slots. Always resolve them through the semantic runtime
    // helper; neither shape hits nor trap results may enter this IC.
    let jeProxySemanticReadPatch = buf.Branch(C.cmpI Eq Reg.R1 (int Js.Object.Shape.registry.ProxyShape.Id))

    // --- Polymorphic IC search across all 4 self-contained entries.
    let icMissPatches = ResizeArray<Site>()
    let icAccessorSlowPatches = ResizeArray<Site>()
    let ownAccessorJumpPatches = ResizeArray<Site>()
    let inheritedAccessorJumpPatches = ResizeArray<Site>()
    let entryShapeOffset entry = int32 icSlotShapeIdOffset + entry * icSlotEntrySize
    let entryByteOffset entry = int32 icSlotByteOffsetOffset + entry * icSlotEntrySize
    let entryProtoOffset entry = int32 icSlotProtoValidityOffset + entry * icSlotEntrySize

    buf.Load32(Reg.R2, Reg.R9, (int32 icSlotEntryCountOffset))
    icMissPatches.Add(buf.Branch(C.isZero Reg.R2))

    buf.Load32(Reg.R11, Reg.R9, (entryShapeOffset 0))
    let jeEntry0Patch = buf.Branch(C.cmpR32 Eq Reg.R1 Reg.R11)
    buf.Load32(Reg.R11, Reg.R9, (entryProtoOffset 0))
    let jeEntry0DynMapShapeMissPatch = buf.Branch(C.cmpI Eq Reg.R11 ownDynMapICGuardId)

    let entry1SearchPos = buf.Position
    icMissPatches.Add(buf.Branch(C.cmpI Le Reg.R2 1))
    buf.Load32(Reg.R11, Reg.R9, (entryShapeOffset 1))
    let jeEntry1Patch = buf.Branch(C.cmpR32 Eq Reg.R1 Reg.R11)
    buf.Load32(Reg.R11, Reg.R9, (entryProtoOffset 1))
    let jeEntry1DynMapShapeMissPatch = buf.Branch(C.cmpI Eq Reg.R11 ownDynMapICGuardId)

    let entry2SearchPos = buf.Position
    icMissPatches.Add(buf.Branch(C.cmpI Le Reg.R2 2))
    buf.Load32(Reg.R11, Reg.R9, (entryShapeOffset 2))
    let jeEntry2Patch = buf.Branch(C.cmpR32 Eq Reg.R1 Reg.R11)
    buf.Load32(Reg.R11, Reg.R9, (entryProtoOffset 2))
    let jeEntry2DynMapShapeMissPatch = buf.Branch(C.cmpI Eq Reg.R11 ownDynMapICGuardId)

    let entry3SearchPos = buf.Position
    icMissPatches.Add(buf.Branch(C.cmpI Le Reg.R2 3))
    buf.Load32(Reg.R11, Reg.R9, (entryShapeOffset 3))
    let jeEntry3Patch = buf.Branch(C.cmpR32 Eq Reg.R1 Reg.R11)
    buf.Load32(Reg.R11, Reg.R9, (entryProtoOffset 3))
    let jeEntry3DynMapShapeMissPatch = buf.Branch(C.cmpI Eq Reg.R11 ownDynMapICGuardId)
    icMissPatches.Add(buf.Jump())

    // A deleted property leaves the hole marker (7) in its slot while the object keeps
    // its shape, so a shape hit can land on a hole: that is a miss, and the slow path
    // decides (absent, or found further up the chain). The value is loaded through R11
    // so RAX (symbol index) and RDI (receiver) stay intact for the slow path.
    let emitOwnShapeEntryHit entry =
        buf.Load32(Reg.R2, Reg.R9, (entryByteOffset entry))
        buf.Load32(Reg.R11, Reg.R8, 8)
        buf.AddR(Reg.R11, heapBase)
        buf.Sub(Reg.R2, 4)
        buf.LoadX(W32, false, Reg.R11, Reg.R11, Reg.R2, 1, 0)
        icMissPatches.Add(buf.Branch(C.cmpI Eq Reg.R11 7))
        buf.Store(evalSp, 0, Reg.R11)
        buf.Add(evalSp, 8)
        buf.Return()

    let dynMapContinueSearchPos entry =
        match entry with
        | 0 -> Some entry1SearchPos
        | 1 -> Some entry2SearchPos
        | 2 -> Some entry3SearchPos
        | _ -> None

    let patchDynMapShapeMiss entry dynMapPos =
        let patch =
            match entry with
            | 0 -> jeEntry0DynMapShapeMissPatch
            | 1 -> jeEntry1DynMapShapeMissPatch
            | 2 -> jeEntry2DynMapShapeMissPatch
            | 3 -> jeEntry3DynMapShapeMissPatch
            | _ -> failwith "invalid IC entry"
        buf.PatchTo(patch, dynMapPos)

    let emitOwnDynMapEntryHit entry =
        let dynMissPatches = ResizeArray<Site>()
        let accessorSlowPatches = ResizeArray<Site>()
        let dynHashProbePatches = ResizeArray<Site>()

        buf.Store(heapBase, currentNameSymbolDisp, Reg.R0)
        buf.Load32(Reg.R0, Reg.R8, objDynMapRefDisp)
        dynMissPatches.Add(buf.Branch(C.isZero Reg.R0))
        buf.Mov(Reg.R11, Reg.R0)
        buf.And(Reg.R11, 7)
        dynMissPatches.Add(buf.Branch(C.notZero Reg.R11))

        buf.AddR(Reg.R0, heapBase)                // RAX = dyn-map abs
        buf.Load32(Reg.R11, Reg.R0, 0)
        buf.And(Reg.R11, 0xFF)
        dynMissPatches.Add(buf.Branch(C.cmpI Ne Reg.R11 dynMapTag))

        buf.Load32(Reg.R2, Reg.R0, dynMapBucketsDisp)
        dynMissPatches.Add(buf.Branch(C.isZero Reg.R2))
        buf.Mov(Reg.R11, Reg.R2)
        buf.And(Reg.R11, 7)
        dynMissPatches.Add(buf.Branch(C.notZero Reg.R11))
        buf.AddR(Reg.R2, heapBase)                // RDX = bucket array abs

        buf.Load32(Reg.R11, Reg.R2, 0)
        buf.Mov(Reg.R10, Reg.R11)
        buf.And(Reg.R10, 0xFF)
        dynMissPatches.Add(buf.Branch(C.cmpI Ne Reg.R10 4))
        // Dyn-map entries sit at arrayDataDisp for BOTH small and large buckets — the
        // QuoteLang readers use tailArr<JsArrayHeader> (offset 8) consistently, so a
        // "large" buckets array just stores entry0 over the large header's spare
        // fields. So do NOT bail on the large-array sentinel — proceed at
        // arrayDataDisp. The original `je miss` here disengaged the inline IC for
        // large dyn-maps (the +1.9s stride-4 regression and a pre-existing slow path).

        buf.Load32(Reg.R10, Reg.R9, ((entryShapeOffset entry) + 4))
        buf.Load32(Reg.R1, Reg.R9, (entryByteOffset entry)) // cached bucket pair index
        buf.Load32(Reg.R11, Reg.R0, dynMapCapacitySmiDisp)
        buf.Shr(Reg.R11, 3)
        buf.Shl(Reg.R11, 1)
        dynHashProbePatches.Add(buf.Branch(C.cmpR Ge Reg.R1 Reg.R11))

        buf.LoadX(W32, false, Reg.R11, Reg.R2, Reg.R1, 4, arrayDataDisp)
        dynHashProbePatches.Add(buf.Branch(C.cmpR32 Ne Reg.R11 Reg.R10))
        emitDynMapReadAccessorGuard buf dynMissPatches accessorSlowPatches
        buf.Add(Reg.R1, 1)
        buf.LoadX(W32, false, Reg.R0, Reg.R2, Reg.R1, 4, arrayDataDisp)
        dynMissPatches.Add(buf.Branch(C.cmpI Eq Reg.R0 0x7))
        buf.Store(evalSp, 0, Reg.R0)
        buf.Add(evalSp, 8)
        buf.Return()

        let hashProbePos = buf.Position
        for patch in dynHashProbePatches do
            buf.PatchTo(patch, hashProbePos)
        buf.Load32(Reg.R0, Reg.R0, dynMapCapacitySmiDisp)
        buf.Shr(Reg.R0, 3)
        buf.Sub(Reg.R0, 1)                  // RAX = bucket mask
        buf.Load(Reg.R1, Reg.R9, Js.Runtime.Context.ICDataPropHashOffset)
        buf.AndR(Reg.R1, Reg.R0)               // RCX = bucket index
        let probeLoopPos = buf.Position
        buf.Mov(Reg.R11, Reg.R1)
        buf.Shl(Reg.R11, 1)                    // pair index = bucket * 2
        buf.LoadX(W32, false, Reg.R11, Reg.R2, Reg.R11, 4, arrayDataDisp)
        dynMissPatches.Add(buf.Branch(C.isZero Reg.R11))
        let jeHashKeyFoundPatch = buf.Branch(C.cmpR32 Eq Reg.R11 Reg.R10)
        buf.Add(Reg.R1, 1)
        buf.AndR(Reg.R1, Reg.R0)
        buf.JumpTo(probeLoopPos)
        let hashKeyFoundPos = buf.Position
        buf.PatchTo(jeHashKeyFoundPatch, hashKeyFoundPos)
        buf.Shl(Reg.R1, 1)                    // bucket -> pair index
        emitDynMapReadAccessorGuard buf dynMissPatches accessorSlowPatches
        buf.Mov(Reg.R11, Reg.R1)
        buf.Add(Reg.R11, 1)
        buf.LoadX(W32, false, Reg.R0, Reg.R2, Reg.R11, 4, arrayDataDisp)
        dynMissPatches.Add(buf.Branch(C.cmpI Eq Reg.R0 0x7))
        buf.Store(evalSp, 0, Reg.R0)
        buf.Add(evalSp, 8)
        buf.Return()
        // Unlike a missing entry, an accessor is a found property: do not
        // continue searching other polymorphic IC entries.
        for patch in accessorSlowPatches do
            icAccessorSlowPatches.Add patch

        match dynMapContinueSearchPos entry with
        | Some continueSearchPos ->
            let resumeSearchPos = buf.Position
            for patch in dynMissPatches do
                buf.PatchTo(patch, resumeSearchPos)
            buf.Load32(Reg.R0, heapBase, currentNameSymbolDisp)
            buf.Load32(Reg.R2, Reg.R9, (int32 icSlotEntryCountOffset))
            buf.Load32(Reg.R1, Reg.R8, 4)
            buf.JumpTo(continueSearchPos)
        | None ->
            for patch in dynMissPatches do
                icMissPatches.Add patch

    let emitEntryHit entry =
        buf.Load32(Reg.R2, Reg.R9, (entryProtoOffset entry))
        let jeOwnShapePatch = buf.Branch(C.isZero Reg.R2)
        let jeDynMapPatch = buf.Branch(C.cmpI Eq Reg.R2 ownDynMapICGuardId)
        icMissPatches.Add(buf.Branch(C.cmpI Eq Reg.R2 computedOwnShapeICGuardId))
        // An own accessor: call the getter the shape slot holds.
        let jneNotOwnAccessorPatch = buf.Branch(C.cmpI Ne Reg.R2 ownAccessorICGuardId)
        buf.Store(heapBase, currentNameSymbolDisp, Reg.R0)
        ownAccessorJumpPatches.Add(emitOwnAccessorEntryLoad buf (entryByteOffset entry) icMissPatches)
        buf.PatchHere(jneNotOwnAccessorPatch)
        let jInheritedPatch = buf.Branch(C.testINZ32 Reg.R2 inheritedEntryFlag)
        icMissPatches.Add(buf.Jump())
        let ownShapePos = buf.Position
        buf.PatchTo(jeOwnShapePatch, ownShapePos)
        emitOwnShapeEntryHit entry
        let dynMapPos = buf.Position
        buf.PatchTo(jeDynMapPatch, dynMapPos)
        patchDynMapShapeMiss entry dynMapPos
        emitOwnDynMapEntryHit entry
        let inheritedPos = buf.Position
        buf.PatchTo(jInheritedPatch, inheritedPos)
        emitSelfContainedInheritedHit
            buf
            entry
            entryShapeOffset
            entryByteOffset
            dynMapContinueSearchPos
            icMissPatches
            inheritedAccessorJumpPatches
            (fun () ->
                buf.Store(evalSp, 0, Reg.R0)
                buf.Add(evalSp, 8)
                buf.Return())

    let entry0Pos = buf.Position
    buf.PatchTo(jeEntry0Patch, entry0Pos)
    emitEntryHit 0

    let entry1Pos = buf.Position
    buf.PatchTo(jeEntry1Patch, entry1Pos)
    emitEntryHit 1

    let entry2Pos = buf.Position
    buf.PatchTo(jeEntry2Patch, entry2Pos)
    emitEntryHit 2

    let entry3Pos = buf.Position
    buf.PatchTo(jeEntry3Patch, entry3Pos)
    emitEntryHit 3

    // --- Non-object slow path: primitives/arrays use the canonical name-aware
    // heap accessor. Function receivers have their own direct helper below;
    // ordinary object misses still go through ic_slow_get so the IC can be
    // populated.
    let nonOrdinaryHeapDispatchPos = buf.Position
    buf.PatchTo(jneNonOrdinaryHeapPatch, nonOrdinaryHeapDispatchPos)
    let jeFunctionHeapPatch = buf.Branch(C.cmpI Eq Reg.R2 3)

    let namedSlowPos = buf.Position
    buf.PatchTo(jneNonHeapPatch, namedSlowPos)

    // Non-ordinary receivers use the name-aware accessor because function
    // companion properties, arrays, and primitive prototypes need string-key
    // identity, not hash-only lookup.
    buf.Store(heapBase, currentNameSymbolDisp, Reg.R0)
    buf.Load(Reg.R11, heapBase, nameTableBaseDisp)
    buf.Shl(Reg.R0, 4)
    buf.AddR(Reg.R11, Reg.R0)
    buf.Load32(Reg.R6, Reg.R11, nameEntryStringBitsOffset)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitRootedRawBuiltinCall buf 8 2 "obj_get_by_name"
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    let namedSlowDoneJump = buf.Jump()
    let proxySlowPos = buf.Position
    buf.PatchTo(jeProxySemanticReadPatch, proxySlowPos)
    buf.Store(heapBase, currentNameSymbolDisp, Reg.R0)
    buf.Load(Reg.R11, heapBase, nameTableBaseDisp)
    buf.Shl(Reg.R0, 4)
    buf.AddR(Reg.R11, Reg.R0)
    buf.Load32(Reg.R6, Reg.R11, nameEntryStringBitsOffset)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitRootedRawBuiltinCall buf 8 2 "baseline_named_get"
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    let proxySlowDoneJump = buf.Jump()

    // Function receivers are common in Closure/Kevlar startup. Keep special
    // function fields on the exact helper path; other named reads use ic_slow_get
    // so Function.prototype methods can populate the function-prototype IC.
    let functionSlowPos = buf.Position
    buf.PatchTo(jeFunctionHeapPatch, functionSlowPos)
    let functionSpecialPatches = ResizeArray<Site>()
    for specialSymbol in [| prototypeSymbol; getNameSymbol "name"; getNameSymbol "__proto__"; lengthSymbol |] do
        functionSpecialPatches.Add(buf.Branch(C.cmpI Eq Reg.R0 specialSymbol))
    let functionICSlowJump = buf.Jump()
    let functionSpecialPos = buf.Position
    for patch in functionSpecialPatches do
        buf.PatchTo(patch, functionSpecialPos)
    buf.Store(heapBase, currentNameSymbolDisp, Reg.R0)
    buf.Load(Reg.R11, heapBase, nameTableBaseDisp)
    buf.Shl(Reg.R0, 4)
    buf.AddR(Reg.R11, Reg.R0)
    buf.Load32(Reg.R6, Reg.R11, nameEntryStringBitsOffset)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitRootedRawBuiltinCall buf 8 2 "objGetFunctionByName"
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    let functionSlowDoneJump = buf.Jump()

    // --- Ordinary object cold own-dyn-map probe. A large share of YouTube's
    // first-run named IC slow paths resolve to own dynamic-map properties. Try
    // that narrow case before the full semantic path scans shape/prototypes.
    let ownDynProbePos = buf.Position
    for patch in icMissPatches do
        buf.PatchTo(patch, ownDynProbePos)

    let ownDynProbeMissPatches = ResizeArray<Site>()
    buf.Load32(Reg.R11, Reg.R8, objDynMapRefDisp)
    ownDynProbeMissPatches.Add(buf.Branch(C.isZero Reg.R11))
    buf.And(Reg.R11, 7)
    ownDynProbeMissPatches.Add(buf.Branch(C.notZero Reg.R11))

    // Preserve the receiver, IC slot, and symbol index across the helper so a
    // miss can continue into ic_slow_get exactly as before. Use a 32-byte save
    // area to keep the call-frame alignment unchanged.
    buf.AdjustSp(-32)
    buf.Store(Reg.SP, 0, Reg.R9)
    buf.Store(Reg.SP, 8, Reg.R0)
    buf.Store(Reg.SP, 16, Reg.R7)
    buf.Store(heapBase, currentNameSymbolDisp, Reg.R0)
    buf.Mov(Reg.R6, Reg.R9)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitPushValueStackRootFrame buf 8
    emitCallWithStackArgs buf [ Reg.R7; Reg.R6 ] (fun () -> emitRawCall buf "ic_try_get_own_dynmap")
    buf.Mov32(Reg.R0, Reg.R0)
    emitPopRootDescriptor buf
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    let jeOwnDynProbeMissPatch = buf.Branch(C.cmpI Eq Reg.R0 0x7)
    buf.AdjustSp(32)
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()

    let ownDynProbeRestorePos = buf.Position
    buf.PatchTo(jeOwnDynProbeMissPatch, ownDynProbeRestorePos)
    buf.Load(Reg.R9, Reg.SP, 0)
    buf.Load(Reg.R0, Reg.SP, 8)
    buf.Load(Reg.R7, Reg.SP, 16)
    buf.AdjustSp(32)

    // --- Full semantic slow path: shape mismatch / invalid validity cell.
    // Call ic_slow_get(obj, propHash, ic_slot_addr).  The builtin updates
    // the slot.
    let accessorSlowPos = buf.Position
    for patch in icAccessorSlowPatches do
        buf.PatchTo(patch, accessorSlowPos)
    buf.Load32(Reg.R0, heapBase, currentNameSymbolDisp)
    let icSlowPos = buf.Position
    for patch in ownDynProbeMissPatches do
        buf.PatchTo(patch, icSlowPos)
    for patch in stringProtoICMissPatches do
        buf.PatchTo(patch, icSlowPos)
    for patch in arrayProtoICMissPatches do
        buf.PatchTo(patch, icSlowPos)
    for patch in functionCompanionICMissPatches do
        buf.PatchTo(patch, icSlowPos)
    for patch in functionPrototypeICMissPatches do
        buf.PatchTo(patch, icSlowPos)
    buf.PatchTo(functionICSlowJump, icSlowPos)

    // Set CurrentNameSymbol (some downstream builtins use it as a fast-find hint).
    buf.Store(heapBase, currentNameSymbolDisp, Reg.R0)

    // Load propHash from the IC slot metadata tail into RSI.
    buf.Load(Reg.R6, Reg.R9, Js.Runtime.Context.ICDataPropHashOffset)

    // ic_slow_get(obj=rdi, propHash=rsi, icSlotAddr=rdx).
    buf.Mov(Reg.R2, Reg.R9)

    // Flush alloc ptr to context, push value-stack root frame, push args.
    // SysV pre-CALL alignment pad: 4 pushes (r13+3 args) would land pre-CALL
    // at 8 mod 16; pad -8 before the pushes to reach 0 mod 16.  Pad sits
    // below the args so the callee still reads args from `[rbp + 16 + i*8]`.
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitPushValueStackRootFrame buf 8
    emitCallWithStackArgs buf [ Reg.R7; Reg.R6; Reg.R2 ] (fun () -> emitRawCallNativeAddr buf icSlowGetAddr)
    buf.Mov32(Reg.R0, Reg.R0)
    emitPopRootDescriptor buf
    buf.Load(allocPtr, heapBase, allocPtrDisp)

    let afterSlowLookupPos = buf.Position
    buf.PatchTo(namedSlowDoneJump, afterSlowLookupPos)
    for patch in inheritedAccessorJumpPatches do
        buf.PatchTo(patch, afterSlowLookupPos)
    for patch in ownAccessorJumpPatches do
        buf.PatchTo(patch, afterSlowLookupPos)
    buf.PatchTo(functionSlowDoneJump, afterSlowLookupPos)
    buf.PatchTo(proxySlowDoneJump, afterSlowLookupPos)

    // ic_slow_get returns 0x7 (Reserved2 tag) when it found an accessor; the
    // getter function + thisObj have been stashed in context state.  Invoke
    // the getter trampoline to actually run the JS getter.
    let jneNotAccessorPatch = buf.Branch(C.cmpI Ne Reg.R0 0x7)
    buf.Mov(Reg.R7, Reg.R0)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitPushValueStackRootFrame buf 8
    // Same SysV pad rationale: 2 pushes here would also need the pad.
    emitCallWithStackArgs buf [ Reg.R7 ] (fun () -> emitRawCall buf "invoke_accessor_getter")
    buf.Mov32(Reg.R0, Reg.R0)
    emitPopRootDescriptor buf
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    let notAccessorPos = buf.Position
    buf.PatchTo(jneNotAccessorPatch, notAccessorPos)

    // Push result, return.
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()

    // --- TypeError path for undefined / null receivers. ---
    let throwPos = buf.Position
    buf.PatchTo(jeUndefinedPatch, throwPos)
    buf.PatchTo(jeNullPatch, throwPos)
    emitTypeErrorDiagFromICSlot buf 1L
    emitCallWithStackArgs buf [ Reg.R7 ] (fun () -> buf.MovAddr(Reg.R0, typeErrorThrowAddr); buf.CallReg(Reg.R0))
    buf.MovImm(Reg.R0, int64 ((uint64 Js.Value.Tagged.jsUndefined)))
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()

    writePerfMappedBuffer jit "b4_compileNamedReadICWord" buf

/// IC-aware method-named-read word.  Looks up obj.method using the emitted
/// site's IC slot.  Output convention: replaces the obj at the top of the
/// value stack with [closure, obj] (so the call site has the closure and
/// receiver in standard order).
///
/// Call-stream layout:
///   <symbol_idx: 4 bytes>
///   <ic_slot_addr: 8 bytes>
let private compileMethodNamedReadICWord (jit: JitCompiler) =
    let buf = B4Asm.Word(true)
    let typeErrorThrowAddr = Js.IR.LowCodeGen.getTypeErrorThrow()
    let icSlowGetAddr = Js.IR.LowCodeGen.getICSlowPath()
    let lengthSymbol = getNameSymbol "length"
    let prototypeSymbol = getNameSymbol "prototype"
    let objDynMapRefDisp = int32 Js.QuoteLang.TypedPtr.Offsets.ObjDynMapRef
    let dynMapCapacitySmiDisp = int32 Js.QuoteLang.TypedPtr.Offsets.DynMapCapacitySmi
    let dynMapBucketsDisp = int32 Js.QuoteLang.TypedPtr.Offsets.DynMapBuckets
    let arrayDataDisp = int Js.QuoteLang.TypedPtr.Offsets.ArrayData
    let dynMapTag = int32 Js.QuoteLang.TypedPtr.Offsets.DynMapTag
    let largeArrayLengthSentinel = int32 Js.QuoteLang.TypedPtr.Offsets.LargeArrayLengthSentinel
    if icSlowGetAddr = 0L then
        failwith "BaselineV4 method IC: ic_slow_get not yet compiled"

    /// Emit "result-with-receiver" tail: closure (RAX) → at -8, receiver (was
    /// at -8) → at 0, R13 += 8.
    let emitResultWithReceiver () =
        buf.Load(Reg.R7, evalSp, -8)
        buf.Store(evalSp, -8, Reg.R0)
        buf.Store(evalSp, 0, Reg.R7)
        buf.Add(evalSp, 8)
        buf.Return()

    // --- Inputs: RAX = symbol_idx, R9 = ic_slot_addr ---
    // Ordinary-object monomorphic hits never need `currentNameSymbolDisp` stored
    // upfront; it is populated only on non-ordinary receivers or IC/dynmap slow paths.

    // --- Peek obj from the value stack (don't pop). ---
    buf.Load(Reg.R7, evalSp, -8)

    // --- TypeError for undefined / null. ---
    let jeUndefinedPatch = buf.Branch(C.cmpI Eq Reg.R7 (int32 Js.Value.Tagged.jsUndefined))
    let jeNullPatch = buf.Branch(C.cmpI Eq Reg.R7 (int32 Js.Value.Tagged.jsNull))

    // --- Tag check: heap only. ---
    buf.Mov(Reg.R2, Reg.R7)
    buf.And(Reg.R2, 7)
    let jneNonHeapPatch = buf.Branch(C.notZero Reg.R2)

    // --- Convert to abs in R8.  Only ordinary objects store a shape id at +4;
    // functions/arrays/regexps have different layouts and must use slow path.
    buf.Mov(Reg.R8, Reg.R7)
    buf.AddR(Reg.R8, heapBase)
    // Method calls keep the original receiver on the value stack, while
    // guards inspect the current object if a collection forwarded it.
    let methodFwdLoopPos = buf.Position
    buf.Load32(Reg.R1, Reg.R8, 0)
    buf.Mov(Reg.R2, Reg.R1)
    buf.And(Reg.R2, 0xFF)
    let jneMethodNotForwardedPatch = buf.Branch(C.cmpI Ne Reg.R2 7)
    buf.Load32(Reg.R8, Reg.R8, 4)
    buf.AddR(Reg.R8, heapBase)
    buf.JumpTo(methodFwdLoopPos)
    buf.PatchHere(jneMethodNotForwardedPatch)

    // Ordinary JS objects (heap tag 2) bypass `prototype`/string/function
    // companion IC checks and avoid storing `currentNameSymbolDisp` on fast hits.
    let jeOrdinaryObjectFastPatch = buf.Branch(C.cmpI Eq Reg.R2 2)

    buf.Store(heapBase, currentNameSymbolDisp, Reg.R0)
    let jePrototypeSkipCompanionICPatch = buf.Branch(C.cmpI Eq Reg.R0 prototypeSymbol)

    let stringProtoICMissPatches =
        emitStringPrimitiveProtoICFastPath buf (fun () -> emitResultWithReceiver ())
    let arrayProtoICMissPatches =
        emitArrayPrototypeICFastPath buf (fun () -> emitResultWithReceiver ())
    let functionCompanionICMissPatches =
        emitFunctionCompanionOwnICFastPath buf (fun () -> emitResultWithReceiver ())
    let functionPrototypeICMissPatches =
        emitFunctionPrototypeICFastPath buf (fun () -> emitResultWithReceiver ())
    buf.PatchHere(jePrototypeSkipCompanionICPatch)
    let jneNonOrdinaryHeapPatch = buf.Branch(C.cmpI Ne Reg.R2 2)
    buf.PatchHere(jeOrdinaryObjectFastPatch)
    buf.Load32(Reg.R1, Reg.R8, 4)
    let jeProxySemanticMethodReadPatch = buf.Branch(C.cmpI Eq Reg.R1 (int Js.Object.Shape.registry.ProxyShape.Id))

    // --- Polymorphic IC search across all 4 self-contained entries.
    let icMissPatches = ResizeArray<Site>()
    let icAccessorSlowPatches = ResizeArray<Site>()
    let ownAccessorJumpPatches = ResizeArray<Site>()
    let inheritedAccessorJumpPatches = ResizeArray<Site>()
    let entryShapeOffset entry = int32 icSlotShapeIdOffset + entry * icSlotEntrySize
    let entryByteOffset entry = int32 icSlotByteOffsetOffset + entry * icSlotEntrySize
    let entryProtoOffset entry = int32 icSlotProtoValidityOffset + entry * icSlotEntrySize

    buf.Load32(Reg.R2, Reg.R9, (int32 icSlotEntryCountOffset))
    icMissPatches.Add(buf.Branch(C.isZero Reg.R2))

    buf.Load32(Reg.R11, Reg.R9, (entryShapeOffset 0))
    let jeEntry0Patch = buf.Branch(C.cmpR32 Eq Reg.R1 Reg.R11)
    buf.Load32(Reg.R11, Reg.R9, (entryProtoOffset 0))
    let jeEntry0DynMapShapeMissPatch = buf.Branch(C.cmpI Eq Reg.R11 ownDynMapICGuardId)

    let entry1SearchPos = buf.Position
    icMissPatches.Add(buf.Branch(C.cmpI Le Reg.R2 1))
    buf.Load32(Reg.R11, Reg.R9, (entryShapeOffset 1))
    let jeEntry1Patch = buf.Branch(C.cmpR32 Eq Reg.R1 Reg.R11)
    buf.Load32(Reg.R11, Reg.R9, (entryProtoOffset 1))
    let jeEntry1DynMapShapeMissPatch = buf.Branch(C.cmpI Eq Reg.R11 ownDynMapICGuardId)

    let entry2SearchPos = buf.Position
    icMissPatches.Add(buf.Branch(C.cmpI Le Reg.R2 2))
    buf.Load32(Reg.R11, Reg.R9, (entryShapeOffset 2))
    let jeEntry2Patch = buf.Branch(C.cmpR32 Eq Reg.R1 Reg.R11)
    buf.Load32(Reg.R11, Reg.R9, (entryProtoOffset 2))
    let jeEntry2DynMapShapeMissPatch = buf.Branch(C.cmpI Eq Reg.R11 ownDynMapICGuardId)

    let entry3SearchPos = buf.Position
    icMissPatches.Add(buf.Branch(C.cmpI Le Reg.R2 3))
    buf.Load32(Reg.R11, Reg.R9, (entryShapeOffset 3))
    let jeEntry3Patch = buf.Branch(C.cmpR32 Eq Reg.R1 Reg.R11)
    buf.Load32(Reg.R11, Reg.R9, (entryProtoOffset 3))
    let jeEntry3DynMapShapeMissPatch = buf.Branch(C.cmpI Eq Reg.R11 ownDynMapICGuardId)
    icMissPatches.Add(buf.Jump())

    // A hole (7) in the slot is a deleted property: a miss (see compileNamedReadICWord).
    let emitOwnShapeEntryHit entry =
        buf.Load32(Reg.R2, Reg.R9, (entryByteOffset entry))
        buf.Load32(Reg.R11, Reg.R8, 8)
        buf.AddR(Reg.R11, heapBase)
        buf.Sub(Reg.R2, 4)
        buf.LoadX(W32, false, Reg.R11, Reg.R11, Reg.R2, 1, 0)
        icMissPatches.Add(buf.Branch(C.cmpI Eq Reg.R11 7))
        buf.Mov(Reg.R0, Reg.R11)
        emitResultWithReceiver ()

    let dynMapContinueSearchPos entry =
        match entry with
        | 0 -> Some entry1SearchPos
        | 1 -> Some entry2SearchPos
        | 2 -> Some entry3SearchPos
        | _ -> None

    let patchDynMapShapeMiss entry dynMapPos =
        let patch =
            match entry with
            | 0 -> jeEntry0DynMapShapeMissPatch
            | 1 -> jeEntry1DynMapShapeMissPatch
            | 2 -> jeEntry2DynMapShapeMissPatch
            | 3 -> jeEntry3DynMapShapeMissPatch
            | _ -> failwith "invalid IC entry"
        buf.PatchTo(patch, dynMapPos)

    let emitOwnDynMapEntryHit entry =
        let dynMissPatches = ResizeArray<Site>()
        let dynHashProbePatches = ResizeArray<Site>()
        let accessorSlowPatches = ResizeArray<Site>()

        buf.Store(heapBase, currentNameSymbolDisp, Reg.R0)
        buf.Load32(Reg.R0, Reg.R8, objDynMapRefDisp)
        dynMissPatches.Add(buf.Branch(C.isZero Reg.R0))
        buf.Mov(Reg.R11, Reg.R0)
        buf.And(Reg.R11, 7)
        dynMissPatches.Add(buf.Branch(C.notZero Reg.R11))

        buf.AddR(Reg.R0, heapBase)
        buf.Load32(Reg.R11, Reg.R0, 0)
        buf.And(Reg.R11, 0xFF)
        dynMissPatches.Add(buf.Branch(C.cmpI Ne Reg.R11 dynMapTag))

        buf.Load32(Reg.R2, Reg.R0, dynMapBucketsDisp)
        dynMissPatches.Add(buf.Branch(C.isZero Reg.R2))
        buf.Mov(Reg.R11, Reg.R2)
        buf.And(Reg.R11, 7)
        dynMissPatches.Add(buf.Branch(C.notZero Reg.R11))
        buf.AddR(Reg.R2, heapBase)

        buf.Load32(Reg.R11, Reg.R2, 0)
        buf.Mov(Reg.R10, Reg.R11)
        buf.And(Reg.R10, 0xFF)
        dynMissPatches.Add(buf.Branch(C.cmpI Ne Reg.R10 4))
        // Dyn-map entries sit at arrayDataDisp for BOTH small and large buckets — the
        // QuoteLang readers use tailArr<JsArrayHeader> (offset 8) consistently, so a
        // "large" buckets array just stores entry0 over the large header's spare
        // fields. So do NOT bail on the large-array sentinel — proceed at
        // arrayDataDisp. The original `je miss` here disengaged the inline IC for
        // large dyn-maps (the +1.9s stride-4 regression and a pre-existing slow path).

        buf.Load32(Reg.R10, Reg.R9, ((entryShapeOffset entry) + 4))
        buf.Load32(Reg.R1, Reg.R9, (entryByteOffset entry))
        buf.Load32(Reg.R11, Reg.R0, dynMapCapacitySmiDisp)
        buf.Shr(Reg.R11, 3)
        buf.Shl(Reg.R11, 1)
        dynHashProbePatches.Add(buf.Branch(C.cmpR Ge Reg.R1 Reg.R11))

        buf.LoadX(W32, false, Reg.R11, Reg.R2, Reg.R1, 4, arrayDataDisp)
        dynHashProbePatches.Add(buf.Branch(C.cmpR32 Ne Reg.R11 Reg.R10))
        emitDynMapReadAccessorGuard buf dynMissPatches accessorSlowPatches
        buf.Add(Reg.R1, 1)
        buf.LoadX(W32, false, Reg.R0, Reg.R2, Reg.R1, 4, arrayDataDisp)
        dynMissPatches.Add(buf.Branch(C.cmpI Eq Reg.R0 0x7))
        emitResultWithReceiver ()

        let hashProbePos = buf.Position
        for patch in dynHashProbePatches do
            buf.PatchTo(patch, hashProbePos)
        buf.Load32(Reg.R0, Reg.R0, dynMapCapacitySmiDisp)
        buf.Shr(Reg.R0, 3)
        buf.Sub(Reg.R0, 1)
        buf.Load(Reg.R1, Reg.R9, Js.Runtime.Context.ICDataPropHashOffset)
        buf.AndR(Reg.R1, Reg.R0)
        let probeLoopPos = buf.Position
        buf.Mov(Reg.R11, Reg.R1)
        buf.Shl(Reg.R11, 1)                    // pair index = bucket * 2
        buf.LoadX(W32, false, Reg.R11, Reg.R2, Reg.R11, 4, arrayDataDisp)
        dynMissPatches.Add(buf.Branch(C.isZero Reg.R11))
        let jeHashKeyFoundPatch = buf.Branch(C.cmpR32 Eq Reg.R11 Reg.R10)
        buf.Add(Reg.R1, 1)
        buf.AndR(Reg.R1, Reg.R0)
        buf.JumpTo(probeLoopPos)
        let hashKeyFoundPos = buf.Position
        buf.PatchTo(jeHashKeyFoundPatch, hashKeyFoundPos)
        buf.Shl(Reg.R1, 1)                    // bucket -> pair index
        emitDynMapReadAccessorGuard buf dynMissPatches accessorSlowPatches
        buf.Mov(Reg.R11, Reg.R1)
        buf.Add(Reg.R11, 1)
        buf.LoadX(W32, false, Reg.R0, Reg.R2, Reg.R11, 4, arrayDataDisp)
        dynMissPatches.Add(buf.Branch(C.cmpI Eq Reg.R0 0x7))
        emitResultWithReceiver ()
        for patch in accessorSlowPatches do
            icAccessorSlowPatches.Add patch

        match dynMapContinueSearchPos entry with
        | Some continueSearchPos ->
            let resumeSearchPos = buf.Position
            for patch in dynMissPatches do
                buf.PatchTo(patch, resumeSearchPos)
            buf.Load32(Reg.R0, heapBase, currentNameSymbolDisp)
            buf.Load32(Reg.R2, Reg.R9, (int32 icSlotEntryCountOffset))
            buf.Load32(Reg.R1, Reg.R8, 4)
            buf.JumpTo(continueSearchPos)
        | None ->
            for patch in dynMissPatches do
                icMissPatches.Add patch

    let emitEntryHit entry =
        buf.Load32(Reg.R2, Reg.R9, (entryProtoOffset entry))
        let jeOwnShapePatch = buf.Branch(C.isZero Reg.R2)
        let jeDynMapPatch = buf.Branch(C.cmpI Eq Reg.R2 ownDynMapICGuardId)
        icMissPatches.Add(buf.Branch(C.cmpI Eq Reg.R2 computedOwnShapeICGuardId))
        // An own accessor: call the getter the shape slot holds.
        let jneNotOwnAccessorPatch = buf.Branch(C.cmpI Ne Reg.R2 ownAccessorICGuardId)
        buf.Store(heapBase, currentNameSymbolDisp, Reg.R0)
        ownAccessorJumpPatches.Add(emitOwnAccessorEntryLoad buf (entryByteOffset entry) icMissPatches)
        buf.PatchHere(jneNotOwnAccessorPatch)
        let jInheritedPatch = buf.Branch(C.testINZ32 Reg.R2 inheritedEntryFlag)
        icMissPatches.Add(buf.Jump())
        let ownShapePos = buf.Position
        buf.PatchTo(jeOwnShapePatch, ownShapePos)
        emitOwnShapeEntryHit entry
        let dynMapPos = buf.Position
        buf.PatchTo(jeDynMapPatch, dynMapPos)
        patchDynMapShapeMiss entry dynMapPos
        emitOwnDynMapEntryHit entry
        let inheritedPos = buf.Position
        buf.PatchTo(jInheritedPatch, inheritedPos)
        emitSelfContainedInheritedHit
            buf
            entry
            entryShapeOffset
            entryByteOffset
            dynMapContinueSearchPos
            icMissPatches
            inheritedAccessorJumpPatches
            emitResultWithReceiver

    let entry0Pos = buf.Position
    buf.PatchTo(jeEntry0Patch, entry0Pos)
    emitEntryHit 0

    let entry1Pos = buf.Position
    buf.PatchTo(jeEntry1Patch, entry1Pos)
    emitEntryHit 1

    let entry2Pos = buf.Position
    buf.PatchTo(jeEntry2Patch, entry2Pos)
    emitEntryHit 2

    let entry3Pos = buf.Position
    buf.PatchTo(jeEntry3Patch, entry3Pos)
    emitEntryHit 3

    // --- Non-object slow path: primitives/arrays use the canonical name-aware
    // heap accessor. Function receivers have their own direct helper below;
    // ordinary object misses still go through ic_slow_get so the IC can be
    // populated.
    let nonOrdinaryHeapDispatchPos = buf.Position
    buf.PatchTo(jneNonOrdinaryHeapPatch, nonOrdinaryHeapDispatchPos)
    let jeFunctionHeapPatch = buf.Branch(C.cmpI Eq Reg.R2 3)

    let namedSlowPos = buf.Position
    buf.PatchTo(jneNonHeapPatch, namedSlowPos)

    // Non-ordinary receivers use the name-aware accessor because function
    // companion properties, arrays, and primitive prototypes need string-key
    // identity, not hash-only lookup.
    buf.Store(heapBase, currentNameSymbolDisp, Reg.R0)
    buf.Load(Reg.R11, heapBase, nameTableBaseDisp)
    buf.Shl(Reg.R0, 4)
    buf.AddR(Reg.R11, Reg.R0)
    buf.Load32(Reg.R6, Reg.R11, nameEntryStringBitsOffset)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitRootedRawBuiltinCall buf 0 2 "obj_get_by_name"
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    let namedSlowDoneJump = buf.Jump()
    let proxySlowPos = buf.Position
    buf.PatchTo(jeProxySemanticMethodReadPatch, proxySlowPos)
    buf.Store(heapBase, currentNameSymbolDisp, Reg.R0)
    buf.Load(Reg.R11, heapBase, nameTableBaseDisp)
    buf.Shl(Reg.R0, 4)
    buf.AddR(Reg.R11, Reg.R0)
    buf.Load32(Reg.R6, Reg.R11, nameEntryStringBitsOffset)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitRootedRawBuiltinCall buf 0 2 "baseline_named_get"
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    let proxySlowDoneJump = buf.Jump()

    // Function receivers are common in Closure/Kevlar startup. Keep special
    // function fields on the exact helper path; other named reads use ic_slow_get
    // so Function.prototype methods can populate the function-prototype IC.
    let functionSlowPos = buf.Position
    buf.PatchTo(jeFunctionHeapPatch, functionSlowPos)
    let functionSpecialPatches = ResizeArray<Site>()
    for specialSymbol in [| prototypeSymbol; getNameSymbol "name"; getNameSymbol "__proto__"; lengthSymbol |] do
        functionSpecialPatches.Add(buf.Branch(C.cmpI Eq Reg.R0 specialSymbol))
    let functionICSlowJump = buf.Jump()
    let functionSpecialPos = buf.Position
    for patch in functionSpecialPatches do
        buf.PatchTo(patch, functionSpecialPos)
    buf.Store(heapBase, currentNameSymbolDisp, Reg.R0)
    buf.Load(Reg.R11, heapBase, nameTableBaseDisp)
    buf.Shl(Reg.R0, 4)
    buf.AddR(Reg.R11, Reg.R0)
    buf.Load32(Reg.R6, Reg.R11, nameEntryStringBitsOffset)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitRootedRawBuiltinCall buf 0 2 "objGetFunctionByName"
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    let functionSlowDoneJump = buf.Jump()

    // --- Ordinary object cold own-dyn-map probe. Method reads (`o.m()`) use a
    // receiver-preserving result shape, but the lookup can take the same narrow
    // own dynamic-map fast probe as plain named reads before the full semantic
    // IC slow path.
    let ownDynProbePos = buf.Position
    for patch in icMissPatches do
        buf.PatchTo(patch, ownDynProbePos)

    let ownDynProbeMissPatches = ResizeArray<Site>()
    buf.Load32(Reg.R11, Reg.R8, objDynMapRefDisp)
    ownDynProbeMissPatches.Add(buf.Branch(C.isZero Reg.R11))
    buf.And(Reg.R11, 7)
    ownDynProbeMissPatches.Add(buf.Branch(C.notZero Reg.R11))

    // Preserve the receiver, IC slot, and symbol index across the helper so a
    // miss can continue into ic_slow_get exactly as before. The receiver remains
    // live on the value stack for method reads, so the root frame consumes 0.
    buf.AdjustSp(-32)
    buf.Store(Reg.SP, 0, Reg.R9)
    buf.Store(Reg.SP, 8, Reg.R0)
    buf.Store(Reg.SP, 16, Reg.R7)
    buf.Store(heapBase, currentNameSymbolDisp, Reg.R0)
    buf.Mov(Reg.R6, Reg.R9)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitPushValueStackRootFrame buf 0
    emitCallWithStackArgs buf [ Reg.R7; Reg.R6 ] (fun () -> emitRawCall buf "ic_try_get_own_dynmap")
    buf.Mov32(Reg.R0, Reg.R0)
    emitPopRootDescriptor buf
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    let jeOwnDynProbeMissPatch = buf.Branch(C.cmpI Eq Reg.R0 0x7)
    buf.AdjustSp(32)
    emitResultWithReceiver ()

    let ownDynProbeRestorePos = buf.Position
    buf.PatchTo(jeOwnDynProbeMissPatch, ownDynProbeRestorePos)
    buf.Load(Reg.R9, Reg.SP, 0)
    buf.Load(Reg.R0, Reg.SP, 8)
    buf.Load(Reg.R7, Reg.SP, 16)
    buf.AdjustSp(32)

    // --- Ordinary object slow path: call ic_slow_get to look up + populate IC. ---
    let accessorSlowPos = buf.Position
    for patch in icAccessorSlowPatches do
        buf.PatchTo(patch, accessorSlowPos)
    buf.Load32(Reg.R0, heapBase, currentNameSymbolDisp)
    let icSlowPos = buf.Position
    for patch in ownDynProbeMissPatches do
        buf.PatchTo(patch, icSlowPos)
    for patch in stringProtoICMissPatches do
        buf.PatchTo(patch, icSlowPos)
    for patch in arrayProtoICMissPatches do
        buf.PatchTo(patch, icSlowPos)
    for patch in functionCompanionICMissPatches do
        buf.PatchTo(patch, icSlowPos)
    for patch in functionPrototypeICMissPatches do
        buf.PatchTo(patch, icSlowPos)
    buf.PatchTo(functionICSlowJump, icSlowPos)

    // Set CurrentNameSymbol for downstream builtins.
    buf.Store(heapBase, currentNameSymbolDisp, Reg.R0)

    // propHash from the IC slot metadata tail, ic_slot_addr in R9.
    buf.Load(Reg.R6, Reg.R9, Js.Runtime.Context.ICDataPropHashOffset)
    buf.Mov(Reg.R2, Reg.R9)

    // SysV alignment pad before the 4 pushes — see compileNamedReadICWord
    // for rationale.  Pad below args so callee can still read them at
    // `[rbp + 16 + i*8]`.
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitPushValueStackRootFrame buf 0
    emitCallWithStackArgs buf [ Reg.R7; Reg.R6; Reg.R2 ] (fun () -> emitRawCallNativeAddr buf icSlowGetAddr)
    buf.Mov32(Reg.R0, Reg.R0)
    emitPopRootDescriptor buf
    buf.Load(allocPtr, heapBase, allocPtrDisp)

    let afterSlowLookupPos = buf.Position
    buf.PatchTo(namedSlowDoneJump, afterSlowLookupPos)
    for patch in inheritedAccessorJumpPatches do
        buf.PatchTo(patch, afterSlowLookupPos)
    for patch in ownAccessorJumpPatches do
        buf.PatchTo(patch, afterSlowLookupPos)
    buf.PatchTo(functionSlowDoneJump, afterSlowLookupPos)
    buf.PatchTo(proxySlowDoneJump, afterSlowLookupPos)

    // Accessor sentinel handling.
    let jneNotAccessorPatch = buf.Branch(C.cmpI Ne Reg.R0 0x7)
    buf.Mov(Reg.R7, Reg.R0)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitPushValueStackRootFrame buf 0
    emitCallWithStackArgs buf [ Reg.R7 ] (fun () -> emitRawCall buf "invoke_accessor_getter")
    buf.Mov32(Reg.R0, Reg.R0)
    emitPopRootDescriptor buf
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    let notAccessorPos = buf.Position
    buf.PatchTo(jneNotAccessorPatch, notAccessorPos)

    emitResultWithReceiver ()

    // --- TypeError path for undefined/null. ---
    let throwPos = buf.Position
    buf.PatchTo(jeUndefinedPatch, throwPos)
    buf.PatchTo(jeNullPatch, throwPos)
    emitTypeErrorDiagFromICSlot buf 2L
    emitCallWithStackArgs buf [ Reg.R7 ] (fun () -> buf.MovAddr(Reg.R0, typeErrorThrowAddr); buf.CallReg(Reg.R0))
    buf.MovImm(Reg.R0, int64 ((uint64 Js.Value.Tagged.jsUndefined)))
    emitResultWithReceiver ()
    writePerfMappedBuffer jit "b4_compileMethodNamedReadICWord" buf

let private emitThrowValueInRaxForWord (buf: B4Asm) =
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    buf.Load(Reg.R2, heapBase, exceptionHandlerChainDisp)
    let jeUncaughtPatch = buf.Branch(C.isZero Reg.R2)
    buf.Load(Reg.R8, Reg.R2, 8)
    buf.Load(Reg.R9, Reg.R2, 0)
    buf.Store(heapBase, exceptionHandlerChainDisp, Reg.R9)
    buf.Load(Reg.R9, Reg.R2, 24)
    buf.Store(heapBase, gcRootSpillBaseDisp, Reg.R9)
    let jeNoRootFramePatch = buf.Branch(C.isZero Reg.R9)
    buf.Load(Reg.R9, Reg.R9, 8)
    let jmpRootCountDonePatch = buf.Jump()
    let noRootFramePos = buf.Position
    buf.PatchTo(jeNoRootFramePatch, noRootFramePos)
    buf.Zero(Reg.R9)
    let rootCountDonePos = buf.Position
    buf.PatchTo(jmpRootCountDonePatch, rootCountDonePos)
    buf.Store(heapBase, gcRootSpillCountDisp, Reg.R9)
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    buf.Load(Reg.FP, Reg.R2, 16)
    // R13 / R15 as a baseline catch frame saved them. R14 (heap and context base, pinned) is
    // the same in every frame of the chain and is NOT reloaded: the handler may be a LowCodeGen
    // catch frame (an F# `try` around a call of JS code, QuoteLang), whose frame is three words
    // and a bookmark (JitConvention.CatchFrame), with a root frame where this one has R14.
    buf.Load(evalSp, Reg.R2, 32)
    buf.Load(Reg.R15, Reg.R2, 48)
    // The thrown value also in the context: a LowCodeGen handler reads it from there (a
    // baseline one takes RAX, and its restore stub clears the slot).
    buf.Store(heapBase, exceptionValueDisp, Reg.R0)
    buf.Mov(Reg.SP, Reg.R2)
    buf.JumpReg(Reg.R8)
    let uncaughtPos = buf.Position
    buf.PatchTo(jeUncaughtPatch, uncaughtPos)
    buf.Store(heapBase, exceptionValueDisp, Reg.R0)
    buf.Load(Reg.R7, heapBase, entryRBPDisp)
    let jeFallbackPatch = buf.Branch(C.isZero Reg.R7)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    // Return from the entry frame (EntryRBP, a JitConvention entry frame) to its
    // native caller, restoring what it saved.
    for bytes in Js.IR.JitConvention.Frame.restoreManagedPreservedFromBytes Reg.R7 do
        buf.Emit bytes
    // FP first: on AArch64 Abi.ret () is Abi.arg 0 = R7.
    buf.Mov(Reg.FP, Reg.R7)
    buf.Mov(Abi.ret (), Reg.R0)
    buf.LeaveFrame()
    buf.Ret()
    buf.Depth <- buf.Depth + 16 - (Abi.current ()).CallPushBytes
    let fallbackPos = buf.Position
    buf.PatchTo(jeFallbackPatch, fallbackPos)
    buf.MovImm(Reg.R0, int64 ((uint64 Js.Value.Tagged.jsUndefined)))
    buf.Return()

/// Load a name-table string for an internal global property lookup.
let private emitConstantNameString (buf: B4Asm) (name: string) =
    buf.MovImm(Reg.R0, int64 ((uint64 (getNameSymbol name))))
    buf.Store(heapBase, currentNameSymbolDisp, Reg.R0)
    buf.Load(Reg.R11, heapBase, nameTableBaseDisp)
    buf.Shl(Reg.R0, 4)
    buf.AddR(Reg.R11, Reg.R0)
    buf.Load32(Reg.R6, Reg.R11, nameEntryStringBitsOffset)

type private BindingError = BindingReferenceError | BindingTypeError | BindingSyntaxError

let private emitThrowBindingError (buf: B4Asm) kind =
    let intrinsic, name =
        match kind with
        | BindingReferenceError -> Js.QuoteLang.JsHeap.IteratorIntrinsic.errorReferencePrototype, "ReferenceError"
        | BindingTypeError -> Js.QuoteLang.JsHeap.IteratorIntrinsic.errorTypePrototype, "TypeError"
        | BindingSyntaxError -> Js.QuoteLang.JsHeap.IteratorIntrinsic.errorSyntaxPrototype, "SyntaxError"
    let intrinsicsOffset =
        Js.IR.RuntimeContextLayout.RuntimeContextHeapSlotsBase
        + Js.QuoteLang.JsHeap.RuntimeContextSlot.iteratorIntrinsics * 8L
    buf.Load32(Reg.R0, heapBase, (int32 (intrinsicsOffset - int64 contextSize)))
    buf.AddR(Reg.R0, heapBase)
    buf.Load32(Reg.R7, Reg.R0, int (Js.QuoteLang.TypedPtr.Offsets.ArrayData + intrinsic * 4L))
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitRootedRawBuiltinCall buf 0 1 "obj_create"
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    // ErrorRuntime's constructors set an own name; creating directly from the
    // captured prototype avoids consulting an author-replaced constructor.
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    emitConstantNameString buf name
    buf.Mov(Reg.R2, Reg.R6)
    emitConstantNameString buf "name"
    buf.Load(Reg.R7, evalSp, -8)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitRootedRawBuiltinCall buf 0 3 "obj_define_own_data_by_name"
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    buf.Sub(evalSp, 8)
    buf.Load(Reg.R0, evalSp, 0)
    emitThrowValueInRaxForWord buf

/// CurrentNameSymbol identifies the binding. Preserve the raw IC slot in R9
/// across the collecting helper; the returned cell itself is a live heap value.
let private emitGlobalLexicalCellLookup (buf: B4Asm) =
    buf.Push [Reg.R9]
    buf.Load32(Reg.R0, heapBase, currentNameSymbolDisp)
    buf.Load(Reg.R11, heapBase, nameTableBaseDisp)
    buf.Shl(Reg.R0, 4)
    buf.AddR(Reg.R11, Reg.R0)
    buf.Load32(Reg.R7, Reg.R11, nameEntryStringBitsOffset)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitRootedRawBuiltinCall buf 0 1 "baseline_global_lex_cell"
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    buf.Pop [Reg.R9]

let private emitReferenceErrorIfMissingGlobal (buf: B4Asm) =
    let jneValueFoundPatch = buf.Branch(C.cmpI Ne Reg.R0 (int Js.Value.Tagged.jsUndefined))

    // Undefined is a valid value for an existing global binding. Throw only
    // when the binding name is absent from globalThis/prototypes.
    buf.Load32(Reg.R0, heapBase, currentNameSymbolDisp)
    buf.Load(Reg.R11, heapBase, nameTableBaseDisp)
    buf.Shl(Reg.R0, 4)
    buf.AddR(Reg.R11, Reg.R0)
    buf.Load32(Reg.R7, Reg.R11, nameEntryStringBitsOffset)
    buf.Store(heapBase, runtimeScratchRoot3Disp, Reg.R7)
    buf.Load32(Reg.R6, heapBase, globalThisDisp)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitRootedRawBuiltinCall buf 0 2 "js_in"
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    let jneBindingExistsPatch = buf.Branch(C.cmpI Ne Reg.R0 (int Js.Value.Tagged.jsFalse))

    let refSymbol = getNameSymbol "referenceErrorObj"
    buf.MovImm(Reg.R0, int64 ((uint64 refSymbol)))
    buf.Store(heapBase, currentNameSymbolDisp, Reg.R0)
    buf.Load(Reg.R11, heapBase, nameTableBaseDisp)
    buf.Shl(Reg.R0, 4)
    buf.AddR(Reg.R11, Reg.R0)
    buf.Load32(Reg.R6, Reg.R11, nameEntryStringBitsOffset)
    buf.Load32(Reg.R7, heapBase, globalThisDisp)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitRootedRawBuiltinCall buf 0 2 "obj_get_by_name"
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    buf.Store(heapBase, runtimeScratchRoot4Disp, Reg.R0)
    let missingNameSymbol = getNameSymbol "missingGlobalName"
    buf.MovImm(Reg.R0, int64 ((uint64 missingNameSymbol)))
    buf.Load(Reg.R11, heapBase, nameTableBaseDisp)
    buf.Shl(Reg.R0, 4)
    buf.AddR(Reg.R11, Reg.R0)
    buf.Load32(Reg.R6, Reg.R11, nameEntryStringBitsOffset)
    buf.Load32(Reg.R7, heapBase, runtimeScratchRoot4Disp)
    buf.Load32(Reg.R2, heapBase, runtimeScratchRoot3Disp)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitRootedRawBuiltinCall buf 0 3 "obj_set_prop"
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    // The frames of the throw, for the pre-built error's `stack`
    // (FuncTable.lastEngineErrorFrames): a native call on an aligned stack.
    buf.Mov(Abi.arg 0, Reg.SP)
    emitNativeImportCall buf Js.Runtime.FuncTable.engineErrorFramesImportKey (Js.Runtime.FuncTable.engineErrorFramesCallbackPtr ())
    buf.Load32(Reg.R0, heapBase, runtimeScratchRoot4Disp)
    emitThrowValueInRaxForWord buf

    let bindingExistsPos = buf.Position
    buf.PatchTo(jneBindingExistsPatch, bindingExistsPos)
    buf.Zero(Reg.R0)
    buf.Store(heapBase, runtimeScratchRoot3Disp, Reg.R0)
    buf.MovImm(Reg.R0, int64 ((uint64 Js.Value.Tagged.jsUndefined)))

    let valueFoundPos = buf.Position
    buf.PatchTo(jneValueFoundPatch, valueFoundPos)

/// IC-aware global binding read core.  Call-stream layout:
///   <symbol_idx: 4 bytes> <ic_slot_addr: 8 bytes>
/// Fast path: load globalThis, compare its shape to the cached shape (slot+8),
/// require ProtoValidity==0 (own property), and read value at globalThis+ByteOffset.
/// Slow path: call ic_slow_get on globalThis to populate the IC; missing
/// bindings throw ReferenceError after a JIT-side `in` check unless this is the
/// `typeof` variant, where missing globals must produce undefined.
let private compileGlobalBindingReadICWordCore (throwIfMissing: bool) (jit: JitCompiler) =
    let buf = B4Asm.Word(true)
    let icSlowGetAddr = Js.IR.LowCodeGen.getICSlowPath()
    let objDynMapRefDisp = int32 Js.QuoteLang.TypedPtr.Offsets.ObjDynMapRef
    let dynMapCapacitySmiDisp = int32 Js.QuoteLang.TypedPtr.Offsets.DynMapCapacitySmi
    let dynMapBucketsDisp = int32 Js.QuoteLang.TypedPtr.Offsets.DynMapBuckets
    let arrayDataDisp = int Js.QuoteLang.TypedPtr.Offsets.ArrayData
    let dynMapTag = int32 Js.QuoteLang.TypedPtr.Offsets.DynMapTag
    let largeArrayLengthSentinel = int32 Js.QuoteLang.TypedPtr.Offsets.LargeArrayLengthSentinel
    if icSlowGetAddr = 0L then
        failwith "BaselineV4 global IC: ic_slow_get not yet compiled"

    // Inputs: RAX = symbol_idx, R9 = ic_slot_addr.
    // Skip global lexical cell hash probing and `currentNameSymbolDisp` store
    // when no global lexical declaration has been installed since this IC slot was
    // last verified against the lexical environment.
    buf.MovImm(Reg.R11, int64 ((uint64 (
#if RJS_COMPILER_WORKER
        globalLexicalEpochAddr ()
#else
        globalLexicalEpochAddr
#endif
    ))))
    buf.Load(Reg.R10, Reg.R11, 0)
    buf.Load(Reg.R1, Reg.R9, globalICVerifiedLexEpochOffset)
    let jeLexVerifiedPatch = buf.Branch(C.cmpR Eq Reg.R1 Reg.R10)

    buf.Store(heapBase, currentNameSymbolDisp, Reg.R0)
    emitGlobalLexicalCellLookup buf
    let noLexicalPatch = buf.Branch(C.cmpI Eq Reg.R0 (int Js.Value.Tagged.jsUndefined))
    buf.AddR(Reg.R0, heapBase)
    buf.Load32(Reg.R2, Reg.R0, (int32 Js.QuoteLang.TypedPtr.Offsets.ArrayData))
    let lexicalInitializedPatch = buf.Branch(C.cmpI Ge Reg.R2 (int32 (Js.Value.Tagged.mkSmi 2)))
    emitThrowBindingError buf BindingReferenceError
    buf.PatchHere(lexicalInitializedPatch)
    buf.Load32(Reg.R0, Reg.R0, (int32 Js.QuoteLang.TypedPtr.Offsets.ArrayData + 4))
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()
    buf.PatchHere(noLexicalPatch)
    buf.MovImm(Reg.R11, int64 ((uint64 (
#if RJS_COMPILER_WORKER
        globalLexicalEpochAddr ()
#else
        globalLexicalEpochAddr
#endif
    ))))
    buf.Load(Reg.R10, Reg.R11, 0)
    buf.Store(Reg.R9, globalICVerifiedLexEpochOffset, Reg.R10) // gc-store: native
    buf.Load32(Reg.R0, heapBase, currentNameSymbolDisp)
    buf.PatchHere(jeLexVerifiedPatch)

    // Load globalThis offset into RDI (needed on both fast path and ic_slow_get).
    buf.Load32(Reg.R7, heapBase, globalThisDisp)
    buf.Load32(Reg.R2, Reg.R9, (int32 icSlotEntryCountOffset))
    let jeEmptyGlobalICPatch = buf.Branch(C.isZero Reg.R2)
    buf.Mov(Reg.R8, Reg.R7)
    buf.AddR(Reg.R8, heapBase)
    // Shape ID at [R8+4] vs cached at [R9+8].  Entry0 may also be an
    // own dynamic-map entry; those are valid even after a global shape miss.
    buf.Load32(Reg.R1, Reg.R8, 4)
    buf.Load32(Reg.R2, Reg.R9, 8)
    let jeEntry0Patch = buf.Branch(C.cmpR32 Eq Reg.R1 Reg.R2)
    buf.Load32(Reg.R2, Reg.R9, 20)
    let jeDynMapShapeMissPatch = buf.Branch(C.cmpI Eq Reg.R2 ownDynMapICGuardId)
    let jmpShapeMissSlowPatch = buf.Jump()

    let entry0Pos = buf.Position
    buf.PatchTo(jeEntry0Patch, entry0Pos)
    // ProtoValidity at [R9+20] must be 0 (own shape property) or the
    // dynamic-map sentinel.
    buf.Load32(Reg.R2, Reg.R9, 20)
    let jeOwnShapePatch = buf.Branch(C.isZero Reg.R2)
    let jeDynMapPatch = buf.Branch(C.cmpI Eq Reg.R2 ownDynMapICGuardId)
    let jmpNotOwnSlowPatch = buf.Jump()

    // Fast hit: load value at props+(byteOffset-4), push to stack, return.
    let ownShapePos = buf.Position
    buf.PatchTo(jeOwnShapePatch, ownShapePos)
    buf.Load32(Reg.R2, Reg.R9, 16)
    buf.Load32(Reg.R0, Reg.R8, 8)
    buf.AddR(Reg.R0, heapBase)
    buf.Sub(Reg.R2, 4)
    buf.LoadX(W32, false, Reg.R0, Reg.R0, Reg.R2, 1, 0)
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()

    let dynMissPatches = ResizeArray<Site>()
    let dynHashProbePatches = ResizeArray<Site>()
    let accessorSlowPatches = ResizeArray<Site>()
    let dynMapPos = buf.Position
    buf.PatchTo(jeDynMapShapeMissPatch, dynMapPos)
    buf.PatchTo(jeDynMapPatch, dynMapPos)
    buf.Store(heapBase, currentNameSymbolDisp, Reg.R0)
    buf.Load32(Reg.R0, Reg.R8, objDynMapRefDisp)
    dynMissPatches.Add(buf.Branch(C.isZero Reg.R0))
    buf.Mov(Reg.R11, Reg.R0)
    buf.And(Reg.R11, 7)
    dynMissPatches.Add(buf.Branch(C.notZero Reg.R11))

    buf.AddR(Reg.R0, heapBase)                // RAX = dyn-map abs
    buf.Load32(Reg.R11, Reg.R0, 0)
    buf.And(Reg.R11, 0xFF)
    dynMissPatches.Add(buf.Branch(C.cmpI Ne Reg.R11 dynMapTag))

    buf.Load32(Reg.R2, Reg.R0, dynMapBucketsDisp)
    dynMissPatches.Add(buf.Branch(C.isZero Reg.R2))
    buf.Mov(Reg.R11, Reg.R2)
    buf.And(Reg.R11, 7)
    dynMissPatches.Add(buf.Branch(C.notZero Reg.R11))
    buf.AddR(Reg.R2, heapBase)                // RDX = bucket array abs

    buf.Load32(Reg.R11, Reg.R2, 0)
    buf.Mov(Reg.R10, Reg.R11)
    buf.And(Reg.R10, 0xFF)
    dynMissPatches.Add(buf.Branch(C.cmpI Ne Reg.R10 4))
    // Do NOT bail on the large-array sentinel: dyn-map entries sit at arrayDataDisp
    // for both small and large buckets (QuoteLang uses tailArr<JsArrayHeader>).

    buf.Load32(Reg.R10, Reg.R9, 12)          // cached key pointer
    buf.Load32(Reg.R1, Reg.R9, 16)          // cached bucket pair index
    buf.Load32(Reg.R11, Reg.R0, dynMapCapacitySmiDisp)
    buf.Shr(Reg.R11, 3)
    buf.Shl(Reg.R11, 1)
    dynHashProbePatches.Add(buf.Branch(C.cmpR Ge Reg.R1 Reg.R11))

    buf.LoadX(W32, false, Reg.R11, Reg.R2, Reg.R1, 4, arrayDataDisp)
    dynHashProbePatches.Add(buf.Branch(C.cmpR32 Ne Reg.R11 Reg.R10))
    emitDynMapReadAccessorGuard buf dynMissPatches accessorSlowPatches
    buf.Add(Reg.R1, 1)
    buf.LoadX(W32, false, Reg.R0, Reg.R2, Reg.R1, 4, arrayDataDisp)
    dynMissPatches.Add(buf.Branch(C.cmpI Eq Reg.R0 0x7))
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()

    let hashProbePos = buf.Position
    for patch in dynHashProbePatches do
        buf.PatchTo(patch, hashProbePos)
    buf.Load32(Reg.R0, Reg.R0, dynMapCapacitySmiDisp)
    buf.Shr(Reg.R0, 3)
    buf.Sub(Reg.R0, 1)                       // RAX = bucket mask
    buf.Load(Reg.R1, Reg.R9, Js.Runtime.Context.ICDataPropHashOffset)
    buf.AndR(Reg.R1, Reg.R0)                    // RCX = bucket index
    let probeLoopPos = buf.Position
    buf.Mov(Reg.R11, Reg.R1)
    buf.Shl(Reg.R11, 1)
    buf.LoadX(W32, false, Reg.R11, Reg.R2, Reg.R11, 4, arrayDataDisp)
    dynMissPatches.Add(buf.Branch(C.isZero Reg.R11))
    let jeHashKeyFoundPatch = buf.Branch(C.cmpR32 Eq Reg.R11 Reg.R10)
    buf.Add(Reg.R1, 1)
    buf.AndR(Reg.R1, Reg.R0)
    buf.JumpTo(probeLoopPos)
    let hashKeyFoundPos = buf.Position
    buf.PatchTo(jeHashKeyFoundPatch, hashKeyFoundPos)
    buf.Shl(Reg.R1, 1)                        // bucket -> pair index
    emitDynMapReadAccessorGuard buf dynMissPatches accessorSlowPatches
    buf.Mov(Reg.R11, Reg.R1)
    buf.Add(Reg.R11, 1)
    buf.LoadX(W32, false, Reg.R0, Reg.R2, Reg.R11, 4, arrayDataDisp)
    dynMissPatches.Add(buf.Branch(C.cmpI Eq Reg.R0 0x7))
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()

    // Slow path: resolve on globalThis in JIT code. Managed must not inspect
    // globalThis or return heap words from the side global store. Use the IC
    // slow path so own data globals populate the same shape/offset cache as
    // ordinary named reads; accessor globals still return the getter sentinel
    // and are invoked below.
    let slowSaveSymPos = buf.Position
    buf.PatchTo(jeEmptyGlobalICPatch, slowSaveSymPos)
    buf.PatchTo(jmpShapeMissSlowPatch, slowSaveSymPos)
    buf.PatchTo(jmpNotOwnSlowPatch, slowSaveSymPos)
    buf.Store(heapBase, currentNameSymbolDisp, Reg.R0)

    let slowPos = buf.Position
    for patch in dynMissPatches do
        buf.PatchTo(patch, slowPos)
    for patch in accessorSlowPatches do
        buf.PatchTo(patch, slowPos)
    // Reset EntryCount and State so ic_slow_get always refreshes entry0 instead
    // of spilling into entry3 (+56), which holds the verified lexical epoch.
    buf.Zero(Reg.R11)
    buf.Store(Reg.R9, icSlotEntryCountOffset, Reg.R11) // gc-store: native
    // Call ic_slow_get(obj=rdi, propHash=rsi, icSlotAddr=rdx). RDI is still
    // the globalThis offset loaded above; CurrentNameSymbol was set before
    // falling through here.
    buf.Load(Reg.R6, Reg.R9, Js.Runtime.Context.ICDataPropHashOffset)
    buf.Mov(Reg.R2, Reg.R9)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitPushValueStackRootFrame buf 0
    emitCallWithStackArgs buf [ Reg.R7; Reg.R6; Reg.R2 ] (fun () -> emitRawCallNativeAddr buf icSlowGetAddr)
    buf.Mov32(Reg.R0, Reg.R0)
    emitPopRootDescriptor buf
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    emitInvokeAccessorGetterIfNeeded buf 0
    if throwIfMissing then
        emitReferenceErrorIfMissingGlobal buf
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()
    writePerfMappedBuffer jit "b4_compileGlobalBindingReadICWordCore" buf

let private compileGlobalBindingReadICWord (jit: JitCompiler) =
    compileGlobalBindingReadICWordCore true jit

let private compileGlobalBindingTypeofReadICWord (jit: JitCompiler) =
    compileGlobalBindingReadICWordCore false jit

/// IC-aware global named write.  Call-stream layout:
///   <symbol_idx: 4 bytes> <ic_slot_addr: 8 bytes>
/// Fast path: load globalThis, shape-check vs cached, ProtoValidity==0, then
/// store the popped value into globalThis at the cached byteOffset.
/// Slow path: fall through to the standard baseline_named_set behavior.
let private compileGlobalNamedWriteICWord (jit: JitCompiler) =
    let buf = B4Asm.Word(true)

    // Inputs: RAX = symbol_idx, R9 = ic_slot_addr.
    buf.MovImm(Reg.R11, int64 ((uint64 (
#if RJS_COMPILER_WORKER
        globalLexicalEpochAddr ()
#else
        globalLexicalEpochAddr
#endif
    ))))
    buf.Load(Reg.R10, Reg.R11, 0)
    buf.Load(Reg.R1, Reg.R9, globalICVerifiedLexEpochOffset)
    let jeLexVerifiedPatch = buf.Branch(C.cmpR Eq Reg.R1 Reg.R10)

    buf.Store(heapBase, currentNameSymbolDisp, Reg.R0)
    emitGlobalLexicalCellLookup buf
    let noLexicalPatch = buf.Branch(C.cmpI Eq Reg.R0 (int Js.Value.Tagged.jsUndefined))
    buf.Mov(Reg.R7, Reg.R0)
    buf.Load(Reg.R6, evalSp, -8)
    buf.Zero(Reg.R2)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitRootedRawBuiltinCall buf 0 3 "baseline_global_lex_store"
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    let notTdzPatch = buf.Branch(C.cmpI Ne Reg.R0 0)
    emitThrowBindingError buf BindingReferenceError
    buf.PatchHere(notTdzPatch)
    let notConstPatch = buf.Branch(C.cmpI Ne Reg.R0 1)
    emitThrowBindingError buf BindingTypeError
    buf.PatchHere(notConstPatch)
    buf.Return()
    buf.PatchHere(noLexicalPatch)
    buf.MovImm(Reg.R11, int64 ((uint64 (
#if RJS_COMPILER_WORKER
        globalLexicalEpochAddr ()
#else
        globalLexicalEpochAddr
#endif
    ))))
    buf.Load(Reg.R10, Reg.R11, 0)
    buf.Store(Reg.R9, globalICVerifiedLexEpochOffset, Reg.R10) // gc-store: native
    buf.Load32(Reg.R0, heapBase, currentNameSymbolDisp)
    buf.PatchHere(jeLexVerifiedPatch)

    // Pop the assigned value off the JS stack into RDX.
    buf.Sub(evalSp, 8)
    buf.Load(Reg.R2, evalSp, 0)

    // Load globalThis offset into RDI, absolute into R8.
    buf.Load32(Reg.R7, heapBase, globalThisDisp)
    buf.Mov(Reg.R8, Reg.R7)
    buf.AddR(Reg.R8, heapBase)
    // Shape check.
    buf.Load32(Reg.R1, Reg.R8, 4)
    buf.Load32(Reg.R11, Reg.R9, 8)
    let jneShapeMissPatch = buf.Branch(C.cmpR32 Ne Reg.R1 Reg.R11)
    // ProtoValidity == 0 (own property).
    buf.Load32(Reg.R11, Reg.R9, 20)
    let jneNotOwnPatch = buf.Branch(C.notZero Reg.R11)
    emitInvalidateShapeValidityCell buf
    // Hit: store value at props+(byteOffset-4).
    buf.Load32(Reg.R11, Reg.R9, 16)
    buf.Load32(Reg.R0, Reg.R8, 8)
    buf.AddR(Reg.R0, heapBase)
    buf.Sub(Reg.R11, 4)
    buf.StoreX(W32, Reg.R0, Reg.R11, 1, 0, Reg.R2)
    buf.AddR(Reg.R0, Reg.R11)
    Js.IR.HeapCodegen.Barrier.emit buf.Asm Reg.R0 Reg.R2 Reg.R11
    // Push value as the assignment result.
    buf.Store(evalSp, 0, Reg.R2)
    buf.Add(evalSp, 8)
    buf.Return()

    // Slow path: the generic global named write, using the same
    // value-on-stack convention.
    let slowPos = buf.Position
    buf.PatchTo(jneShapeMissPatch, slowPos)
    buf.PatchTo(jneNotOwnPatch, slowPos)
    // Put value back on stack so baseline_named_set sees it.
    buf.Store(evalSp, 0, Reg.R2)
    buf.Add(evalSp, 8)
    // Name-table lookup using symbol_idx (RAX).
    buf.Store(heapBase, currentNameSymbolDisp, Reg.R0)
    buf.Load(Reg.R11, heapBase, nameTableBaseDisp)
    buf.Shl(Reg.R0, 4)
    buf.AddR(Reg.R11, Reg.R0)
    buf.Load32(Reg.R6, Reg.R11, nameEntryStringBitsOffset)
    buf.Sub(evalSp, 8)
    buf.Load32(Reg.R7, heapBase, globalThisDisp)
    buf.Load(Reg.R2, evalSp, 0)
    buf.MovImm(Reg.R0, int64 ((uint64 Js.Runtime.Builtins.computedKeyWriteFlagAddr)))
    buf.Zero(Reg.R1)
    buf.Store(Reg.R0, 0, Reg.R1)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitRootedRawBuiltinCall buf 8 3 "baseline_named_set"
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    buf.Load(Reg.R0, evalSp, 0)
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()
    writePerfMappedBuffer jit "b4_compileGlobalNamedWriteICWord" buf

/// Delete an unqualified global binding: a declarative binding is never
/// deletable; otherwise delete the global object's own property.
let private compileGlobalBindingDeleteWord (jit: JitCompiler) =
    // Input: RAX = symbol_idx.
    let buf = B4Asm.Word(true)
    buf.Store(heapBase, currentNameSymbolDisp, Reg.R0)
    emitGlobalLexicalCellLookup buf
    let noLexical = buf.Branch(C.cmpI Eq Reg.R0 (int Js.Value.Tagged.jsUndefined))
    buf.MovImm(Reg.R0, int64 ((uint64 Js.Value.Tagged.jsFalse)))
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()
    buf.PatchHere(noLexical)
    buf.Load32(Reg.R0, heapBase, currentNameSymbolDisp)
    buf.Load(Reg.R11, heapBase, nameTableBaseDisp)
    buf.Shl(Reg.R0, 4)
    buf.AddR(Reg.R11, Reg.R0)
    buf.Load32(Reg.R6, Reg.R11, nameEntryStringBitsOffset)
    buf.Load32(Reg.R7, heapBase, globalThisDisp)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitRootedRawBuiltinCall buf 0 2 "reflect_delete_property"
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()
    writePerfMappedBuffer jit "b4_global_binding_delete" buf

let private compileGlobalVarDeclareWord (jit: JitCompiler) =
    // Input: RAX = symbol_idx.
    let buf = B4Asm.Word(true)
    buf.Store(heapBase, currentNameSymbolDisp, Reg.R0)
    buf.Load(Reg.R11, heapBase, nameTableBaseDisp)
    buf.Shl(Reg.R0, 4)
    buf.AddR(Reg.R11, Reg.R0)
    buf.Load32(Reg.R7, Reg.R11, nameEntryStringBitsOffset)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    // CreateGlobalVarBinding: absent -> undefined, not configurable (the runtime decides).
    emitRootedRawBuiltinCall buf 0 1 "baseline_global_var_create"
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    buf.Return()
    writePerfMappedBuffer jit "b4_compileGlobalVarDeclareWord" buf

/// mode 0/1 validate var/lexical, 2/3/4 install var/let/const, 5
/// rejects a conflict found between declarations in the same script.
let private compileGlobalDeclarationWord (jit: JitCompiler) mode =
    // Input: RAX = symbol_idx.
    let buf = B4Asm.Word(true)
    if mode = 5 then
        emitThrowBindingError buf BindingSyntaxError
    else
        if mode >= 3 then
            buf.Store(heapBase, currentNameSymbolDisp, Reg.R0)
        buf.Load(Reg.R11, heapBase, nameTableBaseDisp)
        buf.Shl(Reg.R0, 4)
        buf.AddR(Reg.R11, Reg.R0)
        buf.Load32(Reg.R7, Reg.R11, nameEntryStringBitsOffset)
        buf.MovImm(Reg.R6, int64 ((uint64 (if mode < 2 then mode else mode - 2))))
        buf.Store(heapBase, allocPtrDisp, allocPtr)
        emitRootedRawBuiltinCall buf 0 2
            (if mode < 2 then "baseline_global_decl_check" else "baseline_global_decl_install")
        buf.Load(allocPtr, heapBase, allocPtrDisp)
        if mode >= 3 then
            buf.Load32(Abi.arg 0, heapBase, currentNameSymbolDisp)
            emitNativeImportCall buf globalLexicalEpochBumpImportKey (globalLexicalEpochBumpCallbackPtr ())
        if mode < 2 then
            let validPatch = buf.Branch(C.isZero Reg.R0)
            emitThrowBindingError buf BindingSyntaxError
            buf.PatchHere(validPatch)
        buf.Return()
    writePerfMappedBuffer jit (sprintf "b4_global_declaration_%d" mode) buf

/// Initialize the pre-created global lexical cell from the top value.
let private compileGlobalLexicalInitWord (jit: JitCompiler) =
    // Input: RAX = symbol_idx.
    let buf = B4Asm.Word(true)
    buf.Store(heapBase, currentNameSymbolDisp, Reg.R0)
    emitGlobalLexicalCellLookup buf
    let cellFound = buf.Branch(C.cmpI Ne Reg.R0 (int Js.Value.Tagged.jsUndefined))
    emitThrowBindingError buf BindingReferenceError
    buf.PatchHere(cellFound)
    buf.Mov(Reg.R7, Reg.R0)
    buf.Load(Reg.R6, evalSp, -8)
    buf.MovImm(Reg.R2, int64 (1UL))
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitRootedRawBuiltinCall buf 0 3 "baseline_global_lex_store"
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    let stored = buf.Branch(C.cmpI Eq Reg.R0 2)
    emitThrowBindingError buf BindingTypeError
    buf.PatchHere(stored)
    buf.Return()
    writePerfMappedBuffer jit "b4_global_lexical_init" buf

/// IC-aware named-write word. Uses the emitted site's IC slot. Fast path
/// requires:
///   - obj is a heap object
///   - obj's shape matches the cached shape (slot+8)
///   - ProtoValidity (slot+20) == 0 (own property)
/// On hit, stores the value directly into obj[ByteOffset].  On miss, falls
/// through to baseline_named_set, then populate the IC only if the semantic
/// setter left an own writable data property on the receiver.  Call-stream layout:
///   <symbol_idx: 4 bytes>
///   <ic_slot_addr: 8 bytes>
let private compileNamedWriteICWord (jit: JitCompiler) (strict: bool) =
    let setBuiltin = if strict then "baseline_named_set_strict" else "baseline_named_set"
    let buf = B4Asm.Word(true)
    let ownDynMapICGuardId = int32 Js.Runtime.Context.ICGuardSentinel.OwnDynMapEntry
    let writeTransitionICFlag = int32 Js.Runtime.Context.ICGuardSentinel.WriteTransitionFlag
    let writeTransitionCellMask = int32 Js.Runtime.Context.ICGuardSentinel.WriteTransitionCellMask
    let propsArrayTag = int32 Js.QuoteLang.TypedPtr.Offsets.PropsArrayTag
    let entryShapeOffset entry = int32 icSlotShapeIdOffset + entry * icSlotEntrySize
    let entryByteOffset entry = int32 icSlotByteOffsetOffset + entry * icSlotEntrySize
    let entryProtoOffset entry = int32 icSlotProtoValidityOffset + entry * icSlotEntrySize
    let emitClearComputedWriteState () =
        buf.Zero(Reg.R1)
        buf.MovImm(Reg.R0, int64 ((uint64 Js.Runtime.Builtins.computedKeyWriteFlagAddr)))
        buf.Store(Reg.R0, 0, Reg.R1)

    // --- Inputs: RAX = symbol_idx, R9 = ic_slot_addr ---
    // Keep RAX intact along all guard/bailout paths until after all fast-path
    // checks pass or slowPos runs.

    // --- Pop obj and value from the value stack. ---
    buf.Sub(evalSp, 16)
    buf.Load(Reg.R7, evalSp, 0)           // obj
    buf.Load(Reg.R2, evalSp, 8)           // value

    // --- Tag check: only heap objects ---
    buf.Mov(Reg.R1, Reg.R7)
    buf.And(Reg.R1, 7)
    let jneNonHeapPatch = buf.Branch(C.notZero Reg.R1)

    // --- Convert to abs, follow forwarding headers (tag 7), then ensure this is an ordinary object.
    buf.Mov(Reg.R8, Reg.R7)
    buf.AddR(Reg.R8, heapBase)                // R8 = abs(obj)
    let fwdLoopPos = buf.Position
    buf.Load32(Reg.R1, Reg.R8, 0)
    buf.Mov(Reg.R11, Reg.R1)
    buf.And(Reg.R11, 0xFF)
    let jneNotForwardedPatch = buf.Branch(C.cmpI Ne Reg.R11 7)
    buf.Load32s(Reg.R11, Reg.R8, 4)
    buf.Mov(Reg.R7, Reg.R11)
    buf.Mov(Reg.R8, Reg.R11)
    buf.AddR(Reg.R8, heapBase)
    buf.JumpTo(fwdLoopPos)
    buf.PatchHere(jneNotForwardedPatch)
    let jneNonOrdinaryHeapPatch = buf.Branch(C.cmpI Ne Reg.R11 2)
    buf.Load32(Reg.R1, Reg.R8, 4)          // RCX = obj shape ID
    let jeProxyPatch = buf.Branch(C.cmpI Eq Reg.R1 (int Js.Object.Shape.registry.ProxyShape.Id))

    // --- EntryCount check (ESI = EntryCount) ---
    let missOrdinaryPatches = ResizeArray<Site>()
    buf.Load32(Reg.R6, Reg.R9, (int32 icSlotEntryCountOffset))
    missOrdinaryPatches.Add(buf.Branch(C.isZero Reg.R6))

    let jmpOwnShapeStorePatches = ResizeArray<Site>()

    // --- Entry 0: own shape, own dyn-map, or WriteTransition ---
    buf.Load32(Reg.R10, Reg.R9, (entryShapeOffset 0))
    let jneEntry0ShapePatch = buf.Branch(C.cmpR32 Ne Reg.R1 Reg.R10)
    buf.Load32(Reg.R11, Reg.R9, (entryProtoOffset 0))
    let jeEntry0OwnShapePatch = buf.Branch(C.isZero Reg.R11)
    let jeOwnDynMapPatch = buf.Branch(C.cmpI Eq Reg.R11 ownDynMapICGuardId)
    buf.Mov(Reg.R10, Reg.R11)
    buf.And(Reg.R10, writeTransitionICFlag)
    let jeWriteTransitionPatch = buf.Branch(C.notZero Reg.R10)

    // --- Entry 0 low shape missed: check if Entry 0 is a WriteTransition matching newShapeId (upper 32 bits) ---
    let jneEntry0ShapePos = buf.Position
    buf.PatchTo(jneEntry0ShapePatch, jneEntry0ShapePos)
    buf.Load32(Reg.R11, Reg.R9, (entryProtoOffset 0))
    buf.And(Reg.R11, writeTransitionICFlag)
    let jeNotWriteTransEntry0Patch = buf.Branch(C.isZero Reg.R11)
    buf.Load32(Reg.R10, Reg.R9, (entryShapeOffset 0 + 4))
    missOrdinaryPatches.Add(buf.Branch(C.cmpR32 Ne Reg.R1 Reg.R10))
    buf.Load32(Reg.R6, Reg.R9, (entryByteOffset 0))
    buf.Shl(Reg.R6, 2)
    buf.Add(Reg.R6, 8)
    jmpOwnShapeStorePatches.Add(buf.Jump())

    // --- Entry 1..3: polymorphic own-shape hits ---
    let entry1SearchPos = buf.Position
    buf.PatchTo(jeNotWriteTransEntry0Patch, entry1SearchPos)
    let entryHitPatches = ResizeArray<int * Site>()
    for entry in 1 .. 3 do
        missOrdinaryPatches.Add(buf.Branch(C.cmpI Le Reg.R6 entry))
        buf.Load32(Reg.R10, Reg.R9, (entryShapeOffset entry))
        let jneShape = buf.Branch(C.cmpR32 Ne Reg.R1 Reg.R10)
        buf.Load32(Reg.R11, Reg.R9, (entryProtoOffset entry))
        entryHitPatches.Add(entry, buf.Branch(C.isZero Reg.R11))
        buf.PatchHere(jneShape)

    missOrdinaryPatches.Add(buf.Jump())

    // --- Hit (Entry 0..3 own-shape): store value to props + (byteOffset - 4). ---
    // Note: save byteOffset in RSI before emitInvalidateShapeValidityCell (clobbers R10, R11).
    let entry0OwnPos = buf.Position
    buf.PatchTo(jeEntry0OwnShapePatch, entry0OwnPos)
    buf.Load32(Reg.R6, Reg.R9, (entryByteOffset 0))
    jmpOwnShapeStorePatches.Add(buf.Jump())
    for idx = 0 to entryHitPatches.Count - 1 do
        let entry, patch = entryHitPatches.[idx]
        buf.PatchHere(patch)
        buf.Load32(Reg.R6, Reg.R9, (entryByteOffset entry))
        if idx < entryHitPatches.Count - 1 then
            jmpOwnShapeStorePatches.Add(buf.Jump())
    let ownShapeHitPos = buf.Position
    for p in jmpOwnShapeStorePatches do
        buf.PatchTo(p, ownShapeHitPos)
    buf.Load32(Reg.R10, Reg.R8, 8)          // Props ref
    missOrdinaryPatches.Add(buf.Branch(C.isZero Reg.R10))
    buf.AddR(Reg.R10, heapBase)             // props abs
    buf.Mov(Reg.R11, Reg.R6)                // old object byteOffset = 8 + slot*4
    buf.Sub(Reg.R11, 4)                     // props slot offset = 4 + slot*4
    buf.LoadX(W32, false, Reg.R10, Reg.R10, Reg.R11, 1, 0)
    missOrdinaryPatches.Add(buf.Branch(C.cmpI Eq Reg.R10 7))
    emitInvalidateShapeValidityCell buf
    buf.Load32(Reg.R0, Reg.R8, 8)          // Props ref
    buf.AddR(Reg.R0, heapBase)               // props abs
    buf.Mov(Reg.R11, Reg.R6)               // old object byteOffset = 8 + slot*4
    buf.Sub(Reg.R11, 4)                      // props slot offset = 4 + slot*4
    let ownShapeStoreTailPos = buf.Position
    buf.StoreX(W32, Reg.R0, Reg.R11, 1, 0, Reg.R2)
    buf.AddR(Reg.R0, Reg.R11)
    Js.IR.HeapCodegen.Barrier.emit buf.Asm Reg.R0 Reg.R2 Reg.R11
    // Push value as the assignment result.
    buf.Store(evalSp, 0, Reg.R2)
    buf.Add(evalSp, 8)
    buf.Return()

    // --- Adding-property WriteTransition fast path (Entry 0) ---
    // R8=objAbs, RCX=oldShapeId, RDX=value, R9=icSlotAddr, R11=ProtoValidity.
    // Keep RAX (symbol_idx) and RCX (oldShapeId) preserved across bailouts!
    let writeTransitionPos = buf.Position
    buf.PatchTo(jeWriteTransitionPatch, writeTransitionPos)
    buf.Load32(Reg.R10, Reg.R8, (int Js.QuoteLang.TypedPtr.Offsets.ObjDynMapRef))
    missOrdinaryPatches.Add(buf.Branch(C.notZero Reg.R10))
    buf.Load32(Reg.R7, Reg.R8, 8)          // Props ref
    missOrdinaryPatches.Add(buf.Branch(C.isZero Reg.R7))
    buf.Mov(Reg.R10, Reg.R7)
    buf.And(Reg.R10, 7)
    missOrdinaryPatches.Add(buf.Branch(C.notZero Reg.R10))
    buf.AddR(Reg.R7, heapBase)               // RDI = propsAbs
    buf.Load32(Reg.R6, Reg.R7, 0)         // ESI = propsHeader
    buf.Mov(Reg.R10, Reg.R6)
    buf.And(Reg.R10, 0xFF)
    missOrdinaryPatches.Add(buf.Branch(C.cmpI Ne Reg.R10 propsArrayTag))
    buf.Load32(Reg.R10, Reg.R7, 4)         // props[0] = __proto__
    buf.Load32(Reg.R11, Reg.R9, 24)
    missOrdinaryPatches.Add(buf.Branch(C.cmpR32 Ne Reg.R10 Reg.R11))
    // Reload ProtoValidity (R11) & validate validity cell
    buf.Load32(Reg.R11, Reg.R9, (entryProtoOffset 0))
    buf.And(Reg.R11, writeTransitionCellMask)
    buf.Load(Reg.R10, heapBase, validityCellBaseDisp)
    buf.LoadX(W32, false, Reg.R10, Reg.R10, Reg.R11, 1, 0)
    missOrdinaryPatches.Add(buf.Branch(C.isZero Reg.R10))
    // Capacity check: propsCap = (ESI >>> 16) & 0xFFFF
    buf.Shr(Reg.R6, 16)
    buf.And(Reg.R6, 0xFFFF)
    missOrdinaryPatches.Add(buf.Branch(C.cmpI Eq Reg.R6 0xFFFF))
    buf.Load32(Reg.R10, Reg.R9, (entryByteOffset 0)) // slotIdx
    missOrdinaryPatches.Add(buf.Branch(C.cmpR32 Ge Reg.R10 Reg.R6))
    // Commit WriteTransition (no bailouts below)
    emitInvalidateShapeValidityCell buf
    buf.Load32(Reg.R0, Reg.R9, 12)         // upper 32 bits of Entry0.ShapeId = newShapeId
    buf.Store32(Reg.R8, 4, Reg.R0)          // gc-store: shapeId (non-ref)
    buf.Mov(Reg.R0, Reg.R7)                    // RAX = propsAbs
    buf.Load32(Reg.R11, Reg.R9, (entryByteOffset 0)) // slotIdx
    buf.Shl(Reg.R11, 2)
    buf.Add(Reg.R11, 4)                           // props slot offset = 4 + slotIdx * 4
    buf.JumpTo(ownShapeStoreTailPos)

    // --- Own dynamic-map hit: validate the cached bucket and descriptor flags,
    // then store through a barrier-aware helper. On miss, resume the semantic
    // setter with the rooted receiver/value reloaded from the value stack.
    let ownDynMapHitPos = buf.Position
    buf.PatchTo(jeOwnDynMapPatch, ownDynMapHitPos)
    buf.Load32(Reg.R1, Reg.R8, (int Js.QuoteLang.TypedPtr.Offsets.ObjDynMapRef))
    let jeDynMapZeroSkipPatch = buf.Branch(C.isZero Reg.R1)
    buf.AdjustSp(-16)
    buf.Store(Reg.SP, 0, Reg.R9)
    buf.Store(Reg.SP, 8, Reg.R0)
    buf.Mov(Reg.R6, Reg.R9)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitRootedRawBuiltinCall buf 16 3 "ic_try_set_own_dynmap"
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    let jeDynMapMissPatch = buf.Branch(C.isZero Reg.R0)
    buf.AdjustSp(16)
    buf.Load(Reg.R0, evalSp, 8)
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()

    let dynMapMissPos = buf.Position
    buf.PatchTo(jeDynMapMissPatch, dynMapMissPos)
    buf.Load(Reg.R9, Reg.SP, 0)
    buf.Load(Reg.R0, Reg.SP, 8)
    buf.AdjustSp(16)
    buf.Zero(Reg.R10)
    let jmpDynMapMissSlowPatch = buf.Jump()

    // --- Slow path: call baseline_named_set just like the non-IC word. ---
    let slowNonOrdinaryPos = buf.Position
    buf.PatchTo(jneNonHeapPatch, slowNonOrdinaryPos)
    buf.PatchTo(jneNonOrdinaryHeapPatch, slowNonOrdinaryPos)
    buf.PatchTo(jeProxyPatch, slowNonOrdinaryPos)
    buf.PatchTo(jeDynMapZeroSkipPatch, slowNonOrdinaryPos)
    buf.Zero(Reg.R10)
    let jmpSlowCallSetupFromNonOrd = buf.Jump()

    let slowOrdinaryPos = buf.Position
    buf.PatchAllTo(missOrdinaryPatches, slowOrdinaryPos)
    buf.Mov(Reg.R10, Reg.R1)                    // oldShapeId

    let slowCallSetupPos = buf.Position
    buf.PatchTo(jmpSlowCallSetupFromNonOrd, slowCallSetupPos)
    buf.PatchTo(jmpDynMapMissSlowPatch, slowCallSetupPos)

    // Reload receiver & value cleanly (WriteTransition checks may clobber RDI/RSI)
    buf.Load(Reg.R7, evalSp, 0)
    buf.Load(Reg.R2, evalSp, 8)

    // Load name_str from name table for the builtin call.
    buf.Store(heapBase, currentNameSymbolDisp, Reg.R0)
    buf.Load(Reg.R11, heapBase, nameTableBaseDisp)
    buf.Shl(Reg.R0, 4)
    buf.AddR(Reg.R11, Reg.R0)
    buf.Load32(Reg.R6, Reg.R11, nameEntryStringBitsOffset)

    // Keep the IC arena address and oldShapeId across raw runtime calls.
    buf.AdjustSp(-16)
    buf.Store(Reg.SP, 0, Reg.R9)
    buf.Store(Reg.SP, 8, Reg.R10)
    buf.Zero(Reg.R1)
    buf.MovImm(Reg.R0, int64 ((uint64 Js.Runtime.Builtins.computedKeyWriteFlagAddr)))
    buf.Store(Reg.R0, 0, Reg.R1)

    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitRootedRawBuiltinCall buf 16 3 setBuiltin
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    emitClearComputedWriteState()

    // Populate write IC when state < 3 (uninit / mono / poly; 3 = locked/mega).
    buf.Load(Reg.R9, Reg.SP, 0)
    buf.Load32(Reg.R11, Reg.R9, (int32 icSlotStateOffset))
    let jgeSkipPopulatePatch = buf.Branch(C.cmpI Ge Reg.R11 3)
    buf.Load(Reg.R7, evalSp, 0)
    buf.Mov(Reg.R6, Reg.R9)
    buf.Load(Reg.R2, Reg.SP, 8)
    emitRootedRawBuiltinCall buf 16 3 "ic_populate_own_data"
    let skipPopulatePos = buf.Position
    buf.PatchTo(jgeSkipPopulatePatch, skipPopulatePos)
    buf.AdjustSp(16)

    buf.Load(Reg.R0, evalSp, 8)
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()

    writePerfMappedBuffer jit "b4_compileNamedWriteICWord" buf

let private compilePropertyDeleteKeyWord (jit: JitCompiler) =
    let buf = B4Asm.Word(true)
    buf.Sub(evalSp, 16)
    buf.Load(Reg.R7, evalSp, 0)
    buf.Load(Reg.R6, evalSp, 8)
    // `delete` on undefined / null is a TypeError (as in compilePropertyWriteWordCore).
    let jeUndefinedReceiverPatch = buf.Branch(C.cmpI Eq Reg.R7 (int32 Js.Value.Tagged.jsUndefined))
    let jeNullReceiverPatch = buf.Branch(C.cmpI Eq Reg.R7 (int32 Js.Value.Tagged.jsNull))
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    // The shared deletion builtin checks configurability and also updates
    // global var bookkeeping after a successful own-property deletion.
    emitRootedRawBuiltinCall buf 16 2 "reflect_delete_property"
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()

    let throwPos = buf.Position
    buf.PatchTo(jeUndefinedReceiverPatch, throwPos)
    buf.PatchTo(jeNullReceiverPatch, throwPos)
    buf.Zero(Reg.R1)
    buf.MovImm(Reg.R2, int64 (Js.IR.LowCodeGen.typeErrorDiagPropHashAddr))
    buf.Store(Reg.R2, 0, Reg.R1)
    buf.MovImm(Reg.R2, int64 (Js.IR.LowCodeGen.typeErrorDiagCallSiteAddr))
    buf.Store(Reg.R2, 0, Reg.R1)
    buf.MovImm(Reg.R2, int64 (Js.IR.LowCodeGen.typeErrorDiagReasonAddr))
    buf.MovImm(Reg.R1, int64 (6UL))
    buf.Store(Reg.R2, 0, Reg.R1)
    buf.MovImm(Reg.R2, int64 (Js.IR.LowCodeGen.typeErrorDiagAuxAddr))
    buf.Store(Reg.R2, 0, Reg.R7)
    emitCallWithStackArgs buf [ Reg.R7 ] (fun () -> buf.MovAddr(Reg.R0, Js.IR.LowCodeGen.getTypeErrorThrow()); buf.CallReg(Reg.R0))
    buf.MovImm(Reg.R0, int64 ((uint64 Js.Value.Tagged.jsUndefined)))
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()
    writePerfMappedBuffer jit "b4_compilePropertyDeleteKeyWord" buf

let private getPropertyDeleteKeyWord jit =
    if wordPropertyDeleteKeyAddr = 0L then
        wordPropertyDeleteKeyAddr <- compilePropertyDeleteKeyWord jit
    wordPropertyDeleteKeyAddr

// R8 points at a checked runtime string. Decimal element keys must go through
// value-key dispatch, not the own-property cache: a typed array can detach.
// The runtime helper decides whether the entire key is a valid element index.
let private routePotentialElementString (buf: B4Asm) (generic: ResizeArray<Site>) =
    buf.Load32(Reg.R1, Reg.R8, 0)
    buf.Shr(Reg.R1, 8)
    let empty = buf.Branch(C.isZero Reg.R1)
    buf.Load32(Reg.R1, Reg.R8, 4)
    buf.And(Reg.R1, 0xffff)
    buf.Sub(Reg.R1, (int '0'))
    let below = buf.Branch(C.cmpI Lt Reg.R1 0)
    generic.Add(buf.Branch(C.cmpI Lt Reg.R1 10))
    buf.PatchHere(empty)
    buf.PatchHere(below)

/// Resolve a TypedArray receiver's backing width-1 BytesBlock via the shared
/// runtime HiddenSlotIC (entries typedArrayIcBase + 0..4).
/// Assumes R8 = abs(obj) with heap tag 2 (JsObject) verified. Preserves RSI
/// (Smi key) and RDX (write value); never clobbers R12/R13/R14/RBP/RSP.
/// On success: R10 = abs(BytesBlock), R9 = byteOffset >= 0, R8 = byteLength,
/// RCX = element info ((kind << 4) | width); RAX/R11/RDI free scratch.
/// On any IC miss, non-TypedArray object, forwarding header, or detached/legacy
/// backing, appends jump patches to `slowPatches`.
let private emitResolveTypedArrayBytesBlock (buf: B4Asm) (slowPatches: System.Collections.Generic.List<Site>) =

    // obj.Hidden -> storageHdr (heap tag 2, non-zero shapeId)
    buf.Load32(Reg.R0, Reg.R8, 16)
    slowPatches.Add(buf.Branch(C.isZero Reg.R0))
    buf.Mov(Reg.R9, Reg.R0)
    buf.And(Reg.R9, 7)
    slowPatches.Add(buf.Branch(C.notZero Reg.R9))
    buf.Mov(Reg.R9, Reg.R0)
    buf.AddR(Reg.R9, heapBase)
    buf.Load32(Reg.R0, Reg.R9, 0)
    buf.And(Reg.R0, 0xFF)
    slowPatches.Add(buf.Branch(C.cmpI Ne Reg.R0 2))
    buf.Load32(Reg.R11, Reg.R9, 4)
    slowPatches.Add(buf.Branch(C.isZero Reg.R11))

    // R10 = &HiddenSlotICEntries[typedArrayIcBase]
    buf.Load(Reg.R10, heapBase, hiddenSlotICEntriesBaseDisp)
    buf.Add(Reg.R10, typedArrayIcByteOffset)

    // Verify CachedShapeId for entries 0 (+0), 1 (+24), 2 (+48), 4 (+96)
    buf.Load(Reg.R0, Reg.R10, 0)
    slowPatches.Add(buf.Branch(C.cmpR Ne Reg.R0 Reg.R11))
    buf.Load(Reg.R0, Reg.R10, 24)
    slowPatches.Add(buf.Branch(C.cmpR Ne Reg.R0 Reg.R11))
    buf.Load(Reg.R0, Reg.R10, 48)
    slowPatches.Add(buf.Branch(C.cmpR Ne Reg.R0 Reg.R11))
    buf.Load(Reg.R0, Reg.R10, 96)
    slowPatches.Add(buf.Branch(C.cmpR Ne Reg.R0 Reg.R11))

    // storageHdr.Props -> propsArr (heap tag 8 = PropsArrayTag)
    buf.Load32(Reg.R0, Reg.R9, 8)
    slowPatches.Add(buf.Branch(C.isZero Reg.R0))
    buf.Mov(Reg.R9, Reg.R0)
    buf.And(Reg.R9, 7)
    slowPatches.Add(buf.Branch(C.notZero Reg.R9))
    buf.Mov(Reg.R9, Reg.R0)
    buf.AddR(Reg.R9, heapBase)
    buf.Load32(Reg.R0, Reg.R9, 0)
    buf.And(Reg.R0, 0xFF)
    slowPatches.Add(buf.Branch(C.cmpI Ne Reg.R0 8))

    // Slot 0: typedArrayElementInfo -> RCX = (kind << 4) | width
    buf.Load(Reg.R11, Reg.R10, 16)
    buf.LoadX(W32, false, Reg.R1, Reg.R9, Reg.R11, 4, 4)
    buf.Mov(Reg.R0, Reg.R1)
    buf.And(Reg.R0, 7)
    slowPatches.Add(buf.Branch(C.cmpI Ne Reg.R0 1))
    buf.Sext32(Reg.R1, Reg.R1)
    buf.Sar(Reg.R1, 3)

    // Slot 1: typedArrayByteLength -> R8 = byteLength
    buf.Load(Reg.R11, Reg.R10, 40)
    buf.LoadX(W32, false, Reg.R8, Reg.R9, Reg.R11, 4, 4)
    buf.Mov(Reg.R0, Reg.R8)
    buf.And(Reg.R0, 7)
    slowPatches.Add(buf.Branch(C.cmpI Ne Reg.R0 1))
    buf.Sext32(Reg.R8, Reg.R8)
    buf.Sar(Reg.R8, 3)

    // Slot 2: typedArrayBuffer -> RDI = buffer offset
    buf.Load(Reg.R11, Reg.R10, 64)
    buf.LoadX(W32, false, Reg.R7, Reg.R9, Reg.R11, 4, 4)
    slowPatches.Add(buf.Branch(C.isZero Reg.R7))
    buf.Mov(Reg.R0, Reg.R7)
    buf.And(Reg.R0, 7)
    slowPatches.Add(buf.Branch(C.notZero Reg.R0))

    // Slot 4: typedArrayByteOffset -> R9 = byteOffset (>= 0)
    buf.Load(Reg.R11, Reg.R10, 112)
    buf.LoadX(W32, false, Reg.R9, Reg.R9, Reg.R11, 4, 4)
    buf.Mov(Reg.R0, Reg.R9)
    buf.And(Reg.R0, 7)
    slowPatches.Add(buf.Branch(C.cmpI Ne Reg.R0 1))
    buf.Sext32(Reg.R9, Reg.R9)
    buf.Sar(Reg.R9, 3)
    slowPatches.Add(buf.Branch(C.cmpI Lt Reg.R9 0))

    // Follow buffer -> buffer.Hidden -> arrayBufferData (IC entry 3 at +72/+88)
    buf.AddR(Reg.R7, heapBase)
    buf.Load32(Reg.R0, Reg.R7, 0)
    buf.And(Reg.R0, 0xFF)
    slowPatches.Add(buf.Branch(C.cmpI Ne Reg.R0 2))
    buf.Load32(Reg.R11, Reg.R7, 16)
    slowPatches.Add(buf.Branch(C.isZero Reg.R11))
    buf.Mov(Reg.R0, Reg.R11)
    buf.And(Reg.R0, 7)
    slowPatches.Add(buf.Branch(C.notZero Reg.R0))
    buf.Mov(Reg.R7, Reg.R11)
    buf.AddR(Reg.R7, heapBase)
    buf.Load32(Reg.R0, Reg.R7, 0)
    buf.And(Reg.R0, 0xFF)
    slowPatches.Add(buf.Branch(C.cmpI Ne Reg.R0 2))
    buf.Load32(Reg.R11, Reg.R7, 4)
    slowPatches.Add(buf.Branch(C.isZero Reg.R11))
    buf.Load(Reg.R0, Reg.R10, 72)
    slowPatches.Add(buf.Branch(C.cmpR Ne Reg.R0 Reg.R11))
    buf.Load32(Reg.R0, Reg.R7, 8)
    slowPatches.Add(buf.Branch(C.isZero Reg.R0))
    buf.Mov(Reg.R11, Reg.R0)
    buf.And(Reg.R11, 7)
    slowPatches.Add(buf.Branch(C.notZero Reg.R11))
    buf.Mov(Reg.R7, Reg.R0)
    buf.AddR(Reg.R7, heapBase)
    buf.Load32(Reg.R0, Reg.R7, 0)
    buf.And(Reg.R0, 0xFF)
    slowPatches.Add(buf.Branch(C.cmpI Ne Reg.R0 8))
    buf.Load(Reg.R11, Reg.R10, 88)
    buf.LoadX(W32, false, Reg.R0, Reg.R7, Reg.R11, 4, 4)
    slowPatches.Add(buf.Branch(C.isZero Reg.R0))
    buf.Mov(Reg.R11, Reg.R0)
    buf.And(Reg.R11, 7)
    slowPatches.Add(buf.Branch(C.notZero Reg.R11))
    buf.Mov(Reg.R10, Reg.R0)
    buf.AddR(Reg.R10, heapBase)
    buf.Load32(Reg.R0, Reg.R10, 0)
    buf.And(Reg.R0, 0xFFFF)
    slowPatches.Add(buf.Branch(C.cmpI Ne Reg.R0 0x010D))

/// Direct-mapped 8-entry cache for TypedArray element accesses.
/// Assumes R8 = abs(obj) with heap tag 2 verified and RDI = live 32-bit receiverOffset.
/// Preserves RSI and RDX. On success: R10 = abs(BytesBlock)+8+byteOffset, RCX = elemInfo,
/// R8 = validByteLimit = min(viewByteLength, max(0, blockLen - byteOffset)).
/// Cache epoch bumps on GC, Wasm memory.grow, host-chain attach, and world restore/reset.
let private emitResolveTypedArrayCached (buf: B4Asm) (slowPatches: System.Collections.Generic.List<Site>) =
    buf.Mov32(Reg.R7, Reg.R7)
    buf.Mov(Reg.R11, Reg.R7)
    buf.Shl(Reg.R11, 2)
    buf.And(Reg.R11, 0xE0)
    buf.MovImm(Reg.R10, int64 (uint64 (Js.Runtime.Builtins.typedArrayFastCacheBase + 64L)))
    buf.AddR(Reg.R11, Reg.R10)
    buf.MovImm(Reg.R10, int64 (uint64 Js.Runtime.Builtins.typedArrayCacheEpochAddr))
    buf.Load(Reg.R0, Reg.R10, 0)
    buf.Shl(Reg.R0, 32)
    buf.OrR(Reg.R0, Reg.R7)
    buf.Load(Reg.R1, Reg.R11, 0)
    let jneCacheMiss = buf.Branch(C.cmpR Ne Reg.R0 Reg.R1)
    // Hit: load dataBasePtr, elemInfo, validByteLimit directly.
    buf.Load(Reg.R10, Reg.R11, 8)
    buf.Load32(Reg.R1, Reg.R11, 16)
    buf.Load32(Reg.R8, Reg.R11, 20)
    let jmpResolved = buf.Jump()
    // Miss: resolve via HiddenSlotIC while preserving R11 (entry) and RDI (receiverOffset).
    buf.PatchHere(jneCacheMiss)
    let missSlowPatches = System.Collections.Generic.List<Site>()
    buf.Push [Reg.R11; Reg.R7]
    emitResolveTypedArrayBytesBlock buf missSlowPatches
    buf.Pop [Reg.R11; Reg.R7]
    buf.Load32(Reg.R0, Reg.R10, 4)        // RAX = blockLen
    slowPatches.Add(buf.Branch(C.cmpR Lt Reg.R0 Reg.R9))
    buf.SubR(Reg.R0, Reg.R9)                    // RAX = avail = blockLen - byteOffset
    let jleUseViewLen = buf.Branch(C.cmpR Le Reg.R8 Reg.R0)
    buf.Mov(Reg.R8, Reg.R0)
    buf.PatchHere(jleUseViewLen)
    buf.AddR(Reg.R10, Reg.R9)
    buf.Add(Reg.R10, 8)                          // R10 = abs(BytesBlock) + 8 + byteOffset
    buf.MovImm(Reg.R9, int64 (uint64 Js.Runtime.Builtins.typedArrayCacheEpochAddr))
    buf.Load(Reg.R0, Reg.R9, 0)
    buf.Shl(Reg.R0, 32)
    buf.OrR(Reg.R0, Reg.R7)
    buf.Store(Reg.R11, 8, Reg.R10)
    buf.Store32(Reg.R11, 16, Reg.R1)
    buf.Store32(Reg.R11, 20, Reg.R8)
    buf.Store(Reg.R11, 0, Reg.R0)
    let jmpMissDone = buf.Jump()
    let missBailPos = buf.Position
    buf.PatchAllTo(missSlowPatches, missBailPos)
    buf.Pop [Reg.R11; Reg.R7]
    slowPatches.Add(buf.Jump())
    buf.PatchHere(jmpMissDone)
    buf.PatchHere(jmpResolved)

let private compilePropertyReadWordCore (jit: JitCompiler) (depth: int) =
    // Inputs: depth=0 -> [R13-16]=recv, [R13-8]=key, RDX=icSlotAddr;
    //         depth=1 -> [R13-16]=recv, RAX=key, R9=icSlotAddr;
    //         depth>=2 -> RDX=recv, RAX=key, R9=icSlotAddr.
    let buf = B4Asm.Word(true)
    if depth = 0 then
        buf.Sub(evalSp, 16)
        buf.Load(Reg.R7, evalSp, 0)
        buf.Load(Reg.R6, evalSp, 8)
    elif depth = 1 then
        buf.Load(Reg.R7, evalSp, -16)
        buf.Mov(Reg.R6, Reg.R0)
        buf.Mov(Reg.R2, Reg.R9)
    else
        buf.Mov(Reg.R7, Reg.R2)
        buf.Mov(Reg.R6, Reg.R0)
        buf.Mov(Reg.R2, Reg.R9)

    let emitReadFastReturn () =
        if depth > 0 then
            // Result stays cached in RAX; R13 shrinks from Base+16 to Base+8 (depth=1).
            buf.Sub(evalSp, 8)
        else
            buf.Store(evalSp, 0, Reg.R0)
            buf.Add(evalSp, 8)
        buf.Return()

    // --- Inline array-element fast path: arr[smi] where arr is a heap
    // Array. Bails to the generic obj_get_by_val on anything else.
    let slowPatches = System.Collections.Generic.List<Site>()
    let emitReturnLoadedArrayElement () =
        // Match the visible hole part of arr_get semantics without probing the
        // heap header of every object-valued element on the hot path.
        let jneNotHolePatch = buf.Branch(C.cmpI Ne Reg.R0 7)
        buf.MovImm32(Reg.R0, (uint32 Js.Value.Tagged.jsUndefined))
        buf.PatchHere(jneNotHolePatch)
        emitReadFastReturn ()

    // obj must be heap (low 3 bits 000)
    buf.Mov(Reg.R0, Reg.R7)
    buf.And(Reg.R0, 7)
    slowPatches.Add(buf.Branch(C.notZero Reg.R0))
    // key must be Smi (low 3 bits 001)
    buf.Mov(Reg.R0, Reg.R6)
    buf.And(Reg.R0, 7)
    slowPatches.Add(buf.Branch(C.cmpI Ne Reg.R0 1))
    // abs(obj) in R8, header in ECX
    buf.Mov(Reg.R8, Reg.R7)
    buf.AddR(Reg.R8, heapBase)
    // Follow forwarding headers (heap tag 7): arrays grown via push relocate and
    // leave a forwarding header at the old location; without this arr[i] on such
    // an array bails to the generic obj_get_by_val (~13x slower). See
    // compileNamedReadICWord. Leaves RAX = live heap tag, RCX = live header,
    // R8 = abs(live), RDI = live offset.
    let fwdLoopPos = buf.Position
    buf.Load32(Reg.R1, Reg.R8, 0)
    buf.Mov(Reg.R0, Reg.R1)
    buf.And(Reg.R0, 0xFF)
    let jneNotForwardedPatch = buf.Branch(C.cmpI Ne Reg.R0 7)
    buf.Load32s(Reg.R11, Reg.R8, 4)        //
    buf.Mov(Reg.R7, Reg.R11)
    buf.Mov(Reg.R8, Reg.R11)
    buf.AddR(Reg.R8, heapBase)
    buf.JumpTo(fwdLoopPos)
    buf.PatchHere(jneNotForwardedPatch)
    // header low byte = heap tag; 4 = Array, 2 = Object (TypedArray fast path)
    let jneNotArrayRead = buf.Branch(C.cmpI Ne Reg.R0 4)
    // length = (header >> 16) & 0xFFFF
    buf.Shr(Reg.R1, 16)
    buf.And(Reg.R1, 0xFFFF)
    // 0xFFFF sentinel = large array (flat layout has a map ref before
    // LargeArrayData); jump to the inline large fast path below.
    let jeLargeRead = buf.Branch(C.cmpI Eq Reg.R1 0xFFFF)
    // --- Small array fast path (elements @ +8). ---
    // idx = rsi >> 3 (signed)
    buf.Mov(Reg.R0, Reg.R6)
    buf.Sar(Reg.R0, 3)
    // negative index → slow
    slowPatches.Add(buf.Branch(C.cmpI Lt Reg.R0 0))
    // out of bounds → slow
    slowPatches.Add(buf.Branch(C.cmpR Ge Reg.R0 Reg.R1))
    // load element at R8 + RAX*4 + 8 (32-bit, zero-extends)
    buf.LoadX(W32, false, Reg.R0, Reg.R8, Reg.R0, 4, 8)
    emitReturnLoadedArrayElement ()
    // --- Large array inline fast path (struct-derived offsets). ---
    buf.PatchHere(jeLargeRead)
    buf.Load32(Reg.R1, Reg.R8, (int Js.QuoteLang.TypedPtr.Offsets.LargeArrayLength))  // RCX = len32
    buf.Mov(Reg.R0, Reg.R6)
    buf.Sar(Reg.R0, 3)                      // idx
    slowPatches.Add(buf.Branch(C.cmpI Lt Reg.R0 0))
    slowPatches.Add(buf.Branch(C.cmpR Ge Reg.R0 Reg.R1))
    buf.LoadX(W32, false, Reg.R0, Reg.R8, Reg.R0, 4, int Js.QuoteLang.TypedPtr.Offsets.LargeArrayData)
    emitReturnLoadedArrayElement ()

    // --- String inline fast path (heap tag 1, non-negative Smi index < length, ASCII < 128) ---
    buf.PatchHere(jneNotArrayRead)
    let jneNotStringRead = buf.Branch(C.cmpI Ne Reg.R0 1)
    buf.Shr(Reg.R1, 8)
    buf.Mov(Reg.R0, Reg.R6)
    buf.Sext32(Reg.R0, Reg.R0)
    buf.Sar(Reg.R0, 3)
    slowPatches.Add(buf.Branch(C.cmpI Lt Reg.R0 0))
    slowPatches.Add(buf.Branch(C.cmpR Ge Reg.R0 Reg.R1))
    buf.LoadX(W16, false, Reg.R1, Reg.R8, Reg.R0, 2, int Js.QuoteLang.TypedPtr.Offsets.StringData)
    slowPatches.Add(buf.Branch(C.cmpI Ge Reg.R1 128))
    buf.Lea(Reg.R10, allocPtr, 16)
    buf.Load(Reg.R11, heapBase, allocEndDisp)
    slowPatches.Add(buf.Branch(C.cmpR Gt Reg.R10 Reg.R11))
    buf.Mov(Reg.R0, allocPtr)
    buf.SubR(Reg.R0, heapBase)
    buf.MovImm32(Reg.R10, 0x101u)
    buf.Store32(allocPtr, 0, Reg.R10)  // gc-store: fresh 1-char string header
    buf.Store32(allocPtr, 4, Reg.R1)   // gc-store: fresh UTF-16 code unit + 0 pad
    buf.Add(allocPtr, 8)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitReadFastReturn ()

    // --- TypedArray inline fast path (heap tag 2 -> TypedArrayFastCache) ---
    buf.PatchHere(jneNotStringRead)
    slowPatches.Add(buf.Branch(C.cmpI Ne Reg.R0 2))
    emitResolveTypedArrayCached buf slowPatches
    buf.Mov(Reg.R0, Reg.R6)
    buf.Sext32(Reg.R0, Reg.R0)
    buf.Sar(Reg.R0, 3)
    // Width 4 fast path: Uint32 (info=4) or Int32 (info=20)
    let jeTaReadW4 = buf.Branch(C.cmpI Eq Reg.R1 4)
    let jeTaReadW4S = buf.Branch(C.cmpI Eq Reg.R1 20)
    // Width 1 fast path: Uint8 (1), Int8 (17), Uint8Clamped (33)
    let jeTaReadW1U = buf.Branch(C.cmpI Eq Reg.R1 1)
    let jeTaReadW1U2 = buf.Branch(C.cmpI Eq Reg.R1 33)
    slowPatches.Add(buf.Branch(C.cmpI Ne Reg.R1 17))
    // Width 1 common bounds + address -> R10 = dataBasePtr + idx
    let taReadW1Common = buf.Position
    buf.PatchTo(jeTaReadW1U, taReadW1Common)
    buf.PatchTo(jeTaReadW1U2, taReadW1Common)
    slowPatches.Add(buf.Branch(C.cmpR GeU Reg.R0 Reg.R8))
    buf.AddR(Reg.R10, Reg.R0)
    let jeTaReadInt8 = buf.Branch(C.cmpI Eq Reg.R1 17)
    buf.Load8(Reg.R0, Reg.R10, 0)
    buf.Shl(Reg.R0, 3)
    buf.Or(Reg.R0, 1)
    emitReadFastReturn ()
    buf.PatchHere(jeTaReadInt8)
    buf.Load8s(Reg.R0, Reg.R10, 0)
    buf.Shl(Reg.R0, 3)
    buf.Or(Reg.R0, 1)
    emitReadFastReturn ()
    // Width 4 common bounds + address -> R10 = dataBasePtr + idx*4
    let taReadW4Common = buf.Position
    buf.PatchTo(jeTaReadW4, taReadW4Common)
    buf.PatchTo(jeTaReadW4S, taReadW4Common)
    buf.Mov(Reg.R11, Reg.R8)
    buf.Shr(Reg.R11, 2)
    slowPatches.Add(buf.Branch(C.cmpR GeU Reg.R0 Reg.R11))
    buf.Shl(Reg.R0, 2)
    buf.AddR(Reg.R10, Reg.R0)
    let jeTaReadInt32 = buf.Branch(C.cmpI Eq Reg.R1 20)
    buf.Load32(Reg.R0, Reg.R10, 0)
    slowPatches.Add(buf.Branch(C.cmpI Ge Reg.R0 0x10000000))
    buf.Shl(Reg.R0, 3)
    buf.Or(Reg.R0, 1)
    emitReadFastReturn ()
    buf.PatchHere(jeTaReadInt32)
    buf.Load32s(Reg.R0, Reg.R10, 0)
    slowPatches.Add(buf.Branch(C.cmpI Ge Reg.R0 0x10000000))
    slowPatches.Add(buf.Branch(C.cmpI Lt Reg.R0 (-0x10000000)))
    buf.Shl(Reg.R0, 3)
    buf.Or(Reg.R0, 1)
    emitReadFastReturn ()

    // --- Slow path: generic obj_get_by_val. ---
    let slowPos = buf.Position
    buf.PatchAllTo(slowPatches, slowPos)
    if depth > 0 then
        buf.Sub(evalSp, 16)
        buf.Store(evalSp, 0, Reg.R7)
        buf.Store(evalSp, 8, Reg.R6)
    else
        buf.Load(Reg.R7, evalSp, 0)
        buf.Load(Reg.R6, evalSp, 8)

    // RequireObjectCoercible: `undefined[key]` / `null[key]` throw a TypeError, as the
    // named read words do. (They used to read as undefined here.)
    let jeUndefinedReceiverPatch = buf.Branch(C.cmpI Eq Reg.R7 (int32 Js.Value.Tagged.jsUndefined))
    let jeNullReceiverPatch = buf.Branch(C.cmpI Eq Reg.R7 (int32 Js.Value.Tagged.jsNull))

    let genericGetPatches = System.Collections.Generic.List<Site>()

    // String-key dynamic reads should share the named-read path so Proxy
    // accessors/traps are invoked for obj["dash-case"] just like obj.camelCase.
    buf.Mov(Reg.R0, Reg.R6)
    buf.And(Reg.R0, 7)
    genericGetPatches.Add(buf.Branch(C.notZero Reg.R0))
    genericGetPatches.Add(buf.Branch(C.isZero Reg.R6))
    buf.Mov(Reg.R8, Reg.R6)
    buf.AddR(Reg.R8, heapBase)
    buf.Load32(Reg.R1, Reg.R8, 0)
    buf.And(Reg.R1, 0xFF)
    genericGetPatches.Add(buf.Branch(C.cmpI Ne Reg.R1 1))
    routePotentialElementString buf genericGetPatches
    // A Proxy cannot use the computed own-data cache. Route it through the
    // value-key semantic helper, which resolves the current handler per read.
    genericGetPatches.Add(buf.Branch(C.isZero Reg.R7))
    buf.Mov(Reg.R0, Reg.R7)
    buf.And(Reg.R0, 7)
    genericGetPatches.Add(buf.Branch(C.notZero Reg.R0))
    buf.Mov(Reg.R8, Reg.R7)
    buf.AddR(Reg.R8, heapBase)
    let computedReceiverFwdPos = buf.Position
    buf.Load32(Reg.R1, Reg.R8, 0)
    buf.And(Reg.R1, 0xFF)
    let jneComputedReceiverLivePatch = buf.Branch(C.cmpI Ne Reg.R1 7)
    buf.Load32(Reg.R8, Reg.R8, 4)
    buf.AddR(Reg.R8, heapBase)
    buf.JumpTo(computedReceiverFwdPos)
    buf.PatchHere(jneComputedReceiverLivePatch)

    let computedBuiltinPatches = System.Collections.Generic.List<Site>()
    computedBuiltinPatches.Add(buf.Branch(C.cmpI Ne Reg.R1 2))
    buf.Load32(Reg.R1, Reg.R8, 4)
    genericGetPatches.Add(buf.Branch(C.cmpI Eq Reg.R1 (int Js.Object.Shape.registry.ProxyShape.Id)))

    // Inline ComputedOwnShape IC fast path: Entry0..3 match (ProtoValidity == ComputedOwnShape,
    // ShapeId_lo32 == objShapeId, ShapeId_hi32 == keyStr). Preserves R7, R6, R2 on miss.
    buf.Mov32(Reg.R9, Reg.R6)
    buf.Shl(Reg.R9, 32)
    buf.OrR(Reg.R9, Reg.R1)
    buf.Load32(Reg.R10, Reg.R2, int32 icSlotEntryCountOffset)
    computedBuiltinPatches.Add(buf.Branch(C.cmpI Le Reg.R10 0))
    computedBuiltinPatches.Add(buf.Branch(C.cmpI Gt Reg.R10 4))
    let computedShapeReadHitPatches = System.Collections.Generic.List<Site>()
    for entry = 0 to 3 do
        if entry > 0 then
            computedBuiltinPatches.Add(buf.Branch(C.cmpI Le Reg.R10 entry))
        buf.Load32(Reg.R11, Reg.R2, int32 icSlotProtoValidityOffset + entry * icSlotEntrySize)
        let jneProto = buf.Branch(C.cmpI Ne Reg.R11 computedOwnShapeICGuardId)
        buf.Load(Reg.R11, Reg.R2, int32 icSlotShapeIdOffset + entry * icSlotEntrySize)
        let jneKeyShape = buf.Branch(C.cmpR Ne Reg.R11 Reg.R9)
        buf.Load32(Reg.R11, Reg.R2, int32 icSlotByteOffsetOffset + entry * icSlotEntrySize)
        computedShapeReadHitPatches.Add(buf.Jump())
        buf.PatchHere(jneProto)
        buf.PatchHere(jneKeyShape)
    computedBuiltinPatches.Add(buf.Jump())

    let computedShapeReadHitPos = buf.Position
    buf.PatchAllTo(computedShapeReadHitPatches, computedShapeReadHitPos)
    buf.Load32(Reg.R10, Reg.R8, 8)
    computedBuiltinPatches.Add(buf.Branch(C.isZero Reg.R10))
    buf.AddR(Reg.R10, heapBase)
    buf.Sub(Reg.R11, 4)
    buf.LoadX(W32, false, Reg.R0, Reg.R10, Reg.R11, 1, 0)
    computedBuiltinPatches.Add(buf.Branch(C.cmpI Eq Reg.R0 7))
    let computedShapeReadDonePatch = buf.Jump()

    let computedBuiltinCallPos = buf.Position
    buf.PatchAllTo(computedBuiltinPatches, computedBuiltinCallPos)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitRootedRawBuiltinCall buf 16 3 "computed_string_dynmap_get_ic"
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    emitInvokeAccessorGetterIfNeeded buf 16
    let namedGetDonePatch = buf.Jump()

    let genericGetPos = buf.Position
    buf.PatchAllTo(genericGetPatches, genericGetPos)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    // The value-key runtime wrapper performs ToPropertyKey, and dispatches
    // Proxy receivers without caching the returned trap value.
    emitRootedRawBuiltinCall buf 16 2 "obj_get_by_val"
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    emitInvokeAccessorGetterIfNeeded buf 16

    let getDonePos = buf.Position
    buf.PatchTo(namedGetDonePatch, getDonePos)
    buf.PatchTo(computedShapeReadDonePatch, getDonePos)
    if depth = 0 then
        buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()

    // --- TypeError path for undefined / null receivers. ---
    let throwPos = buf.Position
    buf.PatchTo(jeUndefinedReceiverPatch, throwPos)
    buf.PatchTo(jeNullReceiverPatch, throwPos)
    buf.Zero(Reg.R1)
    buf.MovImm(Reg.R2, int64 (Js.IR.LowCodeGen.typeErrorDiagPropHashAddr))
    buf.Store(Reg.R2, 0, Reg.R1)
    buf.MovImm(Reg.R2, int64 (Js.IR.LowCodeGen.typeErrorDiagCallSiteAddr))
    buf.Store(Reg.R2, 0, Reg.R1)
    buf.MovImm(Reg.R2, int64 (Js.IR.LowCodeGen.typeErrorDiagReasonAddr))
    buf.MovImm(Reg.R1, int64 (6UL))
    buf.Store(Reg.R2, 0, Reg.R1)
    buf.MovImm(Reg.R2, int64 (Js.IR.LowCodeGen.typeErrorDiagAuxAddr))
    buf.Store(Reg.R2, 0, Reg.R7)
    emitCallWithStackArgs buf [ Reg.R7 ] (fun () -> buf.MovAddr(Reg.R0, Js.IR.LowCodeGen.getTypeErrorThrow()); buf.CallReg(Reg.R0))
    buf.MovImm(Reg.R0, int64 ((uint64 Js.Value.Tagged.jsUndefined)))
    if depth = 0 then
        buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()
    writePerfMappedBuffer jit "b4_compilePropertyReadWord" buf

let private compilePropertyReadWord (jit: JitCompiler) =
    compilePropertyReadWordCore jit 0

let private compileMethodValueReadWord (jit: JitCompiler) =
    // Inputs: R2 = icSlotAddr, [evalSp-16] = recv, [evalSp-8] = key.
    let buf = B4Asm.Word(true)
    let emitResultWithReceiver () =
        buf.Load(Reg.R7, evalSp, -16)
        buf.Store(evalSp, -16, Reg.R0)
        buf.Store(evalSp, -8, Reg.R7)
        buf.Return()

    buf.Load(Reg.R7, evalSp, -16)
    buf.Load(Reg.R6, evalSp, -8)

    let genericMethodGetPatches = System.Collections.Generic.List<Site>()
    let namedMethodSlowPatches = System.Collections.Generic.List<Site>()

    buf.Mov(Reg.R0, Reg.R6)
    buf.And(Reg.R0, 7)
    genericMethodGetPatches.Add(buf.Branch(C.notZero Reg.R0))
    genericMethodGetPatches.Add(buf.Branch(C.isZero Reg.R6))
    buf.Mov(Reg.R8, Reg.R6)
    buf.AddR(Reg.R8, heapBase)
    buf.Load32(Reg.R1, Reg.R8, 0)
    buf.And(Reg.R1, 0xFF)
    genericMethodGetPatches.Add(buf.Branch(C.cmpI Ne Reg.R1 1))
    routePotentialElementString buf namedMethodSlowPatches

    // Ordinary non-Proxy receiver check (following forwarding tag-7).
    namedMethodSlowPatches.Add(buf.Branch(C.isZero Reg.R7))
    buf.Mov(Reg.R0, Reg.R7)
    buf.And(Reg.R0, 7)
    namedMethodSlowPatches.Add(buf.Branch(C.notZero Reg.R0))
    buf.Mov(Reg.R8, Reg.R7)
    buf.AddR(Reg.R8, heapBase)
    let fwdLoopPos = buf.Position
    buf.Load32(Reg.R1, Reg.R8, 0)
    buf.And(Reg.R1, 0xFF)
    let jneLiveRecvPatch = buf.Branch(C.cmpI Ne Reg.R1 7)
    buf.Load32(Reg.R8, Reg.R8, 4)
    buf.AddR(Reg.R8, heapBase)
    buf.JumpTo(fwdLoopPos)
    buf.PatchHere(jneLiveRecvPatch)

    let computedBuiltinPatches = System.Collections.Generic.List<Site>()
    computedBuiltinPatches.Add(buf.Branch(C.cmpI Ne Reg.R1 2))
    buf.Load32(Reg.R1, Reg.R8, 4)
    namedMethodSlowPatches.Add(buf.Branch(C.cmpI Eq Reg.R1 (int Js.Object.Shape.registry.ProxyShape.Id)))

    // Inline ComputedOwnShape IC fast path: Entry0..3 match (ProtoValidity == ComputedOwnShape,
    // ShapeId_lo32 == objShapeId, ShapeId_hi32 == keyStr). Preserves R7, R6, R2 on miss.
    buf.Mov32(Reg.R9, Reg.R6)
    buf.Shl(Reg.R9, 32)
    buf.OrR(Reg.R9, Reg.R1)
    buf.Load32(Reg.R10, Reg.R2, int32 icSlotEntryCountOffset)
    computedBuiltinPatches.Add(buf.Branch(C.cmpI Le Reg.R10 0))
    computedBuiltinPatches.Add(buf.Branch(C.cmpI Gt Reg.R10 4))
    let computedShapeReadHitPatches = System.Collections.Generic.List<Site>()
    for entry = 0 to 3 do
        if entry > 0 then
            computedBuiltinPatches.Add(buf.Branch(C.cmpI Le Reg.R10 entry))
        buf.Load32(Reg.R11, Reg.R2, int32 icSlotProtoValidityOffset + entry * icSlotEntrySize)
        let jneProto = buf.Branch(C.cmpI Ne Reg.R11 computedOwnShapeICGuardId)
        buf.Load(Reg.R11, Reg.R2, int32 icSlotShapeIdOffset + entry * icSlotEntrySize)
        let jneKeyShape = buf.Branch(C.cmpR Ne Reg.R11 Reg.R9)
        buf.Load32(Reg.R11, Reg.R2, int32 icSlotByteOffsetOffset + entry * icSlotEntrySize)
        computedShapeReadHitPatches.Add(buf.Jump())
        buf.PatchHere(jneProto)
        buf.PatchHere(jneKeyShape)
    computedBuiltinPatches.Add(buf.Jump())

    let computedShapeReadHitPos = buf.Position
    buf.PatchAllTo(computedShapeReadHitPatches, computedShapeReadHitPos)
    buf.Load32(Reg.R10, Reg.R8, 8)
    computedBuiltinPatches.Add(buf.Branch(C.isZero Reg.R10))
    buf.AddR(Reg.R10, heapBase)
    buf.Sub(Reg.R11, 4)
    buf.LoadX(W32, false, Reg.R0, Reg.R10, Reg.R11, 1, 0)
    computedBuiltinPatches.Add(buf.Branch(C.cmpI Eq Reg.R0 7))
    emitResultWithReceiver ()

    let computedBuiltinCallPos = buf.Position
    buf.PatchAllTo(computedBuiltinPatches, computedBuiltinCallPos)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitRootedRawBuiltinCall buf 0 3 "computed_string_dynmap_get_ic"
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    emitInvokeAccessorGetterIfNeeded buf 0
    let computedMethodGetDonePatch = buf.Jump()

    let namedMethodSlowPos = buf.Position
    buf.PatchAllHere(namedMethodSlowPatches)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitRootedRawBuiltinCall buf 0 2 "baseline_named_get"
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    let namedMethodGetDonePatch = buf.Jump()

    let genericMethodGetPos = buf.Position
    buf.PatchAllTo(genericMethodGetPatches, genericMethodGetPos)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    // obj_get_by_val can collect (a character string, a number-to-string key): root the frame.
    emitRootedRawBuiltinCall buf 0 2 "obj_get_by_val"
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    emitInvokeAccessorGetterIfNeeded buf 0

    let methodGetDonePos = buf.Position
    buf.PatchTo(computedMethodGetDonePatch, methodGetDonePos)
    buf.PatchTo(namedMethodGetDonePatch, methodGetDonePos)
    emitResultWithReceiver ()
    writePerfMappedBuffer jit "b4_compileMethodValueReadWord" buf

let private compilePropertyWriteWordCore (jit: JitCompiler) (computedStringIC: bool) (strict: bool) (depth: int) (voidResult: bool) =
    let namedSetBuiltin = if strict then "baseline_named_set_strict" else "baseline_named_set"
    let byValSetBuiltin = if strict then "obj_set_by_val_strict" else "obj_set_by_val"
    let _ = computedStringIC
    // Inputs: R9 = icSlotAddr (when computedStringIC);
    //         depth=0 -> [R13-24]=recv, [R13-16]=key, [R13-8]=val;
    //         depth=1 -> [R13-24]=recv, [R13-16]=key, RAX=val;
    //         depth>=2 -> [R13-24]=recv, RDX=key, RAX=val.
    let buf = B4Asm.Word(true)
    if depth = 0 then
        buf.Sub(evalSp, 24)
        buf.Load(Reg.R7, evalSp, 0)
        buf.Load(Reg.R6, evalSp, 8)
        buf.Load(Reg.R2, evalSp, 16)
    elif depth = 1 then
        buf.Load(Reg.R7, evalSp, -24)
        buf.Load(Reg.R6, evalSp, -16)
        buf.Mov(Reg.R2, Reg.R0)
    else
        // NOS (key) is in RDX, TOS (val) is in RAX -> move RSI<-RDX BEFORE overwriting RDX<-RAX!
        buf.Load(Reg.R7, evalSp, -24)
        buf.Mov(Reg.R6, Reg.R2)
        buf.Mov(Reg.R2, Reg.R0)

    let emitWriteFastReturn () =
        if voidResult then
            if depth > 0 then
                buf.Sub(evalSp, 24)
        else
            if depth > 0 then
                buf.Mov(Reg.R0, Reg.R2)
                buf.Sub(evalSp, 16)
            else
                buf.Store(evalSp, 0, Reg.R2)
                buf.Add(evalSp, 8)
        buf.Return()

    let emitWriteSlowReturnFromValSlot () =
        if not voidResult then
            buf.Load(Reg.R0, evalSp, 16)
            if depth = 0 then
                buf.Store(evalSp, 0, Reg.R0)
            buf.Add(evalSp, 8)
        buf.Return()

    // RequireObjectCoercible: `undefined[key] = v` / `null[key] = v` throw a TypeError,
    // as the computed read and the named write do. (The write used to be dropped.)
    let jeUndefinedReceiverPatch = buf.Branch(C.cmpI Eq Reg.R7 (int32 Js.Value.Tagged.jsUndefined))
    let jeNullReceiverPatch = buf.Branch(C.cmpI Eq Reg.R7 (int32 Js.Value.Tagged.jsNull))

    // --- Inline array-element-write fast path. ---
    let slowPatches = System.Collections.Generic.List<Site>()
    buf.Mov(Reg.R0, Reg.R7)
    buf.And(Reg.R0, 7)
    slowPatches.Add(buf.Branch(C.notZero Reg.R0))
    buf.Mov(Reg.R0, Reg.R6)
    buf.And(Reg.R0, 7)
    slowPatches.Add(buf.Branch(C.cmpI Ne Reg.R0 1))
    buf.Mov(Reg.R8, Reg.R7)
    buf.AddR(Reg.R8, heapBase)
    // Follow forwarding headers (heap tag 7) so element writes to push-grown
    // (relocated) arrays hit this inline store instead of bailing to the generic
    // obj_set_by_val. See compileNamedReadICWord. RDX holds the value; use
    // RAX/RCX/R11 as scratch. Leaves RAX = live tag, RCX = live header.
    let fwdLoopPosW = buf.Position
    buf.Load32(Reg.R1, Reg.R8, 0)
    buf.Mov(Reg.R0, Reg.R1)
    buf.And(Reg.R0, 0xFF)
    let jneNotForwardedPatchW = buf.Branch(C.cmpI Ne Reg.R0 7)
    buf.Load32s(Reg.R11, Reg.R8, 4)        //
    buf.Mov(Reg.R7, Reg.R11)
    buf.Mov(Reg.R8, Reg.R11)
    buf.AddR(Reg.R8, heapBase)
    buf.JumpTo(fwdLoopPosW)
    buf.PatchHere(jneNotForwardedPatchW)
    let jneNotArrayWrite = buf.Branch(C.cmpI Ne Reg.R0 4)
    buf.Shr(Reg.R1, 16)
    buf.And(Reg.R1, 0xFFFF)
    // 0xFFFF sentinel = large array (flat layout has a map ref before
    // LargeArrayData); jump to the inline large write path below.
    let jeLargeWrite = buf.Branch(C.cmpI Eq Reg.R1 0xFFFF)
    // --- Small array write (elements @ +8). ---
    // Only an array without a companion (+4 holds its Smi capacity): one with a
    // companion may be frozen or not extensible (obj_integrity_level), which the
    // slow path (arr_set) checks.
    buf.Load32(Reg.R0, Reg.R8, 4)
    buf.And(Reg.R0, 7)
    slowPatches.Add(buf.Branch(C.cmpI Ne Reg.R0 1))
    buf.Mov(Reg.R0, Reg.R6)
    buf.Sar(Reg.R0, 3)
    slowPatches.Add(buf.Branch(C.cmpI Lt Reg.R0 0))
    slowPatches.Add(buf.Branch(C.cmpR Ge Reg.R0 Reg.R1))
    // Store 32-bit value at R8 + RAX*4 + 8
    buf.StoreX(W32, Reg.R8, Reg.R0, 4, 8, Reg.R2)
    buf.Shl(Reg.R0, 2)
    buf.AddR(Reg.R0, Reg.R8)
    buf.Add(Reg.R0, 8)
    Js.IR.HeapCodegen.Barrier.emit buf.Asm Reg.R0 Reg.R2 Reg.R11
    // Push value as the assignment result.
    emitWriteFastReturn ()
    // --- Large array inline write (struct-derived offsets). ---
    buf.PatchHere(jeLargeWrite)
    // As above: a large array with a map or a companion takes the slow path.
    buf.Load32(Reg.R0, Reg.R8, (int Js.QuoteLang.TypedPtr.Offsets.LargeArrayMapRef))
    slowPatches.Add(buf.Branch(C.notZero Reg.R0))
    buf.Load32(Reg.R1, Reg.R8, (int Js.QuoteLang.TypedPtr.Offsets.LargeArrayLength))
    buf.Mov(Reg.R0, Reg.R6)
    buf.Sar(Reg.R0, 3)
    slowPatches.Add(buf.Branch(C.cmpI Lt Reg.R0 0))
    slowPatches.Add(buf.Branch(C.cmpR Ge Reg.R0 Reg.R1))
    buf.StoreX(W32, Reg.R8, Reg.R0, 4, int Js.QuoteLang.TypedPtr.Offsets.LargeArrayData, Reg.R2)
    buf.Shl(Reg.R0, 2)
    buf.AddR(Reg.R0, Reg.R8)
    buf.Add(Reg.R0, (int Js.QuoteLang.TypedPtr.Offsets.LargeArrayData))
    Js.IR.HeapCodegen.Barrier.emit buf.Asm Reg.R0 Reg.R2 Reg.R11
    emitWriteFastReturn ()

    // --- TypedArray inline write fast path (heap tag 2 -> TypedArrayFastCache) ---
    buf.PatchHere(jneNotArrayWrite)
    slowPatches.Add(buf.Branch(C.cmpI Ne Reg.R0 2))
    buf.Mov(Reg.R0, Reg.R2)
    buf.And(Reg.R0, 7)
    slowPatches.Add(buf.Branch(C.cmpI Ne Reg.R0 1))
    emitResolveTypedArrayCached buf slowPatches
    buf.Mov(Reg.R0, Reg.R6)
    buf.Sext32(Reg.R0, Reg.R0)
    buf.Sar(Reg.R0, 3)
    // Width 4 fast path: Uint32 (info=4) or Int32 (info=20)
    let jeTaWriteW4 = buf.Branch(C.cmpI Eq Reg.R1 4)
    let jeTaWriteW4S = buf.Branch(C.cmpI Eq Reg.R1 20)
    // Width 1 fast path: Uint8 (1), Int8 (17), Uint8Clamped (33)
    let jeTaWriteW1 = buf.Branch(C.cmpI Eq Reg.R1 1)
    let jeTaWriteW1S = buf.Branch(C.cmpI Eq Reg.R1 17)
    slowPatches.Add(buf.Branch(C.cmpI Ne Reg.R1 33))
    let taWriteW1Common = buf.Position
    buf.PatchTo(jeTaWriteW1, taWriteW1Common)
    buf.PatchTo(jeTaWriteW1S, taWriteW1Common)
    slowPatches.Add(buf.Branch(C.cmpR GeU Reg.R0 Reg.R8))
    buf.AddR(Reg.R10, Reg.R0)
    buf.Mov(Reg.R0, Reg.R2)
    buf.Sext32(Reg.R0, Reg.R0)
    buf.Sar(Reg.R0, 3)
    let jneTaWriteNoClamp = buf.Branch(C.cmpI Ne Reg.R1 33)
    let jgeTaClampZero = buf.Branch(C.cmpI Ge Reg.R0 0)
    buf.MovImm32(Reg.R0, 0u)
    let jmpTaClampDone = buf.Jump()
    buf.PatchHere(jgeTaClampZero)
    let jlTaClampMax = buf.Branch(C.cmpI Lt Reg.R0 256)
    buf.MovImm32(Reg.R0, 255u)
    let taClampDone = buf.Position
    buf.PatchTo(jmpTaClampDone, taClampDone)
    buf.PatchTo(jlTaClampMax, taClampDone)
    buf.PatchTo(jneTaWriteNoClamp, taClampDone)
    buf.Store8(Reg.R10, 0, Reg.R0)
    emitWriteFastReturn ()
    // Width 4 write
    let taWriteW4Common = buf.Position
    buf.PatchTo(jeTaWriteW4, taWriteW4Common)
    buf.PatchTo(jeTaWriteW4S, taWriteW4Common)
    buf.Mov(Reg.R11, Reg.R8)
    buf.Shr(Reg.R11, 2)
    slowPatches.Add(buf.Branch(C.cmpR GeU Reg.R0 Reg.R11))
    buf.Shl(Reg.R0, 2)
    buf.AddR(Reg.R10, Reg.R0)
    buf.Mov(Reg.R0, Reg.R2)
    buf.Sext32(Reg.R0, Reg.R0)
    buf.Sar(Reg.R0, 3)
    buf.Store32(Reg.R10, 0, Reg.R0)
    emitWriteFastReturn ()

    // --- Slow path: generic obj_set_by_val. ---
    let slowPos = buf.Position
    buf.PatchAllTo(slowPatches, slowPos)
    if depth > 0 then
        buf.Sub(evalSp, 24)
        buf.Store(evalSp, 0, Reg.R7)
        buf.Store(evalSp, 8, Reg.R6)
        buf.Store(evalSp, 16, Reg.R2)
    else
        buf.Load(Reg.R7, evalSp, 0)
        buf.Load(Reg.R6, evalSp, 8)
        buf.Load(Reg.R2, evalSp, 16)

    let genericSetPatches = System.Collections.Generic.List<Site>()

    // String-key dynamic writes should share the named-set path so Proxy
    // traps/accessor setters are invoked for obj["dash-case"] writes.
    buf.Mov(Reg.R0, Reg.R6)
    buf.And(Reg.R0, 7)
    genericSetPatches.Add(buf.Branch(C.notZero Reg.R0))
    genericSetPatches.Add(buf.Branch(C.isZero Reg.R6))
    buf.Mov(Reg.R8, Reg.R6)
    buf.AddR(Reg.R8, heapBase)
    buf.Load32(Reg.R1, Reg.R8, 0)
    buf.And(Reg.R1, 0xFF)
    genericSetPatches.Add(buf.Branch(C.cmpI Ne Reg.R1 1))
    routePotentialElementString buf genericSetPatches

    // Syntax-directed signal: this is a computed o[expr] write with a runtime
    // string key. Set the computed-key-write flag so obj_set_prop (reached via
    // baseline_named_set) routes a brand-new key to the per-object dynamic map
    // instead of churning a new shape. obj_set_prop reads+resets it at entry.
    // RAX/RCX are scratch here (baseline_named_set re-reads its args from R13).
    if computedStringIC then
        // Fast path: the per-site polymorphic IC caches ComputedOwnShape and OwnDynMapEntry slots.
        buf.AdjustSp(-16)
        buf.Store(Reg.SP, 0, Reg.R9)
        let dynWriteNotOrdinaryPatches = System.Collections.Generic.List<Site>()
        let dynWriteComputedMissPatches = System.Collections.Generic.List<Site>()
        buf.Mov(Reg.R0, Reg.R7)
        buf.And(Reg.R0, 7)
        dynWriteNotOrdinaryPatches.Add(buf.Branch(C.notZero Reg.R0))
        dynWriteNotOrdinaryPatches.Add(buf.Branch(C.isZero Reg.R7))
        buf.Mov(Reg.R8, Reg.R7)
        buf.AddR(Reg.R8, heapBase)
        let computedWriteFwdPos = buf.Position
        buf.Load32(Reg.R0, Reg.R8, 0)
        buf.And(Reg.R0, 0xFF)
        let jneComputedWriteLivePatch = buf.Branch(C.cmpI Ne Reg.R0 7)
        buf.Load32(Reg.R8, Reg.R8, 4)
        buf.AddR(Reg.R8, heapBase)
        buf.JumpTo(computedWriteFwdPos)
        buf.PatchHere(jneComputedWriteLivePatch)
        dynWriteNotOrdinaryPatches.Add(buf.Branch(C.cmpI Ne Reg.R0 2))
        buf.Load32(Reg.R1, Reg.R8, 4)
        dynWriteNotOrdinaryPatches.Add(buf.Branch(C.cmpI Eq Reg.R1 (int Js.Object.Shape.registry.ProxyShape.Id)))

        // Inline ComputedOwnShape IC fast path: match (ProtoValidity == ComputedOwnShape,
        // ShapeId_lo32 == shapeId, ShapeId_hi32 == keyStr).
        buf.Mov32(Reg.R10, Reg.R6)
        buf.Shl(Reg.R10, 32)
        buf.OrR(Reg.R10, Reg.R1)
        buf.Load32(Reg.R0, Reg.R9, int32 icSlotEntryCountOffset)
        dynWriteComputedMissPatches.Add(buf.Branch(C.cmpI Le Reg.R0 0))
        dynWriteComputedMissPatches.Add(buf.Branch(C.cmpI Gt Reg.R0 4))
        let computedShapeWriteHitPatches = System.Collections.Generic.List<Site>()
        for entry = 0 to 3 do
            if entry > 0 then
                dynWriteComputedMissPatches.Add(buf.Branch(C.cmpI Le Reg.R0 entry))
            buf.Load32(Reg.R11, Reg.R9, int32 icSlotProtoValidityOffset + entry * icSlotEntrySize)
            let jneProto = buf.Branch(C.cmpI Ne Reg.R11 computedOwnShapeICGuardId)
            buf.Load(Reg.R11, Reg.R9, int32 icSlotShapeIdOffset + entry * icSlotEntrySize)
            let jneKeyShape = buf.Branch(C.cmpR Ne Reg.R11 Reg.R10)
            buf.Load32(Reg.R11, Reg.R9, int32 icSlotByteOffsetOffset + entry * icSlotEntrySize)
            computedShapeWriteHitPatches.Add(buf.Jump())
            buf.PatchHere(jneProto)
            buf.PatchHere(jneKeyShape)
        dynWriteComputedMissPatches.Add(buf.Jump())

        let computedShapeWriteHitPos = buf.Position
        buf.PatchAllTo(computedShapeWriteHitPatches, computedShapeWriteHitPos)
        buf.Load32(Reg.R0, Reg.R8, 8)
        dynWriteComputedMissPatches.Add(buf.Branch(C.isZero Reg.R0))
        buf.AddR(Reg.R0, heapBase)
        buf.Sub(Reg.R11, 4)
        buf.AddR(Reg.R0, Reg.R11)
        buf.Load32(Reg.R11, Reg.R0, 0)
        dynWriteComputedMissPatches.Add(buf.Branch(C.cmpI Eq Reg.R11 7))
        buf.Store32(Reg.R0, 0, Reg.R2)
        Js.IR.HeapCodegen.Barrier.emit buf.Asm Reg.R0 Reg.R2 Reg.R11
        emitInvalidateShapeValidityCell buf
        buf.AdjustSp(16)
        emitWriteSlowReturnFromValSlot ()

        let computedShapeWriteMissPos = buf.Position
        buf.PatchAllTo(dynWriteComputedMissPatches, computedShapeWriteMissPos)
        // Skip guaranteed-miss ic_try_set_own_dynmap_key when ordinary object has ObjDynMapRef == 0.
        buf.Load32(Reg.R0, Reg.R8, (int Js.QuoteLang.TypedPtr.Offsets.ObjDynMapRef))
        let dynWriteZeroSkipPatch = buf.Branch(C.isZero Reg.R0)
        buf.Mov(Reg.R1, Reg.R2)           // arg3 = value
        buf.Mov(Reg.R2, Reg.R9)            // arg2 = ic slot
        buf.Store(heapBase, allocPtrDisp, allocPtr)
        emitRootedRawBuiltinCall buf 24 4 "ic_try_set_own_dynmap_key"
        buf.Load(allocPtr, heapBase, allocPtrDisp)
        let jeDynWriteICMissPatch = buf.Branch(C.isZero Reg.R0)
        buf.AdjustSp(16)
        emitWriteSlowReturnFromValSlot ()

        let dynWriteICMissPos = buf.Position
        buf.PatchAllTo(dynWriteNotOrdinaryPatches, dynWriteICMissPos)
        buf.PatchTo(dynWriteZeroSkipPatch, dynWriteICMissPos)
        buf.PatchTo(jeDynWriteICMissPatch, dynWriteICMissPos)
        buf.Load(Reg.R9, Reg.SP, 0)
        buf.Load(Reg.R7, evalSp, 0)
        buf.Load(Reg.R6, evalSp, 8)
        buf.Load(Reg.R2, evalSp, 16)
        buf.MovImm(Reg.R0, int64 ((uint64 Js.Runtime.Builtins.computedKeyWriteFlagAddr)))
        buf.MovImm(Reg.R1, int64 (1UL))
        buf.Store(Reg.R0, 0, Reg.R1)
        buf.Store(heapBase, allocPtrDisp, allocPtr)
        emitRootedRawBuiltinCall buf 24 3 namedSetBuiltin
        buf.Load(allocPtr, heapBase, allocPtrDisp)

        buf.Load(Reg.R9, Reg.SP, 0)
        buf.Load(Reg.R7, evalSp, 0)
        buf.Load(Reg.R6, evalSp, 8)
        buf.Mov(Reg.R2, Reg.R9)
        emitRootedRawBuiltinCall buf 24 3 "ic_populate_own_dynmap_key"
        buf.AdjustSp(16)
        emitWriteSlowReturnFromValSlot ()
    else
        buf.MovImm(Reg.R0, int64 ((uint64 Js.Runtime.Builtins.computedKeyWriteFlagAddr)))
        buf.MovImm(Reg.R1, int64 (1UL))
        buf.Store(Reg.R0, 0, Reg.R1)
        buf.Store(heapBase, allocPtrDisp, allocPtr)
        emitRootedRawBuiltinCall buf 24 3 namedSetBuiltin
        buf.Load(allocPtr, heapBase, allocPtrDisp)
        emitWriteSlowReturnFromValSlot ()

    let genericSetPos = buf.Position
    buf.PatchAllTo(genericSetPatches, genericSetPos)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    // obj_set_by_val can collect (array growth, a new property): root the frame.
    // The expression's value is the assigned value, read back from its eval-stack
    // slot (a root, so current) rather than from the pushed argument.
    emitRootedRawBuiltinCall buf 24 3 byValSetBuiltin
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    emitWriteSlowReturnFromValSlot ()

    // --- TypeError path for undefined / null receivers (as in compilePropertyReadWord). ---
    let throwPos = buf.Position
    buf.PatchTo(jeUndefinedReceiverPatch, throwPos)
    buf.PatchTo(jeNullReceiverPatch, throwPos)
    if depth > 0 then
        buf.Sub(evalSp, 24)
    buf.Zero(Reg.R1)
    buf.MovImm(Reg.R2, int64 (Js.IR.LowCodeGen.typeErrorDiagPropHashAddr))
    buf.Store(Reg.R2, 0, Reg.R1)
    buf.MovImm(Reg.R2, int64 (Js.IR.LowCodeGen.typeErrorDiagCallSiteAddr))
    buf.Store(Reg.R2, 0, Reg.R1)
    buf.MovImm(Reg.R2, int64 (Js.IR.LowCodeGen.typeErrorDiagReasonAddr))
    buf.MovImm(Reg.R1, int64 (6UL))
    buf.Store(Reg.R2, 0, Reg.R1)
    buf.MovImm(Reg.R2, int64 (Js.IR.LowCodeGen.typeErrorDiagAuxAddr))
    buf.Store(Reg.R2, 0, Reg.R7)
    emitCallWithStackArgs buf [ Reg.R7 ] (fun () -> buf.MovAddr(Reg.R0, Js.IR.LowCodeGen.getTypeErrorThrow()); buf.CallReg(Reg.R0))
    if not voidResult then
        buf.MovImm(Reg.R0, int64 ((uint64 Js.Value.Tagged.jsUndefined)))
        if depth = 0 then
            buf.Store(evalSp, 0, Reg.R0)
        buf.Add(evalSp, 8)
    buf.Return()
    writePerfMappedBuffer jit "b4_compilePropertyWriteWordCore" buf

let private compilePropertyWriteWord (jit: JitCompiler) (strict: bool) =
    compilePropertyWriteWordCore jit false strict 0 false

let private compilePropertyWriteICWord (jit: JitCompiler) (strict: bool) =
    compilePropertyWriteWordCore jit true strict 0 false

let private compileCreateObjectWord (jit: JitCompiler) =
    let buf = B4Asm.Word(true)
    // New layout: fixed 24-byte object [packed][shapeId][Props][DynMap][Hidden] (gc=4)
    // + out-of-line props array (cap=4). proto = props[0]. RDX=objAddr, RAX=objOff.
    let cap = 4
    let propsBytes = align8 (4 + cap * 4)   // 24
    let totalSize = 24 + propsBytes          // 48
    let objectHeader = packedHeapHeader heapTagObject heapMagicStandard 4
    let propsHeader = packedHeapHeader heapTagProps heapMagicStandard cap
    let protoBaseShapeId = int64 Js.Object.Shape.registry.ProtoBaseShape.Id
    emitWordAllocationLimitCheck buf totalSize []
    buf.Mov(Reg.R2, allocPtr)
    buf.Mov(Reg.R0, allocPtr)
    buf.SubR(Reg.R0, heapBase)                          // RAX = objOff
    buf.MovImm(Reg.R1, int64 ((uint64 objectHeader)))
    buf.Store32(Reg.R2, 0, Reg.R1)  // gc-store: fresh
    buf.MovImm(Reg.R1, int64 ((uint64 protoBaseShapeId)))
    buf.Store32(Reg.R2, 4, Reg.R1)  // gc-store: fresh
    // Props = objOff + 24
    buf.Mov(Reg.R1, Reg.R0)
    buf.Add(Reg.R1, 24)
    buf.Store32(Reg.R2, 8, Reg.R1)  // gc-store: fresh
    buf.Zero(Reg.R1)
    buf.Store32(Reg.R2, 12, Reg.R1)               // DynMap = 0 // gc-store: fresh
    buf.Store32(Reg.R2, 16, Reg.R1)               // Hidden = 0 // gc-store: fresh
    buf.MovImm(Reg.R1, int64 ((uint64 propsHeader)))
    buf.Store32(Reg.R2, 24, Reg.R1)               // props array header // gc-store: fresh
    buf.Zero(Reg.R1)
    for offset in 28 .. 4 .. (24 + propsBytes - 4) do
        buf.Store32(Reg.R2, offset, Reg.R1)       // zero props slots // gc-store: fresh
    buf.Load(Reg.R1, heapBase, objectProtoDisp)
    buf.MovImm(Reg.R11, int64 ((uint64 Js.Value.Tagged.jsNull)))
    buf.MovIf(C.cmpI Eq Reg.R1 0, Reg.R1, Reg.R11)
    buf.Store32(Reg.R2, 28, Reg.R1)               // props[0] = proto // gc-store: fresh
    buf.Add(allocPtr, totalSize)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()
    writePerfMappedBuffer jit "b4_compileCreateObjectWord" buf

let private compileArrayFromStackWord (jit: JitCompiler) =
    // Input: R8 = count.
    let buf = B4Asm.Word(true)

    // capacity = count == 0 ? 4 : count; arraySize = align8(8 + capacity * 4)
    buf.Mov(Reg.R9, Reg.R8)
    let nonEmptyCapacityPatch = buf.Branch(C.cmpI Ne Reg.R9 0)
    buf.MovImm(Reg.R9, int64 (4UL))
    buf.PatchHere(nonEmptyCapacityPatch)
    buf.Mov(Reg.R15, Reg.R9)
    buf.Shl(Reg.R15, 2)
    buf.Add(Reg.R15, 15)
    buf.And(Reg.R15, -8)

    buf.Mov(Reg.R2, allocPtr)
    buf.Mov(Reg.R0, allocPtr)
    buf.AddR(Reg.R0, Reg.R15)
    buf.Load(Reg.R1, heapBase, allocEndDisp)
    let inlinePatch = buf.Branch(C.cmpR Le Reg.R0 Reg.R1)

    // No room: collect (the elements are on the eval stack, hence roots), then
    // allocate from the new allocation pointer.
    emitWordAllocationSlowPath buf [ Reg.R8; Reg.R9; Reg.R15 ]
    emitAllocationHardLimitCheck buf Reg.R15 0
    buf.Mov(Reg.R2, allocPtr)

    let inlinePos = buf.Position
    buf.PatchTo(inlinePatch, inlinePos)
    emitFreshJsArrayHeader buf Reg.R2 Reg.R8 Reg.R9 Reg.R1

    buf.Mov(Reg.R0, Reg.R8)
    buf.Shl(Reg.R0, 3)
    buf.Mov(Reg.R11, evalSp)
    buf.SubR(Reg.R11, Reg.R0)
    buf.Zero(Reg.R1)
    let loopPos = buf.Position
    let donePatch = buf.Branch(C.cmpR Le Reg.R8 Reg.R1)
    buf.LoadX(W32, false, Reg.R0, Reg.R11, Reg.R1, 8, 0)
    buf.StoreX(W32, Reg.R2, Reg.R1, 4, jsArrayElementsOffset, Reg.R0)  // gc-store: fresh
    buf.Add(Reg.R1, 1)
    buf.JumpTo(loopPos)
    buf.PatchHere(donePatch)

    buf.AddR(allocPtr, Reg.R15)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    buf.Mov(Reg.R0, Reg.R2)
    buf.SubR(Reg.R0, heapBase)
    buf.Mov(Reg.R1, Reg.R8)
    buf.Shl(Reg.R1, 3)
    buf.SubR(evalSp, Reg.R1)

    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()
    writePerfMappedBuffer jit "b4_compileArrayFromStackWord" buf

/// Probe up to 4 entries of a 72-byte PolyIC slot keyed by 64-bit `keyReg` (with
/// `(keyReg & 7) == 1`). On hit at entry k, loads the 32-bit cached value at
/// `[icSlotReg + 16 + k*16]` into `valueReg` and jumps to the returned hit sites.
/// Preserves `icSlotReg` and `keyReg`; clobbers `scratchReg` (which may alias `valueReg`).
let private emitPolyKeyProbe4 (buf: B4Asm) (icSlotReg: Reg) (keyReg: Reg) (valueReg: Reg) (scratchReg: Reg) : Site list =
    let hitPatches = ResizeArray<Site>()
    for entry = 0 to 3 do
        buf.Load(scratchReg, icSlotReg, int32 icSlotShapeIdOffset + entry * icSlotEntrySize)
        let jne = buf.Branch(C.cmpR Ne keyReg scratchReg)
        buf.Load32(valueReg, icSlotReg, int32 icSlotByteOffsetOffset + entry * icSlotEntrySize)
        hitPatches.Add(buf.Jump())
        buf.PatchHere(jne)
    hitPatches |> Seq.toList

/// Populate a 4-entry PolyIC slot on miss for keys satisfying `(keyReg & 7) == 1`.
/// Scans entries 0..3 for an invalid/empty slot (`(storedKey & 7) != 1`) so monomorphic
/// sites always populate entry 0; if all 4 entries are occupied, evicts entry
/// `[icSlotReg + 4] & 3` round-robin and advances the cursor. Always sets
/// `ProtoValidity = 0` so GC never traces young references.
/// Preserves `icSlotReg`, `keyReg`, `valueReg`, and all other non-scratch registers.
let private emitPolyKeyPopulate4 (buf: B4Asm) (icSlotReg: Reg) (keyReg: Reg) (valueReg: Reg) (scratch1: Reg) (scratch2: Reg) =
    let donePatches = ResizeArray<Site>()
    for entry = 0 to 3 do
        let keyDisp = int32 icSlotShapeIdOffset + entry * icSlotEntrySize
        let valDisp = int32 icSlotByteOffsetOffset + entry * icSlotEntrySize
        let pvDisp = int32 icSlotProtoValidityOffset + entry * icSlotEntrySize
        buf.Load(scratch1, icSlotReg, keyDisp)
        buf.And(scratch1, 7)
        let occupied = buf.Branch(C.cmpI Eq scratch1 1)
        buf.Store(icSlotReg, keyDisp, keyReg)
        buf.Store32(icSlotReg, valDisp, valueReg)
        buf.Zero(scratch1)
        buf.Store32(icSlotReg, pvDisp, scratch1)
        if entry = 0 then
            buf.Store32(icSlotReg, int32 icSlotStateOffset, scratch1)
        buf.MovImm32(scratch1, uint32 (entry + 1))
        buf.Store32(icSlotReg, int32 icSlotEntryCountOffset, scratch1)
        donePatches.Add(buf.Jump())
        buf.PatchHere(occupied)

    buf.Load32(scratch1, icSlotReg, int32 icSlotStateOffset)
    buf.And(scratch1, 3)
    buf.Lea(scratch2, scratch1, 1)
    buf.And(scratch2, 3)
    buf.Store32(icSlotReg, int32 icSlotStateOffset, scratch2)
    buf.MovImm32(scratch2, 4u)
    buf.Store32(icSlotReg, int32 icSlotEntryCountOffset, scratch2)
    buf.Shl(scratch1, 4)
    buf.AddR(scratch1, icSlotReg)
    buf.Store(scratch1, int32 icSlotShapeIdOffset, keyReg)
    buf.Store32(scratch1, int32 icSlotByteOffsetOffset, valueReg)
    buf.Zero(scratch2)
    buf.Store32(scratch1, int32 icSlotProtoValidityOffset, scratch2)
    buf.PatchAllHere(donePatches)

let private compileCallFromStackWord (jit: JitCompiler) hasReceiver =
    // Input: R8 = actual JS argument count, R2 = callICSlotAddr.
    let buf = B4Asm.Word(true)
    buf.AdjustSp(-16)
    buf.Asm.Emit(buf.Masm.Store(W64, Mem.at Reg.FP -8, Reg.R15))
    buf.Mov(Reg.R7, Reg.R8)
    let fixedSlots = if hasReceiver then 2 else 1
    emitValueStackDepthCheckCountedSlots buf fixedSlots Reg.R7

    // Keep the whole [fn, (this), args...] range published until the callee
    // returns. The fast path and slow-path adapter copy directly from its end
    // into the incoming JS argument area; even a collecting lazy entry sees
    // the normal frame.
    emitPushValueStackRootFrame buf 0
    buf.Mov(Reg.R9, evalSp)          // end of source arguments
    buf.Mov(Reg.R0, Reg.R7)
    buf.Shl(Reg.R0, 3)
    buf.SubR(evalSp, Reg.R0)
    buf.Sub(evalSp, (fixedSlots * 8)) // result replaces the callee
    buf.Asm.Emit(buf.Masm.Store(W64, Mem.at Reg.FP -16, evalSp))
    buf.Load32(Reg.R10, evalSp, 0)   // fn (32-bit compressed ref)
    if hasReceiver then buf.Load(Reg.R1, evalSp, 8)
    else buf.MovImm(Reg.R1, int64 ((uint64 Js.Value.Tagged.jsUndefined)))
    buf.Store(heapBase, allocPtrDisp, allocPtr)

    // Fast 4-entry polymorphic Call-Site IC + direct JS-closure dispatch.
    // Preserves R7 (count), R9 (srcEnd), R1 (this), R2 (icSlotAddr) until fast dispatch;
    // bails to rootedStackCallEntry for non-callables, Proxies, or invalid targets.
    let slowPatches = ResizeArray<Site>()
    slowPatches.Add(buf.Branch(C.testINZ Reg.R10 7))
    slowPatches.Add(buf.Branch(C.isZero Reg.R10))
    buf.Mov(Reg.R6, Reg.R10)
    buf.AddR(Reg.R6, heapBase)
    buf.Load(Reg.R11, heapBase, oldGenEndDisp)
    slowPatches.Add(buf.Branch(C.cmpR LtU Reg.R6 heapBase))
    buf.Lea(Reg.R0, Reg.R6, 8)
    slowPatches.Add(buf.Branch(C.cmpR GtU Reg.R0 Reg.R11))
    buf.Load8(Reg.R0, Reg.R6, 0)
    let notFwd = buf.Branch(C.cmpI Ne Reg.R0 7)
    buf.Load32(Reg.R10, Reg.R6, 4)
    slowPatches.Add(buf.Branch(C.isZero Reg.R10))
    buf.Mov(Reg.R6, Reg.R10)
    buf.AddR(Reg.R6, heapBase)
    slowPatches.Add(buf.Branch(C.cmpR LtU Reg.R6 heapBase))
    buf.Lea(Reg.R0, Reg.R6, 8)
    slowPatches.Add(buf.Branch(C.cmpR GtU Reg.R0 Reg.R11))
    buf.Load8(Reg.R0, Reg.R6, 0)
    buf.PatchHere(notFwd)
    slowPatches.Add(buf.Branch(C.cmpI Ne Reg.R0 3)) // require HeapTag.Function (excludes Proxy/non-callable)

    buf.Load32(Reg.R8, Reg.R6, 4)    // funcIdxSmi
    buf.Mov(Reg.R0, Reg.R8)
    buf.And(Reg.R0, 7)
    slowPatches.Add(buf.Branch(C.cmpI Ne Reg.R0 1))

    // Check per-site 4-entry Call PolyIC:
    //   [icSlot + 8 + k*16]  = cachedFuncIdxSmi ((key & 7) == 1)
    //   [icSlot + 16 + k*16] = cachedEnvFlag
    let hitPatches = emitPolyKeyProbe4 buf Reg.R2 Reg.R8 Reg.R15 Reg.R11

    // IC miss: decode closure envFlag, look up FuncTable, then populate 4-entry PolyIC.
    buf.MovImm(Reg.R15, 1L)
    let decodedPatches = ResizeArray<Site>()
    let decodeMeta (disp: int) =
        buf.Load32s(Reg.R0, Reg.R6, disp)
        buf.Mov(Reg.R11, Reg.R0)
        buf.And(Reg.R11, 7)
        let notSmi = buf.Branch(C.cmpI Ne Reg.R11 1)
        let nonNeg = buf.Branch(C.cmpI Ge Reg.R0 0)
        buf.Sub(Reg.R0, 1)
        buf.Sar(Reg.R0, 3)
        buf.Neg(W64, Reg.R0)
        buf.Sub(Reg.R0, 1)
        buf.And(Reg.R0, 1)
        buf.Mov(Reg.R15, Reg.R0)
        decodedPatches.Add(buf.Jump())
        buf.PatchAllHere([notSmi; nonNeg])
    buf.Load32(Reg.R0, Reg.R6, 0)
    buf.Mov(Reg.R11, Reg.R0)
    buf.Shr(Reg.R11, 8)
    buf.And(Reg.R11, 0xFF)
    let noCallMeta = buf.Branch(C.cmpI Ne Reg.R11 heapMagicCallMeta)
    buf.Shr(Reg.R0, 16)
    let tooSmall = buf.Branch(C.cmpI LtU Reg.R0 4)
    decodeMeta 16
    buf.PatchAllHere([noCallMeta; tooSmall])
    decodeMeta 8
    buf.PatchAllHere(decodedPatches)
    buf.Mov(Reg.R11, Reg.R8)
    buf.And(Reg.R11, -8)
    buf.MovImm(Reg.R6, int64 (uint64 (Js.Runtime.FuncTable.baseAddress())))
    buf.LoadX(W64, false, Reg.R6, Reg.R6, Reg.R11, 1, 0)
    slowPatches.Add(buf.Branch(C.cmpI LeU Reg.R6 4096))
    emitPolyKeyPopulate4 buf Reg.R2 Reg.R8 Reg.R15 Reg.R0 Reg.R11
    let jmpHaveCode = buf.Jump()

    buf.PatchAllHere(hitPatches)
    buf.Mov(Reg.R11, Reg.R8)
    buf.And(Reg.R11, -8)
    buf.MovImm(Reg.R6, int64 (uint64 (Js.Runtime.FuncTable.baseAddress())))
    buf.LoadX(W64, false, Reg.R6, Reg.R6, Reg.R11, 1, 0)
    slowPatches.Add(buf.Branch(C.cmpI LeU Reg.R6 4096))

    // Fast JsCall dispatch: [SP] this, [SP+8] argCount, [SP+16] [closure], args...
    buf.PatchHere(jmpHaveCode)
    buf.Mov(Reg.R0, Reg.R7)
    buf.AddR(Reg.R0, Reg.R15)
    buf.Add(Reg.R0, 2)
    buf.Shl(Reg.R0, 3)
    buf.Add(Reg.R0, 15)
    buf.And(Reg.R0, -16)
    buf.Alu(Sub, W64, Reg.SP, Reg.SP, Rg Reg.R0)
    buf.Store(Reg.SP, 0, Reg.R1)
    buf.Mov(Reg.R0, Reg.R7)
    buf.AddR(Reg.R0, Reg.R15)
    buf.Store(Reg.SP, 8, Reg.R0)
    buf.Lea(Reg.R8, Reg.SP, 16)
    let noEnv = buf.Branch(C.isZero Reg.R15)
    buf.Store(Reg.R8, 0, Reg.R10)
    buf.Add(Reg.R8, 8)
    buf.PatchHere(noEnv)
    buf.Mov(Reg.R10, Reg.R7)
    let copyLoop = buf.Position
    let copyDone = buf.Branch(C.isZero Reg.R10)
    buf.Sub(Reg.R10, 1)
    buf.Sub(Reg.R9, 8)
    buf.Load32s(Reg.R0, Reg.R9, 0)
    buf.StoreX(W64, Reg.R8, Reg.R10, 8, 0, Reg.R0)
    buf.JumpTo(copyLoop)
    buf.PatchHere(copyDone)
    buf.CallReg(Reg.R6)
    buf.Mov32(Reg.R0, Reg.R0)
    buf.Asm.Emit(buf.Masm.Lea(Reg.R11, Mem.at Reg.FP -(16 + rootDescriptorBytes)))
    buf.Mov(Reg.SP, Reg.R11)
    let jmpDone = buf.Jump()

    // Slow fallback: non-callables, Proxies, invalid targets.
    buf.PatchAllHere(slowPatches)
    buf.Load(Reg.R10, evalSp, 0)
    emitRawCall buf rootedStackCallEntry

    buf.PatchHere(jmpDone)
    emitPopRootDescriptor buf
    buf.Asm.Emit(buf.Masm.Load(W64, false, evalSp, Mem.at Reg.FP -16))
    buf.Asm.Emit(buf.Masm.Load(W64, false, Reg.R15, Mem.at Reg.FP -8))
    buf.AdjustSp(16)
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()
    writePerfMappedBuffer jit (if hasReceiver then "b4_compileCallFromStackWord" else "b4_compileCallNoThisFromStackWord") buf

let private metaSlowConstruct = 0x80000

let private bodyHasDeferredStatements (stmts: Stmt list) =
    stmts |> List.exists (function SDeferredBody _ -> true | _ -> false)

let private fnUsesNewTarget (fn: FuncDef) =
    not (Walk.run (Walk.body fn.Body) (fun push node ->
        match node with
        | Walk.Expression(RealmIntrinsicCall Js.Lang.Ast.NewTarget _) -> false
        | Walk.Function nested when not nested.IsArrow -> true
        | _ -> Walk.children push node; true))

let private compileConstructNoThisFromStackWord (jit: JitCompiler) =
    // Input: R8 = actual JS argument count, R2 = constructICSlotAddr.
    let buf = B4Asm.Word(true)
    emitValueStackDepthCheckCountedSlots buf 1 Reg.R8

    buf.AdjustSp(-16)
    buf.Asm.Emit(buf.Masm.Store(W64, Mem.at Reg.FP -8, Reg.R15))
    buf.Mov(Reg.R7, Reg.R8)
    emitPushValueStackRootFrame buf 0
    buf.Mov(Reg.R9, evalSp)
    buf.Mov(Reg.R0, Reg.R7)
    buf.Shl(Reg.R0, 3)
    buf.SubR(evalSp, Reg.R0)
    buf.Sub(evalSp, 8)
    buf.Asm.Emit(buf.Masm.Store(W64, Mem.at Reg.FP -16, evalSp))
    buf.Store(heapBase, allocPtrDisp, allocPtr)

    // Ensure room for the 96-byte thisObj before resolving heap pointers or reading
    // the IC slot so a GC (including JS_GC_STRESS/FULL) never invalidates them mid-flight.
    buf.Lea(Reg.R0, allocPtr, 96)
    buf.Load(Reg.R11, heapBase, allocEndDisp)
    let allocRoomOk = buf.Branch(C.cmpR Le Reg.R0 Reg.R11)
    buf.Load(evalSp, Reg.SP, 24)
    emitWordAllocationSlowPath buf [ Reg.R7; Reg.R2 ]
    buf.Asm.Emit(buf.Masm.Load(W64, false, evalSp, Mem.at Reg.FP -16))
    buf.Load(Reg.R9, Reg.SP, 24)
    buf.PatchHere(allocRoomOk)

    // Validate plain non-derived JS HeapTag.Function constructor (tag=3, magic=0x42, slotCount<6).
    let slowPatches = ResizeArray<Site>()
    buf.Load32(Reg.R10, evalSp, 0)
    slowPatches.Add(buf.Branch(C.testINZ Reg.R10 7))
    slowPatches.Add(buf.Branch(C.isZero Reg.R10))
    buf.Mov(Reg.R6, Reg.R10)
    buf.AddR(Reg.R6, heapBase)
    buf.Load(Reg.R11, heapBase, oldGenEndDisp)
    let ctorFwdLoop = buf.Position
    slowPatches.Add(buf.Branch(C.cmpR LtU Reg.R6 heapBase))
    buf.Lea(Reg.R0, Reg.R6, 8)
    slowPatches.Add(buf.Branch(C.cmpR GtU Reg.R0 Reg.R11))
    buf.Load32(Reg.R1, Reg.R6, 0)
    buf.Mov(Reg.R0, Reg.R1)
    buf.And(Reg.R0, 0xFF)
    let ctorNotFwd = buf.Branch(C.cmpI Ne Reg.R0 7)
    buf.Load32(Reg.R10, Reg.R6, 4)
    slowPatches.Add(buf.Branch(C.isZero Reg.R10))
    slowPatches.Add(buf.Branch(C.testINZ Reg.R10 7))
    buf.Mov(Reg.R6, Reg.R10)
    buf.AddR(Reg.R6, heapBase)
    buf.JumpTo(ctorFwdLoop)
    buf.PatchHere(ctorNotFwd)
    slowPatches.Add(buf.Branch(C.cmpI Ne Reg.R0 3))
    buf.Mov(Reg.R0, Reg.R1)
    buf.Shr(Reg.R0, 8)
    buf.And(Reg.R0, 0xFF)
    slowPatches.Add(buf.Branch(C.cmpI Ne Reg.R0 heapMagicStandard))
    buf.Shr(Reg.R1, 16)
    slowPatches.Add(buf.Branch(C.cmpI GeU Reg.R1 6))

    // Validate funcIdxSmi and FuncTable.meta (must be plain constructible JS function without new.target).
    buf.Load32s(Reg.R8, Reg.R6, 4)
    buf.Mov(Reg.R0, Reg.R8)
    buf.And(Reg.R0, 7)
    slowPatches.Add(buf.Branch(C.cmpI Ne Reg.R0 1))
    slowPatches.Add(buf.Branch(C.cmpI Lt Reg.R8 0))
    buf.Mov(Reg.R11, Reg.R8)
    buf.And(Reg.R11, -8)
    buf.Shl(Reg.R11, 1)
    buf.MovImm(Reg.R0, Js.Runtime.FuncTable.metaBaseAddress)
    buf.LoadX(W32, false, Reg.R0, Reg.R0, Reg.R11, 1, 0)
    buf.And(Reg.R0, (Js.Runtime.FuncTable.metaPresent ||| Js.Runtime.FuncTable.metaNoPrototype ||| metaSlowConstruct))
    slowPatches.Add(buf.Branch(C.cmpI Ne Reg.R0 Js.Runtime.FuncTable.metaPresent))

    // Validate materialized companion object (no Hidden storage -> no constructImplementation, no DynMap).
    buf.Load32(Reg.R15, Reg.R6, 8)
    slowPatches.Add(buf.Branch(C.testINZ Reg.R15 7))
    slowPatches.Add(buf.Branch(C.isZero Reg.R15))
    buf.AddR(Reg.R15, heapBase)
    buf.Load(Reg.R11, heapBase, oldGenEndDisp)
    let compFwdLoop = buf.Position
    slowPatches.Add(buf.Branch(C.cmpR LtU Reg.R15 heapBase))
    buf.Lea(Reg.R0, Reg.R15, 24)
    slowPatches.Add(buf.Branch(C.cmpR GtU Reg.R0 Reg.R11))
    buf.Load32(Reg.R1, Reg.R15, 0)
    buf.Mov(Reg.R0, Reg.R1)
    buf.And(Reg.R0, 0xFF)
    let compNotFwd = buf.Branch(C.cmpI Ne Reg.R0 7)
    buf.Load32(Reg.R15, Reg.R15, 4)
    slowPatches.Add(buf.Branch(C.isZero Reg.R15))
    slowPatches.Add(buf.Branch(C.testINZ Reg.R15 7))
    buf.AddR(Reg.R15, heapBase)
    buf.JumpTo(compFwdLoop)
    buf.PatchHere(compNotFwd)
    slowPatches.Add(buf.Branch(C.cmpI Ne Reg.R0 2))
    buf.Load32(Reg.R0, Reg.R15, 16)
    slowPatches.Add(buf.Branch(C.notZero Reg.R0))
    buf.Load32(Reg.R0, Reg.R15, 12)
    slowPatches.Add(buf.Branch(C.notZero Reg.R0))
    buf.Load32(Reg.R1, Reg.R15, 4)

    // Check 4-entry Construct PolyIC:
    //   [icSlot + 8 + k*16]  = (companionShapeId << 32) | funcIdxSmi ((key & 7) == 1)
    //   [icSlot + 16 + k*16] = protoPropsOffset (ProtoValidity == 0 so GC sees no young heap ref).
    buf.Mov32(Reg.R0, Reg.R1)
    buf.Shl(Reg.R0, 32)
    buf.Mov32(Reg.R11, Reg.R8)
    buf.OrR(Reg.R0, Reg.R11)
    let hitPatches = emitPolyKeyProbe4 buf Reg.R2 Reg.R0 Reg.R11 Reg.R11

    // IC miss: fast-handle FuncProtoCompanionShape or scan block 0 of companion shape for "prototype".
    let notDefaultCompShape = buf.Branch(C.cmpI Ne Reg.R1 (int Js.Object.Shape.registry.FuncProtoCompanionShape.Id))
    buf.MovImm32(Reg.R11, 4u)
    let jmpPopulateIC = buf.Jump()

    buf.PatchHere(notDefaultCompShape)
    buf.Mov(Reg.R11, Reg.R1)
    buf.Shr(Reg.R11, 8)
    buf.Shl(Reg.R11, int (System.Math.Log2(float Js.Runtime.Context.ShapeDescriptorSize)))
    buf.Load(Reg.R6, heapBase, shapeTableBaseDisp)
    buf.AddR(Reg.R11, Reg.R6)
    buf.Load32(Reg.R1, Reg.R11, 0)
    slowPatches.Add(buf.Branch(C.cmpI Le Reg.R1 0))
    slowPatches.Add(buf.Branch(C.cmpI Gt Reg.R1 Js.Runtime.Context.MaxPropsPerBlock))
    let prototypeSymbol = getNameSymbol "prototype"
    buf.Load(Reg.R6, heapBase, nameTableBaseDisp)
    buf.Load(Reg.R6, Reg.R6, (prototypeSymbol * Js.Runtime.NameSymbols.EntrySize + Js.Runtime.NameSymbols.HashOffset))
    let shapeHeaderSize = Marshal.SizeOf<Js.Runtime.Context.ShapeHeader>()
    let propDescSize = Marshal.SizeOf<Js.Runtime.Context.PropDescriptor>()
    buf.Add(Reg.R11, shapeHeaderSize)
    let scanLoop = buf.Position
    buf.Load(Reg.R0, Reg.R11, 0)
    let foundProp = buf.Branch(C.cmpR Eq Reg.R0 Reg.R6)
    buf.Add(Reg.R11, propDescSize)
    buf.Sub(Reg.R1, 1)
    buf.BranchTo(C.notZero Reg.R1, scanLoop)
    slowPatches.Add(buf.Jump())
    buf.PatchHere(foundProp)
    buf.Load32(Reg.R11, Reg.R11, 8)
    slowPatches.Add(buf.Branch(C.testINZ32 Reg.R11 0x80000))
    buf.And(Reg.R11, 0xFFFF)
    buf.Shl(Reg.R11, 2)
    buf.Add(Reg.R11, 4)
    buf.Load32(Reg.R0, Reg.R15, 4)
    buf.Shl(Reg.R0, 32)
    buf.Mov32(Reg.R6, Reg.R8)
    buf.OrR(Reg.R0, Reg.R6)

    buf.PatchHere(jmpPopulateIC)
    emitPolyKeyPopulate4 buf Reg.R2 Reg.R0 Reg.R11 Reg.R1 Reg.R6
    let jmpHaveProtoOffset = buf.Jump()

    buf.PatchAllHere(hitPatches)
    slowPatches.Add(buf.Branch(C.cmpI Lt Reg.R11 4))

    // Load live ctor.prototype and verify it is object-like (tag 2..6).
    buf.PatchHere(jmpHaveProtoOffset)
    buf.Load32(Reg.R6, Reg.R15, 8)
    slowPatches.Add(buf.Branch(C.testINZ Reg.R6 7))
    slowPatches.Add(buf.Branch(C.isZero Reg.R6))
    buf.AddR(Reg.R6, heapBase)
    buf.Load(Reg.R1, heapBase, oldGenEndDisp)
    slowPatches.Add(buf.Branch(C.cmpR LtU Reg.R6 heapBase))
    buf.LeaX(Reg.R0, Reg.R6, Reg.R11, 1, 4)
    slowPatches.Add(buf.Branch(C.cmpR GtU Reg.R0 Reg.R1))
    buf.Load8(Reg.R0, Reg.R6, 0)
    slowPatches.Add(buf.Branch(C.cmpI Ne Reg.R0 (int32 Js.QuoteLang.TypedPtr.Offsets.PropsArrayTag)))
    buf.LoadX(W32, false, Reg.R1, Reg.R6, Reg.R11, 1, 0)
    slowPatches.Add(buf.Branch(C.testINZ Reg.R1 7))
    slowPatches.Add(buf.Branch(C.isZero Reg.R1))
    buf.Mov(Reg.R6, Reg.R1)
    buf.AddR(Reg.R6, heapBase)
    buf.Load(Reg.R11, heapBase, oldGenEndDisp)
    let protoFwdLoop = buf.Position
    slowPatches.Add(buf.Branch(C.cmpR LtU Reg.R6 heapBase))
    buf.Lea(Reg.R0, Reg.R6, 8)
    slowPatches.Add(buf.Branch(C.cmpR GtU Reg.R0 Reg.R11))
    buf.Load8(Reg.R0, Reg.R6, 0)
    let protoNotFwd = buf.Branch(C.cmpI Ne Reg.R0 7)
    buf.Load32(Reg.R1, Reg.R6, 4)
    slowPatches.Add(buf.Branch(C.isZero Reg.R1))
    slowPatches.Add(buf.Branch(C.testINZ Reg.R1 7))
    buf.Mov(Reg.R6, Reg.R1)
    buf.AddR(Reg.R6, heapBase)
    buf.JumpTo(protoFwdLoop)
    buf.PatchHere(protoNotFwd)
    slowPatches.Add(buf.Branch(C.cmpI Lt Reg.R0 2))
    slowPatches.Add(buf.Branch(C.cmpI Gt Reg.R0 6))

    // Resolve FuncTable[funcIdx] > 4096.
    buf.Mov(Reg.R11, Reg.R8)
    buf.And(Reg.R11, -8)
    buf.MovImm(Reg.R6, int64 (uint64 (Js.Runtime.FuncTable.baseAddress())))
    buf.LoadX(W64, false, Reg.R6, Reg.R6, Reg.R11, 1, 0)
    slowPatches.Add(buf.Branch(C.cmpI LeU Reg.R6 4096))

    // Inline 96-byte thisObj allocation matching obj_create(proto).
    buf.Mov(Reg.R11, allocPtr)
    buf.Mov(Reg.R0, allocPtr)
    buf.SubR(Reg.R0, heapBase)
    buf.MovImm32(Reg.R15, 0x00044202u)
    buf.Store32(Reg.R11, 0, Reg.R15)  // gc-store: fresh object header
    buf.MovImm32(Reg.R15, uint32 (int32 Js.Object.Shape.registry.ProtoBaseShape.Id))
    buf.Store32(Reg.R11, 4, Reg.R15)  // gc-store: fresh ProtoBaseShape
    buf.Lea(Reg.R15, Reg.R0, 24)
    buf.Store32(Reg.R11, 8, Reg.R15)  // gc-store: fresh Props ref
    buf.Zero(Reg.R15)
    buf.Store32(Reg.R11, 12, Reg.R15) // gc-store: fresh DynMap=0
    buf.Store32(Reg.R11, 16, Reg.R15) // gc-store: fresh Hidden=0
    buf.Store32(Reg.R11, 20, Reg.R15) // gc-store: fresh ArrayCompanionCapacity=0
    buf.MovImm32(Reg.R8, 0x00104208u)
    buf.Store32(Reg.R11, 24, Reg.R8)  // gc-store: fresh Props header (cap=16)
    buf.Store32(Reg.R11, 28, Reg.R1)  // gc-store: fresh props[0] = proto
    for off in [ 32; 40; 48; 56; 64; 72; 80; 88 ] do
        buf.Store(Reg.R11, off, Reg.R15) // gc-store: fresh zeroed props[1..15]
    buf.Add(allocPtr, 96)
    buf.Store(heapBase, allocPtrDisp, allocPtr)

    // Keep thisObj rooted at [oldEvalSp] across the constructor invocation.
    buf.Store(Reg.R9, 0, Reg.R0)
    buf.Lea(Reg.R11, Reg.R9, 8)
    buf.Store(Reg.SP, 24, Reg.R11)

    // Direct JsCall dispatch: [SP] thisObj, [SP+8] argCount+1, [SP+16] ctor, args...
    buf.Mov(Reg.R1, Reg.R0)
    buf.Mov(Reg.R0, Reg.R7)
    buf.Add(Reg.R0, 3)
    buf.Shl(Reg.R0, 3)
    buf.Add(Reg.R0, 15)
    buf.And(Reg.R0, -16)
    buf.Alu(Sub, W64, Reg.SP, Reg.SP, Rg Reg.R0)
    buf.Store(Reg.SP, 0, Reg.R1)
    buf.Mov(Reg.R0, Reg.R7)
    buf.Add(Reg.R0, 1)
    buf.Store(Reg.SP, 8, Reg.R0)
    buf.Store(Reg.SP, 16, Reg.R10)
    buf.Lea(Reg.R8, Reg.SP, 24)
    buf.Mov(Reg.R10, Reg.R7)
    let copyLoop = buf.Position
    let copyDone = buf.Branch(C.isZero Reg.R10)
    buf.Sub(Reg.R10, 1)
    buf.Sub(Reg.R9, 8)
    buf.Load32s(Reg.R0, Reg.R9, 0)
    buf.StoreX(W64, Reg.R8, Reg.R10, 8, 0, Reg.R0)
    buf.JumpTo(copyLoop)
    buf.PatchHere(copyDone)
    buf.CallReg(Reg.R6)
    buf.Mov32(Reg.R0, Reg.R0)
    buf.Asm.Emit(buf.Masm.Lea(Reg.R11, Mem.at Reg.FP -(16 + rootDescriptorBytes)))
    buf.Mov(Reg.SP, Reg.R11)

    // Return R0 if isObjectLike(R0), else return the rooted thisObj.
    buf.Mov(Reg.R1, Reg.R0)
    buf.And(Reg.R1, 7)
    let notObj0 = buf.Branch(C.notZero Reg.R1)
    let notObj1 = buf.Branch(C.isZero Reg.R0)
    buf.Mov(Reg.R6, Reg.R0)
    buf.AddR(Reg.R6, heapBase)
    let retFwdLoop = buf.Position
    buf.Load8(Reg.R1, Reg.R6, 0)
    let retNotFwd = buf.Branch(C.cmpI Ne Reg.R1 7)
    buf.Load32(Reg.R0, Reg.R6, 4)
    buf.Mov(Reg.R6, Reg.R0)
    buf.AddR(Reg.R6, heapBase)
    buf.JumpTo(retFwdLoop)
    buf.PatchHere(retNotFwd)
    let notObj2 = buf.Branch(C.cmpI Lt Reg.R1 2)
    let notObj3 = buf.Branch(C.cmpI Gt Reg.R1 6)
    let jmpRetDone = buf.Jump()

    buf.PatchAllHere([ notObj0; notObj1; notObj2; notObj3 ])
    buf.Load(Reg.R11, Reg.SP, 24)
    buf.Load(Reg.R0, Reg.R11, -8)

    buf.PatchHere(jmpRetDone)
    emitPopRootDescriptor buf
    buf.Asm.Emit(buf.Masm.Load(W64, false, evalSp, Mem.at Reg.FP -16))
    buf.Asm.Emit(buf.Masm.Load(W64, false, Reg.R15, Mem.at Reg.FP -8))
    buf.AdjustSp(16)
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()

    // Slow fallback: Proxy, boundFunction, class/constructImplementation, primitive .prototype, new.target, etc.
    buf.PatchAllHere(slowPatches)
    buf.Depth <- 64
    buf.Load(evalSp, Reg.SP, 24)
    buf.Mov(Reg.R8, Reg.R7)
    emitPopRootDescriptor buf
    buf.Asm.Emit(buf.Masm.Load(W64, false, Reg.R15, Mem.at Reg.FP -8))
    buf.AdjustSp(16)
    buf.Load(allocPtr, heapBase, allocPtrDisp)

    // Convert top N values into [newThis/proto/result][argsArray] above the ctor:
    // before: [ctor][arg0]...[argN-1]
    // after args build: [ctor][undefined][argsArray]
    buf.Mov(Reg.R9, Reg.R8)
    buf.Shl(Reg.R9, 3)
    buf.Mov(Reg.R11, evalSp)
    buf.SubR(Reg.R11, Reg.R9)

    buf.Mov(Reg.R9, Reg.R8)
    buf.Shl(Reg.R9, 2)
    buf.Add(Reg.R9, 15)
    buf.And(Reg.R9, -8)

    buf.Mov(Reg.R2, allocPtr)
    buf.Mov(Reg.R0, allocPtr)
    buf.AddR(Reg.R0, Reg.R9)
    buf.Load(Reg.R1, heapBase, allocEndDisp)
    let inlinePatch = buf.Branch(C.cmpR Le Reg.R0 Reg.R1)

    // No room for the argument array: collect (callee, receiver and arguments are
    // on the eval stack, hence roots), then allocate from the new allocation pointer.
    emitWordAllocationSlowPath buf [ Reg.R8; Reg.R9; Reg.R11 ]
    emitAllocationHardLimitCheck buf Reg.R9 0
    buf.Mov(Reg.R2, allocPtr)

    let inlinePos = buf.Position
    buf.PatchTo(inlinePatch, inlinePos)
    emitFreshJsArrayHeader buf Reg.R2 Reg.R8 Reg.R8 Reg.R1

    buf.Zero(Reg.R1)
    let loopPos = buf.Position
    let donePatch = buf.Branch(C.cmpR Le Reg.R8 Reg.R1)
    buf.LoadX(W32, false, Reg.R0, Reg.R11, Reg.R1, 8, 0)
    buf.StoreX(W32, Reg.R2, Reg.R1, 4, jsArrayElementsOffset, Reg.R0)  // gc-store: fresh
    buf.Add(Reg.R1, 1)
    buf.JumpTo(loopPos)
    buf.PatchHere(donePatch)

    buf.AddR(allocPtr, Reg.R9)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    buf.SubR(Reg.R2, heapBase)

    buf.MovImm(Reg.R0, int64 ((uint64 Js.Value.Tagged.jsUndefined)))
    buf.Store(Reg.R11, 0, Reg.R0)
    buf.Store(Reg.R11, 8, Reg.R2)
    buf.Mov(evalSp, Reg.R11)
    buf.Add(evalSp, 16)

    // Construct through the shared runtime path so bound functions and
    // Reflect.construct use the same receiver/prototype semantics.
    buf.Load(Reg.R7, evalSp, -24) // ctor
    buf.Load(Reg.R6, evalSp, -8)  // argsArray
    buf.MovImm(Reg.R2, int64 ((uint64 Js.Value.Tagged.jsUndefined)))
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitRootedRawBuiltinCall buf 0 3 "js_construct_apply"
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    buf.Sub(evalSp, 24)
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()
    writePerfMappedBuffer jit "b4_compileConstructNoThisFromStackWord" buf

let private compileObjectLiteralStaticWord (jit: JitCompiler) =
    // Input: R8 = descriptorAddr.
    let buf = B4Asm.Word(true)
    let minPropsCapacity = 4
    let objectHeader = packedHeapHeader heapTagObject heapMagicStandard 4
    let propsHeaderBase = int64 (packedHeapHeaderBase heapTagProps heapMagicStandard)

    // cap = max(shape.SlotCount, 16); propsBytes = align8(4 + cap * 4)
    buf.Load32(Reg.R9, Reg.R8, 4)
    let capOkPatch = buf.Branch(C.cmpI Ge Reg.R9 minPropsCapacity)
    buf.MovImm(Reg.R9, int64 ((uint64 minPropsCapacity)))
    buf.PatchHere(capOkPatch)
    buf.Mov(Reg.R11, Reg.R9)
    buf.Shl(Reg.R11, 2)
    buf.Add(Reg.R11, 11)
    buf.And(Reg.R11, -8)

    // Room for the object (24) and its props array (R11)? The property values are
    // on the eval stack, hence roots; R8 (static shape record) and R9 are not heap values.
    buf.Mov(Reg.R0, allocPtr)
    buf.AddR(Reg.R0, Reg.R11)
    buf.Add(Reg.R0, 24)
    buf.Load(Reg.R1, heapBase, allocEndDisp)
    let literalRoomPatch = buf.Branch(C.cmpR Le Reg.R0 Reg.R1)
    emitWordAllocationSlowPath buf [ Reg.R8; Reg.R9; Reg.R11 ]
    emitAllocationHardLimitCheck buf Reg.R11 24
    buf.PatchHere(literalRoomPatch)

    buf.Mov(Reg.R2, allocPtr)
    buf.Mov(Reg.R0, allocPtr)
    buf.SubR(Reg.R0, heapBase)
    buf.MovImm(Reg.R1, int64 ((uint64 objectHeader)))
    buf.Store32(Reg.R2, 0, Reg.R1)  // gc-store: fresh
    buf.Load32(Reg.R11, Reg.R8, 0)
    buf.Store32(Reg.R2, 4, Reg.R11)  // gc-store: fresh
    buf.Mov(Reg.R1, Reg.R0)
    buf.Add(Reg.R1, 24)
    buf.Store32(Reg.R2, 8, Reg.R1)  // gc-store: fresh
    buf.Zero(Reg.R1)
    buf.Store32(Reg.R2, 12, Reg.R1)  // gc-store: fresh
    buf.Store32(Reg.R2, 16, Reg.R1)  // gc-store: fresh

    buf.Mov(Reg.R10, Reg.R2)
    buf.Add(Reg.R10, 24)
    buf.Mov(Reg.R1, Reg.R9)
    buf.Shl(Reg.R1, 16)
    buf.Or(Reg.R1, (int propsHeaderBase))
    buf.Store32(Reg.R10, 0, Reg.R1)  // gc-store: fresh

    // Initialize props slots to undefined.
    buf.Zero(Reg.R1)
    buf.MovImm(Reg.R15, int64 ((uint64 Js.Value.Tagged.jsUndefined)))
    let zeroLoopPos = buf.Position
    let zeroDonePatch = buf.Branch(C.cmpR Le Reg.R9 Reg.R1)
    buf.StoreX(W32, Reg.R10, Reg.R1, 4, 4, Reg.R15)  // gc-store: fresh
    buf.Add(Reg.R1, 1)
    buf.JumpTo(zeroLoopPos)
    buf.PatchHere(zeroDonePatch)

    buf.Load(Reg.R1, heapBase, objectProtoDisp)
    buf.MovImm(Reg.R15, int64 ((uint64 Js.Value.Tagged.jsNull)))
    buf.MovIf(C.cmpI Eq Reg.R1 0, Reg.R1, Reg.R15)
    buf.Store32(Reg.R10, 4, Reg.R1)  // gc-store: fresh

    buf.Load32(Reg.R15, Reg.R8, 8)
    buf.Mov(Reg.R6, evalSp)
    buf.Mov(Reg.R0, Reg.R15)
    buf.Shl(Reg.R0, 3)
    buf.SubR(Reg.R6, Reg.R0)
    buf.Zero(Reg.R1)
    let fillLoopPos = buf.Position
    let fillDonePatch = buf.Branch(C.cmpR Le Reg.R15 Reg.R1)
    buf.LoadX(W32, false, Reg.R0, Reg.R8, Reg.R1, 4, 16)
    buf.LoadX(W32, false, Reg.R7, Reg.R6, Reg.R1, 8, 0)
    buf.StoreX(W32, Reg.R10, Reg.R0, 4, 4, Reg.R7)  // gc-store: fresh
    buf.Add(Reg.R1, 1)
    buf.JumpTo(fillLoopPos)
    buf.PatchHere(fillDonePatch)

    buf.Mov(Reg.R11, Reg.R9)
    buf.Shl(Reg.R11, 2)
    buf.Add(Reg.R11, 11)
    buf.And(Reg.R11, -8)
    buf.Add(Reg.R11, 24)
    buf.AddR(allocPtr, Reg.R11)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    buf.Mov(Reg.R0, Reg.R2)
    buf.SubR(Reg.R0, heapBase)
    buf.Mov(Reg.R1, Reg.R15)
    buf.Shl(Reg.R1, 3)
    buf.SubR(evalSp, Reg.R1)
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()
    writePerfMappedBuffer jit "b4_compileObjectLiteralStaticWord" buf

let private compileThrowWord (jit: JitCompiler) =
    let buf = B4Asm.Word(false)
    buf.Sub(evalSp, 8)
    buf.Load(Reg.R0, evalSp, 0)
    emitThrowValueInRaxForWord buf
    writePerfMappedBuffer jit "b4_compileThrowWord" buf

/// A one-argument builtin called by address: (a -- result). `fastPath`, when given,
/// runs first with the operand in RDI: it leaves the result in RAX, or branches to the
/// slow-path patches it records (RDI intact), which call the builtin.
let private compileUnaryBuiltinWordWith (jit: JitCompiler) (builtinName: string) fastPath =
    let buf = B4Asm.Word(true)
    buf.Sub(evalSp, 8)
    buf.Load(Reg.R7, evalSp, 0)
    match fastPath with
    | Some (emitFastPath: B4Asm -> (Site -> unit) -> unit) ->
        let slowPatches = System.Collections.Generic.List<Site>()
        emitFastPath buf slowPatches.Add
        buf.Store(evalSp, 0, Reg.R0)
        buf.Add(evalSp, 8)
        buf.Return()
        let slowPos = buf.Position
        buf.PatchAllTo(slowPatches, slowPos)
    | None -> ()
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    if builtinCallNeedsRootFrame builtinName then
        emitRootedRawBuiltinCall buf 8 1 builtinName
    else
        emitCallWithStackArgs buf [ Reg.R7 ] (fun () -> emitRawCall buf builtinName)
        buf.Mov32(Reg.R0, Reg.R0)
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()
    writePerfMappedBuffer jit "b4_compileUnaryBuiltinWord" buf

let private compileUnaryBuiltinWord (jit: JitCompiler) (builtinName: string) =
    compileUnaryBuiltinWordWith jit builtinName None

let private compileNullaryBuiltinWord (jit: JitCompiler) (builtinName: string) =
    let buf = B4Asm.Word(true)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    if builtinCallNeedsRootFrame builtinName then
        emitRootedRawBuiltinCall buf 0 0 builtinName
    else
        emitCallWithStackArgs buf [  ] (fun () -> emitRawCall buf builtinName)
        buf.Mov32(Reg.R0, Reg.R0)
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()
    writePerfMappedBuffer jit "b4_compileNullaryBuiltinWord" buf

let private compileBinaryBuiltinWord (jit: JitCompiler) (builtinName: string) (invertBool: bool) (swapOperands: bool) =
    let buf = B4Asm.Word(true)
    buf.Sub(evalSp, 16)
    if swapOperands then
        buf.Load(Reg.R7, evalSp, 8)
        buf.Load(Reg.R6, evalSp, 0)
    else
        buf.Load(Reg.R7, evalSp, 0)
        buf.Load(Reg.R6, evalSp, 8)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    if builtinCallNeedsRootFrame builtinName then
        emitRootedRawBuiltinCall buf 16 2 builtinName
    else
        emitCallWithStackArgs buf [ Reg.R7; Reg.R6 ] (fun () -> emitRawCall buf builtinName)
        buf.Mov32(Reg.R0, Reg.R0)
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    if invertBool then
        buf.Mov(Reg.R11, Reg.R0)
        buf.MovImm(Reg.R0, int64 ((uint64 (Js.Value.Tagged.mkBool true))))
        buf.MovImm(Reg.R2, int64 ((uint64 (Js.Value.Tagged.mkBool false))))
        buf.MovIf(C.cmpI Eq Reg.R11 (int32 (Js.Value.Tagged.mkBool true)), Reg.R0, Reg.R2)
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()
    writePerfMappedBuffer jit "b4_compileBinaryBuiltinWord" buf

/// Three- and four-argument stack builtin calls always publish a root frame.
let private compileMultiArgBuiltinWord (jit: JitCompiler) (builtinName: string) arity =
    let buf = B4Asm.Word(true)
    buf.Sub(evalSp, (8 * arity))
    buf.Load(Reg.R7, evalSp, 0)
    buf.Load(Reg.R6, evalSp, 8)
    buf.Load(Reg.R2, evalSp, 16)
    if arity = 4 then buf.Load(Reg.R1, evalSp, 24)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitRootedRawBuiltinCall buf (8 * arity) arity builtinName
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()
    writePerfMappedBuffer jit "b4_compileMultiArgBuiltinWord" buf

/// The stack-cache form of compileUnaryBuiltinWordWith. A fast path must leave RDX
/// (the cached second slot) and RDI alone.
let private compileUnaryBuiltinCachedWordWith (jit: JitCompiler) (builtinName: string) depth fastPath =
    let depth = min 2 (max 0 depth)
    let buf = B4Asm.Word(true)
    if depth >= 2 then
        buf.Store(evalSp, -16, Reg.R2)
    if depth >= 1 then
        buf.Store(evalSp, -8, Reg.R0)
        buf.Mov(Reg.R7, Reg.R0)
    else
        buf.Load(Reg.R7, evalSp, -8)
    match fastPath with
    | Some (emitFastPath: B4Asm -> (Site -> unit) -> unit) ->
        let slowPatches = System.Collections.Generic.List<Site>()
        emitFastPath buf slowPatches.Add
        buf.Return()
        let slowPos = buf.Position
        buf.PatchAllTo(slowPatches, slowPos)
    | None -> ()
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    if builtinCallNeedsRootFrame builtinName then
        emitRootedRawBuiltinCall buf 0 1 builtinName
    else
        emitCallWithStackArgs buf [ Reg.R7 ] (fun () -> emitRawCall buf builtinName)
        buf.Mov32(Reg.R0, Reg.R0)
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    if depth >= 2 then
        buf.Load(Reg.R2, evalSp, -16)
    buf.Return()
    writePerfMappedBuffer jit "b4_compileUnaryBuiltinCachedWord" buf

let private compileUnaryBuiltinCachedWord (jit: JitCompiler) (builtinName: string) depth =
    compileUnaryBuiltinCachedWordWith jit builtinName depth None

let private compileBinaryBuiltinCachedWord (jit: JitCompiler) (builtinName: string) (invertBool: bool) (swapOperands: bool) depth =
    let depth = min 2 (max 0 depth)
    let buf = B4Asm.Word(true)
    if depth >= 2 then
        buf.Store(evalSp, -16, Reg.R2)
        buf.Store(evalSp, -8, Reg.R0)
    elif depth >= 1 then
        buf.Store(evalSp, -8, Reg.R0)

    match depth, swapOperands with
    | d, false when d >= 2 ->
        buf.Mov(Reg.R7, Reg.R2)
        buf.Mov(Reg.R6, Reg.R0)
    | 1, false ->
        buf.Load(Reg.R7, evalSp, -16)
        buf.Mov(Reg.R6, Reg.R0)
    | _, false ->
        buf.Load(Reg.R7, evalSp, -16)
        buf.Load(Reg.R6, evalSp, -8)
    | d, true when d >= 2 ->
        buf.Mov(Reg.R7, Reg.R0)
        buf.Mov(Reg.R6, Reg.R2)
    | 1, true ->
        buf.Mov(Reg.R7, Reg.R0)
        buf.Load(Reg.R6, evalSp, -16)
    | _, true ->
        buf.Load(Reg.R7, evalSp, -8)
        buf.Load(Reg.R6, evalSp, -16)

    buf.Store(heapBase, allocPtrDisp, allocPtr)
    if builtinCallNeedsRootFrame builtinName then
        emitRootedRawBuiltinCall buf 0 2 builtinName
    else
        emitCallWithStackArgs buf [ Reg.R7; Reg.R6 ] (fun () -> emitRawCall buf builtinName)
        buf.Mov32(Reg.R0, Reg.R0)
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    if invertBool then
        buf.Mov(Reg.R11, Reg.R0)
        buf.MovImm(Reg.R0, int64 ((uint64 (Js.Value.Tagged.mkBool true))))
        buf.MovImm(Reg.R2, int64 ((uint64 (Js.Value.Tagged.mkBool false))))
        buf.MovIf(C.cmpI Eq Reg.R11 (int32 (Js.Value.Tagged.mkBool true)), Reg.R0, Reg.R2)
    buf.Sub(evalSp, 8)
    buf.Return()
    writePerfMappedBuffer jit "b4_compileBinaryBuiltinCachedWord" buf

let private emitTypeofCodeReturn (buf: B4Asm) (donePatches: ResizeArray<Site>) code =
    buf.MovImm32(Reg.R0, (uint32 code))
    donePatches.Add(buf.Jump())

let private emitTypeofCodeFromRdi (buf: B4Asm) =
    let donePatches = ResizeArray<Site>()
    buf.Mov32(Reg.R7, Reg.R7)
    buf.Zero(Reg.R0) // default: "undefined"
    buf.Mov(Reg.R1, Reg.R7)
    buf.And(Reg.R1, 7)

    let notSmiPatch = buf.Branch(C.cmpI Ne Reg.R1 1)
    emitTypeofCodeReturn buf donePatches typeofNumberCode

    buf.PatchHere(notSmiPatch)
    let notNullPatch = buf.Branch(C.cmpI Ne Reg.R1 2)
    emitTypeofCodeReturn buf donePatches typeofObjectCode

    buf.PatchHere(notNullPatch)
    donePatches.Add(buf.Branch(C.cmpI Eq Reg.R1 3))

    let falseBoolPatch = buf.Branch(C.cmpI Eq Reg.R1 4)
    let notBoolPatch = buf.Branch(C.cmpI Ne Reg.R1 5)
    buf.PatchHere(falseBoolPatch)
    emitTypeofCodeReturn buf donePatches typeofBooleanCode

    buf.PatchHere(notBoolPatch)
    let notImmediateSymbolPatch = buf.Branch(C.cmpI Ne Reg.R1 6)
    emitTypeofCodeReturn buf donePatches typeofSymbolCode

    buf.PatchHere(notImmediateSymbolPatch)
    donePatches.Add(buf.Branch(C.cmpI Ne Reg.R1 0))
    donePatches.Add(buf.Branch(C.isZero Reg.R7))

    buf.Mov(Reg.R8, Reg.R7)
    buf.AddR(Reg.R8, heapBase)
    let heapLoopPos = buf.Position
    buf.Load32(Reg.R1, Reg.R8, 0)
    buf.And(Reg.R1, 0xFF)
    let heapResolvedPatch = buf.Branch(C.cmpI Ne Reg.R1 7)
    buf.Load32(Reg.R8, Reg.R8, 4)
    buf.AddR(Reg.R8, heapBase)
    buf.JumpTo(heapLoopPos)

    buf.PatchHere(heapResolvedPatch)
    let heapNotNumberPatch = buf.Branch(C.cmpI Ne Reg.R1 0)
    emitTypeofCodeReturn buf donePatches typeofNumberCode

    buf.PatchHere(heapNotNumberPatch)
    let heapNotStringPatch = buf.Branch(C.cmpI Ne Reg.R1 1)
    emitTypeofCodeReturn buf donePatches typeofStringCode

    buf.PatchHere(heapNotStringPatch)
    let heapNotFunctionPatch = buf.Branch(C.cmpI Ne Reg.R1 3)
    emitTypeofCodeReturn buf donePatches typeofFunctionCode

    buf.PatchHere(heapNotFunctionPatch)
    let heapNotSymbolPatch = buf.Branch(C.cmpI Ne Reg.R1 5)
    emitTypeofCodeReturn buf donePatches typeofSymbolCode
    buf.PatchHere(heapNotSymbolPatch)
    // A Proxy has object storage but is callable when its target is callable.
    let heapNotObjectPatch = buf.Branch(C.cmpI Ne Reg.R1 2)
    buf.Load32(Reg.R1, Reg.R8, 4)
    let notProxyPatch = buf.Branch(C.cmpI Ne Reg.R1 (int Js.Object.Shape.registry.ProxyShape.Id))
    buf.Load32(Reg.R8, Reg.R8, 12)
    buf.AddR(Reg.R8, heapBase)
    buf.JumpTo(heapLoopPos)
    buf.PatchHere(notProxyPatch)
    buf.PatchHere(heapNotObjectPatch)

    buf.MovImm32(Reg.R0, (uint32 typeofObjectCode))

    let donePos = buf.Position
    for patch in donePatches do
        buf.PatchTo(patch, donePos)

let private emitTypeofCompareFromRdi (buf: B4Asm) expectedCode invertBool =
    emitTypeofCodeFromRdi buf
    buf.SetCond(C.cmpI (if invertBool then Ne else Eq) Reg.R0 expectedCode, Reg.R0)
    buf.Or(Reg.R0, 4)

let private compileTypeofCompareWord (jit: JitCompiler) expectedCode invertBool =
    let buf = B4Asm.Word(false)
    buf.Sub(evalSp, 8)
    buf.Load(Reg.R7, evalSp, 0)
    emitTypeofCompareFromRdi buf expectedCode invertBool
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()
    writePerfMappedBuffer jit "b4_compileTypeofCompareWord" buf

let private compileTypeofCompareCachedWord (jit: JitCompiler) expectedCode invertBool depth =
    let depth = min 2 (max 0 depth)
    let buf = B4Asm.Word(false)
    if depth >= 1 then
        buf.Mov(Reg.R7, Reg.R0)
    else
        buf.Load(Reg.R7, evalSp, -8)
    emitTypeofCompareFromRdi buf expectedCode invertBool
    buf.Return()
    writePerfMappedBuffer jit "b4_compileTypeofCompareCachedWord" buf

let private compileTypeofWord (jit: JitCompiler) =
    compileUnaryBuiltinWord jit "js_typeof"

let private compilePushNumberWord (jit: JitCompiler) =
    // Input: RDI = IEEE-754 f64 bits (already known non-Smi float constant).
    let buf = B4Asm.Word(true)
    // Fast path: bump-allocate 16-byte HeapNumber directly if R12 + 16 <= allocEnd.
    buf.Mov(Reg.R0, allocPtr)
    buf.Add(Reg.R0, 16)
    buf.Load(Reg.R1, heapBase, allocEndDisp)
    let jgSlow = buf.Branch(C.cmpR Gt Reg.R0 Reg.R1)
    buf.Mov(Reg.R0, allocPtr)
    buf.SubR(Reg.R0, heapBase)
    buf.MovImm32(Reg.R1, freshHeapNumberHeader)
    buf.Store32(allocPtr, 0, Reg.R1)  // gc-store: fresh
    buf.Store(allocPtr, 4, Reg.R7)    // gc-store: fresh
    buf.Add(allocPtr, 16)
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()
    buf.PatchHere(jgSlow)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    // num_from_f64_bits allocates a heap number, so it can collect: root the frame.
    emitRootedRawBuiltinCall buf 0 1 "num_from_f64_bits"
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()
    writePerfMappedBuffer jit "b4_compilePushNumberWord" buf

/// Operand-tag check for Smi+Smi binops.  Branches to slowLabel hooks if
/// either RDI or RSI is not a Smi (low 3 bits != 001).
let private emitSmiSmiTagCheck (buf: B4Asm) (recordSlowPatch: Site -> unit) =
    buf.Mov(Reg.R0, Reg.R7)
    buf.And(Reg.R0, 7)
    recordSlowPatch (buf.Branch(C.cmpI Ne Reg.R0 1))
    buf.Mov(Reg.R0, Reg.R6)
    buf.And(Reg.R0, 7)
    recordSlowPatch (buf.Branch(C.cmpI Ne Reg.R0 1))

/// Emit a Smi+Smi fast path for `+`. Operands in RDI and RSI (left intact on miss);
/// result in RAX on success. On miss branches to slowLabel.
let private emitSmiSmiAddFastPath (buf: B4Asm) (recordSlowPatch: Site -> unit) =
    emitSmiSmiTagCheck buf recordSlowPatch
    buf.Mov(Reg.R1, Reg.R7)
    buf.Sub(Reg.R1, 1)
    recordSlowPatch (buf.Branch(CAddOverflows(W32, Reg.R1, Reg.R1, Rg Reg.R6)))
    buf.Mov(Reg.R0, Reg.R1)
    buf.Sext32(Reg.R0, Reg.R0)

/// Emit a Smi-Smi fast path for `-`. Operands in RDI and RSI (left intact on miss); result in RAX.
let private emitSmiSmiSubFastPath (buf: B4Asm) (recordSlowPatch: Site -> unit) =
    emitSmiSmiTagCheck buf recordSlowPatch
    buf.Mov(Reg.R1, Reg.R7)
    recordSlowPatch (buf.Branch(CSubOverflows(W32, Reg.R1, Reg.R1, Rg Reg.R6)))
    buf.Or(Reg.R1, 1)
    buf.Mov(Reg.R0, Reg.R1)
    buf.Sext32(Reg.R0, Reg.R0)

/// Convert Smi or non-forwarded HeapNumber in `srcReg` (`RDI` or `RSI`, left intact) into `xmm`.
/// Clobbers `RAX` and `RCX`. Any other tag/forwarding marker jumps to `recordSlowPatch`.
let private emitLoadValueAsDouble (buf: B4Asm) (srcReg: Reg) (xmm: FReg) (recordSlowPatch: Site -> unit) =
    buf.Mov(Reg.R0, srcReg)
    buf.And(Reg.R0, 7)
    let jneNotSmi = buf.Branch(C.cmpI Ne Reg.R0 1)
    buf.Mov(Reg.R1, srcReg)
    buf.Sext32(Reg.R1, Reg.R1)
    buf.Sar(Reg.R1, 3)
    buf.Emit(buf.Masm.IntToFloat(true, W64, Double, xmm, Reg.R1))
    let jmpLoaded = buf.Jump()
    buf.PatchHere(jneNotSmi)
    recordSlowPatch (buf.Branch(C.notZero Reg.R0))
    buf.Mov(Reg.R1, srcReg)
    buf.Mov32(Reg.R1, Reg.R1)
    recordSlowPatch (buf.Branch(C.isZero Reg.R1))
    buf.AddR(Reg.R1, heapBase)
    buf.Load32(Reg.R0, Reg.R1, 0)
    buf.And(Reg.R0, 0xFF)
    recordSlowPatch (buf.Branch(C.notZero Reg.R0))
    buf.FLoad(xmm, Reg.R1, 4)
    buf.PatchHere(jmpLoaded)

/// SSE2 float64 binary operation fast path for `(Smi|HeapNumber, Smi|HeapNumber)` in `RDI, RSI`.
/// Leaves result in `RAX` (canonical Smi when exact integer in int29 range, else 16-byte HeapNumber).
let private emitFloatBinaryFastPath (buf: B4Asm) (op: FBinOp) (recordSlowPatch: Site -> unit) =
    emitLoadValueAsDouble buf Reg.R7 FReg.F0 recordSlowPatch
    emitLoadValueAsDouble buf Reg.R6 FReg.F1 recordSlowPatch
    buf.Emit(buf.Masm.FBin(op, Double, FReg.F0, FReg.F0, FReg.F1))
    let allocPatches = ResizeArray<Site>()
    // Exact integer? Truncate (NaN / out of range -> INT64_MIN, which never
    // round-trips to an in-range value) and compare the round trip; FNe is
    // true for NaN.
    buf.Emit(buf.Masm.FloatToInt(MinOnInvalid, true, W64, Double, Reg.R1, FReg.F0))
    buf.Emit(buf.Masm.IntToFloat(true, W64, Double, FReg.F1, Reg.R1))
    allocPatches.Add(buf.Branch(CFloat(FNe, Double, FReg.F0, FReg.F1)))
    // Preserve -0.0 as HeapNumber rather than canonicalizing to Smi 0.
    let jneNonZero = buf.Branch(C.notZero Reg.R1)
    buf.Emit(buf.Masm.FBitsToReg(Double, Reg.R0, FReg.F0))
    allocPatches.Add(buf.Branch(C.cmpI Lt Reg.R0 0))
    buf.PatchHere(jneNonZero)
    allocPatches.Add(buf.Branch(C.cmpI Ge Reg.R1 0x10000000))
    allocPatches.Add(buf.Branch(C.cmpI Lt Reg.R1 (-0x10000000)))
    buf.Mov(Reg.R0, Reg.R1)
    buf.Shl(Reg.R0, 3)
    buf.Or(Reg.R0, 1)
    buf.Sext32(Reg.R0, Reg.R0)
    let jmpDone = buf.Jump()

    let allocPos = buf.Position
    buf.PatchAllTo(allocPatches, allocPos)
    buf.Mov(Reg.R0, allocPtr)
    buf.Add(Reg.R0, 16)
    buf.Load(Reg.R1, heapBase, allocEndDisp)
    recordSlowPatch (buf.Branch(C.cmpR Gt Reg.R0 Reg.R1))
    buf.Mov(Reg.R0, allocPtr)
    buf.SubR(Reg.R0, heapBase)
    buf.MovImm32(Reg.R1, freshHeapNumberHeader)
    buf.Store32(allocPtr, 0, Reg.R1)  // gc-store: fresh
    buf.Emit(buf.Masm.FBitsToReg(Double, Reg.R1, FReg.F0))
    buf.Store(allocPtr, 4, Reg.R1)    // gc-store: fresh
    buf.Add(allocPtr, 16)
    buf.PatchHere(jmpDone)

let private emitSmiAndFloatBinaryFastPath
    (emitSmi: B4Asm -> (Site -> unit) -> unit)
    (op: FBinOp)
    (buf: B4Asm)
    (recordSlowPatch: Site -> unit) =
    let smiMiss = ResizeArray<Site>()
    emitSmi buf smiMiss.Add
    let jmpDone = buf.Jump()
    let floatPos = buf.Position
    buf.PatchAllTo(smiMiss, floatPos)
    emitFloatBinaryFastPath buf op recordSlowPatch
    buf.PatchHere(jmpDone)

/// Emit the Smi fast path of unary `-`. Operand in RDI (left intact), result in RAX.
/// x = v<<3 | 1, so -x tagged is (-v)<<3 | 1 = 2 - x. Smi 0 (whose negation is the
/// heap number -0) and the smallest Smi (2 - x overflows) take the slow path.
let private emitSmiNegFastPath (buf: B4Asm) (recordSlowPatch: Site -> unit) =
    buf.Mov(Reg.R0, Reg.R7)
    buf.And(Reg.R0, 7)
    recordSlowPatch (buf.Branch(C.cmpI Ne Reg.R0 1))
    buf.Mov(Reg.R0, Reg.R7)
    buf.Mov32(Reg.R0, Reg.R0)
    recordSlowPatch (buf.Branch(C.cmpI Eq Reg.R0 (int32 (Js.Value.Tagged.mkSmi 0))))
    buf.MovImm32(Reg.R0, 2u)
    recordSlowPatch (buf.Branch(CSubOverflows(W32, Reg.R0, Reg.R0, Rg Reg.R7)))
    buf.Sext32(Reg.R0, Reg.R0)

/// `++` / `--` of a Smi (js_increment / js_decrement): the tagged value plus or minus
/// one Smi step in 32 bits; not a Smi or an overflow is the builtin.
let private emitSmiStepFastPath (step: int) (buf: B4Asm) (recordSlowPatch: Site -> unit) =
    buf.Mov(Reg.R0, Reg.R7)
    buf.And(Reg.R0, 7)
    recordSlowPatch (buf.Branch(C.cmpI Ne Reg.R0 1))
    buf.Mov(Reg.R0, Reg.R7)
    recordSlowPatch (buf.Branch(CAddOverflows(W32, Reg.R0, Reg.R0, Imm(int64 (step <<< 3)))))
    buf.Sext32(Reg.R0, Reg.R0)

/// Emit a Smi-Smi fast path for a signed comparison.  Both operands must be
/// Smi; the result is jsTrue/jsFalse based on `setccByte(rdi cmp rsi)`.
let private emitSmiSmiCompareFastPath
    (cmp: Cmp)
    (buf: B4Asm)
    (recordSlowPatch: Site -> unit) =
    emitSmiSmiTagCheck buf recordSlowPatch
    buf.SetCond(C.cmpR32 cmp Reg.R7 Reg.R6, Reg.R0)
    // OR rax, 4 -> jsFalse (4) when al was 0, jsTrue (5) when al was 1.
    buf.Or(Reg.R0, 4)

/// Fast path for `<` and `<=` on (Smi, Smi), (String, String), and (Smi|HeapNumber, Smi|HeapNumber).
/// Operands arrive in RDI and RSI; result in RAX (jsTrue=5 / jsFalse=4). Clobbers RAX, RCX, RDX, R8, Xmm0, Xmm1.
let private emitRelLtOrLeFastPath (isLe: bool) (buf: B4Asm) (recordSlowPatch: Site -> unit) =
    let notBothSmi = ResizeArray<Site>()
    let tryFloat = ResizeArray<Site>()
    let donePatches = ResizeArray<Site>()

    // 1. Smi-Smi check (same tag test as emitSmiSmiTagCheck, jumping locally on miss).
    emitSmiSmiTagCheck buf (fun p -> notBothSmi.Add p)
    buf.SetCond(C.cmpR32 (if isLe then Le else Lt) Reg.R7 Reg.R6, Reg.R0)
    buf.Or(Reg.R0, 4)
    donePatches.Add(buf.Jump())

    // 2. String-String fast path (non-forwarded strings, hdrTag = 1).
    let notSmiPos = buf.Position
    buf.PatchAllTo(notBothSmi, notSmiPos)
    buf.Mov(Reg.R0, Reg.R7)
    buf.And(Reg.R0, 7)
    tryFloat.Add(buf.Branch(C.notZero Reg.R0))
    buf.Mov32(Reg.R7, Reg.R7)
    tryFloat.Add(buf.Branch(C.isZero Reg.R7))
    buf.Mov(Reg.R0, Reg.R6)
    buf.And(Reg.R0, 7)
    tryFloat.Add(buf.Branch(C.notZero Reg.R0))
    buf.Mov32(Reg.R6, Reg.R6)
    tryFloat.Add(buf.Branch(C.isZero Reg.R6))

    buf.Mov(Reg.R1, Reg.R7)
    buf.AddR(Reg.R1, heapBase)
    buf.Load32(Reg.R2, Reg.R1, 0)
    buf.Mov(Reg.R0, Reg.R2)
    buf.And(Reg.R0, 0xFF)
    tryFloat.Add(buf.Branch(C.cmpI Ne Reg.R0 1))

    buf.Mov(Reg.R8, Reg.R6)
    buf.AddR(Reg.R8, heapBase)
    buf.Load32(Reg.R0, Reg.R8, 0)
    buf.Load8(Reg.R11, Reg.R8, 0)
    tryFloat.Add(buf.Branch(C.cmpI Ne Reg.R11 1))

    // Identical string reference -> immediate false (<) or true (<=).
    let jneDiffPtr = buf.Branch(C.cmpR32 Ne Reg.R7 Reg.R6)
    buf.MovImm32(Reg.R0, (if isLe then 5u else 4u))
    donePatches.Add(buf.Jump())
    buf.PatchHere(jneDiffPtr)

    buf.Shr(Reg.R2, 8) // aLen
    buf.Shr(Reg.R0, 8) // bLen
    let emptyPatches = ResizeArray<Site>()
    emptyPatches.Add(buf.Branch(C.isZero Reg.R2))
    let jneBothNonEmpty = buf.Branch(C.notZero Reg.R0)
    buf.PatchAllHere(emptyPatches)
    buf.SetCond(C.cmpR32 (if isLe then Le else Lt) Reg.R2 Reg.R0, Reg.R0)
    buf.And(Reg.R0, 1)
    buf.Or(Reg.R0, 4)
    donePatches.Add(buf.Jump())

    buf.PatchHere(jneBothNonEmpty)
    buf.Load32(Reg.R2, Reg.R1, 4)
    buf.And(Reg.R2, 0xFFFF)
    buf.Load32(Reg.R0, Reg.R8, 4)
    buf.And(Reg.R0, 0xFFFF)
    recordSlowPatch (buf.Branch(C.cmpR32 Eq Reg.R2 Reg.R0))
    buf.SetCond(C.cmpR32 LtU Reg.R2 Reg.R0, Reg.R0)
    buf.And(Reg.R0, 1)
    buf.Or(Reg.R0, 4)
    donePatches.Add(buf.Jump())

    // 3. Float64 (Smi | HeapNumber) fast path.
    let floatPos = buf.Position
    buf.PatchAllTo(tryFloat, floatPos)
    emitLoadValueAsDouble buf Reg.R7 FReg.F0 recordSlowPatch
    emitLoadValueAsDouble buf Reg.R6 FReg.F1 recordSlowPatch
    // Ordered relation: false when either side is NaN.
    buf.SetCond(CFloat((if isLe then FLe else FLt), Double, FReg.F0, FReg.F1), Reg.R0)
    buf.Or(Reg.R0, 4)

    buf.PatchAllHere(donePatches)

let private emitSmiSmiLtFastPath (buf: B4Asm) (recordSlowPatch: Site -> unit) =
    emitRelLtOrLeFastPath false buf recordSlowPatch

let private emitSmiSmiLeFastPath (buf: B4Asm) (recordSlowPatch: Site -> unit) =
    emitRelLtOrLeFastPath true buf recordSlowPatch

/// Conservative strict-equality fast path.  Strings and heap numbers still go
/// to the slow builtin because strings compare by contents and numbers need
/// NaN/+0/-0 handling; immediate values and object identity can be decided here.
let private emitStrictEqFastPath (buf: B4Asm) (recordSlowPatch: Site -> unit) =
    let truePatches = ResizeArray<Site>()
    let falsePatches = ResizeArray<Site>()
    let jmpTo (patches: ResizeArray<Site>) =
        patches.Add(buf.Jump())

    // Stack slots store compressed 32-bit JS values; upper halves can be stale
    // when a producer used a 32-bit store. Normalize before comparing or adding
    // the heap base.
    buf.Mov32(Reg.R7, Reg.R7)
    buf.Mov32(Reg.R6, Reg.R6)

    let jneNotSamePatch = buf.Branch(C.cmpR32 Ne Reg.R7 Reg.R6)

    // Same bits: true for immediates and same heap object/string.  Same heap
    // number can be NaN, so leave that one to the slow path.
    buf.Mov(Reg.R0, Reg.R7)
    buf.And(Reg.R0, 7)
    truePatches.Add(buf.Branch(C.cmpI Ne Reg.R0 0))
    truePatches.Add(buf.Branch(C.isZero Reg.R7))
    buf.Mov(Reg.R0, Reg.R7)
    buf.AddR(Reg.R0, heapBase)
    buf.Load32(Reg.R1, Reg.R0, 0)
    buf.And(Reg.R1, 0xFF)
    recordSlowPatch (buf.Branch(C.cmpI Eq Reg.R1 0))
    jmpTo truePatches

    let notSamePos = buf.Position
    buf.PatchTo(jneNotSamePatch, notSamePos)

    buf.Mov(Reg.R0, Reg.R7)
    buf.And(Reg.R0, 7)                    // tagA
    buf.Mov(Reg.R1, Reg.R6)
    buf.And(Reg.R1, 7)                    // tagB
    let jeSameTagPatch = buf.Branch(C.cmpR32 Eq Reg.R0 Reg.R1)

    // Different tags are false except Smi-vs-heap-number, which needs the
    // numeric slow path to decide e.g. 1 === 1.0.  Smi-vs-non-number-heap is
    // common in framework probes and can be decided without entering the
    // generic builtin.
    let jneTagANotSmiPatch = buf.Branch(C.cmpI Ne Reg.R0 1)
    let jeSmiVsHeapPatch = buf.Branch(C.cmpI Eq Reg.R1 0)
    jmpTo falsePatches

    let smiVsHeapPos = buf.Position
    buf.PatchTo(jeSmiVsHeapPatch, smiVsHeapPos)
    buf.Mov(Reg.R2, Reg.R6)
    buf.AddR(Reg.R2, heapBase)
    buf.Load32(Reg.R2, Reg.R2, 0)
    buf.And(Reg.R2, 0xFF)
    recordSlowPatch (buf.Branch(C.cmpI Eq Reg.R2 7))
    recordSlowPatch (buf.Branch(C.cmpI Eq Reg.R2 0))
    jmpTo falsePatches

    let tagANotSmiPos = buf.Position
    buf.PatchTo(jneTagANotSmiPatch, tagANotSmiPos)
    let jneTagANotHeapPatch = buf.Branch(C.cmpI Ne Reg.R0 0)
    let jeHeapVsSmiPatch = buf.Branch(C.cmpI Eq Reg.R1 1)
    jmpTo falsePatches

    let heapVsSmiPos = buf.Position
    buf.PatchTo(jeHeapVsSmiPatch, heapVsSmiPos)
    buf.Mov(Reg.R2, Reg.R7)
    buf.AddR(Reg.R2, heapBase)
    buf.Load32(Reg.R2, Reg.R2, 0)
    buf.And(Reg.R2, 0xFF)
    recordSlowPatch (buf.Branch(C.cmpI Eq Reg.R2 7))
    recordSlowPatch (buf.Branch(C.cmpI Eq Reg.R2 0))
    jmpTo falsePatches

    let tagANotHeapPos = buf.Position
    buf.PatchTo(jneTagANotHeapPatch, tagANotHeapPos)
    jmpTo falsePatches

    let sameTagPos = buf.Position
    buf.PatchTo(jeSameTagPatch, sameTagPos)
    falsePatches.Add(buf.Branch(C.cmpI Eq Reg.R0 1))
    falsePatches.Add(buf.Branch(C.cmpI Ne Reg.R0 0))

    // Different heap references.  Forwarded pointers, strings, and numbers
    // need slow handling; other heap values compare by identity and are false.
    buf.Mov(Reg.R2, Reg.R7)
    buf.AddR(Reg.R2, heapBase)
    buf.Load32(Reg.R2, Reg.R2, 0)
    buf.And(Reg.R2, 0xFF)
    recordSlowPatch (buf.Branch(C.cmpI Eq Reg.R2 7))
    buf.Mov(Reg.R10, Reg.R6)
    buf.AddR(Reg.R10, heapBase)
    buf.Load32(Reg.R10, Reg.R10, 0)
    buf.And(Reg.R10, 0xFF)
    recordSlowPatch (buf.Branch(C.cmpI Eq Reg.R10 7))
    falsePatches.Add(buf.Branch(C.cmpR32 Ne Reg.R2 Reg.R10))
    recordSlowPatch (buf.Branch(C.cmpI Eq Reg.R2 0))
    recordSlowPatch (buf.Branch(C.cmpI Eq Reg.R2 (int32 Js.QuoteLang.TypedPtr.Offsets.BytesBlockTag)))
    let jeBothStringsPatch = buf.Branch(C.cmpI Eq Reg.R2 1)
    jmpTo falsePatches

    let bothStringsPos = buf.Position
    buf.PatchTo(jeBothStringsPatch, bothStringsPos)
    buf.Mov(Reg.R1, Reg.R7)
    buf.AddR(Reg.R1, heapBase)
    buf.Load32(Reg.R1, Reg.R1, 0)
    buf.Shr(Reg.R1, 8)
    buf.Mov(Reg.R11, Reg.R6)
    buf.AddR(Reg.R11, heapBase)
    buf.Load32(Reg.R11, Reg.R11, 0)
    buf.Shr(Reg.R11, 8)
    falsePatches.Add(buf.Branch(C.cmpR32 Ne Reg.R1 Reg.R11))
    truePatches.Add(buf.Branch(C.isZero Reg.R1))
    recordSlowPatch (buf.Jump())

    let truePos = buf.Position
    buf.PatchAllTo(truePatches, truePos)
    buf.MovImm(Reg.R0, int64 ((uint64 (Js.Value.Tagged.mkBool true))))
    let doneFromTruePatch = buf.Jump()

    let falsePos = buf.Position
    buf.PatchAllTo(falsePatches, falsePos)
    buf.MovImm(Reg.R0, int64 ((uint64 (Js.Value.Tagged.mkBool false))))

    let donePos = buf.Position
    buf.PatchTo(doneFromTruePatch, donePos)

/// Smi & Smi: a = (av<<3)|1, b = (bv<<3)|1.  a & b = ((av&bv)<<3) | 1,
/// already the right encoding.
let private emitSmiSmiBitAndFastPath (buf: B4Asm) (recordSlowPatch: Site -> unit) =
    emitSmiSmiTagCheck buf recordSlowPatch
    buf.Mov(Reg.R0, Reg.R7)
    buf.AndR(Reg.R0, Reg.R6)

/// Smi | Smi: a | b = ((av|bv)<<3) | 1, already encoded.
let private emitSmiSmiBitOrFastPath (buf: B4Asm) (recordSlowPatch: Site -> unit) =
    emitSmiSmiTagCheck buf recordSlowPatch
    buf.Mov(Reg.R0, Reg.R7)
    buf.OrR(Reg.R0, Reg.R6)

/// Smi ^ Smi: a ^ b = ((av^bv)<<3) | 0 — XOR clears the duplicate tag bits.
/// Restore the Smi tag with OR 1.
let private emitSmiSmiBitXorFastPath (buf: B4Asm) (recordSlowPatch: Site -> unit) =
    emitSmiSmiTagCheck buf recordSlowPatch
    buf.Mov(Reg.R0, Reg.R7)
    buf.XorR(Reg.R0, Reg.R6)
    buf.Or(Reg.R0, 1)

/// Verify the value in RAX (64-bit signed) fits the 29-bit Smi range
/// [-2^28, 2^28 - 1] and re-encode it as a Smi. On overflow, jumps to slow.
let private emitSmiRangeCheckAndEncode (buf: B4Asm) (recordSlowPatch: Site -> unit) =
    recordSlowPatch (buf.Branch(C.cmpI Ge Reg.R0 0x10000000))
    recordSlowPatch (buf.Branch(C.cmpI Lt Reg.R0 (-0x10000000)))
    buf.Shl(Reg.R0, 3)
    buf.Or(Reg.R0, 1)

let private emitSmiSmiMulFastPath (buf: B4Asm) (recordSlowPatch: Site -> unit) =
    emitSmiSmiTagCheck buf recordSlowPatch
    buf.Mov(Reg.R1, Reg.R7)
    buf.Sext32(Reg.R1, Reg.R1)
    buf.Sar(Reg.R1, 3)
    buf.Mov(Reg.R0, Reg.R6)
    buf.Sext32(Reg.R0, Reg.R0)
    buf.Sar(Reg.R0, 3)
    buf.MulR(Reg.R1, Reg.R0)
    let jneNonZero = buf.Branch(C.notZero Reg.R1)
    buf.Mov(Reg.R0, Reg.R7)
    buf.XorR(Reg.R0, Reg.R6)
    buf.Sext32(Reg.R0, Reg.R0)
    recordSlowPatch (buf.Branch(C.cmpI Lt Reg.R0 0))   // -0 -> float/slow
    buf.PatchHere(jneNonZero)
    buf.Mov(Reg.R0, Reg.R1)
    emitSmiRangeCheckAndEncode buf recordSlowPatch

/// Smi << Smi: strip both tags, shift by (bv & 31), re-tag. Bail to slow
/// path if the result doesn't fit in the 29-bit Smi range.  Uses RCX as the
/// shift count (required by SHL r/m32, CL).
let private emitSmiSmiShlFastPath (buf: B4Asm) (recordSlowPatch: Site -> unit) =
    emitSmiSmiTagCheck buf recordSlowPatch
    buf.Mov(Reg.R1, Reg.R6)
    buf.Sar(Reg.R1, 3)
    buf.And(Reg.R1, 31)
    buf.Mov(Reg.R0, Reg.R7)
    buf.Sext32(Reg.R0, Reg.R0)
    buf.Sar(Reg.R0, 3)
    buf.ShlR32(Reg.R0, Reg.R1)
    buf.Sext32(Reg.R0, Reg.R0)
    emitSmiRangeCheckAndEncode buf recordSlowPatch

/// Smi >> Smi (arithmetic): result always fits since we're losing precision.
let private emitSmiSmiShrFastPath (buf: B4Asm) (recordSlowPatch: Site -> unit) =
    emitSmiSmiTagCheck buf recordSlowPatch
    buf.Mov(Reg.R1, Reg.R6)
    buf.Sar(Reg.R1, 3)
    buf.And(Reg.R1, 31)
    buf.Mov(Reg.R0, Reg.R7)
    buf.Sext32(Reg.R0, Reg.R0)
    buf.Sar(Reg.R0, 3)
    buf.SarR32(Reg.R0, Reg.R1)
    buf.Sext32(Reg.R0, Reg.R0)
    buf.Shl(Reg.R0, 3)
    buf.Or(Reg.R0, 1)

/// Smi >>> Smi (zero-extending shift): result is uint32, which may exceed
/// 2^28-1.  Bail to slow path on overflow so the slow path can allocate a
/// heap number.
let private emitSmiSmiUShrFastPath (buf: B4Asm) (recordSlowPatch: Site -> unit) =
    emitSmiSmiTagCheck buf recordSlowPatch
    buf.Mov(Reg.R1, Reg.R6)
    buf.Sar(Reg.R1, 3)
    buf.And(Reg.R1, 31)
    buf.Mov(Reg.R0, Reg.R7)
    buf.Sext32(Reg.R0, Reg.R0)
    buf.Sar(Reg.R0, 3)
    // Truncate to uint32 before the shift so SHR produces a logical right
    // shift of the unsigned representation.  movsxd-ing av first means
    // negative inputs have ffffffff80000000-style high bits; we re-truncate
    // to 32 bits by zero-extending with `mov eax, eax`.
    buf.Mov32(Reg.R0, Reg.R0)
    buf.ShrR32(Reg.R0, Reg.R1)
    // Result in EAX (zero-extended).  Range check: must be < 2^28 to encode.
    emitSmiRangeCheckAndEncode buf recordSlowPatch

let private compileAddWord (jit: JitCompiler) =
    let buf = B4Asm.Word(true)
    buf.Sub(evalSp, 16)
    buf.Load(Reg.R7, evalSp, 0)
    buf.Load(Reg.R6, evalSp, 8)
    let slowPatches = System.Collections.Generic.List<Site>()
    emitSmiAndFloatBinaryFastPath emitSmiSmiAddFastPath FAdd buf slowPatches.Add
    // Fast-path return: push result, bump R13 by one slot.
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()
    // Slow path stays on the JIT side.  The consumed operands are still live
    // inputs to js_add_slow, so include them in the transient root frame.
    let slowPos = buf.Position
    buf.PatchAllTo(slowPatches, slowPos)
    buf.Load(Reg.R7, evalSp, 0)
    buf.Load(Reg.R6, evalSp, 8)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitRootedRawBuiltinCall buf 16 2 "js_add_slow_runtime"
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()
    writePerfMappedBuffer jit "b4_compileAddWord" buf

let private compileAddCachedWord (jit: JitCompiler) depth =
    let depth = min 2 (max 0 depth)
    let buf = B4Asm.Word(true)
    // TOS/NOS are VM state, not caller-save temporaries.  Materialize cached
    // operands before the fast path so any slow raw call sees walkable homes.
    if depth >= 2 then
        buf.Store(evalSp, -16, Reg.R2)
        buf.Store(evalSp, -8, Reg.R0)
    elif depth >= 1 then
        buf.Store(evalSp, -8, Reg.R0)
    // Set up RDI = a, RSI = b from the cached/memory operands.  RSI is
    // preserved through the Smi+Smi fast path; RDI is clobbered.
    match depth with
    | d when d >= 2 ->
        // Top-2 = RDX (a), Top-1 = RAX (b).
        buf.Mov(Reg.R7, Reg.R2)
        buf.Mov(Reg.R6, Reg.R0)
    | 1 ->
        // Top-1 = [r13-16] (a, in memory), Top = RAX (b, cached).
        buf.Load(Reg.R7, evalSp, -16)
        buf.Mov(Reg.R6, Reg.R0)
    | _ ->
        buf.Load(Reg.R7, evalSp, -16)
        buf.Load(Reg.R6, evalSp, -8)
    let slowPatches = System.Collections.Generic.List<Site>()
    emitSmiAndFloatBinaryFastPath emitSmiSmiAddFastPath FAdd buf slowPatches.Add
    // Fast path: result already in RAX, pop one stack slot.
    buf.Sub(evalSp, 8)
    buf.Return()
    let slowPos = buf.Position
    buf.PatchAllTo(slowPatches, slowPos)
    // Slow path: recover both operands from flushed homes and stay entirely in
    // JIT code.  R13 still points at the old top, so consumedBytes=0 roots the
    // cached operands already materialized on the eval stack.
    buf.Load(Reg.R7, evalSp, -16)
    buf.Load(Reg.R6, evalSp, -8)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitRootedRawBuiltinCall buf 0 2 "js_add_slow_runtime"
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    buf.Sub(evalSp, 8)
    buf.Return()
    writePerfMappedBuffer jit "b4_compileAddCachedWord" buf

/// Compile a binary builtin word with a Smi+Smi fast path inlined before the
/// builtin call.  The fast-path emitter must leave the result in RAX (low 32
/// bits zero-extended) on success.
let private compileBinaryBuiltinWordWithFastPath
    (jit: JitCompiler)
    (builtinName: string)
    (invertBool: bool)
    (swapOperands: bool)
    (emitFastPath: B4Asm -> (Site -> unit) -> unit) =
    let buf = B4Asm.Word(true)
    buf.Sub(evalSp, 16)
    if swapOperands then
        buf.Load(Reg.R7, evalSp, 8)
        buf.Load(Reg.R6, evalSp, 0)
    else
        buf.Load(Reg.R7, evalSp, 0)
        buf.Load(Reg.R6, evalSp, 8)
    let slowPatches = System.Collections.Generic.List<Site>()
    emitFastPath buf slowPatches.Add
    if invertBool then
        buf.Mov(Reg.R11, Reg.R0)
        buf.MovImm(Reg.R0, int64 ((uint64 (Js.Value.Tagged.mkBool true))))
        buf.MovImm(Reg.R2, int64 ((uint64 (Js.Value.Tagged.mkBool false))))
        buf.MovIf(C.cmpI Eq Reg.R11 (int32 (Js.Value.Tagged.mkBool true)), Reg.R0, Reg.R2)
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()
    let slowPos = buf.Position
    buf.PatchAllTo(slowPatches, slowPos)
    if swapOperands then
        buf.Load(Reg.R7, evalSp, 8)
        buf.Load(Reg.R6, evalSp, 0)
    else
        buf.Load(Reg.R7, evalSp, 0)
        buf.Load(Reg.R6, evalSp, 8)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    if builtinCallNeedsRootFrame builtinName then
        emitRootedRawBuiltinCall buf 16 2 builtinName
    else
        emitCallWithStackArgs buf [ Reg.R7; Reg.R6 ] (fun () -> emitRawCall buf builtinName)
        buf.Mov32(Reg.R0, Reg.R0)
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    if invertBool then
        buf.Mov(Reg.R11, Reg.R0)
        buf.MovImm(Reg.R0, int64 ((uint64 (Js.Value.Tagged.mkBool true))))
        buf.MovImm(Reg.R2, int64 ((uint64 (Js.Value.Tagged.mkBool false))))
        buf.MovIf(C.cmpI Eq Reg.R11 (int32 (Js.Value.Tagged.mkBool true)), Reg.R0, Reg.R2)
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()
    writePerfMappedBuffer jit "b4_compileBinaryBuiltinWordWithFastPath" buf

/// Compile a cached binary builtin word with an inline Smi+Smi fast path.
/// Strategy: write the cached values back to memory in the prologue so that
/// (a) GC during the slow-path call sees the right values and (b) the slow
/// path can re-read from memory exactly like the uncached version.  The fast
/// path doesn't touch memory after that (it works on the registers we set
/// up), so the only extra cost vs the no-flush version is the memory stores.
let private compileBinaryBuiltinCachedWordWithFastPath
    (jit: JitCompiler)
    (builtinName: string)
    (invertBool: bool)
    (swapOperands: bool)
    depth
    (emitFastPath: B4Asm -> (Site -> unit) -> unit) =
    let depth = min 2 (max 0 depth)
    let buf = B4Asm.Word(true)
    // Flush stack cache to memory so the slow path can re-read operands.
    if depth >= 2 then
        buf.Store(evalSp, -16, Reg.R2)
        buf.Store(evalSp, -8, Reg.R0)
    elif depth >= 1 then
        buf.Store(evalSp, -8, Reg.R0)
    // Set up RDI/RSI from memory (matches uncached convention).
    if swapOperands then
        buf.Load(Reg.R7, evalSp, -8)
        buf.Load(Reg.R6, evalSp, -16)
    else
        buf.Load(Reg.R7, evalSp, -16)
        buf.Load(Reg.R6, evalSp, -8)
    let slowPatches = System.Collections.Generic.List<Site>()
    emitFastPath buf slowPatches.Add
    if invertBool then
        buf.Mov(Reg.R11, Reg.R0)
        buf.MovImm(Reg.R0, int64 ((uint64 (Js.Value.Tagged.mkBool true))))
        buf.MovImm(Reg.R2, int64 ((uint64 (Js.Value.Tagged.mkBool false))))
        buf.MovIf(C.cmpI Eq Reg.R11 (int32 (Js.Value.Tagged.mkBool true)), Reg.R0, Reg.R2)
    buf.Sub(evalSp, 8)
    buf.Return()
    let slowPos = buf.Position
    buf.PatchAllTo(slowPatches, slowPos)
    // Slow path: reload operands from memory (which we already flushed in the
    // prologue).  This mirrors compileBinaryBuiltinCachedWord's slow path.
    if swapOperands then
        buf.Load(Reg.R7, evalSp, -8)
        buf.Load(Reg.R6, evalSp, -16)
    else
        buf.Load(Reg.R7, evalSp, -16)
        buf.Load(Reg.R6, evalSp, -8)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    if builtinCallNeedsRootFrame builtinName then
        emitRootedRawBuiltinCall buf 0 2 builtinName
    else
        emitCallWithStackArgs buf [ Reg.R7; Reg.R6 ] (fun () -> emitRawCall buf builtinName)
        buf.Mov32(Reg.R0, Reg.R0)
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    if invertBool then
        buf.Mov(Reg.R11, Reg.R0)
        buf.MovImm(Reg.R0, int64 ((uint64 (Js.Value.Tagged.mkBool true))))
        buf.MovImm(Reg.R2, int64 ((uint64 (Js.Value.Tagged.mkBool false))))
        buf.MovIf(C.cmpI Eq Reg.R11 (int32 (Js.Value.Tagged.mkBool true)), Reg.R0, Reg.R2)
    buf.Sub(evalSp, 8)
    buf.Return()
    writePerfMappedBuffer jit "b4_compileBinaryBuiltinCachedWordWithFastPath" buf

let private getAddWord jit =
    if wordAddAddr = 0L then
        wordAddAddr <- compileAddWord jit
    wordAddAddr

let private getPushNumberWord jit =
    if wordPushNumberAddr = 0L then
        wordPushNumberAddr <- compilePushNumberWord jit
    wordPushNumberAddr

let private getTypeofWord jit =
    if wordTypeofAddr = 0L then
        wordTypeofAddr <- compileTypeofWord jit
    wordTypeofAddr

let private getTypeofCompareWord jit expectedCode invertBool =
    let key = (expectedCode, invertBool, -1)
    match typeofCompareWordAddrCache.TryGetValue key with
    | true, addr -> addr
    | _ ->
        let addr = compileTypeofCompareWord jit expectedCode invertBool
        typeofCompareWordAddrCache.[key] <- addr
        addr

let private getTypeofCompareCachedWord jit expectedCode invertBool depth =
    let depth = min 2 (max 0 depth)
    let key = (expectedCode, invertBool, depth)
    match typeofCompareWordAddrCache.TryGetValue key with
    | true, addr -> addr
    | _ ->
        let addr = compileTypeofCompareCachedWord jit expectedCode invertBool depth
        typeofCompareWordAddrCache.[key] <- addr
        addr

let private binaryBuiltinSmiFastPath = function
    | "js_sub_slow"
    | "js_sub_slow_runtime" -> Some(emitSmiAndFloatBinaryFastPath emitSmiSmiSubFastPath FSub)
    | "js_mul_slow"
    | "js_mul_slow_runtime" -> Some(emitSmiAndFloatBinaryFastPath emitSmiSmiMulFastPath FMul)
    | "js_div_slow"
    | "js_div_slow_runtime" -> Some(fun buf recSlow -> emitFloatBinaryFastPath buf FDiv recSlow)
    | "jsLessThan"   -> Some emitSmiSmiLtFastPath
    | "jsLessOrEqual" -> Some emitSmiSmiLeFastPath
    | "strictEqual"  -> Some emitStrictEqFastPath
    // For two smis, `==`/`!=` are identical to `===`/`!==` (both numeric value
    // compare; smis are never NaN). Non-smi operands fall through to loose_eq.
    | "loose_eq"     -> Some (emitSmiSmiCompareFastPath Eq)
    | "js_bitand"    -> Some emitSmiSmiBitAndFastPath
    | "js_bitor"     -> Some emitSmiSmiBitOrFastPath
    | "js_bitxor"    -> Some emitSmiSmiBitXorFastPath
    | "js_shl"       -> Some emitSmiSmiShlFastPath
    | "js_shr"       -> Some emitSmiSmiShrFastPath
    | "js_ushr"      -> Some emitSmiSmiUShrFastPath
    | _ -> None

let private getBinaryBuiltinWord jit builtinName invertBool =
    let key = (builtinName, invertBool, false)
    match binaryWordAddrCache.TryGetValue key with
    | true, addr -> addr
    | _ ->
        let addr =
            match binaryBuiltinSmiFastPath builtinName with
            | Some emitFastPath ->
                compileBinaryBuiltinWordWithFastPath jit builtinName invertBool false emitFastPath
            | None ->
                compileBinaryBuiltinWord jit builtinName invertBool false
        binaryWordAddrCache.[key] <- addr
        addr

let private getBinaryBuiltinWordSwapped jit builtinName invertBool =
    let key = (builtinName, invertBool, true)
    match binaryWordAddrCache.TryGetValue key with
    | true, addr -> addr
    | _ ->
        let addr =
            match binaryBuiltinSmiFastPath builtinName with
            | Some emitFastPath ->
                compileBinaryBuiltinWordWithFastPath jit builtinName invertBool true emitFastPath
            | None ->
                compileBinaryBuiltinWord jit builtinName invertBool true
        binaryWordAddrCache.[key] <- addr
        addr

/// Emit the Smi fast path of ToNumber (unary `+`, and so the old value of `x++` / `x--`): a Smi is its
/// own number. Operand in RDI (left intact), result in RAX.
let private emitSmiToNumberFastPath (buf: B4Asm) (recordSlowPatch: Site -> unit) =
    buf.Mov(Reg.R0, Reg.R7)
    buf.And(Reg.R0, 7)
    recordSlowPatch (buf.Branch(C.cmpI Ne Reg.R0 1))
    buf.Mov(Reg.R0, Reg.R7)

let private unaryBuiltinSmiFastPath = function
    | "js_neg_runtime" -> Some emitSmiNegFastPath
    | "to_number" | "to_number_runtime" | "to_numeric" -> Some emitSmiToNumberFastPath
    | "js_increment" -> Some(emitSmiStepFastPath 1)
    | "js_decrement" -> Some(emitSmiStepFastPath -1)
    | _ -> None

let private getUnaryBuiltinWord jit builtinName =
    match unaryWordAddrCache.TryGetValue builtinName with
    | true, addr -> addr
    | _ ->
        let addr = compileUnaryBuiltinWordWith jit builtinName (unaryBuiltinSmiFastPath builtinName)
        unaryWordAddrCache.[builtinName] <- addr
        addr

let private getMultiArgBuiltinWord jit builtinName arity =
    let key = struct (builtinName, arity)
    match multiArgWordAddrCache.TryGetValue key with
    | true, addr -> addr
    | _ ->
        let addr = compileMultiArgBuiltinWord jit builtinName arity
        multiArgWordAddrCache.[key] <- addr
        addr

let private getNullaryBuiltinWord jit builtinName =
    match nullaryWordAddrCache.TryGetValue builtinName with
    | true, addr -> addr
    | _ ->
        let addr = compileNullaryBuiltinWord jit builtinName
        nullaryWordAddrCache.[builtinName] <- addr
        addr

let private getBinaryBuiltinCachedWord jit builtinName invertBool swapOperands depth =
    let depth = min 2 (max 0 depth)
    let key = (builtinName, invertBool, swapOperands, depth)
    match binaryCachedWordAddrCache.TryGetValue key with
    | true, addr -> addr
    | _ ->
        let addr =
            match binaryBuiltinSmiFastPath builtinName with
            | Some emitFastPath ->
                compileBinaryBuiltinCachedWordWithFastPath
                    jit builtinName invertBool swapOperands depth emitFastPath
            | None ->
                compileBinaryBuiltinCachedWord jit builtinName invertBool swapOperands depth
        binaryCachedWordAddrCache.[key] <- addr
        addr

let private getUnaryBuiltinCachedWord jit builtinName depth =
    let depth = min 2 (max 0 depth)
    let key = (builtinName, depth)
    match unaryCachedWordAddrCache.TryGetValue key with
    | true, addr -> addr
    | _ ->
        let addr = compileUnaryBuiltinCachedWordWith jit builtinName depth (unaryBuiltinSmiFastPath builtinName)
        unaryCachedWordAddrCache.[key] <- addr
        addr

let private tryGetUnaryBuiltinSpec = function
    | Js.Lang.Ast.Not -> Some "js_not"
    // Updates (JsAstToJsIR): the value operations of `++` / `--`, in the shared runtime.
    | Js.Lang.Ast.PreInc -> Some "js_increment"
    | Js.Lang.Ast.PreDec -> Some "js_decrement"
    | Js.Lang.Ast.ToNumeric -> Some "to_numeric"
    | Js.Lang.Ast.BitNot -> Some "js_bitnot"
    | _ -> None

let private tryGetBinaryBuiltinSpec = function
    | Js.Lang.Ast.Sub -> Some("js_sub_slow_runtime", false, false)
    | Js.Lang.Ast.Mul -> Some("js_mul_slow_runtime", false, false)
    | Js.Lang.Ast.Div -> Some("js_div_slow_runtime", false, false)
    | Js.Lang.Ast.Mod -> Some("js_mod_slow_runtime", false, false)
    | Js.Lang.Ast.Exp -> Some("math_pow", false, false)
    | Js.Lang.Ast.Eq -> Some("loose_eq", false, false)
    | Js.Lang.Ast.Ne -> Some("loose_eq", true, false)
    | Js.Lang.Ast.StrictEq -> Some("strictEqual", false, false)
    | Js.Lang.Ast.StrictNe -> Some("strictEqual", true, false)
    | Js.Lang.Ast.Lt -> Some("jsLessThan", false, false)
    | Js.Lang.Ast.Gt -> Some("jsLessThan", false, true)
    | Js.Lang.Ast.Le -> Some("jsLessOrEqual", false, false)
    | Js.Lang.Ast.Ge -> Some("jsLessOrEqual", false, true)
    | Js.Lang.Ast.BitAnd -> Some("js_bitand", false, false)
    | Js.Lang.Ast.BitOr -> Some("js_bitor", false, false)
    | Js.Lang.Ast.BitXor -> Some("js_bitxor", false, false)
    | Js.Lang.Ast.Shl -> Some("js_shl", false, false)
    | Js.Lang.Ast.Shr -> Some("js_shr", false, false)
    | Js.Lang.Ast.UShr -> Some("js_ushr", false, false)
    | Js.Lang.Ast.In -> Some("js_in", false, false)
    | Js.Lang.Ast.InstanceOf -> Some("js_instanceof", false, false)
    | _ -> None

let private tryGetUnaryWordForOp jit = function
    | Js.Lang.Ast.Not -> Some(getUnaryBuiltinWord jit "js_not")
    | Js.Lang.Ast.BitNot -> Some(getUnaryBuiltinWord jit "js_bitnot")
    | Js.Lang.Ast.TypeOf -> Some(getTypeofWord jit)
    | _ -> None

let private tryGetBinaryWordForOp jit = function
    | Js.Lang.Ast.Add -> Some(getAddWord jit)
    | Js.Lang.Ast.Sub -> Some(getBinaryBuiltinWord jit "js_sub_slow_runtime" false)
    | Js.Lang.Ast.Mul -> Some(getBinaryBuiltinWord jit "js_mul_slow_runtime" false)
    | Js.Lang.Ast.Div -> Some(getBinaryBuiltinWord jit "js_div_slow_runtime" false)
    | Js.Lang.Ast.Mod -> Some(getBinaryBuiltinWord jit "js_mod_slow_runtime" false)
    | Js.Lang.Ast.Exp -> Some(getBinaryBuiltinWord jit "math_pow" false)
    | Js.Lang.Ast.Eq -> Some(getBinaryBuiltinWord jit "loose_eq" false)
    | Js.Lang.Ast.Ne -> Some(getBinaryBuiltinWord jit "loose_eq" true)
    | Js.Lang.Ast.StrictEq -> Some(getBinaryBuiltinWord jit "strictEqual" false)
    | Js.Lang.Ast.StrictNe -> Some(getBinaryBuiltinWord jit "strictEqual" true)
    | Js.Lang.Ast.Lt -> Some(getBinaryBuiltinWord jit "jsLessThan" false)
    | Js.Lang.Ast.Gt -> Some(getBinaryBuiltinWordSwapped jit "jsLessThan" false)
    | Js.Lang.Ast.Le -> Some(getBinaryBuiltinWord jit "jsLessOrEqual" false)
    | Js.Lang.Ast.Ge -> Some(getBinaryBuiltinWordSwapped jit "jsLessOrEqual" false)
    | Js.Lang.Ast.BitAnd -> Some(getBinaryBuiltinWord jit "js_bitand" false)
    | Js.Lang.Ast.BitOr -> Some(getBinaryBuiltinWord jit "js_bitor" false)
    | Js.Lang.Ast.BitXor -> Some(getBinaryBuiltinWord jit "js_bitxor" false)
    | Js.Lang.Ast.Shl -> Some(getBinaryBuiltinWord jit "js_shl" false)
    | Js.Lang.Ast.Shr -> Some(getBinaryBuiltinWord jit "js_shr" false)
    | Js.Lang.Ast.UShr -> Some(getBinaryBuiltinWord jit "js_ushr" false)
    | Js.Lang.Ast.In -> Some(getBinaryBuiltinWord jit "js_in" false)
    | Js.Lang.Ast.InstanceOf -> Some(getBinaryBuiltinWord jit "js_instanceof" false)
    | _ -> None

let private tryTypeofOperand = function
    | EUnary(Js.Lang.Ast.TypeOf, inner) -> Some inner
    | _ -> None

let private tryTypeofLiteralCompare op left right =
    let invert =
        match op with
        | Js.Lang.Ast.StrictEq
        | Js.Lang.Ast.Eq -> Some false
        | Js.Lang.Ast.StrictNe
        | Js.Lang.Ast.Ne -> Some true
        | _ -> None
    match invert with
    | None -> None
    | Some invertBool ->
        match tryTypeofOperand left, right, tryTypeofOperand right, left with
        | Some inner, ELiteral(LString expected), _, _
        | _, _, Some inner, ELiteral(LString expected) ->
            tryTypeofLiteralCode expected
            |> Option.map (fun expectedCode -> inner, expectedCode, invertBool)
        | _ -> None

let private (|TypeofLiteralCompare|_|) = function
    | EBinary(op, left, right) -> tryTypeofLiteralCompare op left right
    | _ -> None

let private tryStrictEqImmediateBits = function
    | ELiteral LUndefined -> Some(int64 Js.Value.Tagged.jsUndefined)
    | ELiteral LNull -> Some(int64 Js.Value.Tagged.jsNull)
    | ELiteral(LBool value) -> Some(int64 (Js.Value.Tagged.mkBool value))
    | EUnary(Js.Lang.Ast.Void, ELiteral _) -> Some(int64 Js.Value.Tagged.jsUndefined)
    | _ -> None

let private tryStrictImmediateCompare op left right =
    let invert =
        match op with
        | Js.Lang.Ast.StrictEq -> Some false
        | Js.Lang.Ast.StrictNe -> Some true
        | _ -> None
    match invert with
    | None -> None
    | Some invertBool ->
        match tryStrictEqImmediateBits left, tryStrictEqImmediateBits right with
        | Some bits, None -> Some(right, bits, invertBool)
        | None, Some bits -> Some(left, bits, invertBool)
        | _ -> None

let private (|StrictImmediateCompare|_|) = function
    | EBinary(op, left, right) -> tryStrictImmediateCompare op left right
    | _ -> None

let private compileForInKeysWord (jit: JitCompiler) =
    let buf = B4Asm.Word(true)
    buf.Sub(evalSp, 8)
    buf.Load(Reg.R7, evalSp, 0)
    buf.Store(heapBase, allocPtrDisp, allocPtr)
    emitRootedRawBuiltinCall buf 8 1 "obj_keys_enum_proto"
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    buf.Store(evalSp, 0, Reg.R0)
    buf.Add(evalSp, 8)
    buf.Return()
    writePerfMappedBuffer jit "b4_compileForInKeysWord" buf

let private getForInKeysWord jit =
    if wordForInKeysAddr = 0L then wordForInKeysAddr <- compileForInKeysWord jit
    wordForInKeysAddr

let private getStackCacheWord jit name depth compile =
    let depth = min 2 (max 0 depth)
    let key = (name, depth)
    match stackCacheWordAddrCache.TryGetValue key with
    | true, addr -> addr
    | _ ->
        let addr = compile jit depth
        stackCacheWordAddrCache.[key] <- addr
        addr

let private getAddCachedWord jit depth =
    getStackCacheWord jit "add" depth compileAddCachedWord

let private getPushGlobalThisCachedWord jit depth =
    getStackCacheWord jit "pushGlobalThis" depth compilePushGlobalThisCachedWord

let private getPushGlobalThisWord jit =
    if wordPushGlobalThisAddr = 0L then wordPushGlobalThisAddr <- compilePushGlobalThisWord jit
    wordPushGlobalThisAddr

let private getLoadEnvSlotWord jit =
    if wordLoadEnvSlotAddr = 0L then wordLoadEnvSlotAddr <- compileLoadEnvSlotWord jit
    wordLoadEnvSlotAddr

let private getDropWord jit =
    if wordDropAddr = 0L then wordDropAddr <- compileDropWord jit
    wordDropAddr

let private getDropPushUndefinedWord jit =
    if wordDropPushUndefinedAddr = 0L then wordDropPushUndefinedAddr <- compileDropPushUndefinedWord jit
    wordDropPushUndefinedAddr

let private getUnsupportedWord jit =
    if wordUnsupportedAddr = 0L then wordUnsupportedAddr <- compileUnsupportedWord jit
    wordUnsupportedAddr

let private getHeapIsFalsyWord jit =
    if wordHeapIsFalsyAddr = 0L then wordHeapIsFalsyAddr <- compileHeapIsFalsyWord jit
    wordHeapIsFalsyAddr

let private getSemanticReadWord jit =
    if wordSemanticReadAddr = 0L then wordSemanticReadAddr <- compilePropertyReadWord jit
    wordSemanticReadAddr

let private getSemanticReadCachedWord jit depth =
    getStackCacheWord jit "computedRead" depth compilePropertyReadWordCore

let private getSemanticWriteWord jit =
    if wordSemanticWriteAddr = 0L then wordSemanticWriteAddr <- compilePropertyWriteWord jit false
    wordSemanticWriteAddr

let private getSemanticWriteICWord jit =
    if wordSemanticWriteICAddr = 0L then wordSemanticWriteICAddr <- compilePropertyWriteICWord jit false
    wordSemanticWriteICAddr

let private getStrictWriteWord jit =
    if wordSemanticWriteStrictAddr = 0L then wordSemanticWriteStrictAddr <- compilePropertyWriteWord jit true
    wordSemanticWriteStrictAddr

let private getStrictWriteICWord jit =
    if wordSemanticWriteICStrictAddr = 0L then wordSemanticWriteICStrictAddr <- compilePropertyWriteICWord jit true
    wordSemanticWriteICStrictAddr

let private getSemanticWriteICWordCached jit (strict: bool) (depth: int) (voidResult: bool) =
    let key =
        match strict, voidResult with
        | false, false -> "computedWriteIC"
        | true, false -> "computedWriteICStrict"
        | false, true -> "computedWriteICVoid"
        | true, true -> "computedWriteICStrictVoid"
    getStackCacheWord jit key depth (fun j d -> compilePropertyWriteWordCore j true strict d voidResult)

let private getSemanticNamedReadICWord jit =
    if wordSemanticNamedReadICAddr = 0L then wordSemanticNamedReadICAddr <- compileNamedReadICWord jit
    wordSemanticNamedReadICAddr

/// Emit a named-property read through the per-site IC: a threaded call to the
/// shared named-read IC word, with the symbol and IC slot address in the call
/// stream.  The receiver sits at [R13-8] and the result replaces it in place.
let private emitNamedReadIC (jit: JitCompiler) (emitter: ThreadedEmitter) (symbolOperand: int32) (icSlotAddr: int64) =
    emitFlushStackCache emitter
    emitter.Buffer.MovImm32(Reg.R0, (uint32 symbolOperand))
    emitter.Buffer.MovImm(Reg.R9, int64 (uint64 icSlotAddr))
    emitThreadedCallNoLiveCache emitter (getSemanticNamedReadICWord jit)

let private getMethodNamedReadICWord jit =
    if wordMethodNamedReadICAddr = 0L then wordMethodNamedReadICAddr <- compileMethodNamedReadICWord jit
    wordMethodNamedReadICAddr

let private getMethodValueReadWord jit =
    if wordMethodValueReadAddr = 0L then wordMethodValueReadAddr <- compileMethodValueReadWord jit
    wordMethodValueReadAddr

let private getGlobalBindingReadICWord jit =
    if wordGlobalBindingReadICAddr = 0L then wordGlobalBindingReadICAddr <- compileGlobalBindingReadICWord jit
    wordGlobalBindingReadICAddr

let private getGlobalBindingTypeofReadICWord jit =
    if wordGlobalBindingTypeofReadICAddr = 0L then wordGlobalBindingTypeofReadICAddr <- compileGlobalBindingTypeofReadICWord jit
    wordGlobalBindingTypeofReadICAddr

let private getGlobalVarDeclareWord jit =
    if wordGlobalVarDeclareAddr = 0L then wordGlobalVarDeclareAddr <- compileGlobalVarDeclareWord jit
    wordGlobalVarDeclareAddr

let private getGlobalBindingDeleteWord jit =
    if wordGlobalBindingDeleteAddr = 0L then
        wordGlobalBindingDeleteAddr <- compileGlobalBindingDeleteWord jit
    wordGlobalBindingDeleteAddr

let private getGlobalDeclarationWord jit mode =
    if wordGlobalDeclarationAddrs.[mode] = 0L then
        wordGlobalDeclarationAddrs.[mode] <- compileGlobalDeclarationWord jit mode
    wordGlobalDeclarationAddrs.[mode]

let private getGlobalLexicalInitWord jit =
    if wordGlobalLexicalInitAddr = 0L then
        wordGlobalLexicalInitAddr <- compileGlobalLexicalInitWord jit
    wordGlobalLexicalInitAddr

let private getSemanticNamedWriteICWord jit =
    if wordSemanticNamedWriteICAddr = 0L then wordSemanticNamedWriteICAddr <- compileNamedWriteICWord jit false
    wordSemanticNamedWriteICAddr

let private getStrictNamedWriteICWord jit =
    if wordSemanticNamedWriteICStrictAddr = 0L then wordSemanticNamedWriteICStrictAddr <- compileNamedWriteICWord jit true
    wordSemanticNamedWriteICStrictAddr

let private getSemanticGlobalNamedWriteICWord jit =
    if wordSemanticGlobalNamedWriteICAddr = 0L then wordSemanticGlobalNamedWriteICAddr <- compileGlobalNamedWriteICWord jit
    wordSemanticGlobalNamedWriteICAddr

let private getCallFromStackWord jit =
    if wordCallFromStackAddr = 0L then wordCallFromStackAddr <- compileCallFromStackWord jit true
    wordCallFromStackAddr

let private getCallNoThisFromStackWord jit =
    if wordCallNoThisFromStackAddr = 0L then wordCallNoThisFromStackAddr <- compileCallFromStackWord jit false
    wordCallNoThisFromStackAddr

let private getConstructNoThisFromStackWord jit =
    if wordConstructNoThisFromStackAddr = 0L then wordConstructNoThisFromStackAddr <- compileConstructNoThisFromStackWord jit
    wordConstructNoThisFromStackAddr

let private getForceMinorGcWord jit =
    if wordForceMinorGcAddr = 0L then wordForceMinorGcAddr <- compileForceMinorGcWord jit
    wordForceMinorGcAddr

/// The collection word for an inline allocation in `emitter`'s frame: a function
/// frame has a caller-pushed argument area, the top-level program frame has none.
let private getCollectForInlineAllocationWord (emitter: ThreadedEmitter) =
    if emitter.FunctionIndex.IsSome then
        if wordCollectForInlineAllocationAddr = 0L then
            wordCollectForInlineAllocationAddr <- compileCollectForInlineAllocationWord emitter.Jit true
        wordCollectForInlineAllocationAddr
    else
        if wordCollectForProgramAllocationAddr = 0L then
            wordCollectForProgramAllocationAddr <- compileCollectForInlineAllocationWord emitter.Jit false
        wordCollectForProgramAllocationAddr

/// Limit check of an inline bump allocation in a function body whose size is a
/// compile-time constant. No register is live across it.
let private emitInlineAllocationLimitCheck (emitter: ThreadedEmitter) (size: int) =
    let buf = emitter.Buffer
    buf.Mov(Reg.R0, allocPtr)
    buf.Add(Reg.R0, size)
    buf.Load(Reg.R1, heapBase, allocEndDisp)
    let roomPatch = buf.Branch(C.cmpR Le Reg.R0 Reg.R1)
    emitThreadedCallUnchecked emitter (getCollectForInlineAllocationWord emitter)
    buf.PatchHere(roomPatch)

let private getRestoreSuspendFrameWord jit =
    if wordRestoreSuspendFrameAddr = 0L then wordRestoreSuspendFrameAddr <- compileRestoreSuspendFrameWord jit
    wordRestoreSuspendFrameAddr

let private getSemanticObjectWord jit =
    if wordSemanticObjectAddr = 0L then wordSemanticObjectAddr <- compileCreateObjectWord jit
    wordSemanticObjectAddr

let private getArrayFromStackWord jit =
    if wordArrayFromStackAddr = 0L then wordArrayFromStackAddr <- compileArrayFromStackWord jit
    wordArrayFromStackAddr

let private getObjectLiteralStaticWord jit =
    if wordObjectLiteralStaticAddr = 0L then wordObjectLiteralStaticAddr <- compileObjectLiteralStaticWord jit
    wordObjectLiteralStaticAddr

let private getFunctionObjectWord jit =
    if wordFunctionObjectAddr = 0L then wordFunctionObjectAddr <- compileFunctionObjectWord jit
    wordFunctionObjectAddr

let private getSemanticThrowWord jit =
    if wordSemanticThrowAddr = 0L then wordSemanticThrowAddr <- compileThrowWord jit
    wordSemanticThrowAddr

let private emitPushRaxMemoryInline emitter =
    emitter.Buffer.Store(evalSp, 0, Reg.R0)
    emitter.Buffer.Add(evalSp, 8)
    emitter.StackCacheDepth <- 0

let private emitStackCachePushWord emitter word =
    let oldDepth = emitter.StackCacheDepth
    emitThreadedCallStackCacheAware emitter (word emitter.Jit oldDepth)
    emitter.StackCacheDepth <- min 2 (oldDepth + 1)

let private emitMovTaggedImmToRax (emitter: ThreadedEmitter) bits =
    if bits >= 0L && bits <= int64 UInt32.MaxValue then
        emitter.Buffer.MovImm32(Reg.R0, (uint32 bits))
    else
        emitter.Buffer.MovImm(Reg.R0, int64 ((uint64 bits)))

let private emitPushCachedRaxResult emitter emitValue =
    if stackCacheActive emitter then
        match emitter.StackCacheDepth with
        | depth when depth >= 2 ->
            emitter.Buffer.Store(evalSp, -16, Reg.R2)
            emitter.Buffer.Add(evalSp, 8)
            emitter.Buffer.Mov(Reg.R2, Reg.R0)
            emitValue()
            emitter.StackCacheDepth <- 2
        | 1 ->
            emitter.Buffer.Add(evalSp, 8)
            emitter.Buffer.Mov(Reg.R2, Reg.R0)
            emitValue()
            emitter.StackCacheDepth <- 2
        | _ ->
            emitter.Buffer.Add(evalSp, 8)
            emitValue()
            emitter.StackCacheDepth <- 1
    else
        emitValue()
        emitPushRaxMemoryInline emitter

let private emitPushExistingRaxCachedFromK0 emitter =
    if stackCacheActive emitter && emitter.StackCacheDepth = 0 then
        emitter.Buffer.Add(evalSp, 8)
        emitter.StackCacheDepth <- 1
    else
        emitFlushStackCache emitter
        emitPushRaxMemoryInline emitter

let private emitPushBits _jit emitter (bits: int64) =
    let bits64 = int64 (int32 bits)
    emitPushCachedRaxResult emitter (fun () -> emitMovTaggedImmToRax emitter bits64)

let private emitPushUndefinedInline emitter =
    emitPushCachedRaxResult emitter (fun () ->
        emitter.Buffer.MovImm32(Reg.R0, (uint32 Js.Value.Tagged.jsUndefined)))

let private emitUnaryBuiltinInline emitter builtinName =
    if stackCacheActive emitter then
        let oldDepth = emitter.StackCacheDepth
        emitThreadedCallStackCacheAware emitter (getUnaryBuiltinCachedWord emitter.Jit builtinName oldDepth)
        emitter.StackCacheDepth <- max 1 oldDepth
    else
        emitThreadedCall emitter (getUnaryBuiltinWord emitter.Jit builtinName)

let private emitNullaryBuiltinInline emitter builtinName =
    emitFlushStackCache emitter
    emitThreadedCall emitter (getNullaryBuiltinWord emitter.Jit builtinName)

let private emitBinaryBuiltinInline emitter builtinName invertBool swapOperands =
    if stackCacheActive emitter then
        let oldDepth = emitter.StackCacheDepth
        emitThreadedCallStackCacheAware emitter (getBinaryBuiltinCachedWord emitter.Jit builtinName invertBool swapOperands oldDepth)
        emitter.StackCacheDepth <- 1
    else
        let word =
            if swapOperands then
                getBinaryBuiltinWordSwapped emitter.Jit builtinName invertBool
            else
                getBinaryBuiltinWord emitter.Jit builtinName invertBool
        emitThreadedCall emitter word

let private emitTypeofCompareInline emitter expectedCode invertBool =
    if stackCacheActive emitter then
        let oldDepth = emitter.StackCacheDepth
        emitThreadedCallStackCacheAware emitter (getTypeofCompareCachedWord emitter.Jit expectedCode invertBool oldDepth)
        emitter.StackCacheDepth <- max 1 oldDepth
    else
        emitThreadedCall emitter (getTypeofCompareWord emitter.Jit expectedCode invertBool)

let private emitStrictImmediateCompareInline emitter bits invertBool =
    let emitCompareFromRax () =
        emitter.Buffer.Mov32(Reg.R0, Reg.R0)
        emitter.Buffer.SetCond(C.cmpI (if invertBool then Ne else Eq) Reg.R0 (int32 bits), Reg.R0)
        emitter.Buffer.Or(Reg.R0, 4)
    if stackCacheActive emitter && emitter.StackCacheDepth > 0 then
        emitCompareFromRax()
    else
        emitFlushStackCache emitter
        emitter.Buffer.Load(Reg.R0, evalSp, -8)
        emitCompareFromRax()
        emitter.Buffer.Store(evalSp, -8, Reg.R0)

let private emitAddInline emitter =
    if effectCheckEnabledLazy.Value then
        emitThreadedCallWithValueStackEffect emitter (getAddWord emitter.Jit) -8 (fun () -> ())
    elif stackCacheActive emitter then
        let oldDepth = emitter.StackCacheDepth
        emitThreadedCallStackCacheAware emitter (getAddCachedWord emitter.Jit oldDepth)
        emitter.StackCacheDepth <- 1
    else
        emitThreadedCall emitter (getAddWord emitter.Jit)

let private emitDropInline emitter =
    if stackCacheActive emitter then
        match emitter.StackCacheDepth with
        | depth when depth >= 2 ->
            emitter.Buffer.Sub(evalSp, 8)
            emitter.Buffer.Mov(Reg.R0, Reg.R2)
            emitter.StackCacheDepth <- 1
        | 1 ->
            emitter.Buffer.Sub(evalSp, 8)
            emitter.StackCacheDepth <- 0
        | _ when not effectCheckEnabledLazy.Value && not stackCheckEnabledLazy.Value ->
            emitter.Buffer.Sub(evalSp, 8)
        | _ ->
            emitThreadedCall emitter (getDropWord emitter.Jit)
    else
        emitThreadedCall emitter (getDropWord emitter.Jit)

let private emitDropPushUndefinedInline emitter =
    if stackCacheActive emitter then
        match emitter.StackCacheDepth with
        | 0 ->
            emitThreadedCall emitter (getDropPushUndefinedWord emitter.Jit)
        | _ ->
            emitMovTaggedImmToRax emitter Js.Value.Tagged.jsUndefined
    else
        emitThreadedCall emitter (getDropPushUndefinedWord emitter.Jit)

let private emitDupInline emitter =
    if stackCacheActive emitter then
        match emitter.StackCacheDepth with
        | depth when depth >= 2 ->
            emitter.Buffer.Store(evalSp, -16, Reg.R2)
            emitter.Buffer.Add(evalSp, 8)
            emitter.Buffer.Mov(Reg.R2, Reg.R0)
            emitter.StackCacheDepth <- 2
        | 1 ->
            emitter.Buffer.Add(evalSp, 8)
            emitter.Buffer.Mov(Reg.R2, Reg.R0)
            emitter.StackCacheDepth <- 2
        | _ ->
            emitter.Buffer.Load(Reg.R0, evalSp, -8)
            emitter.Buffer.Add(evalSp, 8)
            emitter.Buffer.Mov(Reg.R2, Reg.R0)
            emitter.StackCacheDepth <- 2
    else
        emitFlushStackCache emitter
        emitter.Buffer.Load(Reg.R0, evalSp, -8)
        emitter.Buffer.Store(evalSp, 0, Reg.R0)
        emitter.Buffer.Add(evalSp, 8)

let private emitResultInline emitter =
    if stackCacheActive emitter && emitter.StackCacheDepth > 0 then
        emitter.Buffer.Sub(evalSp, 8)
        emitter.StackCacheDepth <- 0
    else
        emitFlushStackCache emitter
        emitter.Buffer.Sub(evalSp, 8)
        emitter.Buffer.Load(Reg.R0, evalSp, 0)

let private emitPushRaxInline emitter =
    emitFlushStackCache emitter
    emitPushRaxMemoryInline emitter

let private emitStoreRaxToTempInline emitter name =
    let disp = localRootDisp emitter name
    emitter.Buffer.Store(Reg.FP, disp, Reg.R0)

/// Displacement of the caller-pushed `this` of a function frame.
let private thisFrameDisp = 16

/// A function that reads `this` re-reads the caller-pushed slot at every use, so
/// the slot has to be a GC root of this frame: nobody else keeps it current (the
/// caller pushed a copy and owes nothing more: the callee owns the rooting of what
/// it was passed - see AllocCtx.ArgsAreaRoot in LowCodeGen.fs). The collector
/// follows its positive displacement in the frame's root table.
let private markThisRooted (emitter: ThreadedEmitter) =
    if emitter.FunctionIndex.IsSome then markLocalRootDisp emitter thisFrameDisp

let private emitLoadCurrentThisInline emitter =
    emitFlushStackCache emitter
    if emitter.FunctionIndex.IsSome then
        markThisRooted emitter
        emitter.Buffer.Load(Reg.R0, Reg.FP, 16)
    else
        emitter.Buffer.Load32(Reg.R0, heapBase, globalThisDisp)
        emitBuiltinCall1Rax emitter (getBuiltinAddr "normalize_heap_value")

/// Frame bytes are known only after the body is emitted: load them from a
/// patched immediate (a multiple of 16, so SP stays granule-aligned).
let private emitReserveStackFrame (emitter: ThreadedEmitter) =
    emitter.StackSizePatches.Add(emitter.Buffer.MovImmLater(Reg.R11))
    emitter.Buffer.Alu(Sub, W64, Reg.SP, Reg.SP, Rg Reg.R11)

let private emitInitializeRootMetadata emitter =
    emitter.Buffer.Mov(Reg.R11, Reg.SP)
    emitter.Buffer.Store(Reg.FP, valueStackBaseDisp, Reg.R11)
    emitRspCheckSave emitter.Buffer

    emitter.LocalRootTablePatches.Add(emitter.Buffer.MovImmLater(Reg.R0))
    emitter.Buffer.Store(Reg.FP, localRootTableDisp, Reg.R0)

    emitter.LocalRootCountPatches.Add(emitter.Buffer.MovImmLater(Reg.R0))
    emitter.Buffer.Store(Reg.FP, localRootCountDisp, Reg.R0)

    // Every rooted frame slot is visible to the collector at a call-out
    // (and saved in a suspended activation) whether or not the path that
    // reached the call-out wrote it: compiler temps such as the finally completion
    // record are written on some paths only. Give them all a defined value before
    // the first call-out, so the collector never scans a stale stack word.
    // RAX = number of rooted slots in the frame itself, patched together with the
    // table. The table is sorted, so those come first; the caller-pushed slots after
    // them (positive displacements: `this`) hold live values already.
    emitter.LocalRootInitCountPatches.Add(emitter.Buffer.MovImmLater(Reg.R0))
    emitter.Buffer.Load(Reg.R11, Reg.FP, localRootTableDisp)
    emitter.Buffer.MovImm(Reg.R2, int64 ((uint64 Js.Value.Tagged.jsUndefined)))
    let initLoopPos = emitter.Buffer.Position
    let initDonePatch = emitter.Buffer.Branch(C.isZero Reg.R0)
    emitter.Buffer.Sub(Reg.R0, 1)
    emitter.Buffer.LoadX(W32, true, Reg.R1, Reg.R11, Reg.R0, 4, 0)
    emitter.Buffer.StoreX(W64, Reg.FP, Reg.R1, 1, 0, Reg.R2)
    emitter.Buffer.JumpTo(initLoopPos)
    emitter.Buffer.PatchHere(initDonePatch)

/// Drop the frame area: SP back to the saved R12..R15 just below FP.
let private emitReleaseStackFrame (emitter: ThreadedEmitter) =
    emitter.Buffer.Lea(Reg.R11, Reg.FP, -(Abi.pushSize savedFrameRegs.Length))
    emitter.Buffer.Mov(Reg.SP, Reg.R11)

/// Restore the saved registers and return to the caller (after emitReleaseStackFrame).
let private emitFrameReturn (emitter: ThreadedEmitter) =
    emitter.Buffer.Pop savedFrameRegs
    emitter.Buffer.LeaveFrame()
    emitter.Buffer.Ret()
    // Code after the return is reached with the frame still set up.
    emitter.Buffer.Depth <-
        emitter.Buffer.Depth + Abi.pushSize savedFrameRegs.Length + 16 - (Abi.current ()).CallPushBytes

let private patchStackFrameSize emitter =
    // The static value-stack estimator models JS-visible stack effects. Reserve
    // extra proportional headroom for transient receiver/key/argument shuffles in
    // threaded helper words so large generated functions do not overlap locals.
    let valueStackBytes = max 1 emitter.ValueStackSlots * 32
    let frameBytes = max 8192 (align8 (emitter.NextLocalDisp + valueStackBytes + 256))
    let frameBytes = (frameBytes + 15) &&& ~~~15
    emitter.StackBytes <- frameBytes
    let localRootDisps =
        emitter.LocalRootDisps
        |> Seq.sort
        |> Seq.toList
    let localRootCount = localRootDisps.Length
    let localRootTable =
        if localRootCount = 0 then nativeint 0
        else rootDispTableFor localRootDisps
    if emitter.Suspend.IsSome then
        // Invariant I3: the saved frame of an activation is the GC root set, so a
        // frame slot outside it would silently not survive a suspension.
        for kv in emitter.Locals do
            if kv.Key <> callerBaselineFtTemp && not (emitter.LocalRootDisps.Contains kv.Value) then
                failwithf "B4 suspend invariant I3: frame slot %s of %s is not rooted" kv.Key emitter.FunctionName
        // Invariant I6: nothing reads the caller-pushed argument area after site 0.
        if not (Set.isEmpty emitter.RestFrameReadNames) then
            failwithf "B4 suspend invariant I6: rest frame reads in suspendable function %s" emitter.FunctionName
        // The saved frame must stay a small array (b4_restore_frame reads that layout).
        if localRootCount + emitter.ValueStackSlots * 4 + 64 >= 0xFFFF then
            failwithf "B4 suspend: frame of %s is too large to save (%d rooted slots)" emitter.FunctionName localRootCount
    for patch in emitter.StackSizePatches do
        emitter.Buffer.PatchImm(patch, int64 frameBytes)
    for patch in emitter.LocalRootTablePatches do
        emitter.Buffer.PatchImm(patch, int64 localRootTable)
    for patch in emitter.LocalRootCountPatches do
        emitter.Buffer.PatchImm(patch, int64 localRootCount)
    let ownRootCount = localRootDisps |> List.filter (fun disp -> disp < 0) |> List.length
    for patch in emitter.LocalRootInitCountPatches do
        emitter.Buffer.PatchImm(patch, int64 ownRootCount)

let private emitReturnRaxWithEpilogue emitter =
    emitRestoreCurrentBaselineFtIdxInline emitter
    emitter.Buffer.Store(heapBase, allocPtrDisp, allocPtr)
    emitReleaseStackFrame emitter
    emitFrameReturn emitter

let private bindingRef emitter name =
    match emitter.Layout.Bindings.TryGetValue name with
    | true, binding -> binding
    | false, _ ->
        match emitter.Layout.EnvSlots.TryGetValue name with
        | true, slot -> LocalEnv slot
        | false, _ -> if emitter.Layout.Locals.Contains name then StackLocal else Global

let private emitLoadEnvToRDX emitter depth =
    emitter.Buffer.Load32(Reg.R0, Reg.FP, envFrameDisp)
    emitBuiltinCall1Rax emitter (getBuiltinAddr "normalize_heap_value")
    emitter.Buffer.Store32(Reg.FP, envFrameDisp, Reg.R0)
    emitter.Buffer.Mov(Reg.R2, Reg.R0)
    for _ = 1 to depth do
        emitter.Buffer.AddR(Reg.R2, heapBase)
        emitter.Buffer.Load32(Reg.R0, Reg.R2, 4)
        emitBuiltinCall1Rax emitter (getBuiltinAddr "normalize_heap_value")
        emitter.Buffer.Mov(Reg.R2, Reg.R0)

/// Canonical frame slot order for a function's locals: JsIR declaration order
/// (self binding, parameters, rest, then bindings as declared). Both tiers agree
/// because the IR — not an alphabetical sort of names — defines the order.
let private declarationOrderedLocalNames (layout: FunctionLayout) (selfBinding: string option) (parameters: string list) (restParameter: string option) (body: Stmt list) =
    if layout.Locals.Count = 0 then []
    else
        let seen = newNameHashSet()
        let ordered = ResizeArray<string>(layout.Locals.Count)
        let add name =
            if layout.Locals.Contains name && seen.Add name then ordered.Add name
        selfBinding |> Option.iter add
        for name in parameters do add name
        restParameter |> Option.iter add
        if layout.HasBodyDecls then
            iterDeclarations false body add
        // Set-preserving safety net: any layout local the IR walk did not surface
        // still gets a slot rather than silently vanishing from the frame.
        for name in layout.Locals do add name
        List.ofSeq ordered

// The register choices and context displacements are fixed at these sites.

let private emitStoreRaxToBinding emitter name =
    match bindingRef emitter name with
    | StackLocal ->
        let disp = localRootDisp emitter name
        emitter.Buffer.Store(Reg.FP, disp, Reg.R0)
    | LocalEnv slot ->
        emitter.Buffer.Mov(Reg.R15, Reg.R0)
        emitLoadEnvToRDX emitter 0
        emitter.Buffer.AddR(Reg.R2, heapBase)
        emitter.Buffer.Store32(Reg.R2, (8 + slot * 4), Reg.R15)
        emitter.Buffer.Add(Reg.R2, (8 + slot * 4))
        Js.IR.HeapCodegen.Barrier.emit emitter.Buffer.Asm Reg.R2 Reg.R15 Reg.R15
    | ParentEnv(depth, slot) ->
        emitter.Buffer.Mov(Reg.R15, Reg.R0)
        emitLoadEnvToRDX emitter depth
        emitter.Buffer.AddR(Reg.R2, heapBase)
        emitter.Buffer.Store32(Reg.R2, (8 + slot * 4), Reg.R15)
        emitter.Buffer.Add(Reg.R2, (8 + slot * 4))
        Js.IR.HeapCodegen.Barrier.emit emitter.Buffer.Asm Reg.R2 Reg.R15 Reg.R15
    | Global -> ()

let private emitInitLocalUndefinedDispInline (emitter: ThreadedEmitter) (disp: int32) =
    emitter.Buffer.MovImm32(Reg.R11, (uint32 Js.Value.Tagged.jsUndefined))
    emitter.Buffer.Store(Reg.FP, disp, Reg.R11)

let private emitInitializeStackLocalsInline emitter =
    for name in emitter.SnapshotLocals do
        match bindingRef emitter name with
        | StackLocal ->
            emitInitLocalUndefinedDispInline emitter (localRootDisp emitter name)
        | _ -> ()


let private emitLoadEnvSlotInline emitter depth slot =
    let emitSlowCall () =
        emitFlushStackCache emitter
        emitter.Buffer.MovImm32(Reg.R10, (uint32 depth))
        emitter.Buffer.MovImm32(Reg.R9, (uint32 slot))
        emitThreadedCallNoLiveCache emitter (getLoadEnvSlotWord emitter.Jit)
    if depth <= 1 then
        let buf = emitter.Buffer
        let slowPatches = ResizeArray<Site>()
        // Walk depth 0 or 1 env frame inline into R11; bail to compileLoadEnvSlotWord if forwarded.
        buf.Load32(Reg.R1, Reg.FP, envFrameDisp)
        slowPatches.Add(buf.Branch(C.isZero Reg.R1))
        buf.Mov(Reg.R11, Reg.R1)
        buf.And32(Reg.R11, 7)
        slowPatches.Add(buf.Branch(C.notZero Reg.R11))
        buf.AddR(Reg.R1, heapBase)
        buf.Load32(Reg.R11, Reg.R1, 0)
        buf.And32(Reg.R11, 0xFF)
        slowPatches.Add(buf.Branch(C.cmpI Eq Reg.R11 7))
        if depth = 1 then
            buf.Load32(Reg.R1, Reg.R1, 4)
            slowPatches.Add(buf.Branch(C.isZero Reg.R1))
            buf.Mov(Reg.R11, Reg.R1)
            buf.And32(Reg.R11, 7)
            slowPatches.Add(buf.Branch(C.notZero Reg.R11))
            buf.AddR(Reg.R1, heapBase)
            buf.Load32(Reg.R11, Reg.R1, 0)
            buf.And32(Reg.R11, 0xFF)
            slowPatches.Add(buf.Branch(C.cmpI Eq Reg.R11 7))
        buf.Load32(Reg.R11, Reg.R1, (8 + slot * 4))
        // Check loaded value isn't a forwarding pointer (heapTag == 7)
        buf.Mov(Reg.R1, Reg.R11)
        buf.And32(Reg.R1, 7)
        let jneImm = buf.Branch(C.notZero Reg.R1)
        let jeZero = buf.Branch(C.isZero Reg.R11)
        buf.Mov(Reg.R1, Reg.R11)
        buf.AddR(Reg.R1, heapBase)
        buf.Load32(Reg.R1, Reg.R1, 0)
        buf.And32(Reg.R1, 0xFF)
        slowPatches.Add(buf.Branch(C.cmpI Eq Reg.R1 7))
        let immPos = buf.Position
        buf.PatchTo(jneImm, immPos)
        buf.PatchTo(jeZero, immPos)
        // Fast hit: push R11 into stack cache, then jump over slow block
        let oldDepth = emitter.StackCacheDepth
        emitPushCachedRaxResult emitter (fun () -> buf.Mov(Reg.R0, Reg.R11))
        let jmpDone = buf.Jump()
        // Slow fallback: restore pre-push StackCacheDepth, flush, call slow word, then restore expected depth!
        let slowPos = buf.Position
        buf.PatchAllTo(slowPatches, slowPos)
        let savedDepth = emitter.StackCacheDepth
        emitter.StackCacheDepth <- oldDepth
        emitSlowCall ()
        if savedDepth >= 1 then
            buf.Load(Reg.R0, evalSp, -8)
        if savedDepth >= 2 then
            buf.Load(Reg.R2, evalSp, -16)
        emitter.StackCacheDepth <- savedDepth
        buf.PatchHere(jmpDone)
    else
        emitSlowCall ()

let private emitGlobalBindingReadInline jit emitter name =
    // Global reads are a single-value push. The optional effect check catches
    // rare JIT-word paths that fail to materialize that push before a later
    // call observes an under-depth stack.
    let icSlotAddr = getOrAllocGlobalICSlot name
    emitThreadedCallWithValueStackEffect emitter (getGlobalBindingReadICWord jit) 8 (fun () ->
        emitter.Buffer.MovImm32(Reg.R0, (uint32 (getNameSymbol name)))
        emitter.Buffer.MovImm(Reg.R9, int64 icSlotAddr))

let private emitLoadNameInline jit emitter name =
    match bindingRef emitter name with
    | StackLocal ->
        let disp = localRootDisp emitter name
        emitPushCachedRaxResult emitter (fun () ->
            emitter.Buffer.Load(Reg.R0, Reg.FP, disp))
    | LocalEnv slot ->
        emitLoadEnvSlotInline emitter 0 slot
    | ParentEnv(depth, slot) ->
        emitLoadEnvSlotInline emitter depth slot
    | Global ->
        emitGlobalBindingReadInline jit emitter name

let private emitPushGlobalThisInline emitter =
    if stackCacheActive emitter then
        emitStackCachePushWord emitter getPushGlobalThisCachedWord
    else
        emitThreadedCall emitter (getPushGlobalThisWord emitter.Jit)

let private emitPushThisInline emitter =
    markThisRooted emitter
    if emitter.FunctionIndex.IsSome then
        emitPushCachedRaxResult emitter (fun () ->
            emitter.Buffer.Load(Reg.R0, Reg.FP, 16))
    else
        emitLoadCurrentThisInline emitter
        emitPushExistingRaxCachedFromK0 emitter

let private emitCreateArrayFromStackInline emitter count =
    emitFlushStackCache emitter
    emitter.Buffer.MovImm32(Reg.R8, (uint32 count))
    emitThreadedCallNoLiveCache emitter (getArrayFromStackWord emitter.Jit)

let private emitCountedCallInlineCore emitter count fixedSlots word (icSlotAddrOpt: int64 option) =
    if count > maxCallArgumentCount then
        // The target, receiver, and all argument expressions have already run.
        // Do not truncate the count, allocate a malformed array, or enter the callee.
        emitFlushStackCache emitter
        emitter.Buffer.Sub(evalSp, ((count + fixedSlots) * 8))
        emitNullaryBuiltinInline emitter "js_throw_range_error"
    else
        emitThreadedCallWithValueStackEffect emitter word (-((count + fixedSlots - 1) * 8)) (fun () ->
            emitter.Buffer.MovImm32(Reg.R8, (uint32 count))
            match icSlotAddrOpt with
            | Some addr -> emitter.Buffer.MovImm(Reg.R2, int64 (uint64 addr))
            | None -> ())

let private emitCallFromStackInline emitter count =
    emitCountedCallInlineCore emitter count 2 (getCallFromStackWord emitter.Jit) (Some (allocCallICSlot()))

let private emitCallNoThisFromStackInline emitter count kind =
    match kind with
    | Construct -> emitCountedCallInlineCore emitter count 1 (getConstructNoThisFromStackWord emitter.Jit) (Some (allocCallICSlot()))
    | _ -> emitCountedCallInlineCore emitter count 1 (getCallNoThisFromStackWord emitter.Jit) (Some (allocCallICSlot()))

let private emitObjectLiteralStaticInline emitter descriptorAddr =
    emitFlushStackCache emitter
    emitter.Buffer.MovImm(Reg.R8, int64 (uint64 descriptorAddr))
    emitThreadedCallNoLiveCache emitter (getObjectLiteralStaticWord emitter.Jit)

let private emitMethodNamedReadICInline emitter nameSymbol (icSlotAddr: int64) =
    emitFlushStackCache emitter
    emitter.Buffer.MovImm32(Reg.R0, (uint32 nameSymbol))
    emitter.Buffer.MovImm(Reg.R9, int64 (uint64 icSlotAddr))
    emitThreadedCallNoLiveCache emitter (getMethodNamedReadICWord emitter.Jit)

let private emitMethodValueReadInline emitter =
    let icSlotAddr = allocDynamicReadICSlot()
    emitFlushStackCache emitter
    emitter.Buffer.MovImm(Reg.R2, int64 (uint64 icSlotAddr))
    emitThreadedCallNoLiveCache emitter (getMethodValueReadWord emitter.Jit)

let private emitComputedWriteInlineStrictness jit emitter key strict =
    let icSlotAddr = allocDynamicWriteICSlot()
    if stackCacheActive emitter && emitter.StackCacheDepth > 0 && not effectCheckEnabledLazy.Value then
        let depth = min 2 emitter.StackCacheDepth
        emitter.Buffer.MovImm(Reg.R9, int64 (uint64 icSlotAddr))
        emitThreadedCallStackCacheAware emitter (getSemanticWriteICWordCached jit strict depth false)
        emitter.StackCacheDepth <- 1
    else
        emitFlushStackCache emitter
        emitter.Buffer.MovImm32(Reg.R0, (uint32 (propertyKeyOperand key)))
        emitter.Buffer.MovImm(Reg.R9, int64 (uint64 icSlotAddr))
        emitThreadedCallNoLiveCache emitter (if strict then getStrictWriteICWord jit else getSemanticWriteICWord jit)

let private emitComputedWriteVoidInlineStrictness jit emitter strict =
    let icSlotAddr = allocDynamicWriteICSlot()
    let depth =
        if stackCacheActive emitter then min 2 emitter.StackCacheDepth
        else 0
    emitter.Buffer.MovImm(Reg.R9, int64 (uint64 icSlotAddr))
    if depth > 0 then
        emitThreadedCallStackCacheAware emitter (getSemanticWriteICWordCached jit strict depth true)
    else
        emitThreadedCallNoLiveCache emitter (getSemanticWriteICWordCached jit strict 0 true)
    emitter.StackCacheDepth <- 0

let private emitComputedWriteInline jit emitter key =
    emitComputedWriteInlineStrictness jit emitter key false

let private emitComputedReadInline jit emitter key =
    let icSlotAddr = allocDynamicReadICSlot()
    if stackCacheActive emitter && emitter.StackCacheDepth > 0 && not effectCheckEnabledLazy.Value then
        let depth = min 2 emitter.StackCacheDepth
        emitter.Buffer.MovImm(Reg.R9, int64 (uint64 icSlotAddr))
        emitThreadedCallStackCacheAware emitter (getSemanticReadCachedWord jit depth)
        emitter.StackCacheDepth <- 1
    else
        emitFlushStackCache emitter
        emitter.Buffer.MovImm32(Reg.R0, (uint32 (propertyKeyOperand key)))
        emitter.Buffer.MovImm(Reg.R2, int64 (uint64 icSlotAddr))
        emitThreadedCallNoLiveCache emitter (getSemanticReadWord jit)

let private emitPushFunctionObjectInline emitter funcIdx nameBits =
    let funcIdxSmiBits = int64 ((funcIdx <<< 3) ||| 1)
    // Function layout is shared with the runtime:
    // [header][funcIdx][companion object][name][B4 env]
    emitFlushStackCache emitter
    emitter.Buffer.MovImm32(Reg.R10, (uint32 (int32 funcIdxSmiBits)))
    emitter.Buffer.MovImm32(Reg.R9, (uint32 (int32 nameBits)))
    emitThreadedCallNoLiveCache emitter (getFunctionObjectWord emitter.Jit)

let private emitStoreLocalInline emitter name =
    match bindingRef emitter name with
    | StackLocal when stackCacheActive emitter && emitter.StackCacheDepth > 0 ->
        emitter.Buffer.Store(Reg.FP, (localRootDisp emitter name), Reg.R0)
    | StackLocal ->
        emitFlushStackCache emitter
        emitter.Buffer.Load(Reg.R0, evalSp, -8)
        emitter.Buffer.Store(Reg.FP, (localRootDisp emitter name), Reg.R0)
    | _ ->
        emitFlushStackCache emitter
        emitter.Buffer.Load(Reg.R0, evalSp, -8)
        emitStoreRaxToBinding emitter name

let private emitStoreTopToTempInline emitter name =
    if stackCacheActive emitter && emitter.StackCacheDepth > 0 then
        ()
    else
        emitFlushStackCache emitter
        emitter.Buffer.Load(Reg.R0, evalSp, -8)
    let disp = localRootDisp emitter name
    emitter.Buffer.Store(Reg.FP, disp, Reg.R0)
    emitDropInline emitter

let private emitPushTempInline emitter name =
    let disp = localRootDisp emitter name
    if stackCacheActive emitter then
        emitPushCachedRaxResult emitter (fun () ->
            emitter.Buffer.Load(Reg.R0, Reg.FP, disp))
    else
        emitter.Buffer.Load(Reg.R0, Reg.FP, disp)
        emitPushRaxMemoryInline emitter

let private emitStoreRawToTempInline emitter name reg =
    let disp = localDisp emitter name
    emitter.Buffer.Store(Reg.FP, disp, reg)

let private emitStoreTaggedRegToTempInline emitter name reg =
    let disp = localRootDisp emitter name
    emitter.Buffer.Store(Reg.FP, disp, reg)

let private emitLoadTempToRegInline emitter name reg =
    let disp = localDisp emitter name
    emitter.Buffer.Load(reg, Reg.FP, disp)

let private emitArrayLenSmiToTempInline emitter iterTemp lenTemp =
    emitFlushStackCache emitter
    emitLoadTempToRegInline emitter iterTemp Reg.R0
    emitter.Buffer.AddR(Reg.R0, heapBase)
    emitter.Buffer.Load32(Reg.R1, Reg.R0, 0)
    emitter.Buffer.Shr(Reg.R1, 16)
    emitter.Buffer.Shl(Reg.R1, 3)
    emitter.Buffer.Or(Reg.R1, 1)
    emitStoreRawToTempInline emitter lenTemp Reg.R1

let private emitArrayGetToStackInline emitter iterTemp idxTemp =
    emitFlushStackCache emitter
    emitLoadTempToRegInline emitter iterTemp Reg.R2
    emitter.Buffer.AddR(Reg.R2, heapBase)
    emitLoadTempToRegInline emitter idxTemp Reg.R0
    emitter.Buffer.Sar(Reg.R0, 3)
    emitter.Buffer.LoadX(W32, false, Reg.R0, Reg.R2, Reg.R0, 4, 8)
    emitPushExistingRaxCachedFromK0 emitter

/// Header of a baseline env object: `[header][parent env][slot 0]...`.
/// Heap tag 2 with magic 0x43 (ordinary objects are tag 2 / magic 0x42 and keep a
/// shape id at +4): the collector recognises the combination and traces the parent
/// link at +4 together with the value slots. With the object magic the parent link
/// was never traced or updated - it only kept resolving through from-space
/// forwarding markers until that memory was reused.
let private b4EnvHeaderBits (objectSlots: int) =
    packedHeapHeader heapTagObject heapMagicCallMeta objectSlots

let private emitAllocateEnvInline emitter =
    let slotCount = emitter.Layout.EnvSlots.Count
    if slotCount > 0 then
        let objectSlots = 1 + slotCount
        let objectSize = align8 (8 + slotCount * 4)
        emitInlineAllocationLimitCheck emitter objectSize
        emitter.Buffer.Mov(Reg.R0, allocPtr)
        emitter.Buffer.SubR(Reg.R0, heapBase)
        emitter.Buffer.MovImm(Reg.R1, int64 ((uint64 (b4EnvHeaderBits objectSlots))))
        emitter.Buffer.Store32(allocPtr, 0, Reg.R1)  // gc-store: fresh
        emitter.Buffer.Load(Reg.R1, Reg.FP, envFrameDisp)
        emitter.Buffer.Store32(allocPtr, 4, Reg.R1)  // gc-store: fresh
        for i = 0 to slotCount - 1 do
            emitter.Buffer.MovImm(Reg.R1, int64 ((uint64 Js.Value.Tagged.jsUndefined)))
            emitter.Buffer.Store32(allocPtr, (8 + i * 4), Reg.R1)  // gc-store: fresh
        emitter.Buffer.Add(allocPtr, objectSize)
        emitter.Buffer.Store(heapBase, allocPtrDisp, allocPtr)
        emitter.Buffer.Store(Reg.FP, envFrameDisp, Reg.R0)

let private emitCloneEnvInline emitter =
    let slotCount = emitter.Layout.EnvSlots.Count
    if slotCount > 0 then
        let objectSlots = 1 + slotCount
        let objectSize = align8 (8 + slotCount * 4)
        emitInlineAllocationLimitCheck emitter objectSize
        emitter.Buffer.Load32(Reg.R0, Reg.FP, envFrameDisp)
        emitBuiltinCall1Rax emitter (getBuiltinAddr "normalize_heap_value")
        emitter.Buffer.Store32(Reg.FP, envFrameDisp, Reg.R0)
        emitter.Buffer.Mov(Reg.R11, Reg.R0)
        emitter.Buffer.AddR(Reg.R11, heapBase)
        emitter.Buffer.Mov(Reg.R0, allocPtr)
        emitter.Buffer.SubR(Reg.R0, heapBase)
        emitter.Buffer.MovImm(Reg.R1, int64 ((uint64 (b4EnvHeaderBits objectSlots))))
        emitter.Buffer.Store32(allocPtr, 0, Reg.R1)  // gc-store: fresh
        emitter.Buffer.Load32(Reg.R1, Reg.R11, 4)
        emitter.Buffer.Store32(allocPtr, 4, Reg.R1)  // gc-store: fresh
        for i = 0 to slotCount - 1 do
            emitter.Buffer.Load32(Reg.R1, Reg.R11, (8 + i * 4))
            emitter.Buffer.Store32(allocPtr, (8 + i * 4), Reg.R1)  // gc-store: fresh
        emitter.Buffer.Add(allocPtr, objectSize)
        emitter.Buffer.Store(heapBase, allocPtrDisp, allocPtr)
        emitter.Buffer.Store(Reg.FP, envFrameDisp, Reg.R0)

let private emitInitializeRestParameterInline emitter fixedArgCount restName =
    emitter.Buffer.Load(Reg.R8, Reg.FP, 24)
    emitter.Buffer.Sub(Reg.R8, (fixedArgCount + 1))
    emitter.Buffer.Zero(Reg.R9)
    emitter.Buffer.MovIf(C.cmpR Lt Reg.R8 Reg.R9, Reg.R8, Reg.R9)

    // Room for the rest array (8 + 4 * count, rounded up)? The arguments it copies
    // are still in the caller-pushed area; the collection word covers that area.
    emitter.Buffer.Mov(Reg.R0, Reg.R8)
    emitter.Buffer.Shl(Reg.R0, 2)
    emitter.Buffer.Add(Reg.R0, 15)
    emitter.Buffer.And(Reg.R0, -8)
    emitter.Buffer.AddR(Reg.R0, allocPtr)
    emitter.Buffer.Load(Reg.R1, heapBase, allocEndDisp)
    let restRoomPatch = emitter.Buffer.Branch(C.cmpR Le Reg.R0 Reg.R1)
    let pad = emitter.Buffer.CallPadFor 1
    emitter.Buffer.Push [Reg.R8]
    emitter.Buffer.AdjustSp(-pad)
    emitter.Buffer.CallAbs(getCollectForInlineAllocationWord emitter)
    emitter.Buffer.AdjustSp(pad)
    emitter.Buffer.Pop [Reg.R8]
    emitter.Buffer.Mov(Reg.R9, Reg.R8)
    emitter.Buffer.Shl(Reg.R9, 2)
    emitter.Buffer.Add(Reg.R9, 15)
    emitter.Buffer.And(Reg.R9, -8)
    emitAllocationHardLimitCheck emitter.Buffer Reg.R9 0
    emitter.Buffer.PatchHere(restRoomPatch)

    emitter.Buffer.Mov(Reg.R2, allocPtr)
    emitFreshJsArrayHeader emitter.Buffer Reg.R2 Reg.R8 Reg.R8 Reg.R0

    emitter.Buffer.Zero(Reg.R1)
    let loopPos = emitter.Buffer.Position
    let donePatch = emitter.Buffer.Branch(C.cmpR Le Reg.R8 Reg.R1)
    emitter.Buffer.Mov(Reg.R9, Reg.R1)
    emitter.Buffer.Add(Reg.R9, fixedArgCount)
    emitter.Buffer.Shl(Reg.R9, 3)
    emitter.Buffer.AddR(Reg.R9, Reg.FP)
    emitter.Buffer.Add(Reg.R9, 40)
    emitter.Buffer.Load(Reg.R6, Reg.R9, 0)
    emitter.Buffer.StoreX(W32, Reg.R2, Reg.R1, 4, jsArrayElementsOffset, Reg.R6)  // gc-store: fresh
    emitter.Buffer.Add(Reg.R1, 1)
    emitter.Buffer.JumpTo(loopPos)
    emitter.Buffer.PatchHere(donePatch)

    emitter.Buffer.Mov(Reg.R0, Reg.R2)
    emitter.Buffer.SubR(Reg.R0, heapBase)
    emitter.Buffer.Mov(Reg.R10, Reg.R0)
    emitter.Buffer.Mov(Reg.R9, Reg.R8)
    emitter.Buffer.Shl(Reg.R9, 2)
    emitter.Buffer.Add(Reg.R9, 15)
    emitter.Buffer.And(Reg.R9, -8)
    emitter.Buffer.AddR(allocPtr, Reg.R9)
    emitter.Buffer.Store(heapBase, allocPtrDisp, allocPtr)
    emitter.Buffer.Mov(Reg.R0, Reg.R10)
    emitStoreRaxToBinding emitter restName

let private emitRestFrameLengthToRaxInline emitter =
    emitter.Buffer.Load(Reg.R0, Reg.FP, 24)
    emitter.Buffer.Sub(Reg.R0, (emitter.Parameters.Length + 1))
    emitter.Buffer.Zero(Reg.R8)
    emitter.Buffer.MovIf(C.cmpR Lt Reg.R0 Reg.R8, Reg.R0, Reg.R8)
    emitter.Buffer.Shl(Reg.R0, 3)
    emitter.Buffer.Or(Reg.R0, 1)

/// `rest[index]` with a constant index, for a rest parameter that is never
/// materialised. The element is read from a rooted frame slot of its own, which the
/// prologue filled from the caller-pushed argument (emitRestFrameCopyStub); an index
/// past the passed arguments reads the slot's initial `undefined`. It used to be read
/// from the caller-pushed argument area at the point of use, which no collection
/// updates: after a collection the read returned the pre-collection address.
let private emitRestFrameIndexToRaxInline emitter index =
    let disp =
        match emitter.RestFrameReads.TryGetValue index with
        | true, disp -> disp
        | false, _ ->
            let disp = localRootDisp emitter (sprintf "$b4$rest%d" index)
            emitter.RestFrameReads.[index] <- disp
            disp
    emitter.Buffer.Load(Reg.R0, Reg.FP, disp)

/// Prologue half of the constant-index rest reads: a jump to the copy stub, which
/// can only be emitted after the body (the set of indices is known then).
let private emitRestFrameCopyJump emitter =
    if not (Set.isEmpty emitter.RestFrameReadNames) then
        emitFlushStackCache emitter
        let jump = emitter.Buffer.Jump()
        emitter.RestFrameCopyJump <- Some (jump, emitter.Buffer.Position)

/// The copy stub: every rest element the body reads by index is copied from the
/// caller-pushed argument area into its rooted slot, before anything can collect.
/// [RBP+24] = argument count including the callee, [RBP+40+8k] = argument k.
let private emitRestFrameCopyStub emitter =
    match emitter.RestFrameCopyJump with
    | None -> ()
    | Some (jump, returnPos) ->
        emitter.Buffer.PatchHere(jump)
        let donePatches = ResizeArray<Site>()
        for kv in emitter.RestFrameReads do
            let argIndex = emitter.Parameters.Length + kv.Key
            emitter.Buffer.Load(Reg.R0, Reg.FP, 24)
            donePatches.Add(emitter.Buffer.Branch(C.cmpI Lt Reg.R0 (argIndex + 2)))
            emitter.Buffer.Load(Reg.R0, Reg.FP, (40 + argIndex * 8))
            emitter.Buffer.Store(Reg.FP, kv.Value, Reg.R0)
        for patch in donePatches do
            emitter.Buffer.PatchHere(patch)
        emitter.Buffer.JumpTo(returnPos)

let private tryEmitRestFrameReadInline emitter baseExpr key =
    match baseExpr, key with
    | EVar name, Named "length" when Set.contains name emitter.RestFrameReadNames ->
        emitPushCachedRaxResult emitter (fun () -> emitRestFrameLengthToRaxInline emitter)
        true
    | EVar name, Computed keyExpr when Set.contains name emitter.RestFrameReadNames ->
        match tryRestFrameReadIndexExpr keyExpr with
        | Some index ->
            emitPushCachedRaxResult emitter (fun () -> emitRestFrameIndexToRaxInline emitter index)
            true
        | None -> false
    | _ -> false

let private emitB4CatchRestoreStub (buf: B4Asm) =
    // Generic throw trampolines only promise RSP = handler frame and RAX =
    // exception value. Restore B4's VM registers here before entering the
    // actual catch body.
    buf.Load(Reg.R2, Reg.SP, 24)
    buf.Store(heapBase, gcRootSpillBaseDisp, Reg.R2)
    let jeNoRootFramePatch = buf.Branch(C.isZero Reg.R2)
    buf.Load(Reg.R9, Reg.R2, 8)
    let jmpRootCountDonePatch = buf.Jump()
    let noRootFramePos = buf.Position
    buf.PatchTo(jeNoRootFramePatch, noRootFramePos)
    buf.Zero(Reg.R9)
    let rootCountDonePos = buf.Position
    buf.PatchTo(jmpRootCountDonePatch, rootCountDonePos)
    buf.Store(heapBase, gcRootSpillCountDisp, Reg.R9)
    buf.Load(allocPtr, heapBase, allocPtrDisp)
    buf.Load(Reg.FP, Reg.SP, 16)
    buf.Load(evalSp, Reg.SP, 32)
    buf.Load(heapBase, Reg.SP, 40)
    buf.Load(Reg.R15, Reg.SP, 48)
    buf.Load(Reg.R8, Reg.SP, 56)
    buf.Zero(Reg.R2)
    buf.Store(heapBase, exceptionValueDisp, Reg.R2)
    buf.JumpReg(Reg.R8)

let private emitPushExceptionHandlerInline emitter =
    emitter.Buffer.Load(Reg.R2, heapBase, exceptionHandlerChainDisp)
    // Allocate 64 bytes (was 56).  Frame uses offsets 0..48 (7 qwords); the
    // 8-byte tail at [rsp+56] is unused padding to keep RSP 16-byte aligned
    // for downstream threaded calls.  56 = 8 mod 16 would shift body-RSP off
    // SysV pre-CALL alignment for every threaded call inside a try block.
    emitter.Buffer.AdjustSp(-64)
    emitter.Buffer.Store(Reg.SP, 0, Reg.R2)
    let restoreStubPatch = emitter.Buffer.LeaSite(Reg.R2)
    emitter.Buffer.Store(Reg.SP, 8, Reg.R2)
    emitter.Buffer.Store(Reg.SP, 16, Reg.FP)
    emitter.Buffer.Load(Reg.R2, heapBase, gcRootSpillBaseDisp)
    emitter.Buffer.Store(Reg.SP, 24, Reg.R2)
    emitter.Buffer.Store(Reg.SP, 32, evalSp)
    emitter.Buffer.Store(Reg.SP, 40, heapBase)
    emitter.Buffer.Store(Reg.SP, 48, Reg.R15)
    let catchTargetPatch = emitter.Buffer.LeaSite(Reg.R2)
    emitter.Buffer.Store(Reg.SP, 56, Reg.R2)
    emitter.Buffer.Mov(Reg.R11, Reg.SP)
    emitter.Buffer.Store(heapBase, exceptionHandlerChainDisp, Reg.R11)
    emitRspCheckSave emitter.Buffer
    restoreStubPatch, catchTargetPatch

let private emitPopExceptionHandlerInline emitter =
    emitter.Buffer.Load(Reg.R2, Reg.SP, 0)
    emitter.Buffer.Store(heapBase, exceptionHandlerChainDisp, Reg.R2)
    emitter.Buffer.AdjustSp(64)
    emitRspCheckSave emitter.Buffer

let private emitPopActiveExceptionHandlersInline emitter =
    for _ = 1 to emitter.ActiveExceptionHandlers do
        emitPopExceptionHandlerInline emitter

let private emitGlobalNamedStore jit emitter name =
    let icSlotAddr = getOrAllocGlobalICSlot name
    emitFlushStackCache emitter
    emitter.Buffer.MovImm32(Reg.R0, (uint32 (getNameSymbol name)))
    emitter.Buffer.MovImm(Reg.R9, int64 (uint64 icSlotAddr))
    emitThreadedCallNoLiveCache emitter (getSemanticGlobalNamedWriteICWord jit)

let private emitGlobalVarDeclare jit emitter name =
    emitFlushStackCache emitter
    emitter.Buffer.MovImm32(Reg.R0, (uint32 (getNameSymbol name)))
    emitThreadedCallNoLiveCache emitter (getGlobalVarDeclareWord jit)

let private emitGlobalDeclaration jit emitter mode name =
    emitFlushStackCache emitter
    emitter.Buffer.MovImm32(Reg.R0, (uint32 (getNameSymbol name)))
    emitThreadedCallNoLiveCache emitter (getGlobalDeclarationWord jit mode)

let private emitGlobalLexicalInit jit emitter name =
    emitFlushStackCache emitter
    emitter.Buffer.MovImm32(Reg.R0, (uint32 (getNameSymbol name)))
    emitThreadedCallNoLiveCache emitter (getGlobalLexicalInitWord jit)
    emitDropInline emitter

let private emitGlobalNamedStoreIfNeeded jit emitter name =
    match bindingRef emitter name with
    | Global -> emitGlobalNamedStore jit emitter name
    | _ -> ()

let private emitGlobalVarDeclareIfNeeded jit emitter name =
    match bindingRef emitter name with
    | Global -> emitGlobalVarDeclare jit emitter name
    | _ -> ()

let private emitStoreLocalAndDropInline jit emitter name =
    match bindingRef emitter name with
    | StackLocal when stackCacheActive emitter && emitter.StackCacheDepth > 0 ->
        emitter.Buffer.Store(Reg.FP, (localRootDisp emitter name), Reg.R0)
        emitDropInline emitter
    | StackLocal ->
        emitFlushStackCache emitter
        emitter.Buffer.Sub(evalSp, 8)
        emitter.Buffer.Load(Reg.R0, evalSp, 0)
        emitter.Buffer.Store(Reg.FP, (localRootDisp emitter name), Reg.R0)
    | _ ->
        emitStoreLocalInline emitter name
        emitGlobalNamedStoreIfNeeded jit emitter name
        emitDropInline emitter

let private emitInitializeUndefinedAndDropInline jit emitter name =
    match bindingRef emitter name with
    | StackLocal ->
        emitInitLocalUndefinedDispInline emitter (localRootDisp emitter name)
    | _ ->
        emitPushUndefinedInline emitter
        emitStoreLocalAndDropInline jit emitter name

let private emitJumpInline emitter =
    emitFlushStackCache emitter
    emitter.Buffer.Jump()

let private makeJumpTarget (emitter: ThreadedEmitter) : JumpTarget =
    { Patches = ResizeArray(); HandlerDepth = emitter.ActiveExceptionHandlers }

let private emitPopExceptionHandlersToDepthInline (emitter: ThreadedEmitter) targetDepth =
    let popCount = max 0 (emitter.ActiveExceptionHandlers - targetDepth)
    for _ = 1 to popCount do
        emitPopExceptionHandlerInline emitter

let private finallyKindNormal = 0
let private finallyKindThrow = 1
let private finallyKindReturn = 2
let private finallyKindFirstJump = 3

let private makeFinallyScope (emitter: ThreadedEmitter) : FinallyScope =
    let suffix = emitter.Buffer.Position
    { HandlerDepth = emitter.ActiveExceptionHandlers
      KindTemp = sprintf "$b4$finKind%d" suffix
      ValueTemp = sprintf "$b4$finValue%d" suffix
      EntryPatches = ResizeArray()
      HasReturn = false
      JumpExits = ResizeArray() }

/// Leave the region protected by `scope` for its finally body: pop every handler
/// pushed since the try began (the try's own and those of trys nested in it),
/// record the completion kind and jump to the finally entry. The eval stack must
/// be empty; a completion value is already in scope.ValueTemp.
let private emitEnterFinallyInline (emitter: ThreadedEmitter) (scope: FinallyScope) kind =
    emitFlushStackCache emitter
    emitPopExceptionHandlersToDepthInline emitter scope.HandlerDepth
    emitter.Buffer.MovImm(Reg.R2, int64 ((uint64 (Js.Value.Tagged.mkSmi kind))))
    emitStoreTaggedRegToTempInline emitter scope.KindTemp Reg.R2
    scope.EntryPatches.Add(emitJumpInline emitter)

/// break/continue. A target outside the innermost enclosing try..finally is reached
/// through that finally: the jump becomes a recorded completion, and the dispatch
/// after the finally body re-issues it from there (so it passes through each
/// enclosing finally in turn). Otherwise jump directly, popping handlers to the
/// target's depth.
let private emitJumpToTargetInline (emitter: ThreadedEmitter) (target: JumpTarget) =
    match emitter.FinallyStack with
    | scope :: _ when target.HandlerDepth <= scope.HandlerDepth ->
        let index =
            match scope.JumpExits.FindIndex(fun known -> obj.ReferenceEquals(known.Patches, target.Patches)) with
            | -1 ->
                scope.JumpExits.Add target
                scope.JumpExits.Count - 1
            | known -> known
        emitEnterFinallyInline emitter scope (finallyKindFirstJump + index)
    | _ ->
        emitPopExceptionHandlersToDepthInline emitter target.HandlerDepth
        target.Patches.Add(emitJumpInline emitter)

let private patchJumpTarget (emitter: ThreadedEmitter) (target: JumpTarget) targetPos =
    for patch in target.Patches do
        emitter.Buffer.PatchTo(patch, targetPos)

let private bindPendingLabel (emitter: ThreadedEmitter) (breakTarget: JumpTarget) (continueTarget: JumpTarget option) =
    match emitter.PendingLabel with
    | Some label ->
        let hadOld, oldTarget = emitter.Labels.TryGetValue label
        emitter.Labels.[label] <- { BreakTarget = breakTarget; ContinueTarget = continueTarget }
        emitter.PendingLabel <- None
        fun () ->
            if hadOld then emitter.Labels.[label] <- oldTarget
            else ignore (emitter.Labels.Remove label)
    | None ->
        fun () -> ()

let private emitJumpIfTrueInline emitter =
    if stackCacheActive emitter && emitter.StackCacheDepth = 1 then
        emitter.Buffer.Sub(evalSp, 8)
        emitter.StackCacheDepth <- 0
    else
        emitFlushStackCache emitter
        emitter.Buffer.Sub(evalSp, 8)
        emitter.Buffer.Load(Reg.R0, evalSp, 0)
    emitter.Buffer.Branch(C.cmpI Eq Reg.R0 (int32 (Js.Value.Tagged.mkBool true)))

let private patchRel32Operands (emitter: ThreadedEmitter) (patches: seq<Site>) targetPos =
    for patch in patches do
        emitter.Buffer.PatchTo(patch, targetPos)

let private emitTestRaxFalsyPatches (emitter: ThreadedEmitter) =
    let buf = emitter.Buffer
    buf.Mov(Reg.R1, Reg.R0)
    buf.Mov32(Reg.R1, Reg.R1)
    // Immediate falsy: 0 (raw), 1 (Smi 0), 2 (null), 3 (undefined), 4 (false).
    let jbeFalsy = buf.Branch(C.cmpI LeU Reg.R1 4)
    // Non-heap tags > 4 (true, non-zero Smi, Symbol) are always truthy.
    buf.And(Reg.R1, 7)
    let jneTruthy = buf.Branch(C.notZero Reg.R1)
    // Heap pointer: out-of-line check preserves RAX/RDX/R13 and returns ECX=1 iff falsy.
    buf.CallAbs(getHeapIsFalsyWord emitter.Jit)
    let jnzHeapFalsy = buf.Branch(C.notZero Reg.R1)
    buf.PatchHere(jneTruthy)
    [ jbeFalsy; jnzHeapFalsy ]

let private emitJumpIfFalseInline emitter =
    if stackCacheActive emitter && emitter.StackCacheDepth >= 1 then
        if emitter.StackCacheDepth >= 2 then
            emitter.Buffer.Store(evalSp, -16, Reg.R2)
        emitter.Buffer.Sub(evalSp, 8)
        emitter.StackCacheDepth <- 0
    else
        emitFlushStackCache emitter
        emitter.Buffer.Sub(evalSp, 8)
        emitter.Buffer.Load(Reg.R0, evalSp, 0)
    emitTestRaxFalsyPatches emitter

let private emitAndKeepFalseInline emitter =
    emitFlushStackCache emitter
    emitter.Buffer.Load(Reg.R0, evalSp, -8)
    let falsePatches = emitTestRaxFalsyPatches emitter
    emitter.Buffer.Sub(evalSp, 8)
    falsePatches

let private emitOrKeepTrueInline emitter =
    emitFlushStackCache emitter
    emitter.Buffer.Load(Reg.R0, evalSp, -8)
    let falsePatches = emitTestRaxFalsyPatches emitter
    let keepLeftPatch = emitJumpInline emitter
    patchRel32Operands emitter falsePatches emitter.Buffer.Position
    emitter.Buffer.Sub(evalSp, 8)
    keepLeftPatch

let private emitNullishKeepInline emitter =
    emitFlushStackCache emitter
    emitter.Buffer.Load(Reg.R0, evalSp, -8)
    emitter.Buffer.Mov(Reg.R1, Reg.R0)
    emitter.Buffer.Mov32(Reg.R1, Reg.R1)
    let jeUndefined = emitter.Buffer.Branch(C.cmpI Eq Reg.R1 (int32 Js.Value.Tagged.jsUndefined))
    let jeNull = emitter.Buffer.Branch(C.cmpI Eq Reg.R1 (int32 Js.Value.Tagged.jsNull))
    let keepLeftPatch = emitJumpInline emitter
    let nullishPos = emitter.Buffer.Position
    emitter.Buffer.PatchTo(jeUndefined, nullishPos)
    emitter.Buffer.PatchTo(jeNull, nullishPos)
    emitter.Buffer.Sub(evalSp, 8)
    keepLeftPatch

let private emitUnsupported jit emitter =
    emitter.UnsupportedCount <- emitter.UnsupportedCount + 1
    emitThreadedCall emitter (getUnsupportedWord jit)

let private forLoopTargetName = function
    | Some(SVarDecl [{ Name = name }]) -> Some name
    | Some(SExpr(EVar name)) -> Some name
    | _ -> None

let private loopNeedsCapturedLexicalClone emitter init =
    match init with
    | None -> false
    | Some stmt ->
        not (Walk.run (Walk.single (Walk.Statement stmt)) (fun push node ->
            match node with
            | Walk.Statement(SBlock body) -> Walk.body body push; true
            | Walk.Statement(SVarDecl decls) ->
                decls |> List.forall (fun decl ->
                    match decl.Kind, bindingRef emitter decl.Name with
                    | (Let | Const), LocalEnv _ -> false
                    | _ -> true)
            | _ -> true))

let private allowedGlobalsForParts (bindings: IReadOnlyDictionary<string, BindingRef>) (globalLexicals: Set<string>) =
    if bindings.Count = 0 then Set.empty
    else
        let mutable globals = Set.empty
        for KeyValue(name, binding) in bindings do
            if binding = Global
               && not (Set.contains name globalLexicals)
               && not (runtimeGlobalLexicals.Contains name) then
                globals <- Set.add name globals
        globals

let private allowedGlobalsForLayout (layout: FunctionLayout) =
    allowedGlobalsForParts layout.Bindings layout.GlobalLexicals

let private envsForParts (needsEnv: bool) (envSlots: IReadOnlyDictionary<string, int>) (constLocals: IReadOnlySet<string>) (parentEnvsList: (Dictionary<string, int> * HashSet<string>) list) (bindings: IReadOnlyDictionary<string, BindingRef>) : Result<Map<string, int * bool> * Map<string, int * int * bool>, string> =
    let mutable localEnvs = Map.empty
    if needsEnv then
        for KeyValue(name, slot) in envSlots do
            localEnvs <- Map.add name (slot, constLocals.Contains name) localEnvs
    if bindings.Count = 0 then
        Ok (localEnvs, Map.empty)
    else
        let rec tryEnvConsts depth (envs: (System.Collections.Generic.Dictionary<string, int> * HashSet<string>) list) =
            match envs, depth with
            | [], _ -> None
            | (_, consts) :: _, 0 -> Some consts
            | _ :: rest, d when d > 0 -> tryEnvConsts (d - 1) rest
            | _ -> None
        let depthBias = if needsEnv then 1 else 0
        let mutable parentEnvs = Map.empty
        let mutable errorReason : string option = None
        for KeyValue(name, binding) in bindings do
            if errorReason.IsNone then
                match binding with
                | LocalEnv slot ->
                    if not needsEnv then
                        errorReason <- Some (sprintf "unexpected local environment binding: %s" name)
                    else
                        localEnvs <- Map.add name (slot, constLocals.Contains name) localEnvs
                | ParentEnv(depth, slot) ->
                    match tryEnvConsts (depth - depthBias) parentEnvsList with
                    | Some consts ->
                        parentEnvs <- Map.add name (depth, slot, consts.Contains name) parentEnvs
                    | None ->
                        errorReason <- Some (sprintf "parent environment depth %d out of range for %s" depth name)
                | StackLocal | Global -> ()
        match errorReason with
        | Some why -> Error why
        | None -> Ok (localEnvs, parentEnvs)

let private envsForLayout (layout: FunctionLayout) : Result<Map<string, int * bool> * Map<string, int * int * bool>, string> =
    envsForParts layout.NeedsEnv layout.EnvSlots layout.ConstLocals layout.ParentEnvs layout.Bindings

/// At this point the iteration's step (for) or test (do/while) has already
/// executed. There is no operand stack to translate. The canonical side entry
/// receives the current bindings as JS arguments and owns the *rest of the
/// function*, including the statements after the loop. Nothing returns to its
/// baseline loop header on the promoted path.
let private emitBackedgeProbe (emitter: ThreadedEmitter) siteId loop =
    match emitter.Tiering, emitter.Layout.Function, emitter.FunctionIndex with
    | Some options, Some fn, Some ftIdx when options.BackedgeThreshold > 0 ->
        let isFastAsync = not options.Trace && options.BackedgeThreshold > 20
        let maxNodes = if isFastAsync then hotTierMaxNodes () else 0
        let reason =
            if fn.Kind <> Ordinary then Some "suspendable function"
            elif not (Set.isEmpty emitter.RestFrameReadNames) then Some "rest-frame-read frame"
            elif emitter.ActiveExceptionHandlers <> 0 || not emitter.FinallyStack.IsEmpty then Some "live handler"
            elif isFastAsync then
                // Zero-allocation bounded pre-filter: skips oversized, call/alloc-dominated,
                // or unreachable/unsupported loops before calling canExtractTierLoopTail,
                // allocating a PendingTierSite/tier-site cell, or flushing the stack cache.
                if not (Js.Compile.JsIRToHL.isTierLoopWorthProbing maxNodes options.BackedgeThreshold siteId fn) then
                    Some "loop prefilter skipped"
                else None
            elif not (Js.Compile.JsIRToHL.canExtractTierLoopTail siteId fn.Body) then
                Some "not a direct function-body loop"
            else None
        match reason with
        | Some why ->
            if options.Trace then
                eprintfn "[tier-skip] backedge FuncId=%d siteId=%d: %s" fn.FuncId siteId why
        | None ->
            let maxNodes = if isFastAsync then maxNodes else hotTierMaxNodes ()
            let hasEnv = emitter.Layout.NeedsEnv
            let names =
                if hasEnv then
                    emitter.SnapshotLocals
                    |> List.filter (fun name -> match bindingRef emitter name with StackLocal -> true | _ -> false)
                else
                    emitter.SnapshotLocals
            let mutable preparedOpt : (Set<string> * Map<string, int * bool> * Map<string, int * int * bool>) option = None
            let siteOpt =
                if isFastAsync then
                    let bindings = emitter.Layout.Bindings
                    let globalLexicals = emitter.Layout.GlobalLexicals
                    let needsEnv = emitter.Layout.NeedsEnv
                    let envSlots = emitter.Layout.EnvSlots
                    let constLocals = emitter.Layout.ConstLocals
                    let parentEnvsList = emitter.Layout.ParentEnvs
                    let preCheck () =
                        if not (Js.Compile.JsIRToHL.canExtractTierLoopTail siteId fn.Body) then
                            Error "not a direct function-body loop"
                        else
                        match envsForParts needsEnv envSlots constLocals parentEnvsList bindings with
                        | Error why -> Error why
                        | Ok (localEnvs, parentEnvs) ->
                            let allowedGlobals = allowedGlobalsForParts bindings globalLexicals
                            match Js.Compile.JsIRToHL.checkTierLoopPreEligibilityWithEnvs maxNodes allowedGlobals localEnvs parentEnvs fn loop names with
                            | Error why -> Error why
                            | Ok () ->
                                preparedOpt <- Some (allowedGlobals, localEnvs, parentEnvs)
                                Ok allowedGlobals
                    let prepare heapBase witness checkGen =
                        let allowedGlobals, localEnvs, parentEnvs =
                            match preparedOpt with
                            | Some v -> v
                            | None ->
                                match envsForParts needsEnv envSlots constLocals parentEnvsList bindings with
                                | Ok (le, pe) -> allowedGlobalsForParts bindings globalLexicals, le, pe
                                | Error _ -> Set.empty, Map.empty, Map.empty
                        options.PrepareLoop heapBase fn loop names allowedGlobals localEnvs parentEnvs witness checkGen
                    Some (registerTierSite options.BackedgeThreshold fn.FuncId ftIdx (Some siteId) ignore false preCheck prepare ignore)
                else
                    match envsForLayout emitter.Layout with
                    | Error why ->
                        if options.Trace then
                            eprintfn "[tier-skip] backedge FuncId=%d siteId=%d: %s" fn.FuncId siteId why
                        None
                    | Ok (localEnvs, parentEnvs) ->
                        let allowedGlobals = allowedGlobalsForLayout emitter.Layout
                        if Js.Compile.JsIRToHL.isTierLoopPreEligibleWithEnvs maxNodes allowedGlobals localEnvs parentEnvs fn loop names then
                            Some (registerTierSite options.BackedgeThreshold fn.FuncId ftIdx (Some siteId) ignore options.Trace (fun () -> Ok allowedGlobals)
                                    (fun heapBase witness checkGen -> options.PrepareLoop heapBase fn loop names allowedGlobals localEnvs parentEnvs witness checkGen) ignore)
                        else
                            if options.Trace then
                                match Js.Compile.JsIRToHL.checkTierLoopPreEligibilityWithEnvs maxNodes allowedGlobals localEnvs parentEnvs fn loop names with
                                | Error why -> eprintfn "[tier-skip] backedge FuncId=%d siteId=%d: %s" fn.FuncId siteId why
                                | Ok () -> ()
                            None
            match siteOpt with
            | None -> ()
            | Some site ->
                    let buf = emitter.Buffer
                    emitFlushStackCache emitter
                    emitValueStackAtBaseCheck buf
                    // Both caller-pushed values are live at the transfer, including
                    // across any collecting call made earlier in the baseline body.
                    markThisRooted emitter
                    markLocalRootDisp emitter 32
                    buf.MovImm(Reg.R11, int64 ((uint64 (tierCellAddress site))))
                    let skipPatches = ResizeArray<Site>()
                    if not options.Trace then
                        // Hot warmup/rejected/in-flight path: single load from +0.
                        // +0 states: >0 counting down, 0 check +8 (compiled or invalidated), -1/-2 rejected/in-flight.
                        buf.Load(Reg.R1, Reg.R11, 0)
                        let notCounting = buf.Branch(C.cmpI Le Reg.R1 0)
                        buf.Sub(Reg.R1, 1)
                        buf.Store(Reg.R11, 0, Reg.R1)
                        skipPatches.Add(buf.Branch(C.notZero Reg.R1))
                        // Compilation may allocate. Re-read the receiver, callee and
                        // every binding from the rewritten frame, not from old registers.
                        emitPushValueStackRootFrame buf 0
                        emitTierCompileCall buf site
                        emitPopRootDescriptor buf
                        skipPatches.Add(buf.Branch(C.isZero Reg.R0))
                        let goCompiled = emitJumpInline emitter
                        buf.PatchHere(notCounting)
                        skipPatches.Add(buf.Branch(C.cmpI Lt Reg.R1 0))
                        buf.Load(Reg.R0, Reg.R11, 8)
                        skipPatches.Add(buf.Branch(C.isZero Reg.R0))
                        buf.PatchHere(goCompiled)
                    else
                        buf.Load(Reg.R0, Reg.R11, 8)
                        let alreadyCompiled = buf.Branch(C.notZero Reg.R0)
                        buf.Load(Reg.R1, Reg.R11, 0)
                        skipPatches.Add(buf.Branch(C.cmpI Le Reg.R1 0))
                        buf.Sub(Reg.R1, 1)
                        buf.Store(Reg.R11, 0, Reg.R1)
                        skipPatches.Add(buf.Branch(C.notZero Reg.R1))

                        // Compilation may allocate. Re-read the receiver, callee and
                        // every binding from the rewritten frame, not from old registers.
                        emitPushValueStackRootFrame buf 0
                        emitTierCompileCall buf site
                        emitPopRootDescriptor buf
                        skipPatches.Add(buf.Branch(C.isZero Reg.R0))
                        buf.PatchHere(alreadyCompiled)

                    // JS-call entry: receiver, count (including the closure), closure,
                    // then the canonical stack locals (plus live b4Env when NeedsEnv).
                    // No JS heap allocation or safepoint occurs while building this area.
                    // Past the call, the baseline activation needs only its native return
                    // metadata; the optimized frame owns and traces the live JS values.
                    // Slot k = k-th word from SP: this, count, closure, locals[, b4Env].
                    let extraEnv = if hasEnv then 1 else 0
                    let argCount = names.Length + extraEnv
                    let pushed = argCount + 3
                    let area = buf.CallPadFor pushed + Abi.pushSize pushed
                    buf.AdjustSp(-area)
                    buf.Load32(Reg.R1, Reg.FP, thisFrameDisp)
                    buf.Sext32(Reg.R1, Reg.R1)
                    buf.Store(Reg.SP, 0, Reg.R1)
                    buf.MovImm(Reg.R1, int64 ((uint64 (argCount + 1))))
                    buf.Store(Reg.SP, 8, Reg.R1)
                    buf.Load32(Reg.R1, Reg.FP, 32)
                    buf.Store(Reg.SP, 16, Reg.R1)
                    names |> List.iteri (fun i name ->
                        buf.Load32(Reg.R1, Reg.FP, (localRootDisp emitter name))
                        buf.Sext32(Reg.R1, Reg.R1)
                        buf.Store(Reg.SP, 24 + 8 * i, Reg.R1))
                    if hasEnv then
                        buf.Load32(Reg.R1, Reg.FP, envFrameDisp)
                        buf.Sext32(Reg.R1, Reg.R1)
                        buf.Store(Reg.SP, 24 + 8 * names.Length, Reg.R1)
                    buf.Store(heapBase, allocPtrDisp, allocPtr)
                    buf.CallReg(Reg.R0)
                    buf.AdjustSp(area)
                    buf.Mov32(Reg.R0, Reg.R0)
                    emitReturnRaxWithEpilogue emitter
                    buf.PatchAllHere(Seq.toList skipPatches)
    | _ -> ()

// ---------------------------------------------------------------------------
// Suspension (docs/SUSPENSION-DESIGN.md, stage S2)
// ---------------------------------------------------------------------------

module CoroLayout = Js.QuoteLang.CoroutineLayout

/// The activation of the running frame. A rooted frame temp, so every saved frame
/// carries it and a resumed frame gets it back with the rest of the locals.
let private coroActTemp = "$b4$coro_act"
/// The callee, captured at the top of the normal entry: the caller-pushed copy at
/// [rbp+32] is not a GC root, this temp is. (`this` needs no temp: [rbp+16] is in the
/// root table of every function that reads it, and a resumed frame is called with
/// the activation's `this` - coroCreate stores it, generator / async resume pass it.)
let private coroCalleeTemp = "$b4$coro_callee"
let private coroFunctionTemp = "$b4$coro_fn"

/// JS_B4_SUSPEND_GC_STRESS=1: force a minor collection at every suspend (after the
/// frame is saved, before the frame is left) and at every resume (after the frame
/// is restored, before the resume request is delivered).
let private suspendGcStressLazy =
    lazy (System.Environment.GetEnvironmentVariable("JS_B4_SUSPEND_GC_STRESS") = "1")

let private runtimeContextSlotDisp (slot: int64) =
    int32 (Js.IR.RuntimeContextLayout.RuntimeContextHeapSlotsBase + slot * 8L - int64 contextSize)

/// Push an intrinsic kept in a runtime-context heap slot. The slot is a GC root and
/// is not reachable from page code, so this is not a name lookup.
let private emitPushRuntimeContextSlotInline (emitter: ThreadedEmitter) (slot: int64) =
    emitFlushStackCache emitter
    emitter.Buffer.Load32(Reg.R0, heapBase, (runtimeContextSlotDisp slot))
    emitPushRaxMemoryInline emitter

let private emitPushRealmIntrinsicInline (emitter: ThreadedEmitter) (index: int64) =
    emitFlushStackCache emitter
    emitter.Buffer.Load32(Reg.R0, heapBase, (runtimeContextSlotDisp Js.QuoteLang.JsHeap.RuntimeContextSlot.iteratorIntrinsics))
    emitter.Buffer.AddR(Reg.R0, heapBase)
    emitter.Buffer.Load32(Reg.R0, Reg.R0, (coroSlotDisp index))
    emitPushRaxMemoryInline emitter

let private emitForceMinorGcForStress (jit: JitCompiler) (emitter: ThreadedEmitter) =
    if suspendGcStressLazy.Value then
        emitThreadedCall emitter (getForceMinorGcWord jit)
        emitDropInline emitter

/// Invariant I2 under JS_B4_STACK_CHECK=1: at a suspend the stack cache is flushed
/// and the only thing on the native stack below the value-stack base is the live
/// handler records, 64 bytes each. ud2 on violation.
let private emitSuspendInvariantCheck (emitter: ThreadedEmitter) =
    if emitter.StackCacheDepth <> 0 then
        failwithf "B4 suspend invariant I2: stack cache depth %d at a suspend in %s" emitter.StackCacheDepth emitter.FunctionName
    if stackCheckEnabledLazy.Value then
        emitter.Buffer.Mov(Reg.R11, Reg.SP)
        emitter.Buffer.Add(Reg.R11, (64 * emitter.ActiveExceptionHandlers))
        emitter.Buffer.Load(Reg.R9, Reg.FP, valueStackBaseDisp)
        emitter.Buffer.TrapUnless(C.cmpR Eq Reg.R11 Reg.R9)

/// A JS function entered with RSP below Context.StackLimit throws RangeError "Maximum call
/// stack size exceeded" (the pre-built one: no allocation). The frame is complete here, so the
/// throw unwinds like any other from the body. A limit of 0 (no entry set one) never fires.
let private emitStackLimitCheck (emitter: ThreadedEmitter) =
    let buf = emitter.Buffer
    buf.Load(Reg.R11, heapBase, stackLimitDisp)
    buf.Mov(Reg.R9, Reg.SP)
    let jaePatch = buf.Branch(C.cmpR GeU Reg.R9 Reg.R11)
    emitNullaryBuiltinInline emitter "js_throw_stack_overflow"
    buf.PatchHere(jaePatch)

/// The frame prologue shared by the normal entry and the resume entry.
let private emitFramePrologue (emitter: ThreadedEmitter) (funcIdx: int) =
    emitter.Buffer.EnterFrame()
    emitter.Buffer.Push savedFrameRegs
    emitReserveStackFrame emitter
    emitEnterCurrentBaselineFtIdxInline emitter funcIdx
    emitInitializeRootMetadata emitter
    emitter.Buffer.Mov(evalSp, Reg.SP)

/// Everything of a suspendable function that lives after its epilogue: the resume
/// entry, one resume stub per site and the dispatch table. Returns the code offset
/// of the resume entry.
///
/// The body of a suspendable function only ever runs in a frame entered through the
/// resume entry, which the runtime driver calls through `fn_apply_protected`. An
/// exception that leaves the body unwinds to that call, and the driver marks the
/// activation completed and rethrows (CoroutineRuntime `resume`).
///
/// Resume entry: frame prologue only - no parameter binding, no `this`
/// substitution, no env allocation; all of that is in the saved frame. Argument 0
/// is the activation. Reads `state`, traps unless it is a site of this function
/// (I4), marks the activation executing and jumps through the table.
///
/// Resume stub k: re-push one handler record per record that was live at site k,
/// outermost first (R13 is at the value-stack base, as at every `try` entry),
/// restore the saved frame, continue at the site.
let private emitSuspendTail
    (jit: JitCompiler)
    (emitter: ThreadedEmitter)
    (suspend: SuspendState)
    (funcIdx: int) =
    let buf = emitter.Buffer

    // -- resume entry
    let resumeEntryPos = buf.Position
    emitFramePrologue emitter funcIdx
    buf.Load32(Reg.R0, Reg.FP, 40)
    buf.AddR(Reg.R0, heapBase)
    buf.Load32(Reg.R1, Reg.R0, (coroSlotDisp CoroLayout.state))
    // I4: state must be a smi k with 0 <= k < siteCount.
    buf.Mov(Reg.R2, Reg.R1)
    buf.And(Reg.R2, 7)
    buf.TrapUnless(C.cmpI Eq Reg.R2 1)
    buf.Shr(Reg.R1, 3)
    buf.TrapUnless(C.cmpI LtU Reg.R1 suspend.Sites.Count)
    buf.MovImm(Reg.R2, int64 ((uint64 (uint32 (Js.Value.Tagged.mkSmi (int CoroLayout.stateExecuting))))))
    buf.Store32(Reg.R0, (coroSlotDisp CoroLayout.state), Reg.R2)  // gc-store: smi
    // Dispatch: a compare chain on the site index (no code-embedded table).
    let dispatch = [| for k in 0 .. suspend.Sites.Count - 1 -> buf.Branch(C.cmpI Eq Reg.R1 k) |]
    buf.Trap()

    // -- resume stubs
    let stubPositions =
        suspend.Sites
        |> Seq.map (fun site ->
            let stubPos = buf.Position
            for handler in site.Handlers do
                if handler.RestoreStubPos < 0 || handler.TargetPos < 0 || site.ResumePos < 0 then
                    failwithf "B4 suspend: unresolved resume position in %s" emitter.FunctionName
                let stubPatch, targetPatch = emitPushExceptionHandlerInline emitter
                buf.PatchTo(stubPatch, handler.RestoreStubPos)
                buf.PatchTo(targetPatch, handler.TargetPos)
            buf.Load32(Reg.R0, Reg.FP, 40)
            buf.AddR(Reg.R0, heapBase)
            buf.Load32(Reg.R0, Reg.R0, (coroSlotDisp CoroLayout.frame))
            emitThreadedCallUnchecked emitter (getRestoreSuspendFrameWord jit)
            if stackCheckEnabledLazy.Value then
                // I5: the handler chain head is the innermost record just pushed
                // (with none, it is the driver's protected-call record, outside
                // this frame), and the native stack holds exactly the re-pushed
                // records.
                if not site.Handlers.IsEmpty then
                    buf.Load(Reg.R11, heapBase, exceptionHandlerChainDisp)
                    buf.Mov(Reg.R9, Reg.SP)
                    buf.TrapUnless(C.cmpR Eq Reg.R11 Reg.R9)
                buf.Mov(Reg.R11, Reg.SP)
                buf.Add(Reg.R11, (64 * site.Handlers.Length))
                buf.Load(Reg.R9, Reg.FP, valueStackBaseDisp)
                buf.TrapUnless(C.cmpR Eq Reg.R11 Reg.R9)
            buf.JumpTo(site.ResumePos)
            stubPos)
        |> Seq.toArray

    stubPositions |> Array.iteri (fun k stubPos -> buf.PatchTo(dispatch.[k], stubPos))
    resumeEntryPos

/// Parent emitters resume immediately after their child's last byte.
[<Struct>]
type private EmitAction =
    | ResumeEmit of (unit -> EmitAction)
    | FinishEmit

[<Struct>]
type private EmitTask =
    | EmitDone
    | EmitDeferred of resume: ((unit -> EmitAction) -> EmitAction)

let private resumeEmitNext (next: unit -> EmitTask) (continuation: unit -> EmitAction) =
    ResumeEmit(fun () ->
        match next () with
        | EmitDone -> continuation ()
        | EmitDeferred resume -> resume continuation)

let private deferEmit (body: unit -> EmitTask) =
    EmitDeferred(fun continuation -> resumeEmitNext body continuation)

let private runEmitTask (task: EmitTask) =
    match task with
    | EmitDone -> ()
    | EmitDeferred resume ->
        let mutable finished = false
        let mutable action = resume (fun () ->
            finished <- true
            FinishEmit)
        while not finished do
            match action with
            | ResumeEmit step -> action <- step ()
            | FinishEmit -> finished <- true

[<Literal>]
let private maxEmissionDepth = 64

[<AbstractClass; Sealed>]
type private EmitDepth =
    [<ThreadStatic; DefaultValue>]
    static val mutable private depth: int
    static member Depth
        with get () = EmitDepth.depth
        and set value = EmitDepth.depth <- value

type private EmitBuilder() =
    member _.Zero() : EmitTask = EmitDone
    member _.Yield(task: EmitTask) : EmitTask = task
    member _.Delay(body: unit -> EmitTask) = body
    member _.Combine(first: EmitTask, second: unit -> EmitTask) : EmitTask =
        match first with
        | EmitDone -> second ()
        | EmitDeferred start ->
            EmitDeferred(fun continuation -> start (fun () -> resumeEmitNext second continuation))
    member _.While(guard: unit -> bool, body: unit -> EmitTask) : EmitTask =
        let syncLoop () =
            let mutable running = true
            let mutable deferred = ValueNone
            while running && guard () do
                match body () with
                | EmitDone -> ()
                | EmitDeferred resume ->
                    running <- false
                    deferred <- ValueSome resume
            deferred
        match syncLoop () with
        | ValueNone -> EmitDone
        | ValueSome firstResume ->
            EmitDeferred(fun continuation ->
                let rec continueLoop () =
                    match syncLoop () with
                    | ValueNone -> continuation ()
                    | ValueSome nextResume -> ResumeEmit(fun () -> nextResume continueLoop)
                ResumeEmit(fun () -> firstResume continueLoop))
    member _.For(items: seq<'T>, body: 'T -> EmitTask) : EmitTask =
        let cursor = items.GetEnumerator()
        let syncLoop () =
            let mutable deferred = ValueNone
            try
                let mutable running = true
                while running && cursor.MoveNext() do
                    match body cursor.Current with
                    | EmitDone -> ()
                    | EmitDeferred resume ->
                        running <- false
                        deferred <- ValueSome resume
            with _ ->
                cursor.Dispose()
                reraise()
            if deferred.IsNone then cursor.Dispose()
            deferred
        match syncLoop () with
        | ValueNone -> EmitDone
        | ValueSome firstResume ->
            EmitDeferred(fun continuation ->
                let rec continueLoop () =
                    match syncLoop () with
                    | ValueNone -> continuation ()
                    | ValueSome nextResume -> ResumeEmit(fun () -> nextResume continueLoop)
                ResumeEmit(fun () -> firstResume continueLoop))
    member _.Run(body: unit -> EmitTask) : EmitTask =
        if EmitDepth.Depth >= maxEmissionDepth then
            deferEmit body
        else
            EmitDepth.Depth <- EmitDepth.Depth + 1
            try
                match body () with
                | EmitDone -> EmitDone
                | pending ->
                    runEmitTask pending
                    EmitDone
            finally
                EmitDepth.Depth <- EmitDepth.Depth - 1

let private emitTask = EmitBuilder()

let private emitLeaf (emitter: ThreadedEmitter) expr =
    let jit = emitter.Jit
    match expr with
    | ELiteral lit ->
        match lit, taggedLiteralBits lit with
        | LUndefined, _ -> emitPushUndefinedInline emitter
        | _, Some bits -> emitPushBits jit emitter bits
        | LString s, None -> emitPushBits jit emitter (getInternedStringBits s)
        | LNumber n, None ->
            emitFlushStackCache emitter
            emitter.Buffer.MovImm(Reg.R7, int64 (uint64 (BitConverter.DoubleToInt64Bits n)))
            emitThreadedCallNoLiveCache emitter (getPushNumberWord jit)
        | _, None ->
            emitPushUndefinedInline emitter
    | EVar name -> emitLoadNameInline jit emitter name
    | EThis -> emitPushThisInline emitter
    | EGlobalThis -> emitPushGlobalThisInline emitter
    | EIntrinsic intrinsic -> emitPushRuntimeContextSlotInline emitter (intrinsicSlot intrinsic)
    | _ -> invalidOp "Non-leaf expression in baseline leaf emission"

/// `await` outside an async function. In practice this is top-level await: the
/// program body is not a suspendable function (no activation, no resume entry), so
/// it cannot suspend. Synchronous peek instead: a fulfilled operand yields its value,
/// a rejected one throws its reason, and a pending one ends the script there,
/// returning undefined - the rest of the script never runs. A proper implementation
/// compiles the program body as a suspendable function driven like an async function
/// (docs/SUSPENSION-DESIGN.md, Q8).
type private InlineSmiCmpKind = CmpLt | CmpLe | CmpGt | CmpGe | CmpEq | CmpNe

type private InlineSmiOp =
    | SmiAdd
    | SmiSub
    | SmiBitAnd
    | SmiBitOr
    | SmiBitXor
    | SmiCmp of InlineSmiCmpKind

let private trySmiLiteralBits = function
    | ELiteral lit ->
        match taggedLiteralBits lit with
        | Some bits when (bits &&& 7L) = 1L -> Some(int32 bits)
        | _ -> None
    | _ -> None

let private tryInlineSmiOp = function
    | Js.Lang.Ast.Add -> Some SmiAdd
    | Js.Lang.Ast.Sub -> Some SmiSub
    | Js.Lang.Ast.BitAnd -> Some SmiBitAnd
    | Js.Lang.Ast.BitOr -> Some SmiBitOr
    | Js.Lang.Ast.BitXor -> Some SmiBitXor
    | Js.Lang.Ast.Lt -> Some(SmiCmp CmpLt)
    | Js.Lang.Ast.Le -> Some(SmiCmp CmpLe)
    | Js.Lang.Ast.Gt -> Some(SmiCmp CmpGt)
    | Js.Lang.Ast.Ge -> Some(SmiCmp CmpGe)
    | Js.Lang.Ast.StrictEq | Js.Lang.Ast.Eq -> Some(SmiCmp CmpEq)
    | Js.Lang.Ast.StrictNe | Js.Lang.Ast.Ne -> Some(SmiCmp CmpNe)
    | _ -> None

let private slowBinaryWordForOp jit = function
    | Js.Lang.Ast.Add -> getAddWord jit
    | op ->
        match tryGetBinaryBuiltinSpec op with
        | Some(builtinName, invertBool, swapOperands) ->
            if swapOperands then getBinaryBuiltinWordSwapped jit builtinName invertBool
            else getBinaryBuiltinWord jit builtinName invertBool
        | None -> failwithf "unexpected binary op %A" op

let private cmpOfKind = function
    | CmpLt -> Lt
    | CmpLe -> Le
    | CmpGt -> Gt
    | CmpGe -> Ge
    | CmpEq -> Eq
    | CmpNe -> Ne

/// The relation to branch on: `cmp` itself, or its negation.
let private cmpBranch (branchOnTrue: bool) (cmp: InlineSmiCmpKind) : Cmp =
    if branchOnTrue then cmpOfKind cmp else Cmp.negate (cmpOfKind cmp)

/// Emit stack-cache-aware inline binary op on `(Smi, SmiConst)` after `a` has been emitted.
let private emitSmiBinaryConstRhs (jit: JitCompiler) (emitter: ThreadedEmitter) (rawOp: Js.Lang.Ast.BinOp) (op: InlineSmiOp) (rhsSmi: int32) =
    let buf = emitter.Buffer
    let depth = emitter.StackCacheDepth
    let slowPatches = ResizeArray<Site>()
    if depth = 0 then
        buf.Load(Reg.R0, evalSp, -8)
    // Smi tag check on RAX (leaves RAX intact)
    buf.Mov(Reg.R1, Reg.R0)
    buf.Sub(Reg.R1, 1)
    buf.And(Reg.R1, 7)
    slowPatches.Add(buf.Branch(C.notZero Reg.R1))
    match op with
    | SmiAdd ->
        buf.Mov(Reg.R1, Reg.R0)
        slowPatches.Add(buf.Branch(CAddOverflows(W32, Reg.R1, Reg.R1, Imm(int64 ((rhsSmi - 1))))))
        buf.Mov(Reg.R0, Reg.R1)
        buf.Sext32(Reg.R0, Reg.R0)
    | SmiSub ->
        buf.Mov(Reg.R1, Reg.R0)
        slowPatches.Add(buf.Branch(CAddOverflows(W32, Reg.R1, Reg.R1, Imm(int64 ((-(rhsSmi - 1)))))))
        buf.Mov(Reg.R0, Reg.R1)
        buf.Sext32(Reg.R0, Reg.R0)
    | SmiBitAnd ->
        buf.And(Reg.R0, rhsSmi)
        buf.Sext32(Reg.R0, Reg.R0)
    | SmiBitOr ->
        if rhsSmi <> 1 then
            buf.Or(Reg.R0, rhsSmi)
        buf.Sext32(Reg.R0, Reg.R0)
    | SmiBitXor ->
        buf.MovImm32(Reg.R1, (uint32 rhsSmi))
        buf.XorR(Reg.R0, Reg.R1)
        buf.Or(Reg.R0, 1)
        buf.Sext32(Reg.R0, Reg.R0)
    | SmiCmp cmp ->
        buf.Sext32(Reg.R0, Reg.R0)
        buf.SetCond(C.cmpI (cmpOfKind cmp) Reg.R0 rhsSmi, Reg.R1)
        buf.Add(Reg.R1, 4)
        buf.Mov(Reg.R0, Reg.R1)
    if depth = 0 then
        buf.Store(evalSp, -8, Reg.R0)
    let jmpDone = buf.Jump()
    let slowPos = buf.Position
    buf.PatchAllTo(slowPatches, slowPos)
    if depth >= 1 then
        buf.Store(evalSp, -8, Reg.R0)
    buf.MovImm(Reg.R1, int64 ((uint64 (int64 rhsSmi))))
    buf.Store(evalSp, 0, Reg.R1)
    buf.Add(evalSp, 8)
    let savedDepth = emitter.StackCacheDepth
    emitter.StackCacheDepth <- 0
    if savedDepth >= 2 then
        buf.Store(evalSp, -24, Reg.R2)
    emitThreadedCallUnchecked emitter (slowBinaryWordForOp jit rawOp)
    if savedDepth >= 1 then
        buf.Load(Reg.R0, evalSp, -8)
    if savedDepth >= 2 then
        buf.Load(Reg.R2, evalSp, -16)
    emitter.StackCacheDepth <- savedDepth
    buf.PatchHere(jmpDone)

/// Stack-cache-aware fused `(a +/- constSmi) | 0` after `a` is evaluated.
/// Fast path checks `a` is Smi and `a +/- rhsSmi` fits in Smi (already int32).
let private emitSmiAddSubOrZeroConstRhs (jit: JitCompiler) (emitter: ThreadedEmitter) (innerOp: Js.Lang.Ast.BinOp) (op: InlineSmiOp) (rhsSmi: int32) =
    let buf = emitter.Buffer
    let depth = emitter.StackCacheDepth
    let slowPatches = ResizeArray<Site>()
    if depth = 0 then
        buf.Load(Reg.R0, evalSp, -8)
    buf.Mov(Reg.R1, Reg.R0)
    buf.Sub(Reg.R1, 1)
    buf.And(Reg.R1, 7)
    slowPatches.Add(buf.Branch(C.notZero Reg.R1))
    let delta = if op = SmiAdd then rhsSmi - 1 else -(rhsSmi - 1)
    buf.Mov(Reg.R1, Reg.R0)
    slowPatches.Add(buf.Branch(CAddOverflows(W32, Reg.R1, Reg.R1, Imm(int64 (delta)))))
    buf.Mov(Reg.R0, Reg.R1)
    buf.Sext32(Reg.R0, Reg.R0)
    if depth = 0 then
        buf.Store(evalSp, -8, Reg.R0)
    let jmpDone = buf.Jump()
    let slowPos = buf.Position
    buf.PatchAllTo(slowPatches, slowPos)
    if depth >= 1 then
        buf.Store(evalSp, -8, Reg.R0)
    buf.MovImm(Reg.R1, int64 ((uint64 (int64 rhsSmi))))
    buf.Store(evalSp, 0, Reg.R1)
    buf.Add(evalSp, 8)
    let savedDepth = emitter.StackCacheDepth
    emitter.StackCacheDepth <- 0
    if savedDepth >= 2 then
        buf.Store(evalSp, -24, Reg.R2)
    emitThreadedCallUnchecked emitter (slowBinaryWordForOp jit innerOp)
    buf.MovImm(Reg.R1, int64 (1UL))
    buf.Store(evalSp, 0, Reg.R1)
    buf.Add(evalSp, 8)
    emitThreadedCallUnchecked emitter (slowBinaryWordForOp jit Js.Lang.Ast.BitOr)
    if savedDepth >= 1 then
        buf.Load(Reg.R0, evalSp, -8)
    if savedDepth >= 2 then
        buf.Load(Reg.R2, evalSp, -16)
    emitter.StackCacheDepth <- savedDepth
    buf.PatchHere(jmpDone)

/// Emit stack-cache-aware inline binary Smi fast path after BOTH `a` and `b` are evaluated.
let private emitSmiBinary2Arg (jit: JitCompiler) (emitter: ThreadedEmitter) (rawOp: Js.Lang.Ast.BinOp) (op: InlineSmiOp) =
    let buf = emitter.Buffer
    let depth = emitter.StackCacheDepth
    let slowPatches = ResizeArray<Site>()
    if depth = 1 then
        buf.Load(Reg.R2, evalSp, -16)
    elif depth = 0 then
        buf.Load(Reg.R2, evalSp, -16)
        buf.Load(Reg.R0, evalSp, -8)
    buf.Mov(Reg.R1, Reg.R2)
    buf.Sub(Reg.R1, 1)
    buf.Mov(Reg.R11, Reg.R0)
    buf.Sub(Reg.R11, 1)
    buf.OrR(Reg.R1, Reg.R11)
    buf.And(Reg.R1, 7)
    slowPatches.Add(buf.Branch(C.notZero Reg.R1))
    match op with
    | SmiAdd ->
        buf.Mov(Reg.R1, Reg.R2)
        buf.Sub(Reg.R1, 1)
        slowPatches.Add(buf.Branch(CAddOverflows(W32, Reg.R1, Reg.R1, Rg Reg.R0)))
        buf.Mov(Reg.R0, Reg.R1)
        buf.Sext32(Reg.R0, Reg.R0)
    | SmiSub ->
        buf.Mov(Reg.R1, Reg.R2)
        slowPatches.Add(buf.Branch(CSubOverflows(W32, Reg.R1, Reg.R1, Rg Reg.R0)))
        buf.Or(Reg.R1, 1)
        buf.Mov(Reg.R0, Reg.R1)
        buf.Sext32(Reg.R0, Reg.R0)
    | SmiBitAnd ->
        buf.AndR(Reg.R0, Reg.R2)
        buf.Sext32(Reg.R0, Reg.R0)
    | SmiBitOr ->
        buf.OrR(Reg.R0, Reg.R2)
        buf.Sext32(Reg.R0, Reg.R0)
    | SmiBitXor ->
        buf.XorR(Reg.R0, Reg.R2)
        buf.Or(Reg.R0, 1)
        buf.Sext32(Reg.R0, Reg.R0)
    | SmiCmp cmp ->
        buf.SetCond(C.cmpR32 (cmpOfKind cmp) Reg.R2 Reg.R0, Reg.R1)
        buf.Add(Reg.R1, 4)
        buf.Mov(Reg.R0, Reg.R1)
    buf.Sub(evalSp, 8)
    let outDepth = if depth >= 1 then 1 else 0
    if outDepth = 0 then
        buf.Store(evalSp, -8, Reg.R0)
    let jmpDone = buf.Jump()
    let slowPos = buf.Position
    buf.PatchAllTo(slowPatches, slowPos)
    if depth >= 2 then
        buf.Store(evalSp, -16, Reg.R2)
        buf.Store(evalSp, -8, Reg.R0)
    elif depth = 1 then
        buf.Store(evalSp, -8, Reg.R0)
    emitter.StackCacheDepth <- 0
    emitThreadedCallUnchecked emitter (slowBinaryWordForOp jit rawOp)
    if outDepth = 1 then
        buf.Load(Reg.R0, evalSp, -8)
    emitter.StackCacheDepth <- outDepth
    buf.PatchHere(jmpDone)

let private emitJumpIfTruthyInline emitter =
    if stackCacheActive emitter && emitter.StackCacheDepth >= 1 then
        if emitter.StackCacheDepth >= 2 then
            emitter.Buffer.Store(evalSp, -16, Reg.R2)
        emitter.Buffer.Sub(evalSp, 8)
        emitter.StackCacheDepth <- 0
    else
        emitFlushStackCache emitter
        emitter.Buffer.Sub(evalSp, 8)
        emitter.Buffer.Load(Reg.R0, evalSp, 0)
    let falsePatches = emitTestRaxFalsyPatches emitter
    let truthyPatch = emitJumpInline emitter
    patchRel32Operands emitter falsePatches emitter.Buffer.Position
    [ truthyPatch ]

let rec private emitTopLevelAwaitSyncPeekInline jit emitter awaited = emitTask {
    let awaitedTemp = "$b4$awaited"
    yield emitExpr jit emitter awaited
    emitStoreTopToTempInline emitter awaitedTemp

    emitLoadTempToRegInline emitter awaitedTemp Reg.R0
    emitBuiltinCall1Rax emitter (getBuiltinAddr "promise_get_state_any")
    let resolvedPatch = emitter.Buffer.Branch(C.cmpI Eq Reg.R0 Js.Runtime.Promise.StateResolved)
    let pendingPatch = emitter.Buffer.Branch(C.cmpI Eq Reg.R0 Js.Runtime.Promise.StatePending)

    emitLoadTempToRegInline emitter awaitedTemp Reg.R0
    emitBuiltinCall1Rax emitter (getBuiltinAddr "promise_get_value_any")
    emitPushRaxInline emitter
    emitThreadedCall emitter (getSemanticThrowWord jit)
    let throwDonePatch = emitJumpInline emitter

    let resolvedPos = emitter.Buffer.Position
    emitter.Buffer.PatchTo(resolvedPatch, resolvedPos)
    emitLoadTempToRegInline emitter awaitedTemp Reg.R0
    emitBuiltinCall1Rax emitter (getBuiltinAddr "promise_get_value_any")
    emitPushRaxInline emitter
    let resolvedDonePatch = emitJumpInline emitter

    let pendingPos = emitter.Buffer.Position
    emitter.Buffer.PatchTo(pendingPatch, pendingPos)
    emitter.Buffer.MovImm(Reg.R0, int64 ((uint64 Js.Value.Tagged.jsUndefined)))
    emitReturnRaxWithEpilogue emitter

    let donePos = emitter.Buffer.Position
    emitter.Buffer.PatchTo(throwDonePatch, donePos)
    emitter.Buffer.PatchTo(resolvedDonePatch, donePos)
}

and private childLayoutForFunction (emitter: ThreadedEmitter) (fn: FuncDef) fallbackIndex =
    match emitter.Layout.ChildByFunction.TryGetValue fn with
    | true, childLayout -> childLayout
    | false, _ ->
        let childName = fn.Name |> Option.defaultValue "<anonymous>"
        failwithf
            "B4 child layout missing in %s: child=%s index=%d children=%d"
            emitter.FunctionName
            childName
            fallbackIndex
            emitter.Layout.Children.Length

and private registerDeferredFunctionBody
    (jit: JitCompiler)
    (shapeRegistry: Js.Object.Shape.ShapeRegistry option)
    (syncShapeTable: (Js.Object.Shape.ShapeRegistry -> unit) option)
    (lazyStubBatch: ResizeArray<string * int> option)
    (deferFunctionBodies: bool)
    (funcIdx: int)
    (fn: FuncDef)
    (layout: FunctionLayout) =
    let functionName = fn.Name |> Option.defaultValue (sprintf "<b4-lazy-%d>" fn.FuncId)
    pendingLazyFunctions.[funcIdx] <- {
        LazyJit = jit
        Fn = fn
        LazyLayout = layout
        LazyShapeRegistry = shapeRegistry
        LazySyncShapeTable = syncShapeTable
        LazyDeferFunctionBodies = deferFunctionBodies
    }
    match lazyStubBatch with
    | Some batch -> batch.Add((functionName, funcIdx))
    | None ->
        let batch = ResizeArray<string * int>()
        batch.Add((functionName, funcIdx))
        installLazyStubsImpl jit batch

and private writePooledCodeAndDispose (jit: JitCompiler) (emitter: ThreadedEmitter) =
    let codeLen = emitter.Buffer.Position
    let rawBuf = emitter.Buffer.Asm.Buffer.RawBuffer
    int64 (jit.WriteCodeSliceWithSitesInPlace(rawBuf, codeLen, emitter.Buffer.ExternalSitesList))

and private compileFunctionBodyIntoSlot
    (jit: JitCompiler)
    (profile: CompileProfileAccumulator option)
    (lazyProfile: LazyBodyProfile option)
    (shapeRegistry: Js.Object.Shape.ShapeRegistry option)
    (syncShapeTable: (Js.Object.Shape.ShapeRegistry -> unit) option)
    (lazyStubBatch: ResizeArray<string * int> option)
    (deferFunctionBodies: bool)
    (funcIdx: int)
    (fn: FuncDef)
    (layout: FunctionLayout)
    (activationLazy: bool) = emitTask {
    // First use discovers this frame's locals, suspension sites and child
    // functions. The installed parent chain cannot change: the summary already
    // reserved every outward capture there.
    let concrete = materializeFunction fn
    let layout =
        if obj.ReferenceEquals(concrete,fn) then layout
        else
            analyzeFunctionTree (Some concrete) layout.Locals concrete.Body
            |> buildFunctionLayouts layout.Tiering layout.GlobalLexicals layout.ParentEnvs
    let fn = concrete
    let slowConstruct = fn.Kind <> Ordinary || fn.IsArrow || fn.IsMethod || fnUsesNewTarget fn
#if RJS_COMPILER_WORKER
    Js.Runtime.FuncTable.updateMetaSlowConstruct funcIdx slowConstruct
#else
    let metaCell = nativeint (Js.Runtime.FuncTable.metaBaseAddress + int64 funcIdx * 16L)
    let curMeta = Marshal.ReadInt32(metaCell)
    let updatedMeta = if slowConstruct then curMeta ||| metaSlowConstruct else curMeta &&& ~~~metaSlowConstruct
    if updatedMeta <> curMeta then
        Marshal.WriteInt32(metaCell, updatedMeta)
#endif
    let profileEnabled = profile.IsSome
    let valueStackSlots, _ = measureTicks profileEnabled (fun () -> stmtListValueStackSlots fn.Body)
    // A generator is suspendable: one code blob, a normal entry and a resume entry
    // (its own FuncTable slot), a frame that can be saved into an activation.
    let suspend =
        if fn.Kind <> Ordinary then
            Some { ResumeFuncIdx = Js.Runtime.FuncTable.allocSlot(); Sites = ResizeArray(); HandlerStack = []; Kind = fn.Kind }
        else
            None
    // The start site and the generator-function wiring use a few eval slots themselves.
    // A binding error temporarily roots the newly-created exception above the
    // current value stack, including when it interrupts a full expression.
    let valueStackSlots = (if suspend.IsSome then max 8 valueStackSlots else valueStackSlots) + 1
    // I6: a resumed frame has no caller-pushed arguments, so a suspendable function
    // never reads the rest parameter from the frame; it is always materialised.
    // A nested function can read or mutate the rest array. In that case the
    // parent must read the same array, not slots from the frame-copy fast path.
    let restFrameReadNames =
        if suspend.IsSome then Set.empty
        else
            let names = computeRestFrameReadNames fn
            if not names.IsEmpty && childFunctionReferencesAny names fn.Body then Set.empty else names
    let plainArgumentsNames =
        if suspend.IsSome then Set.empty
        else
            let names = computePlainArgumentsNames fn restFrameReadNames
            if not names.IsEmpty && childFunctionReferencesAny names fn.Body then Set.empty else names
    let emitter = {
        Jit = jit
        Buffer = B4Asm()
        Locals = System.Collections.Generic.Dictionary<string, int32>()
        Layout = layout
        FunctionName = Js.Compile.JsIR.canonicalFunctionName fn
        FunctionIndex = Some funcIdx
        GlobalLexicals = Set.empty
        Parameters = fn.Parameters
        SnapshotLocals = declarationOrderedLocalNames layout fn.SelfBinding fn.Parameters fn.RestParameter fn.Body
        RestFrameReadNames = restFrameReadNames
        PlainArgumentsNames = plainArgumentsNames
        Suspend = suspend
        ShapeRegistry = shapeRegistry
        SyncShapeTable = syncShapeTable
        DeferFunctionBodies = deferFunctionBodies
        LazyStubBatch = lazyStubBatch
        StackBytes = 0
        StackSizePatches = ResizeArray()
        LocalRootTablePatches = ResizeArray()
        LocalRootCountPatches = ResizeArray()
        LocalRootInitCountPatches = ResizeArray()
        LocalRootDisps = HashSet()
        RestFrameReads = System.Collections.Generic.SortedDictionary<int, int32>()
        RestFrameCopyJump = None
        ValueStackSlots = valueStackSlots
        ReturnPatches = ResizeArray()
        Labels = System.Collections.Generic.Dictionary<string, LabelTarget>(StringComparer.Ordinal)
        WordCount = 0
        UnsupportedCount = 0
        NextLocalDisp = initialInternalLocalBytes ()
        ActiveExceptionHandlers = 0
        NextChildIndex = 0
        Profile = profile
        PendingLabel = None
        LoopStack = []
        BreakStack = []
        FinallyStack = []
        StackCacheEnabled = baselineV4StackCacheEnabled()
        StackCacheDepth = 0
        Positions = ResizeArray()
    }
    match lazyProfile with Some p -> p.Prepared <- Stopwatch.GetTimestamp() | None -> ()
    let mutable bodyStartAddr = 0L
    let bodyStartPos =
        match layout.Tiering with
        | Some tier when tier.CallThreshold > 0 && suspend.IsNone && fn.Kind = Ordinary ->
            let maxNodes = hotTierMaxNodes ()
            if not tier.Trace && tier.CallThreshold > 20 then
                // Zero-allocation bounded pre-filter: skips ~95% of real-site functions
                // (trivial or call-dominated loop-free bodies) before allocating a
                // PendingTierSite, tier-site cell, or inline entry probe.
                if Js.Compile.JsIRToHL.isTierCallWorthProbing maxNodes tier.CallThreshold fn then
                    let bindings = layout.Bindings
                    let globalLexicals = layout.GlobalLexicals
                    let needsEnv = layout.NeedsEnv
                    let envSlots = layout.EnvSlots
                    let constLocals = layout.ConstLocals
                    let parentEnvsList = layout.ParentEnvs
                    let mutable preparedOpt : (Set<string> * Map<string, int * bool> * Map<string, int * int * bool>) option = None
                    let preCheck () =
                        match envsForParts needsEnv envSlots constLocals parentEnvsList bindings with
                        | Error why -> Error why
                        | Ok (localEnvs, parentEnvs) ->
                            let allowedGlobals = allowedGlobalsForParts bindings globalLexicals
                            match Js.Compile.JsIRToHL.checkTierFunctionPreEligibilityForThresholdWithEnvs maxNodes tier.CallThreshold allowedGlobals localEnvs parentEnvs fn with
                            | Error why -> Error why
                            | Ok () ->
                                preparedOpt <- Some (allowedGlobals, localEnvs, parentEnvs)
                                Ok allowedGlobals
                    let prepare heapBase witness checkGen =
                        let allowedGlobals, localEnvs, parentEnvs =
                            match preparedOpt with
                            | Some v -> v
                            | None ->
                                match envsForParts needsEnv envSlots constLocals parentEnvsList bindings with
                                | Ok (le, pe) -> allowedGlobalsForParts bindings globalLexicals, le, pe
                                | Error _ -> Set.empty, Map.empty, Map.empty
                        tier.PrepareFunction heapBase fn allowedGlobals localEnvs parentEnvs witness checkGen
                    let site =
                        registerTierSite tier.CallThreshold fn.FuncId funcIdx None (fun () -> if bodyStartAddr <> 0L then Js.Runtime.FuncTable.patch funcIdx bodyStartAddr) false preCheck prepare (Js.Runtime.FuncTable.patch funcIdx)
                    emitInlineTierEntryProbe emitter.Buffer site
                    emitter.Buffer.Position
                else 0
            else
                let allowedGlobals = allowedGlobalsForLayout layout
                match envsForLayout layout with
                | Ok (localEnvs, parentEnvs) when Js.Compile.JsIRToHL.isTierFunctionPreEligibleForThresholdWithEnvs maxNodes tier.CallThreshold allowedGlobals localEnvs parentEnvs fn ->
                    let site =
                        registerTierSite tier.CallThreshold fn.FuncId funcIdx None (fun () -> if bodyStartAddr <> 0L then Js.Runtime.FuncTable.patch funcIdx bodyStartAddr) tier.Trace (fun () -> Ok allowedGlobals)
                            (fun heapBase witness checkGen -> tier.PrepareFunction heapBase fn allowedGlobals localEnvs parentEnvs witness checkGen)
                            (Js.Runtime.FuncTable.patch funcIdx)
                    emitInlineTierEntryProbe emitter.Buffer site
                    emitter.Buffer.Position
                | Ok (localEnvs, parentEnvs) ->
                    if tier.Trace then
                        match Js.Compile.JsIRToHL.checkTierFunctionPreEligibilityForThresholdWithEnvs maxNodes tier.CallThreshold allowedGlobals localEnvs parentEnvs fn with
                        | Error why -> eprintfn "[tier-skip] call FuncId=%d ftIdx=%d: %s" fn.FuncId funcIdx why
                        | Ok () -> ()
                    0
                | Error why ->
                    if tier.Trace then
                        eprintfn "[tier-skip] call FuncId=%d ftIdx=%d: %s" fn.FuncId funcIdx why
                    0
        | _ -> 0
    emitFramePrologue emitter funcIdx
    emitStackLimitCheck emitter

    if not fn.IsStrict then
        emitter.Buffer.Load(Reg.R0, Reg.FP, 16)
        let jeUndefinedThisPatch = emitter.Buffer.Branch(C.cmpI Eq Reg.R0 (int32 Js.Value.Tagged.jsUndefined))
        let jeNullThisPatch = emitter.Buffer.Branch(C.cmpI Eq Reg.R0 (int32 Js.Value.Tagged.jsNull))
        let keepThisPatch = emitJumpInline emitter
        let substituteThisPos = emitter.Buffer.Position
        emitter.Buffer.PatchTo(jeUndefinedThisPatch, substituteThisPos)
        emitter.Buffer.PatchTo(jeNullThisPatch, substituteThisPos)
        emitter.Buffer.Load32(Reg.R0, heapBase, globalThisDisp)
        emitter.Buffer.Store(Reg.FP, 16, Reg.R0)
        emitter.Buffer.PatchHere(keepThisPatch)

    if suspend.IsSome then
        // Nothing has allocated yet: the caller-pushed callee is current.
        emitter.Buffer.Load32(Reg.R0, Reg.FP, 32)
        emitStoreRaxToTempInline emitter coroCalleeTemp

    emitter.Buffer.Load(Reg.R0, Reg.FP, 32)
    emitter.Buffer.AddR(Reg.R0, heapBase)
    emitter.Buffer.Load32(Reg.R0, Reg.R0, 16)
    emitter.Buffer.Store(Reg.FP, envFrameDisp, Reg.R0)
    emitAllocateEnvInline emitter
    emitInitializeStackLocalsInline emitter

    fn.SelfBinding
    |> Option.iter (fun name ->
        emitter.Buffer.Load(Reg.R0, Reg.FP, 32)
        emitStoreRaxToBinding emitter name)
    fn.CalleeBinding
    |> Option.iter (fun name ->
        emitter.Buffer.Load(Reg.R0, Reg.FP, 32)
        emitStoreRaxToBinding emitter name)

    fn.Parameters
    |> List.iteri (fun i name ->
        emitter.Buffer.Load(Reg.R0, Reg.FP, 24)
        let hasArg = emitter.Buffer.Branch(C.cmpI Ge Reg.R0 (i + 2))
        emitter.Buffer.MovImm(Reg.R0, int64 ((uint64 Js.Value.Tagged.jsUndefined)))
        let endPatch = emitJumpInline emitter
        emitter.Buffer.PatchHere(hasArg)
        emitter.Buffer.Load(Reg.R0, Reg.FP, (40 + i * 8))
        emitter.Buffer.PatchHere(endPatch)
        emitStoreRaxToBinding emitter name)

    // OrdinaryCallBindThis, the rest of it: a sloppy-mode function boxes a primitive
    // receiver (js_sloppy_this; undefined and null became the global object above). An
    // object (heap tag 2, 3, 4 or 6) is kept inline; the frame is complete here, so the
    // builtin may allocate.
    if not fn.IsStrict && not fn.IsArrow then
        emitFlushStackCache emitter
        markThisRooted emitter
        let buf = emitter.Buffer
        buf.Load(Reg.R0, Reg.FP, 16)
        buf.Mov(Reg.R1, Reg.R0)
        buf.And(Reg.R1, 7)
        let primitivePatch = buf.Branch(C.cmpI Ne Reg.R1 0)
        buf.Mov(Reg.R1, Reg.R0)
        buf.AddR(Reg.R1, heapBase)
        buf.Load32(Reg.R1, Reg.R1, 0)
        buf.And(Reg.R1, 0xFF)
        let keepPatches = ResizeArray<Site>()
        for objectTag in [ 2; 3; 4; 6 ] do
            keepPatches.Add(buf.Branch(C.cmpI Eq Reg.R1 objectTag))
        buf.PatchHere(primitivePatch)
        emitPushThisInline emitter
        emitUnaryBuiltinInline emitter "js_sloppy_this"
        emitFlushStackCache emitter
        buf.Sub(evalSp, 8)
        buf.Load(Reg.R0, evalSp, 0)
        buf.Store(Reg.FP, 16, Reg.R0)
        buf.PatchAllHere(keepPatches)

    match fn.RestParameter with
    | Some name when restFrameReadNames.IsEmpty ->
        emitInitializeRestParameterInline emitter fn.Parameters.Length name
    | Some _ -> emitRestFrameCopyJump emitter
    | None -> ()

    let hoistedDecls =
        if emitter.Layout.Children.Length = 0 then [] else hoistedFunctionDecls fn.Body
    if not (List.isEmpty hoistedDecls) then
        let escapingFunctionRefs =
            if emitter.DeferFunctionBodies then Set.empty
            else collectEscapingFunctionRefs fn.Body
        for name, hoistedFn, childIndex in hoistedDecls do
            yield emitFunctionObjectWithLayout
                jit
                emitter
                hoistedFn
                (childLayoutForFunction emitter hoistedFn childIndex)
                (emitter.DeferFunctionBodies || Set.contains name escapingFunctionRefs)
            emitStoreLocalAndDropInline jit emitter name

    // Suspendable: the normal entry ends at site 0. From here on the code runs only
    // in frames entered through the resume entry.
    // A generator binds its parameters (defaults, destructuring: the first
    // PrologueLength statements) in the normal entry, i.e. when it is called.
    let prologue, body =
        if suspend.IsSome && fn.PrologueLength > 0 then List.splitAt fn.PrologueLength fn.Body
        else [], fn.Body
    for stmt in prologue do
        yield emitStmt jit emitter stmt
    suspend |> Option.iter (fun state -> emitSuspendStartSite jit emitter state)

    for stmt in body do
        yield emitStmt jit emitter stmt
    emitPushUndefinedInline emitter
    emitFlushStackCache emitter
    let epiloguePos = emitter.Buffer.Position
    for patch in emitter.ReturnPatches do
        emitter.Buffer.PatchTo(patch, epiloguePos)
    emitResultInline emitter
    emitRestoreCurrentBaselineFtIdxInline emitter
    emitter.Buffer.Store(heapBase, allocPtrDisp, allocPtr)
    emitReleaseStackFrame emitter
    emitFrameReturn emitter
    let resumeEntryPos =
        suspend |> Option.map (fun state -> emitSuspendTail jit emitter state funcIdx)
    emitRestFrameCopyStub emitter
    patchStackFrameSize emitter
    let codeLen = emitter.Buffer.Position
    match lazyProfile with Some p -> p.Emitted <- Stopwatch.GetTimestamp(); p.CodeBytes <- codeLen | None -> ()
    let addr, writeTicks =
        measureTicks profileEnabled (fun () -> writePooledCodeAndDispose jit emitter)
    match recordCodeBlockForPerfMap with
    | Some sink -> sink addr codeLen (Map.ofList [ perfMapFunctionLabel funcIdx emitter.FunctionName, 0 ])
    | None -> ()
    Js.Runtime.FuncTable.registerCodePositions
        addr codeLen (Js.Compile.JsIR.jsVisibleName fn |> Option.defaultValue "") emitter.Positions
    profile
    |> Option.iter (fun p ->
        p.NestedFunctionCount <- p.NestedFunctionCount + 1
        p.NestedFunctionBytes <- p.NestedFunctionBytes + codeLen
        p.NestedFunctionWriteTicks <- p.NestedFunctionWriteTicks + writeTicks)
    match suspend, resumeEntryPos with
    | Some state, Some pos -> Js.Runtime.FuncTable.patch state.ResumeFuncIdx (addr + int64 pos)
    | _ -> ()
    bodyStartAddr <- addr + int64 bodyStartPos
    if activationLazy && baselineV4ActivationStubsEnabled() then
        let stubAddr = compileActivationStub jit funcIdx addr
        Js.Runtime.FuncTable.patch funcIdx stubAddr
    else
        Js.Runtime.FuncTable.patch funcIdx addr
}

and private emitFunctionObjectWithLayout (jit: JitCompiler) (emitter: ThreadedEmitter) (fn: FuncDef) (childLayout: FunctionLayout) (activationLazy: bool) = emitTask {
    let funcIdx = Js.Runtime.FuncTable.allocSlot()
    // length, own-property bits and source span: the same record the HL tier writes.
    let meta = Js.Compile.JsIR.functionMeta fn
    if fn.Kind <> Ordinary || fn.IsArrow || fn.IsMethod || bodyHasDeferredStatements fn.Body || fnUsesNewTarget fn then
        meta.[0] <- meta.[0] ||| int64 metaSlowConstruct
    Js.Compile.JsIR.setFunctionMeta funcIdx meta
    if emitter.DeferFunctionBodies && activationLazy then
        registerDeferredFunctionBody jit emitter.ShapeRegistry emitter.SyncShapeTable emitter.LazyStubBatch emitter.DeferFunctionBodies funcIdx fn childLayout
    else
        yield compileFunctionBodyIntoSlot jit emitter.Profile None emitter.ShapeRegistry emitter.SyncShapeTable emitter.LazyStubBatch emitter.DeferFunctionBodies funcIdx fn childLayout activationLazy
    // `fn.name`: the source name, or the NamedEvaluation name the front-end inferred
    // from the binding context. Both ride on the FuncDef node — the label the
    // function is compiled under (canonicalFunctionName) is a separate question and
    // stays separate.
    let nameBits =
        Js.Compile.JsIR.jsVisibleName fn
        |> Option.map getInternedStringBits
        |> Option.defaultValue (int64 Js.Value.Tagged.jsUndefined)
    emitPushFunctionObjectInline emitter funcIdx nameBits
    if fn.Kind = Generator || fn.Kind = AsyncGenerator || fn.Kind = Async then
        // coroInitFunction / asyncGeneratorInitFunction / asyncFunctionInitFunction
        // sets the function's [[Prototype]] (and for generators, `prototype`).
        emitStoreTopToTempInline emitter coroFunctionTemp
        if fn.Kind = AsyncGenerator then
            emitPushRealmIntrinsicInline emitter Js.QuoteLang.JsHeap.IteratorIntrinsic.asyncGeneratorInitFunction
        elif fn.Kind = Async then
            emitPushRealmIntrinsicInline emitter Js.QuoteLang.JsHeap.IteratorIntrinsic.asyncFunctionInitFunction
        else
            emitPushRuntimeContextSlotInline emitter CoroLayout.ContextSlot.coroInitFunction
        emitPushUndefinedInline emitter
        emitPushTempInline emitter coroFunctionTemp
        emitCallFromStackInline emitter 1
}

and private emitFunctionExpressionObject (jit: JitCompiler) (emitter: ThreadedEmitter) (fn: FuncDef) (activationLazy: bool) = emitTask {
    let childLayout = childLayoutForFunction emitter fn emitter.NextChildIndex
    emitter.NextChildIndex <- emitter.NextChildIndex + 1
    yield emitFunctionObjectWithLayout jit emitter fn childLayout activationLazy
}

/// Return the value on top of the eval stack. Inside a try..finally the return is
/// a recorded completion (the value moves to a rooted temp, so it survives whatever
/// the finally body allocates or calls) and the finally dispatch calls this again
/// one level out; with no enclosing finally it is the function's real return.
and private emitReturnTopValue (jit: JitCompiler) (emitter: ThreadedEmitter) =
    match emitter.FinallyStack with
    | scope :: _ ->
        emitStoreTopToTempInline emitter scope.ValueTemp
        scope.HasReturn <- true
        emitEnterFinallyInline emitter scope finallyKindReturn
    | [] ->
        emitPopActiveExceptionHandlersInline emitter
        emitter.ReturnPatches.Add(emitJumpInline emitter)

/// Site 0 of a suspendable function, at the end of the normal entry: parameters are
/// bound and declarations hoisted, the body has not run. Create the activation, save
/// the frame, and return what the runtime makes of it (the generator object). The
/// body that follows is only ever entered through the resume entry.
and private emitSuspendStartSite (jit: JitCompiler) (emitter: ThreadedEmitter) (suspend: SuspendState) =
    let site = { Handlers = List.rev suspend.HandlerStack; ResumePos = -1 }
    suspend.Sites.Add site
    emitPushRuntimeContextSlotInline emitter CoroLayout.ContextSlot.coroCreate
    emitPushUndefinedInline emitter
    emitPushThisInline emitter
    emitPushTempInline emitter coroCalleeTemp
    emitPushFunctionObjectInline emitter suspend.ResumeFuncIdx (int64 Js.Value.Tagged.jsUndefined)
    emitCallFromStackInline emitter 3
    emitStoreTopToTempInline emitter coroActTemp
    emitFlushStackCache emitter
    emitLoadTempToRegInline emitter coroActTemp Reg.R7
    emitter.Buffer.MovImm(Reg.R6, int64 ((uint64 (Js.Value.Tagged.mkSmi 0))))
    emitter.Buffer.MovImm(Reg.R2, int64 ((uint64 Js.Value.Tagged.jsUndefined)))
    emitBuiltinCall3RdiRsiRdx emitter (getBuiltinAddr "coro_save_frame")
    match suspend.Kind with
    | Async -> emitPushRuntimeContextSlotInline emitter CoroLayout.ContextSlot.asyncStart
    | AsyncGenerator -> emitPushRealmIntrinsicInline emitter Js.QuoteLang.JsHeap.IteratorIntrinsic.asyncGeneratorStart
    | _ -> emitPushRuntimeContextSlotInline emitter CoroLayout.ContextSlot.coroStart
    emitPushUndefinedInline emitter
    emitPushTempInline emitter coroActTemp
    emitCallFromStackInline emitter 1
    emitForceMinorGcForStress jit emitter
    // No handler is live in the normal-entry frame.
    emitter.ReturnPatches.Add(emitJumpInline emitter)
    site.ResumePos <- emitter.Buffer.Position
    emitter.StackCacheDepth <- 0
    // The value sent by the first resume is dropped; throw/return on a start-suspended
    // activation never reach the body (the driver completes it without resuming).
    emitForceMinorGcForStress jit emitter

/// Suspend with the operand on top of the eval stack: save the frame (eval stack
/// below the operand, env, rooted locals), leave the frame returning the operand.
/// What follows the call is the resume point: the stub restored the frame, the eval
/// stack is what it was under the operand, the handler records are back. `isDelegate`
/// marks the suspension as one of a `yield*`, whose operand the driver hands to the
/// caller as it is.
and private emitSuspendSave (jit: JitCompiler) (emitter: ThreadedEmitter) (suspend: SuspendState) (kind: int64) =
    let siteIndex = suspend.Sites.Count
    let site = { Handlers = List.rev suspend.HandlerStack; ResumePos = -1 }
    suspend.Sites.Add site
    emitFlushStackCache emitter
    emitSuspendInvariantCheck emitter
    emitter.Buffer.Sub(evalSp, 8)
    emitter.Buffer.Load(Reg.R2, evalSp, 0)
    emitLoadTempToRegInline emitter coroActTemp Reg.R7
    emitter.Buffer.MovImm(Reg.R6, int64 ((uint64 (Js.Value.Tagged.mkSmi siteIndex))))
    emitBuiltinCall3RdiRsiRdx emitter (getBuiltinAddr "coro_save_frame")
    emitPushRaxMemoryInline emitter
    if kind <> CoroLayout.kindYield then
        // coro_save_frame recorded an ordinary yield; a smi store needs no barrier.
        emitLoadTempToRegInline emitter coroActTemp Reg.R1
        emitter.Buffer.AddR(Reg.R1, heapBase)
        emitter.Buffer.MovImm(Reg.R2, int64 ((uint64 (uint32 (Js.Value.Tagged.mkSmi (int kind))))))
        emitter.Buffer.Store32(Reg.R1, (coroSlotDisp CoroLayout.suspendKind), Reg.R2)  // gc-store: smi
    emitForceMinorGcForStress jit emitter
    emitPopActiveExceptionHandlersInline emitter
    emitter.ReturnPatches.Add(emitJumpInline emitter)

    site.ResumePos <- emitter.Buffer.Position
    emitter.StackCacheDepth <- 0
    emitForceMinorGcForStress jit emitter

/// Return from the suspendable function with the value on top of the eval stack,
/// from inside an expression: whatever else the expression had on the eval stack is
/// abandoned first. The same completion a `return` statement at this position
/// produces, so enclosing finally blocks (and for-of closes) run.
and private emitReturnTopValueAbandoningEvalStack (jit: JitCompiler) (emitter: ThreadedEmitter) =
    emitFlushStackCache emitter
    emitter.Buffer.Load(Reg.R0, evalSp, -8)
    emitter.Buffer.Load(evalSp, Reg.FP, valueStackBaseDisp)
    emitPushRaxMemoryInline emitter
    emitReturnTopValue jit emitter
    emitter.StackCacheDepth <- 0

/// A yield: the operand is on top of the eval stack. Suspend with it and - at the
/// resume point - deliver the resume request as the value of the yield expression.
/// An `await` in an async function on activations is the same site with kind
/// `kindAwait`: the driver subscribes the activation to the operand and a reaction
/// job delivers Next (the settled value) or Throw (the rejection reason) here.
and private emitSuspendYield (jit: JitCompiler) (emitter: ThreadedEmitter) (kind: int64) (suspend: SuspendState) =
    emitSuspendSave jit emitter suspend kind
    emitLoadTempToRegInline emitter coroActTemp Reg.R0
    emitter.Buffer.AddR(Reg.R0, heapBase)
    emitter.Buffer.Load32(Reg.R1, Reg.R0, (coroSlotDisp CoroLayout.resumeMode))
    emitter.Buffer.Load32(Reg.R0, Reg.R0, (coroSlotDisp CoroLayout.resumeValue))
    emitPushRaxMemoryInline emitter
    // Next: the sent value is the value of the yield expression.
    let nextPatch = emitter.Buffer.Branch(C.cmpI Eq Reg.R1 (int32 (Js.Value.Tagged.mkSmi (int CoroLayout.modeNext))))
    let returnPatch = emitter.Buffer.Branch(C.cmpI Ne Reg.R1 (int32 (Js.Value.Tagged.mkSmi (int CoroLayout.modeThrow))))
    // Throw: raise it here, so the re-pushed handlers run the generator's own
    // catch/finally. The frame was entered through the driver's protected call,
    // whose handler record is below all of these, so this does not return.
    emitThreadedCall emitter (getSemanticThrowWord jit)
    emitter.Buffer.Trap()
    // Return: the same completion a `return` statement at this position produces.
    emitter.Buffer.PatchHere(returnPatch)
    emitReturnTopValueAbandoningEvalStack jit emitter
    emitter.Buffer.PatchHere(nextPatch)

/// `yield* operand` (docs/SUSPENSION-DESIGN.md, stage S3); the operand is on top of
/// the eval stack. `delegateBegin` turns it into a delegate record (a rooted frame
/// temp, so it is in every saved frame). Then, until the inner iterator is done:
/// `delegateStep` forwards the pending resume request (next / throw / return and its
/// value, read from the activation) to the inner iterator and reports in the record
/// what to do with the result -
///   yield:  suspend with the inner result object; the resume request is not
///           delivered here but forwarded by the next step (raw delivery);
///   done:   the result's value is the value of the `yield*` expression;
///   return: a `return` request finished the inner iterator: return that value
///           from here, through the enclosing finally blocks.
/// What forwarding means for each request is entirely the runtime's business.
and private emitYieldDelegate (jit: JitCompiler) (emitter: ThreadedEmitter) (suspend: SuspendState) =
    let isAsync = suspend.Kind = AsyncGenerator
    let recordTemp = sprintf "$b4$delegate%d" emitter.Buffer.Position
    let argTemp = sprintf "$b4$delegateArg%d" emitter.Buffer.Position
    emitStoreTopToTempInline emitter argTemp
    if isAsync then emitPushRealmIntrinsicInline emitter Js.QuoteLang.JsHeap.IteratorIntrinsic.asyncDelegateBegin
    else emitPushRuntimeContextSlotInline emitter CoroLayout.ContextSlot.delegateBegin
    emitPushUndefinedInline emitter
    emitPushTempInline emitter argTemp
    emitCallFromStackInline emitter 1
    emitStoreTopToTempInline emitter recordTemp
    emitFlushStackCache emitter
    let loopPos = emitter.Buffer.Position
    if isAsync then emitPushRealmIntrinsicInline emitter Js.QuoteLang.JsHeap.IteratorIntrinsic.asyncDelegateStep
    else emitPushRuntimeContextSlotInline emitter CoroLayout.ContextSlot.delegateStep
    emitPushUndefinedInline emitter
    emitPushTempInline emitter recordTemp
    emitPushTempInline emitter coroActTemp
    emitCallFromStackInline emitter 2
    if isAsync then
        emitSuspendYield jit emitter CoroLayout.kindAwait suspend
        emitStoreTopToTempInline emitter argTemp
        emitPushRealmIntrinsicInline emitter Js.QuoteLang.JsHeap.IteratorIntrinsic.asyncDelegateFinish
        emitPushUndefinedInline emitter
        emitPushTempInline emitter recordTemp
        emitPushTempInline emitter argTemp
        emitCallFromStackInline emitter 2
    emitFlushStackCache emitter
    let emitLoadStatusToRcx () =
        emitLoadTempToRegInline emitter recordTemp Reg.R1
        emitter.Buffer.AddR(Reg.R1, heapBase)
        emitter.Buffer.Load32(Reg.R1, Reg.R1, (coroSlotDisp CoroLayout.Delegate.status))
    emitLoadStatusToRcx ()
    let finishedPatch = emitter.Buffer.Branch(C.cmpI Ne Reg.R1 (int32 (Js.Value.Tagged.mkSmi (int CoroLayout.Delegate.statusYield))))
    emitSuspendSave jit emitter suspend CoroLayout.kindYieldDelegate
    let backPatch = emitJumpInline emitter
    emitter.Buffer.PatchTo(backPatch, loopPos)
    emitter.Buffer.PatchHere(finishedPatch)
    emitter.StackCacheDepth <- 0
    let donePatch = emitter.Buffer.Branch(C.cmpI Ne Reg.R1 (int32 (Js.Value.Tagged.mkSmi (int CoroLayout.Delegate.statusReturn))))
    emitReturnTopValueAbandoningEvalStack jit emitter
    emitter.Buffer.PatchHere(donePatch)

and private emitTypeofOperandValue (jit: JitCompiler) (emitter: ThreadedEmitter) (inner: Expr) = emitTask {
    match inner with
    | EVar name ->
        match bindingRef emitter name with
        | Global ->
            let icSlotAddr = getOrAllocGlobalICSlot name
            emitFlushStackCache emitter
            emitter.Buffer.MovImm32(Reg.R0, (uint32 (getNameSymbol name)))
            emitter.Buffer.MovImm(Reg.R9, int64 (uint64 icSlotAddr))
            emitThreadedCallNoLiveCache emitter (getGlobalBindingTypeofReadICWord jit)
        | _ ->
            yield emitExpr jit emitter inner
    | _ ->
        yield emitExpr jit emitter inner
}

and private tryEmitLocalStepExpr (jit: JitCompiler) (emitter: ThreadedEmitter) (expr: Expr) : EmitTask option =
    let emitDelta (name: string) (immDelta: int32) =
        let disp = localRootDisp emitter name
        Some (emitTask {
            emitFlushStackCache emitter
            let buf = emitter.Buffer
            buf.Load32(Reg.R0, Reg.FP, disp)
            buf.Mov(Reg.R1, Reg.R0)
            buf.Sub(Reg.R1, 1)
            buf.And(Reg.R1, 7)
            let jneSlow = buf.Branch(C.notZero Reg.R1)
            let joSlow = buf.Branch(CAddOverflows(W32, Reg.R0, Reg.R0, Imm(int64 (immDelta))))
            buf.Sext32(Reg.R0, Reg.R0)
            buf.Store(Reg.FP, disp, Reg.R0)
            let jmpDone = buf.Jump()
            let slowPos = buf.Position
            buf.PatchTo(jneSlow, slowPos)
            buf.PatchTo(joSlow, slowPos)
            yield emitExpr jit emitter expr
            emitDropInline emitter
            emitFlushStackCache emitter
            buf.PatchHere(jmpDone)
        })
    match expr with
    | EAssign(EVar name, EUnary((Js.Lang.Ast.PreInc | Js.Lang.Ast.PreDec) as op, EVar name2))
        when name = name2 && bindingRef emitter name = StackLocal ->
        emitDelta name (if op = Js.Lang.Ast.PreInc then 8 else -8)
    | ESequence [ EAssign(EVar old1, EUnary(Js.Lang.Ast.ToNumeric, EVar name))
                  EAssign(EVar name2, EUnary((Js.Lang.Ast.PreInc | Js.Lang.Ast.PreDec) as op, EVar old2))
                  EVar old3 ]
        when name = name2 && old1 = old2 && old2 = old3 && bindingRef emitter name = StackLocal ->
        emitDelta name (if op = Js.Lang.Ast.PreInc then 8 else -8)
    | EAssign(EVar name, EBinary((Js.Lang.Ast.Add | Js.Lang.Ast.Sub) as op, EVar name2, rhs))
        when name = name2 && bindingRef emitter name = StackLocal ->
        match trySmiLiteralBits rhs with
        | Some rhsSmi when (op = Js.Lang.Ast.Add || rhsSmi <> Int32.MinValue + 1) ->
            let delta = if op = Js.Lang.Ast.Add then rhsSmi - 1 else -(rhsSmi - 1)
            emitDelta name delta
        | _ -> None
    | EAssign(EVar name, EBinary(Js.Lang.Ast.BitOr, EBinary((Js.Lang.Ast.Add | Js.Lang.Ast.Sub) as op, EVar name2, rhs), rhsZero))
        when name = name2 && bindingRef emitter name = StackLocal && trySmiLiteralBits rhsZero = Some 1 ->
        match trySmiLiteralBits rhs with
        | Some rhsSmi when (op = Js.Lang.Ast.Add || rhsSmi <> Int32.MinValue + 1) ->
            let delta = if op = Js.Lang.Ast.Add then rhsSmi - 1 else -(rhsSmi - 1)
            emitDelta name delta
        | _ -> None
    | EAssign(EVar name, EBinary(Js.Lang.Ast.Add, EVar name2, EVar rhsName))
        when name = name2 && name <> rhsName && bindingRef emitter name = StackLocal && bindingRef emitter rhsName = StackLocal ->
        let lhsDisp = localRootDisp emitter name
        let rhsDisp = localRootDisp emitter rhsName
        Some (emitTask {
            emitFlushStackCache emitter
            let buf = emitter.Buffer
            buf.Load32(Reg.R0, Reg.FP, lhsDisp)
            buf.Load32(Reg.R2, Reg.FP, rhsDisp)
            buf.Mov(Reg.R1, Reg.R0)
            buf.Sub(Reg.R1, 1)
            buf.Mov(Reg.R11, Reg.R2)
            buf.Sub(Reg.R11, 1)
            buf.OrR(Reg.R1, Reg.R11)
            buf.And(Reg.R1, 7)
            let jneSlow = buf.Branch(C.notZero Reg.R1)
            buf.Sub(Reg.R0, 1)
            let joSlow = buf.Branch(CAddOverflows(W32, Reg.R0, Reg.R0, Rg Reg.R2))
            buf.Sext32(Reg.R0, Reg.R0)
            buf.Store(Reg.FP, lhsDisp, Reg.R0)
            let jmpDone = buf.Jump()
            let slowPos = buf.Position
            buf.PatchTo(jneSlow, slowPos)
            buf.PatchTo(joSlow, slowPos)
            yield emitExpr jit emitter expr
            emitDropInline emitter
            emitFlushStackCache emitter
            buf.PatchHere(jmpDone)
        })
    | _ -> None

and private emitBranchOnCond
    (jit: JitCompiler)
    (emitter: ThreadedEmitter)
    (branchOnFalse: bool)
    (cond: Expr)
    (patchesOut: ResizeArray<Site>) =
    emitTask {
        let buf = emitter.Buffer
        match cond with
        | EUnary(Js.Lang.Ast.Not, inner) ->
            yield emitBranchOnCond jit emitter (not branchOnFalse) inner patchesOut
        | EBinary(Js.Lang.Ast.And, a, b) when branchOnFalse ->
            yield emitBranchOnCond jit emitter true a patchesOut
            yield emitBranchOnCond jit emitter true b patchesOut
        | EBinary(Js.Lang.Ast.Or, a, b) when not branchOnFalse ->
            yield emitBranchOnCond jit emitter false a patchesOut
            yield emitBranchOnCond jit emitter false b patchesOut
        | TypeofLiteralCompare(inner, expectedCode, invertBool) ->
            yield emitTypeofOperandValue jit emitter inner
            emitTypeofCompareInline emitter expectedCode invertBool
            if stackCacheActive emitter && emitter.StackCacheDepth >= 1 then
                if emitter.StackCacheDepth >= 2 then
                    buf.Store(evalSp, -16, Reg.R2)
                buf.Sub(evalSp, 8)
                emitter.StackCacheDepth <- 0
            else
                emitFlushStackCache emitter
                buf.Sub(evalSp, 8)
                buf.Load(Reg.R0, evalSp, 0)
            patchesOut.Add(buf.Branch(C.cmpI Eq Reg.R0 (if branchOnFalse then int32 Js.Value.Tagged.jsFalse else int32 Js.Value.Tagged.jsTrue)))
        | StrictImmediateCompare(inner, bits, invertBool) ->
            yield emitExpr jit emitter inner
            if stackCacheActive emitter && emitter.StackCacheDepth >= 1 then
                if emitter.StackCacheDepth >= 2 then
                    buf.Store(evalSp, -16, Reg.R2)
                buf.Sub(evalSp, 8)
                emitter.StackCacheDepth <- 0
            else
                emitFlushStackCache emitter
                buf.Sub(evalSp, 8)
                buf.Load(Reg.R0, evalSp, 0)
            buf.Mov32(Reg.R0, Reg.R0)
            // Target branch if expression is false (= !(expr == bits ^ invertBool))
            let jumpIfEqual = branchOnFalse = invertBool
            patchesOut.Add(buf.Branch(C.cmpI (if jumpIfEqual then Eq else Ne) Reg.R0 (int32 bits)))
        | EBinary(rawOp, a, b) ->
            match tryInlineSmiOp rawOp, trySmiLiteralBits b with
            | Some(SmiCmp cmp), Some rhsSmi ->
                yield emitExpr jit emitter a
                let depth = emitter.StackCacheDepth
                if depth >= 2 then
                    buf.Store(evalSp, -16, Reg.R2)
                if depth = 0 then
                    buf.Load(Reg.R0, evalSp, -8)
                buf.Mov(Reg.R1, Reg.R0)
                buf.Sub(Reg.R1, 1)
                buf.And(Reg.R1, 7)
                let jneSlow = buf.Branch(C.notZero Reg.R1)
                buf.Sub(evalSp, 8)
                buf.Sext32(Reg.R0, Reg.R0)
                patchesOut.Add(buf.Branch(C.cmpI (cmpBranch (not branchOnFalse) cmp) Reg.R0 rhsSmi))
                let jmpFallthrough = buf.Jump()
                buf.PatchHere(jneSlow)
                if depth >= 1 then
                    buf.Store(evalSp, -8, Reg.R0)
                buf.MovImm(Reg.R1, int64 ((uint64 (int64 rhsSmi))))
                buf.Store(evalSp, 0, Reg.R1)
                buf.Add(evalSp, 8)
                emitter.StackCacheDepth <- 0
                emitThreadedCallUnchecked emitter (slowBinaryWordForOp jit rawOp)
                buf.Sub(evalSp, 8)
                buf.Load(Reg.R0, evalSp, 0)
                patchesOut.Add(buf.Branch(C.cmpI Eq Reg.R0 (if branchOnFalse then int32 Js.Value.Tagged.jsFalse else int32 Js.Value.Tagged.jsTrue)))
                buf.PatchHere(jmpFallthrough)
            | Some(SmiCmp cmp), None ->
                yield emitExpr jit emitter a
                yield emitExpr jit emitter b
                let depth = emitter.StackCacheDepth
                if depth = 1 then
                    buf.Load(Reg.R2, evalSp, -16)
                elif depth = 0 then
                    buf.Load(Reg.R2, evalSp, -16)
                    buf.Load(Reg.R0, evalSp, -8)
                buf.Mov(Reg.R1, Reg.R2)
                buf.Sub(Reg.R1, 1)
                buf.Mov(Reg.R11, Reg.R0)
                buf.Sub(Reg.R11, 1)
                buf.OrR(Reg.R1, Reg.R11)
                buf.And(Reg.R1, 7)
                let jneSlow = buf.Branch(C.notZero Reg.R1)
                buf.Sub(evalSp, 16)
                patchesOut.Add(buf.Branch(C.cmpR32 (cmpBranch (not branchOnFalse) cmp) Reg.R2 Reg.R0))
                let jmpFallthrough = buf.Jump()
                buf.PatchHere(jneSlow)
                if depth >= 2 then
                    buf.Store(evalSp, -16, Reg.R2)
                    buf.Store(evalSp, -8, Reg.R0)
                elif depth = 1 then
                    buf.Store(evalSp, -8, Reg.R0)
                emitter.StackCacheDepth <- 0
                emitThreadedCallUnchecked emitter (slowBinaryWordForOp jit rawOp)
                buf.Sub(evalSp, 8)
                buf.Load(Reg.R0, evalSp, 0)
                patchesOut.Add(buf.Branch(C.cmpI Eq Reg.R0 (if branchOnFalse then int32 Js.Value.Tagged.jsFalse else int32 Js.Value.Tagged.jsTrue)))
                buf.PatchHere(jmpFallthrough)
            | _ ->
                yield emitExpr jit emitter cond
                let ps = if branchOnFalse then emitJumpIfFalseInline emitter else emitJumpIfTruthyInline emitter
                for p in ps do patchesOut.Add p
        | _ ->
            yield emitExpr jit emitter cond
            let ps = if branchOnFalse then emitJumpIfFalseInline emitter else emitJumpIfTruthyInline emitter
            for p in ps do patchesOut.Add p
    }

and private emitObjectLiteral jit (emitter: ThreadedEmitter) props =
    emitTask {
        let staticDescriptor =
            tryCreateStaticObjectLiteralDescriptor emitter.ShapeRegistry props
        match staticDescriptor with
        | Some descriptorAddr ->
            for _, value in props do
                yield emitExpr jit emitter value
            emitObjectLiteralStaticInline emitter descriptorAddr
        | None ->
            emitThreadedCall emitter (getSemanticObjectWord jit)
            for (key, value) in props do
                emitDupInline emitter
                match key with
                | Named name ->
                    // A literal's member is defined, never set (no setter or read-only
                    // property up the prototype chain is consulted).
                    yield emitExpr jit emitter (ELiteral(LString name))
                    yield emitExpr jit emitter value
                    emitFlushStackCache emitter
                    emitThreadedCall emitter (getMultiArgBuiltinWord jit "obj_define_own_data_by_name" 3)
                | Computed((ELiteral(LString _)) as keyExpr) ->
                    yield emitExpr jit emitter keyExpr
                    yield emitExpr jit emitter value
                    emitComputedWriteInline jit emitter key
                | Computed keyExpr ->
                    yield emitExpr jit emitter keyExpr
                    yield emitExpr jit emitter value
                    emitComputedWriteInline jit emitter key
                | _ ->
                    emitPushBits jit emitter (propertyKeyBits key)
                    yield emitExpr jit emitter value
                    emitFlushStackCache emitter
                    emitter.Buffer.MovImm32(Reg.R0, (uint32 (propertyKeyOperand key)))
                    emitThreadedCallNoLiveCache emitter (getSemanticWriteWord jit)
                emitDropInline emitter
    }

and private emitExpr (jit: JitCompiler) (emitter: ThreadedEmitter) (expr: Expr) =
    match expr with
    | ELiteral _ | EVar _ | EThis | EGlobalThis | EIntrinsic _ ->
        emitLeaf emitter expr
        EmitDone
    | _ -> emitTask {
    match expr with
    | ESequence items ->
        let mutable remaining = items
        if remaining.IsEmpty then emitPushUndefinedInline emitter
        while not remaining.IsEmpty do
            yield emitExpr jit emitter remaining.Head
            remaining <- remaining.Tail
            if not remaining.IsEmpty then emitDropInline emitter
    | EThis | EGlobalThis | EIntrinsic _ | ELiteral _ | EVar _ ->
        invalidOp "Leaf expression reached baseline sequence emission"
    | EObject props ->
        yield emitObjectLiteral jit emitter props
    | EArray items ->
        for item in items do
            yield emitExpr jit emitter item
        emitCreateArrayFromStackInline emitter items.Length
    | EFunction fn ->
        yield emitFunctionExpressionObject jit emitter fn true
    | ERead(baseExpr, key, isOptional) ->
        if (not isOptional) && tryEmitRestFrameReadInline emitter baseExpr key then
            ()
        else
            yield emitExpr jit emitter baseExpr
            match key with
            | Named name ->
                let icSlotAddr = allocNamedReadICSlot name
                emitNamedReadIC jit emitter (propertyKeyOperand key) icSlotAddr
            | Computed(ELiteral(LString name)) ->
                let icSlotAddr = allocNamedReadICSlot name
                emitNamedReadIC jit emitter (getNameSymbol name) icSlotAddr
            | Computed keyExpr ->
                yield emitExpr jit emitter keyExpr
                emitComputedReadInline jit emitter key
            | _ ->
                emitPushBits jit emitter (propertyKeyBits key)
                emitComputedReadInline jit emitter key
    | EWrite(baseExpr, key, value, isStrict) ->
        yield emitExpr jit emitter baseExpr
        match key with
        | Computed((ELiteral(LString _)) as keyExpr) -> yield emitExpr jit emitter keyExpr
        | Computed keyExpr -> yield emitExpr jit emitter keyExpr
        | Named _ -> ()
        | _ -> emitPushBits jit emitter (propertyKeyBits key)
        yield emitExpr jit emitter value
        // Strict code: a store OrdinarySet refuses throws (the strict words' slow paths).
        match key with
        | Computed _ ->
            emitComputedWriteInlineStrictness jit emitter key isStrict
        | Named name ->
            let icSlotAddr = allocNamedWriteICSlot name
            emitFlushStackCache emitter
            emitter.Buffer.MovImm32(Reg.R0, (uint32 (propertyKeyOperand key)))
            emitter.Buffer.MovImm(Reg.R9, int64 (uint64 icSlotAddr))
            emitThreadedCallNoLiveCache emitter (if isStrict then getStrictNamedWriteICWord jit else getSemanticNamedWriteICWord jit)
        | _ ->
            emitFlushStackCache emitter
            emitter.Buffer.MovImm32(Reg.R0, (uint32 (propertyKeyOperand key)))
            emitThreadedCallNoLiveCache emitter (if isStrict then getStrictWriteWord jit else getSemanticWriteWord jit)
    | EDelete(baseExpr, key) ->
        yield emitExpr jit emitter baseExpr
        match key with
        | Computed keyExpr -> yield emitExpr jit emitter keyExpr
        | _ -> emitPushBits jit emitter (propertyKeyBits key)
        emitThreadedCall emitter (getPropertyDeleteKeyWord jit)
    | ECall(ERead(baseExpr, key, false), Some _, args, Method, _isOptional) ->
        yield emitExpr jit emitter baseExpr
        match key with
        | Named name ->
            let icSlotAddr = allocNamedReadICSlot name
            emitMethodNamedReadICInline emitter (propertyKeyOperand key) icSlotAddr
        | Computed(ELiteral(LString name)) ->
            let icSlotAddr = allocNamedReadICSlot name
            emitMethodNamedReadICInline emitter (getNameSymbol name) icSlotAddr
        | Computed keyExpr ->
            yield emitExpr jit emitter keyExpr
            emitMethodValueReadInline emitter
        | _ ->
            emitPushBits jit emitter (propertyKeyBits key)
            emitMethodValueReadInline emitter
        for arg in args do
            yield emitExpr jit emitter arg
        emitCallFromStackInline emitter args.Length
    | ECall(target, thisArg, args, kind, _isOptional) ->
        match target with
        | EFunction fn ->
            yield emitFunctionExpressionObject jit emitter fn false
        | ERead(EGlobalThis, Named name, false) ->
            emitGlobalBindingReadInline jit emitter name
        | _ -> yield emitExpr jit emitter target
        match thisArg with
        | Some thisExpr ->
            yield emitExpr jit emitter thisExpr
            for arg in args do
                yield emitExpr jit emitter arg
            emitCallFromStackInline emitter args.Length
        | None ->
            for arg in args do
                yield emitExpr jit emitter arg
            emitCallNoThisFromStackInline emitter args.Length kind
    | EBuiltinCall(name, args) ->
        match args with
        | [] ->
            emitNullaryBuiltinInline emitter name
        | [arg] ->
            yield emitExpr jit emitter arg
            emitUnaryBuiltinInline emitter name
        | [left; right] ->
            yield emitExpr jit emitter left
            yield emitExpr jit emitter right
            emitBinaryBuiltinInline emitter name false false
        | [_; _; _] | [_; _; _; _] ->
            for arg in args do
                yield emitExpr jit emitter arg
            emitFlushStackCache emitter
            emitThreadedCall emitter (getMultiArgBuiltinWord jit name args.Length)
        | _ ->
            failwithf "BaselineV4: builtin access supports up to 4 arguments for '%s' (%d provided)" name args.Length
    | EUnary(Js.Lang.Ast.Delete, EVar name) ->
        match bindingRef emitter name with
        | Global ->
            emitThreadedCallWithValueStackEffect emitter (getGlobalBindingDeleteWord jit) 8 (fun () ->
                emitter.Buffer.MovImm32(Reg.R0, (uint32 (getNameSymbol name))))
        | _ -> emitPushBits jit emitter (int64 Js.Value.Tagged.jsFalse)
    | EUnary(Js.Lang.Ast.Neg, inner) ->
        // Not `0 - x`: that is +0 for x = 0. A Smi other than 0 and the smallest one is
        // negated inline; the rest (-0, heap numbers, values to convert) is js_neg_runtime.
        yield emitExpr jit emitter inner
        emitUnaryBuiltinInline emitter "js_neg_runtime"
    | EUnary(Js.Lang.Ast.Pos, inner) ->
        yield emitExpr jit emitter inner
        emitUnaryBuiltinInline emitter "to_number_runtime"
    | EUnary(Js.Lang.Ast.Void, inner) ->
        yield emitExpr jit emitter inner
        emitDropPushUndefinedInline emitter
    | EUnary(Js.Lang.Ast.TypeOf, inner) ->
        yield emitTypeofOperandValue jit emitter inner
        emitThreadedCall emitter (getTypeofWord jit)
    | EUnary(op, inner) ->
        match tryGetUnaryBuiltinSpec op with
        | Some builtinName ->
            yield emitExpr jit emitter inner
            emitUnaryBuiltinInline emitter builtinName
        | None ->
            yield emitExpr jit emitter inner
            match tryGetUnaryWordForOp jit op with
            | Some word -> emitThreadedCall emitter word
            | None ->
                emitFlushStackCache emitter
                emitter.Buffer.Sub(evalSp, 8)
                emitPushUndefinedInline emitter
    | EBinary(Js.Lang.Ast.And, a, b) ->
        yield emitExpr jit emitter a
        let falsePatches = emitAndKeepFalseInline emitter
        yield emitExpr jit emitter b
        emitFlushStackCache emitter
        patchRel32Operands emitter falsePatches emitter.Buffer.Position
    | EBinary(Js.Lang.Ast.Or, a, b) ->
        yield emitExpr jit emitter a
        let keepLeftPatch = emitOrKeepTrueInline emitter
        yield emitExpr jit emitter b
        emitFlushStackCache emitter
        emitter.Buffer.PatchHere(keepLeftPatch)
    | EBinary(Js.Lang.Ast.NullCoalesce, a, b) ->
        yield emitExpr jit emitter a
        let keepLeftPatch = emitNullishKeepInline emitter
        yield emitExpr jit emitter b
        emitFlushStackCache emitter
        emitter.Buffer.PatchHere(keepLeftPatch)
    | TypeofLiteralCompare(inner, expectedCode, invertBool) ->
        yield emitTypeofOperandValue jit emitter inner
        emitTypeofCompareInline emitter expectedCode invertBool
    | StrictImmediateCompare(inner, bits, invertBool) ->
        yield emitExpr jit emitter inner
        emitStrictImmediateCompareInline emitter bits invertBool
    | EBinary(Js.Lang.Ast.BitOr, EBinary((Js.Lang.Ast.Add | Js.Lang.Ast.Sub) as innerOp, a, b), rhsZero)
        when (not effectCheckEnabledLazy.Value) && trySmiLiteralBits rhsZero = Some 1 ->
        match trySmiLiteralBits b with
        | Some rhsSmi when (innerOp = Js.Lang.Ast.Add || rhsSmi <> Int32.MinValue + 1) ->
            yield emitExpr jit emitter a
            emitSmiAddSubOrZeroConstRhs jit emitter innerOp (if innerOp = Js.Lang.Ast.Add then SmiAdd else SmiSub) rhsSmi
        | _ ->
            yield emitExpr jit emitter (EBinary(innerOp, a, b))
            emitSmiBinaryConstRhs jit emitter Js.Lang.Ast.BitOr SmiBitOr 1
    | EBinary(rawOp, a, b) ->
        match tryInlineSmiOp rawOp, trySmiLiteralBits b with
        | Some smiOp, Some rhsSmi when (smiOp <> SmiSub || rhsSmi <> Int32.MinValue + 1) && (not effectCheckEnabledLazy.Value) ->
            yield emitExpr jit emitter a
            emitSmiBinaryConstRhs jit emitter rawOp smiOp rhsSmi
        | Some smiOp, _ when not effectCheckEnabledLazy.Value ->
            yield emitExpr jit emitter a
            yield emitExpr jit emitter b
            emitSmiBinary2Arg jit emitter rawOp smiOp
        | _ when rawOp = Js.Lang.Ast.Add ->
            yield emitExpr jit emitter a
            yield emitExpr jit emitter b
            emitAddInline emitter
        | _ ->
            match tryGetBinaryBuiltinSpec rawOp with
            | Some(builtinName, invertBool, swapOperands) ->
                yield emitExpr jit emitter a
                yield emitExpr jit emitter b
                emitBinaryBuiltinInline emitter builtinName invertBool swapOperands
            | None ->
                yield emitExpr jit emitter a
                yield emitExpr jit emitter b
                match tryGetBinaryWordForOp jit rawOp with
                | Some word -> emitThreadedCall emitter word
                | None ->
                    emitFlushStackCache emitter
                    emitter.Buffer.Sub(evalSp, 16)
                    emitPushUndefinedInline emitter
    | EConditional(cond, thn, els) ->
        let elsePatches = ResizeArray<Site>()
        yield emitBranchOnCond jit emitter true cond elsePatches
        yield emitExpr jit emitter thn
        let endPatch = emitJumpInline emitter
        let elsePos = emitter.Buffer.Position
        patchRel32Operands emitter elsePatches elsePos
        yield emitExpr jit emitter els
        emitFlushStackCache emitter
        emitter.Buffer.PatchHere(endPatch)
    | EAssign(EVar name, value) ->
        yield emitExpr jit emitter value
        emitStoreLocalInline emitter name
        emitGlobalNamedStoreIfNeeded jit emitter name
    | EAssign(ERead(baseExpr, key, _), value) ->
        yield emitExpr jit emitter baseExpr
        match key with
        | Computed((ELiteral(LString _)) as keyExpr) -> yield emitExpr jit emitter keyExpr
        | Computed keyExpr -> yield emitExpr jit emitter keyExpr
        | Named _ -> ()
        | _ -> emitPushBits jit emitter (propertyKeyBits key)
        yield emitExpr jit emitter value
        match key with
        | Computed _ ->
            emitComputedWriteInline jit emitter key
        | Named name ->
            let icSlotAddr = allocNamedWriteICSlot name
            emitFlushStackCache emitter
            emitter.Buffer.MovImm32(Reg.R0, (uint32 (propertyKeyOperand key)))
            emitter.Buffer.MovImm(Reg.R9, int64 (uint64 icSlotAddr))
            emitThreadedCallNoLiveCache emitter (getSemanticNamedWriteICWord jit)
        | _ ->
            emitFlushStackCache emitter
            emitter.Buffer.MovImm32(Reg.R0, (uint32 (propertyKeyOperand key)))
            emitThreadedCallNoLiveCache emitter (getSemanticWriteWord jit)
    | EAssign(lhs, value) ->
        yield emitExpr jit emitter lhs
        yield emitExpr jit emitter value
        emitFlushStackCache emitter
        emitter.Buffer.Zero(Reg.R0)
        emitThreadedCallNoLiveCache emitter (getSemanticWriteWord jit)
    | EAwait(_, inner) ->
        match emitter.Suspend with
        | Some suspend when suspend.Kind = Async || suspend.Kind = AsyncGenerator ->
            yield emitExpr jit emitter inner
            emitSuspendYield jit emitter CoroLayout.kindAwait suspend
        | _ ->
            yield emitTopLevelAwaitSyncPeekInline jit emitter inner
    | EYield(_, operand) ->
        match operand with
        | Some inner -> yield emitExpr jit emitter inner
        | None -> emitPushUndefinedInline emitter
        // Outside a suspendable function (which the parser does not produce) a
        // yield is just its operand, as before.
        match emitter.Suspend with
        | Some suspend ->
            if suspend.Kind = AsyncGenerator then emitSuspendYield jit emitter CoroLayout.kindAwait suspend
            emitSuspendYield jit emitter CoroLayout.kindYield suspend
        | None -> ()
    | EYieldStar(_, inner) ->
        yield emitExpr jit emitter inner
        // Outside a suspendable function (which the parser does not produce) there
        // is nothing to delegate from; the operand is the value, like a bare yield.
        emitter.Suspend |> Option.iter (emitYieldDelegate jit emitter)
}

/// After a finally body (or a for-of close): continue the completion recorded in
/// `s`. Emitted outside the scope of `s`, so each re-issued exit passes through the
/// next enclosing finally in turn. Every non-normal arm ends in a jump or a throw,
/// so RAX still holds the kind on each fall-through.
and private emitFinallyDispatch (jit: JitCompiler) (emitter: ThreadedEmitter) (s: FinallyScope) =
    emitFlushStackCache emitter
    emitLoadTempToRegInline emitter s.KindTemp Reg.R0
    let emitArm kind (emitBody: unit -> unit) =
        let skipPatch = emitter.Buffer.Branch(C.cmpI Ne Reg.R0 (int32 (Js.Value.Tagged.mkSmi kind)))
        emitBody ()
        emitFlushStackCache emitter
        emitter.Buffer.PatchHere(skipPatch)
    let normalPatch = emitter.Buffer.Branch(C.cmpI Eq Reg.R0 (int32 (Js.Value.Tagged.mkSmi finallyKindNormal)))
    if s.HasReturn then
        emitArm finallyKindReturn (fun () ->
            emitPushTempInline emitter s.ValueTemp
            emitReturnTopValue jit emitter)
    s.JumpExits
    |> Seq.iteri (fun index target ->
        emitArm (finallyKindFirstJump + index) (fun () -> emitJumpToTargetInline emitter target))
    // Whatever is left is the throw completion: rethrow to the enclosing handler.
    emitPushTempInline emitter s.ValueTemp
    emitThreadedCall emitter (getSemanticThrowWord jit)
    emitDropInline emitter
    emitFlushStackCache emitter
    emitter.Buffer.PatchHere(normalPatch)

/// `for (target of source) body` (docs/SUSPENSION-DESIGN.md, stage S3).
///
/// `forofOpen(source)` answers with either an array or an iterator record; the
/// runtime alone decides which (an array whose iteration is unobservable comes back
/// as itself). The emitted loop tells them apart by heap tag, never by anything
/// about the source expression:
///   - an array is indexed in place, with tag, length and element re-read on every
///     iteration, so growing or shrinking the array inside the loop is seen (an
///     array relocated by growing is followed through its forwarding header);
///   - anything else - a record, a hole in an array - asks `forofNext(record,
///     index)`, which returns the next value or the done sentinel.
///
/// Closing. The loop is the protected region of a completion scope (the S1 finally
/// machinery) whose "finally body" is the close: `break`, `return`, a labeled
/// `continue` to an outer loop and a throw all record their completion and arrive
/// at one place, `forofClose` runs when the iterator was not exhausted, and the
/// dispatch re-issues the completion outwards - through user finally blocks and
/// enclosing for-of loops alike. A generator's injected return/throw is such a
/// completion too. For a throw completion whatever `return()` does or throws is
/// discarded and the original exception continues.
///
/// The record and the index are frame temps; in a suspendable function both are
/// rooted and so are part of every saved frame.
and private emitForOf
    (jit: JitCompiler)
    (emitter: ThreadedEmitter)
    (init: Stmt option)
    (targetName: string)
    (source: Expr)
    (body: Stmt list) = emitTask {
    let buf = emitter.Buffer
    let suffix = buf.Position
    let iterTemp = sprintf "$b4$iter%d" suffix
    let idxTemp = sprintf "$b4$iterIdx%d" suffix
    let sourceTemp = sprintf "$b4$forOfSource%d" suffix
    let outerDepth = emitter.ActiveExceptionHandlers
    // `break` leaves the protected region (depth outside the handler); `continue`
    // stays inside it.
    let loopCtrl: LoopControl =
        { BreakTarget = makeJumpTarget emitter
          ContinueTarget = { Patches = ResizeArray(); HandlerDepth = outerDepth + 1 } }
    let restoreLabel = bindPendingLabel emitter loopCtrl.BreakTarget (Some loopCtrl.ContinueTarget)

    yield emitExpr jit emitter source
    emitStoreTopToTempInline emitter sourceTemp
    emitPushRuntimeContextSlotInline emitter CoroLayout.ContextSlot.forofOpen
    emitPushUndefinedInline emitter
    emitPushTempInline emitter sourceTemp
    emitCallFromStackInline emitter 1
    emitStoreTopToTempInline emitter iterTemp
    emitFlushStackCache emitter
    buf.MovImm(Reg.R0, int64 ((uint64 (Js.Value.Tagged.mkSmi 0))))
    emitStoreRawToTempInline emitter idxTemp Reg.R0

    let outerFinallyStack = emitter.FinallyStack
    let scope = makeFinallyScope emitter
    let outerHandlerStack = emitter.Suspend |> Option.map (fun suspend -> suspend.HandlerStack)
    let setLiveHandlers (live: HandlerRecordInfo list) =
        match emitter.Suspend, outerHandlerStack with
        | Some suspend, Some outer -> suspend.HandlerStack <- live @ outer
        | _ -> ()
    let handlerInfo = { RestoreStubPos = -1; TargetPos = -1 }
    let restoreStubPatch, catchTargetPatch = emitPushExceptionHandlerInline emitter
    emitter.ActiveExceptionHandlers <- outerDepth + 1
    setLiveHandlers [ handlerInfo ]
    emitter.FinallyStack <- scope :: outerFinallyStack
    emitter.LoopStack <- loopCtrl :: emitter.LoopStack
    emitter.BreakStack <- loopCtrl.BreakTarget :: emitter.BreakStack

    // -- loop head: the next value onto the eval stack, or leave.
    emitFlushStackCache emitter
    let loopPos = buf.Position
    emitFlushStackCache emitter
    let iterDisp = localRootDisp emitter iterTemp
    buf.Load32(Reg.R6, Reg.FP, iterDisp)
    buf.AddR(Reg.R6, heapBase)
    buf.Load32(Reg.R1, Reg.R6, 0)                 // header
    buf.Mov(Reg.R2, Reg.R1)
    buf.And(Reg.R2, 0xFF)
    let isArrayPatch = buf.Branch(C.cmpI Eq Reg.R2 (int32 Js.Value.Tagged.HeapTag.Array))
    // An array that outgrew its storage leaves a forwarding header (tag 7, new
    // reference at +4) behind, and references to the old place stay valid. Follow it
    // once and keep the new reference, so the loop indexes the live array.
    let notArrayPatch = buf.Branch(C.cmpI Ne Reg.R2 7)
    buf.Load32(Reg.R0, Reg.R6, 4)
    buf.Store(Reg.FP, iterDisp, Reg.R0)
    buf.JumpTo(loopPos)
    buf.PatchHere(isArrayPatch)
    buf.Shr(Reg.R1, 16)                               // small length, or the large sentinel
    let largePatch = buf.Branch(C.cmpI Eq Reg.R1 (int32 Js.QuoteLang.TypedPtr.Offsets.LargeArrayLengthSentinel))
    buf.Add(Reg.R6, (int32 Js.QuoteLang.TypedPtr.Offsets.ArrayData))
    let haveLengthPatch = buf.Jump()
    buf.PatchHere(largePatch)
    buf.Load32(Reg.R1, Reg.R6, (int32 Js.QuoteLang.TypedPtr.Offsets.LargeArrayLength))
    buf.Add(Reg.R6, (int32 Js.QuoteLang.TypedPtr.Offsets.LargeArrayData))
    buf.PatchHere(haveLengthPatch)
    // RCX = length, RSI = address of element 0.
    emitLoadTempToRegInline emitter idxTemp Reg.R0
    buf.Sar(Reg.R0, 3)
    let arrayDonePatch = buf.Branch(C.cmpR Le Reg.R1 Reg.R0)
    buf.LoadX(W32, false, Reg.R0, Reg.R6, Reg.R0, 4, 0)
    let holePatch = buf.Branch(C.cmpI Eq Reg.R0 7)
    emitPushRaxMemoryInline emitter
    let haveValuePatch = buf.Jump()
    // Not indexable inline: ask the runtime.
    buf.PatchHere(notArrayPatch)
    buf.PatchHere(holePatch)
    emitter.StackCacheDepth <- 0
    emitPushRuntimeContextSlotInline emitter CoroLayout.ContextSlot.forofNext
    emitPushUndefinedInline emitter
    emitPushTempInline emitter iterTemp
    emitFlushStackCache emitter
    emitLoadTempToRegInline emitter idxTemp Reg.R0
    emitPushRaxMemoryInline emitter
    emitCallFromStackInline emitter 2
    emitFlushStackCache emitter
    buf.Load32(Reg.R0, evalSp, -8)
    buf.Load32(Reg.R1, heapBase, (runtimeContextSlotDisp CoroLayout.ContextSlot.forofDone))
    let slowValuePatch = buf.Branch(C.cmpR Ne Reg.R0 Reg.R1)
    buf.Sub(evalSp, 8)
    buf.PatchHere(arrayDonePatch)
    // Exhausted: a normal completion; nothing to close.
    emitter.StackCacheDepth <- 0
    emitEnterFinallyInline emitter scope finallyKindNormal
    // The value is on the eval stack (in memory).
    buf.PatchHere(haveValuePatch)
    buf.PatchHere(slowValuePatch)
    emitter.StackCacheDepth <- 0
    emitLoadTempToRegInline emitter idxTemp Reg.R0
    buf.Add(Reg.R0, 8)
    emitStoreRawToTempInline emitter idxTemp Reg.R0
    emitStoreLocalAndDropInline jit emitter targetName

    for stmt in body do yield emitStmt jit emitter stmt
    let continuePos = buf.Position
    patchJumpTarget emitter loopCtrl.ContinueTarget continuePos
    if loopNeedsCapturedLexicalClone emitter init then
        emitCloneEnvInline emitter
    let backPatch = emitJumpInline emitter
    emitter.Buffer.PatchTo(backPatch, loopPos)
    emitter.LoopStack <- List.tail emitter.LoopStack
    emitter.BreakStack <- List.tail emitter.BreakStack
    emitter.ActiveExceptionHandlers <- outerDepth
    setLiveHandlers []
    emitter.FinallyStack <- outerFinallyStack

    // -- an exception left the loop: record the throw completion.
    let restoreStubPos = buf.Position
    buf.PatchTo(restoreStubPatch, restoreStubPos)
    handlerInfo.RestoreStubPos <- restoreStubPos
    emitB4CatchRestoreStub buf
    buf.PatchHere(catchTargetPatch)
    handlerInfo.TargetPos <- buf.Position
    buf.AdjustSp(64)
    emitRspCheckSave buf
    emitValueStackAtBaseCheck buf
    emitter.StackCacheDepth <- 0
    emitStoreTaggedRegToTempInline emitter scope.ValueTemp Reg.R0
    buf.MovImm(Reg.R2, int64 ((uint64 (Js.Value.Tagged.mkSmi finallyKindThrow))))
    emitStoreTaggedRegToTempInline emitter scope.KindTemp Reg.R2

    // -- the close, entered by every completion of the loop.
    emitFlushStackCache emitter
    patchRel32Operands emitter (List.ofSeq scope.EntryPatches) buf.Position
    emitValueStackAtBaseCheck buf
    emitLoadTempToRegInline emitter scope.KindTemp Reg.R0
    let nothingToClosePatch = buf.Branch(C.cmpI Eq Reg.R0 (int32 (Js.Value.Tagged.mkSmi finallyKindNormal)))
    // An array that is still in place has no iterator to close.
    buf.Load32(Reg.R6, Reg.FP, iterDisp)
    buf.AddR(Reg.R6, heapBase)
    buf.Load32(Reg.R1, Reg.R6, 0)
    buf.And(Reg.R1, 0xFF)
    let arrayNoClosePatch = buf.Branch(C.cmpI Eq Reg.R1 (int32 Js.Value.Tagged.HeapTag.Array))
    let emitCloseCall (isThrow: bool) =
        emitPushRuntimeContextSlotInline emitter CoroLayout.ContextSlot.forofClose
        emitPushUndefinedInline emitter
        emitPushTempInline emitter iterTemp
        emitPushBits jit emitter (int64 (Js.Value.Tagged.mkBool isThrow))
        emitCallFromStackInline emitter 2
        emitDropInline emitter
        emitFlushStackCache emitter
    let throwClosePatch = buf.Branch(C.cmpI Eq Reg.R0 (int32 (Js.Value.Tagged.mkSmi finallyKindThrow)))
    // break / return / continue-outer: an exception from `return()` replaces the
    // completion and propagates from here, outside the loop's own handler.
    emitCloseCall false
    let closedPatch = buf.Jump()
    // throw: close under a handler of its own and discard whatever it throws.
    buf.PatchHere(throwClosePatch)
    emitter.StackCacheDepth <- 0
    let closeStubPatch, closeTargetPatch = emitPushExceptionHandlerInline emitter
    emitter.ActiveExceptionHandlers <- outerDepth + 1
    emitCloseCall true
    emitPopExceptionHandlerInline emitter
    emitter.ActiveExceptionHandlers <- outerDepth
    let closedAfterThrowPatch = buf.Jump()
    buf.PatchHere(closeStubPatch)
    emitB4CatchRestoreStub buf
    buf.PatchHere(closeTargetPatch)
    buf.AdjustSp(64)
    emitRspCheckSave buf
    emitValueStackAtBaseCheck buf
    buf.PatchHere(closedPatch)
    buf.PatchHere(closedAfterThrowPatch)
    buf.PatchHere(nothingToClosePatch)
    buf.PatchHere(arrayNoClosePatch)
    emitter.StackCacheDepth <- 0
    emitFinallyDispatch jit emitter scope
    let donePos = buf.Position
    patchJumpTarget emitter loopCtrl.BreakTarget donePos
    restoreLabel ()
}

and private emitTryStatement jit emitter body catchClause finallyBody =
    emitTask {
        // Completion-record finally (docs/SUSPENSION-DESIGN.md, stage S1). A try
        // without a finally gets no scope and compiles exactly as it always did.
        let outerDepth = emitter.ActiveExceptionHandlers
        let outerFinallyStack = emitter.FinallyStack
        let scope = finallyBody |> Option.map (fun _ -> makeFinallyScope emitter)
        // In a suspendable function a resume stub re-pushes every handler record that
        // is live at its site: keep the live records' code positions on a stack that
        // mirrors ActiveExceptionHandlers.
        let outerHandlerStack = emitter.Suspend |> Option.map (fun suspend -> suspend.HandlerStack)
        let setLiveHandlers (live: HandlerRecordInfo list) =
            match emitter.Suspend, outerHandlerStack with
            | Some suspend, Some outer -> suspend.HandlerStack <- live @ outer
            | _ -> ()
        let tryHandlerInfo = { RestoreStubPos = -1; TargetPos = -1 }
        let catchHandlerInfo = { RestoreStubPos = -1; TargetPos = -1 }
        let restoreStubPatch, catchTargetPatch = emitPushExceptionHandlerInline emitter
        emitter.ActiveExceptionHandlers <- outerDepth + 1
        setLiveHandlers [ tryHandlerInfo ]
        scope |> Option.iter (fun s -> emitter.FinallyStack <- s :: outerFinallyStack)
        for stmt in body do yield emitStmt jit emitter stmt
        // Normal completion of the try body.
        let noExceptionPatch =
            match scope with
            | Some s ->
                emitEnterFinallyInline emitter s finallyKindNormal
                None
            | None ->
                emitPopExceptionHandlerInline emitter
                Some(emitJumpInline emitter)
        emitter.ActiveExceptionHandlers <- outerDepth
        setLiveHandlers []
        let restoreStubPos = emitter.Buffer.Position
        emitter.Buffer.PatchTo(restoreStubPatch, restoreStubPos)
        tryHandlerInfo.RestoreStubPos <- restoreStubPos
        catchHandlerInfo.RestoreStubPos <- restoreStubPos
        emitB4CatchRestoreStub emitter.Buffer
        // Landing of a handler of this try: the throw word already unlinked the
        // record; release its 64 bytes (see emitPushExceptionHandlerInline). RAX
        // holds the exception, R13 is what it was when the handler was pushed.
        let emitHandlerLanding (info: HandlerRecordInfo) targetPatch =
            emitter.Buffer.PatchHere(targetPatch)
            info.TargetPos <- emitter.Buffer.Position
            emitter.Buffer.AdjustSp(64)
            emitRspCheckSave emitter.Buffer
            emitValueStackAtBaseCheck emitter.Buffer
            emitter.StackCacheDepth <- 0
        let emitBindCatchParameter (c: CatchClause) =
            match c.Binding with
            | Some name ->
                emitPushExistingRaxCachedFromK0 emitter
                emitStoreLocalAndDropInline jit emitter name
            | None -> ()
        // An exception leaving the protected region: record it and fall into the finally body.
        let emitRecordThrowCompletion (s: FinallyScope) =
            emitStoreTaggedRegToTempInline emitter s.ValueTemp Reg.R0
            emitter.Buffer.MovImm(Reg.R2, int64 ((uint64 (Js.Value.Tagged.mkSmi finallyKindThrow))))
            emitStoreTaggedRegToTempInline emitter s.KindTemp Reg.R2
        emitHandlerLanding tryHandlerInfo catchTargetPatch
        match catchClause, scope with
        | Some c, None ->
            emitBindCatchParameter c
            for stmt in c.Body do yield emitStmt jit emitter stmt
        | Some c, Some s ->
            emitBindCatchParameter c
            // The catch body is part of the region the finally protects: give it a
            // handler of its own that lands on the throw completion, so a throw,
            // return, break or continue inside catch still runs the finally body.
            let catchStubPatch, catchThrowPatch = emitPushExceptionHandlerInline emitter
            emitter.Buffer.PatchTo(catchStubPatch, restoreStubPos)
            emitter.ActiveExceptionHandlers <- outerDepth + 1
            setLiveHandlers [ catchHandlerInfo ]
            for stmt in c.Body do yield emitStmt jit emitter stmt
            emitEnterFinallyInline emitter s finallyKindNormal
            emitter.ActiveExceptionHandlers <- outerDepth
            setLiveHandlers []
            emitHandlerLanding catchHandlerInfo catchThrowPatch
            emitRecordThrowCompletion s
        | None, Some s ->
            emitRecordThrowCompletion s
        | None, None ->
            emitPushRaxInline emitter
            emitThreadedCall emitter (getSemanticThrowWord jit)
            emitDropInline emitter
        emitter.FinallyStack <- outerFinallyStack
        match scope, finallyBody with
        | Some s, Some finallyStmts ->
            // The one copy of the finally body. It is outside its own scope: a
            // return/throw/break of its own simply replaces the recorded completion.
            emitFlushStackCache emitter
            patchRel32Operands emitter (List.ofSeq s.EntryPatches) emitter.Buffer.Position
            emitValueStackAtBaseCheck emitter.Buffer
            for stmt in finallyStmts do yield emitStmt jit emitter stmt
            emitFinallyDispatch jit emitter s
        | _ ->
            noExceptionPatch
            |> Option.iter (fun patch -> emitter.Buffer.PatchHere(patch))
    }

and private emitSwitchStatement jit emitter expr cases =
    emitTask {
        let switchBreakTarget: JumpTarget = makeJumpTarget emitter
        let restoreLabel = bindPendingLabel emitter switchBreakTarget None
        emitter.BreakStack <- switchBreakTarget :: emitter.BreakStack
        let switchTemp = sprintf "$b4$switch%d" emitter.Buffer.Position
        yield emitExpr jit emitter expr
        emitStoreTopToTempInline emitter switchTemp
        let switchDisp = localRootDisp emitter switchTemp
        let caseEntries = ResizeArray<SwitchCase * Site option>()
        for case in cases do
            match case.Test with
            | Some test ->
                yield emitExpr jit emitter test
                emitPushCachedRaxResult emitter (fun () ->
                    emitter.Buffer.Load(Reg.R0, Reg.FP, switchDisp))
                emitBinaryBuiltinInline emitter "strictEqual" false false
                let matchPatch = emitJumpIfTrueInline emitter
                caseEntries.Add(case, Some matchPatch)
            | None ->
                caseEntries.Add(case, None)
        let noMatchPatch = emitJumpInline emitter
        let mutable defaultCasePos : int option = None
        for (case, patchOpt) in caseEntries do
            let casePos = emitter.Buffer.Position
            match patchOpt with
            | Some patch -> emitter.Buffer.PatchTo(patch, casePos)
            | None -> defaultCasePos <- Some casePos
            for stmt in case.Body do yield emitStmt jit emitter stmt
        let donePos = emitter.Buffer.Position
        let noMatchTarget = defaultCasePos |> Option.defaultValue donePos
        emitter.Buffer.PatchTo(noMatchPatch, noMatchTarget)
        patchJumpTarget emitter switchBreakTarget donePos
        emitter.BreakStack <- List.tail emitter.BreakStack
        restoreLabel ()
    }

and private emitStmt (jit: JitCompiler) (emitter: ThreadedEmitter) (stmt: Stmt) = emitTask {
    notePosition emitter stmt
    emitValueStackAtBaseCheck emitter.Buffer
    match stmt with
    | SExpr(RealmIntrinsicCall Js.Lang.Ast.MakeArguments (EVar name :: _))
        when Set.contains name emitter.RestFrameReadNames || Set.contains name emitter.PlainArgumentsNames ->
        // The rest array only sees `.length` / numeric-index reads, or is never
        // made at all: skip turning it into a spec Arguments object.
        ()
    | SExpr expr ->
        match tryEmitLocalStepExpr jit emitter expr with
        | Some fastEmission -> yield fastEmission
        | None ->
            match expr with
            | EWrite(baseExpr, Computed keyExpr, value, isStrict) when not effectCheckEnabledLazy.Value ->
                yield emitExpr jit emitter baseExpr
                yield emitExpr jit emitter keyExpr
                yield emitExpr jit emitter value
                emitComputedWriteVoidInlineStrictness jit emitter isStrict
            | EAssign(ERead(baseExpr, Computed keyExpr, _), value) when not effectCheckEnabledLazy.Value ->
                yield emitExpr jit emitter baseExpr
                yield emitExpr jit emitter keyExpr
                yield emitExpr jit emitter value
                emitComputedWriteVoidInlineStrictness jit emitter false
            | _ ->
                yield emitExpr jit emitter expr
                emitDropInline emitter
    | SBlock body ->
        for stmt in body do yield emitStmt jit emitter stmt
    | SVarDecl decls ->
        for decl in decls do
            if decl.Kind <> Var && Set.contains decl.Name emitter.GlobalLexicals then
                match decl.Value with
                | Some value -> yield emitExpr jit emitter value
                | None -> emitPushUndefinedInline emitter
                emitGlobalLexicalInit jit emitter decl.Name
            else
                match decl.Value with
                | Some value ->
                    yield emitExpr jit emitter value
                    emitStoreLocalAndDropInline jit emitter decl.Name
                | None ->
                    match decl.Kind with
                    | Var -> emitGlobalVarDeclareIfNeeded jit emitter decl.Name
                    | Let
                    | Const ->
                        emitInitializeUndefinedAndDropInline jit emitter decl.Name
    | SFunctionDecl(_, _) ->
        emitter.NextChildIndex <- emitter.NextChildIndex + 1
    | SReturn value ->
        match value with
        | Some expr ->
            yield emitExpr jit emitter expr
            match emitter.Suspend with
            | Some suspend when suspend.Kind = AsyncGenerator -> emitSuspendYield jit emitter CoroLayout.kindAwait suspend
            | _ -> ()
        | None -> emitPushUndefinedInline emitter
        emitReturnTopValue jit emitter
    | SDeferredBody _ -> invalidOp "deferred body reached baseline emission"
    | SThrow expr ->
        yield emitExpr jit emitter expr
        emitThreadedCall emitter (getSemanticThrowWord jit)
        emitDropInline emitter
    | SIf(cond, thn, els) ->
        let elsePatches = ResizeArray<Site>()
        yield emitBranchOnCond jit emitter true cond elsePatches
        for stmt in thn do yield emitStmt jit emitter stmt
        let endPatch = emitJumpInline emitter
        let elsePos = emitter.Buffer.Position
        patchRel32Operands emitter elsePatches elsePos
        match els with
        | Some body -> for stmt in body do yield emitStmt jit emitter stmt
        | None -> ()
        emitFlushStackCache emitter
        emitter.Buffer.PatchHere(endPatch)
    | SLoop(_, ForIn, init, Some source, None, body) ->
        match forLoopTargetName init with
        | None ->
            emitUnsupported jit emitter
            emitDropInline emitter
        | Some targetName ->
            let loopCtrl: LoopControl = { BreakTarget = makeJumpTarget emitter; ContinueTarget = makeJumpTarget emitter }
            let restoreLabel = bindPendingLabel emitter loopCtrl.BreakTarget (Some loopCtrl.ContinueTarget)
            let suffix = emitter.Buffer.Position
            let iterTemp = sprintf "$b4$iter%d" suffix
            let lenTemp = sprintf "$b4$iterLen%d" suffix
            let idxTemp = sprintf "$b4$iterIdx%d" suffix
            let sourceTemp = sprintf "$b4$iterSource%d" suffix
            yield emitExpr jit emitter source
            emitDupInline emitter
            emitStoreTopToTempInline emitter sourceTemp
            emitThreadedCall emitter (getForInKeysWord jit)
            emitStoreTopToTempInline emitter iterTemp
            emitArrayLenSmiToTempInline emitter iterTemp lenTemp
            emitter.Buffer.MovImm(Reg.R0, int64 ((uint64 (Js.Value.Tagged.mkSmi 0))))
            emitStoreRawToTempInline emitter idxTemp Reg.R0
            emitter.LoopStack <- loopCtrl :: emitter.LoopStack
            emitter.BreakStack <- loopCtrl.BreakTarget :: emitter.BreakStack
            emitFlushStackCache emitter
            let loopPos = emitter.Buffer.Position
            emitLoadTempToRegInline emitter idxTemp Reg.R0
            emitLoadTempToRegInline emitter lenTemp Reg.R1
            let donePatch = emitter.Buffer.Branch(C.cmpR Le Reg.R1 Reg.R0)
            // Skip deleted ordinary keys without calling a proxy's `has` trap.
            emitArrayGetToStackInline emitter iterTemp idxTemp
            emitPushTempInline emitter sourceTemp
            emitBinaryBuiltinInline emitter "for_in_present" false false
            let skipPatches = emitJumpIfFalseInline emitter
            emitArrayGetToStackInline emitter iterTemp idxTemp
            emitStoreLocalAndDropInline jit emitter targetName
            for stmt in body do yield emitStmt jit emitter stmt
            emitFlushStackCache emitter
            let continuePos = emitter.Buffer.Position
            patchRel32Operands emitter skipPatches continuePos
            patchJumpTarget emitter loopCtrl.ContinueTarget continuePos
            if loopNeedsCapturedLexicalClone emitter init then
                emitCloneEnvInline emitter
            emitLoadTempToRegInline emitter idxTemp Reg.R0
            emitter.Buffer.Add(Reg.R0, 8)
            emitStoreRawToTempInline emitter idxTemp Reg.R0
            let backPatch = emitJumpInline emitter
            emitter.Buffer.PatchTo(backPatch, loopPos)
            let donePos = emitter.Buffer.Position
            emitter.Buffer.PatchTo(donePatch, donePos)
            patchJumpTarget emitter loopCtrl.BreakTarget donePos
            emitter.LoopStack <- List.tail emitter.LoopStack
            emitter.BreakStack <- List.tail emitter.BreakStack
            restoreLabel ()
    | SLoop(_, ForOf, init, Some source, None, body) ->
        match forLoopTargetName init with
        | None ->
            emitUnsupported jit emitter
            emitDropInline emitter
        | Some targetName ->
            yield emitForOf jit emitter init targetName source body
    | SLoop(siteId, kind, init, cond, step, body) ->
        let loopCtrl: LoopControl = { BreakTarget = makeJumpTarget emitter; ContinueTarget = makeJumpTarget emitter }
        let restoreLabel = bindPendingLabel emitter loopCtrl.BreakTarget (Some loopCtrl.ContinueTarget)
        match init with Some s -> yield emitStmt jit emitter s | None -> ()
        emitter.LoopStack <- loopCtrl :: emitter.LoopStack
        emitter.BreakStack <- loopCtrl.BreakTarget :: emitter.BreakStack
        emitFlushStackCache emitter
        let loopPos = emitter.Buffer.Position
        let exitPatches = ResizeArray<Site>()
        match cond with
        | Some condExpr when kind <> DoWhile ->
            yield emitBranchOnCond jit emitter true condExpr exitPatches
        | _ -> ()
        for stmt in body do yield emitStmt jit emitter stmt
        let continuePos = emitter.Buffer.Position
        patchJumpTarget emitter loopCtrl.ContinueTarget continuePos
        if loopNeedsCapturedLexicalClone emitter init then
            emitCloneEnvInline emitter
        match kind, cond with
        | DoWhile, Some condExpr ->
            let donePatches = ResizeArray<Site>()
            yield emitBranchOnCond jit emitter true condExpr donePatches
            emitBackedgeProbe emitter siteId stmt
            let backPatch = emitJumpInline emitter
            emitter.Buffer.PatchTo(backPatch, loopPos)
            patchRel32Operands emitter donePatches emitter.Buffer.Position
        | _ ->
            match step with
            | Some e ->
                match tryEmitLocalStepExpr jit emitter e with
                | Some fastEmission -> yield fastEmission
                | None ->
                    yield emitExpr jit emitter e
                    emitDropInline emitter
            | None -> ()
            emitBackedgeProbe emitter siteId stmt
            let backPatch = emitJumpInline emitter
            emitter.Buffer.PatchTo(backPatch, loopPos)
            patchRel32Operands emitter exitPatches emitter.Buffer.Position
        let donePos = emitter.Buffer.Position
        patchJumpTarget emitter loopCtrl.BreakTarget donePos
        emitter.LoopStack <- List.tail emitter.LoopStack
        emitter.BreakStack <- List.tail emitter.BreakStack
        restoreLabel ()
    | STry(body, catchClause, finallyBody) ->
        yield emitTryStatement jit emitter body catchClause finallyBody
    | SSwitch(expr, cases) ->
        yield emitSwitchStatement jit emitter expr cases
    | SWith(expr, body) ->
        yield emitExpr jit emitter expr
        emitDropInline emitter
        for stmt in body do yield emitStmt jit emitter stmt
    | SLabel(label, body) ->
        match body with
        | [single] ->
            match single with
            | SLoop _
            | SSwitch _ ->
                emitter.PendingLabel <- Some label
                yield emitStmt jit emitter single
            | _ ->
                let breakTarget: JumpTarget = makeJumpTarget emitter
                let hadOld, oldTarget = emitter.Labels.TryGetValue label
                emitter.Labels.[label] <- { BreakTarget = breakTarget; ContinueTarget = None }
                for stmt in body do yield emitStmt jit emitter stmt
                let donePos = emitter.Buffer.Position
                patchJumpTarget emitter breakTarget donePos
                if hadOld then emitter.Labels.[label] <- oldTarget
                else ignore (emitter.Labels.Remove label)
        | _ ->
            let breakTarget: JumpTarget = makeJumpTarget emitter
            let hadOld, oldTarget = emitter.Labels.TryGetValue label
            emitter.Labels.[label] <- { BreakTarget = breakTarget; ContinueTarget = None }
            for stmt in body do yield emitStmt jit emitter stmt
            let donePos = emitter.Buffer.Position
            patchJumpTarget emitter breakTarget donePos
            if hadOld then emitter.Labels.[label] <- oldTarget
            else ignore (emitter.Labels.Remove label)
    | SBreak None ->
        match emitter.BreakStack with
        | target :: _ -> emitJumpToTargetInline emitter target
        | [] -> emitUnsupported jit emitter
    | SContinue None ->
        match emitter.LoopStack with
        | loop :: _ -> emitJumpToTargetInline emitter loop.ContinueTarget
        | [] -> emitUnsupported jit emitter
    | SBreak (Some label) ->
        match emitter.Labels.TryGetValue label with
        | true, target -> emitJumpToTargetInline emitter target.BreakTarget
        | _ -> emitUnsupported jit emitter
    | SContinue (Some label) ->
        match emitter.Labels.TryGetValue label with
        | true, { ContinueTarget = Some target } -> emitJumpToTargetInline emitter target
        | _ -> emitUnsupported jit emitter
    | SExportNamed _ -> ()
    | SExportDefault expr ->
        yield emitExpr jit emitter expr
        emitDropInline emitter
}

let private compileProgramWithOptionsLocked
    (jit: JitCompiler)
    (options: CompileOptions)
    (program: Program)
    : CompileResult =
    let profileEnabled = baselineV4ProfileEnabled()
    let profileAcc =
        if profileEnabled then
            Some {
                NestedFunctionCount = 0
                NestedFunctionBytes = 0
                NestedFunctionWriteTicks = 0L
            }
        else
            None
    let lazyStubBatch = ResizeArray<string * int>()
    let globalLexicalDecls = program.ScriptLexicalDecls
    let layout, analyzeTicks = measureTicks profileEnabled (fun () -> analyzeProgram options.Tiering program)
    let valueStackSlots, stackSlotsTicks =
        measureTicks profileEnabled (fun () -> stmtListValueStackSlots program.Body)
    let emitter = {
        Jit = jit
        Buffer = B4Asm()
        Locals = System.Collections.Generic.Dictionary<string, int32>()
        Layout = layout
        FunctionName = Js.Compile.JsIR.ScriptFunctionName
        FunctionIndex = None
        GlobalLexicals = globalLexicalDecls |> Seq.map fst |> Set.ofSeq
        Parameters = []
        SnapshotLocals = declarationOrderedLocalNames layout None [] None program.Body
        RestFrameReadNames = Set.empty
        PlainArgumentsNames = Set.empty
        Suspend = None
        ShapeRegistry = options.ShapeRegistry
        SyncShapeTable = options.SyncShapeTable
        DeferFunctionBodies = options.DeferFunctionBodies
        LazyStubBatch = Some lazyStubBatch
        StackBytes = 0
        StackSizePatches = ResizeArray()
        LocalRootTablePatches = ResizeArray()
        LocalRootCountPatches = ResizeArray()
        LocalRootInitCountPatches = ResizeArray()
        LocalRootDisps = HashSet()
        RestFrameReads = System.Collections.Generic.SortedDictionary<int, int32>()
        RestFrameCopyJump = None
        ValueStackSlots = valueStackSlots + 1
        ReturnPatches = ResizeArray()
        Labels = System.Collections.Generic.Dictionary<string, LabelTarget>(StringComparer.Ordinal)
        WordCount = 0
        UnsupportedCount = 0
        NextLocalDisp = initialInternalLocalBytes ()
        ActiveExceptionHandlers = 0
        NextChildIndex = 0
        Profile = profileAcc
        PendingLabel = None
        LoopStack = []
        BreakStack = []
        FinallyStack = []
        StackCacheEnabled = baselineV4StackCacheEnabled()
        StackCacheDepth = 0
        Positions = ResizeArray()
    }
    let initTicks =
        measureUnitTicks profileEnabled (fun () ->
            // The native entry (called from .NET, context in Abi.arg 0) is a
            // JitConvention ENTRY frame: it saves JitConvention.managedPreserved, the
            // layout every uncaught-throw unwinder restores from Context.EntryRBP
            // (this one, LowCodeGen's and Compile.fs's). It calls the program body,
            // an ordinary B4 frame, and returns its result in Abi.ret ().
            let b = emitter.Buffer
            let preserved = Js.IR.JitConvention.managedPreserved
            b.EnterFrame()
            b.Push preserved
            b.Load(heapBase, Abi.arg 0, 48)
            b.Load(allocPtr, Abi.arg 0, 0)
            b.Load(Reg.R0, heapBase, entryRBPDisp)
            b.MovIf(C.isZero Reg.R0, Reg.R0, Reg.FP)
            b.Store(heapBase, entryRBPDisp, Reg.R0)
            let pad = b.CallPadFor 0
            b.AdjustSp(-pad)
            let bodyCall = b.Place(b.Masm.CallRel())
            b.AdjustSp(pad)
            b.Mov(Abi.ret (), Reg.R0)
            b.Lea(Reg.R11, Reg.FP, -(Abi.pushSize preserved.Length))
            b.Mov(Reg.SP, Reg.R11)
            b.Pop preserved
            b.LeaveFrame()
            b.Ret()
            // The program body: called like any B4 function body.
            b.PatchHere(bodyCall)
            b.Depth <- (Abi.current ()).CallPushBytes
            b.EnterFrame()
            b.Push savedFrameRegs
            emitReserveStackFrame emitter
            emitEnterCurrentBaselineFtIdxInline emitter -1
            emitInitializeRootMetadata emitter
            emitter.Buffer.Mov(evalSp, Reg.SP)
            emitter.Buffer.MovImm(Reg.R0, int64 ((uint64 Js.Value.Tagged.jsUndefined)))
            emitter.Buffer.Store(Reg.FP, envFrameDisp, Reg.R0)
            emitAllocateEnvInline emitter
            emitInitializeStackLocalsInline emitter)

    let hoistTicks =
        measureUnitTicks profileEnabled (fun () ->
            let hoistedDecls =
                if emitter.Layout.Children.Length = 0 then [] else hoistedFunctionDecls program.Body
            if program.Kind = Script then
                let syntheticLocals = Set.ofList program.SyntheticLocals
                let vars =
                    Seq.append
                        (let vars = ResizeArray<string>()
                         iterDeclarations true program.Body vars.Add
                         vars :> seq<string>)
                        (hoistedDecls |> Seq.map (fun (name, _, _) -> name))
                    |> Seq.filter (fun name -> not (Set.contains name syntheticLocals))
                    |> Seq.distinct
                    |> Seq.toList
                let varSet = Set.ofList vars
                let seen = newNameHashSet()
                let conflict =
                    globalLexicalDecls
                    |> List.tryPick (fun (name, _) ->
                        if not (seen.Add name) || Set.contains name varSet then Some name
                        else None)
                match conflict with
                | Some name -> emitGlobalDeclaration jit emitter 5 name
                | None -> ()
                // Validate the entire declaration set before installing any
                // binding or running a hoisted function initializer.
                for name, _ in globalLexicalDecls do
                    emitGlobalDeclaration jit emitter 1 name
                for name in vars do
                    emitGlobalDeclaration jit emitter 0 name
                for name, kind in globalLexicalDecls do
                    emitGlobalDeclaration jit emitter (if kind = Const then 4 else 3) name
                for name in vars do
                    emitGlobalDeclaration jit emitter 2 name
                    emitGlobalVarDeclare jit emitter name
            if not (List.isEmpty hoistedDecls) then
                let escapingFunctionRefs =
                    if emitter.DeferFunctionBodies then Set.empty
                    else collectEscapingFunctionRefs program.Body
                for name, hoistedFn, childIndex in hoistedDecls do
                    emitFunctionObjectWithLayout
                        jit
                        emitter
                        hoistedFn
                        (childLayoutForFunction emitter hoistedFn childIndex)
                        (emitter.DeferFunctionBodies || Set.contains name escapingFunctionRefs)
                    |> runEmitTask
                    emitStoreLocalInline emitter name
                    if program.Kind = Script then emitGlobalNamedStore jit emitter name
                    else emitGlobalNamedStoreIfNeeded jit emitter name
                    emitDropInline emitter)

    let bodyTicks =
        measureUnitTicks profileEnabled (fun () ->
            match program.Body with
            | [] ->
                emitPushUndefinedInline emitter
            | _ ->
                let leading, lastStmt =
                    program.Body
                    |> List.rev
                    |> function
                        | last :: revLeading -> List.rev revLeading, last
                        | [] -> [], SBlock []
                for stmt in leading do
                    emitStmt jit emitter stmt |> runEmitTask
                match lastStmt with
                | SExpr expr ->
                    notePosition emitter lastStmt
                    emitExpr jit emitter expr |> runEmitTask
                | stmt ->
                    emitStmt jit emitter stmt |> runEmitTask
                    emitPushUndefinedInline emitter)

    let (code, patches), finishTicks =
        measureTicks profileEnabled (fun () ->
            if emitter.ReturnPatches.Count > 0 then
                emitFlushStackCache emitter
                let epiloguePos = emitter.Buffer.Position
                for patch in emitter.ReturnPatches do
                    emitter.Buffer.PatchTo(patch, epiloguePos)
            emitResultInline emitter
            emitRestoreCurrentBaselineFtIdxInline emitter

            emitter.Buffer.Store(heapBase, allocPtrDisp, allocPtr)
            emitReleaseStackFrame emitter
            emitFrameReturn emitter
            patchStackFrameSize emitter
            emitter.Buffer.ToArray(), emitter.Buffer.ExternalSites)
    let profile =
        match profileAcc with
        | Some acc ->
            {
                AnalyzeUs = ticksToUs analyzeTicks
                StackSlotsUs = ticksToUs stackSlotsTicks
                InitUs = ticksToUs initTicks
                HoistUs = ticksToUs hoistTicks
                BodyUs = ticksToUs bodyTicks
                FinishUs = ticksToUs finishTicks
                NestedFunctionCount = acc.NestedFunctionCount
                NestedFunctionBytes = acc.NestedFunctionBytes
                NestedFunctionWriteUs = ticksToUs acc.NestedFunctionWriteTicks
            }
        | None -> emptyCompileProfile
    installLazyStubsImpl jit lazyStubBatch
    {
        Code = code
        Sites = patches
        WordCount = emitter.WordCount
        UnsupportedCount = emitter.UnsupportedCount
        Profile = profile
        Positions = List.ofSeq emitter.Positions
    }

let compileProgramWithOptions
    (jit: JitCompiler)
    (options: CompileOptions)
    (program: Program)
    : CompileResult =
    lock compileLock (fun () ->
        compileProgramWithOptionsLocked jit options program)

type BaselineV4LazyCompileMetrics = {
    Count: int64
    Ticks: int64
    ShapeCountDelta: int64
    ShapeTransitionDelta: int64
}

let mutable private baselineV4LazyCompileCount = 0L
let mutable private baselineV4LazyCompileTicks = 0L
let mutable private baselineV4LazyShapeCountDelta = 0L
let mutable private baselineV4LazyShapeTransitionDelta = 0L

let readBaselineV4LazyCompileMetrics () =
    { Count = System.Threading.Interlocked.Read(&baselineV4LazyCompileCount)
      Ticks = System.Threading.Interlocked.Read(&baselineV4LazyCompileTicks)
      ShapeCountDelta = System.Threading.Interlocked.Read(&baselineV4LazyShapeCountDelta)
      ShapeTransitionDelta = System.Threading.Interlocked.Read(&baselineV4LazyShapeTransitionDelta) }

let lazyCompileTicksToMs ticks =
    ticks * 1000L / Stopwatch.Frequency

let private baselineV4LazyCompile (ftIdx: int32) =
    let idx = int ftIdx
    drainCompletedPageTiers ()
    try
        lock compileLock (fun () ->
            match pendingLazyFunctions.TryGetValue idx with
            | false, _ -> ()
            | true, pending ->
                Js.Runtime.Heap.syncWithJitAllocPtr
                    (Js.Runtime.Context.readCtx (int Js.Runtime.Context.ContextOffsets.AllocPtr))
                let shapeCountBefore =
                    Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.ShapeCount)
                let shapeTransitionBefore =
                    Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.ShapeTransitionCount)
                let startShapeCounter =
                    pending.LazyShapeRegistry
                    |> Option.map (fun registry ->
                        let currentShapeCount =
                            Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.ShapeCount)
                        registry.SyncCounter(currentShapeCount)
                        registry.NextCounter)

                let childLazyStubs = ResizeArray<string * int>()
                let sw = Stopwatch.StartNew()
                let detail = if profileLazyBodies then Some { Prepared = 0L; Emitted = 0L; CodeBytes = 0 } else None
                let started = if profileLazyBodies then Stopwatch.GetTimestamp() else 0L
                compileFunctionBodyIntoSlot
                    pending.LazyJit
                    None
                    detail
                    pending.LazyShapeRegistry
                    pending.LazySyncShapeTable
                    (Some childLazyStubs)
                    pending.LazyDeferFunctionBodies
                    idx
                    pending.Fn
                    pending.LazyLayout
                    false
                |> runEmitTask
                let published = if profileLazyBodies then Stopwatch.GetTimestamp() else 0L

                match pending.LazyShapeRegistry, pending.LazySyncShapeTable, startShapeCounter with
                | Some registry, Some sync, Some start when registry.NextCounter <> start -> sync registry
                | _ -> ()
                let shapeCountAfter =
                    Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.ShapeCount)
                let shapeTransitionAfter =
                    Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.ShapeTransitionCount)
                let stubs = if profileLazyBodies then Stopwatch.GetTimestamp() else 0L
                installLazyStubsImpl pending.LazyJit childLazyStubs
                pendingLazyFunctions.Remove idx |> ignore
                let activationCounterAddr = Js.Runtime.FuncTable.activationCountAddress()
#if !RJS_COMPILER_WORKER
                Marshal.WriteInt64(activationCounterAddr, Marshal.ReadInt64(activationCounterAddr) + 1L)
#else
                ignore activationCounterAddr
#endif
                let newAllocPtr = Js.Runtime.Heap.get().FreePtr()
                Js.Runtime.Context.writeCtx (int Js.Runtime.Context.ContextOffsets.AllocPtr) newAllocPtr
                forceMinorGcInLazyCallbackForTesting ()
                System.Threading.Interlocked.Increment(&baselineV4LazyCompileCount) |> ignore
                System.Threading.Interlocked.Add(&baselineV4LazyCompileTicks, sw.ElapsedTicks) |> ignore
                System.Threading.Interlocked.Add(&baselineV4LazyShapeCountDelta, shapeCountAfter - shapeCountBefore) |> ignore
                System.Threading.Interlocked.Add(&baselineV4LazyShapeTransitionDelta, shapeTransitionAfter - shapeTransitionBefore) |> ignore
                match detail with
                | Some p ->
                    let finished = Stopwatch.GetTimestamp()
                    eprintfn "[lazy-body] at=%d ft=%d span=%d bytes=%d children=%d prepare=%d emit=%d publish=%d sync=%d installAndFinish=%d"
                        started idx (pending.Fn.SourceEnd - pending.Fn.SourceStart) p.CodeBytes childLazyStubs.Count
                        (p.Prepared - started) (p.Emitted - p.Prepared) (published - p.Emitted) (stubs - published) (finished - stubs)
                | None -> ())
    with ex ->
        eprintfn "[baseline-v4-lazy] fatal ftIdx=%d: %s" idx (ex.ToString())
        System.Environment.FailFast(sprintf "BaselineV4 lazy compile failed for ftIdx=%d" idx, ex)

let private ensureBaselineV4LazyCompileDelegate () =
    if obj.ReferenceEquals(baselineV4LazyCompileDelegate, null) then
        baselineV4LazyCompileDelegate <- BaselineV4LazyCompileDelegate(baselineV4LazyCompile)
        baselineV4LazyCompileHandle <-
            Some(System.Runtime.InteropServices.GCHandle.Alloc(baselineV4LazyCompileDelegate))
    baselineV4LazyCompileDelegate

/// Import slot of the lazy-compile callback (Js.Asm.Memory.ImportSlots).
let baselineLazyCompileImportKey = "baseline:lazy_compile"

/// This process's entry point of the lazy-compile callback.
let baselineLazyCompileCallbackPtr () : int64 =
#if RJS_COMPILER_WORKER
    0L
#else
    int64 (Marshal.GetFunctionPointerForDelegate(ensureBaselineV4LazyCompileDelegate()))
#endif

let private compileBaselineV4LazyStubs (jit: JitCompiler) (deferrableIndices: ResizeArray<string * int>) =
    let entries =
        deferrableIndices
        |> Seq.distinctBy snd
        |> Seq.filter (fun (_, ftIdx) -> pendingLazyFunctions.ContainsKey ftIdx)
        |> Seq.sortBy snd
        |> Seq.toList
    if not entries.IsEmpty then
        // Stub per function: R11 = ftIdx, jump to the shared body. The shared body
        // is entered as the function itself (caller-pushed arguments above the
        // frame), saves what the JIT convention preserves, calls the native
        // lazy-compile callback (Abi.arg 0 = ftIdx) and tail-jumps to the code it
        // installed in the function table.
        let buf = B4Asm.Word(false)
        let stubPositions = Dictionary<int, int>()
        let stubJumps = ResizeArray<Site>()
        for _, ftIdx in entries do
            let stubPos = buf.Position
            stubPositions.[ftIdx] <- stubPos
            buf.MovImm32(Reg.R11, uint32 ftIdx)
            stubJumps.Add(buf.Jump())

        let sharedBodyPos = buf.Position
        buf.PatchAllTo(stubJumps, sharedBodyPos)

        let saved = [ Reg.R3; allocPtr; evalSp; heapBase; Reg.R15 ]
        buf.EnterFrame()
        buf.Mode <- BodyFrame
        buf.Push saved
        buf.Mov(Reg.R15, Reg.R11)
        // The compile callback is a call that can collect (and it allocates): the
        // allocation pointer goes to the context before it and is read back after
        // it. Restoring the saved R12 instead left the first-called function
        // allocating at the pre-collection address, in the evacuated semispace.
        buf.Store(heapBase, allocPtrDisp, allocPtr)
        emitPushJsArgsRootFrame buf
        // Entered from any caller: align explicitly for the native call.
        buf.Mov(Reg.R3, Reg.SP)
        buf.Emit(buf.Masm.AlignSp())
        buf.Mov32(Abi.arg 0, Reg.R15)
        buf.MovImm(Reg.R11, Js.Asm.Memory.ImportSlots.bind baselineLazyCompileImportKey (baselineLazyCompileCallbackPtr ()))
        buf.Load(Reg.R11, Reg.R11, 0)
        buf.CallReg(Reg.R11)
        buf.Mov(Reg.SP, Reg.R3)
        emitPopRootDescriptor buf
        buf.Mov32(Reg.R0, Reg.R15)
        buf.Pop saved
        buf.Load(allocPtr, heapBase, allocPtrDisp)
        buf.LeaveFrame()
        buf.Mode <- LeafWord
        buf.Shl(Reg.R0, 3)
        buf.MovImm(Reg.R1, int64 ((uint64 (Js.Runtime.FuncTable.baseAddress()))))
        buf.AddR(Reg.R0, Reg.R1)
        buf.Load(Reg.R0, Reg.R0, 0)
        // Guard the runtime-loaded jump target: an unpopulated/garbage func-table
        // entry must die HERE (a trap at a perf-mapped address) rather than as an
        // anonymous jump to 0/3. Real code addresses are far above 64KB.
        buf.TrapUnless(C.cmpI GeU Reg.R0 0x10000)
        buf.JumpReg(Reg.R0)

        let code = buf.ToArray()
        let codeBase = jit.WriteCodeWithSites(code, buf.ExternalSites)
        match recordCodeBlockForPerfMap with
        | Some sink ->
            let perfLabels =
                [ yield "b4_lazy_stub_shared", sharedBodyPos
                  for KeyValue(ftIdx, stubPos) in stubPositions do
                      yield sprintf "b4_lazy_stub_ft%d" ftIdx, stubPos ]
                |> Map.ofList
            sink (int64 codeBase) code.Length perfLabels
        | None -> ()
        for _, ftIdx in entries do
            let stubAddr = int64 codeBase + int64 stubPositions.[ftIdx]
            Js.Runtime.FuncTable.patch ftIdx stubAddr

do installLazyStubsImpl <- compileBaselineV4LazyStubs

let compileProgram (jit: JitCompiler) (program: Program) : CompileResult =
    compileProgramWithOptions jit defaultCompileOptions program
