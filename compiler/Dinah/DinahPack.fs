/// Dinah language pack (`Js.IR.Backend.LanguagePack`).
///
/// Provides Dinah's target-neutral inline primitives (emitted strictly through
/// `Masm`, zero raw x64/arm64 bytes):
///   * `dinah_pic_probe`  — 4-way shape-directed inline method cache with inline
///                          proxy-hop forwarding and cold non-allocating miss call.
///   * `dinah_pic_recv`   — load effective receiver saved by `dinah_pic_probe`.
///   * `dinah_pic_env`    — load layer env vector saved by `dinah_pic_probe`.
///   * `dinah_pic_status` — load miss status saved by `dinah_pic_probe`.
///   * `dinah_is_truthy`  — Scheme truthiness (`v <> Tag.False`), fusable branch.
///   * `dinah_load_exn`   — load and clear `Context.ExceptionValue` inside catch.
///   * `dinah_intern_extend_shape` — non-allocating composition-trie shape intern.
module Dinah.Pack

open Js.IR
open Js.IR.LowIR
open Js.IR.BuiltinMetadata
open Js.IR.LowCodeGen
open Js.Asm
open Js.Asm.Machine
open Js.Asm.BackendInterface
open Js.Asm.StructuredAsm
open Dinah.Layout

let private rRes = Reg.R0
let private rS1 = Reg.R1
let private rS2 = Reg.R2
let private borrowA = Reg.R3
let private borrowB = Reg.R15
let private heapBase = JitConvention.heapBase

let private ins (bytes: byte[]) = Instr bytes

let private local (build: Masm.Asm -> unit) =
    let a = Masm.Asm()
    build a
    a.CheckResolved()
    Instr(a.Buffer.ToArray())

// Builtin names
let picProbeBuiltinName = "dinah_pic_probe"
let picRecvBuiltinName = "dinah_pic_recv"
let picEnvBuiltinName = "dinah_pic_env"
let picStatusBuiltinName = "dinah_pic_status"
let isTruthyBuiltinName = "dinah_is_truthy"
let loadExnBuiltinName = "dinah_load_exn"
let internExtendShapeBuiltinName = "dinah_intern_extend_shape"
let resolveSlowBuiltinName = "dinah_resolve_slow"
let dynCallBuiltinName = "dinah_dyn_call"
let picProbeAotBuiltinName = "dinah_pic_probe_aot"
let internExtendShapeAotBuiltinName = "dinah_intern_extend_shape_aot"
let resolveSlowAotBuiltinName = "dinah_resolve_slow_aot"

/// `dinah_is_truthy(v)` — Scheme truthiness: ONLY `ValFalse` (4L) is falsy.
let private emitIsTruthyCompare ctx = function
    | [ value ] ->
        Some (loadAtomTo ctx value rRes, CCmp(Ne, W64, rRes, Imm ValFalse))
    | _ -> invalidOp "Invalid dinah_is_truthy operands"

let private emitIsTruthy (args: InlineEmitArgs) =
    emitIsTruthyCompare args.Ctx args.Args
    |> Option.map (fun (code, cond) -> seqList [ code; ins (Masm.setCond cond rRes) ])

let private isTruthyInline : InlineBuiltin =
    { Name = isTruthyBuiltinName
      IsPrefix = false
      Emit = emitIsTruthy
      EmitEffectOnly = emitIsTruthy
      EmitBranch = emitIsTruthyCompare
      IsInlineOnly = (function [ _ ] -> true | _ -> false)
      ReturnsScalarBool = true
      AsciiPredicate = None
      StringLitPredicate = None
      NeverSafepoints = true
      Allocates = false
      CallSafepoint = (fun _ _ -> Some false) }

/// Load effective receiver saved by immediately preceding `dinah_pic_probe`.
let private picRecvInline : InlineBuiltin =
    let emit _ = Some (ins (Masm.load W64 false rRes (Mem.at heapBase PicRecvContextDisp)))
    { Name = picRecvBuiltinName
      IsPrefix = false
      Emit = emit
      EmitEffectOnly = emit
      EmitBranch = (fun _ _ -> None)
      IsInlineOnly = (function [] -> true | _ -> false)
      ReturnsScalarBool = false
      AsciiPredicate = None
      StringLitPredicate = None
      NeverSafepoints = true
      Allocates = false
      CallSafepoint = (fun _ _ -> Some false) }

/// Load layer env vector saved by immediately preceding `dinah_pic_probe`.
let private picEnvInline : InlineBuiltin =
    let emit _ = Some (ins (Masm.load W64 false rRes (Mem.at heapBase PicEnvContextDisp)))
    { Name = picEnvBuiltinName
      IsPrefix = false
      Emit = emit
      EmitEffectOnly = emit
      EmitBranch = (fun _ _ -> None)
      IsInlineOnly = (function [] -> true | _ -> false)
      ReturnsScalarBool = false
      AsciiPredicate = None
      StringLitPredicate = None
      NeverSafepoints = true
      Allocates = false
      CallSafepoint = (fun _ _ -> Some false) }

/// Load miss status code saved by immediately preceding `dinah_pic_probe`.
let private picStatusInline : InlineBuiltin =
    let emit _ = Some (ins (Masm.load W64 false rRes (Mem.at heapBase PicStatusContextDisp)))
    { Name = picStatusBuiltinName
      IsPrefix = false
      Emit = emit
      EmitEffectOnly = emit
      EmitBranch = (fun _ _ -> None)
      IsInlineOnly = (function [] -> true | _ -> false)
      ReturnsScalarBool = false
      AsciiPredicate = None
      StringLitPredicate = None
      NeverSafepoints = true
      Allocates = false
      CallSafepoint = (fun _ _ -> Some false) }

/// Load and clear `Context.ExceptionValue` inside a catch handler.
let private loadExnInline : InlineBuiltin =
    let emit _ =
        Some (seqList [
            ins (Masm.load W64 false rRes (Mem.at heapBase PicExceptionValueDisp))
            ins (Masm.movImm W64 rS1 0L)
            ins (Masm.store W64 (Mem.at heapBase PicExceptionValueDisp) rS1)
        ])
    { Name = loadExnBuiltinName
      IsPrefix = false
      Emit = emit
      EmitEffectOnly = emit
      EmitBranch = (fun _ _ -> None)
      IsInlineOnly = (function [] -> true | _ -> false)
      ReturnsScalarBool = false
      AsciiPredicate = None
      StringLitPredicate = None
      NeverSafepoints = true
      Allocates = false
      CallSafepoint = (fun _ _ -> Some false) }

/// Helper: call a non-allocating native Cdecl callback with `argCount` values.
/// `R11` is never in `Abi.Args` on x64-sysv, x64-win64, or arm64.
let private callTargetReg = Reg.R11

/// `dinah_pic_probe(recv, picSiteAddr, selectorId, arityFlags, missCallbackAddr)`
///
/// Registers during fast-path probe:
///   borrowA (R3)  = current receiver (updated in place on proxy hops)
///   borrowB (R15) = picSiteAddr (pointer to 72-byte 4-way PIC slot)
///   rRes    (R0)  = classified shapeId (32-bit), then returned entryAddr (or 0 on slow/err)
///   rS1     (R1)  = scratch (header, tag, way shapeId, offsetFlags)
///   rS2     (R2)  = proxy hop counter (guarded at 64 hops)
let private emitPicProbe (args: InlineEmitArgs) =
    match args.Args with
    | [ recvAtom; Lit picSiteAddr; Lit selectorId; Lit arityFlags; Lit missCbAddr ] ->
        let saved =
            defaultArg args.CallerSavedRegs [ Reg.R8; Reg.R9; Reg.R10; Reg.R11; Reg.R6; Reg.R7; Reg.R13 ]
            |> List.filter (fun r -> r <> rRes && r <> rS1 && r <> rS2 && r <> borrowA && r <> borrowB)
        let shadow = Abi.shadowSpace ()
        Some (seqList [
            ins (Masm.push [ borrowA; borrowB ])
            loadAtomTo args.Ctx recvAtom rRes
            ins (Masm.mov W64 borrowA rRes)
            ins (Masm.movImm W64 borrowB picSiteAddr)
            ins (Masm.movImm W32 rS2 0L)
            local (fun a ->
                let classify = a.NewLabel()
                let isHeap = a.NewLabel()
                let isBool = a.NewLabel()
                let isNull = a.NewLabel()
                let isInt = a.NewLabel()
                let isStr = a.NewLabel()
                let isObj = a.NewLabel()
                let probe = a.NewLabel()
                let slowUnknown = a.NewLabel()
                let doMiss = a.NewLabel()
                let proxyHop = a.NewLabel()
                let hitSlow = a.NewLabel()
                let finishFail = a.NewLabel()
                let doneLbl = a.NewLabel()
                let wayHits = Array.init PicWays (fun _ -> a.NewLabel())

                // ---- 1. Classify current receiver (in borrowA) -> shapeId in rRes ----
                a.Bind classify
                a.Emit(Masm.mov W32 borrowA borrowA)
                a.Emit(Masm.alu And W32 rS1 borrowA (Imm 7L))
                a.Branch(CCmp(Eq, W32, rS1, Imm 1L), isInt)
                a.Branch(CTest(false, W32, rS1, Rg rS1), isBool)
                a.Branch(CTest(false, W32, borrowA, Rg borrowA), isHeap)
                a.Jump slowUnknown

                a.Bind isBool
                a.Emit(Masm.movImm W32 rRes (int64 ShapeBool))
                a.Branch(CCmp(Eq, W32, borrowA, Imm ValTrue), probe)
                a.Branch(CCmp(Eq, W32, borrowA, Imm ValFalse), probe)
                a.Jump isNull

                a.Bind isNull
                a.Emit(Masm.movImm W32 rRes (int64 ShapeNull))
                a.Branch(CCmp(Eq, W32, borrowA, Imm ValNull), probe)
                a.Branch(CCmp(Eq, W32, borrowA, Imm ValVoid), probe)
                a.Jump slowUnknown

                a.Bind isInt
                a.Emit(Masm.movImm W32 rRes (int64 ShapeInt))
                a.Jump probe

                a.Bind isHeap
                a.Emit(Masm.load W32 false rS1 (Mem.idx heapBase borrowA 1 0))
                a.Branch(CCmp(Eq, W32, rS1, Imm (int64 BigIntHeader)), isInt)
                a.Emit(Masm.alu And W32 rS1 rS1 (Imm 0xFFL))
                a.Branch(CCmp(Eq, W32, rS1, Imm StringTag), isStr)
                a.Branch(CCmp(Eq, W32, rS1, Imm SlotsBlockTag), isObj)
                a.Jump slowUnknown

                a.Bind isStr
                a.Emit(Masm.movImm W32 rRes (int64 ShapeString))
                a.Jump probe

                a.Bind isObj
                a.Emit(Masm.load W32 false rRes (Mem.idx heapBase borrowA 1 ObjShapeIdOffset))
                a.Emit(Masm.alu Shr W32 rRes rRes (Imm 3L))
                // Fall through to probe

                // ---- 2. Probe 4 ways of PIC at [borrowB + 8 + 16*w] ----
                a.Bind probe
                for w = 0 to PicWays - 1 do
                    let off = PicWaysOffset + w * PicWaySize
                    a.Emit(Masm.load W32 false rS1 (Mem.at borrowB off))
                    a.Branch(CCmp(Eq, W32, rS1, Rg rRes), wayHits.[w])
                a.Jump doMiss

                // ---- 3. Way hit handlers ----
                for w = 0 to PicWays - 1 do
                    let off = PicWaysOffset + w * PicWaySize
                    let notVirtual = a.NewLabel()
                    let afterEnvLoad = a.NewLabel()
                    a.Bind wayHits.[w]
                    a.Emit(Masm.load W32 false rS1 (Mem.at borrowB (off + 4)))
                    a.Branch(CTest(false, W32, rS1, Imm (int64 PicWayProxyBit)), proxyHop)
                    a.Branch(CTest(false, W32, rS1, Imm (int64 PicWaySlowBit)), hitSlow)
                    // Virtual/immediate shapes (ShapeInt..ShapeNull) have no SlotsBlock env vector.
                    a.Branch(CCmp(GtU, W32, rRes, Imm (int64 ShapeNull)), notVirtual)
                    a.Emit(Masm.movImm W64 rS1 ValNull)
                    a.Jump afterEnvLoad
                    a.Bind notVirtual
                    a.Emit(Masm.alu Add W64 rS1 heapBase (Rg rS1))
                    a.Emit(Masm.load W32 false rS1 (Mem.idx rS1 borrowA 1 0))
                    a.Bind afterEnvLoad
                    a.Emit(Masm.store W64 (Mem.at heapBase PicRecvContextDisp) borrowA)
                    a.Emit(Masm.store W64 (Mem.at heapBase PicEnvContextDisp) rS1)
                    a.Emit(Masm.load W64 false rRes (Mem.at borrowB (off + 8)))
                    a.Jump doneLbl

                // ---- 4. Proxy hop: swap receiver in borrowA and re-probe same PIC ----
                a.Bind proxyHop
                a.Emit(Masm.alu Add W32 rS2 rS2 (Imm 1L))
                a.Branch(CCmp(GtU, W32, rS2, Imm 64L), slowUnknown)
                a.Emit(Masm.alu And W32 rS1 rS1 (Imm (int64 PicWayOffsetMask)))
                a.Emit(Masm.alu Add W64 rS1 heapBase (Rg rS1))
                a.Emit(Masm.load W32 false borrowA (Mem.idx rS1 borrowA 1 0))
                a.Jump classify

                // ---- 5. Cached slow path (rest param / fallback / interceptor) ----
                a.Bind hitSlow
                a.Emit(Masm.store W64 (Mem.at heapBase PicRecvContextDisp) borrowA)
                a.Emit(Masm.movImm W64 rS1 PicMissSlow)
                a.Emit(Masm.store W64 (Mem.at heapBase PicStatusContextDisp) rS1)
                a.Emit(Masm.movImm W64 rRes 0L)
                a.Jump doneLbl

                // ---- 6. Cold miss: call non-allocating native missCb(shapeId, picSite, selId, arityFlags) ----
                a.Bind doMiss
                let pushed = saved @ [ borrowA; borrowB; rS2 ]
                a.Emit(Masm.push pushed)
                // Save shapeId in rS1? No, Abi.arg 1 might be rS1 on some ABI; stage args directly.
                // Abi.arg 0: shapeId (rRes), Abi.arg 1: picSite (borrowB),
                // Abi.arg 2: selId (imm), Abi.arg 3: arityFlags (imm).
                // On x64-sysv/win64/arm64, neither borrowB nor rRes collides with Abi.arg 0..3 as overwritten source.
                a.Emit(Masm.mov W64 (Abi.arg 0) rRes)
                a.Emit(Masm.mov W64 (Abi.arg 1) borrowB)
                a.Emit(Masm.movImm W64 (Abi.arg 2) selectorId)
                a.Emit(Masm.movImm W64 (Abi.arg 3) arityFlags)
                a.Emit(Masm.movImm W64 callTargetReg missCbAddr)
                a.Emit(Masm.mov W64 borrowA Reg.SP)
                a.Emit(Masm.alignSp ())
                if shadow > 0 then a.Emit(Masm.adjustSp (-shadow))
                a.Emit(Masm.callReg callTargetReg)
                a.Emit(Masm.mov W64 Reg.SP borrowA)
                if Abi.ret () <> rRes then a.Emit(Masm.mov W64 rRes (Abi.ret ()))
                a.Emit(Masm.pop pushed)
                // If missCb filled a normal/proxy way (return == 0), re-classify & retry PIC.
                a.Branch(CTest(true, W64, rRes, Rg rRes), classify)
                a.Jump finishFail

                a.Bind slowUnknown
                a.Emit(Masm.movImm W64 rRes PicMissNotFound)

                a.Bind finishFail
                a.Emit(Masm.store W64 (Mem.at heapBase PicRecvContextDisp) borrowA)
                a.Emit(Masm.store W64 (Mem.at heapBase PicStatusContextDisp) rRes)
                a.Emit(Masm.movImm W64 rRes 0L)

                a.Bind doneLbl)
            ins (Masm.pop [ borrowA; borrowB ])
        ])
    | _ -> invalidOp "Invalid dinah_pic_probe operands"

let private picProbeInline : InlineBuiltin =
    { Name = picProbeBuiltinName
      IsPrefix = false
      Emit = emitPicProbe
      EmitEffectOnly = emitPicProbe
      EmitBranch = (fun _ _ -> None)
      IsInlineOnly = (function [ _; Lit _; Lit _; Lit _; Lit _ ] -> true | _ -> false)
      ReturnsScalarBool = false
      AsciiPredicate = None
      StringLitPredicate = None
      NeverSafepoints = true
      Allocates = false
      CallSafepoint = (fun _ _ -> Some false) }

/// `dinah_intern_extend_shape(templateId, parentsRef, callbackAddr)` -> mkSmi derivedShapeId
let private emitInternExtendShape (args: InlineEmitArgs) =
    match args.Args with
    | [ Lit templateId; parentsAtom; Lit cbAddr ] ->
        let saved =
            defaultArg args.CallerSavedRegs [ Reg.R8; Reg.R9; Reg.R10; Reg.R11; Reg.R6; Reg.R7; Reg.R13 ]
            |> List.filter (fun r -> r <> rRes && r <> borrowA)
        let pushed = saved @ [ borrowA ]
        let shadow = Abi.shadowSpace ()
        Some (seqList [
            ins (Masm.push pushed)
            loadAtomTo args.Ctx parentsAtom rRes
            ins (Masm.mov W64 (Abi.arg 0) heapBase)
            ins (Masm.movImm W64 (Abi.arg 1) templateId)
            ins (Masm.mov W64 (Abi.arg 2) rRes)
            ins (Masm.movImm W64 callTargetReg cbAddr)
            ins (Masm.mov W64 borrowA Reg.SP)
            ins (Masm.alignSp ())
            if shadow > 0 then ins (Masm.adjustSp (-shadow))
            ins (Masm.callReg callTargetReg)
            ins (Masm.mov W64 Reg.SP borrowA)
            if Abi.ret () <> rRes then ins (Masm.mov W64 rRes (Abi.ret ()))
            ins (Masm.pop pushed)
        ])
    | _ -> invalidOp "Invalid dinah_intern_extend_shape operands"

let private internExtendShapeInline : InlineBuiltin =
    { Name = internExtendShapeBuiltinName
      IsPrefix = false
      Emit = emitInternExtendShape
      EmitEffectOnly = emitInternExtendShape
      EmitBranch = (fun _ _ -> None)
      IsInlineOnly = (function [ Lit _; _; Lit _ ] -> true | _ -> false)
      ReturnsScalarBool = false
      AsciiPredicate = None
      StringLitPredicate = None
      NeverSafepoints = true
      Allocates = false
      CallSafepoint = (fun _ _ -> Some false) }

/// `dinah_resolve_slow(recv, selId, arityFlags, outPtr, callbackAddr)` -> kind (1=method, 2=interceptor, 3=fallback, <0=err)
let private emitResolveSlow (args: InlineEmitArgs) =
    match args.Args with
    | [ recvAtom; selAtom; arityAtom; Lit outPtr; Lit cbAddr ] ->
        let saved =
            defaultArg args.CallerSavedRegs [ Reg.R8; Reg.R9; Reg.R10; Reg.R11; Reg.R6; Reg.R7; Reg.R13 ]
            |> List.filter (fun r -> r <> rRes && r <> borrowA)
        let pushed = saved @ [ borrowA ]
        let staging = Abi.roundStack 24
        let shadow = Abi.shadowSpace ()
        Some (seqList [
            ins (Masm.push pushed)
            ins (Masm.adjustSp (-staging))
            loadAtomTo args.Ctx recvAtom rRes
            ins (Masm.store W64 (Mem.at Reg.SP 0) rRes)
            loadAtomTo args.Ctx selAtom rRes
            ins (Masm.store W64 (Mem.at Reg.SP 8) rRes)
            loadAtomTo args.Ctx arityAtom rRes
            ins (Masm.store W64 (Mem.at Reg.SP 16) rRes)
            ins (Masm.mov W64 (Abi.arg 0) heapBase)
            ins (Masm.load W64 false (Abi.arg 1) (Mem.at Reg.SP 0))
            ins (Masm.load W64 false (Abi.arg 2) (Mem.at Reg.SP 8))
            ins (Masm.load W64 false (Abi.arg 3) (Mem.at Reg.SP 16))
            // Pass outPtr as 5th arg (Abi.arg 4 on SysV/Arm64; stack on Win64).
            ins (Masm.adjustSp staging)
            ins (Masm.mov W64 borrowA Reg.SP)
            ins (Masm.alignSp ())
            if shadow > 0 then ins (Masm.adjustSp (-shadow))
            ins (Masm.movImm W64 (Abi.arg 4) outPtr)
            ins (Masm.movImm W64 callTargetReg cbAddr)
            ins (Masm.callReg callTargetReg)
            ins (Masm.mov W64 Reg.SP borrowA)
            if Abi.ret () <> rRes then ins (Masm.mov W64 rRes (Abi.ret ()))
            ins (Masm.pop pushed)
        ])
    | _ -> invalidOp "Invalid dinah_resolve_slow operands"

let private resolveSlowInline : InlineBuiltin =
    { Name = resolveSlowBuiltinName
      IsPrefix = false
      Emit = emitResolveSlow
      EmitEffectOnly = emitResolveSlow
      EmitBranch = (fun _ _ -> None)
      IsInlineOnly = (function [ _; _; _; Lit _; Lit _ ] -> true | _ -> false)
      ReturnsScalarBool = false
      AsciiPredicate = None
      StringLitPredicate = None
      NeverSafepoints = true
      Allocates = false
      CallSafepoint = (fun _ _ -> Some false) }

// ============================================================================
// AOT dynamic-RBO variants (1-arg `reqPtr` SysV callback ABI matching `fsharpEntry1`)
// ============================================================================

/// `dinah_pic_probe_aot(recvAtom, picBaseAtom, modCtxAtom, missCbAtom, Lit picIndex, Lit localSelId, Lit arityFlags)`
let private emitPicProbeAot (args: InlineEmitArgs) =
    match args.Args with
    | [ recvAtom; picBaseAtom; modCtxAtom; missCbAtom; Lit picIndex; Lit localSelId; Lit arityFlags ] ->
        let saved =
            defaultArg args.CallerSavedRegs [ Reg.R8; Reg.R9; Reg.R10; Reg.R11; Reg.R6; Reg.R7; Reg.R13 ]
            |> List.filter (fun r -> r <> rRes && r <> rS1 && r <> rS2 && r <> borrowA && r <> borrowB)
        let shadow = Abi.shadowSpace ()
        let reqBytes = Abi.roundStack 48
        let picOff = picIndex * int64 PicSlotSize
        Some (seqList [
            ins (Masm.push [ borrowA; borrowB ])
            // Stage picBase, modCtx, missCb, recv in a small frame below SP (SP-aligned later).
            ins (Masm.adjustSp -32)
            loadAtomTo args.Ctx modCtxAtom rRes
            ins (Masm.store W64 (Mem.at Reg.SP 0) rRes)
            loadAtomTo args.Ctx missCbAtom rRes
            ins (Masm.store W64 (Mem.at Reg.SP 8) rRes)
            loadAtomTo args.Ctx picBaseAtom borrowB
            if picOff <> 0L then
                ins (Masm.alu Add W64 borrowB borrowB (Imm picOff))
            loadAtomTo args.Ctx recvAtom borrowA
            ins (Masm.movImm W32 rS2 0L)
            local (fun a ->
                let classify = a.NewLabel()
                let isHeap = a.NewLabel()
                let isBool = a.NewLabel()
                let isNull = a.NewLabel()
                let isInt = a.NewLabel()
                let isStr = a.NewLabel()
                let isObj = a.NewLabel()
                let probe = a.NewLabel()
                let slowUnknown = a.NewLabel()
                let doMiss = a.NewLabel()
                let proxyHop = a.NewLabel()
                let hitSlow = a.NewLabel()
                let finishFail = a.NewLabel()
                let doneLbl = a.NewLabel()
                let wayHits = Array.init PicWays (fun _ -> a.NewLabel())

                a.Bind classify
                a.Emit(Masm.mov W32 borrowA borrowA)
                a.Emit(Masm.alu And W32 rS1 borrowA (Imm 7L))
                a.Branch(CCmp(Eq, W32, rS1, Imm 1L), isInt)
                a.Branch(CTest(false, W32, rS1, Rg rS1), isBool)
                a.Branch(CTest(false, W32, borrowA, Rg borrowA), isHeap)
                a.Jump slowUnknown

                a.Bind isBool
                a.Emit(Masm.movImm W32 rRes (int64 ShapeBool))
                a.Branch(CCmp(Eq, W32, borrowA, Imm ValTrue), probe)
                a.Branch(CCmp(Eq, W32, borrowA, Imm ValFalse), probe)
                a.Jump isNull

                a.Bind isNull
                a.Emit(Masm.movImm W32 rRes (int64 ShapeNull))
                a.Branch(CCmp(Eq, W32, borrowA, Imm ValNull), probe)
                a.Branch(CCmp(Eq, W32, borrowA, Imm ValVoid), probe)
                a.Jump slowUnknown

                a.Bind isInt
                a.Emit(Masm.movImm W32 rRes (int64 ShapeInt))
                a.Jump probe

                a.Bind isHeap
                a.Emit(Masm.load W32 false rS1 (Mem.idx heapBase borrowA 1 0))
                a.Branch(CCmp(Eq, W32, rS1, Imm (int64 BigIntHeader)), isInt)
                a.Emit(Masm.alu And W32 rS1 rS1 (Imm 0xFFL))
                a.Branch(CCmp(Eq, W32, rS1, Imm StringTag), isStr)
                a.Branch(CCmp(Eq, W32, rS1, Imm SlotsBlockTag), isObj)
                a.Jump slowUnknown

                a.Bind isStr
                a.Emit(Masm.movImm W32 rRes (int64 ShapeString))
                a.Jump probe

                a.Bind isObj
                a.Emit(Masm.load W32 false rRes (Mem.idx heapBase borrowA 1 ObjShapeIdOffset))
                a.Emit(Masm.alu Shr W32 rRes rRes (Imm 3L))

                a.Bind probe
                for w = 0 to PicWays - 1 do
                    let off = PicWaysOffset + w * PicWaySize
                    a.Emit(Masm.load W32 false rS1 (Mem.at borrowB off))
                    a.Branch(CCmp(Eq, W32, rS1, Rg rRes), wayHits.[w])
                a.Jump doMiss

                for w = 0 to PicWays - 1 do
                    let off = PicWaysOffset + w * PicWaySize
                    let notVirtual = a.NewLabel()
                    let afterEnvLoad = a.NewLabel()
                    a.Bind wayHits.[w]
                    a.Emit(Masm.load W32 false rS1 (Mem.at borrowB (off + 4)))
                    a.Branch(CTest(false, W32, rS1, Imm (int64 PicWayProxyBit)), proxyHop)
                    a.Branch(CTest(false, W32, rS1, Imm (int64 PicWaySlowBit)), hitSlow)
                    a.Branch(CCmp(GtU, W32, rRes, Imm (int64 ShapeNull)), notVirtual)
                    a.Emit(Masm.movImm W64 rS1 ValNull)
                    a.Jump afterEnvLoad
                    a.Bind notVirtual
                    a.Emit(Masm.alu Add W64 rS1 heapBase (Rg rS1))
                    a.Emit(Masm.load W32 false rS1 (Mem.idx rS1 borrowA 1 0))
                    a.Bind afterEnvLoad
                    a.Emit(Masm.store W64 (Mem.at heapBase PicRecvContextDisp) borrowA)
                    a.Emit(Masm.store W64 (Mem.at heapBase PicEnvContextDisp) rS1)
                    a.Emit(Masm.load W64 false rRes (Mem.at borrowB (off + 8)))
                    a.Jump doneLbl

                a.Bind proxyHop
                a.Emit(Masm.alu Add W32 rS2 rS2 (Imm 1L))
                a.Branch(CCmp(GtU, W32, rS2, Imm 64L), slowUnknown)
                a.Emit(Masm.alu And W32 rS1 rS1 (Imm (int64 PicWayOffsetMask)))
                a.Emit(Masm.alu Add W64 rS1 heapBase (Rg rS1))
                a.Emit(Masm.load W32 false borrowA (Mem.idx rS1 borrowA 1 0))
                a.Jump classify

                a.Bind hitSlow
                a.Emit(Masm.store W64 (Mem.at heapBase PicRecvContextDisp) borrowA)
                a.Emit(Masm.movImm W64 rS1 PicMissSlow)
                a.Emit(Masm.store W64 (Mem.at heapBase PicStatusContextDisp) rS1)
                a.Emit(Masm.movImm W64 rRes 0L)
                a.Jump doneLbl

                // Cold miss: call missCb(reqPtr) where req = { modCtx, shapeId, picSitePtr, localSelId, arityFlags }
                a.Bind doMiss
                let pushed = saved @ [ borrowA; borrowB; rS2 ]
                let pushedBytes = Abi.pushSize pushed.Length
                a.Emit(Masm.push pushed)
                a.Emit(Masm.adjustSp (-reqBytes))
                a.Emit(Masm.load W64 false rS1 (Mem.at Reg.SP (reqBytes + pushedBytes)))
                a.Emit(Masm.store W64 (Mem.at Reg.SP 0) rS1)
                a.Emit(Masm.store W64 (Mem.at Reg.SP 8) rRes)
                a.Emit(Masm.store W64 (Mem.at Reg.SP 16) borrowB)
                a.Emit(Masm.movImm W64 rS1 localSelId)
                a.Emit(Masm.store W64 (Mem.at Reg.SP 24) rS1)
                a.Emit(Masm.movImm W64 rS1 arityFlags)
                a.Emit(Masm.store W64 (Mem.at Reg.SP 32) rS1)
                a.Emit(Masm.load W64 false callTargetReg (Mem.at Reg.SP (reqBytes + pushedBytes + 8)))
                a.Emit(Masm.mov W64 (Abi.arg 0) Reg.SP)
                a.Emit(Masm.mov W64 borrowA Reg.SP)
                a.Emit(Masm.alignSp ())
                if shadow > 0 then a.Emit(Masm.adjustSp (-shadow))
                a.Emit(Masm.callReg callTargetReg)
                a.Emit(Masm.mov W64 Reg.SP borrowA)
                a.Emit(Masm.adjustSp reqBytes)
                if Abi.ret () <> rRes then a.Emit(Masm.mov W64 rRes (Abi.ret ()))
                a.Emit(Masm.pop pushed)
                a.Branch(CTest(true, W64, rRes, Rg rRes), classify)
                a.Jump finishFail

                a.Bind slowUnknown
                a.Emit(Masm.movImm W64 rRes PicMissNotFound)

                a.Bind finishFail
                a.Emit(Masm.store W64 (Mem.at heapBase PicRecvContextDisp) borrowA)
                a.Emit(Masm.store W64 (Mem.at heapBase PicStatusContextDisp) rRes)
                a.Emit(Masm.movImm W64 rRes 0L)

                a.Bind doneLbl)
            ins (Masm.adjustSp 32)
            ins (Masm.pop [ borrowA; borrowB ])
        ])
    | _ -> invalidOp "Invalid dinah_pic_probe_aot operands"

let private picProbeAotInline : InlineBuiltin =
    { Name = picProbeAotBuiltinName
      IsPrefix = false
      Emit = emitPicProbeAot
      EmitEffectOnly = emitPicProbeAot
      EmitBranch = (fun _ _ -> None)
      IsInlineOnly = (function [ _; _; _; _; Lit _; Lit _; Lit _ ] -> true | _ -> false)
      ReturnsScalarBool = false
      AsciiPredicate = None
      StringLitPredicate = None
      NeverSafepoints = true
      Allocates = false
      CallSafepoint = (fun _ _ -> Some false) }

/// `dinah_intern_extend_shape_aot(Lit localTemplateId, parentsAtom, modCtxAtom, cbAddrAtom)`
/// Calls `cb(reqPtr)` with `{ modCtx, heapBase, localTemplateId, parentsRef, outTotalSlots=0 }`.
/// Returns `mkSmi derivedShapeId` and stores `outTotalSlots` in `PicStatusContextDisp`.
let private emitInternExtendShapeAot (args: InlineEmitArgs) =
    match args.Args with
    | [ Lit localTemplateId; parentsAtom; modCtxAtom; cbAddrAtom ] ->
        let saved =
            defaultArg args.CallerSavedRegs [ Reg.R8; Reg.R9; Reg.R10; Reg.R11; Reg.R6; Reg.R7; Reg.R13 ]
            |> List.filter (fun r -> r <> rRes && r <> rS1 && r <> borrowA)
        let pushed = saved @ [ borrowA ]
        let reqBytes = Abi.roundStack 48
        let shadow = Abi.shadowSpace ()
        Some (seqList [
            ins (Masm.push pushed)
            ins (Masm.adjustSp (-reqBytes))
            loadAtomTo args.Ctx modCtxAtom rRes
            ins (Masm.store W64 (Mem.at Reg.SP 0) rRes)
            ins (Masm.store W64 (Mem.at Reg.SP 8) heapBase)
            ins (Masm.movImm W64 rRes localTemplateId)
            ins (Masm.store W64 (Mem.at Reg.SP 16) rRes)
            loadAtomTo args.Ctx parentsAtom rRes
            ins (Masm.store W64 (Mem.at Reg.SP 24) rRes)
            ins (Masm.movImm W64 rRes 0L)
            ins (Masm.store W64 (Mem.at Reg.SP 32) rRes)
            loadAtomTo args.Ctx cbAddrAtom callTargetReg
            ins (Masm.mov W64 (Abi.arg 0) Reg.SP)
            ins (Masm.mov W64 borrowA Reg.SP)
            ins (Masm.alignSp ())
            if shadow > 0 then ins (Masm.adjustSp (-shadow))
            ins (Masm.callReg callTargetReg)
            ins (Masm.mov W64 Reg.SP borrowA)
            ins (Masm.load W64 false rS1 (Mem.at Reg.SP 32))
            ins (Masm.store W64 (Mem.at heapBase PicStatusContextDisp) rS1)
            ins (Masm.adjustSp reqBytes)
            if Abi.ret () <> rRes then ins (Masm.mov W64 rRes (Abi.ret ()))
            ins (Masm.pop pushed)
        ])
    | _ -> invalidOp "Invalid dinah_intern_extend_shape_aot operands"

let private internExtendShapeAotInline : InlineBuiltin =
    { Name = internExtendShapeAotBuiltinName
      IsPrefix = false
      Emit = emitInternExtendShapeAot
      EmitEffectOnly = emitInternExtendShapeAot
      EmitBranch = (fun _ _ -> None)
      IsInlineOnly = (function [ Lit _; _; _; _ ] -> true | _ -> false)
      ReturnsScalarBool = false
      AsciiPredicate = None
      StringLitPredicate = None
      NeverSafepoints = true
      Allocates = false
      CallSafepoint = (fun _ _ -> Some false) }

/// `dinah_resolve_slow_aot(recvAtom, selAtom, arityAtom, Lit isWorldSel, modCtxAtom, cbAddrAtom)`
/// Calls `cb(reqPtr)` with `{ modCtx, heapBase, recv, selId, arityFlags, isWorldSel }`.
let private emitResolveSlowAot (args: InlineEmitArgs) =
    match args.Args with
    | [ recvAtom; selAtom; arityAtom; Lit isWorldSel; modCtxAtom; cbAddrAtom ] ->
        let saved =
            defaultArg args.CallerSavedRegs [ Reg.R8; Reg.R9; Reg.R10; Reg.R11; Reg.R6; Reg.R7; Reg.R13 ]
            |> List.filter (fun r -> r <> rRes && r <> borrowA)
        let pushed = saved @ [ borrowA ]
        let reqBytes = Abi.roundStack 48
        let shadow = Abi.shadowSpace ()
        Some (seqList [
            ins (Masm.push pushed)
            ins (Masm.adjustSp (-reqBytes))
            loadAtomTo args.Ctx modCtxAtom rRes
            ins (Masm.store W64 (Mem.at Reg.SP 0) rRes)
            ins (Masm.store W64 (Mem.at Reg.SP 8) heapBase)
            loadAtomTo args.Ctx recvAtom rRes
            ins (Masm.store W64 (Mem.at Reg.SP 16) rRes)
            loadAtomTo args.Ctx selAtom rRes
            ins (Masm.store W64 (Mem.at Reg.SP 24) rRes)
            loadAtomTo args.Ctx arityAtom rRes
            ins (Masm.store W64 (Mem.at Reg.SP 32) rRes)
            ins (Masm.movImm W64 rRes isWorldSel)
            ins (Masm.store W64 (Mem.at Reg.SP 40) rRes)
            loadAtomTo args.Ctx cbAddrAtom callTargetReg
            ins (Masm.mov W64 (Abi.arg 0) Reg.SP)
            ins (Masm.mov W64 borrowA Reg.SP)
            ins (Masm.alignSp ())
            if shadow > 0 then ins (Masm.adjustSp (-shadow))
            ins (Masm.callReg callTargetReg)
            ins (Masm.mov W64 Reg.SP borrowA)
            ins (Masm.adjustSp reqBytes)
            if Abi.ret () <> rRes then ins (Masm.mov W64 rRes (Abi.ret ()))
            ins (Masm.pop pushed)
        ])
    | _ -> invalidOp "Invalid dinah_resolve_slow_aot operands"

let private resolveSlowAotInline : InlineBuiltin =
    { Name = resolveSlowAotBuiltinName
      IsPrefix = false
      Emit = emitResolveSlowAot
      EmitEffectOnly = emitResolveSlowAot
      EmitBranch = (fun _ _ -> None)
      IsInlineOnly = (function [ _; _; _; Lit _; _; _ ] -> true | _ -> false)
      ReturnsScalarBool = false
      AsciiPredicate = None
      StringLitPredicate = None
      NeverSafepoints = true
      Allocates = false
      CallSafepoint = (fun _ _ -> Some false) }

let private dinahFact (rootArgs: int list) (result: BuiltinResultRootKind) : PackBuiltinFacts =
    { packBuiltinFactsOf SemanticDomains.DinahSemantics with
        RootArgs = RootArgsAt rootArgs
        Result = result }

let private dinahAllRootFact (result: BuiltinResultRootKind) : PackBuiltinFacts =
    { packBuiltinFactsOf SemanticDomains.DinahSemantics with
        RootArgs = AllRootArgs
        Result = result }

let pack : Backend.LanguagePack =
    { Backend.generic with
        Name = "dinah"
        SourceInputs = [ "compiler/Dinah" ]
        BuiltinFacts = [
            // Inline PIC & control primitives
            picProbeBuiltinName, dinahFact [ 0 ] ResultIsNonRoot
            picRecvBuiltinName, dinahFact [] ResultIsRoot
            picEnvBuiltinName, dinahFact [] ResultIsRoot
            picStatusBuiltinName, dinahFact [] ResultIsNonRoot
            isTruthyBuiltinName, dinahFact [ 0 ] ResultIsNonRoot
            loadExnBuiltinName, dinahFact [] ResultIsRoot
            internExtendShapeBuiltinName, dinahFact [ 1 ] ResultIsRoot
            resolveSlowBuiltinName, dinahFact [ 0 ] ResultIsNonRoot
            picProbeAotBuiltinName, dinahFact [ 0 ] ResultIsNonRoot
            internExtendShapeAotBuiltinName, dinahFact [ 1 ] ResultIsRoot
            resolveSlowAotBuiltinName, dinahFact [ 0 ] ResultIsNonRoot

            // Object, box, capture vector allocation & extension
            "dinah_alloc_env", dinahFact [] ResultIsRoot
            "dinah_make_object", dinahFact [ 0; 1; 2 ] ResultIsRoot
            "dinah_extend_object", dinahFact [ 0; 1; 2; 3 ] ResultIsRoot
            "dinah_alloc_box", dinahFact [ 0 ] ResultIsRoot
            "dinah_unbox", dinahFact [ 0 ] ResultIsRoot
            "dinah_set_box", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_env_get", dinahFact [ 0 ] ResultIsRoot
            "dinah_env_set", dinahFact [ 0; 2 ] ResultIsRoot
            "dinah_eq", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_neq", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_not", dinahFact [ 0 ] ResultIsRoot
            "dinah_type_of", dinahFact [ 0 ] ResultIsRoot

            // Containers & protocols
            "dinah_list_new", dinahFact [] ResultIsRoot
            "dinah_list_push", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_list_size", dinahFact [ 0 ] ResultIsRoot
            "dinah_list_get", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_list_set", dinahFact [ 0; 1; 2 ] ResultIsRoot
            "dinah_list_from_items", dinahFact [ 0 ] ResultIsRoot
            "dinah_tuple_new", dinahFact [] ResultIsRoot
            "dinah_tuple_size", dinahFact [ 0 ] ResultIsRoot
            "dinah_tuple_get", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_map_new", dinahFact [] ResultIsRoot
            "dinah_map_size", dinahFact [ 0 ] ResultIsRoot
            "dinah_map_get", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_map_set", dinahFact [ 0; 1; 2 ] ResultIsRoot
            "dinah_map_has", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_symbol_new", dinahFact [ 0 ] ResultIsRoot
            "dinah_string_concat", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_string_eq", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_string_lt", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_string_le", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_string_gt", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_string_ge", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_string_size", dinahFact [ 0 ] ResultIsRoot
            "dinah_string_at", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_string_code_point_at", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_string_slice", dinahFact [ 0; 1; 2 ] ResultIsRoot
            "dinah_string_hash", dinahFact [ 0 ] ResultIsRoot
            "dinah_string_utf8", dinahFact [ 0 ] ResultIsRoot
            "dinah_string_from_utf16", dinahFact [] ResultIsRoot
            "dinah_bigint_from_limbs", dinahFact [] ResultIsRoot
            "dinah_symbol_eq", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_symbol_hash", dinahFact [ 0 ] ResultIsRoot
            "dinah_bytes_new", dinahFact [] ResultIsRoot
            "dinah_bytes_size", dinahFact [ 0 ] ResultIsRoot
            "dinah_bytes_get", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_bytes_set", dinahFact [ 0; 1; 2 ] ResultIsRoot
            "dinah_bytes_utf8", dinahFact [ 0 ] ResultIsRoot
            "dinah_bytes_backing", dinahFact [ 0 ] ResultIsRoot
            "dinah_get_root", dinahFact [] ResultIsRoot
            "dinah_set_root", dinahFact [ 1 ] ResultIsRoot

            // Integer (Smi + BigIntCore canonical demotion) operations
            "dinah_int_add", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_int_sub", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_int_mul", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_int_div", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_int_rem", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_int_neg", dinahFact [ 0 ] ResultIsRoot
            "dinah_int_not", dinahFact [ 0 ] ResultIsRoot
            "dinah_int_and", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_int_or", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_int_xor", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_int_shl", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_int_shr", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_int_unsigned", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_int_signed", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_int_eq", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_int_lt", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_int_le", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_int_gt", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_int_ge", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_int_to_string", dinahFact [ 0 ] ResultIsRoot

            // Exit tokens (for non-local return/break/continue)
            "dinah_make_exit_packet", dinahFact [ 1 ] ResultIsRoot
            "dinah_is_exit_packet", dinahFact [ 0 ] ResultIsNonRoot
            "dinah_exit_token_id", dinahFact [ 0 ] ResultIsNonRoot
            "dinah_exit_payload", dinahFact [ 0 ] ResultIsRoot

            // Dynamic slots, messages, slow dispatch, spread
            "dinah_dynamic_new", dinahFact [ 0 ] ResultIsRoot
            "dinah_messages_new", dinahFact [ 0 ] ResultIsRoot
            "dinah_message_new", dinahFact [ 0; 1; 2 ] ResultIsRoot
            "dinah_send_slow", dinahAllRootFact ResultIsRoot
            "dinah_send_spread", dinahAllRootFact ResultIsRoot
            "dinah_send_dynamic", dinahAllRootFact ResultIsRoot
            "dinah_for_in", dinahFact [ 0; 1 ] ResultIsRoot
            "dinah_throw_error", dinahFact [ 0 ] ResultIsRoot
        ]
        InlineBuiltins = [
            isTruthyInline
            picRecvInline
            picEnvInline
            picStatusInline
            loadExnInline
            picProbeInline
            internExtendShapeInline
            resolveSlowInline
            picProbeAotInline
            internExtendShapeAotInline
            resolveSlowAotInline
        ] }
