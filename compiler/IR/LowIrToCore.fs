/// Sound bidirectional bridge unifying `Js.IR.LowIR` with typed `Rbt.Compiler.Core`
/// Batch 1+2 + Wave 5 optimization passes (`SCCP`, `InstCombine`, `GVN`, `LICM` with
/// BasicAA/TBAA, `BCE`, `MemOpt` with BasicAA/TBAA, `LSR`, `DCE+CFG`) while preserving
/// Tier 1 functional Linear-CPS guarantees, GC safepoints, and exact `ValueKind`s!
module Js.IR.LowIrToCore

open System
open System.Collections.Generic
open Rbt.Compiler.Core
open Js.IR.Types
open Js.IR.LowIR

// ============================================================================
// Toggles & Wave 5 Diagnostics
// ============================================================================

let coreOptEnabled () =
    match Environment.GetEnvironmentVariable("JS_LOWIR_CORE_OPT") with
    | "1" | "true" | "TRUE" -> true
    | _ -> false

let private coreOptLsrEnabled () =
    match Environment.GetEnvironmentVariable("JS_LOWIR_CORE_LSR") with
    | "0" | "false" | "FALSE" -> false
    | _ -> true

let private coreOptVerifyStrict () =
    Environment.GetEnvironmentVariable("JS_CPS_VERIFY") = "1"
    || Environment.GetEnvironmentVariable("JS_LOWIR_CORE_VERIFY") = "1"

let private parsePositiveIntEnv (name: string) (fallback: int) : int =
    match Environment.GetEnvironmentVariable(name) with
    | null | "" -> fallback
    | s ->
        match Int32.TryParse(s) with
        | true, v when v > 0 -> v
        | _ -> fallback

let private coreOptMaxNodes () =
    parsePositiveIntEnv "JS_LOWIR_CORE_MAX_NODES" 25000

let private coreOptMaxBlocks () =
    parsePositiveIntEnv "JS_LOWIR_CORE_MAX_BLOCKS" 4096

let mutable diagCoreOptFuncs : int64 = 0L
let mutable diagCoreBceRewrites : int64 = 0L
let mutable diagCoreLicmLoadsHoisted : int64 = 0L
let mutable diagCoreLsrRewrites : int64 = 0L
let mutable diagCoreInstrBefore : int64 = 0L
let mutable diagCoreInstrAfter : int64 = 0L

let resetDiagCounters () =
    diagCoreOptFuncs <- 0L
    diagCoreBceRewrites <- 0L
    diagCoreLicmLoadsHoisted <- 0L
    diagCoreLsrRewrites <- 0L
    diagCoreInstrBefore <- 0L
    diagCoreInstrAfter <- 0L

// ============================================================================
// ValueKind <-> RegClass Bijection (Preserves GC Safety Across Core Passes!)
// ============================================================================

let private kindToRegClass (k: ValueKind) : int =
    match k with
    | ValueKind.Int -> 0
    | ValueKind.Float -> 1
    | ValueKind.RawAddr -> 2
    | ValueKind.Ref -> 3
    | ValueKind.Value -> 4

let private regClassToKind (rc: int) : ValueKind =
    match rc with
    | 0 -> ValueKind.Int
    | 1 -> ValueKind.Float
    | 2 -> ValueKind.RawAddr
    | 3 -> ValueKind.Ref
    | _ -> ValueKind.Value

// ============================================================================
// LowCoreOp — Typed Custom Op Set for LowIR inside Rbt.Compiler.Core.SsaFunc
// ============================================================================

type LowCoreOp =
    | LowPrim of Primop
    | LowLoad of Width
    | LowStore of Width
    | LowPtrAdd
    | LowStackAlloc of bytes: int
    | LowHeapLoad of Width * offset: int64
    | LowHeapStore of Width * offset: int64
    | LowHeapRecord of HeapRecord
    | LowCall of func: string
    | LowCallIndirect
    | LowCallDirect of addr: int64
    | LowTailCall of func: string
    | LowThrowWithUnwind

let private widthBytes (w: Width) : int =
    match w with
    | W8 -> 1
    | W16 -> 2
    | W32 -> 4
    | W64 -> 8

let private isImmutableLengthBuiltin (name: string) : bool =
    name = "fsharp_array_len_smi"
    || name = "fsharp_byte_array_len_smi"
    || name = "fsharp_string_length_value"

let private isArrayReadBuiltin (name: string) : bool =
    name = "fsharp_array_get_index_raw"
    || name = "fsharp_array_get_index_raw_known_length"
    || name = "fsharp_array_get_index_raw_unchecked"

let private isByteArrayReadBuiltin (name: string) : bool =
    name = "fsharp_byte_array_get_u8"
    || name = "fsharp_byte_array_get_u8_known_length"
    || name = "fsharp_byte_array_get_u8_unchecked"

let private isArrayWriteBuiltin (name: string) : bool =
    name = "fsharp_array_set_index_raw"
    || name = "fsharp_array_set_index"
    || name = "fsharp_array_set"

let private isByteArrayWriteBuiltin (name: string) : bool =
    name = "fsharp_byte_array_set_u8"

let private effectOfPrim (prim: Primop) : EffectKind =
    match prim with
    | LowOp op -> if Op.isTotal op then Pure else MayTrap
    | LowIntrinsic intr ->
        match intr with
        | MemBarrier -> Barrier
        | _ -> Pure
    | LowJsOp _ -> Barrier
    | LowBuiltin _ | LowSemanticBuiltin _ ->
        match primopBuiltinName prim with
        | Some name when isImmutableLengthBuiltin name -> ReadMemory
        | Some name when isArrayReadBuiltin name || isByteArrayReadBuiltin name -> ReadMemory
        | Some name when isArrayWriteBuiltin name || isByteArrayWriteBuiltin name -> WriteMemory
        | Some "fsharp_resize_array_len_smi" -> ReadMemory
        | _ -> Barrier

let private effectOfLowCoreOp (op: LowCoreOp) : EffectKind =
    match op with
    | LowPrim p -> effectOfPrim p
    | LowLoad _ -> ReadMemory
    | LowStore _ -> WriteMemory
    | LowPtrAdd -> Pure
    | LowStackAlloc _ -> Pure
    | LowHeapLoad _ -> ReadMemory
    | LowHeapStore _ -> WriteMemory
    | LowHeapRecord _ -> Barrier
    | LowCall _ | LowCallIndirect | LowCallDirect _ | LowTailCall _ | LowThrowWithUnwind -> Barrier

let private opTagOfLowCoreOp (op: LowCoreOp) : int =
    match op with
    | LowPrim p -> 1000 + (hash p &&& 0xFFFF)
    | LowLoad w -> 2000 + widthBytes w
    | LowStore w -> 2100 + widthBytes w
    | LowPtrAdd -> 2200
    | LowStackAlloc b -> 2300 + (b &&& 0xFFFF)
    | LowHeapLoad(w, off) -> 2400 + widthBytes w * 31 + int (off &&& 0xFFFFL)
    | LowHeapStore(w, off) -> 2500 + widthBytes w * 31 + int (off &&& 0xFFFFL)
    | LowHeapRecord r -> 2550 + (hash r &&& 0xFFFF)
    | LowCall fn -> 2600 + (hash fn &&& 0xFFFF)
    | LowCallIndirect -> 2700
    | LowCallDirect a -> 2800 + int (a &&& 0xFFFFL)
    | LowTailCall fn -> 2900 + (hash fn &&& 0xFFFF)
    | LowThrowWithUnwind -> 2950

let private lowCoreOpTraits : OpTraits<LowCoreOp> =
    { EffectOf = effectOfLowCoreOp
      IsCommutative = fun op ->
          match op with
          | LowPrim(LowOp(IAdd _ | IMul _ | IAnd _ | IOr _ | IXor _ | ICmp(_, (Eq | Ne)) | ICmpU(_, (Eq | Ne)))) -> true
          | _ -> false
      OpTag = opTagOfLowCoreOp
      CustomEquals = (=)
      EvalConst = fun _ _ -> ValueNone
      TryFuse = fun _ _ _ -> ValueNone }

// ============================================================================
// BasicAA + TBAA + F# Array BCE Hooks for Rbt.Compiler.Core
// ============================================================================

let private tryConstIntDef (lookupDef: VRegId -> SsaInstr<LowCoreOp> voption) (v: VRegId) : int64 voption =
    match lookupDef v with
    | ValueSome d ->
        match d.Op with
        | Const (ConstVal.CInt k) -> ValueSome k
        | _ -> ValueNone
    | ValueNone -> ValueNone

/// Peel `Copy` / `Add` / `Sub` / `LowPtrAdd` constant offsets to recover `(baseVReg, offset)`.
let private canonicalizeLowAddr (lookupDef: VRegId -> SsaInstr<LowCoreOp> voption) (addr: VRegId) : VRegId * int64 =
    let mutable cur = addr
    let mutable off = 0L
    let mutable steps = 0
    let mutable running = true
    while running && steps < 16 do
        match lookupDef cur with
        | ValueSome d ->
            match d.Op with
            | Copy when d.Args.Length = 1 ->
                cur <- d.Args.[0]
                steps <- steps + 1
            | Const (ConstVal.CInt k) ->
                off <- off + k
                cur <- VRegId.invalid
                running <- false
            | (Add | IntBin (IntWidth.W64, IntBinOp.Add) | Custom LowPtrAdd) when d.Args.Length = 2 ->
                match tryConstIntDef lookupDef d.Args.[1] with
                | ValueSome k ->
                    off <- off + k
                    cur <- d.Args.[0]
                    steps <- steps + 1
                | ValueNone ->
                    match tryConstIntDef lookupDef d.Args.[0] with
                    | ValueSome k when d.Op <> Custom LowPtrAdd ->
                        off <- off + k
                        cur <- d.Args.[1]
                        steps <- steps + 1
                    | _ -> running <- false
            | (Sub | IntBin (IntWidth.W64, IntBinOp.Sub)) when d.Args.Length = 2 ->
                match tryConstIntDef lookupDef d.Args.[1] with
                | ValueSome k ->
                    off <- off - k
                    cur <- d.Args.[0]
                    steps <- steps + 1
                | ValueNone -> running <- false
            | _ -> running <- false
        | ValueNone -> running <- false
    cur, off

let private lowAliasConfig : AliasConfig<LowCoreOp> =
    { ClassifyProvenance =
        ValueSome (fun ins ->
            match ins.Op with
            | Custom (LowStackAlloc _) -> ObjProvenance.Alloca (VRegId.index ins.Dst)
            | Const (ConstVal.CInt k) -> ObjProvenance.ConstAddr k
            | _ -> ObjProvenance.Unknown)
      ClassifyAccess =
        ValueSome (fun ins lookupDef ->
            match ins.Op with
            | CoreOp.Load when ins.Args.Length = 1 ->
                let b, off = canonicalizeLowAddr lookupDef ins.Args.[0]
                MemLoad { Base = b; Offset = off; Space = 0; Size = 8 }
            | CoreOp.Store when ins.Args.Length = 2 ->
                let b, off = canonicalizeLowAddr lookupDef ins.Args.[0]
                MemStore ({ Base = b; Offset = off; Space = 0; Size = 8 }, ins.Args.[1])
            | Custom (LowLoad w) when ins.Args.Length = 1 ->
                let b, off = canonicalizeLowAddr lookupDef ins.Args.[0]
                MemLoad { Base = b; Offset = off; Space = 0; Size = widthBytes w }
            | Custom (LowStore w) when ins.Args.Length = 2 ->
                let b, off = canonicalizeLowAddr lookupDef ins.Args.[0]
                MemStore ({ Base = b; Offset = off; Space = 0; Size = widthBytes w }, ins.Args.[1])
            | Custom (LowHeapLoad(w, off)) when ins.Args.Length = 1 ->
                // Share Space = 0 with raw LowLoad/LowStore: GC & runtime routines access the
                // exact same heap memory via both raw pointers and tagged heap-object pointers!
                let b, baseOff = canonicalizeLowAddr lookupDef ins.Args.[0]
                MemLoad { Base = b; Offset = baseOff + off; Space = 0; Size = widthBytes w }
            | Custom (LowHeapStore(w, off)) when ins.Args.Length = 2 ->
                let b, baseOff = canonicalizeLowAddr lookupDef ins.Args.[0]
                MemStore ({ Base = b; Offset = baseOff + off; Space = 0; Size = widthBytes w }, ins.Args.[1])
            | Custom (LowPrim p) ->
                match primopBuiltinName p with
                | Some name when isImmutableLengthBuiltin name && ins.Args.Length = 1 ->
                    MemLoad { Base = ins.Args.[0]; Offset = 4L; Space = 2; Size = 4 }
                | Some name when isArrayReadBuiltin name || isByteArrayReadBuiltin name -> MemUnknownRead
                | Some name when isArrayWriteBuiltin name || isByteArrayWriteBuiltin name -> MemUnknownWrite
                | _ ->
                    match ins.Effect with
                    | ReadMemory -> MemUnknownRead
                    | WriteMemory -> MemUnknownWrite
                    | _ -> MemNone
            | _ ->
                match ins.Effect with
                | ReadMemory -> MemUnknownRead
                | WriteMemory -> MemUnknownWrite
                | _ -> MemNone)
      ClassifyTbaa =
        ValueSome (fun ins _ ->
            match ins.Op with
            | Custom (LowPrim p) ->
                match primopBuiltinName p with
                | Some name when isImmutableLengthBuiltin name -> TbaaTag.readOnly TbaaTag.TagArrayLength
                | Some name when isArrayReadBuiltin name || isArrayWriteBuiltin name -> TbaaTag.typed TbaaTag.TagArrayElement
                | Some name when isByteArrayReadBuiltin name || isByteArrayWriteBuiltin name -> TbaaTag.typed TbaaTag.TagByteArrayElement
                | _ -> TbaaTag.universal
            | _ -> TbaaTag.universal)
      NoAliasParams = ValueNone
      EnableRegClassTbaa = false
      DefaultAccessSize = 8 }

/// Match `lenV` as the unboxed raw length of `arrV` (i.e. `fsharp_array_len_smi(arrV) >>> 3`,
/// or `fsharp_byte_array_len_smi(arrV) >>> 3`, with optional `Copy`/`SExt`/`ZExt` wrappers).
let private tryArrayOfLengthVReg
    (lookupDef: VRegId -> SsaInstr<LowCoreOp> voption)
    (wantByteArray: bool)
    (lenV: VRegId) : VRegId voption =
    let rec unwrap (v: VRegId) (depth: int) =
        if depth > 6 then ValueNone
        else
            match lookupDef v with
            | ValueSome ins ->
                match ins.Op with
                | (Copy | SExt _ | ZExt _ | Trunc _) when ins.Args.Length = 1 ->
                    unwrap ins.Args.[0] (depth + 1)
                | (AShr | LShr | IntBin (_, IntBinOp.AShr) | IntBin (_, IntBinOp.LShr)) when ins.Args.Length = 2 ->
                    match tryConstIntDef lookupDef ins.Args.[1] with
                    | ValueSome 3L ->
                        // Check if shifted value came from `fsharp_array_len_smi(arr)` / `fsharp_byte_array_len_smi(arr)`!
                        let rec checkLenSmi (lv: VRegId) (d: int) =
                            if d > 4 then ValueNone
                            else
                                match lookupDef lv with
                                | ValueSome li ->
                                    match li.Op with
                                    | (Copy | SExt _ | ZExt _ | Trunc _) when li.Args.Length = 1 ->
                                        checkLenSmi li.Args.[0] (d + 1)
                                    | Custom (LowPrim p) when li.Args.Length = 1 ->
                                        match primopBuiltinName p with
                                        | Some "fsharp_array_len_smi" when not wantByteArray -> ValueSome li.Args.[0]
                                        | Some "fsharp_byte_array_len_smi" when wantByteArray -> ValueSome li.Args.[0]
                                        | _ -> ValueNone
                                    | _ -> ValueNone
                                | ValueNone -> ValueNone
                        checkLenSmi ins.Args.[0] 0
                    | _ -> ValueNone
                | _ -> ValueNone
            | ValueNone -> ValueNone
    unwrap lenV 0

/// `BceConfig` for F# LowIR: proves `fsharp_array_len_smi(_) >>> 3` / `fsharp_byte_array_len_smi(_) >>> 3`
/// are non-negative `int32` lengths (enabling 32-bit loop guards to eliminate 64-bit explicit bounds checks!),
/// rewrites proven in-bounds checked array loads to `_unchecked`, and tracks total BCE eliminations.
let private makeLowBceConfig (bceCounter: int ref) : BceConfig<LowCoreOp> =
    { MaxPasses = 2
      IsNonNegInt32 =
        ValueSome (fun v lookupDef ->
            (tryArrayOfLengthVReg lookupDef false v).IsSome
            || (tryArrayOfLengthVReg lookupDef true v).IsSome)
      OnEliminated =
        ValueSome (fun () -> bceCounter.Value <- bceCounter.Value + 1)
      TryRewriteCustom =
        ValueSome (fun ins lookupDef bounds ->
            // Peel 32->64 sign/zero ext on index for 32-bit IVs
            let peelIdx (v: VRegId) =
                let mutable cur = v
                let mutable steps = 0
                let mutable go = true
                while go && steps < 4 do
                    match lookupDef cur with
                    | ValueSome d ->
                        match d.Op with
                        | Copy when d.Args.Length = 1 -> cur <- d.Args.[0]; steps <- steps + 1
                        | (And | IntBin (IntWidth.W64, IntBinOp.And)) when d.Args.Length = 2 ->
                            match tryConstIntDef lookupDef d.Args.[1] with
                            | ValueSome 0xFFFFFFFFL -> cur <- d.Args.[0]; steps <- steps + 1
                            | _ -> go <- false
                        | (AShr | LShr | IntBin (IntWidth.W64, IntBinOp.AShr) | IntBin (IntWidth.W64, IntBinOp.LShr)) when d.Args.Length = 2 ->
                            match tryConstIntDef lookupDef d.Args.[1] with
                            | ValueSome 32L ->
                                match lookupDef d.Args.[0] with
                                | ValueSome sh when sh.Args.Length = 2 ->
                                    match sh.Op, tryConstIntDef lookupDef sh.Args.[1] with
                                    | (Shl | IntBin (IntWidth.W64, IntBinOp.Shl)), ValueSome 32L ->
                                        cur <- sh.Args.[0]; steps <- steps + 1
                                    | _ -> go <- false
                                | _ -> go <- false
                            | _ -> go <- false
                        | _ -> go <- false
                    | ValueNone -> go <- false
                cur
            match ins.Op with
            | Custom (LowPrim prim) ->
                match primopBuiltinName prim with
                | Some ("fsharp_array_get_index_raw" | "fsharp_array_get_index_raw_known_length" as name) when ins.Args.Length >= 2 ->
                    let arrV = ins.Args.[0]
                    let idxV = ins.Args.[1]
                    let idxPeeled = peelIdx idxV
                    let knownLenOpt = if name = "fsharp_array_get_index_raw_known_length" && ins.Args.Length = 3 then ValueSome ins.Args.[2] else ValueNone
                    let mutable matched = false
                    let mutable bi = 0
                    while not matched && bi < bounds.Length do
                        let b = bounds.[bi]
                        let ivMatch =
                            VRegId.index b.Iv = VRegId.index idxV
                            || (b.Is32Bit && VRegId.index b.Iv = VRegId.index idxPeeled)
                        if ivMatch && b.UnsignedSafe then
                            match knownLenOpt with
                            | ValueSome kl when VRegId.index b.Limit = VRegId.index kl ->
                                matched <- true
                            | _ ->
                                if VRegId.isValid b.Limit then
                                    match tryArrayOfLengthVReg lookupDef false b.Limit with
                                    | ValueSome lenArr when VRegId.index lenArr = VRegId.index arrV ->
                                        matched <- true
                                    | _ -> ()
                        bi <- bi + 1
                    if matched then
                        let uncheckedPrim =
                            match prim with
                            | LowSemanticBuiltin sb -> LowSemanticBuiltin { sb with Name = "fsharp_array_get_index_raw_unchecked" }
                            | _ -> LowBuiltin "fsharp_array_get_index_raw_unchecked"
                        ValueSome { ins with Op = Custom (LowPrim uncheckedPrim); Args = [| arrV; idxV |] }
                    else ValueNone
                | Some ("fsharp_byte_array_get_u8" | "fsharp_byte_array_get_u8_known_length" as name) when ins.Args.Length >= 2 ->
                    let arrV = ins.Args.[0]
                    let idxV = ins.Args.[1]
                    let idxPeeled = peelIdx idxV
                    let knownLenOpt = if name = "fsharp_byte_array_get_u8_known_length" && ins.Args.Length = 3 then ValueSome ins.Args.[2] else ValueNone
                    let mutable matched = false
                    let mutable bi = 0
                    while not matched && bi < bounds.Length do
                        let b = bounds.[bi]
                        let ivMatch =
                            VRegId.index b.Iv = VRegId.index idxV
                            || (b.Is32Bit && VRegId.index b.Iv = VRegId.index idxPeeled)
                        if ivMatch && b.UnsignedSafe then
                            match knownLenOpt with
                            | ValueSome kl when VRegId.index b.Limit = VRegId.index kl ->
                                matched <- true
                            | _ ->
                                if VRegId.isValid b.Limit then
                                    match tryArrayOfLengthVReg lookupDef true b.Limit with
                                    | ValueSome lenArr when VRegId.index lenArr = VRegId.index arrV ->
                                        matched <- true
                                    | _ -> ()
                        bi <- bi + 1
                    if matched then
                        let uncheckedPrim =
                            match prim with
                            | LowSemanticBuiltin sb -> LowSemanticBuiltin { sb with Name = "fsharp_byte_array_get_u8_unchecked" }
                            | _ -> LowBuiltin "fsharp_byte_array_get_u8_unchecked"
                        ValueSome { ins with Op = Custom (LowPrim uncheckedPrim); Args = [| arrV; idxV |] }
                    else ValueNone
                | _ -> ValueNone
            | _ -> ValueNone) }

// ============================================================================
// Step 1: Eligibility & LowIR -> SsaFunc<LowCoreOp> Lowering
// ============================================================================

/// Fast structural eligibility check: returns `(eligible, hasLoop, hasMemOps, nodeCount)`.
/// Bail out cleanly on JS/exception/heap-alloc-pointer/non-SSA functions so Tier 1
/// & specialized JS/GC codegen stay 100% untouched.
let private checkEligibility (pars: VReg list) (body: Expr) : bool * bool * bool * int =
    let maxNodes = coreOptMaxNodes ()
    let defs = HashSet<int>()
    let mutable ok = true
    let mutable hasLoop = false
    let mutable hasMemOps = false
    let mutable nodes = 0
    for p in pars do
        if VReg.isPending p || not (defs.Add p.Id) then ok <- false
    let definedLabels = HashSet<string>(StringComparer.Ordinal)
    let work = Stack<Expr>()
    work.Push body
    while ok && work.Count > 0 do
        let e = work.Pop()
        nodes <- nodes + 1
        if nodes > maxNodes then
            ok <- false
        else
        match e with
        | LetAtom(v, _, b) ->
            if VReg.isPending v || not (defs.Add v.Id) then ok <- false else work.Push b
        | LetPrim(v, prim, _, b) ->
            match prim with
            | LowJsOp _ -> ok <- false
            | _ ->
                if VReg.isPending v || not (defs.Add v.Id) then ok <- false else work.Push b
        | LetLoad(v, _, _, b) | LetStackAlloc(v, _, b) | LetHeapLoad(v, _, _, _, b) ->
            hasMemOps <- true
            if VReg.isPending v || not (defs.Add v.Id) then ok <- false else work.Push b
        | LetPtrAdd(v, _, _, b) | LetHeapRecord(v, _, _, b)
        | Call(v, _, _, b) | CallIndirect(v, _, _, b) | CallDirect(v, _, _, b) ->
            if VReg.isPending v || not (defs.Add v.Id) then ok <- false else work.Push b
        | Store(_, _, _, b) | HeapStore(_, _, _, _, b) ->
            hasMemOps <- true
            work.Push b
        | CaseRawBool(_, t, f) ->
            work.Push f
            work.Push t
        | Return _ | TailCall _ | ThrowWithUnwind _ -> ()
        | Goto tgt | GotoArgs(tgt, _) ->
            if definedLabels.Contains tgt then hasLoop <- true
        | Label(name, b) ->
            if not (definedLabels.Add name) then ok <- false else work.Push b
        | MultiLabel blocks ->
            // Pre-check unique label names and param SSA defs
            for (name, ps, _) in blocks do
                if not (definedLabels.Add name) then ok <- false
                for p in ps do
                    if VReg.isPending p || not (defs.Add p.Id) then ok <- false
            if ok then
                for (_, _, b) in blocks do work.Push b
        // Bail out on JS, catch frames, switches, inline heap-alloc pointers, closures
        | CaseTaggedBool _ | Switch _ | Loop _
        | JsCall _ | JsCallIndirect _
        | LetAllocPtr _ | SetAllocPtr _
        | LetICGet _ | LetICSet _
        | LetFuncAddr _ | LetArgCount _ | LetArgsBase _
        | Throw _ | PushCatchFrame _ | PushCatch _ | PopCatch _
        | LetJsNewArray _ ->
            ok <- false
    ok, hasLoop, hasMemOps, nodes

let private tryLowerCoreBinOp (op: Op) (argRcs: int[]) (dstRc: int) : CoreOp<LowCoreOp> voption =
    if argRcs.Length = 2 && argRcs.[0] = argRcs.[1] then
        let aRc = argRcs.[0]
        match op with
        // 64-bit arithmetic/bitwise: require matching RegClass on args and dst (StrictRegClasses!)
        | IAdd W64 when aRc = dstRc -> ValueSome CoreOp.Add
        | ISub W64 when aRc = dstRc -> ValueSome CoreOp.Sub
        | IMul W64 when aRc = dstRc -> ValueSome CoreOp.Mul
        | IAnd W64 when aRc = dstRc -> ValueSome CoreOp.And
        | IOr W64  when aRc = dstRc -> ValueSome CoreOp.Or
        | IXor W64 when aRc = dstRc -> ValueSome CoreOp.Xor
        | IShl W64 when aRc = dstRc -> ValueSome CoreOp.Shl
        | IShr W64 when aRc = dstRc -> ValueSome CoreOp.AShr
        | IShrU W64 when aRc = dstRc -> ValueSome CoreOp.LShr
        // 32-bit arithmetic/bitwise
        | IAdd W32 when aRc = dstRc -> ValueSome (IntBin (IntWidth.W32, IntBinOp.Add))
        | ISub W32 when aRc = dstRc -> ValueSome (IntBin (IntWidth.W32, IntBinOp.Sub))
        | IMul W32 when aRc = dstRc -> ValueSome (IntBin (IntWidth.W32, IntBinOp.Mul))
        | IAnd W32 when aRc = dstRc -> ValueSome (IntBin (IntWidth.W32, IntBinOp.And))
        | IOr W32  when aRc = dstRc -> ValueSome (IntBin (IntWidth.W32, IntBinOp.Or))
        | IXor W32 when aRc = dstRc -> ValueSome (IntBin (IntWidth.W32, IntBinOp.Xor))
        | IShl W32 when aRc = dstRc -> ValueSome (IntBin (IntWidth.W32, IntBinOp.Shl))
        | IShr W32 when aRc = dstRc -> ValueSome (IntBin (IntWidth.W32, IntBinOp.AShr))
        | IShrU W32 when aRc = dstRc -> ValueSome (IntBin (IntWidth.W32, IntBinOp.LShr))
        // 64-bit comparisons (produce bool/int in RegClass 0)
        | ICmp (W64, Eq) when dstRc = 0 -> ValueSome CoreOp.CmpEq
        | ICmp (W64, Ne) when dstRc = 0 -> ValueSome CoreOp.CmpNe
        | ICmp (W64, Lt) when dstRc = 0 -> ValueSome CoreOp.CmpLt
        | ICmp (W64, Le) when dstRc = 0 -> ValueSome CoreOp.CmpLe
        | ICmp (W64, Gt) when dstRc = 0 -> ValueSome CoreOp.CmpGt
        | ICmp (W64, Ge) when dstRc = 0 -> ValueSome CoreOp.CmpGe
        | ICmpU (W64, Eq) when dstRc = 0 -> ValueSome CoreOp.CmpEq
        | ICmpU (W64, Ne) when dstRc = 0 -> ValueSome CoreOp.CmpNe
        | ICmpU (W64, Lt) when dstRc = 0 -> ValueSome CoreOp.UCmpLt
        | ICmpU (W64, Le) when dstRc = 0 -> ValueSome CoreOp.UCmpLe
        | ICmpU (W64, Gt) when dstRc = 0 -> ValueSome CoreOp.UCmpGt
        | ICmpU (W64, Ge) when dstRc = 0 -> ValueSome CoreOp.UCmpGe
        // 32-bit comparisons
        | ICmp (W32, Eq) when dstRc = 0 -> ValueSome (IntBin (IntWidth.W32, IntBinOp.CmpEq))
        | ICmp (W32, Ne) when dstRc = 0 -> ValueSome (IntBin (IntWidth.W32, IntBinOp.CmpNe))
        | ICmp (W32, Lt) when dstRc = 0 -> ValueSome (IntBin (IntWidth.W32, IntBinOp.CmpLt))
        | ICmp (W32, Le) when dstRc = 0 -> ValueSome (IntBin (IntWidth.W32, IntBinOp.CmpLe))
        | ICmp (W32, Gt) when dstRc = 0 -> ValueSome (IntBin (IntWidth.W32, IntBinOp.CmpGt))
        | ICmp (W32, Ge) when dstRc = 0 -> ValueSome (IntBin (IntWidth.W32, IntBinOp.CmpGe))
        | ICmpU (W32, Eq) when dstRc = 0 -> ValueSome (IntBin (IntWidth.W32, IntBinOp.CmpEq))
        | ICmpU (W32, Ne) when dstRc = 0 -> ValueSome (IntBin (IntWidth.W32, IntBinOp.CmpNe))
        | ICmpU (W32, Lt) when dstRc = 0 -> ValueSome (IntBin (IntWidth.W32, IntBinOp.UCmpLt))
        | ICmpU (W32, Le) when dstRc = 0 -> ValueSome (IntBin (IntWidth.W32, IntBinOp.UCmpLe))
        | ICmpU (W32, Gt) when dstRc = 0 -> ValueSome (IntBin (IntWidth.W32, IntBinOp.UCmpGt))
        | ICmpU (W32, Ge) when dstRc = 0 -> ValueSome (IntBin (IntWidth.W32, IntBinOp.UCmpGe))
        | _ -> ValueNone
    else ValueNone

type private BuildBlock =
    { Id: int
      Instrs: ResizeArray<SsaInstr<LowCoreOp>>
      mutable Term: SsaTerm option
      ParamVRegs: VRegId[]
      PhiIncomings: ResizeArray<PhiIncoming>[] }

/// Lower an eligible `LowIR` function body into a verified `SsaFunc<LowCoreOp>`.
let tryLowerToCore (pars: VReg list) (body: Expr) : SsaFunc<LowCoreOp> option =
    let eligible, _approxLoop, hasMemOps, nodes = checkEligibility pars body
    if not eligible then None
    else
        let mutable nextVReg = 0
        let mutable nextInstr = 0
        let vregMap = Dictionary<int, VRegId>()
        let vregRc = Dictionary<int, int>()

        let mapVReg (v: VReg) : VRegId =
            match vregMap.TryGetValue v.Id with
            | true, id -> id
            | false, _ ->
                let id = VRegId.ofIndex nextVReg
                nextVReg <- nextVReg + 1
                vregMap.[v.Id] <- id
                vregRc.[VRegId.index id] <- kindToRegClass v.Kind
                id

        let freshVReg (rc: int) : VRegId =
            let id = VRegId.ofIndex nextVReg
            nextVReg <- nextVReg + 1
            vregRc.[VRegId.index id] <- rc
            id

        let allocInstr () =
            let id = InstrId.ofIndex nextInstr
            nextInstr <- nextInstr + 1
            id

        let maxBlocks = coreOptMaxBlocks ()
        let mutable failed = false
        let blocks = ResizeArray<BuildBlock>()
        let newBlock (paramVRs: VReg list) : int =
            if blocks.Count >= maxBlocks then
                failed <- true
            let id = blocks.Count
            let pv = paramVRs |> List.map mapVReg |> List.toArray
            let inc = Array.init pv.Length (fun _ -> ResizeArray<PhiIncoming>())
            blocks.Add { Id = id; Instrs = ResizeArray(); Term = None; ParamVRegs = pv; PhiIncomings = inc }
            id

        let paramVRegs = pars |> List.map mapVReg |> List.toArray
        let entryId = newBlock []
        let labelBlocks = Dictionary<string, int>(StringComparer.Ordinal)

        let emitInstr (bid: int) (op: CoreOp<LowCoreOp>) (dst: VRegId) (args: VRegId[]) (eff: EffectKind) (rc: int) =
            blocks.[bid].Instrs.Add
                { Id = allocInstr ()
                  Op = op
                  Dst = dst
                  Args = args
                  Effect = eff
                  RegClass = rc }

        let lowerAtom (bid: int) (preferredRc: int) (a: Atom) : VRegId * int =
            match a with
            | Vreg vr ->
                let v = mapVReg vr
                v, kindToRegClass vr.Kind
            | Lit k ->
                let v = freshVReg preferredRc
                if preferredRc = 1 then
                    let f = BitConverter.Int64BitsToDouble k
                    // Preserve NaN / -0.0 bit-exactness: if NaN or -0.0, keep as Int const?
                    // Only emit CFloat when bit-roundtrip is exact; else bail out safely!
                    if Double.IsNaN f || BitConverter.DoubleToInt64Bits f <> k then
                        failed <- true
                    emitInstr bid (Const (ConstVal.CFloat f)) v [||] Pure 1
                else
                    emitInstr bid (Const (ConstVal.CInt k)) v [||] Pure preferredRc
                v, preferredRc

        let lowerAtoms (bid: int) (preferredRc: int) (atoms: Atom list) : VRegId[] * int[] =
            let n = atoms.Length
            let vs = Array.zeroCreate<VRegId> n
            let rcs = Array.zeroCreate<int> n
            let mutable i = 0
            for a in atoms do
                let v, rc = lowerAtom bid preferredRc a
                vs.[i] <- v
                rcs.[i] <- rc
                i <- i + 1
            vs, rcs

        let rec lowerExpr (curBid: int) (e: Expr) : unit =
            if failed then ()
            else
                match e with
                | LetAtom(dst, atom, rest) ->
                    let dstV = mapVReg dst
                    let dstRc = kindToRegClass dst.Kind
                    match atom with
                    | Lit k when dstRc <> 1 ->
                        emitInstr curBid (Const (ConstVal.CInt k)) dstV [||] Pure dstRc
                    | Lit k ->
                        let f = BitConverter.Int64BitsToDouble k
                        if Double.IsNaN f || BitConverter.DoubleToInt64Bits f <> k then failed <- true
                        emitInstr curBid (Const (ConstVal.CFloat f)) dstV [||] Pure 1
                    | Vreg src ->
                        let srcV = mapVReg src
                        let srcRc = kindToRegClass src.Kind
                        if srcRc = dstRc then
                            emitInstr curBid Copy dstV [| srcV |] Pure dstRc
                        else
                            // Kind-changing copy (e.g. Int -> Value): preserve via BitCast!
                            emitInstr curBid (BitCast dstRc) dstV [| srcV |] Pure dstRc
                    lowerExpr curBid rest

                | LetPrim(dst, prim, args, rest) ->
                    let dstV = mapVReg dst
                    let dstRc = kindToRegClass dst.Kind
                    // Infer preferred RegClass for any literal args from sibling VReg args or op
                    let prefRc =
                        match prim with
                        | LowIntrinsic (FloatAdd | FloatSub | FloatMul | FloatDiv | FloatMin | FloatMax | FloatSqrt | FloatCmp) -> 1
                        | LowOp _ ->
                            args
                            |> List.tryPick (function Vreg vr -> Some (kindToRegClass vr.Kind) | Lit _ -> None)
                            |> Option.defaultValue 0
                        | _ -> 0
                    let argVs, argRcs = lowerAtoms curBid prefRc args
                    match prim with
                    | LowOp op ->
                        match tryLowerCoreBinOp op argRcs dstRc with
                        | ValueSome cop ->
                            emitInstr curBid cop dstV argVs Pure dstRc
                        | ValueNone ->
                            emitInstr curBid (Custom (LowPrim prim)) dstV argVs (effectOfPrim prim) dstRc
                    | LowIntrinsic (FloatAdd | FloatSub | FloatMul | FloatDiv as fi)
                        when argVs.Length = 2 && argRcs.[0] = 1 && argRcs.[1] = 1 && dstRc = 1 ->
                        let cop =
                            match fi with
                            | FloatAdd -> FAdd | FloatSub -> FSub | FloatMul -> FMul | _ -> FDiv
                        emitInstr curBid cop dstV argVs Pure 1
                    | _ ->
                        emitInstr curBid (Custom (LowPrim prim)) dstV argVs (effectOfPrim prim) dstRc
                    lowerExpr curBid rest

                | LetLoad(dst, width, ptr, rest) ->
                    let dstV = mapVReg dst
                    let dstRc = kindToRegClass dst.Kind
                    let ptrV, _ = lowerAtom curBid 2 ptr
                    let op = if width = W64 then CoreOp.Load else Custom (LowLoad width)
                    emitInstr curBid op dstV [| ptrV |] ReadMemory dstRc
                    lowerExpr curBid rest

                | Store(width, ptr, value, rest) ->
                    let ptrV, _ = lowerAtom curBid 2 ptr
                    let valV, _ = lowerAtom curBid 0 value
                    let op = if width = W64 then CoreOp.Store else Custom (LowStore width)
                    emitInstr curBid op VRegId.invalid [| ptrV; valV |] WriteMemory 0
                    lowerExpr curBid rest

                | LetPtrAdd(dst, ptr, off, rest) ->
                    let dstV = mapVReg dst
                    let dstRc = kindToRegClass dst.Kind
                    let ptrV, _ = lowerAtom curBid 2 ptr
                    let offV, _ = lowerAtom curBid 0 off
                    emitInstr curBid (Custom LowPtrAdd) dstV [| ptrV; offV |] Pure dstRc
                    lowerExpr curBid rest

                | LetStackAlloc(dst, bytes, rest) ->
                    let dstV = mapVReg dst
                    let dstRc = kindToRegClass dst.Kind
                    emitInstr curBid (Custom (LowStackAlloc bytes)) dstV [||] Pure dstRc
                    lowerExpr curBid rest

                | LetHeapLoad(dst, width, ptr, off, rest) ->
                    let dstV = mapVReg dst
                    let dstRc = kindToRegClass dst.Kind
                    let ptrV, _ = lowerAtom curBid 3 ptr
                    emitInstr curBid (Custom (LowHeapLoad(width, off))) dstV [| ptrV |] ReadMemory dstRc
                    lowerExpr curBid rest

                | HeapStore(width, ptr, off, value, rest) ->
                    let ptrV, _ = lowerAtom curBid 3 ptr
                    let valV, _ = lowerAtom curBid 0 value
                    emitInstr curBid (Custom (LowHeapStore(width, off))) VRegId.invalid [| ptrV; valV |] WriteMemory 0
                    lowerExpr curBid rest

                | LetHeapRecord(dst, recd, elems, rest) ->
                    let dstV = mapVReg dst
                    let dstRc = kindToRegClass dst.Kind
                    let elemVs, _ = lowerAtoms curBid 0 elems
                    emitInstr curBid (Custom (LowHeapRecord recd)) dstV elemVs Barrier dstRc
                    lowerExpr curBid rest

                | ThrowWithUnwind(ctxAddr, value) ->
                    let ctxV, _ = lowerAtom curBid 0 ctxAddr
                    let valV, _ = lowerAtom curBid 0 value
                    emitInstr curBid (Custom LowThrowWithUnwind) VRegId.invalid [| ctxV; valV |] Barrier 0
                    blocks.[curBid].Term <- Some Unreachable

                | Call(dst, fnName, args, rest) ->
                    let dstV = mapVReg dst
                    let dstRc = kindToRegClass dst.Kind
                    let argVs, _ = lowerAtoms curBid 0 args
                    emitInstr curBid (Custom (LowCall fnName)) dstV argVs Barrier dstRc
                    lowerExpr curBid rest

                | CallIndirect(dst, addr, args, rest) ->
                    let dstV = mapVReg dst
                    let dstRc = kindToRegClass dst.Kind
                    let addrV, _ = lowerAtom curBid 0 addr
                    let argVs, _ = lowerAtoms curBid 0 args
                    let allArgs = Array.zeroCreate<VRegId> (argVs.Length + 1)
                    allArgs.[0] <- addrV
                    Array.Copy(argVs, 0, allArgs, 1, argVs.Length)
                    emitInstr curBid (Custom LowCallIndirect) dstV allArgs Barrier dstRc
                    lowerExpr curBid rest

                | CallDirect(dst, addr, args, rest) ->
                    let dstV = mapVReg dst
                    let dstRc = kindToRegClass dst.Kind
                    let argVs, _ = lowerAtoms curBid 0 args
                    emitInstr curBid (Custom (LowCallDirect addr)) dstV argVs Barrier dstRc
                    lowerExpr curBid rest

                | TailCall(fnName, args) ->
                    let argVs, _ = lowerAtoms curBid 0 args
                    emitInstr curBid (Custom (LowTailCall fnName)) VRegId.invalid argVs Barrier 0
                    blocks.[curBid].Term <- Some (SsaTerm.Return ValueNone)

                | CaseRawBool(cond, thn, els) ->
                    let condV, _ = lowerAtom curBid 0 cond
                    let tBid = newBlock []
                    let fBid = newBlock []
                    blocks.[curBid].Term <- Some (Branch(condV, BlockId.ofIndex tBid, BlockId.ofIndex fBid))
                    lowerExpr tBid thn
                    lowerExpr fBid els

                | Return atom ->
                    let rv, _ = lowerAtom curBid 0 atom
                    blocks.[curBid].Term <- Some (SsaTerm.Return (ValueSome rv))

                | Goto name ->
                    match labelBlocks.TryGetValue name with
                    | true, tgtBid ->
                        if blocks.[tgtBid].ParamVRegs.Length <> 0 then failed <- true
                        else blocks.[curBid].Term <- Some (Jump (BlockId.ofIndex tgtBid))
                    | false, _ -> failed <- true

                | GotoArgs(name, args) ->
                    match labelBlocks.TryGetValue name with
                    | true, tgtBid ->
                        let tgt = blocks.[tgtBid]
                        if tgt.ParamVRegs.Length <> args.Length then failed <- true
                        else
                            let mutable i = 0
                            for a in args do
                                let pRc = vregRc.[VRegId.index tgt.ParamVRegs.[i]]
                                let av, aRc = lowerAtom curBid pRc a
                                let finalAv =
                                    if aRc = pRc then av
                                    else
                                        let cv = freshVReg pRc
                                        emitInstr curBid (BitCast pRc) cv [| av |] Pure pRc
                                        cv
                                tgt.PhiIncomings.[i].Add { Pred = BlockId.ofIndex curBid; Value = finalAv }
                                i <- i + 1
                            blocks.[curBid].Term <- Some (Jump (BlockId.ofIndex tgtBid))
                    | false, _ -> failed <- true

                | Label(name, b) ->
                    let lblBid = newBlock []
                    labelBlocks.[name] <- lblBid
                    blocks.[curBid].Term <- Some (Jump (BlockId.ofIndex lblBid))
                    lowerExpr lblBid b

                | MultiLabel mlBlocks ->
                    match mlBlocks with
                    | [] -> failed <- true
                    | _ ->
                        // Pre-allocate all blocks in this MultiLabel group
                        let bids = Array.zeroCreate<int> mlBlocks.Length
                        let mutable idx = 0
                        for (name, ps, _) in mlBlocks do
                            let bid = newBlock ps
                            labelBlocks.[name] <- bid
                            bids.[idx] <- bid
                            idx <- idx + 1
                        // Entry of MultiLabel is block 0 (must have 0 params!)
                        if blocks.[bids.[0]].ParamVRegs.Length <> 0 then
                            failed <- true
                        else
                            blocks.[curBid].Term <- Some (Jump (BlockId.ofIndex bids.[0]))
                            idx <- 0
                            for (_, _, b) in mlBlocks do
                                lowerExpr bids.[idx] b
                                idx <- idx + 1
                | _ -> failed <- true

        lowerExpr entryId body
        if failed then None
        else
            // Ensure every block has a terminator & build SsaFunc
            let nBlks = blocks.Count
            let ssaBlocks = DenseMap.createForBlocks nBlks
            for bi = 0 to nBlks - 1 do
                let bb = blocks.[bi]
                let term = match bb.Term with Some t -> t | None -> Unreachable
                let phis =
                    Array.init bb.ParamVRegs.Length (fun k ->
                        { OrigVar = bb.ParamVRegs.[k]
                          Result = bb.ParamVRegs.[k]
                          Incoming = bb.PhiIncomings.[k].ToArray() })
                DenseMap.set ssaBlocks (BlockId.ofIndex bi)
                    { Id = BlockId.ofIndex bi
                      Phis = phis
                      Instrs = bb.Instrs.ToArray()
                      Term = term }

            let paramRcMap = DenseMap.createForVRegs nextVReg
            for p in paramVRegs do
                DenseMap.set paramRcMap p vregRc.[VRegId.index p]

            let fn : SsaFunc<LowCoreOp> =
                { Entry = BlockId.ofIndex entryId
                  BlockCount = nBlks
                  VRegCount = nextVReg
                  NextInstrId = nextInstr
                  Params = paramVRegs
                  ParamRegClasses = paramRcMap
                  Blocks = ssaBlocks }

            // Prune unreachable phi predecessors (if any dead block had a GotoArgs to a live label)
            let cfg = SsaGraph.toCfgView fn
            let rpo = Cfg.rpo cfg
            let reachable = DenseBitset.createForBlocks nBlks
            for b in rpo do DenseBitset.add reachable b

            let cleanedBlocks = DenseMap.createForBlocks nBlks
            for bi = 0 to nBlks - 1 do
                let bid = BlockId.ofIndex bi
                match DenseMap.tryGet fn.Blocks bid with
                | ValueSome blk ->
                    if blk.Phis.Length = 0 then
                        DenseMap.set cleanedBlocks bid blk
                    else
                        let cleanedPhis =
                            blk.Phis
                            |> Array.map (fun phi ->
                                let kept = phi.Incoming |> Array.filter (fun inc -> DenseBitset.contains reachable inc.Pred)
                                { phi with Incoming = kept })
                        DenseMap.set cleanedBlocks bid { blk with Phis = cleanedPhis }
                | ValueNone -> ()

            let cleanedFn = { fn with Blocks = cleanedBlocks }
            // Exact natural-loop check: run Core SSA on all loop functions plus non-trivial
            // memory-bearing functions (`>= 12` nodes for BasicAA MemOpt forwarding/DSE).
            // Skip tiny loop-free pure functions so LowIR micro-passes stay fast and lossless.
            let allowNoLoop = Environment.GetEnvironmentVariable("JS_LOWIR_CORE_NO_LOOP") = "1"
            let cleanedCfg = SsaGraph.toCfgView cleanedFn
            let cleanedDom = Dominators.compute cleanedCfg
            let loops = Cfg.naturalLoops cleanedCfg cleanedDom
            if loops.Length = 0 && not (allowNoLoop && hasMemOps && nodes >= 12) then
                None
            else
                // Hard input SSA verification: if anything is non-SSA or malformed, bail out cleanly!
                let errs = SsaGraph.verifyDetailed cleanedFn
                if List.isEmpty errs then Some cleanedFn
                else None

// ============================================================================
// Step 2: Reconstruct Optimized SsaFunc<LowCoreOp> -> LowIR.Expr
// ============================================================================

let private coreOpToLowPrim (op: CoreOp<LowCoreOp>) : Primop option =
    match op with
    | CoreOp.Add -> Some (LowOp (IAdd W64))
    | CoreOp.Sub -> Some (LowOp (ISub W64))
    | CoreOp.Mul -> Some (LowOp (IMul W64))
    | CoreOp.And -> Some (LowOp (IAnd W64))
    | CoreOp.Or -> Some (LowOp (IOr W64))
    | CoreOp.Xor -> Some (LowOp (IXor W64))
    | CoreOp.Shl -> Some (LowOp (IShl W64))
    | CoreOp.AShr -> Some (LowOp (IShr W64))
    | CoreOp.LShr -> Some (LowOp (IShrU W64))
    | CoreOp.CmpEq -> Some (LowOp (ICmp (W64, Eq)))
    | CoreOp.CmpNe -> Some (LowOp (ICmp (W64, Ne)))
    | CoreOp.CmpLt -> Some (LowOp (ICmp (W64, Lt)))
    | CoreOp.CmpLe -> Some (LowOp (ICmp (W64, Le)))
    | CoreOp.CmpGt -> Some (LowOp (ICmp (W64, Gt)))
    | CoreOp.CmpGe -> Some (LowOp (ICmp (W64, Ge)))
    | CoreOp.UCmpLt -> Some (LowOp (ICmpU (W64, Lt)))
    | CoreOp.UCmpLe -> Some (LowOp (ICmpU (W64, Le)))
    | CoreOp.UCmpGt -> Some (LowOp (ICmpU (W64, Gt)))
    | CoreOp.UCmpGe -> Some (LowOp (ICmpU (W64, Ge)))
    | CoreOp.FAdd -> Some (LowIntrinsic FloatAdd)
    | CoreOp.FSub -> Some (LowIntrinsic FloatSub)
    | CoreOp.FMul -> Some (LowIntrinsic FloatMul)
    | CoreOp.FDiv -> Some (LowIntrinsic FloatDiv)
    | IntBin (IntWidth.W32, ib) ->
        match ib with
        | IntBinOp.Add -> Some (LowOp (IAdd W32))
        | IntBinOp.Sub -> Some (LowOp (ISub W32))
        | IntBinOp.Mul -> Some (LowOp (IMul W32))
        | IntBinOp.And -> Some (LowOp (IAnd W32))
        | IntBinOp.Or -> Some (LowOp (IOr W32))
        | IntBinOp.Xor -> Some (LowOp (IXor W32))
        | IntBinOp.Shl -> Some (LowOp (IShl W32))
        | IntBinOp.AShr -> Some (LowOp (IShr W32))
        | IntBinOp.LShr -> Some (LowOp (IShrU W32))
        | IntBinOp.CmpEq -> Some (LowOp (ICmp (W32, Eq)))
        | IntBinOp.CmpNe -> Some (LowOp (ICmp (W32, Ne)))
        | IntBinOp.CmpLt -> Some (LowOp (ICmp (W32, Lt)))
        | IntBinOp.CmpLe -> Some (LowOp (ICmp (W32, Le)))
        | IntBinOp.CmpGt -> Some (LowOp (ICmp (W32, Gt)))
        | IntBinOp.CmpGe -> Some (LowOp (ICmp (W32, Ge)))
        | IntBinOp.UCmpLt -> Some (LowOp (ICmpU (W32, Lt)))
        | IntBinOp.UCmpLe -> Some (LowOp (ICmpU (W32, Le)))
        | IntBinOp.UCmpGt -> Some (LowOp (ICmpU (W32, Gt)))
        | IntBinOp.UCmpGe -> Some (LowOp (ICmpU (W32, Ge)))
        | _ -> None
    | Custom (LowPrim p) -> Some p
    | _ -> None

let mutable private nextCoreLabelUid : int64 = 0L

let private tryCoreToLowIr (pars: VReg list) (fn: SsaFunc<LowCoreOp>) : Expr option =
    let cfg = SsaGraph.toCfgView fn
    let rpo = Cfg.rpo cfg
    if rpo.Length = 0 then None
    else
        let nBlks = fn.BlockCount
        let vCount = fn.VRegCount
        let regClasses = SsaGraph.collectRegClasses fn
        let entryIdx = BlockId.index fn.Entry

        // Ensure entry block has 0 phis
        match DenseMap.tryGet fn.Blocks fn.Entry with
        | ValueSome eBlk when eBlk.Phis.Length > 0 -> None
        | ValueNone -> None
        | ValueSome _ ->

        let uid = System.Threading.Interlocked.Increment(&nextCoreLabelUid)
        let lblName (bid: BlockId) = sprintf "c%d$%d" uid (BlockId.index bid)

        // Map Ssa VRegId -> base LowIR VReg, preserving original parameter VReg IDs!
        let vregOf = Array.zeroCreate<VReg> vCount
        let isParamVReg = Array.zeroCreate<bool> vCount
        let maxParamId = pars |> List.fold (fun m p -> max m p.Id) 0
        let mutable nextLowId = maxParamId + 1
        let assigned = Array.zeroCreate<bool> vCount

        for i = 0 to fn.Params.Length - 1 do
            let vi = VRegId.index fn.Params.[i]
            vregOf.[vi] <- pars.[i]
            isParamVReg.[vi] <- true
            assigned.[vi] <- true

        for vi = 0 to vCount - 1 do
            if not assigned.[vi] then
                let rc = DenseMap.getOr regClasses (VRegId.ofIndex vi) 0
                vregOf.[vi] <- VReg.stated nextLowId (regClassToKind rc)
                nextLowId <- nextLowId + 1

        let allocFreshLowVReg (rc: int) : VReg =
            let v = VReg.stated nextLowId (regClassToKind rc)
            nextLowId <- nextLowId + 1
            v

        // Collect all pure constant VRegs (inlined at use sites) and reachable predecessor counts.
        let constAtomOf = Dictionary<int, Atom>()
        let predCount = Array.zeroCreate<int> nBlks
        predCount.[entryIdx] <- 1 // implicit function entry edge

        for bid in rpo do
            match DenseMap.tryGet fn.Blocks bid with
            | ValueSome blk ->
                for ins in blk.Instrs do
                    match ins.Op with
                    | Const (ConstVal.CInt k) -> constAtomOf.[VRegId.index ins.Dst] <- Lit k
                    | Const (ConstVal.CBool b) -> constAtomOf.[VRegId.index ins.Dst] <- Lit (if b then 1L else 0L)
                    | Const (ConstVal.CFloat f) -> constAtomOf.[VRegId.index ins.Dst] <- Lit (BitConverter.DoubleToInt64Bits f)
                    | _ -> ()
                match blk.Term with
                | Jump t ->
                    let ti = BlockId.index t
                    if ti >= 0 && ti < nBlks then predCount.[ti] <- predCount.[ti] + 1
                | Branch(_, t, f) ->
                    let ti = BlockId.index t
                    let fi = BlockId.index f
                    if ti >= 0 && ti < nBlks then predCount.[ti] <- predCount.[ti] + 1
                    if fi >= 0 && fi < nBlks then predCount.[fi] <- predCount.[fi] + 1
                | _ -> ()
            | ValueNone -> ()

        // Single-predecessor zero-phi blocks (other than entry) are INLINED directly into
        // their unique predecessor's Jump/CaseRawBool arm so emitted LowIR keeps canonical
        // tree structure (enabling diamond CMOV/CSEL and eliminating empty trampolines!).
        // All remaining blocks become MultiLabel blocks.
        let isMultiLabel = Array.zeroCreate<bool> nBlks
        isMultiLabel.[entryIdx] <- true
        let multiLabelBlocks = ResizeArray<BlockId>()
        for bid in rpo do
            let bi = BlockId.index bid
            match DenseMap.tryGet fn.Blocks bid with
            | ValueSome blk ->
                if bi = entryIdx || predCount.[bi] > 1 || blk.Phis.Length > 0 then
                    isMultiLabel.[bi] <- true
                    multiLabelBlocks.Add bid
            | ValueNone -> ()

        // Closed Lexical Live-In Lifting:
        // For every non-entry MultiLabel block M, collect all SSA VRegs used in M's inlined
        // tree (including arguments passed to outgoing MultiLabel jumps) that are NOT constants,
        // NOT function parameters, NOT M's phi results, and NOT defined in M's inlined tree.
        // Propagate backwards across MultiLabel jump edges to a fixpoint, then lift each extra
        // live-in VReg to a fresh VReg parameter of M!
        let treeDefs = Array.init nBlks (fun _ -> HashSet<int>())
        let treeUses = Array.init nBlks (fun _ -> HashSet<int>())
        let treeOutML = Array.init nBlks (fun _ -> HashSet<int>())

        let recordUse (uses: HashSet<int>) (defs: HashSet<int>) (v: VRegId) =
            let vi = VRegId.index v
            if vi >= 0 && vi < vCount && not isParamVReg.[vi] && not (constAtomOf.ContainsKey vi) && not (defs.Contains vi) then
                uses.Add vi |> ignore

        let rec scanInlineTree (rootBi: int) (bid: BlockId) =
            let defs = treeDefs.[rootBi]
            let uses = treeUses.[rootBi]
            let outs = treeOutML.[rootBi]
            match DenseMap.tryGet fn.Blocks bid with
            | ValueNone -> ()
            | ValueSome blk ->
                if BlockId.index bid = rootBi then
                    for phi in blk.Phis do
                        if VRegId.isValid phi.Result then defs.Add(VRegId.index phi.Result) |> ignore
                for ins in blk.Instrs do
                    match ins.Op with
                    | Const _ -> ()
                    | _ ->
                        for a in ins.Args do recordUse uses defs a
                        if VRegId.isValid ins.Dst then defs.Add(VRegId.index ins.Dst) |> ignore
                let handleTarget (tgtBid: BlockId) =
                    let ti = BlockId.index tgtBid
                    if isMultiLabel.[ti] then
                        outs.Add ti |> ignore
                        // Record phi incoming values from `bid` into `tgtBid`!
                        match DenseMap.tryGet fn.Blocks tgtBid with
                        | ValueSome tBlk ->
                            let fromIdx = BlockId.index bid
                            for phi in tBlk.Phis do
                                for inc in phi.Incoming do
                                    if BlockId.index inc.Pred = fromIdx then
                                        recordUse uses defs inc.Value
                        | ValueNone -> ()
                    else
                        scanInlineTree rootBi tgtBid
                match blk.Term with
                | Jump t -> handleTarget t
                | Branch(c, t, f) ->
                    recordUse uses defs c
                    handleTarget t
                    handleTarget f
                | SsaTerm.Return (ValueSome r) -> recordUse uses defs r
                | SsaTerm.Return ValueNone | Unreachable -> ()

        for bid in multiLabelBlocks do
            scanInlineTree (BlockId.index bid) bid

        // Fixpoint: liveIn[M] = treeUses[M] U (U_{S in treeOutML[M]} (liveIn[S] \ treeDefs[M]))
        let extraLiveInSet = Array.init nBlks (fun bi -> HashSet<int>(treeUses.[bi]))
        let mutable fpChanged = true
        while fpChanged do
            fpChanged <- false
            for i = multiLabelBlocks.Count - 1 downto 0 do
                let mi = BlockId.index multiLabelBlocks.[i]
                if mi <> entryIdx then
                    let defsM = treeDefs.[mi]
                    let liveM = extraLiveInSet.[mi]
                    for si in treeOutML.[mi] do
                        if si <> entryIdx then
                            for v in extraLiveInSet.[si] do
                                if not (defsM.Contains v) && liveM.Add v then
                                    fpChanged <- true

        // Materialize deterministic sorted extra live-in arrays + fresh LowIR VReg bindings per MultiLabel block!
        let extraLiveIns = Array.init nBlks (fun _ -> [||] : int[])
        let extraParamMap = Array.init nBlks (fun _ -> Dictionary<int, VReg>())
        for bid in multiLabelBlocks do
            let bi = BlockId.index bid
            if bi <> entryIdx && extraLiveInSet.[bi].Count > 0 then
                let arr = extraLiveInSet.[bi] |> Seq.toArray
                Array.Sort arr
                extraLiveIns.[bi] <- arr
                let pm = extraParamMap.[bi]
                for vi in arr do
                    let rc = DenseMap.getOr regClasses (VRegId.ofIndex vi) 0
                    pm.[vi] <- allocFreshLowVReg rc

        let atomIn (env: Dictionary<int, VReg>) (v: VRegId) : Atom =
            let vi = VRegId.index v
            match constAtomOf.TryGetValue vi with
            | true, lit -> lit
            | false, _ ->
                match env.TryGetValue vi with
                | true, lifted -> Vreg lifted
                | false, _ -> Vreg vregOf.[vi]

        let mutable unsupported = false

        let rec emitEdge (env: Dictionary<int, VReg>) (fromBid: BlockId) (tgtBid: BlockId) : Expr =
            let ti = BlockId.index tgtBid
            if not isMultiLabel.[ti] then
                // Inline single-predecessor zero-phi block directly!
                buildTreeExpr env tgtBid
            else
                match DenseMap.tryGet fn.Blocks tgtBid with
                | ValueSome tBlk ->
                    let fromIdx = BlockId.index fromBid
                    let phiArgs =
                        [ for phi in tBlk.Phis do
                            let mutable found = Lit 0L
                            for inc in phi.Incoming do
                                if BlockId.index inc.Pred = fromIdx then
                                    found <- atomIn env inc.Value
                            yield found ]
                    let extraArgs =
                        [ for vi in extraLiveIns.[ti] do
                            yield atomIn env (VRegId.ofIndex vi) ]
                    let allArgs = phiArgs @ extraArgs
                    if List.isEmpty allArgs then Goto (lblName tgtBid)
                    else GotoArgs(lblName tgtBid, allArgs)
                | ValueNone -> Goto (lblName tgtBid)

        and buildTreeExpr (env: Dictionary<int, VReg>) (bid: BlockId) : Expr =
            match DenseMap.tryGet fn.Blocks bid with
            | ValueNone -> Return (Lit 0L)
            | ValueSome blk ->
                let atomOf v = atomIn env v
                let lowVReg (v: VRegId) = vregOf.[VRegId.index v]
                let nIns = blk.Instrs.Length
                let lastIsTailCall =
                    nIns > 0
                    && blk.Term = SsaTerm.Return ValueNone
                    && match blk.Instrs.[nIns - 1].Op with Custom (LowTailCall _) -> true | _ -> false
                let lastIsThrowUnwind =
                    nIns > 0
                    && blk.Term = Unreachable
                    && match blk.Instrs.[nIns - 1].Op with Custom LowThrowWithUnwind -> true | _ -> false
                let instrCount, initAcc =
                    if lastIsTailCall then
                        let tc = blk.Instrs.[nIns - 1]
                        match tc.Op with
                        | Custom (LowTailCall fnName) ->
                            nIns - 1, TailCall(fnName, tc.Args |> Array.map atomOf |> Array.toList)
                        | _ -> failwith "unreachable"
                    elif lastIsThrowUnwind then
                        let tw = blk.Instrs.[nIns - 1]
                        if tw.Args.Length = 2 then
                            nIns - 1, ThrowWithUnwind(atomOf tw.Args.[0], atomOf tw.Args.[1])
                        else
                            unsupported <- true
                            nIns - 1, Return (Lit 0L)
                    else
                        let termExpr =
                            match blk.Term with
                            | Jump t -> emitEdge env bid t
                            | Branch (c, t, f) -> CaseRawBool(atomOf c, emitEdge env bid t, emitEdge env bid f)
                            | SsaTerm.Return (ValueSome r) -> Return (atomOf r)
                            | SsaTerm.Return ValueNone -> Return (Lit 0L)
                            | Unreachable -> Return (Lit 0L)
                        nIns, termExpr
                let mutable acc = initAcc

                for ii = instrCount - 1 downto 0 do
                    let ins = blk.Instrs.[ii]
                    match ins.Op with
                    | Const _ -> ()
                    | Copy | BitCast _ ->
                        if ins.Args.Length = 1 && VRegId.isValid ins.Dst then
                            acc <- LetAtom(lowVReg ins.Dst, atomOf ins.Args.[0], acc)
                        else unsupported <- true
                    | CoreOp.Neg when ins.Args.Length = 1 && VRegId.isValid ins.Dst ->
                        acc <- LetPrim(lowVReg ins.Dst, LowOp (ISub W64), [ Lit 0L; atomOf ins.Args.[0] ], acc)
                    | CoreOp.BitNot when ins.Args.Length = 1 && VRegId.isValid ins.Dst ->
                        acc <- LetPrim(lowVReg ins.Dst, LowOp (IXor W64), [ atomOf ins.Args.[0]; Lit -1L ], acc)
                    | IntUn (IntWidth.W32, IntUnOp.Neg) when ins.Args.Length = 1 && VRegId.isValid ins.Dst ->
                        acc <- LetPrim(lowVReg ins.Dst, LowOp (ISub W32), [ Lit 0L; atomOf ins.Args.[0] ], acc)
                    | IntUn (IntWidth.W32, IntUnOp.BitNot) when ins.Args.Length = 1 && VRegId.isValid ins.Dst ->
                        acc <- LetPrim(lowVReg ins.Dst, LowOp (IXor W32), [ atomOf ins.Args.[0]; Lit -1L ], acc)
                    | CoreOp.Load when ins.Args.Length = 1 && VRegId.isValid ins.Dst ->
                        acc <- LetLoad(lowVReg ins.Dst, W64, atomOf ins.Args.[0], acc)
                    | CoreOp.Store when ins.Args.Length = 2 ->
                        acc <- Store(W64, atomOf ins.Args.[0], atomOf ins.Args.[1], acc)
                    | Custom (LowLoad w) when ins.Args.Length = 1 && VRegId.isValid ins.Dst ->
                        acc <- LetLoad(lowVReg ins.Dst, w, atomOf ins.Args.[0], acc)
                    | Custom (LowStore w) when ins.Args.Length = 2 ->
                        acc <- Store(w, atomOf ins.Args.[0], atomOf ins.Args.[1], acc)
                    | Custom LowPtrAdd when ins.Args.Length = 2 && VRegId.isValid ins.Dst ->
                        acc <- LetPtrAdd(lowVReg ins.Dst, atomOf ins.Args.[0], atomOf ins.Args.[1], acc)
                    | Custom (LowStackAlloc bytes) when VRegId.isValid ins.Dst ->
                        acc <- LetStackAlloc(lowVReg ins.Dst, bytes, acc)
                    | Custom (LowHeapLoad(w, off)) when ins.Args.Length = 1 && VRegId.isValid ins.Dst ->
                        acc <- LetHeapLoad(lowVReg ins.Dst, w, atomOf ins.Args.[0], off, acc)
                    | Custom (LowHeapStore(w, off)) when ins.Args.Length = 2 ->
                        acc <- HeapStore(w, atomOf ins.Args.[0], off, atomOf ins.Args.[1], acc)
                    | Custom (LowHeapRecord recd) when VRegId.isValid ins.Dst ->
                        acc <- LetHeapRecord(lowVReg ins.Dst, recd, ins.Args |> Array.map atomOf |> Array.toList, acc)
                    | Custom (LowCall fnName) when VRegId.isValid ins.Dst ->
                        acc <- Call(lowVReg ins.Dst, fnName, ins.Args |> Array.map atomOf |> Array.toList, acc)
                    | Custom LowCallIndirect when ins.Args.Length >= 1 && VRegId.isValid ins.Dst ->
                        let callArgs = [ for k = 1 to ins.Args.Length - 1 do yield atomOf ins.Args.[k] ]
                        acc <- CallIndirect(lowVReg ins.Dst, atomOf ins.Args.[0], callArgs, acc)
                    | Custom (LowCallDirect addr) when VRegId.isValid ins.Dst ->
                        acc <- CallDirect(lowVReg ins.Dst, addr, ins.Args |> Array.map atomOf |> Array.toList, acc)
                    | CoreOp.Select when ins.Args.Length = 3 && VRegId.isValid ins.Dst ->
                        let joinLbl = sprintf "csel%d$%d" uid (InstrId.index ins.Id)
                        let dstV = lowVReg ins.Dst
                        let branchExpr =
                            CaseRawBool(
                                atomOf ins.Args.[0],
                                GotoArgs(joinLbl, [ atomOf ins.Args.[1] ]),
                                GotoArgs(joinLbl, [ atomOf ins.Args.[2] ]))
                        acc <- MultiLabel [ (joinLbl + "$e", [], branchExpr); (joinLbl, [ dstV ], acc) ]
                    | other ->
                        match coreOpToLowPrim other with
                        | Some prim when VRegId.isValid ins.Dst ->
                            acc <- LetPrim(lowVReg ins.Dst, prim, ins.Args |> Array.map atomOf |> Array.toList, acc)
                        | _ -> unsupported <- true
                acc

        if multiLabelBlocks.Count = 1 then
            let e = buildTreeExpr extraParamMap.[entryIdx] fn.Entry
            if unsupported then None else Some e
        else
            let mlBlocks =
                [ for bid in multiLabelBlocks do
                    let bi = BlockId.index bid
                    match DenseMap.tryGet fn.Blocks bid with
                    | ValueSome blk ->
                        let phiParams = blk.Phis |> Array.map (fun p -> vregOf.[VRegId.index p.Result]) |> Array.toList
                        let extraParams = extraLiveIns.[bi] |> Array.map (fun vi -> extraParamMap.[bi].[vi]) |> Array.toList
                        yield (lblName bid, phiParams @ extraParams, buildTreeExpr extraParamMap.[bi] bid)
                    | ValueNone -> () ]
            if unsupported then None else Some (MultiLabel mlBlocks)

// ============================================================================
// Step 3: Public Entry Point — Optimize LowIR Function via Rbt.Compiler.Core!
// ============================================================================

let private countInstrs (fn: SsaFunc<LowCoreOp>) : int =
    let rpo = Cfg.rpo (SsaGraph.toCfgView fn)
    let mutable total = 0
    for bid in rpo do
        match DenseMap.tryGet fn.Blocks bid with
        | ValueSome blk -> total <- total + blk.Instrs.Length
        | ValueNone -> ()
    total

let private countLoopReads (fn: SsaFunc<LowCoreOp>) : int =
    let cfg = SsaGraph.toCfgView fn
    let dom = Dominators.compute cfg
    let loops = Cfg.naturalLoops cfg dom
    if loops.Length = 0 then 0
    else
        let inAnyLoop = DenseBitset.createForBlocks fn.BlockCount
        for l in loops do ignore (DenseBitset.unionWith inAnyLoop l.Body)
        let mutable cnt = 0
        for bid in dom.RpoOrder do
            if DenseBitset.contains inAnyLoop bid then
                match DenseMap.tryGet fn.Blocks bid with
                | ValueSome blk ->
                    for ins in blk.Instrs do
                        if ins.Effect = ReadMemory then cnt <- cnt + 1
                | ValueNone -> ()
        cnt

/// Run `Rbt.Compiler.Core` Batch 1+2 + Wave 5 passes (`SCCP`, `InstCombine`, `GVN`,
/// `LICM` + BasicAA/TBAA, `BCE`, `MemOpt` + BasicAA/TBAA, `LSR`, `DCE+CFG`) with
/// `VerifyAfterEveryPass` gated on `JS_CPS_VERIFY=1` / `JS_LOWIR_CORE_VERIFY=1` on an eligible `LowIR` function body!
/// Returns the optimized `LowIR.Expr` (or the original unchanged if ineligible or no win).
let optimizeBody (funcName: string) (pars: VReg list) (body: Expr) : Expr =
    if not (coreOptEnabled ()) then body
    else
        match tryLowerToCore pars body with
        | None -> body
        | Some ssaIn ->
            let instrBefore = countInstrs ssaIn
            let loopReadsBefore = countLoopReads ssaIn
            let bceCounter = ref 0
            let cfg : OptPipelineConfig<LowCoreOp> =
                { Pipeline.defaultOptConfig lowCoreOpTraits with
                    LicmConfig =
                        { MaxHoistPressure = ValueSome 8
                          HoistInvariantLoads = true
                          MaxLoopPasses = 4 }
                    MemOptConfig =
                        MemOpt.withAliasAnalysis lowAliasConfig { MemOpt.defaultConfig<LowCoreOp> with MaxIters = 2 }
                    BceConfig = makeLowBceConfig bceCounter
                    LsrConfig =
                        { Lsr.defaultConfig with
                            MaxNewPhisPerLoop = 3
                            ReduceStandaloneMul = false
                            ReduceShifts = false
                            MaxPasses = 1 }
                    AliasConfig = ValueSome lowAliasConfig
                    DceCfgConfig =
                        { DceCfg.defaultConfig with
                            CoalesceCrossClass = false
                            MaxIters = 2 }
                    EnableInstCombine = true
                    EnableMemOpt = true
                    EnableBce = true
                    EnableLsr = coreOptLsrEnabled ()
                    VerifyAfterEveryPass = coreOptVerifyStrict ()
                    MaxFixpointIters = 2 }
            let ssaOut = Pipeline.standardOptPipeline cfg ssaIn
            let instrAfter = countInstrs ssaOut
            let loopReadsAfter = countLoopReads ssaOut
            match Environment.GetEnvironmentVariable("JS_LOWIR_CORE_TRACE") with
            | null | "" | "0" -> ()
            | filter when filter = "1" || funcName.Contains(filter) ->
                let dumpSsa (tag: string) (f: SsaFunc<LowCoreOp>) =
                    eprintfn "  %s (entry=B%d, params=%A):" tag (BlockId.index f.Entry) (f.Params |> Array.map VRegId.index)
                    for bid in Cfg.rpo (SsaGraph.toCfgView f) do
                        match DenseMap.tryGet f.Blocks bid with
                        | ValueSome blk ->
                            eprintfn "    B%d:" (BlockId.index bid)
                            for p in blk.Phis do
                                let incs = p.Incoming |> Array.map (fun x -> sprintf "B%d:v%d" (BlockId.index x.Pred) (VRegId.index x.Value))
                                eprintfn "      v%d = phi(%s)" (VRegId.index p.Result) (String.concat ", " incs)
                            for ins in blk.Instrs do
                                let args = ins.Args |> Array.map (fun a -> sprintf "v%d" (VRegId.index a))
                                eprintfn "      v%d:rc%d = %A (%s) [%A]" (VRegId.index ins.Dst) ins.RegClass ins.Op (String.concat ", " args) ins.Effect
                            eprintfn "      term: %A" blk.Term
                        | ValueNone -> ()
                eprintfn "[LowIrToCore] %s: instrs %d->%d loopReads %d->%d bce=%d blocks %d->%d"
                    funcName instrBefore instrAfter loopReadsBefore loopReadsAfter bceCounter.Value ssaIn.BlockCount ssaOut.BlockCount
                dumpSsa "IN" ssaIn
                dumpSsa "OUT" ssaOut
            | _ -> ()
            // Only rebuild LowIR if Core actually improved or simplified the function!
            let improved =
                bceCounter.Value > 0
                || instrAfter < instrBefore
                || loopReadsAfter < loopReadsBefore
            if not improved then body
            else
                match tryCoreToLowIr pars ssaOut with
                | None -> body
                | Some outExpr ->
                    let kindErrs = LowIR.verifyKinds funcName pars outExpr
                    if not (List.isEmpty kindErrs) then
                        if coreOptVerifyStrict () then
                            failwithf "LowIrToCore: kind verification failed in %s: %s" funcName (String.concat "; " kindErrs)
                        else body
                    else
                        System.Threading.Interlocked.Increment(&diagCoreOptFuncs) |> ignore
                        if bceCounter.Value > 0 then
                            System.Threading.Interlocked.Add(&diagCoreBceRewrites, int64 bceCounter.Value) |> ignore
                        if loopReadsAfter < loopReadsBefore then
                            System.Threading.Interlocked.Add(&diagCoreLicmLoadsHoisted, int64 (loopReadsBefore - loopReadsAfter)) |> ignore
                        System.Threading.Interlocked.Add(&diagCoreInstrBefore, int64 instrBefore) |> ignore
                        System.Threading.Interlocked.Add(&diagCoreInstrAfter, int64 instrAfter) |> ignore
                        outExpr
