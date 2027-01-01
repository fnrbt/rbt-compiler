namespace Rbt.Compiler.Core

// =============================================================================
// Rbt.Compiler.Core.InstCombine — General Algebraic Simplification,
//                                 Reassociation & FMA Fusion
// =============================================================================
// 100% general-purpose, freestanding (#if RBT clean, zero BCL collections),
// strictly à la carte SSA peephole & algebraic combiner pass:
//   - Integer & bitwise identities (add/sub/mul/div/rem/and/or/xor/shift,
//     pow2 mul->shl, double negation, redundant trunc/cast, select, cmp(x,x),
//     min/max absorption).
//   - Opt-in floating-point Contract / Fast modes (strict IEEE-754 untouched
//     by default!): x+0.0, x*1.0, x/const -> x*(1/const), min/max/clamp
//     absorption, and FMA fusion (add/sub of mul -> fma via generic op hook).
//   - Associative chain reassociation ((x op c1) op c2 -> x op (c1 op c2)).
// =============================================================================

[<Struct; RequireQualifiedAccess>]
type FpMathMode =
    /// Strict IEEE-754: preserves NaN, signed zero, Inf, and rounding exactly.
    | Strict
    /// Contract only: permits FMA contraction (add/sub of mul -> fma) while keeping IEEE identities strict.
    | Contract
    /// Fast math (implies Contract): enables algebraic FP identities, reciprocal multiply,
    /// FMin/FMax/FClamp absorption, FP reassociation, and FMA contraction.
    | Fast

type InstCombineConfig<'CustomOp> =
    { FpMode: FpMathMode
      EnableReassociation: bool
      EnableFmaFusion: bool
      /// Optional generic FMA emitter hook: (a, b, c) -> (op, args).
      /// When ValueNone, emits CoreOp.Fma [| a; b; c |].
      MakeFmaOp: (VRegId -> VRegId -> VRegId -> (CoreOp<'CustomOp> * VRegId[])) voption
      /// Optional target-specific peephole hook:
      /// (instr, defLookup, constLookup) -> ValueSome (newOp, newArgs) or ValueNone.
      TryCombineCustom:
          (SsaInstr<'CustomOp>
              -> (VRegId -> SsaInstr<'CustomOp> voption)
              -> (VRegId -> ConstVal voption)
              -> (CoreOp<'CustomOp> * VRegId[]) voption) voption
      /// Predicate indicating whether `Cast(tag, Cast(tag, x))` simplifies to `Cast(tag, x)`.
      IsIdempotentCast: int -> bool
      MaxIters: int }

module InstCombine =
    let defaultConfig<'CustomOp> : InstCombineConfig<'CustomOp> =
        { FpMode = FpMathMode.Strict
          EnableReassociation = true
          EnableFmaFusion = false
          MakeFmaOp = ValueNone
          TryCombineCustom = ValueNone
          IsIdempotentCast = fun _ -> true
          MaxIters = 4 }

    let contractConfig<'CustomOp> : InstCombineConfig<'CustomOp> =
        { defaultConfig<'CustomOp> with
            FpMode = FpMathMode.Contract
            EnableFmaFusion = true }

    let fastContractConfig<'CustomOp> : InstCombineConfig<'CustomOp> =
        { defaultConfig<'CustomOp> with
            FpMode = FpMathMode.Fast
            EnableFmaFusion = true }

    let private posInf = 1.0 / 0.0
    let private negInf = -1.0 / 0.0

    let private isFiniteFloat (x: float) : bool =
        not (SsaGraph.isFloatNan x) && x <> posInf && x <> negInf

    let private pow2Shift (v: int64) : int voption =
        if v <= 1L || (v &&& (v - 1L)) <> 0L then ValueNone
        else
            let mutable x = v
            let mutable sh = 0
            while x > 1L do
                x <- x >>> 1
                sh <- sh + 1
            ValueSome sh

    let private sameVReg (a: VRegId) (b: VRegId) : bool =
        VRegId.isValid a && VRegId.index a = VRegId.index b

    let private runSingleRound
        (traits: OpTraits<'CustomOp>)
        (config: InstCombineConfig<'CustomOp>)
        (fn: SsaFunc<'CustomOp>) : SsaFunc<'CustomOp> * bool =
        let cfg = SsaGraph.toCfgView fn
        let dom = Dominators.compute cfg
        if dom.DomPreorder.Length = 0 then fn, false
        else
            let mutable nextVReg = fn.VRegCount
            let mutable nextInstrId = fn.NextInstrId
            let mutable changed = false

            // Growable VReg -> def/const/alias tables (freestanding, zero BCL deps)
            let mutable vCap = max 64 (fn.VRegCount * 2 + 64)
            let mutable defArr = Array.zeroCreate<SsaInstr<'CustomOp>> vCap
            let mutable defHas = Array.zeroCreate<byte> vCap
            let mutable constArr = Array.zeroCreate<ConstVal> vCap
            let mutable constHas = Array.zeroCreate<byte> vCap
            let mutable replArr = Array.create vCap -1

            let ensureVCap (idx: int) =
                if idx >= vCap then
                    let mutable nc = vCap * 2
                    while nc <= idx do nc <- nc * 2
                    let nda = Array.zeroCreate<SsaInstr<'CustomOp>> nc
                    let ndh = Array.zeroCreate<byte> nc
                    let nca = Array.zeroCreate<ConstVal> nc
                    let nch = Array.zeroCreate<byte> nc
                    let nra = Array.create nc -1
                    let mutable k = 0
                    while k < vCap do
                        nda.[k] <- defArr.[k]
                        ndh.[k] <- defHas.[k]
                        nca.[k] <- constArr.[k]
                        nch.[k] <- constHas.[k]
                        nra.[k] <- replArr.[k]
                        k <- k + 1
                    defArr <- nda
                    defHas <- ndh
                    constArr <- nca
                    constHas <- nch
                    replArr <- nra
                    vCap <- nc

            let resolveVReg (v0: VRegId) : VRegId =
                let mutable cur = VRegId.index v0
                let mutable steps = 0
                let mutable running = true
                while running && steps < 64 && cur >= 0 && cur < vCap do
                    let nxt = replArr.[cur]
                    if nxt >= 0 && nxt <> cur then
                        cur <- nxt
                        steps <- steps + 1
                    else
                        running <- false
                if cur < 0 then v0 else VRegId.ofIndex cur

            let setAlias (dst: VRegId) (src: VRegId) =
                let di = VRegId.index dst
                let si = VRegId.index (resolveVReg src)
                if di >= 0 && si >= 0 && di <> si then
                    ensureVCap di
                    replArr.[di] <- si
                    changed <- true

            let recordDef (ins: SsaInstr<'CustomOp>) =
                if VRegId.isValid ins.Dst then
                    let di = VRegId.index ins.Dst
                    ensureVCap di
                    defArr.[di] <- ins
                    defHas.[di] <- 1uy
                    match ins.Op with
                    | Const cv ->
                        constArr.[di] <- cv
                        constHas.[di] <- 1uy
                    | _ -> ()

            let lookupDef (v: VRegId) : SsaInstr<'CustomOp> voption =
                let rv = resolveVReg v
                let vi = VRegId.index rv
                if vi >= 0 && vi < vCap && defHas.[vi] <> 0uy then ValueSome defArr.[vi]
                else ValueNone

            let lookupConst (v: VRegId) : ConstVal voption =
                let rv = resolveVReg v
                let vi = VRegId.index rv
                if vi >= 0 && vi < vCap && constHas.[vi] <> 0uy then ValueSome constArr.[vi]
                else ValueNone

            let tryIntConst (v: VRegId) : int64 voption =
                match lookupConst v with
                | ValueSome (ConstVal.CInt k) -> ValueSome k
                | _ -> ValueNone

            let tryBoolConst (v: VRegId) : bool voption =
                match lookupConst v with
                | ValueSome (ConstVal.CBool b) -> ValueSome b
                | _ -> ValueNone

            let tryFloatConst (v: VRegId) : float voption =
                match lookupConst v with
                | ValueSome (ConstVal.CFloat f) -> ValueSome f
                | _ -> ValueNone

            let rec isKnownBoolDepth (depth: int) (v: VRegId) : bool =
                if depth > 8 then false
                else
                    match lookupDef v with
                    | ValueSome d ->
                        match d.Op with
                        | Const (ConstVal.CBool _)
                        | CmpEq | CmpNe | CmpLt | CmpLe | CmpGt | CmpGe
                        | UCmpLt | UCmpLe | UCmpGt | UCmpGe
                        | FCmpEq | FCmpNe | FCmpLt | FCmpLe | FCmpGt | FCmpGe -> true
                        | IntBin(_, (IntBinOp.CmpEq | IntBinOp.CmpNe | IntBinOp.CmpLt | IntBinOp.CmpLe | IntBinOp.CmpGt | IntBinOp.CmpGe | IntBinOp.UCmpLt | IntBinOp.UCmpLe | IntBinOp.UCmpGt | IntBinOp.UCmpGe)) -> true
                        | Copy | BitNot | IntUn(_, IntUnOp.BitNot) when d.Args.Length = 1 ->
                            isKnownBoolDepth (depth + 1) d.Args.[0]
                        | And | Or | Xor
                        | IntBin(_, (IntBinOp.And | IntBinOp.Or | IntBinOp.Xor)) when d.Args.Length = 2 ->
                            isKnownBoolDepth (depth + 1) d.Args.[0] || isKnownBoolDepth (depth + 1) d.Args.[1]
                        | Select when d.Args.Length = 3 ->
                            isKnownBoolDepth (depth + 1) d.Args.[1] && isKnownBoolDepth (depth + 1) d.Args.[2]
                        | _ -> false
                    | ValueNone -> false

            let isKnownBool (v: VRegId) : bool = isKnownBoolDepth 0 v

            let allowContract =
                config.EnableFmaFusion
                && (config.FpMode = FpMathMode.Contract || config.FpMode = FpMathMode.Fast)
            let allowFastFp = config.FpMode = FpMathMode.Fast

            let makeFma (a: VRegId) (b: VRegId) (c: VRegId) : CoreOp<'CustomOp> * VRegId[] =
                match config.MakeFmaOp with
                | ValueSome mk -> mk a b c
                | ValueNone -> Fma, [| a; b; c |]

            let outBlocks = DenseMap.createForBlocks fn.BlockCount

            // Walk blocks in dominator-tree preorder so every dominating definition is visible
            let mutable oi = 0
            while oi < dom.DomPreorder.Length do
                let bid = dom.DomPreorder.[oi]
                match DenseMap.tryGet fn.Blocks bid with
                | ValueNone -> ()
                | ValueSome blk ->
                    let mutable outCap = max 16 (blk.Instrs.Length * 2 + 8)
                    let mutable outBuf = Array.zeroCreate<SsaInstr<'CustomOp>> outCap
                    let mutable outLen = 0

                    let emitInstr (ins: SsaInstr<'CustomOp>) =
                        if outLen >= outCap then
                            let nc = outCap * 2
                            let nb = Array.zeroCreate<SsaInstr<'CustomOp>> nc
                            let mutable k = 0
                            while k < outLen do
                                nb.[k] <- outBuf.[k]
                                k <- k + 1
                            outBuf <- nb
                            outCap <- nc
                        outBuf.[outLen] <- ins
                        outLen <- outLen + 1
                        recordDef ins

                    let emitNewHelper (op: CoreOp<'CustomOp>) (args: VRegId[]) (regClass: int) : VRegId =
                        let vr = VRegId.ofIndex nextVReg
                        nextVReg <- nextVReg + 1
                        let iid = InstrId.ofIndex nextInstrId
                        nextInstrId <- nextInstrId + 1
                        let helper =
                            { Id = iid
                              Op = op
                              Dst = vr
                              Args = args
                              Effect = Pure
                              RegClass = regClass }
                        emitInstr helper
                        vr

                    let emitConst (cv: ConstVal) (regClass: int) : VRegId =
                        emitNewHelper (Const cv) [||] regClass

                    let mutable ii = 0
                    while ii < blk.Instrs.Length do
                        let rawIns = blk.Instrs.[ii]
                        let args = Array.zeroCreate<VRegId> rawIns.Args.Length
                        let mutable j = 0
                        while j < rawIns.Args.Length do
                            args.[j] <- resolveVReg rawIns.Args.[j]
                            j <- j + 1
                        let mutable cur = { rawIns with Args = args }
                        let mutable elided : VRegId voption = ValueNone
                        let mutable didRewrite = false

                        if cur.Effect = Pure || cur.Effect = MayTrap then
                            // 1. Constant folding when all operands are known constants
                            let mutable allConst = cur.Args.Length > 0
                            let constArgs = Array.zeroCreate<ConstVal> cur.Args.Length
                            let mutable k = 0
                            while allConst && k < cur.Args.Length do
                                match lookupConst cur.Args.[k] with
                                | ValueSome cv -> constArgs.[k] <- cv
                                | ValueNone -> allConst <- false
                                k <- k + 1
                            if allConst then
                                match SsaGraph.evalConstOp traits cur.Op constArgs with
                                | ValueSome cv ->
                                    cur <- { cur with Op = Const cv; Args = [||]; Effect = Pure }
                                    didRewrite <- true
                                | ValueNone -> ()

                            // 2. Custom peephole & target fusion hooks (only if not already folded to Const)
                            let isConstOp =
                                match cur.Op with
                                | Const _ -> true
                                | _ -> false

                            if not isConstOp then
                                match config.TryCombineCustom with
                                | ValueSome fnCustom ->
                                    match fnCustom cur lookupDef lookupConst with
                                    | ValueSome (newOp, newArgs) ->
                                        cur <- { cur with Op = newOp; Args = newArgs }
                                        didRewrite <- true
                                    | ValueNone -> ()
                                | ValueNone -> ()

                                match traits.TryFuse cur.Op cur.Args lookupDef with
                                | ValueSome (newOp, newArgs) ->
                                    cur <- { cur with Op = newOp; Args = newArgs }
                                    didRewrite <- true
                                | ValueNone -> ()

                            // 3. Algebraic, bitwise, cast/trunc, select, cmp, min/max/clamp, reassociation, and FMA
                            match cur.Op with
                            | Copy when cur.Effect = Pure && cur.Args.Length = 1 ->
                                elided <- ValueSome cur.Args.[0]

                            // --- Double negation ---
                            | Neg when cur.Args.Length = 1 ->
                                match lookupDef cur.Args.[0] with
                                | ValueSome d when d.Op = Neg && d.Args.Length = 1 ->
                                    elided <- ValueSome d.Args.[0]
                                | _ -> ()

                            | BitNot when cur.Args.Length = 1 ->
                                match lookupDef cur.Args.[0] with
                                | ValueSome d when d.Op = BitNot && d.Args.Length = 1 ->
                                    elided <- ValueSome d.Args.[0]
                                | _ -> ()

                            | FNeg when cur.Args.Length = 1 ->
                                // IEEE-754 exact sign-bit involution: -(-x) === x
                                match lookupDef cur.Args.[0] with
                                | ValueSome d when d.Op = FNeg && d.Args.Length = 1 ->
                                    elided <- ValueSome d.Args.[0]
                                | _ -> ()

                            // --- Redundant Trunc / Cast ---
                            | Trunc bits when cur.Args.Length = 1 ->
                                if bits >= 64 then
                                    elided <- ValueSome cur.Args.[0]
                                else
                                    match lookupDef cur.Args.[0] with
                                    | ValueSome d ->
                                        match d.Op with
                                        | Trunc innerBits when d.Args.Length = 1 ->
                                            if bits >= innerBits then
                                                // Outer wider/equal trunc after narrower trunc is redundant
                                                elided <- ValueSome cur.Args.[0]
                                            else
                                                // Narrower outer trunc subsumes inner wider trunc
                                                cur <- { cur with Args = [| d.Args.[0] |] }
                                                didRewrite <- true
                                        | _ -> ()
                                    | ValueNone -> ()

                            | Cast tag when cur.Args.Length = 1 ->
                                match lookupDef cur.Args.[0] with
                                | ValueSome d ->
                                    match d.Op with
                                    | Cast innerTag when innerTag = tag && config.IsIdempotentCast tag ->
                                        elided <- ValueSome cur.Args.[0]
                                    | _ -> ()
                                | ValueNone -> ()

                            // --- Integer Add ---
                            | Add when cur.Args.Length = 2 ->
                                let a0 = cur.Args.[0]
                                let a1 = cur.Args.[1]
                                match tryIntConst a0, tryIntConst a1 with
                                | _, ValueSome 0L -> elided <- ValueSome a0
                                | ValueSome 0L, _ -> elided <- ValueSome a1
                                | ValueSome c0, ValueNone ->
                                    // Canonicalize constant to RHS: Add(c, x) -> Add(x, c)
                                    cur <- { cur with Args = [| a1; a0 |] }
                                    didRewrite <- true
                                    ignore c0
                                | _ ->
                                    // Check Add(x, Neg(x)) = 0, Add(x, Neg(y)) = Sub(x, y)
                                    let mutable handled = false
                                    match lookupDef a1 with
                                    | ValueSome d1 when d1.Op = Neg && d1.Args.Length = 1 ->
                                        if sameVReg a0 d1.Args.[0] then
                                            cur <- { cur with Op = Const (ConstVal.CInt 0L); Args = [||]; Effect = Pure }
                                            didRewrite <- true
                                            handled <- true
                                        else
                                            cur <- { cur with Op = Sub; Args = [| a0; d1.Args.[0] |] }
                                            didRewrite <- true
                                            handled <- true
                                    | _ -> ()
                                    if not handled then
                                        match lookupDef a0 with
                                        | ValueSome d0 when d0.Op = Neg && d0.Args.Length = 1 ->
                                            if sameVReg a1 d0.Args.[0] then
                                                cur <- { cur with Op = Const (ConstVal.CInt 0L); Args = [||]; Effect = Pure }
                                                didRewrite <- true
                                                handled <- true
                                            else
                                                cur <- { cur with Op = Sub; Args = [| a1; d0.Args.[0] |] }
                                                didRewrite <- true
                                                handled <- true
                                        | _ -> ()
                                    // Reassociation: (x + c1) + c2 -> x + (c1 + c2), (x - c1) + c2 -> x + (c2 - c1)
                                    if not handled && config.EnableReassociation then
                                        match tryIntConst a1, lookupDef a0 with
                                        | ValueSome c2, ValueSome d0 when d0.Args.Length = 2 ->
                                            match d0.Op with
                                            | Add ->
                                                match tryIntConst d0.Args.[1] with
                                                | ValueSome c1 ->
                                                    let sum = c1 + c2
                                                    if sum = 0L then
                                                        elided <- ValueSome d0.Args.[0]
                                                    else
                                                        let cNew = emitConst (ConstVal.CInt sum) cur.RegClass
                                                        cur <- { cur with Args = [| d0.Args.[0]; cNew |] }
                                                        didRewrite <- true
                                                | ValueNone ->
                                                    match tryIntConst d0.Args.[0] with
                                                    | ValueSome c1 ->
                                                        let sum = c1 + c2
                                                        if sum = 0L then
                                                            elided <- ValueSome d0.Args.[1]
                                                        else
                                                            let cNew = emitConst (ConstVal.CInt sum) cur.RegClass
                                                            cur <- { cur with Args = [| d0.Args.[1]; cNew |] }
                                                            didRewrite <- true
                                                    | ValueNone -> ()
                                            | Sub ->
                                                match tryIntConst d0.Args.[1] with
                                                | ValueSome c1 ->
                                                    let diff = c2 - c1
                                                    if diff = 0L then
                                                        elided <- ValueSome d0.Args.[0]
                                                    else
                                                        let cNew = emitConst (ConstVal.CInt diff) cur.RegClass
                                                        cur <- { cur with Args = [| d0.Args.[0]; cNew |] }
                                                        didRewrite <- true
                                                | ValueNone -> ()
                                            | _ -> ()
                                        | _ -> ()

                            // --- Integer Sub ---
                            | Sub when cur.Args.Length = 2 ->
                                let a0 = cur.Args.[0]
                                let a1 = cur.Args.[1]
                                if sameVReg a0 a1 then
                                    cur <- { cur with Op = Const (ConstVal.CInt 0L); Args = [||]; Effect = Pure }
                                    didRewrite <- true
                                else
                                    match tryIntConst a0, tryIntConst a1 with
                                    | _, ValueSome 0L -> elided <- ValueSome a0
                                    | ValueSome 0L, _ ->
                                        cur <- { cur with Op = Neg; Args = [| a1 |] }
                                        didRewrite <- true
                                    | _ ->
                                        let mutable handled = false
                                        match lookupDef a1 with
                                        | ValueSome d1 when d1.Op = Neg && d1.Args.Length = 1 ->
                                            cur <- { cur with Op = Add; Args = [| a0; d1.Args.[0] |] }
                                            didRewrite <- true
                                            handled <- true
                                        | _ -> ()
                                        // (x + y) - y -> x, (y + x) - y -> x
                                        if not handled then
                                            match lookupDef a0 with
                                            | ValueSome d0 when d0.Op = Add && d0.Args.Length = 2 ->
                                                if sameVReg d0.Args.[1] a1 then
                                                    elided <- ValueSome d0.Args.[0]
                                                    handled <- true
                                                elif sameVReg d0.Args.[0] a1 then
                                                    elided <- ValueSome d0.Args.[1]
                                                    handled <- true
                                            | _ -> ()
                                        // Reassociation: (x + c1) - c2 -> x + (c1 - c2), (x - c1) - c2 -> x - (c1 + c2)
                                        if not handled && config.EnableReassociation then
                                            match tryIntConst a1, lookupDef a0 with
                                            | ValueSome c2, ValueSome d0 when d0.Args.Length = 2 ->
                                                match d0.Op with
                                                | Add ->
                                                    match tryIntConst d0.Args.[1] with
                                                    | ValueSome c1 ->
                                                        let diff = c1 - c2
                                                        if diff = 0L then elided <- ValueSome d0.Args.[0]
                                                        else
                                                            let cNew = emitConst (ConstVal.CInt diff) cur.RegClass
                                                            cur <- { cur with Op = Add; Args = [| d0.Args.[0]; cNew |] }
                                                            didRewrite <- true
                                                    | ValueNone -> ()
                                                | Sub ->
                                                    match tryIntConst d0.Args.[1] with
                                                    | ValueSome c1 ->
                                                        let sum = c1 + c2
                                                        if sum = 0L then elided <- ValueSome d0.Args.[0]
                                                        else
                                                            let cNew = emitConst (ConstVal.CInt sum) cur.RegClass
                                                            cur <- { cur with Op = Sub; Args = [| d0.Args.[0]; cNew |] }
                                                            didRewrite <- true
                                                    | ValueNone -> ()
                                                | _ -> ()
                                            | _ -> ()

                            // --- Integer Mul ---
                            | Mul when cur.Args.Length = 2 ->
                                let a0 = cur.Args.[0]
                                let a1 = cur.Args.[1]
                                match tryIntConst a0, tryIntConst a1 with
                                | ValueSome 0L, _ | _, ValueSome 0L ->
                                    cur <- { cur with Op = Const (ConstVal.CInt 0L); Args = [||]; Effect = Pure }
                                    didRewrite <- true
                                | _, ValueSome 1L -> elided <- ValueSome a0
                                | ValueSome 1L, _ -> elided <- ValueSome a1
                                | _, ValueSome -1L ->
                                    cur <- { cur with Op = Neg; Args = [| a0 |] }
                                    didRewrite <- true
                                | ValueSome -1L, _ ->
                                    cur <- { cur with Op = Neg; Args = [| a1 |] }
                                    didRewrite <- true
                                | _, ValueSome k ->
                                    let mutable reassociated = false
                                    if config.EnableReassociation then
                                        match lookupDef a0 with
                                        | ValueSome d0 when d0.Op = Mul && d0.Args.Length = 2 ->
                                            match tryIntConst d0.Args.[1] with
                                            | ValueSome c1 ->
                                                let prod = c1 * k
                                                if prod = 0L then
                                                    cur <- { cur with Op = Const (ConstVal.CInt 0L); Args = [||]; Effect = Pure }
                                                elif prod = 1L then
                                                    elided <- ValueSome d0.Args.[0]
                                                else
                                                    let cNew = emitConst (ConstVal.CInt prod) cur.RegClass
                                                    cur <- { cur with Args = [| d0.Args.[0]; cNew |] }
                                                didRewrite <- true
                                                reassociated <- true
                                            | ValueNone -> ()
                                        | _ -> ()
                                    if not reassociated then
                                        match pow2Shift k with
                                        | ValueSome sh ->
                                            let shReg = emitConst (ConstVal.CInt (int64 sh)) cur.RegClass
                                            cur <- { cur with Op = Shl; Args = [| a0; shReg |] }
                                            didRewrite <- true
                                        | ValueNone -> ()
                                | ValueSome k, ValueNone ->
                                    match pow2Shift k with
                                    | ValueSome sh ->
                                        let shReg = emitConst (ConstVal.CInt (int64 sh)) cur.RegClass
                                        cur <- { cur with Op = Shl; Args = [| a1; shReg |] }
                                        didRewrite <- true
                                    | ValueNone ->
                                        // Canonicalize constant to RHS
                                        cur <- { cur with Args = [| a1; a0 |] }
                                        didRewrite <- true
                                | ValueNone, ValueNone -> ()

                            // --- Integer Div / Rem (trap-safe) ---
                            | SDiv | UDiv when cur.Args.Length = 2 ->
                                match tryIntConst cur.Args.[1] with
                                | ValueSome 1L -> elided <- ValueSome cur.Args.[0]
                                | _ -> ()

                            | SRem | URem when cur.Args.Length = 2 ->
                                match tryIntConst cur.Args.[1] with
                                | ValueSome 1L ->
                                    cur <- { cur with Op = Const (ConstVal.CInt 0L); Args = [||]; Effect = Pure }
                                    didRewrite <- true
                                | _ -> ()

                            // --- Bitwise And ---
                            | And when cur.Args.Length = 2 ->
                                let a0 = cur.Args.[0]
                                let a1 = cur.Args.[1]
                                if sameVReg a0 a1 then
                                    elided <- ValueSome a0
                                else
                                    match tryIntConst a0, tryIntConst a1 with
                                    | ValueSome 0L, _ | _, ValueSome 0L ->
                                        cur <- { cur with Op = Const (ConstVal.CInt 0L); Args = [||]; Effect = Pure }
                                        didRewrite <- true
                                    | _, ValueSome -1L -> elided <- ValueSome a0
                                    | ValueSome -1L, _ -> elided <- ValueSome a1
                                    | ValueSome _, ValueNone ->
                                        cur <- { cur with Args = [| a1; a0 |] }
                                        didRewrite <- true
                                    | ValueNone, ValueSome c2 when config.EnableReassociation ->
                                        match lookupDef a0 with
                                        | ValueSome d0 when d0.Op = And && d0.Args.Length = 2 ->
                                            match tryIntConst d0.Args.[1] with
                                            | ValueSome c1 ->
                                                let comb = c1 &&& c2
                                                let cNew = emitConst (ConstVal.CInt comb) cur.RegClass
                                                cur <- { cur with Args = [| d0.Args.[0]; cNew |] }
                                                didRewrite <- true
                                            | ValueNone -> ()
                                        | _ -> ()
                                    | _ ->
                                        match tryBoolConst a0, tryBoolConst a1 with
                                        | ValueSome false, _ | _, ValueSome false ->
                                            cur <- { cur with Op = Const (ConstVal.CBool false); Args = [||]; Effect = Pure }
                                            didRewrite <- true
                                        | _, ValueSome true -> elided <- ValueSome a0
                                        | ValueSome true, _ -> elided <- ValueSome a1
                                        | _ -> ()

                            // --- Bitwise Or ---
                            | Or when cur.Args.Length = 2 ->
                                let a0 = cur.Args.[0]
                                let a1 = cur.Args.[1]
                                if sameVReg a0 a1 then
                                    elided <- ValueSome a0
                                else
                                    match tryIntConst a0, tryIntConst a1 with
                                    | _, ValueSome 0L -> elided <- ValueSome a0
                                    | ValueSome 0L, _ -> elided <- ValueSome a1
                                    | ValueSome -1L, _ | _, ValueSome -1L ->
                                        cur <- { cur with Op = Const (ConstVal.CInt -1L); Args = [||]; Effect = Pure }
                                        didRewrite <- true
                                    | ValueSome _, ValueNone ->
                                        cur <- { cur with Args = [| a1; a0 |] }
                                        didRewrite <- true
                                    | ValueNone, ValueSome c2 when config.EnableReassociation ->
                                        match lookupDef a0 with
                                        | ValueSome d0 when d0.Op = Or && d0.Args.Length = 2 ->
                                            match tryIntConst d0.Args.[1] with
                                            | ValueSome c1 ->
                                                let comb = c1 ||| c2
                                                let cNew = emitConst (ConstVal.CInt comb) cur.RegClass
                                                cur <- { cur with Args = [| d0.Args.[0]; cNew |] }
                                                didRewrite <- true
                                            | ValueNone -> ()
                                        | _ -> ()
                                    | _ ->
                                        match tryBoolConst a0, tryBoolConst a1 with
                                        | _, ValueSome false -> elided <- ValueSome a0
                                        | ValueSome false, _ -> elided <- ValueSome a1
                                        | ValueSome true, _ | _, ValueSome true ->
                                            cur <- { cur with Op = Const (ConstVal.CBool true); Args = [||]; Effect = Pure }
                                            didRewrite <- true
                                        | _ -> ()

                            // --- Bitwise Xor ---
                            | Xor when cur.Args.Length = 2 ->
                                let a0 = cur.Args.[0]
                                let a1 = cur.Args.[1]
                                if sameVReg a0 a1 then
                                    let zeroConst = if isKnownBool a0 then ConstVal.CBool false else ConstVal.CInt 0L
                                    cur <- { cur with Op = Const zeroConst; Args = [||]; Effect = Pure }
                                    didRewrite <- true
                                else
                                    match tryIntConst a0, tryIntConst a1 with
                                    | _, ValueSome 0L -> elided <- ValueSome a0
                                    | ValueSome 0L, _ -> elided <- ValueSome a1
                                    | _, ValueSome -1L ->
                                        cur <- { cur with Op = BitNot; Args = [| a0 |] }
                                        didRewrite <- true
                                    | ValueSome -1L, _ ->
                                        cur <- { cur with Op = BitNot; Args = [| a1 |] }
                                        didRewrite <- true
                                    | ValueSome _, ValueNone ->
                                        cur <- { cur with Args = [| a1; a0 |] }
                                        didRewrite <- true
                                    | ValueNone, ValueSome c2 when config.EnableReassociation ->
                                        match lookupDef a0 with
                                        | ValueSome d0 when d0.Op = Xor && d0.Args.Length = 2 ->
                                            match tryIntConst d0.Args.[1] with
                                            | ValueSome c1 ->
                                                let comb = c1 ^^^ c2
                                                if comb = 0L then elided <- ValueSome d0.Args.[0]
                                                else
                                                    let cNew = emitConst (ConstVal.CInt comb) cur.RegClass
                                                    cur <- { cur with Args = [| d0.Args.[0]; cNew |] }
                                                    didRewrite <- true
                                            | ValueNone -> ()
                                        | _ -> ()
                                    | _ ->
                                        match tryBoolConst a0, tryBoolConst a1 with
                                        | _, ValueSome false -> elided <- ValueSome a0
                                        | ValueSome false, _ -> elided <- ValueSome a1
                                        | _, ValueSome true ->
                                            cur <- { cur with Op = BitNot; Args = [| a0 |] }
                                            didRewrite <- true
                                        | ValueSome true, _ ->
                                            cur <- { cur with Op = BitNot; Args = [| a1 |] }
                                            didRewrite <- true
                                        | _ -> ()

                            // --- Shifts ---
                            | Shl | LShr | AShr when cur.Args.Length = 2 ->
                                let a0 = cur.Args.[0]
                                let a1 = cur.Args.[1]
                                match tryIntConst a0, tryIntConst a1 with
                                | _, ValueSome 0L -> elided <- ValueSome a0
                                | ValueSome 0L, _ ->
                                    cur <- { cur with Op = Const (ConstVal.CInt 0L); Args = [||]; Effect = Pure }
                                    didRewrite <- true
                                | _, ValueSome c2 when config.EnableReassociation && c2 >= 0L && c2 < 64L ->
                                    match lookupDef a0 with
                                    | ValueSome d0 when d0.Op = cur.Op && d0.Args.Length = 2 ->
                                        match tryIntConst d0.Args.[1] with
                                        | ValueSome c1 when c1 >= 0L && c1 + c2 < 64L ->
                                            let cNew = emitConst (ConstVal.CInt (c1 + c2)) cur.RegClass
                                            cur <- { cur with Args = [| d0.Args.[0]; cNew |] }
                                            didRewrite <- true
                                        | _ -> ()
                                    | _ -> ()
                                | _ -> ()

                            // --- Select ---
                            | Select when cur.Args.Length = 3 ->
                                let c = cur.Args.[0]
                                let tVal = cur.Args.[1]
                                let fVal = cur.Args.[2]
                                if sameVReg tVal fVal then
                                    elided <- ValueSome tVal
                                else
                                    match lookupConst c with
                                    | ValueSome (ConstVal.CBool true) -> elided <- ValueSome tVal
                                    | ValueSome (ConstVal.CBool false) -> elided <- ValueSome fVal
                                    | ValueSome (ConstVal.CInt k) -> elided <- ValueSome (if k <> 0L then tVal else fVal)
                                    | _ ->
                                        // select(!c, a, b) -> select(c, b, a)
                                        match lookupDef c with
                                        | ValueSome dc when dc.Op = BitNot && dc.Args.Length = 1 ->
                                            cur <- { cur with Args = [| dc.Args.[0]; fVal; tVal |] }
                                            didRewrite <- true
                                        | _ -> ()

                            // --- Integer Comparisons cmp(x, x) (signed & unsigned) ---
                            | CmpEq | CmpLe | CmpGe | UCmpLe | UCmpGe when cur.Args.Length = 2 ->
                                if sameVReg cur.Args.[0] cur.Args.[1] then
                                    cur <- { cur with Op = Const (ConstVal.CBool true); Args = [||]; Effect = Pure }
                                    didRewrite <- true
                            | CmpNe | CmpLt | CmpGt | UCmpLt | UCmpGt when cur.Args.Length = 2 ->
                                if sameVReg cur.Args.[0] cur.Args.[1] then
                                    cur <- { cur with Op = Const (ConstVal.CBool false); Args = [||]; Effect = Pure }
                                    didRewrite <- true

                            // --- Width-Explicit Integer Ops (W8 / W16 / W32 / W64) ---
                            | IntUn(w, IntUnOp.Neg) when cur.Args.Length = 1 ->
                                match lookupDef cur.Args.[0] with
                                | ValueSome d when d.Op = IntUn(w, IntUnOp.Neg) && d.Args.Length = 1 ->
                                    elided <- ValueSome d.Args.[0]
                                | _ -> ()
                            | IntUn(w, IntUnOp.BitNot) when cur.Args.Length = 1 ->
                                match lookupDef cur.Args.[0] with
                                | ValueSome d when d.Op = IntUn(w, IntUnOp.BitNot) && d.Args.Length = 1 ->
                                    elided <- ValueSome d.Args.[0]
                                | _ -> ()
                            | IntBin(w, bop) when cur.Args.Length = 2 ->
                                let a0 = cur.Args.[0]
                                let a1 = cur.Args.[1]
                                let bw = int64 (IntWidth.bits w)
                                let mask = IntWidth.maskI64 w
                                match bop with
                                | IntBinOp.Add ->
                                    match tryIntConst a0, tryIntConst a1 with
                                    | _, ValueSome c when IntWidth.truncateUnsigned w c = 0L -> elided <- ValueSome a0
                                    | ValueSome c, _ when IntWidth.truncateUnsigned w c = 0L -> elided <- ValueSome a1
                                    | ValueSome _, ValueNone ->
                                        cur <- { cur with Args = [| a1; a0 |] }
                                        didRewrite <- true
                                    | _ -> ()
                                | IntBinOp.Sub ->
                                    if sameVReg a0 a1 then
                                        cur <- { cur with Op = Const (ConstVal.CInt 0L); Args = [||]; Effect = Pure }
                                        didRewrite <- true
                                    else
                                        match tryIntConst a1 with
                                        | ValueSome c when IntWidth.truncateUnsigned w c = 0L -> elided <- ValueSome a0
                                        | _ -> ()
                                | IntBinOp.Mul ->
                                    match tryIntConst a0, tryIntConst a1 with
                                    | ValueSome c, _ when IntWidth.truncateUnsigned w c = 0L ->
                                        cur <- { cur with Op = Const (ConstVal.CInt 0L); Args = [||]; Effect = Pure }
                                        didRewrite <- true
                                    | _, ValueSome c when IntWidth.truncateUnsigned w c = 0L ->
                                        cur <- { cur with Op = Const (ConstVal.CInt 0L); Args = [||]; Effect = Pure }
                                        didRewrite <- true
                                    | _, ValueSome c when IntWidth.truncateUnsigned w c = 1L -> elided <- ValueSome a0
                                    | ValueSome c, _ when IntWidth.truncateUnsigned w c = 1L -> elided <- ValueSome a1
                                    | _ -> ()
                                | IntBinOp.And ->
                                    if sameVReg a0 a1 then elided <- ValueSome a0
                                    else
                                        match tryIntConst a0, tryIntConst a1 with
                                        | ValueSome c, _ when (c &&& mask) = 0L ->
                                            cur <- { cur with Op = Const (ConstVal.CInt 0L); Args = [||]; Effect = Pure }
                                            didRewrite <- true
                                        | _, ValueSome c when (c &&& mask) = 0L ->
                                            cur <- { cur with Op = Const (ConstVal.CInt 0L); Args = [||]; Effect = Pure }
                                            didRewrite <- true
                                        | _, ValueSome c when (c &&& mask) = mask -> elided <- ValueSome a0
                                        | ValueSome c, _ when (c &&& mask) = mask -> elided <- ValueSome a1
                                        | _ -> ()
                                | IntBinOp.Or ->
                                    if sameVReg a0 a1 then elided <- ValueSome a0
                                    else
                                        match tryIntConst a0, tryIntConst a1 with
                                        | _, ValueSome c when (c &&& mask) = 0L -> elided <- ValueSome a0
                                        | ValueSome c, _ when (c &&& mask) = 0L -> elided <- ValueSome a1
                                        | _ -> ()
                                | IntBinOp.Xor ->
                                    if sameVReg a0 a1 then
                                        let zeroConst = if isKnownBool a0 then ConstVal.CBool false else ConstVal.CInt 0L
                                        cur <- { cur with Op = Const zeroConst; Args = [||]; Effect = Pure }
                                        didRewrite <- true
                                    else
                                        match tryIntConst a0, tryIntConst a1 with
                                        | _, ValueSome c when (c &&& mask) = 0L -> elided <- ValueSome a0
                                        | ValueSome c, _ when (c &&& mask) = 0L -> elided <- ValueSome a1
                                        | _ -> ()
                                | IntBinOp.Shl | IntBinOp.LShr | IntBinOp.AShr ->
                                    // Width-strict shift combining: ONLY when c1 + c2 < IntWidth.bits w!
                                    match tryIntConst a0, tryIntConst a1 with
                                    | _, ValueSome 0L -> elided <- ValueSome a0
                                    | ValueSome c, _ when IntWidth.truncateUnsigned w c = 0L ->
                                        cur <- { cur with Op = Const (ConstVal.CInt 0L); Args = [||]; Effect = Pure }
                                        didRewrite <- true
                                    | _, ValueSome c2 when config.EnableReassociation && c2 >= 0L && c2 < bw ->
                                        match lookupDef a0 with
                                        | ValueSome d0 when d0.Op = cur.Op && d0.Args.Length = 2 ->
                                            match tryIntConst d0.Args.[1] with
                                            | ValueSome c1 when c1 >= 0L && c1 + c2 < bw ->
                                                let cNew = emitConst (ConstVal.CInt (c1 + c2)) cur.RegClass
                                                cur <- { cur with Args = [| d0.Args.[0]; cNew |] }
                                                didRewrite <- true
                                            | _ -> ()
                                        | _ -> ()
                                    | _ -> ()
                                | IntBinOp.CmpEq | IntBinOp.CmpLe | IntBinOp.CmpGe | IntBinOp.UCmpLe | IntBinOp.UCmpGe ->
                                    if sameVReg a0 a1 then
                                        cur <- { cur with Op = Const (ConstVal.CBool true); Args = [||]; Effect = Pure }
                                        didRewrite <- true
                                | IntBinOp.CmpNe | IntBinOp.CmpLt | IntBinOp.CmpGt | IntBinOp.UCmpLt | IntBinOp.UCmpGt ->
                                    if sameVReg a0 a1 then
                                        cur <- { cur with Op = Const (ConstVal.CBool false); Args = [||]; Effect = Pure }
                                        didRewrite <- true
                                | _ -> ()

                            // --- Integer Min / Max absorption ---
                            | Min when cur.Args.Length = 2 ->
                                let a0 = cur.Args.[0]
                                let a1 = cur.Args.[1]
                                if sameVReg a0 a1 then
                                    elided <- ValueSome a0
                                else
                                    let mutable handled = false
                                    match lookupDef a0 with
                                    | ValueSome d0 when d0.Args.Length = 2 ->
                                        if d0.Op = Min && (sameVReg d0.Args.[0] a1 || sameVReg d0.Args.[1] a1) then
                                            elided <- ValueSome a0
                                            handled <- true
                                        elif d0.Op = Max && (sameVReg d0.Args.[0] a1 || sameVReg d0.Args.[1] a1) then
                                            elided <- ValueSome a1
                                            handled <- true
                                        elif d0.Op = Min then
                                            match tryIntConst a1, tryIntConst d0.Args.[1] with
                                            | ValueSome c2, ValueSome c1 ->
                                                let cNew = emitConst (ConstVal.CInt (if c1 < c2 then c1 else c2)) cur.RegClass
                                                cur <- { cur with Args = [| d0.Args.[0]; cNew |] }
                                                didRewrite <- true
                                                handled <- true
                                            | _ -> ()
                                    | _ -> ()
                                    if not handled then
                                        match lookupDef a1 with
                                        | ValueSome d1 when d1.Args.Length = 2 ->
                                            if d1.Op = Min && (sameVReg d1.Args.[0] a0 || sameVReg d1.Args.[1] a0) then
                                                elided <- ValueSome a1
                                            elif d1.Op = Max && (sameVReg d1.Args.[0] a0 || sameVReg d1.Args.[1] a0) then
                                                elided <- ValueSome a0
                                        | _ -> ()

                            | Max when cur.Args.Length = 2 ->
                                let a0 = cur.Args.[0]
                                let a1 = cur.Args.[1]
                                if sameVReg a0 a1 then
                                    elided <- ValueSome a0
                                else
                                    let mutable handled = false
                                    match lookupDef a0 with
                                    | ValueSome d0 when d0.Args.Length = 2 ->
                                        if d0.Op = Max && (sameVReg d0.Args.[0] a1 || sameVReg d0.Args.[1] a1) then
                                            elided <- ValueSome a0
                                            handled <- true
                                        elif d0.Op = Min && (sameVReg d0.Args.[0] a1 || sameVReg d0.Args.[1] a1) then
                                            elided <- ValueSome a1
                                            handled <- true
                                        elif d0.Op = Max then
                                            match tryIntConst a1, tryIntConst d0.Args.[1] with
                                            | ValueSome c2, ValueSome c1 ->
                                                let cNew = emitConst (ConstVal.CInt (if c1 > c2 then c1 else c2)) cur.RegClass
                                                cur <- { cur with Args = [| d0.Args.[0]; cNew |] }
                                                didRewrite <- true
                                                handled <- true
                                            | _ -> ()
                                    | _ -> ()
                                    if not handled then
                                        match lookupDef a1 with
                                        | ValueSome d1 when d1.Args.Length = 2 ->
                                            if d1.Op = Max && (sameVReg d1.Args.[0] a0 || sameVReg d1.Args.[1] a0) then
                                                elided <- ValueSome a1
                                            elif d1.Op = Min && (sameVReg d1.Args.[0] a0 || sameVReg d1.Args.[1] a0) then
                                                elided <- ValueSome a0
                                        | _ -> ()

                            // --- Floating-Point Add (Fast identities, Reassociation, Contract/Fast FMA) ---
                            | FAdd when cur.Args.Length = 2 ->
                                let a0 = cur.Args.[0]
                                let a1 = cur.Args.[1]
                                let mutable handled = false
                                if allowFastFp then
                                    match tryFloatConst a0, tryFloatConst a1 with
                                    | _, ValueSome f1 when f1 = 0.0 ->
                                        elided <- ValueSome a0
                                        handled <- true
                                    | ValueSome f0, _ when f0 = 0.0 ->
                                        elided <- ValueSome a1
                                        handled <- true
                                    | _ -> ()
                                if not handled && allowContract then
                                    match lookupDef a0 with
                                    | ValueSome d0 when d0.Op = FMul && d0.Effect = Pure && d0.Args.Length = 2 ->
                                        let newOp, newArgs = makeFma d0.Args.[0] d0.Args.[1] a1
                                        cur <- { cur with Op = newOp; Args = newArgs }
                                        didRewrite <- true
                                        handled <- true
                                    | _ ->
                                        match lookupDef a1 with
                                        | ValueSome d1 when d1.Op = FMul && d1.Effect = Pure && d1.Args.Length = 2 ->
                                            let newOp, newArgs = makeFma d1.Args.[0] d1.Args.[1] a0
                                            cur <- { cur with Op = newOp; Args = newArgs }
                                            didRewrite <- true
                                            handled <- true
                                        | _ -> ()
                                if not handled && allowFastFp && config.EnableReassociation then
                                    match tryFloatConst a0, tryFloatConst a1 with
                                    | ValueSome _, ValueNone ->
                                        cur <- { cur with Args = [| a1; a0 |] }
                                        didRewrite <- true
                                    | ValueNone, ValueSome c2 when isFiniteFloat c2 ->
                                        match lookupDef a0 with
                                        | ValueSome d0 when d0.Op = FAdd && d0.Args.Length = 2 ->
                                            match tryFloatConst d0.Args.[1] with
                                            | ValueSome c1 when isFiniteFloat c1 && isFiniteFloat (c1 + c2) ->
                                                let sum = c1 + c2
                                                if sum = 0.0 then elided <- ValueSome d0.Args.[0]
                                                else
                                                    let cNew = emitConst (ConstVal.CFloat sum) cur.RegClass
                                                    cur <- { cur with Args = [| d0.Args.[0]; cNew |] }
                                                    didRewrite <- true
                                            | _ -> ()
                                        | ValueSome d0 when d0.Op = FSub && d0.Args.Length = 2 ->
                                            match tryFloatConst d0.Args.[1] with
                                            | ValueSome c1 when isFiniteFloat c1 && isFiniteFloat (c2 - c1) ->
                                                let diff = c2 - c1
                                                if diff = 0.0 then elided <- ValueSome d0.Args.[0]
                                                else
                                                    let cNew = emitConst (ConstVal.CFloat diff) cur.RegClass
                                                    cur <- { cur with Args = [| d0.Args.[0]; cNew |] }
                                                    didRewrite <- true
                                            | _ -> ()
                                        | _ -> ()
                                    | _ -> ()

                            // --- Floating-Point Sub (Fast identities & Contract/Fast FMA: sub(mul(a,b), c) -> fma(a,b,-c)) ---
                            | FSub when cur.Args.Length = 2 ->
                                let a0 = cur.Args.[0]
                                let a1 = cur.Args.[1]
                                let mutable handled = false
                                if allowFastFp then
                                    if sameVReg a0 a1 then
                                        cur <- { cur with Op = Const (ConstVal.CFloat 0.0); Args = [||]; Effect = Pure }
                                        didRewrite <- true
                                        handled <- true
                                    else
                                        match tryFloatConst a0, tryFloatConst a1 with
                                        | _, ValueSome f1 when f1 = 0.0 ->
                                            elided <- ValueSome a0
                                            handled <- true
                                        | ValueSome f0, _ when f0 = 0.0 ->
                                            cur <- { cur with Op = FNeg; Args = [| a1 |] }
                                            didRewrite <- true
                                            handled <- true
                                        | _ -> ()
                                if not handled && allowContract then
                                    match lookupDef a0 with
                                    | ValueSome d0 when d0.Op = FMul && d0.Effect = Pure && d0.Args.Length = 2 ->
                                        // sub(mul(a, b), c) -> fma(a, b, -c)
                                        let negC =
                                            match lookupDef a1 with
                                            | ValueSome dc when dc.Op = FNeg && dc.Args.Length = 1 -> dc.Args.[0]
                                            | _ ->
                                                match tryFloatConst a1 with
                                                | ValueSome fc when not (SsaGraph.isFloatNan fc) ->
                                                    emitConst (ConstVal.CFloat (-fc)) cur.RegClass
                                                | _ ->
                                                    emitNewHelper FNeg [| a1 |] cur.RegClass
                                        let newOp, newArgs = makeFma d0.Args.[0] d0.Args.[1] negC
                                        cur <- { cur with Op = newOp; Args = newArgs }
                                        didRewrite <- true
                                        handled <- true
                                    | _ ->
                                        match lookupDef a1 with
                                        | ValueSome d1 when d1.Op = FMul && d1.Effect = Pure && d1.Args.Length = 2 ->
                                            // sub(c, mul(a, b)) -> fma(-a, b, c)
                                            let negA =
                                                match lookupDef d1.Args.[0] with
                                                | ValueSome da when da.Op = FNeg && da.Args.Length = 1 -> da.Args.[0]
                                                | _ ->
                                                    match tryFloatConst d1.Args.[0] with
                                                    | ValueSome fa when not (SsaGraph.isFloatNan fa) ->
                                                        emitConst (ConstVal.CFloat (-fa)) cur.RegClass
                                                    | _ ->
                                                        emitNewHelper FNeg [| d1.Args.[0] |] cur.RegClass
                                            let newOp, newArgs = makeFma negA d1.Args.[1] a0
                                            cur <- { cur with Op = newOp; Args = newArgs }
                                            didRewrite <- true
                                            handled <- true
                                        | _ -> ()
                                if not handled && allowFastFp && config.EnableReassociation then
                                    match tryFloatConst a1, lookupDef a0 with
                                    | ValueSome c2, ValueSome d0 when isFiniteFloat c2 && d0.Op = FAdd && d0.Args.Length = 2 ->
                                        match tryFloatConst d0.Args.[1] with
                                        | ValueSome c1 when isFiniteFloat c1 && isFiniteFloat (c1 - c2) ->
                                            let diff = c1 - c2
                                            if diff = 0.0 then elided <- ValueSome d0.Args.[0]
                                            else
                                                let cNew = emitConst (ConstVal.CFloat diff) cur.RegClass
                                                cur <- { cur with Op = FAdd; Args = [| d0.Args.[0]; cNew |] }
                                                didRewrite <- true
                                        | _ -> ()
                                    | _ -> ()

                            // --- Floating-Point Mul (Fast only) ---
                            | FMul when allowFastFp && cur.Args.Length = 2 ->
                                let a0 = cur.Args.[0]
                                let a1 = cur.Args.[1]
                                match tryFloatConst a0, tryFloatConst a1 with
                                | ValueSome f0, _ when f0 = 0.0 ->
                                    cur <- { cur with Op = Const (ConstVal.CFloat 0.0); Args = [||]; Effect = Pure }
                                    didRewrite <- true
                                | _, ValueSome f1 when f1 = 0.0 ->
                                    cur <- { cur with Op = Const (ConstVal.CFloat 0.0); Args = [||]; Effect = Pure }
                                    didRewrite <- true
                                | _, ValueSome f1 when f1 = 1.0 -> elided <- ValueSome a0
                                | ValueSome f0, _ when f0 = 1.0 -> elided <- ValueSome a1
                                | _, ValueSome f1 when f1 = -1.0 ->
                                    cur <- { cur with Op = FNeg; Args = [| a0 |] }
                                    didRewrite <- true
                                | ValueSome f0, _ when f0 = -1.0 ->
                                    cur <- { cur with Op = FNeg; Args = [| a1 |] }
                                    didRewrite <- true
                                | ValueSome _, ValueNone when config.EnableReassociation ->
                                    cur <- { cur with Args = [| a1; a0 |] }
                                    didRewrite <- true
                                | ValueNone, ValueSome c2 when config.EnableReassociation && isFiniteFloat c2 ->
                                    match lookupDef a0 with
                                    | ValueSome d0 when d0.Op = FMul && d0.Args.Length = 2 ->
                                        match tryFloatConst d0.Args.[1] with
                                        | ValueSome c1 when isFiniteFloat c1 && isFiniteFloat (c1 * c2) ->
                                            let prod = c1 * c2
                                            if prod = 1.0 then elided <- ValueSome d0.Args.[0]
                                            else
                                                let cNew = emitConst (ConstVal.CFloat prod) cur.RegClass
                                                cur <- { cur with Args = [| d0.Args.[0]; cNew |] }
                                                didRewrite <- true
                                        | _ -> ()
                                    | _ -> ()
                                | _ -> ()

                            // --- Floating-Point Div (Fast only: x / const -> x * (1.0 / const)) ---
                            | FDiv when allowFastFp && cur.Args.Length = 2 ->
                                let a0 = cur.Args.[0]
                                let a1 = cur.Args.[1]
                                match tryFloatConst a1 with
                                | ValueSome c when c = 1.0 -> elided <- ValueSome a0
                                | ValueSome c when c = -1.0 ->
                                    cur <- { cur with Op = FNeg; Args = [| a0 |] }
                                    didRewrite <- true
                                | ValueSome c when c <> 0.0 && isFiniteFloat c ->
                                    let recip = 1.0 / c
                                    if isFiniteFloat recip && recip <> 0.0 then
                                        let rReg = emitConst (ConstVal.CFloat recip) cur.RegClass
                                        cur <- { cur with Op = FMul; Args = [| a0; rReg |] }
                                        didRewrite <- true
                                | _ -> ()

                            // --- Floating-Point Comparisons (Fast only) ---
                            | FCmpEq | FCmpLe | FCmpGe when allowFastFp && cur.Args.Length = 2 ->
                                if sameVReg cur.Args.[0] cur.Args.[1] then
                                    cur <- { cur with Op = Const (ConstVal.CBool true); Args = [||]; Effect = Pure }
                                    didRewrite <- true
                            | FCmpNe | FCmpLt | FCmpGt when allowFastFp && cur.Args.Length = 2 ->
                                if sameVReg cur.Args.[0] cur.Args.[1] then
                                    cur <- { cur with Op = Const (ConstVal.CBool false); Args = [||]; Effect = Pure }
                                    didRewrite <- true

                            // --- Floating-Point Min / Max / Clamp Absorption (Fast only) ---
                            | FMin when allowFastFp && cur.Args.Length = 2 ->
                                let a0 = cur.Args.[0]
                                let a1 = cur.Args.[1]
                                if sameVReg a0 a1 then
                                    elided <- ValueSome a0
                                else
                                    let mutable handled = false
                                    let tryAbsorbFMin (candClampOrMin: VRegId) (other: VRegId) =
                                        match lookupDef candClampOrMin with
                                        | ValueSome d ->
                                            if d.Op = FMin && d.Args.Length = 2 then
                                                if sameVReg d.Args.[0] other || sameVReg d.Args.[1] other then
                                                    elided <- ValueSome candClampOrMin
                                                    handled <- true
                                                else
                                                    match tryFloatConst other, tryFloatConst d.Args.[1] with
                                                    | ValueSome c2, ValueSome c1 when isFiniteFloat c1 && isFiniteFloat c2 ->
                                                        let cNew = emitConst (ConstVal.CFloat (SsaGraph.ieeeFMin c1 c2)) cur.RegClass
                                                        cur <- { cur with Args = [| d.Args.[0]; cNew |] }
                                                        didRewrite <- true
                                                        handled <- true
                                                    | _ -> ()
                                            elif d.Op = FMax && d.Args.Length = 2 then
                                                if sameVReg d.Args.[0] other || sameVReg d.Args.[1] other then
                                                    elided <- ValueSome other
                                                    handled <- true
                                            elif d.Op = FClamp && d.Args.Length = 3 then
                                                match tryFloatConst d.Args.[1], tryFloatConst d.Args.[2], tryFloatConst other with
                                                | ValueSome lo, ValueSome hi, ValueSome c when isFiniteFloat lo && isFiniteFloat hi && isFiniteFloat c && lo <= hi ->
                                                    if c >= hi then
                                                        elided <- ValueSome candClampOrMin
                                                        handled <- true
                                                    elif c <= lo then
                                                        elided <- ValueSome other
                                                        handled <- true
                                                    else
                                                        cur <- { cur with Op = FClamp; Args = [| d.Args.[0]; d.Args.[1]; other |] }
                                                        didRewrite <- true
                                                        handled <- true
                                                | _ -> ()
                                        | ValueNone -> ()
                                    tryAbsorbFMin a0 a1
                                    if not handled then tryAbsorbFMin a1 a0

                            | FMax when allowFastFp && cur.Args.Length = 2 ->
                                let a0 = cur.Args.[0]
                                let a1 = cur.Args.[1]
                                if sameVReg a0 a1 then
                                    elided <- ValueSome a0
                                else
                                    let mutable handled = false
                                    let tryAbsorbFMax (candClampOrMax: VRegId) (other: VRegId) =
                                        match lookupDef candClampOrMax with
                                        | ValueSome d ->
                                            if d.Op = FMax && d.Args.Length = 2 then
                                                if sameVReg d.Args.[0] other || sameVReg d.Args.[1] other then
                                                    elided <- ValueSome candClampOrMax
                                                    handled <- true
                                                else
                                                    match tryFloatConst other, tryFloatConst d.Args.[1] with
                                                    | ValueSome c2, ValueSome c1 when isFiniteFloat c1 && isFiniteFloat c2 ->
                                                        let cNew = emitConst (ConstVal.CFloat (SsaGraph.ieeeFMax c1 c2)) cur.RegClass
                                                        cur <- { cur with Args = [| d.Args.[0]; cNew |] }
                                                        didRewrite <- true
                                                        handled <- true
                                                    | _ -> ()
                                            elif d.Op = FMin && d.Args.Length = 2 then
                                                if sameVReg d.Args.[0] other || sameVReg d.Args.[1] other then
                                                    elided <- ValueSome other
                                                    handled <- true
                                            elif d.Op = FClamp && d.Args.Length = 3 then
                                                match tryFloatConst d.Args.[1], tryFloatConst d.Args.[2], tryFloatConst other with
                                                | ValueSome lo, ValueSome hi, ValueSome c when isFiniteFloat lo && isFiniteFloat hi && isFiniteFloat c && lo <= hi ->
                                                    if c <= lo then
                                                        elided <- ValueSome candClampOrMax
                                                        handled <- true
                                                    elif c >= hi then
                                                        elided <- ValueSome other
                                                        handled <- true
                                                    else
                                                        cur <- { cur with Op = FClamp; Args = [| d.Args.[0]; other; d.Args.[2] |] }
                                                        didRewrite <- true
                                                        handled <- true
                                                | _ -> ()
                                        | ValueNone -> ()
                                    tryAbsorbFMax a0 a1
                                    if not handled then tryAbsorbFMax a1 a0

                            | FClamp when allowFastFp && cur.Args.Length = 3 ->
                                let x = cur.Args.[0]
                                let lo = cur.Args.[1]
                                let hi = cur.Args.[2]
                                if sameVReg lo hi then
                                    elided <- ValueSome lo
                                else
                                    match tryFloatConst lo, tryFloatConst hi with
                                    | ValueSome lo2, ValueSome hi2 when isFiniteFloat lo2 && isFiniteFloat hi2 && lo2 = hi2 ->
                                        elided <- ValueSome lo
                                    | ValueSome lo2, ValueSome hi2 when isFiniteFloat lo2 && isFiniteFloat hi2 && lo2 < hi2 ->
                                        match lookupDef x with
                                        | ValueSome dx when dx.Op = FClamp && dx.Args.Length = 3 ->
                                            match tryFloatConst dx.Args.[1], tryFloatConst dx.Args.[2] with
                                            | ValueSome lo1, ValueSome hi1 when isFiniteFloat lo1 && isFiniteFloat hi1 && lo1 <= hi1 ->
                                                if hi1 <= lo2 then
                                                    elided <- ValueSome lo
                                                elif lo1 >= hi2 then
                                                    elided <- ValueSome hi
                                                else
                                                    let newLo = if lo1 >= lo2 then dx.Args.[1] else lo
                                                    let newHi = if hi1 <= hi2 then dx.Args.[2] else hi
                                                    cur <- { cur with Args = [| dx.Args.[0]; newLo; newHi |] }
                                                    didRewrite <- true
                                            | _ -> ()
                                        | _ -> ()
                                    | _ -> ()

                            | _ -> ()

                        match elided with
                        | ValueSome replReg when VRegId.isValid cur.Dst ->
                            setAlias cur.Dst replReg
                        | _ ->
                            if didRewrite then changed <- true
                            emitInstr cur
                        ii <- ii + 1

                    let finalInstrs = Array.zeroCreate<SsaInstr<'CustomOp>> outLen
                    let mutable im = 0
                    while im < outLen do
                        finalInstrs.[im] <- outBuf.[im]
                        im <- im + 1

                    DenseMap.set outBlocks bid
                        { Id = blk.Id
                          Phis = blk.Phis
                          Instrs = finalInstrs
                          Term = blk.Term }
                oi <- oi + 1

            // Convert replArr to DenseMap for SsaGraph.substituteVRegs
            let replMap = DenseMap.createForVRegs nextVReg
            let mutable v = 0
            while v < vCap && v < nextVReg do
                if replArr.[v] >= 0 && replArr.[v] <> v then
                    DenseMap.set replMap (VRegId.ofIndex v) (resolveVReg (VRegId.ofIndex v))
                v <- v + 1

            let updated =
                { fn with
                    VRegCount = nextVReg
                    NextInstrId = nextInstrId
                    Blocks = outBlocks }
            let substituted = SsaGraph.substituteVRegs replMap updated
            substituted, changed

    /// Run InstCombine with explicit configuration (iterating up to `config.MaxIters` until fixpoint).
    let runWithConfig
        (traits: OpTraits<'CustomOp>)
        (config: InstCombineConfig<'CustomOp>)
        (fn: SsaFunc<'CustomOp>) : SsaFunc<'CustomOp> =
        let limit = if config.MaxIters < 1 then 1 else config.MaxIters
        let mutable cur = fn
        let mutable iter = 0
        let mutable running = true
        while running && iter < limit do
            let next, ch = runSingleRound traits config cur
            cur <- next
            if not ch then running <- false
            iter <- iter + 1
        cur

    /// Run InstCombine with strict IEEE-754 default configuration.
    let run (traits: OpTraits<'CustomOp>) (fn: SsaFunc<'CustomOp>) : SsaFunc<'CustomOp> =
        runWithConfig traits defaultConfig fn
