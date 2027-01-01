namespace Rbt.Compiler.Core

// =============================================================================
// Rbt.Compiler.Core.AliasAnalysis — Freestanding BasicAA + Lightweight TBAA
// =============================================================================
// 100% freestanding (#if RBT -warnaserror clean, zero BCL collections).
// Provides:
//   1. Shared memory-access types (`MemLoc`, `TypedMemLoc`, `MemAccess`, `TbaaTag`).
//   2. BasicAA:
//        - Address-space separation (Space A <> Space B -> NoAlias).
//        - Same canonical base (peeling Copy / Add / Sub / Cast / BitCast):
//          disjoint [Offset, Offset+Size) -> NoAlias; exact match -> MustAlias.
//        - Disjoint object provenance (distinct Alloca/stack objects, distinct
//          fresh heap allocations, Alloca vs StaticGlobal, NoAlias params vs
//          local objects or other NoAlias params, disjoint constant addresses).
//   3. Lightweight TBAA:
//        - Type-tag sets (e.g., ArrayLengthHeader vs ArrayElement vs distinct
//          StructField tags vs StackScalar) and ReadOnly immutable metadata
//          (e.g., array length headers never alias any memory store!).
//        - Optional RegClass TBAA (off by default for C type-punning safety;
//          enabled for strictly-typed IRs like F# LowIR).
//   4. Direct adapters for `MemOpt` (`MayAlias`) and `Licm` (`MayClobberLoad`).
// =============================================================================

[<Struct>]
type MemLoc =
    { Base: VRegId
      Offset: int64
      Space: int
      Size: int }

/// Memory location paired with the value's register class / type tag so store-to-load
/// forwarding and redundant load elimination NEVER forward across mismatched RegClasses
/// (e.g., i64 store -> f64 load at the same address & size requires an explicit BitCast).
[<Struct>]
type TypedMemLoc =
    { Loc: MemLoc
      RegClass: int }

[<Struct>]
type MemAccess =
    | MemLoad of loadLoc: MemLoc
    | MemStore of storeLoc: MemLoc * storeValue: VRegId
    | MemUnknownRead
    | MemUnknownWrite
    | MemNone

[<Struct; RequireQualifiedAccess>]
type AliasResult =
    | NoAlias
    | MayAlias
    | MustAlias

/// Memory object provenance discovered by BasicAA.
[<Struct; RequireQualifiedAccess>]
type ObjProvenance =
    | Unknown
    /// Stack allocation (`alloca` / `LetStackAlloc`) identified by defining VReg/object id.
    | Alloca of objId: int
    /// Fresh heap allocation (disjoint from all other fresh allocations & stack objects).
    | FreshAlloc of objId: int
    /// Static global object identified by symbol/global id.
    | StaticGlobal of globalId: int
    /// Known absolute constant address.
    | ConstAddr of addr: int64
    /// Function parameter guaranteed non-aliasing with local allocs & other NoAlias params.
    | NoAliasParam of paramIdx: int

/// Lightweight Type-Based Alias Analysis (TBAA) tag.
/// `TagId = 0` means universal / untyped (may alias any tag unless ReadOnly).
/// Positive `TagId`s form disjoint type/field classes (two distinct non-zero tags
/// cannot alias). `IsReadOnly = true` marks immutable metadata (e.g. array length header)
/// that is never modified by any store.
[<Struct>]
type TbaaTag =
    { TagId: int
      IsReadOnly: bool }

module TbaaTag =
    let universal : TbaaTag = { TagId = 0; IsReadOnly = false }
    let readOnly (tagId: int) : TbaaTag = { TagId = tagId; IsReadOnly = true }
    let typed (tagId: int) : TbaaTag = { TagId = tagId; IsReadOnly = false }

    // Conventional well-known TBAA tag IDs shared across frontends
    [<Literal>]
    let TagUniversal = 0
    [<Literal>]
    let TagArrayLength = 1
    [<Literal>]
    let TagArrayElement = 2
    [<Literal>]
    let TagByteArrayElement = 3
    [<Literal>]
    let TagStackScalar = 4
    [<Literal>]
    let TagHeapFieldBase = 100

    let inline mayAliasTags (a: TbaaTag) (b: TbaaTag) : bool =
        if a.TagId = 0 || b.TagId = 0 then true
        else a.TagId = b.TagId

[<Struct>]
type MemAccessInfo =
    { Loc: MemLoc
      RegClass: int
      Tbaa: TbaaTag }

type AliasConfig<'CustomOp> =
    { /// Optional hook to classify object provenance of a defining instruction (e.g., stack alloca,
      /// fresh heap alloc, static global address).
      ClassifyProvenance: (SsaInstr<'CustomOp> -> ObjProvenance) voption
      /// Optional hook to classify a memory instruction's `MemAccess` (matching `MemOptConfig.ClassifyAccess`).
      ClassifyAccess: (SsaInstr<'CustomOp> -> (VRegId -> SsaInstr<'CustomOp> voption) -> MemAccess) voption
      /// Optional hook to attach a `TbaaTag` to a memory instruction.
      ClassifyTbaa: (SsaInstr<'CustomOp> -> (VRegId -> SsaInstr<'CustomOp> voption) -> TbaaTag) voption
      /// Parameter VRegs known to be `noalias` / restrict.
      NoAliasParams: DenseBitset<VRegId> voption
      /// When true, distinct known `RegClass`es (>= 0) on two accesses imply `NoAlias`.
      /// Keep false for C/LLVM where union/memcpy type-punning is valid; enable for typed IRs.
      EnableRegClassTbaa: bool
      /// Default access width in bytes when classifying plain `CoreOp.Load`/`CoreOp.Store`.
      DefaultAccessSize: int }

type AliasContext<'CustomOp> =
    { DefOf: DenseMap<VRegId, SsaInstr<'CustomOp>>
      RegClasses: DenseMap<VRegId, int>
      ProvenanceOf: DenseMap<VRegId, ObjProvenance>
      Config: AliasConfig<'CustomOp> }

module AliasAnalysis =
    let defaultConfig<'CustomOp> : AliasConfig<'CustomOp> =
        { ClassifyProvenance = ValueNone
          ClassifyAccess = ValueNone
          ClassifyTbaa = ValueNone
          NoAliasParams = ValueNone
          EnableRegClassTbaa = false
          DefaultAccessSize = 8 }

    let private tryConstInt (lookupDef: VRegId -> SsaInstr<'CustomOp> voption) (v: VRegId) : int64 voption =
        match lookupDef v with
        | ValueSome d ->
            match d.Op with
            | Const (ConstVal.CInt k) -> ValueSome k
            | _ -> ValueNone
        | ValueNone -> ValueNone

    /// Canonicalize an address VReg into `(Base, Offset)` by peeling Copy / BitCast / Cast /
    /// Add(base, const) / Sub(base, const) / IntBin(W64, Add|Sub).
    let canonicalizeAddr (lookupDef: VRegId -> SsaInstr<'CustomOp> voption) (addr: VRegId) : VRegId * int64 =
        let mutable cur = addr
        let mutable off = 0L
        let mutable steps = 0
        let mutable running = true
        while running && steps < 16 do
            match lookupDef cur with
            | ValueSome d ->
                match d.Op with
                | (Copy | BitCast _ | Cast _) when d.Args.Length = 1 ->
                    cur <- d.Args.[0]
                    steps <- steps + 1
                | Const (ConstVal.CInt k) ->
                    off <- off + k
                    cur <- VRegId.invalid
                    running <- false
                | (Add | IntBin (IntWidth.W64, IntBinOp.Add)) when d.Args.Length = 2 ->
                    match tryConstInt lookupDef d.Args.[1] with
                    | ValueSome k ->
                        off <- off + k
                        cur <- d.Args.[0]
                        steps <- steps + 1
                    | ValueNone ->
                        match tryConstInt lookupDef d.Args.[0] with
                        | ValueSome k ->
                            off <- off + k
                            cur <- d.Args.[1]
                            steps <- steps + 1
                        | ValueNone -> running <- false
                | (Sub | IntBin (IntWidth.W64, IntBinOp.Sub)) when d.Args.Length = 2 ->
                    match tryConstInt lookupDef d.Args.[1] with
                    | ValueSome k ->
                        off <- off - k
                        cur <- d.Args.[0]
                        steps <- steps + 1
                    | ValueNone -> running <- false
                | _ -> running <- false
            | ValueNone -> running <- false
        cur, off

    /// Strip arbitrary pointer arithmetic (including variable index offsets like `base + i * 8`)
    /// to recover the underlying base object VReg for provenance queries.
    let underlyingObject (lookupDef: VRegId -> SsaInstr<'CustomOp> voption) (addr: VRegId) : VRegId =
        let mutable cur = addr
        let mutable steps = 0
        let mutable running = true
        while running && steps < 16 do
            match lookupDef cur with
            | ValueSome d ->
                match d.Op with
                | (Copy | BitCast _ | Cast _) when d.Args.Length = 1 ->
                    cur <- d.Args.[0]
                    steps <- steps + 1
                | (Add | Sub | IntBin (IntWidth.W64, IntBinOp.Add) | IntBin (IntWidth.W64, IntBinOp.Sub)) when d.Args.Length = 2 ->
                    // Heuristic: if one operand is a known provenance root or non-constant base,
                    // follow the non-constant / non-scaled operand.
                    match tryConstInt lookupDef d.Args.[1] with
                    | ValueSome _ ->
                        cur <- d.Args.[0]
                        steps <- steps + 1
                    | ValueNone ->
                        let isSub =
                            match d.Op with
                            | Sub | IntBin (IntWidth.W64, IntBinOp.Sub) -> true
                            | _ -> false
                        match tryConstInt lookupDef d.Args.[0] with
                        | ValueSome _ when not isSub ->
                            cur <- d.Args.[1]
                            steps <- steps + 1
                        | _ ->
                            // Check if rhs is clearly a scaled index (Mul/Shl) -> lhs is base
                            let rhsIsIndex =
                                match lookupDef d.Args.[1] with
                                | ValueSome rd ->
                                    match rd.Op with
                                    | Mul | Shl | IntBin (_, IntBinOp.Mul) | IntBin (_, IntBinOp.Shl) | SExt _ | ZExt _ -> true
                                    | _ -> false
                                | ValueNone -> false
                            let lhsIsIndex =
                                match lookupDef d.Args.[0] with
                                | ValueSome ld ->
                                    match ld.Op with
                                    | Mul | Shl | IntBin (_, IntBinOp.Mul) | IntBin (_, IntBinOp.Shl) | SExt _ | ZExt _ -> true
                                    | _ -> false
                                | ValueNone -> false
                            if rhsIsIndex && not lhsIsIndex then
                                cur <- d.Args.[0]
                                steps <- steps + 1
                            elif lhsIsIndex && not rhsIsIndex && not isSub then
                                cur <- d.Args.[1]
                                steps <- steps + 1
                            else
                                running <- false
                | _ -> running <- false
            | ValueNone -> running <- false
        cur

    let private classifyIntrinsicProvenance
        (config: AliasConfig<'CustomOp>)
        (ins: SsaInstr<'CustomOp>) : ObjProvenance =
        match config.ClassifyProvenance with
        | ValueSome f -> f ins
        | ValueNone ->
            match ins.Op with
            | Const (ConstVal.CInt k) -> ObjProvenance.ConstAddr k
            | _ -> ObjProvenance.Unknown

    /// Build a reusable BasicAA + TBAA analysis context for an `SsaFunc`.
    let analyze (config: AliasConfig<'CustomOp>) (fn: SsaFunc<'CustomOp>) : AliasContext<'CustomOp> =
        let cfg = SsaGraph.toCfgView fn
        let rpo = Cfg.rpo cfg
        let defOf = DenseMap.createForVRegs fn.VRegCount
        let provOf = DenseMap.createForVRegs fn.VRegCount

        // Seed NoAlias params
        match config.NoAliasParams with
        | ValueSome noAliasSet ->
            let mutable pi = 0
            while pi < fn.Params.Length do
                let p = fn.Params.[pi]
                if DenseBitset.contains noAliasSet p then
                    DenseMap.set provOf p (ObjProvenance.NoAliasParam pi)
                pi <- pi + 1
        | ValueNone -> ()

        // Populate def map & direct instruction provenances
        let mutable oi = 0
        while oi < rpo.Length do
            match DenseMap.tryGet fn.Blocks rpo.[oi] with
            | ValueSome blk ->
                let mutable ii = 0
                while ii < blk.Instrs.Length do
                    let ins = blk.Instrs.[ii]
                    if VRegId.isValid ins.Dst then
                        DenseMap.set defOf ins.Dst ins
                        let p = classifyIntrinsicProvenance config ins
                        match p with
                        | ObjProvenance.Unknown -> ()
                        | _ -> DenseMap.set provOf ins.Dst p
                    ii <- ii + 1
            | ValueNone -> ()
            oi <- oi + 1

        let regClasses = SsaGraph.collectRegClasses fn
        { DefOf = defOf
          RegClasses = regClasses
          ProvenanceOf = provOf
          Config = config }

    let lookupDef (ctx: AliasContext<'CustomOp>) (v: VRegId) : SsaInstr<'CustomOp> voption =
        DenseMap.tryGet ctx.DefOf v

    /// Resolve object provenance of a base VReg (walking pointer arithmetic to its root).
    let provenanceOf (ctx: AliasContext<'CustomOp>) (baseVReg: VRegId) : ObjProvenance =
        if not (VRegId.isValid baseVReg) then
            ObjProvenance.ConstAddr 0L
        else
            match DenseMap.tryGet ctx.ProvenanceOf baseVReg with
            | ValueSome p -> p
            | ValueNone ->
                let root = underlyingObject (lookupDef ctx) baseVReg
                if not (VRegId.isValid root) then ObjProvenance.ConstAddr 0L
                else
                    match DenseMap.tryGet ctx.ProvenanceOf root with
                    | ValueSome p -> p
                    | ValueNone -> ObjProvenance.Unknown

    /// Prove whether two `ObjProvenance`s are definitely disjoint (distinct non-overlapping objects).
    let areDisjointProvenances (p1: ObjProvenance) (p2: ObjProvenance) : bool =
        match p1, p2 with
        | ObjProvenance.Alloca a, ObjProvenance.Alloca b -> a <> b
        | ObjProvenance.FreshAlloc a, ObjProvenance.FreshAlloc b -> a <> b
        | ObjProvenance.StaticGlobal a, ObjProvenance.StaticGlobal b -> a <> b
        | ObjProvenance.NoAliasParam a, ObjProvenance.NoAliasParam b -> a <> b
        // Stack allocas, fresh heap allocs, static globals, and NoAlias params are mutually disjoint!
        | ObjProvenance.Alloca _, (ObjProvenance.FreshAlloc _ | ObjProvenance.StaticGlobal _ | ObjProvenance.NoAliasParam _) -> true
        | (ObjProvenance.FreshAlloc _ | ObjProvenance.StaticGlobal _ | ObjProvenance.NoAliasParam _), ObjProvenance.Alloca _ -> true
        | ObjProvenance.FreshAlloc _, (ObjProvenance.StaticGlobal _ | ObjProvenance.NoAliasParam _) -> true
        | (ObjProvenance.StaticGlobal _ | ObjProvenance.NoAliasParam _), ObjProvenance.FreshAlloc _ -> true
        | ObjProvenance.StaticGlobal _, ObjProvenance.NoAliasParam _ -> true
        | ObjProvenance.NoAliasParam _, ObjProvenance.StaticGlobal _ -> true
        | _ -> false

    let inline private rangesOverlap (offA: int64) (szA: int) (offB: int64) (szB: int) : bool =
        let aSz = if szA < 1 then 1 else szA
        let bSz = if szB < 1 then 1 else szB
        let aEnd = offA + int64 aSz
        let bEnd = offB + int64 bSz
        offA < bEnd && offB < aEnd

    /// Core BasicAA query between two `MemLoc`s.
    let aliasLoc (ctx: AliasContext<'CustomOp>) (a: MemLoc) (b: MemLoc) : AliasResult =
        if a.Space <> b.Space then
            AliasResult.NoAlias
        else
            let aValid = VRegId.isValid a.Base
            let bValid = VRegId.isValid b.Base
            if not aValid && not bValid then
                // Both are absolute constant addresses
                if a.Offset = b.Offset && a.Size = b.Size then AliasResult.MustAlias
                elif rangesOverlap a.Offset a.Size b.Offset b.Size then AliasResult.MayAlias
                else AliasResult.NoAlias
            elif aValid && bValid && VRegId.index a.Base = VRegId.index b.Base then
                if a.Offset = b.Offset && a.Size = b.Size then AliasResult.MustAlias
                elif rangesOverlap a.Offset a.Size b.Offset b.Size then AliasResult.MayAlias
                else AliasResult.NoAlias
            else
                // Re-canonicalize in case caller passed non-canonical bases
                let defLookup = lookupDef ctx
                let ca, oa = if aValid then canonicalizeAddr defLookup a.Base else (VRegId.invalid, 0L)
                let cb, ob = if bValid then canonicalizeAddr defLookup b.Base else (VRegId.invalid, 0L)
                let offA = a.Offset + oa
                let offB = b.Offset + ob
                if not (VRegId.isValid ca) && not (VRegId.isValid cb) then
                    if offA = offB && a.Size = b.Size then AliasResult.MustAlias
                    elif rangesOverlap offA a.Size offB b.Size then AliasResult.MayAlias
                    else AliasResult.NoAlias
                elif VRegId.isValid ca && VRegId.isValid cb && VRegId.index ca = VRegId.index cb then
                    if offA = offB && a.Size = b.Size then AliasResult.MustAlias
                    elif rangesOverlap offA a.Size offB b.Size then AliasResult.MayAlias
                    else AliasResult.NoAlias
                else
                    let pa = provenanceOf ctx ca
                    let pb = provenanceOf ctx cb
                    match pa, pb with
                    | ObjProvenance.ConstAddr addrA, ObjProvenance.ConstAddr addrB ->
                        let fa = addrA + offA
                        let fb = addrB + offB
                        if fa = fb && a.Size = b.Size then AliasResult.MustAlias
                        elif rangesOverlap fa a.Size fb b.Size then AliasResult.MayAlias
                        else AliasResult.NoAlias
                    | _ ->
                        if areDisjointProvenances pa pb then AliasResult.NoAlias
                        else AliasResult.MayAlias

    /// Combined BasicAA + TBAA query between two `MemAccessInfo` descriptors.
    let aliasInfo (ctx: AliasContext<'CustomOp>) (a: MemAccessInfo) (b: MemAccessInfo) : AliasResult =
        // TBAA fast rejection: distinct non-zero type tags never alias
        if not (TbaaTag.mayAliasTags a.Tbaa b.Tbaa) then
            AliasResult.NoAlias
        elif ctx.Config.EnableRegClassTbaa && a.RegClass >= 0 && b.RegClass >= 0 && a.RegClass <> b.RegClass then
            AliasResult.NoAlias
        else
            aliasLoc ctx a.Loc b.Loc

    /// Classify an instruction's `MemAccess` using `ctx.Config.ClassifyAccess` or default Load/Store rules.
    let classifyAccess (ctx: AliasContext<'CustomOp>) (ins: SsaInstr<'CustomOp>) : MemAccess =
        let defLookup = lookupDef ctx
        match ctx.Config.ClassifyAccess with
        | ValueSome f -> f ins defLookup
        | ValueNone ->
            let sz = if ctx.Config.DefaultAccessSize < 1 then 1 else ctx.Config.DefaultAccessSize
            match ins.Op with
            | Load ->
                if ins.Args.Length = 1 then
                    let b, off = canonicalizeAddr defLookup ins.Args.[0]
                    MemLoad { Base = b; Offset = off; Space = 0; Size = sz }
                elif ins.Args.Length = 2 then
                    match tryConstInt defLookup ins.Args.[1] with
                    | ValueSome k ->
                        let b, off = canonicalizeAddr defLookup ins.Args.[0]
                        MemLoad { Base = b; Offset = off + k; Space = 0; Size = sz }
                    | ValueNone -> MemUnknownRead
                else MemUnknownRead
            | Store ->
                if ins.Args.Length = 2 then
                    let b, off = canonicalizeAddr defLookup ins.Args.[0]
                    MemStore ({ Base = b; Offset = off; Space = 0; Size = sz }, ins.Args.[1])
                elif ins.Args.Length = 3 then
                    match tryConstInt defLookup ins.Args.[1] with
                    | ValueSome k ->
                        let b, off = canonicalizeAddr defLookup ins.Args.[0]
                        MemStore ({ Base = b; Offset = off + k; Space = 0; Size = sz }, ins.Args.[2])
                    | ValueNone -> MemUnknownWrite
                else MemUnknownWrite
            | _ ->
                match ins.Effect with
                | ReadMemory -> MemUnknownRead
                | WriteMemory -> MemUnknownWrite
                | Pure | MayTrap | Barrier -> MemNone

    /// Classify an instruction's `TbaaTag`.
    let classifyTbaa (ctx: AliasContext<'CustomOp>) (ins: SsaInstr<'CustomOp>) : TbaaTag =
        match ctx.Config.ClassifyTbaa with
        | ValueSome f -> f ins (lookupDef ctx)
        | ValueNone -> TbaaTag.universal

    /// Sound `MayAlias` predicate for `MemOpt` (BasicAA on `MemLoc`).
    let toMayAlias (ctx: AliasContext<'CustomOp>) : MemLoc -> MemLoc -> bool =
        fun a b -> aliasLoc ctx a b <> AliasResult.NoAlias

    /// Sound instruction-level clobber query for `Licm` and `MemOpt`:
    /// Returns `true` if `storeIns` may overwrite memory read by `loadIns`.
    /// ReadOnly loads (e.g. immutable array length headers) are NEVER clobbered by stores
    /// (barriers are checked separately by the caller).
    let mayClobberLoad
        (ctx: AliasContext<'CustomOp>)
        (loadIns: SsaInstr<'CustomOp>)
        (storeIns: SsaInstr<'CustomOp>) : bool =
        let loadTag = classifyTbaa ctx loadIns
        if loadTag.IsReadOnly then
            false
        else
            let storeTag = classifyTbaa ctx storeIns
            if not (TbaaTag.mayAliasTags loadTag storeTag) then
                false
            else
                match classifyAccess ctx loadIns, classifyAccess ctx storeIns with
                | MemLoad loadLoc, MemStore (storeLoc, storeVal) ->
                    let loadRc = loadIns.RegClass
                    let storeRc =
                        if VRegId.isValid storeVal then DenseMap.getOr ctx.RegClasses storeVal -1
                        else -1
                    let li : MemAccessInfo = { Loc = loadLoc; RegClass = loadRc; Tbaa = loadTag }
                    let si : MemAccessInfo = { Loc = storeLoc; RegClass = storeRc; Tbaa = storeTag }
                    aliasInfo ctx li si <> AliasResult.NoAlias
                | MemNone, _ | _, MemNone -> false
                | _ ->
                    // Unknown read or unknown write: only disambiguated by TBAA (already checked above)
                    true
