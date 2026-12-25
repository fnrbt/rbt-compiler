/// Lowers Dinah Core IR (`Dinah.Core.Expr`) to `rbt-compiler`'s shared `HighLang`
/// by normalizing closures, lambdas, objects, and `extend` expressions into closed
/// top-level `HighLang` methods with flat shared environment vectors (`SlotsBlock`)
/// and 4-way shape-directed inline method caches (`Dinah.Pack`).
module Dinah.ToHighLang

open System
open System.Collections.Generic
open System.Runtime.InteropServices
open Js.IR
open Js.IR.Ident
open Js.IR.SemanticDomains
module HL = Js.IR.HighLang
open Dinah.Core
open Dinah.Literal
open Dinah.Layout
open Dinah.Shapes
open Dinah.Util

/// A lifted closed top-level method/setter/lambda/fallback function ready for
/// `Pipeline.compile -> Linearity.linearize -> LowerToLowIR.lower`.
type LiftedMethod = {
    Name: string
    Params: Ident list
    Body: HL.Expr
    /// True if this method has a rest parameter (last param receives a Dinah list).
    HasRest: bool
    /// Fixed (non-rest) parameter count.
    MinArity: int
}

/// Result of lowering a Dinah program or `require` unit.
type LoweredProgram = {
    Main: HL.Expr
    Methods: LiftedMethod[]
    /// Names of all lifted methods (exported when emitting AOT `.rbo`).
    MethodNames: string list
    /// Native literal buffers pinned for the lifetime of `DinahWorld`.
    LiteralCleanup: nativeint[]
    /// `require` header names (empty for standalone scripts).
    Requirements: string list
}

let private dinahBuiltin name args =
    HL.SemanticBuiltin(semanticBuiltinRef DinahSemantics name, args)

let private rtBuiltin name args =
    HL.SemanticBuiltin(semanticBuiltinRef RuntimeSemantics name, args)

let private valId (prefix: string) =
    Ident.genStated (gensym prefix) Types.ValueKind.Value

let private intId (prefix: string) =
    Ident.genStated (gensym prefix) Types.ValueKind.Int

let private rawAddrId (prefix: string) =
    Ident.genStated (gensym prefix) Types.ValueKind.RawAddr

let private smiLit (n: int64) = HL.Lit(HL.LInt (mkSmi n))
let private rawLit (n: int64) = HL.Lit(HL.LInt n)

// ============================================================================
// Boxed-variable & free-variable analysis (adapted from bootstrap NormalizeObjects.fs)
// ============================================================================

let rec private collectBoxed (e: Expr) : Set<string> =
    let col = collectBoxed
    let cols es = es |> List.map col |> Set.unionMany
    let opt = Option.map col >> Option.defaultValue Set.empty
    match e with
    | Located(_, inner) | Escape(_, inner) | Throw(_, inner) | Yield inner -> col inner
    | Literal _ | Ident _ | Resume _ -> Set.empty
    | Assign(name, rhs) -> Set.add name (col rhs)
    | Call(f, args, rest) -> Set.unionMany [ col f; cols args; opt rest ]
    | CallSpecial(_, args) -> cols args
    | Lambda(_, body) -> col body
    | If(c, t, f) -> Set.unionMany [ col c; col t; col f ]
    | Equals(a, b) | NotEquals(a, b) | Seq(a, b) | Defer(a, b) -> Set.union (col a) (col b)
    | Send(o, _, args, rest) -> Set.unionMany [ col o; cols args; opt rest ]
    | SendSetter(o, _, v) -> Set.union (col o) (col v)
    | Let(_, v, body) -> Set.union (col v) (col body)
    | LetRec(defs, body) ->
        let names = defs |> List.map (fun (n, _, _) -> n) |> Set.ofList
        let bodies = defs |> List.map (fun (_, _, b) -> col b) |> Set.unionMany
        Set.unionMany [ names; bodies; col body ]
    | Object(_, exts, proxyOpt, methods, setters, fbOpt) ->
        let mems = (methods @ setters) |> List.map (fun (_, _, b) -> col b) |> Set.unionMany
        Set.unionMany [ cols exts; opt proxyOpt; mems; opt fbOpt ]
    | For(defs, body) ->
        Set.union (defs |> List.map (snd >> col) |> Set.unionMany) (col body)
    | Try(body, clauses) ->
        let cs = clauses |> List.map (fun (_, _, h) -> col h) |> Set.unionMany
        Set.union (col body) cs

let rec private freeVars (e: Expr) : Set<string> =
    let fv = freeVars
    let fvs es = es |> List.map fv |> Set.unionMany
    let opt = Option.map fv >> Option.defaultValue Set.empty
    let funFvs ((args, restOpt), body) extraBound =
        let bound = Set.ofList (extraBound @ args @ Option.toList restOpt)
        Set.difference (fv body) bound
    match e with
    | Located(_, inner) | Throw(_, inner) | Yield inner -> fv inner
    | Escape(name, body) -> Set.remove name (fv body)
    | Literal _ | Resume _ -> Set.empty
    | Ident x -> Set.singleton x
    | Assign(x, rhs) -> Set.add x (fv rhs)
    | Call(f, args, rest) -> Set.unionMany [ fv f; fvs args; opt rest ]
    | CallSpecial(_, args) -> fvs args
    | Lambda(args, body) -> funFvs (args, body) []
    | If(c, t, f) -> Set.unionMany [ fv c; fv t; fv f ]
    | Equals(a, b) | NotEquals(a, b) | Seq(a, b) | Defer(a, b) -> Set.union (fv a) (fv b)
    | Send(o, _, args, rest) -> Set.unionMany [ fv o; fvs args; opt rest ]
    | SendSetter(o, _, v) -> Set.union (fv o) (fv v)
    | Let(x, v, body) -> Set.union (fv v) (Set.remove x (fv body))
    | LetRec(defs, body) ->
        let names = defs |> List.map (fun (n, _, _) -> n) |> Set.ofList
        let defFvs = defs |> List.map (fun (_, args, b) -> funFvs (args, b) []) |> Set.unionMany
        Set.difference (Set.union defFvs (fv body)) names
    | Object(receiver, exts, proxyOpt, methods, setters, fbOpt) ->
        let memFvs =
            (methods @ setters)
            |> List.map (fun (_, args, b) -> funFvs (args, b) [ receiver ])
            |> Set.unionMany
        // Also capture free vars referenced by `case ... else` fallback body!
        Set.unionMany [ fvs exts; opt proxyOpt; memFvs; opt fbOpt ]
    | For(defs, body) ->
        let names = defs |> List.map fst |> Set.ofList
        let rhs = defs |> List.map (snd >> fv) |> Set.unionMany
        Set.union rhs (Set.difference (fv body) names)
    | Try(body, clauses) ->
        let clauseFvs (arg, nextOpt, h) =
            Set.difference (fv h) (Set.ofList (arg :: Option.toList nextOpt))
        Set.union (fv body) (clauses |> List.map clauseFvs |> Set.unionMany)

let private boundInScope (envMap: Map<string, int>) (locals: Map<string, Ident>) (name: string) =
    Map.containsKey name locals || Map.containsKey name envMap

/// Build a sequence of statements computing `items` into a fresh Dinah `SlotsBlock` list.
let private emitListOf (elemExprs: HL.Expr list) : HL.Expr =
    let lId = valId "list"
    let baseAlloc = dinahBuiltin "dinah_list_new" [ rawLit (int64 (max 4 elemExprs.Length)) ]
    let pushes =
        elemExprs
        |> List.fold (fun acc e -> HL.Seq(acc, dinahBuiltin "dinah_list_push" [ HL.Var lId; e ])) (HL.Var lId)
    HL.Let([ lId ], baseAlloc, pushes)

/// Build a fixed `SlotsBlock` Dinah tuple.
let private emitTupleOf (elemExprs: HL.Expr list) : HL.Expr =
    let tId = valId "tuple"
    let envId = valId "tenv"
    let baseAlloc = dinahBuiltin "dinah_tuple_new" [ rawLit (int64 elemExprs.Length) ]
    match elemExprs with
    | [] -> baseAlloc
    | _ ->
        let stores =
            elemExprs
            |> List.mapi (fun i e -> dinahBuiltin "dinah_env_set" [ HL.Var envId; rawLit (int64 i); e ])
            |> List.reduce (fun a b -> HL.Seq(a, b))
        HL.Let([ tId ], baseAlloc,
            HL.Let([ envId ], dinahBuiltin "dinah_env_get" [
                // Load tuple's layer0 env directly: wait, tuple is a Dinah object whose env is at +12.
                // Use dinah_tuple_set? Better: allocate env, store elems, wrap in dinah_make_object!
                HL.Var tId; rawLit 0L ], HL.Seq(stores, HL.Var tId)))

/// Actually construct a Dinah tuple cleanly using `dinah_alloc_env` + `dinah_make_object`.
let private emitTupleClean (elemExprs: HL.Expr list) : HL.Expr =
    let envId = valId "tenv"
    let baseAlloc = dinahBuiltin "dinah_alloc_env" [ rawLit (int64 elemExprs.Length) ]
    let makeObj = dinahBuiltin "dinah_make_object" [ smiLit (int64 ShapeTuple); HL.Var envId; rawLit ValNull ]
    if elemExprs.IsEmpty then
        HL.Let([ envId ], baseAlloc, makeObj)
    else
        let stores =
            elemExprs
            |> List.mapi (fun i e -> dinahBuiltin "dinah_env_set" [ HL.Var envId; rawLit (int64 i); e ])
            |> List.reduce (fun a b -> HL.Seq(a, b))
        HL.Let([ envId ], baseAlloc, HL.Seq(stores, makeObj))

/// Construct a Dinah capture vector (`SlotsBlock`) or `ValNull` when empty.
let private emitEnvVector (capExprs: HL.Expr list) : HL.Expr =
    if capExprs.IsEmpty then rawLit ValNull
    else
        let envId = valId "env"
        let alloc = dinahBuiltin "dinah_alloc_env" [ rawLit (int64 capExprs.Length) ]
        let stores =
            capExprs
            |> List.mapi (fun i e -> dinahBuiltin "dinah_env_set" [ HL.Var envId; rawLit (int64 i); e ])
            |> List.reduce (fun a b -> HL.Seq(a, b))
        HL.Let([ envId ], alloc, HL.Seq(stores, HL.Var envId))

// ============================================================================
// Lowering Context & Main Pass
// ============================================================================

type private LowerEnv = {
    /// Lexical variables in the current lifted function (`name -> Ident`).
    Locals: Map<string, Ident>
    /// Captured variables in the current lifted function's `$env` (`name -> slotIdx`).
    EnvMap: Map<string, int>
    /// `$env` parameter Ident (None in `<main>`).
    EnvParam: Ident option
    /// Active escape tokens (`escapeName -> tokenId`).
    Escapes: Map<string, int64>
    /// Active `For` loop variable bindings (when inside a loop body).
    ForLoopVars: (string * Ident) list option
    /// Lexical name -> builtin special identifier map (e.g. `$dynamic`, `messages`, `types`).
    Specials: Set<string>
}

/// Optional AOT dynamic-RBO emission hooks (None = JIT mode with host pointers).
type AotEmitHooks = {
    AllocPicIndex: unit -> int64
    EncodeStringLiteral: string -> int64
    EncodeBigIntLiteral: bigint -> int64
    LoadPicBase: HL.Expr
    LoadModCtx: HL.Expr
    PicMissCbAddr: HL.Expr
    InternExtendCbAddr: HL.Expr
    ResolveSlowCbAddr: HL.Expr
}

let private lowerCoreProgram (world: DinahWorld) (reqs: string list) (root: Expr) (emitSlowDispatch: HL.Expr -> int -> uint32 -> HL.Expr list -> HL.Expr) (emitSpreadDispatch: HL.Expr -> int -> bool -> HL.Expr -> HL.Expr) (aotOpt: AotEmitHooks option) : LoweredProgram =
    let boxed = collectBoxed root
    let lifted = ResizeArray<LiftedMethod>()
    let literalBuffers = ResizeArray<nativeint>()
    let stringLitCache = Dictionary<string, nativeint * int64>(StringComparer.Ordinal)
    let mutable methodCounter = 0
    let mutable tokenCounter = 1L

    let freshMethodName (hint: string) =
        methodCounter <- methodCounter + 1
        sprintf "dinah_fn_%d_%s" methodCounter (Js.IR.SymbolName.sanitizeIdent hint)

    let freshTokenId () =
        let id = tokenCounter
        tokenCounter <- tokenCounter + 1L
        id

    let internStringBuf (s: string) : nativeint * int64 =
        match stringLitCache.TryGetValue s with
        | true, pair -> pair
        | false, _ ->
            let p = Marshal.StringToHGlobalUni s
            literalBuffers.Add p
            let pair = (p, int64 s.Length)
            stringLitCache.[s] <- pair
            pair

    let emitRelLitLoad (relOff: int64) : HL.Expr =
        let pId = rawAddrId "dlitp"
        let bId = intId "dlitb"
        let rId = valId "dlitr"
        HL.Let([ pId ], HL.Intrinsic(Types.SymbolAddress DinahDynLitBaseSymbol, []),
            HL.Let([ bId ], HL.Load(Types.W64, Types.LoadKind Types.ValueKind.Int, HL.Var pId),
                HL.Let([ rId ], HL.Op(Types.IAdd Types.W64, [ HL.Var bId; rawLit relOff ]),
                    HL.Var rId)))

    let emitStaticShapeSmi (tmpl: TemplateDef) : HL.Expr =
        match aotOpt with
        | None -> smiLit (int64 tmpl.StaticShapeId)
        | Some aot ->
            let mcId = rawAddrId "dsmc"
            let smId = rawAddrId "dssm"
            let sidId = intId "dssid"
            HL.Let([ mcId ], aot.LoadModCtx,
                HL.Let([ smId ], HL.Load(Types.W64, Types.LoadKind Types.ValueKind.RawAddr, HL.Op(Types.IAdd Types.W64, [ HL.Var mcId; rawLit (int64 ModCtxShapeMapOff) ])),
                    HL.Let([ sidId ], HL.Load(Types.W32, Types.LoadKind Types.ValueKind.Int, HL.Op(Types.IAdd Types.W64, [ HL.Var smId; rawLit (int64 (tmpl.TemplateId * 4)) ])),
                        HL.Op(Types.IOr Types.W64, [ HL.Op(Types.IShl Types.W64, [ HL.Var sidId; rawLit 3L ]); rawLit 1L ]))))

    let emitStringLit (s: string) : HL.Expr =
        match aotOpt with
        | Some aot -> emitRelLitLoad (aot.EncodeStringLiteral s)
        | None ->
            let ptr, len = internStringBuf s
            dinahBuiltin "dinah_string_from_utf16" [ rawLit (int64 ptr); rawLit len ]

    let emitBigIntLit (n: bigint) : HL.Expr =
        if n >= bigint SmiMin && n <= bigint SmiMax then
            smiLit (int64 n)
        elif n >= bigint Int64.MinValue && n <= bigint Int64.MaxValue then
            rtBuiltin "bi_from_i64" [ rawLit (int64 n) ]
        else
            match aotOpt with
            | Some aot -> emitRelLitLoad (aot.EncodeBigIntLiteral n)
            | None ->
                // Two's complement little-endian 32-bit limbs
                let isNeg = n < 0I
                let bytes = n.ToByteArray() // signed little-endian two's complement
                let limbCount = (bytes.Length + 3) / 4
                let padded = Array.zeroCreate<byte> (limbCount * 4)
                Array.blit bytes 0 padded 0 bytes.Length
                if isNeg then
                    for i = bytes.Length to padded.Length - 1 do
                        padded.[i] <- 0xFFuy
                let limbs = Array.init limbCount (fun i -> BitConverter.ToInt32(padded, i * 4))
                // Trim redundant sign-extension words to keep canonical form
                let fill = if isNeg then -1 else 0
                let mutable count = limbs.Length
                while count > 0 && limbs.[count - 1] = fill do
                    count <- count - 1
                let p = Marshal.AllocHGlobal(max 4 (count * 4))
                literalBuffers.Add p
                for i = 0 to count - 1 do
                    Marshal.WriteInt32(p, i * 4, limbs.[i])
                dinahBuiltin "dinah_bigint_from_limbs" [ rawLit (int64 p); rawLit (int64 count); rawLit (if isNeg then 1L else 0L) ]

    let emitCell (ctx: LowerEnv) (name: string) : HL.Expr =
        match Map.tryFind name ctx.Locals with
        | Some id -> HL.Var id
        | None ->
            match Map.tryFind name ctx.EnvMap, ctx.EnvParam with
            | Some slot, Some envId ->
                dinahBuiltin "dinah_env_get" [ HL.Var envId; rawLit (int64 slot) ]
            | _ ->
                if name = "$dynamic" || name = "messages" || name = "types" then
                    // Handled at call site; return null placeholder if referenced as value.
                    rawLit ValNull
                else
                    failwithf "DinahToHighLang: unbound variable '%s'" name

    let readVar (ctx: LowerEnv) (name: string) : HL.Expr =
        if Map.containsKey name ctx.Escapes then
            failwithf "DinahToHighLang: escape '%s' must be called directly" name
        let cell = emitCell ctx name
        let isBound = boundInScope ctx.EnvMap ctx.Locals name
        if Set.contains name boxed && isBound then
            dinahBuiltin "dinah_unbox" [ cell ]
        else cell

    let assignVar (ctx: LowerEnv) (name: string) (rhs: HL.Expr) : HL.Expr =
        let cell = emitCell ctx name
        let isBound = boundInScope ctx.EnvMap ctx.Locals name
        if Set.contains name boxed && isBound then
            dinahBuiltin "dinah_set_box" [ cell; rhs ]
        else
            match Map.tryFind name ctx.Locals with
            | Some id -> HL.Set(id, rhs)
            | None -> failwithf "DinahToHighLang: cannot assign to unboxed captured/unbound variable '%s'" name

    let boxParams (names: (string * Ident) list) (body: HL.Expr) : HL.Expr * (string * Ident) list =
        let renamed =
            names |> List.map (fun (n, rawId) ->
                if Set.contains n boxed then n, rawId, Some (valId (n + "_box"))
                else n, rawId, None)
        let wrapped =
            List.foldBack (fun (_, rawId, boxOpt) acc ->
                match boxOpt with
                | Some bId -> HL.Let([ bId ], dinahBuiltin "dinah_alloc_box" [ HL.Var rawId ], acc)
                | None -> acc) renamed body
        let outLocals =
            renamed |> List.map (fun (n, rawId, boxOpt) -> n, defaultArg boxOpt rawId)
        wrapped, outLocals

    /// Emit a static fixed-arity message send through the 4-way shape-directed PIC.
    let emitPicSend (recvExpr: HL.Expr) (selName: string) (isSetter: bool) (argExprs: HL.Expr list) : HL.Expr =
        let selId = world.InternSelector selName
        let arityFlags = encodeArity argExprs.Length false isSetter
        let recvId = valId "recv"
        let argIds = argExprs |> List.mapi (fun i _ -> valId (sprintf "arg%d" i))
        let entryId = intId "entry"
        let effRecvId = valId "effrecv"
        let envId = valId "layerenv"
        let statusId = intId "pstatus"

        let callArgs = HL.Var effRecvId :: HL.Var envId :: (argIds |> List.map HL.Var)
        let rcResId = valId "rcres"
        let fastCall = HL.Let([ rcResId ], HL.RuntimeCall(HL.Var entryId, callArgs), HL.Var rcResId)
        let slowPath =
            HL.Let([ statusId ], dinahBuiltin Pack.picStatusBuiltinName [],
                HL.IfRawBool(
                    HL.Op(Types.ICmp(Types.W64, Types.Lt), [ HL.Var statusId; rawLit 0L ]),
                    HL.IfRawBool(
                        HL.Op(Types.ICmp(Types.W64, Types.Eq), [ HL.Var statusId; rawLit PicMissArity ]),
                        HL.Throw(0, [ emitStringLit (sprintf "arity mismatch for '%s'" selName) ]),
                        HL.Throw(0, [ emitStringLit (sprintf "missing method '%s'" selName) ])),
                    emitSlowDispatch (HL.Var effRecvId) selId arityFlags (argIds |> List.map HL.Var)))

        let probeExpr =
            match aotOpt with
            | Some aot ->
                let picIdx = aot.AllocPicIndex ()
                dinahBuiltin Pack.picProbeAotBuiltinName [
                    HL.Var recvId
                    aot.LoadPicBase
                    aot.LoadModCtx
                    aot.PicMissCbAddr
                    rawLit picIdx
                    rawLit (int64 selId)
                    rawLit (int64 arityFlags) ]
            | None ->
                let picSlotAddr = world.PicArena.AllocSlot()
                dinahBuiltin Pack.picProbeBuiltinName [
                    HL.Var recvId
                    rawLit picSlotAddr
                    rawLit (int64 selId)
                    rawLit (int64 arityFlags)
                    rawLit world.PicMissCallbackAddress ]

        let body =
            HL.Let([ entryId ],
                probeExpr,
                HL.Let([ effRecvId ], dinahBuiltin Pack.picRecvBuiltinName [],
                    HL.IfRawBool(
                        HL.Op(Types.ICmp(Types.W64, Types.Ne), [ HL.Var entryId; rawLit 0L ]),
                        HL.Let([ envId ], dinahBuiltin Pack.picEnvBuiltinName [], fastCall),
                        slowPath)))

        let withArgs =
            List.foldBack (fun (id, expr) acc -> HL.Let([ id ], expr, acc)) (List.zip argIds argExprs) body
        HL.Let([ recvId ], recvExpr, withArgs)

    let rec emitExpr (ctx: LowerEnv) (e: Expr) : HL.Expr =
        match e with
        | Located(_, inner) -> emitExpr ctx inner
        | Literal l ->
            match l with
            | Literal.Int n -> emitBigIntLit n
            | Literal.Bool b -> rawLit (if b then ValTrue else ValFalse)
            | Literal.Null -> rawLit ValNull
            | Literal.Void -> rawLit ValVoid
            | Literal.String s -> emitStringLit s
            | Literal.Symbol s ->
                let symId = world.InternSymbol s
                dinahBuiltin "dinah_symbol_new" [ emitStringLit s; rawLit (int64 symId) ]
            | Literal.Char c -> smiLit (int64 (int c))
            | Literal.Float f ->
                // Approximate exact integer fallback only when needed; Dinah programs use ints.
                smiLit (int64 f)
        | Ident name -> readVar ctx name
        | Assign(name, value) -> assignVar ctx name (emitExpr ctx value)
        | Let(name, value, body) ->
            let v = emitExpr ctx value
            let boundId = valId name
            let boundVal = if Set.contains name boxed then dinahBuiltin "dinah_alloc_box" [ v ] else v
            let ctx' = { ctx with Locals = Map.add name boundId ctx.Locals }
            HL.Let([ boundId ], boundVal, emitExpr ctx' body)
        | LetRec(defs, body) ->
            // Pre-allocate boxes for all mutually recursive functions.
            let boxes = defs |> List.map (fun (n, _, _) -> n, valId (n + "_rec"))
            let ctx' =
                { ctx with
                    Locals = boxes |> List.fold (fun m (n, id) -> Map.add n id m) ctx.Locals }
            let sets =
                defs |> List.mapi (fun i (_, fa, fnBody) ->
                    let _, boxId = boxes.[i]
                    let cl = emitShapedObject ctx' "$ignored" [] None [ ("call", fa, fnBody) ] [] None
                    dinahBuiltin "dinah_set_box" [ HL.Var boxId; cl ])
            let bodyHl = emitExpr ctx' body
            let seqBody = List.foldBack (fun s acc -> HL.Seq(s, acc)) sets bodyHl
            List.foldBack (fun (_, boxId) acc ->
                HL.Let([ boxId ], dinahBuiltin "dinah_alloc_box" [ rawLit ValFalse ], acc)) boxes seqBody
        | Seq(a, b) -> HL.Seq(emitExpr ctx a, emitExpr ctx b)
        | If(c, t, f) ->
            HL.IfRawBool(
                dinahBuiltin Pack.isTruthyBuiltinName [ emitExpr ctx c ],
                emitExpr ctx t,
                emitExpr ctx f)
        | Equals(a, b) ->
            let va = emitExpr ctx a
            let vb = emitExpr ctx b
            dinahBuiltin "dinah_eq" [ va; vb ]
        | NotEquals(a, b) ->
            let va = emitExpr ctx a
            let vb = emitExpr ctx b
            dinahBuiltin "dinah_neq" [ va; vb ]
        | Call(Ident escName, args, None) when Map.containsKey escName ctx.Escapes ->
            let tokId = ctx.Escapes.[escName]
            let payload =
                match args with
                | [] -> rawLit ValVoid
                | [ x ] -> emitExpr ctx x
                | xs -> emitTupleClean (List.map (emitExpr ctx) xs)
            HL.Throw(0, [ dinahBuiltin "dinah_make_exit_packet" [ rawLit tokId; payload ] ])
        | Call(Ident name, [ v ], None) when name = "$dynamic" && not (boundInScope ctx.EnvMap ctx.Locals name) ->
            dinahBuiltin "dinah_dynamic_new" [ emitExpr ctx v ]
        | Call(Ident name, [ h ], None) when name = "messages" && not (boundInScope ctx.EnvMap ctx.Locals name) ->
            emitMessagesObject ctx h
        | Call(Ident name, [ v ], None) when name = "types" && not (boundInScope ctx.EnvMap ctx.Locals name) ->
            dinahBuiltin "dinah_type_of" [ emitExpr ctx v ]
        | Call(f, args, None) ->
            emitPicSend (emitExpr ctx f) "call" false (List.map (emitExpr ctx) args)
        | Call(f, args, Some rest) ->
            let recvId = valId "sprecv"
            let argsListId = valId "spargs"
            let spreadId = valId "spread"
            let szId = valId "spsz"
            let iId = valId "spi"
            let selId = world.InternSelector "call"
            HL.Let([ recvId ], emitExpr ctx f,
                HL.Let([ argsListId ], emitListOf (List.map (emitExpr ctx) args),
                    HL.Let([ spreadId ], emitExpr ctx rest,
                        HL.Let([ szId ], emitPicSend (HL.Var spreadId) "size" false [],
                            HL.Let([ iId ], smiLit 0L,
                                HL.Seq(
                                    HL.Loop(
                                        HL.IfRawBool(
                                            dinahBuiltin Pack.isTruthyBuiltinName [ emitPicSend (HL.Var iId) "<" false [ HL.Var szId ] ],
                                            HL.Seq(
                                                dinahBuiltin "dinah_list_push" [ HL.Var argsListId; emitPicSend (HL.Var spreadId) "[]" false [ HL.Var iId ] ],
                                                HL.Seq(
                                                    HL.Set(iId, dinahBuiltin "dinah_int_add" [ HL.Var iId; smiLit 1L ]),
                                                    HL.Continue 0)),
                                            HL.Break(0, [ rawLit ValVoid ]))),
                                    emitSpreadDispatch (HL.Var recvId) selId false (HL.Var argsListId)))))))
        | CallSpecial("not", [ x ]) ->
            dinahBuiltin "dinah_not" [ emitExpr ctx x ]
        | CallSpecial("make-dinah-list", elems)
        | CallSpecial("list", elems) ->
            emitListOf (List.map (emitExpr ctx) elems)
        | CallSpecial("items->dinah-list", [ x ]) ->
            emitExpr ctx x
        | CallSpecial("items->dinah-list", elems) ->
            emitListOf (List.map (emitExpr ctx) elems)
        | CallSpecial("dinah-list-items", [ x ]) ->
            emitExpr ctx x
        | CallSpecial("append", [ a; b ]) ->
            let dstId = valId "applist"
            let srcId = valId "appsrc"
            let szId = valId "appsz"
            let iId = valId "appi"
            HL.Let([ dstId ], emitExpr ctx a,
                HL.Let([ srcId ], emitExpr ctx b,
                    HL.Let([ szId ], emitPicSend (HL.Var srcId) "size" false [],
                        HL.Let([ iId ], smiLit 0L,
                            HL.Seq(
                                HL.Loop(
                                    HL.IfRawBool(
                                        dinahBuiltin Pack.isTruthyBuiltinName [ emitPicSend (HL.Var iId) "<" false [ HL.Var szId ] ],
                                        HL.Seq(
                                            dinahBuiltin "dinah_list_push" [ HL.Var dstId; emitPicSend (HL.Var srcId) "[]" false [ HL.Var iId ] ],
                                            HL.Seq(
                                                HL.Set(iId, dinahBuiltin "dinah_int_add" [ HL.Var iId; smiLit 1L ]),
                                                HL.Continue 0)),
                                        HL.Break(0, [ rawLit ValVoid ]))),
                                HL.Var dstId)))))
        | CallSpecial("tuple", elems) ->
            emitTupleClean (List.map (emitExpr ctx) elems)
        | CallSpecial("make-dinah-map", kvs) ->
            let mId = valId "map"
            let pairs = kvs |> List.chunkBySize 2
            let alloc = dinahBuiltin "dinah_map_new" [ rawLit (int64 (max 4 pairs.Length)) ]
            let stores =
                pairs |> List.fold (fun acc pair ->
                    match pair with
                    | [ k; v ] -> HL.Seq(acc, dinahBuiltin "dinah_map_set" [ HL.Var mId; emitExpr ctx k; emitExpr ctx v ])
                    | _ -> acc) (HL.Var mId)
            HL.Let([ mId ], alloc, HL.Seq(stores, HL.Var mId))
        | CallSpecial("d/control", [ Ident escName ]) ->
            match Map.tryFind escName ctx.Escapes with
            | Some tokId ->
                // Construct a callable exit object whose `call(...args)` throws the exit packet.
                emitExitCallable tokId
            | None ->
                failwithf "DinahToHighLang: unknown escape '%s' in d/control" escName
        | CallSpecial("for/in", [ iterable; visitLambda ]) ->
            // Generic `for-in` lowering using `size()`/`[]` or `iterate(visitor)`.
            emitForIn ctx iterable visitLambda
        | CallSpecial(name, args) ->
            failwithf "DinahToHighLang: unsupported CallSpecial '%s' (%d args)" name args.Length
        | Send(Ident name, "call", [ v ], None) when name = "$dynamic" && not (boundInScope ctx.EnvMap ctx.Locals name) ->
            dinahBuiltin "dinah_dynamic_new" [ emitExpr ctx v ]
        | Send(Ident name, "call", [ h ], None) when name = "messages" && not (boundInScope ctx.EnvMap ctx.Locals name) ->
            emitMessagesObject ctx h
        | Send(Ident name, "call", [ v ], None) when name = "types" && not (boundInScope ctx.EnvMap ctx.Locals name) ->
            dinahBuiltin "dinah_type_of" [ emitExpr ctx v ]
        | Send(obj, sel, args, None) ->
            emitPicSend (emitExpr ctx obj) sel false (List.map (emitExpr ctx) args)
        | Send(obj, sel, args, Some rest) ->
            let recvId = valId "sprecv"
            let argsListId = valId "spargs"
            let spreadId = valId "spread"
            let szId = valId "spsz"
            let iId = valId "spi"
            let selId = world.InternSelector sel
            HL.Let([ recvId ], emitExpr ctx obj,
                HL.Let([ argsListId ], emitListOf (List.map (emitExpr ctx) args),
                    HL.Let([ spreadId ], emitExpr ctx rest,
                        HL.Let([ szId ], emitPicSend (HL.Var spreadId) "size" false [],
                            HL.Let([ iId ], smiLit 0L,
                                HL.Seq(
                                    HL.Loop(
                                        HL.IfRawBool(
                                            dinahBuiltin Pack.isTruthyBuiltinName [ emitPicSend (HL.Var iId) "<" false [ HL.Var szId ] ],
                                            HL.Seq(
                                                dinahBuiltin "dinah_list_push" [ HL.Var argsListId; emitPicSend (HL.Var spreadId) "[]" false [ HL.Var iId ] ],
                                                HL.Seq(
                                                    HL.Set(iId, dinahBuiltin "dinah_int_add" [ HL.Var iId; smiLit 1L ]),
                                                    HL.Continue 0)),
                                            HL.Break(0, [ rawLit ValVoid ]))),
                                    emitSpreadDispatch (HL.Var recvId) selId false (HL.Var argsListId)))))))
        | SendSetter(obj, sel, value) ->
            emitPicSend (emitExpr ctx obj) sel true [ emitExpr ctx value ]
        | Lambda(args, body) ->
            emitShapedObject ctx "$ignored" [] None [ ("call", args, body) ] [] None
        | Object(receiver, exts, proxyOpt, methods, setters, fbOpt) ->
            emitShapedObject ctx receiver exts proxyOpt methods setters fbOpt
        | Escape(name, body) ->
            let tokId = freshTokenId ()
            let ctx' = { ctx with Escapes = Map.add name tokId ctx.Escapes }
            let exnId = valId "exn"
            let handler =
                HL.IfRawBool(
                    HL.Op(Types.ICmp(Types.W64, Types.Ne), [ dinahBuiltin "dinah_is_exit_packet" [ HL.Var exnId ]; rawLit 0L ]),
                    HL.IfRawBool(
                        HL.Op(Types.ICmp(Types.W64, Types.Eq), [ dinahBuiltin "dinah_exit_token_id" [ HL.Var exnId ]; rawLit tokId ]),
                        dinahBuiltin "dinah_exit_payload" [ HL.Var exnId ],
                        HL.Throw(0, [ HL.Var exnId ])),
                    HL.Throw(0, [ HL.Var exnId ]))
            HL.Try(emitExpr ctx' body, [ (0, [ exnId ], handler) ], None)
        | For(defs, body) ->
            // Named loop: tail iteration via HL.Loop / HL.Continue / HL.Break!
            // Inside `body`, `$continue` is in scope as an Escape throwing a tuple of next args.
            // We catch `$continue`'s exit token inside the loop body, update loop vars, and continue!
            let initIds = defs |> List.map (fun (n, _) -> n, valId (n + "_init"))
            let loopVarIds = defs |> List.map (fun (n, _) -> n, valId (n + "_loop"))
            let contTok = freshTokenId ()
            let hasContinue = true
            let innerBodyCtx =
                let boxIds =
                    loopVarIds |> List.map (fun (n, lid) -> n, if Set.contains n boxed then valId (n + "_lbox") else lid)
                let ctxBody =
                    { ctx with
                        Locals = boxIds |> List.fold (fun m (n, id) -> Map.add n id m) ctx.Locals }
                boxIds, ctxBody
            let boxIds, ctxBody = innerBodyCtx
            let resId = valId "lres"
            let contExn = valId "cexn"
            let payloadId = valId "cpayload"
            // Wrap loop body in Escape($continue) if loop syntax used it; Wait: LowerSyntax ALREADY wrapped body in Escape($continue)!
            // So we simply run `emitExpr ctx body` inside `HL.Loop` — wait, in LowerSyntax:
            //   control "$break" (C.For(params', control "$continue" body))
            // `C.For`'s body returns normally with next-values tuple OR void when `$continue` escapes!
            // Actually, in LowerSyntax: `control "$continue"` catches `$continue` and returns the payload tuple!
            // So when `C.For`'s body finishes one iteration, its return value IS the tuple of next loop args!
            let bodyExpr = emitExpr ctxBody body
            let assignNext =
                if defs.IsEmpty then
                    HL.Seq(bodyExpr, HL.Continue 0)
                else
                    HL.Let([ payloadId ], bodyExpr,
                        List.foldBack (fun (i, (_, lid)) acc ->
                            let nextVal =
                                if defs.Length = 1 then HL.Var payloadId
                                else dinahBuiltin "dinah_list_get" [ HL.Var payloadId; smiLit (int64 i) ]
                            HL.Seq(HL.Set(lid, nextVal), acc))
                            (List.indexed loopVarIds)
                            (HL.Continue 0))
            let boxedStep =
                List.foldBack (fun ((n, lid), (_, bid)) acc ->
                    if Set.contains n boxed then
                        HL.Let([ bid ], dinahBuiltin "dinah_alloc_box" [ HL.Var lid ], acc)
                    else acc)
                    (List.zip loopVarIds boxIds)
                    assignNext
            ignore (contTok, hasContinue, resId, contExn)
            let loopExpr = HL.Loop boxedStep
            let withLoopVars =
                List.foldBack (fun ((_, initId), (_, lid)) acc -> HL.Let([ lid ], HL.Var initId, acc))
                    (List.zip initIds loopVarIds) loopExpr
            List.foldBack (fun ((_, expr), (_, initId)) acc -> HL.Let([ initId ], emitExpr ctx expr, acc))
                (List.zip defs initIds) withLoopVars
        | Defer(cleanup, body) ->
            let exnId = valId "dexn"
            let resId = valId "dres"
            let catchHandler =
                HL.Seq(emitExpr ctx cleanup, HL.Throw(0, [ HL.Var exnId ]))
            HL.Let([ resId ],
                HL.Try(emitExpr ctx body, [ (0, [ exnId ], catchHandler) ], None),
                HL.Seq(emitExpr ctx cleanup, HL.Var resId))
        | Throw(_, value) ->
            HL.Throw(0, [ emitExpr ctx value ])
        | Try(body, []) -> emitExpr ctx body
        | Try(body, clauses) ->
            let exnId = valId "texn"
            let rec buildClauses = function
                | [] -> HL.Throw(0, [ HL.Var exnId ])
                | (argName, nextOpt, handler) :: rest ->
                    let boundId = valId argName
                    let boundVal =
                        if Set.contains argName boxed then dinahBuiltin "dinah_alloc_box" [ HL.Var exnId ]
                        else HL.Var exnId
                    let hCtx = { ctx with Locals = Map.add argName boundId ctx.Locals }
                    match nextOpt with
                    | None ->
                        HL.Let([ boundId ], boundVal, emitExpr hCtx handler)
                    | Some nextName ->
                        // Guarded catch: pass a 0-arg thunk object whose `call()` runs `rest`
                        let nextObj = emitZeroArgThunk hCtx (buildClauses rest)
                        let nextId = valId nextName
                        let hCtx' = { hCtx with Locals = Map.add nextName nextId hCtx.Locals }
                        HL.Let([ boundId ], boundVal,
                            HL.Let([ nextId ], nextObj, emitExpr hCtx' handler))
            let catchAll =
                // Never let user catch swallow non-local return/break/continue exit packets!
                HL.IfRawBool(
                    HL.Op(Types.ICmp(Types.W64, Types.Ne), [ dinahBuiltin "dinah_is_exit_packet" [ HL.Var exnId ]; rawLit 0L ]),
                    HL.Throw(0, [ HL.Var exnId ]),
                    buildClauses clauses)
            HL.Try(emitExpr ctx body, [ (0, [ exnId ], catchAll) ], None)
        | Yield _ | Resume _ ->
            failwith "DinahToHighLang: legacy yield/resume not supported (use control.run protocol)"

    and emitExitCallable (tokId: int64) : HL.Expr =
        let mName = freshMethodName "exit"
        let recvId = valId "recv"
        let envId = valId "env"
        let argId = valId "val"
        let body = HL.Throw(0, [ dinahBuiltin "dinah_make_exit_packet" [ rawLit tokId; HL.Var argId ] ])
        let mDef0 : TemplateMethod =
            { SelectorId = world.InternSelector "call"
              ArityFlags = encodeArity 0 false false
              LiftedName = mName + "_0"
              EntryAddr = 0L }
        let mDef1 : TemplateMethod =
            { SelectorId = world.InternSelector "call"
              ArityFlags = encodeArity 1 false false
              LiftedName = mName + "_1"
              EntryAddr = 0L }
        // Register 1-arg exit (used by `return v` and `break v`) and 0-arg exit (used by `continue`).
        lifted.Add { Name = mDef0.LiftedName; Params = [ recvId; envId ]; Body = HL.Throw(0, [ dinahBuiltin "dinah_make_exit_packet" [ rawLit tokId; rawLit ValVoid ] ]); HasRest = false; MinArity = 0 }
        lifted.Add { Name = mDef1.LiftedName; Params = [ valId "r1"; valId "e1"; argId ]; Body = body; HasRest = false; MinArity = 1 }
        // Wait: Dinah `continue a, b` passes multiple args! Support 2-arg and 3-arg too via rest flag?
        // Actually our template lookup keys on (selectorId, isSetter), so register ONE rest-param `call` method!
        let restName = freshMethodName "exit_rest"
        let rId = valId "rr"
        let eId = valId "re"
        let argsListId = valId "rargs"
        let restBody =
            let szId = valId "sz"
            HL.Let([ szId ], dinahBuiltin "dinah_list_size" [ HL.Var argsListId ],
                HL.IfRawBool(
                    HL.Op(Types.ICmp(Types.W64, Types.Eq), [ HL.Var szId; smiLit 0L ]),
                    HL.Throw(0, [ dinahBuiltin "dinah_make_exit_packet" [ rawLit tokId; rawLit ValVoid ] ]),
                    HL.IfRawBool(
                        HL.Op(Types.ICmp(Types.W64, Types.Eq), [ HL.Var szId; smiLit 1L ]),
                        HL.Throw(0, [ dinahBuiltin "dinah_make_exit_packet" [ rawLit tokId; dinahBuiltin "dinah_list_get" [ HL.Var argsListId; smiLit 0L ] ] ]),
                        HL.Throw(0, [ dinahBuiltin "dinah_make_exit_packet" [ rawLit tokId; HL.Var argsListId ] ]))))
        lifted.Add { Name = restName; Params = [ rId; eId; argsListId ]; Body = restBody; HasRest = true; MinArity = 0 }
        let mDefRest : TemplateMethod =
            { SelectorId = world.InternSelector "call"
              ArityFlags = encodeArity 0 true false
              LiftedName = restName
              EntryAddr = 0L }
        let tmpl = world.RegisterTemplate(0, false, false, [| mDefRest |], None)
        dinahBuiltin "dinah_make_object" [ emitStaticShapeSmi tmpl; rawLit ValNull; rawLit ValNull ]

    and emitZeroArgThunk (ctx: LowerEnv) (bodyHl: HL.Expr) : HL.Expr =
        let rec collectFree (bound: Set<Ident>) (e: HL.Expr) : Set<Ident> =
            match e with
            | HL.Var v -> if Set.contains v bound then Set.empty else Set.singleton v
            | HL.Let(ns, v, b) -> Set.union (collectFree bound v) (collectFree (List.fold (fun s n -> Set.add n s) bound ns) b)
            | HL.Set(n, v) -> Set.union (if Set.contains n bound then Set.empty else Set.singleton n) (collectFree bound v)
            | HL.Lambda(ps, rest, b) ->
                let b' = List.fold (fun s n -> Set.add n s) bound (HL.Params.all ps @ Option.toList rest)
                collectFree b' b
            | HL.LetRec(defs, b) ->
                let allNames = defs |> List.fold (fun s (n, _, _, _) -> Set.add n s) bound
                let defFvs =
                    defs |> List.map (fun (_, ps, rest, d) ->
                        let b' = List.fold (fun s n -> Set.add n s) allNames (HL.Params.all ps @ Option.toList rest)
                        collectFree b' d)
                    |> Set.unionMany
                Set.union defFvs (collectFree allNames b)
            | HL.Try(b, catches, fb) ->
                let cs = catches |> List.map (fun (_, ns, h) -> collectFree (List.fold (fun s n -> Set.add n s) bound ns) h) |> Set.unionMany
                let fbs = fb |> Option.map (collectFree bound) |> Option.defaultValue Set.empty
                Set.unionMany [ collectFree bound b; cs; fbs ]
            | _ ->
                let acc = ResizeArray<HL.Expr>()
                HL.pushChildrenReverse (fun c -> acc.Add c) e
                acc |> Seq.map (collectFree bound) |> Set.unionMany
        let fvs = collectFree Set.empty bodyHl |> Set.toList
        let mName = freshMethodName "thunk"
        let recvId = valId "recv"
        let envId = valId "env"
        let fvMap = Map.ofList (fvs |> List.mapi (fun i id -> id, i))
        let rec substEnv expr =
            match expr with
            | HL.Var v when Map.containsKey v fvMap ->
                dinahBuiltin "dinah_env_get" [ HL.Var envId; rawLit (int64 fvMap.[v]) ]
            | other -> HL.mapImmediate substEnv other
        let wrappedBody = substEnv bodyHl
        lifted.Add { Name = mName; Params = [ recvId; envId ]; Body = wrappedBody; HasRest = false; MinArity = 0 }
        let mDef : TemplateMethod =
            { SelectorId = world.InternSelector "call"
              ArityFlags = encodeArity 0 false false
              LiftedName = mName
              EntryAddr = 0L }
        let tmpl = world.RegisterTemplate(fvs.Length, false, false, [| mDef |], None)
        let envHl = emitEnvVector (fvs |> List.map HL.Var)
        dinahBuiltin "dinah_make_object" [ emitStaticShapeSmi tmpl; envHl; rawLit ValNull ]

    and emitMessagesObject (ctx: LowerEnv) (handleExpr: Expr) : HL.Expr =
        let tmpl = world.RegisterTemplate(1, false, true, [||], None)
        let envHl = emitEnvVector [ emitExpr ctx handleExpr ]
        dinahBuiltin "dinah_make_object" [ emitStaticShapeSmi tmpl; envHl; rawLit ValNull ]

    and emitForIn (ctx: LowerEnv) (iterable: Expr) (visitLambda: Expr) : HL.Expr =
        let breakTok = freshTokenId ()
        let contTok = freshTokenId ()
        let iterId = valId "iter"
        let visFnId = valId "visfn"
        let aliveBoxId = valId "alive"
        let breakObjId = valId "brkobj"
        let contObjId = valId "cntobj"
        let wrapObjId = valId "viswrap"
        let resId = valId "fres"
        let exnId = valId "fexn"

        // Build visitor wrapper: checks aliveBox, invokes visitFn(item, breakObj, contObj), catches contTok.
        let wName = freshMethodName "forin_visitor"
        let wRecv = valId "wrecv"
        let wEnv = valId "wenv"
        let wItem = valId "witem"
        let wVisFn = valId "wvis"
        let wAlive = valId "walive"
        let wBreak = valId "wbrk"
        let wCont = valId "wcnt"
        let wExn = valId "wexn"
        let wCatchCont =
            HL.IfRawBool(
                HL.Op(Types.ICmp(Types.W64, Types.Ne), [ dinahBuiltin "dinah_is_exit_packet" [ HL.Var wExn ]; rawLit 0L ]),
                HL.IfRawBool(
                    HL.Op(Types.ICmp(Types.W64, Types.Eq), [ dinahBuiltin "dinah_exit_token_id" [ HL.Var wExn ]; rawLit contTok ]),
                    dinahBuiltin "dinah_exit_payload" [ HL.Var wExn ],
                    HL.Throw(0, [ HL.Var wExn ])),
                HL.Throw(0, [ HL.Var wExn ]))
        let wBody =
            HL.Let([ wAlive ], dinahBuiltin "dinah_env_get" [ HL.Var wEnv; rawLit 1L ],
                HL.IfRawBool(
                    dinahBuiltin Pack.isTruthyBuiltinName [ dinahBuiltin "dinah_unbox" [ HL.Var wAlive ] ],
                    HL.Let([ wVisFn ], dinahBuiltin "dinah_env_get" [ HL.Var wEnv; rawLit 0L ],
                        HL.Let([ wBreak ], dinahBuiltin "dinah_env_get" [ HL.Var wEnv; rawLit 2L ],
                            HL.Let([ wCont ], dinahBuiltin "dinah_env_get" [ HL.Var wEnv; rawLit 3L ],
                                HL.Try(
                                    emitPicSend (HL.Var wVisFn) "call" false [ HL.Var wItem; HL.Var wBreak; HL.Var wCont ],
                                    [ (0, [ wExn ], wCatchCont) ],
                                    None)))),
                    HL.Throw(0, [ emitStringLit "expired loop visitor" ])))
        lifted.Add { Name = wName; Params = [ wRecv; wEnv; wItem ]; Body = wBody; HasRest = false; MinArity = 1 }
        let wMethod : TemplateMethod =
            { SelectorId = world.InternSelector "call"
              ArityFlags = encodeArity 1 false false
              LiftedName = wName
              EntryAddr = 0L }
        let wTmpl = world.RegisterTemplate(4, false, false, [| wMethod |], None)

        let catchBreakOrUnwind =
            HL.Seq(
                dinahBuiltin "dinah_set_box" [ HL.Var aliveBoxId; rawLit ValFalse ],
                HL.IfRawBool(
                    HL.Op(Types.ICmp(Types.W64, Types.Ne), [ dinahBuiltin "dinah_is_exit_packet" [ HL.Var exnId ]; rawLit 0L ]),
                    HL.IfRawBool(
                        HL.Op(Types.ICmp(Types.W64, Types.Eq), [ dinahBuiltin "dinah_exit_token_id" [ HL.Var exnId ]; rawLit breakTok ]),
                        dinahBuiltin "dinah_exit_payload" [ HL.Var exnId ],
                        HL.Throw(0, [ HL.Var exnId ])),
                    HL.Throw(0, [ HL.Var exnId ])))

        HL.Let([ iterId ], emitExpr ctx iterable,
            HL.Let([ visFnId ], emitExpr ctx visitLambda,
                HL.Let([ aliveBoxId ], dinahBuiltin "dinah_alloc_box" [ rawLit ValTrue ],
                    HL.Let([ breakObjId ], emitExitCallable breakTok,
                        HL.Let([ contObjId ], emitExitCallable contTok,
                            HL.Let([ wrapObjId ],
                                dinahBuiltin "dinah_make_object" [
                                    emitStaticShapeSmi wTmpl
                                    emitEnvVector [ HL.Var visFnId; HL.Var aliveBoxId; HL.Var breakObjId; HL.Var contObjId ]
                                    rawLit ValNull ],
                                HL.Let([ resId ],
                                    HL.Try(
                                        emitPicSend (HL.Var iterId) "iterate" false [ HL.Var wrapObjId ],
                                        [ (0, [ exnId ], catchBreakOrUnwind) ],
                                        None),
                                    HL.Seq(
                                        dinahBuiltin "dinah_set_box" [ HL.Var aliveBoxId; rawLit ValFalse ],
                                        HL.Var resId))))))))

    and emitLiftedMethod (caps: string list) (escapes: Map<string, int64>) (receiver: string) ((args, restOpt): FunArgs) (body: Expr) : LiftedMethod =
        let mName = freshMethodName "m"
        let recvId = valId receiver
        let envId = valId "$env"
        let argPairs = args |> List.map (fun a -> a, valId a)
        let restPair = restOpt |> Option.map (fun r -> r, valId r)
        let envMap = caps |> List.mapi (fun i n -> n, i) |> Map.ofList
        let allParamPairs = (receiver, recvId) :: argPairs @ Option.toList restPair
        let paramBoxes =
            allParamPairs |> List.map (fun (n, rawId) ->
                if Set.contains n boxed then n, rawId, Some (valId (n + "_box"))
                else n, rawId, None)
        let localMap =
            paramBoxes |> List.map (fun (n, rawId, bOpt) -> n, defaultArg bOpt rawId) |> Map.ofList
        let mCtx : LowerEnv =
            { Locals = localMap
              EnvMap = envMap
              EnvParam = Some envId
              Escapes = escapes
              ForLoopVars = None
              Specials = Set.ofList [ "$dynamic"; "messages"; "types" ] }
        let rawBody = emitExpr mCtx body
        let finalBody =
            List.foldBack (fun (_, rawId, bOpt) acc ->
                match bOpt with
                | Some bId -> HL.Let([ bId ], dinahBuiltin "dinah_alloc_box" [ HL.Var rawId ], acc)
                | None -> acc) paramBoxes rawBody
        let paramIdents = recvId :: envId :: (List.map snd argPairs) @ (Option.toList (Option.map snd restPair))
        let m : LiftedMethod =
            { Name = mName
              Params = paramIdents
              Body = finalBody
              HasRest = restOpt.IsSome
              MinArity = args.Length }
        lifted.Add m
        m

    and emitShapedObject (ctx: LowerEnv) (receiver: string) (exts: Expr list) (proxyOpt: Expr option) (methods: Method list) (setters: Setter list) (fbOpt: Expr option) : HL.Expr =
        let memFvs =
            (methods @ setters)
            |> List.map (fun (_, (args, restOpt), b) ->
                Set.difference (freeVars b) (Set.ofList (receiver :: args @ Option.toList restOpt)))
            |> Set.unionMany
            |> fun s ->
                match fbOpt with
                | Some fb -> Set.union s (freeVars fb)
                | None -> s
            |> Set.filter (boundInScope ctx.EnvMap ctx.Locals)
            |> Set.toList

        let methodDefs = ResizeArray<TemplateMethod>()
        for (sel, (args, restOpt), body) in methods do
            let lm = emitLiftedMethod memFvs ctx.Escapes receiver (args, restOpt) body
            methodDefs.Add {
                SelectorId = world.InternSelector sel
                ArityFlags = encodeArity args.Length restOpt.IsSome false
                LiftedName = lm.Name
                EntryAddr = 0L }
        for (sel, (args, restOpt), body) in setters do
            let lm = emitLiftedMethod memFvs ctx.Escapes receiver (args, restOpt) body
            methodDefs.Add {
                SelectorId = world.InternSelector sel
                ArityFlags = encodeArity args.Length restOpt.IsSome true
                LiftedName = lm.Name
                EntryAddr = 0L }

        let fbPair =
            fbOpt |> Option.map (fun fb ->
                let lm = emitLiftedMethod memFvs ctx.Escapes "$ignored" ([], None) fb
                lm.Name, ref 0L)

        let tmpl = world.RegisterTemplate(memFvs.Length, proxyOpt.IsSome, false, methodDefs.ToArray(), fbPair)
        let capExprs = memFvs |> List.map (emitCell ctx)
        let envHl = emitEnvVector capExprs
        let proxyHl = match proxyOpt with Some p -> emitExpr ctx p | None -> rawLit ValNull

        if exts.IsEmpty then
            dinahBuiltin "dinah_make_object" [ emitStaticShapeSmi tmpl; envHl; proxyHl ]
        else
            let parentExprs = exts |> List.map (emitExpr ctx)
            let parentsId = valId "parents"
            let envId = valId "oenv"
            let proxyId = valId "oproxy"
            let shapeId = valId "dshape"
            let totalSlotsId = intId "dslots"
            let parentsVec = emitEnvVector parentExprs
            let internExpr =
                match aotOpt with
                | Some aot ->
                    dinahBuiltin Pack.internExtendShapeAotBuiltinName [
                        rawLit (int64 tmpl.TemplateId)
                        HL.Var parentsId
                        aot.LoadModCtx
                        aot.InternExtendCbAddr ]
                | None ->
                    dinahBuiltin Pack.internExtendShapeBuiltinName [
                        rawLit (int64 tmpl.TemplateId)
                        HL.Var parentsId
                        rawLit world.InternExtendShapeAddress ]
            HL.Let([ parentsId ], parentsVec,
                HL.Let([ envId ], envHl,
                    HL.Let([ proxyId ], proxyHl,
                        HL.Let([ shapeId ],
                            internExpr,
                            HL.Let([ totalSlotsId ],
                                dinahBuiltin Pack.picStatusBuiltinName [],
                                dinahBuiltin "dinah_extend_object" [ HL.Var shapeId; HL.Var envId; HL.Var proxyId; HL.Var parentsId; HL.Var totalSlotsId ])))))

    let emptyCtx : LowerEnv =
        { Locals = Map.empty
          EnvMap = Map.empty
          EnvParam = None
          Escapes = Map.empty
          ForLoopVars = None
          Specials = Set.ofList [ "$dynamic"; "messages"; "types" ] }

    let mainHl = emitExpr emptyCtx root
    { Main = mainHl
      Methods = lifted.ToArray()
      MethodNames = lifted |> Seq.map (fun m -> m.Name) |> Seq.toList
      LiteralCleanup = literalBuffers.ToArray()
      Requirements = reqs }

/// Public entry point: lower a parsed Dinah Core expression to `LoweredProgram`.
let lowerProgram (world: DinahWorld) (reqs: string list) (root: Expr) (emitSlowDispatch: HL.Expr -> int -> uint32 -> HL.Expr list -> HL.Expr) (emitSpreadDispatch: HL.Expr -> int -> bool -> HL.Expr -> HL.Expr) : LoweredProgram =
    lowerCoreProgram world reqs root emitSlowDispatch emitSpreadDispatch None

/// Public AOT entry point: lower a parsed Dinah Core expression using symbolic dynamic-RBO hooks.
let lowerProgramAot (world: DinahWorld) (reqs: string list) (root: Expr) (emitSlowDispatch: HL.Expr -> int -> uint32 -> HL.Expr list -> HL.Expr) (emitSpreadDispatch: HL.Expr -> int -> bool -> HL.Expr -> HL.Expr) (aot: AotEmitHooks) : LoweredProgram =
    lowerCoreProgram world reqs root emitSlowDispatch emitSpreadDispatch (Some aot)
