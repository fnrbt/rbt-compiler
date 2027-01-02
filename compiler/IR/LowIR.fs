/// Low-level IR for code generation
/// Inspired by STG/Cmm - nested structure with virtual registers
module Js.IR.LowIR

open Js.IR.Types
open Js.IR.Ident
open Js.IR.SemanticDomains

/// Virtual register: its number and the kind of value it holds, as its creator states it
/// (Types.ValueKind, Types.KindSource). The kind is part of the register: every constructor
/// takes one, and a pass that renumbers or copies a register carries it.
///
/// Equality, hashing and ordering are by number alone: a register is identified by its number,
/// and within a function every occurrence of a number carries the same kind (verifyKinds checks
/// it), so a register looked up with a kind differing from its definition's is a bug the
/// verifier reports rather than a silently distinct key.
[<Struct; CustomEquality; CustomComparison>]
type VReg =
    val Id: int
    val Kind: ValueKind
    val Source: KindSource
    new(id, kind, source) = { Id = id; Kind = kind; Source = source }
    override this.Equals(other: obj) =
        match other with
        | :? VReg as v -> v.Id = this.Id
        | _ -> false
    override this.GetHashCode() = this.Id
    override this.ToString() = "v" + string this.Id
    interface System.IEquatable<VReg> with
        member this.Equals(v: VReg) = v.Id = this.Id
    interface System.IComparable<VReg> with
        member this.CompareTo(v: VReg) = compare this.Id v.Id
    interface System.IComparable with
        member this.CompareTo(other: obj) =
            match other with
            | :? VReg as v -> compare this.Id v.Id
            | _ -> invalidArg "other" "not a VReg"

[<CompilationRepresentation(CompilationRepresentationFlags.ModuleSuffix)>]
module VReg =
    /// A register whose kind its creator knows.
    let stated (id: int) (kind: ValueKind) = VReg(id, kind, KindSource.Stated)
    /// A join parameter whose kind is resolved where its label is built (resolvePendingKinds).
    let pending (id: int) = VReg(id, ValueKind.Value, KindSource.Pending)
    /// A register numbered `id` holding what `like` holds (a renumbered or copied register).
    let like (id: int) (like: VReg) = VReg(id, like.Kind, like.Source)
    let isPending (v: VReg) = v.Source = KindSource.Pending

/// Atom - source operands
type Atom =
    | Lit of int64
    | Vreg of VReg

/// Primitive operation in Low IR
/// Uses shared types from Types.fs
type Primop =
    | LowOp of Op               // Sized arithmetic/logic (IAdd W64, etc.)
    | LowIntrinsic of Intrinsic // CPU-level intrinsics (MemRead64, etc.)
    | LowBuiltin of Builtin     // Runtime calls ("ArrayGet", "NewRecord", etc.)
    | LowSemanticBuiltin of HighLang.SemanticBuiltinRef
    | LowJsOp of JsOp           // JS semantics operations

let primopSemanticDomain = function
    | LowOp _
    | LowIntrinsic _ -> MachineSemantics
    | LowJsOp _ -> JavaScriptSemantics
    | LowBuiltin _ -> UnknownSemantics
    | LowSemanticBuiltin builtin -> builtin.Domain

let primopBuiltinName = function
    | LowBuiltin name -> Some name
    | LowSemanticBuiltin builtin -> Some builtin.Name
    | _ -> None

let semanticLowBuiltin domain name =
    LowSemanticBuiltin(HighLang.semanticBuiltinRef domain name)

let fsharpLowBuiltin name =
    semanticLowBuiltin FSharpSemantics name

let javaScriptLowBuiltin name =
    semanticLowBuiltin JavaScriptSemantics name

let runtimeLowBuiltin name =
    semanticLowBuiltin RuntimeSemantics name

let lowBuiltinLike _ name =
    fsharpLowBuiltin name

let normalizeSemanticPrimop = function
    | LowSemanticBuiltin builtin -> LowBuiltin builtin.Name
    | prim -> prim

let private primopSemanticDomainMismatches path prim =
    SemanticDomains.semanticDomainMismatchErrors
        HighLang.builtinSemanticDomain
        path
        None
        (fun _ -> None)
        (function LowSemanticBuiltin builtin -> Some builtin | _ -> None)
        prim

/// Bytes guaranteed to fit in a freshly collected nursery. Larger inline allocations must
/// recheck the actual end or use AllocBytes, which can place the object in old space.
let nurseryPostCollectionFitBytes = 4096

/// A constant-layout object initialized entirely from atoms in the nursery. The allocation
/// check can collect *before* construction; no field store can call, publish the object, or
/// reach a safepoint. This nursery proof ends at the result, not at its last use.
type HeapRecord = {
    Ctor: string
    Kind: BuiltinMetadata.HeapRecordKind
    /// Which slots the collector traces; None: all of them. A ":gc=<hex>" suffix of the name states it.
    RootMask: int64 option
}

/// The root mask a constructor name states with a ":gc=<hex>" suffix, if it states one.
let rootMaskOfConstructorName (ctor: string) =
    let marker = ":gc="
    let idx = ctor.LastIndexOf(marker, System.StringComparison.Ordinal)
    if idx < 0 then
        None
    else
        match System.UInt32.TryParse(
                ctor.Substring(idx + marker.Length),
                System.Globalization.NumberStyles.HexNumber,
                System.Globalization.CultureInfo.InvariantCulture) with
        | true, mask -> Some(int64 mask)
        | false, _ -> None

let isHeapRecordConstructorName (name: string) =
    (BuiltinMetadata.tryHeapRecordConstructor name).IsSome

/// The record allocated by a constructor name the installed packs recognize.
let heapRecord (ctor: string) : HeapRecord =
    match BuiltinMetadata.tryHeapRecordConstructor ctor with
    | Some record -> { Ctor = ctor; Kind = record.Kind; RootMask = rootMaskOfConstructorName ctor }
    | None -> failwithf "'%s' is not a heap record constructor" ctor

/// Low-level expression (nested, like STG)
type Expr =
    // Let vreg = atom in body
    | LetAtom of VReg * Atom * Expr

    // Let vreg = primop(args...) in body
    | LetPrim of VReg * Primop * Atom list * Expr

    // Nested control flow
    | CaseTaggedBool of Atom * Expr * Expr
    | CaseRawBool of Atom * Expr * Expr
    /// Multi-way integer/tag switch: lowered to balanced binary decision tree (sparse)
    /// or PIC-safe O(1) indirect jump table (dense >= 4 cases).
    | Switch of width:Width * scrutinee:Atom * cases:(int64 * Expr) list * defaultBranch:Expr
    | Return of Atom

    // Loop label and jump (for while loops)
    | Label of name:string * body:Expr   // Define a label
    | Goto of name:string                // Jump to a label (loop back)
    | GotoArgs of name:string * args:Atom list // Jump to a parameterized join label
    // Multi-block label (for join points with multiple callers)
    // First block is entry, rest are jump targets
    // VReg list = parameter VRegs to pre-allocate (empty for entry block)
    | MultiLabel of blocks:(string * VReg list * Expr) list

    // Loop with parameters (while loop)
    // Loop(loopVars, initValues, condition, body, after)
    // loopVars are reassigned on each iteration
    | Loop of loopVars:VReg list * initValues:Atom list * condition:Atom * body:Expr * after:Expr

    // Function call: Let vreg = call func(args) in body
    // Simple internal call - no this/argCount
    | Call of VReg * func:string * args:Atom list * body:Expr

    /// Direct sibling / mutual tail call: restores caller's callee-saved regs & frame
    /// and jumps directly to `func` in O(1) stack space.
    | TailCall of func:string * args:Atom list

    /// Indirect sibling tail jump to a 0-arg native continuation entry at `target` (for LTransfer).
    /// Internal functions pop frame + restore callee-saved regs + jumpReg target (O(1) stack).
    /// Main entry invokes callReg target then runs the entry epilogue.
    | TailJump of target:Atom

    // Indirect call through function pointer: Let vreg = call_indirect addr(args) in body
    | CallIndirect of VReg * addr:Atom * args:Atom list * body:Expr

    // Direct call to absolute address: Let vreg = call_direct addr(args) in body
    | CallDirect of VReg * addr:int64 * args:Atom list * body:Expr

    // JavaScript function call with this and argCount
    // Stack layout: [args...] [argCount] [this] [retAddr]
    | JsCall of VReg * func:string * thisArg:Atom * args:Atom list * body:Expr

    // JavaScript indirect call (for closures)
    | JsCallIndirect of VReg * addr:Atom * thisArg:Atom * args:Atom list * body:Expr

    // Allocation pointer (pinned to R12)
    | LetAllocPtr of VReg * body:Expr               // vreg aliases R12
    | SetAllocPtr of Atom * body:Expr               // write to R12

    /// Non-escaping stack-frame allocation: binds `vreg` (ValueKind.RawAddr) to a
    /// contiguous 8-byte-aligned `bytes`-byte region in the current function frame.
    /// Zero GC heap allocation; valid in both GC and --no-heap / [<NoAlloc>] modes.
    | LetStackAlloc of VReg * bytes:int * body:Expr

    // Memory operations (first-class nodes)
    | LetLoad of VReg * Width * ptr:Atom * body:Expr        // vreg = load[width] ptr
    | Store of Width * ptr:Atom * value:Atom * body:Expr    // store[width] ptr value (effect, no binding)
    | LetPtrAdd of VReg * ptr:Atom * offset:Atom * body:Expr // vreg = ptr + offset
    | LetHeapLoad of VReg * Width * ptr:Atom * offset:int64 * body:Expr // vreg = load[width] [R14 + ptr + offset]
    | HeapStore of Width * ptr:Atom * offset:int64 * value:Atom * body:Expr // store[width] [R14 + ptr + offset] = value

    // Inline cache property get
    // Generates: load shape, cmp with cached shape, branch hit/miss, load from slot
    // propHash is needed for slow path lookup
    | LetICGet of VReg * obj:Atom * propHash:int64 * icDataAddr:int64 * body:Expr

    // Inline cache property set
    // Generates: 4-entry poly + WriteTransition + own-dynmap fast path, slow path calls baseline_named_set[_strict] + ic_populate_own_data
    | LetICSet of VReg * obj:Atom * keyStr:Atom * value:Atom * propHash:int64 * icDataAddr:int64 * isStrict:bool * body:Expr

    // Get function address by name (for closures)
    // Uses LEA with RIP-relative addressing to get label address
    | LetFuncAddr of VReg * funcName:string * body:Expr

    // The caller-pushed argument area of a function called with an argument count (JS functions,
    // QuoteLang variadic runtime functions): the count, and the address of the first argument.
    | LetArgCount of VReg * body:Expr
    | LetArgsBase of VReg * body:Expr

    // Exception handling (two-continuation CPS)
    // Throw jumps to exception continuation label with value
    | Throw of contLabel:string * value:Atom

    // Stack-based exception frames (for cross-function throws)
    // PushCatchFrame: allocate frame, link to chain, run body
    | PushCatchFrame of ctxAddr:Atom * handlerLabel:string * body:Expr * afterBody:Expr
    // Flat catch frame push/pop (handler is a separate MultiLabel block)
    // PushCatch: push catch frame pointing at handlerGotoLabel (via stub), continue with body
    | PushCatch of handlerGotoLabel:string * body:Expr
    // PopCatch: pop catch frame, continue with body
    | PopCatch of body:Expr
    // ThrowWithUnwind: unwind to handler in chain
    | ThrowWithUnwind of ctxAddr:Atom * value:Atom

    // JS structural operations (first-class IR nodes)
    | LetJsNewArray of VReg * elems:Atom list * body:Expr
    | LetHeapRecord of VReg * record:HeapRecord * elems:Atom list * body:Expr

/// Function definition
type FunDef = {
    Name: string
    /// The parameter registers, numbered 0, 1, ... (including __this if ThisParam=true, and env if EnvParam=true)
    Params: VReg list
    ThisParam: bool  // If true, param 0 = this from JsCall [RBP+16]; params 1+ from [RBP+32+]
    EnvParam: bool   // If true, param 1 = closure env from [RBP+32]; user params from [RBP+40+]
    DirectCallAbi: bool  // If true under JsCallConvention, params are loaded from direct-call stack slots.
    Body: Expr
}

/// Program with function definitions
type Program = {
    Functions: FunDef list
    Main: Expr
}

/// The register a node binds, if it binds one.
let exprBinder (e: Expr) : VReg voption =
    match e with
    | LetAtom(v, _, _) | LetPrim(v, _, _, _) | LetLoad(v, _, _, _) | LetHeapLoad(v, _, _, _, _)
    | LetPtrAdd(v, _, _, _) | LetAllocPtr(v, _) | LetStackAlloc(v, _, _) | LetFuncAddr(v, _, _) | LetArgsBase(v, _)
    | LetArgCount(v, _) | LetICGet(v, _, _, _, _) | LetICSet(v, _, _, _, _, _, _, _) | LetJsNewArray(v, _, _) | LetHeapRecord(v, _, _, _)
    | Call(v, _, _, _) | CallIndirect(v, _, _, _) | CallDirect(v, _, _, _) | JsCall(v, _, _, _, _)
    | JsCallIndirect(v, _, _, _, _) -> ValueSome v
    | _ -> ValueNone

/// Apply `f` to exprStep's continuations, in the same order, without building the list.
let inline iterExprSteps ([<InlineIfLambda>] f: Expr -> unit) (e: Expr) =
    match e with
    | LetAtom(_, _, b) | LetPrim(_, _, _, b) | LetLoad(_, _, _, b) | LetHeapLoad(_, _, _, _, b)
    | LetPtrAdd(_, _, _, b) | LetAllocPtr(_, b) | LetStackAlloc(_, _, b) | LetFuncAddr(_, _, b) | LetArgsBase(_, b)
    | LetArgCount(_, b) | LetICGet(_, _, _, _, b) | LetICSet(_, _, _, _, _, _, _, b) | LetJsNewArray(_, _, b) | LetHeapRecord(_, _, _, b)
    | Call(_, _, _, b) | CallIndirect(_, _, _, b) | CallDirect(_, _, _, b) | JsCall(_, _, _, _, b)
    | JsCallIndirect(_, _, _, _, b)
    | Store(_, _, _, b) | HeapStore(_, _, _, _, b) | SetAllocPtr(_, b) | PushCatch(_, b) | PopCatch b
    | Label(_, b) -> f b
    | CaseTaggedBool(_, a, b) | CaseRawBool(_, a, b) | PushCatchFrame(_, _, a, b) | Loop(_, _, _, a, b) ->
        f a
        f b
    | Switch(_, _, cases, def) ->
        let mutable rest = cases
        while not rest.IsEmpty do
            let (_, b) = rest.Head
            f b
            rest <- rest.Tail
        f def
    | MultiLabel blocks ->
        let mutable rest = blocks
        while not rest.IsEmpty do
            let (_, _, b) = rest.Head
            f b
            rest <- rest.Tail
    | Return _ | TailCall _ | TailJump _ | Goto _ | GotoArgs _ | Throw _ | ThrowWithUnwind _ -> ()

/// The register a node binds (if it binds one) and the expressions control goes on with.
let exprStep (e: Expr) : VReg voption * Expr list =
    let mutable steps = []
    iterExprSteps (fun b -> steps <- b :: steps) e
    exprBinder e, List.rev steps

/// The only continuation of a node that has exactly one (exprStep's `[body]`), without allocating.
let exprSingleStep (e: Expr) : Expr voption =
    match e with
    | CaseTaggedBool _ | CaseRawBool _ | Switch _ | PushCatchFrame _ | Loop _ | MultiLabel _
    | Return _ | TailCall _ | TailJump _ | Goto _ | GotoArgs _ | Throw _ | ThrowWithUnwind _ ->
        match e with
        | MultiLabel [ (_, _, b) ] -> ValueSome b
        | _ -> ValueNone
    | _ ->
        let mutable step = ValueNone
        iterExprSteps (fun b -> step <- ValueSome b) e
        step

let inline private mapNodeWith reg regs atom atoms child (e: Expr) =
    match e with
    | LetAtom(v, a, b) -> LetAtom(reg v, atom a, child b)
    | LetPrim(v, p, args, b) -> LetPrim(reg v, p, atoms args, child b)
    | CaseTaggedBool(c, t, f) -> CaseTaggedBool(atom c, child t, child f)
    | CaseRawBool(c, t, f) -> CaseRawBool(atom c, child t, child f)
    | Switch(w, s, cases, def) -> Switch(w, atom s, cases |> List.map (fun (k, b) -> k, child b), child def)
    | Return a -> Return(atom a)
    | Label(name, b) -> Label(name, child b)
    | Goto _ -> e
    | GotoArgs(name, args) -> GotoArgs(name, atoms args)
    | MultiLabel blocks -> MultiLabel(blocks |> List.map (fun (name, pars, b) -> name, regs pars, child b))
    | Loop(vars, inits, cond, b, after) -> Loop(regs vars, atoms inits, atom cond, child b, child after)
    | Call(v, f, args, b) -> Call(reg v, f, atoms args, child b)
    | TailCall(f, args) -> TailCall(f, atoms args)
    | TailJump target -> TailJump(atom target)
    | CallIndirect(v, addr, args, b) -> CallIndirect(reg v, atom addr, atoms args, child b)
    | CallDirect(v, addr, args, b) -> CallDirect(reg v, addr, atoms args, child b)
    | JsCall(v, f, t, args, b) -> JsCall(reg v, f, atom t, atoms args, child b)
    | JsCallIndirect(v, addr, t, args, b) -> JsCallIndirect(reg v, atom addr, atom t, atoms args, child b)
    | LetAllocPtr(v, b) -> LetAllocPtr(reg v, child b)
    | SetAllocPtr(a, b) -> SetAllocPtr(atom a, child b)
    | LetStackAlloc(v, bytes, b) -> LetStackAlloc(reg v, bytes, child b)
    | LetLoad(v, w, ptr, b) -> LetLoad(reg v, w, atom ptr, child b)
    | Store(w, ptr, value, b) -> Store(w, atom ptr, atom value, child b)
    | LetPtrAdd(v, ptr, off, b) -> LetPtrAdd(reg v, atom ptr, atom off, child b)
    | LetHeapLoad(v, w, ptr, off, b) -> LetHeapLoad(reg v, w, atom ptr, off, child b)
    | HeapStore(w, ptr, off, value, b) -> HeapStore(w, atom ptr, off, atom value, child b)
    | LetICGet(v, obj, hash, ic, b) -> LetICGet(reg v, atom obj, hash, ic, child b)
    | LetICSet(v, obj, keyStr, value, hash, ic, isStrict, b) -> LetICSet(reg v, atom obj, atom keyStr, atom value, hash, ic, isStrict, child b)
    | LetFuncAddr(v, f, b) -> LetFuncAddr(reg v, f, child b)
    | LetArgCount(v, b) -> LetArgCount(reg v, child b)
    | LetArgsBase(v, b) -> LetArgsBase(reg v, child b)
    | Throw(label, value) -> Throw(label, atom value)
    | PushCatchFrame(ctx, handler, b, after) -> PushCatchFrame(atom ctx, handler, child b, child after)
    | PushCatch(handler, b) -> PushCatch(handler, child b)
    | PopCatch b -> PopCatch(child b)
    | ThrowWithUnwind(ctx, value) -> ThrowWithUnwind(atom ctx, atom value)
    | LetJsNewArray(v, elems, b) -> LetJsNewArray(reg v, atoms elems, child b)
    | LetHeapRecord(v, r, elems, b) -> LetHeapRecord(reg v, r, atoms elems, child b)

/// Apply reg to every binder and operand, and child to each continuation.
let mapNode (reg: VReg -> VReg) (child: Expr -> Expr) (e: Expr) : Expr =
    let atom = function Lit _ as a -> a | Vreg v -> Vreg(reg v)
    mapNodeWith reg (List.map reg) atom (List.map atom) child e

/// Rebuild only the continuations: retain operand lists and label parameters.
let mapChildren (child: Expr -> Expr) (e: Expr) : Expr =
    mapNodeWith id id id id child e

/// Every register a node names, binders and operands (not those of the expressions it continues with).
let nodeRegisters (e: Expr) (visit: VReg -> unit) =
    let atom = function Lit _ -> () | Vreg v -> visit v
    let atoms = List.iter atom
    match e with
    | LetAtom(v, a, _) -> visit v; atom a
    | LetPrim(v, _, args, _) | Call(v, _, args, _) | CallDirect(v, _, args, _)
    | LetJsNewArray(v, args, _) | LetHeapRecord(v, _, args, _) -> visit v; atoms args
    | CaseTaggedBool(c, _, _) | CaseRawBool(c, _, _) | Switch(_, c, _, _) | Return c | TailJump c | SetAllocPtr(c, _) | Throw(_, c) -> atom c
    | Label _ | Goto _ | PushCatch _ | PopCatch _ -> ()
    | GotoArgs(_, args) | TailCall(_, args) -> atoms args
    | MultiLabel blocks -> for (_, pars, _) in blocks do List.iter visit pars
    | Loop(vars, inits, cond, _, _) -> List.iter visit vars; atoms inits; atom cond
    | CallIndirect(v, addr, args, _) -> visit v; atom addr; atoms args
    | JsCall(v, _, t, args, _) -> visit v; atom t; atoms args
    | JsCallIndirect(v, addr, t, args, _) -> visit v; atom addr; atom t; atoms args
    | LetAllocPtr(v, _) | LetStackAlloc(v, _, _) | LetFuncAddr(v, _, _) | LetArgCount(v, _) | LetArgsBase(v, _) -> visit v
    | LetLoad(v, _, ptr, _) | LetHeapLoad(v, _, ptr, _, _) | LetICGet(v, ptr, _, _, _) -> visit v; atom ptr
    | LetICSet(v, obj, keyStr, value, _, _, _, _) -> visit v; atom obj; atom keyStr; atom value
    | Store(_, ptr, value, _) | HeapStore(_, ptr, _, value, _) -> atom ptr; atom value
    | LetPtrAdd(v, ptr, off, _) -> visit v; atom ptr; atom off
    | PushCatchFrame(ctx, _, _, _) -> atom ctx
    | ThrowWithUnwind(ctx, value) -> atom ctx; atom value

/// Every register named anywhere in `expr`, in no particular order.
/// Diagnostics only (set by the kind checker of LowCodeGen): the source identifier each register
/// of a function was bound to, so the checker can name what it reports. Nothing reads it to compile.
let mutable recordRegisterNames = false
let private diagnosticRegisterNames =
    System.Collections.Concurrent.ConcurrentDictionary<string, Map<int, string>>()
let recordDiagnosticRegisterNames (func: string) (names: (int * string) list) =
    diagnosticRegisterNames.[func] <- Map.ofList names
let diagnosticRegisterName (func: string) (id: int) : string =
    match diagnosticRegisterNames.TryGetValue func with
    | true, m -> (match Map.tryFind id m with Some n -> n | None -> "?")
    | _ -> "?"

let iterRegisters (visit: VReg -> unit) (expr: Expr) =
    let work = System.Collections.Generic.Stack<Expr>()
    work.Push expr
    while work.Count > 0 do
        let e = work.Pop()
        nodeRegisters e visit
        iterExprSteps (fun c -> work.Push c) e

let exprMaxVReg expr =
    let mutable m = -1
    iterRegisters (fun v -> if v.Id > m then m <- v.Id) expr
    m

type private JumpMove = {
    Destination: VReg
    Source: Atom
    mutable IsRead: bool
    mutable Emitted: bool
    // A location still holding Destination's value from before the edge.
    mutable OldLocation: VReg
}

let private lowerJumpArgs (functionParams: VReg list) (expr: Expr) : Expr =
    let mutable nextVReg = -1
    /// A temporary holding what `src` holds.
    let freshLike (src: VReg) =
        if nextVReg < 0 then
            nextVReg <- 1 + List.fold (fun m (p: VReg) -> max m p.Id) (exprMaxVReg expr) functionParams
        let v = VReg.like nextVReg src
        nextVReg <- nextVReg + 1
        v

    // After scheduling parallel moves, the first destination may be updated
    // directly: no later move still needs its old value. Do not remove a
    // temporary also consumed by another edge, a later move or the target.
    let singleUse =
        lazy
            let counts = System.Collections.Generic.Dictionary<VReg, int>()
            iterRegisters (fun v ->
                match counts.TryGetValue v with
                | true, n -> counts.[v] <- n + 1
                | _ -> counts.Add(v, 1)) expr
            counts
    let fuseInduction node =
        match node with
        | LetPrim(tmp, (LowOp(IAdd (W32 | W64) | ISub (W32 | W64)) as op), ([Vreg index; Lit _] as args), tail)
            when index.Kind = ValueKind.Int && tmp.Kind = ValueKind.Int && index <> tmp ->
            match tail with
            | LetAtom(dst, Vreg src, rest)
                when dst = index && src = tmp && singleUse.Value.[tmp] = 2 ->
                LetPrim(index, op, args, rest)
            // The poll has no operands and only observes roots. Keep the
            // arithmetic and poll in order, updating the integer home in place.
            | LetPrim(p, (LowBuiltin "__rbt_preempt_poll" as poll), [], LetAtom(dst, Vreg src, rest))
                when dst = index && src = tmp && p <> index && singleUse.Value.[tmp] = 2 ->
                LetPrim(index, op, args, LetPrim(p, poll, [], rest))
            | _ -> node
        | _ -> node

    let buildJump (labelParams: Map<string, VReg list>) label (args: Atom list) =
        match Map.tryFind label labelParams with
        | Some pars when pars.Length <> args.Length ->
            failwithf "GotoArgs target '%s' arity mismatch: %d args, %d params" label args.Length pars.Length
        | None when not (List.isEmpty args) ->
            failwithf "GotoArgs target '%s' has no parameterized label in scope" label
        | _ when List.isEmpty args ->
            Goto label
        | Some pars ->
            let rec buildMoves dests sources =
                match dests, sources with
                | dst :: ds, Vreg src :: ss when dst = src -> buildMoves ds ss
                | [], [] -> Goto label
                | [dst], [src] -> LetAtom(dst, src, Goto label)
                | _ ->
                    let pending = System.Collections.Generic.Dictionary<VReg, JumpMove>()
                    List.iter2 (fun dst src ->
                        match src with
                        | Vreg v when dst = v -> ()
                        | _ ->
                            pending.Add(dst, { Destination = dst; Source = src; IsRead = false
                                               Emitted = false; OldLocation = dst })) dests sources
                    for move in pending.Values do
                        match move.Source with
                        | Vreg v ->
                            match pending.TryGetValue v with
                            | true, source -> source.IsRead <- true
                            | _ -> ()
                        | _ -> ()

                    let copies = ResizeArray<struct (VReg * Atom)>(pending.Count)
                    // Overwrite a free destination and follow its source. The destination
                    // now preserves that source for every other reader, including a cycle.
                    let emitChain first =
                        let mutable move = first
                        let mutable source = Unchecked.defaultof<JumpMove>
                        let mutable more = true
                        while more && not move.Emitted do
                            move.Emitted <- true
                            match move.Source with
                            | Vreg v when pending.TryGetValue(v, &source) ->
                                let atom = if source.OldLocation = v then move.Source else Vreg source.OldLocation
                                copies.Add(struct (move.Destination, atom))
                                source.OldLocation <- move.Destination
                                move <- source
                            | atom ->
                                copies.Add(struct (move.Destination, atom))
                                more <- false
                    for move in pending.Values do
                        if not move.IsRead then emitChain move
                    // What remains consists solely of disjoint cycles without an outside
                    // reader. Break each with exactly one save of its original value.
                    for move in pending.Values do
                        if not move.Emitted then
                            let tmp = freshLike move.Destination
                            copies.Add(struct (tmp, Vreg move.Destination))
                            move.OldLocation <- tmp
                            emitChain move
                    let mutable result = Goto label
                    for i = copies.Count - 1 downto 0 do
                        let struct (dst, src) = copies.[i]
                        result <- LetAtom(dst, src, result)
                    result
            buildMoves pars args
        | None ->
            failwithf "GotoArgs target '%s' has no parameterized label in scope" label

    // Keep the lexical label map with the visit. Reusing a global map is
    // incorrect for nested groups that use the same label name.
    let work = System.Collections.Generic.Stack<struct (Expr * Map<string, VReg list> * int * int)>()
    let results = ResizeArray<Expr>()
    let mutable lowered = 0
    let visit scope e = work.Push(struct (e, scope, -1, 0))
    visit Map.empty expr
    while work.Count <> 0 do
        let struct (e, scope, start, before) = work.Pop()
        if start >= 0 then
            let mutable cursor = start
            let next _ =
                let child = results.[cursor]
                cursor <- cursor + 1
                child
            let rebuilt = if before = lowered then e else fuseInduction (mapChildren next e)
            results.RemoveRange(start, results.Count - start)
            results.Add rebuilt
        else
            match e with
            | GotoArgs(label, args) ->
                lowered <- lowered + 1
                results.Add(buildJump scope label args)
            | _ ->
                match e with
                | Return _ | TailCall _ | TailJump _ | Goto _ | GotoArgs _ | Throw _ | ThrowWithUnwind _ | MultiLabel [] -> results.Add e
                | _ ->
                    let nested =
                        match e with
                        | MultiLabel blocks -> List.fold (fun m (name, pars, _) -> Map.add name pars m) scope blocks
                        | _ -> scope
                    work.Push(struct (e, Map.empty, results.Count, lowered))
                    // Visit source order for deterministic temporary numbering.
                    match e with
                    | CaseTaggedBool(_, first, second) | CaseRawBool(_, first, second)
                    | PushCatchFrame(_, _, first, second) | Loop(_, _, _, first, second) ->
                        visit nested second
                        visit nested first
                    | Switch(_, _, cases, def) ->
                        visit nested def
                        for (_, child) in List.rev cases do visit nested child
                    | MultiLabel blocks ->
                        for (_, _, child) in List.rev blocks do visit nested child
                    | _ ->
                        match exprSingleStep e with
                        | ValueSome body -> visit nested body
                        | ValueNone -> ()
    results.[0]

let lowerGotoArgsToAssignments expr = lowerJumpArgs [] expr

let lowerProgramGotoArgsToAssignments (program: Program) : Program =
    let lowerFunction f =
        try
            { f with Body = lowerJumpArgs f.Params f.Body }
        with ex ->
            failwithf "while lowering GotoArgs in function '%s': %s" f.Name ex.Message
    let main =
        try
            lowerGotoArgsToAssignments program.Main
        with ex ->
            failwithf "while lowering GotoArgs in <main>: %s" ex.Message
    { Functions = program.Functions |> List.map lowerFunction
      Main = main }

// Body edges dominate LowIR paths. Keep consecutive edges as a count rather than
// copying the entire path (or allocating a breadcrumb) at every binding.
type private SemanticDomainPath =
    | DomainRoot
    | DomainBodies of SemanticDomainPath * int
    | DomainBranch of SemanticDomainPath * string

type private SemanticDomainWork =
    | DomainVisit of Expr * SemanticDomainPath
    | DomainBlocks of (string * VReg list * Expr) list * SemanticDomainPath

let private formatSemanticDomainPath (path: SemanticDomainPath) (bodyCount: int) (v: VReg) =
    let parts = ResizeArray<SemanticDomainPath>()
    let mutable cursor = path
    let mutable collecting = true
    while collecting do
        match cursor with
        | DomainRoot -> collecting <- false
        | DomainBodies(parent, _)
        | DomainBranch(parent, _) ->
            parts.Add(cursor)
            cursor <- parent

    let result = System.Text.StringBuilder("root")
    for i = parts.Count - 1 downto 0 do
        match parts.[i] with
        | DomainBodies(_, count) ->
            for _ = 1 to count do
                result.Append(".body") |> ignore
        | DomainBranch(_, name) ->
            result.Append('.').Append(name) |> ignore
        | DomainRoot -> ()
    for _ = 1 to bodyCount do
        result.Append(".body") |> ignore
    result.Append(".LetPrim(v").Append(v).Append(')') |> ignore
    result.ToString()

let validateSemanticBuiltinDomains (expr: Expr) : string list =
    let errors = ResizeArray<string>()
    let work = ResizeArray<SemanticDomainWork>()
    let mutable current = expr
    let mutable path = DomainRoot
    let mutable bodyCount = 0
    let mutable visiting = true
    let resume () =
        let mutable resumed = false
        while work.Count > 0 && not resumed do
            let i = work.Count - 1
            let item = work.[i]
            work.RemoveAt(i)
            match item with
            | DomainVisit(body, branchPath) ->
                current <- body
                path <- branchPath
                bodyCount <- 0
                resumed <- true
            | DomainBlocks((name, _, body) :: remaining, branchPath) ->
                if not (List.isEmpty remaining) then
                    work.Add(DomainBlocks(remaining, branchPath))
                current <- body
                path <- DomainBranch(branchPath, name)
                bodyCount <- 0
                resumed <- true
            | DomainBlocks([], _) -> ()
        if not resumed then visiting <- false
    while visiting do
        match current with
        | LetPrim(v, prim, _, body) ->
            // With no legacy label, only a classified semantic builtin can fail.
            // Do not build a path (or call the formatting helper) for valid nodes.
            match prim with
            | LowSemanticBuiltin builtin ->
                let classified = HighLang.builtinSemanticDomain builtin.Name
                if classified <> UnknownSemantics && classified <> builtin.Domain then
                    let mismatchPath = formatSemanticDomainPath path bodyCount v
                    for error in primopSemanticDomainMismatches mismatchPath prim do
                        errors.Add(error)
            | _ -> ()
            current <- body
            bodyCount <- bodyCount + 1
        | LetAtom(_, _, body)
        | LetLoad(_, _, _, body)
        | Store(_, _, _, body)
        | LetPtrAdd(_, _, _, body)
        | LetHeapLoad(_, _, _, _, body)
        | HeapStore(_, _, _, _, body)
        | LetAllocPtr(_, body)
        | SetAllocPtr(_, body)
        | LetStackAlloc(_, _, body)
        | LetFuncAddr(_, _, body)
        | LetArgCount(_, body)
        | LetArgsBase(_, body)
        | LetICGet(_, _, _, _, body)
        | LetICSet(_, _, _, _, _, _, _, body)
        | Call(_, _, _, body)
        | CallIndirect(_, _, _, body)
        | CallDirect(_, _, _, body)
        | Label(_, body)
        | PushCatch(_, body)
        | PopCatch body
        | LetHeapRecord(_, _, _, body) ->
            current <- body
            bodyCount <- bodyCount + 1
        | CaseTaggedBool(_, thn, els)
        | CaseRawBool(_, thn, els) ->
            let parent = if bodyCount = 0 then path else DomainBodies(path, bodyCount)
            work.Add(DomainVisit(els, DomainBranch(parent, "else")))
            current <- thn
            path <- DomainBranch(parent, "then")
            bodyCount <- 0
        | MultiLabel blocks ->
            match blocks with
            | (name, _, body) :: remaining ->
                let parent = if bodyCount = 0 then path else DomainBodies(path, bodyCount)
                if not (List.isEmpty remaining) then
                    work.Add(DomainBlocks(remaining, parent))
                current <- body
                path <- DomainBranch(parent, name)
                bodyCount <- 0
            | [] -> resume ()
        | Loop(_, _, _, body, after) ->
            let parent = if bodyCount = 0 then path else DomainBodies(path, bodyCount)
            work.Add(DomainVisit(after, DomainBranch(parent, "after")))
            current <- body
            path <- DomainBranch(parent, "loop-body")
            bodyCount <- 0
        | PushCatchFrame(_, _, body, afterBody) ->
            let parent = if bodyCount = 0 then path else DomainBodies(path, bodyCount)
            work.Add(DomainVisit(afterBody, DomainBranch(parent, "after-catch")))
            current <- body
            path <- DomainBranch(parent, "catch-body")
            bodyCount <- 0
        | Switch(_, _, cases, def) ->
            let parent = if bodyCount = 0 then path else DomainBodies(path, bodyCount)
            work.Add(DomainVisit(def, DomainBranch(parent, "default")))
            for (k, arm) in List.rev cases do
                work.Add(DomainVisit(arm, DomainBranch(parent, "case_" + string k)))
            resume ()
        | Return _
        | TailCall _
        | TailJump _
        | Goto _
        | GotoArgs _
        | Throw _
        | ThrowWithUnwind _ ->
            resume ()
        | other ->
            match exprSingleStep other with
            | ValueSome body ->
                current <- body
                bodyCount <- bodyCount + 1
            | ValueNone -> resume ()
    List.ofSeq errors

let requireSemanticBuiltinDomains context expr =
    match validateSemanticBuiltinDomains expr with
    | [] -> expr
    | errors ->
        failwithf
            "LowIR semantic builtin validation failed for %s:\n%s"
            context
            (String.concat "\n" errors)

/// Bottom-up rewrite without recursive calls. The callback receives whether any
/// child changed and an accessor for successive rewritten children in source
/// order (as consumed by mapNode). It may ignore any remaining children.
/// Siblings are visited right-to-left. Return the input node to preserve sharing.
let rewriteBottomUp rewrite expr =
    let work = System.Collections.Generic.Stack<struct (Expr * int)>()
    let results = ResizeArray<struct (Expr * bool)>()
    let mutable cursor = 0
    let child (_: Expr) =
        cursor <- cursor - 1
        let struct (e, _) = results.[cursor]
        e
    let visit e = work.Push(struct (e, -1))
    visit expr
    while work.Count <> 0 do
        let struct (e, count) = work.Pop()
        if count < 0 then
            let inline push n = work.Push(struct (e, n))
            match e with
            | LetAtom(_, _, b) | LetPrim(_, _, _, b) | LetLoad(_, _, _, b) | LetHeapLoad(_, _, _, _, b)
            | LetPtrAdd(_, _, _, b) | LetAllocPtr(_, b) | LetStackAlloc(_, _, b) | LetFuncAddr(_, _, b) | LetArgsBase(_, b)
            | LetArgCount(_, b) | LetICGet(_, _, _, _, b) | LetICSet(_, _, _, _, _, _, _, b) | LetJsNewArray(_, _, b) | LetHeapRecord(_, _, _, b)
            | Call(_, _, _, b) | CallIndirect(_, _, _, b) | CallDirect(_, _, _, b) | JsCall(_, _, _, _, b)
            | JsCallIndirect(_, _, _, _, b) | Store(_, _, _, b) | HeapStore(_, _, _, _, b)
            | SetAllocPtr(_, b) | PushCatch(_, b) | PopCatch b | Label(_, b) ->
                push 1
                visit b
            | CaseTaggedBool(_, a, b) | CaseRawBool(_, a, b) | PushCatchFrame(_, _, a, b) | Loop(_, _, _, a, b) ->
                push 2
                visit a
                visit b
            | Switch(_, _, cases, def) ->
                push (cases.Length + 1)
                for _, arm in cases do visit arm
                visit def
            | MultiLabel blocks ->
                push blocks.Length
                for _, _, b in blocks do visit b
            | Return _ | TailCall _ | TailJump _ | Goto _ | GotoArgs _ | Throw _ | ThrowWithUnwind _ -> push 0
        else
            cursor <- results.Count
            let start = cursor - count
            let mutable i = start
            let mutable changed = false
            while i < cursor && not changed do
                let struct (_, different) = results.[i]
                changed <- different
                i <- i + 1
            let result = rewrite changed child e
            if count <> 0 then results.RemoveRange(start, count)
            results.Add(struct (result, not (obj.ReferenceEquals(result, e))))
    let struct (root, _) = results.[0]
    root

let normalizeSemanticBuiltins (expr: Expr) : Expr =
    let expr = requireSemanticBuiltinDomains "normalizeSemanticBuiltins" expr
    rewriteBottomUp (fun changed child e ->
        match e with
        | LetPrim(v, (LowSemanticBuiltin _ as prim), args, b) ->
            LetPrim(v, normalizeSemanticPrimop prim, args, child b)
        | _ when changed -> mapChildren child e
        | _ -> e) expr

let normalizeSemanticBuiltinProgram (program: Program) : Program =
    { Functions =
        program.Functions
        |> List.map (fun f -> { f with Body = normalizeSemanticBuiltins f.Body })
      Main = normalizeSemanticBuiltins program.Main }

// ============================================================================
// Self tail calls
// ============================================================================

/// A direct call of a function to itself in tail position (`Call(r, self, args, Return r)`)
/// becomes a jump back to the top of its body, so F# `let rec` loops (`let rec go n acc = ...
/// go (n - 1) (acc + n)`), which .NET runs in constant stack, do too. The body moves into a
/// join block whose parameters are fresh copies of the function's parameters: the entry jumps
/// there with the parameters, a self tail call with its arguments (GotoArgs, lowered to
/// parallel moves later). Functions with a `this` parameter or a catch frame are left alone (a
/// call inside a try is not in tail position).
let selfTailCallsToLoops (program: Program) : Program =
    let hasCatch (body: Expr) =
        let mutable found = false
        let work = System.Collections.Generic.Stack<Expr>()
        work.Push body
        while not found && work.Count <> 0 do
            match work.Pop() with
            | PushCatch _ | PushCatchFrame _ | PopCatch _ -> found <- true
            | e -> iterExprSteps work.Push e
        found
    let rec tailResult (v: VReg) (e: Expr) =
        match e with
        | Return(Vreg r) -> r = v
        | LetAtom(w, Vreg r, rest) when r = v -> tailResult w rest
        | _ -> false
    let isSelfTail (f: FunDef) (e: Expr) =
        match e with
        | Call(v, name, args, rest) -> name = f.Name && args.Length = f.Params.Length && tailResult v rest
        | _ -> false
    let hasSelfTail (f: FunDef) =
        let mutable found = false
        let work = System.Collections.Generic.Stack<Expr>()
        work.Push f.Body
        while not found && work.Count <> 0 do
            let e = work.Pop()
            if isSelfTail f e then found <- true else iterExprSteps work.Push e
        found
    let convert (f: FunDef) =
        if f.ThisParam || f.Params.IsEmpty || hasCatch f.Body || not (hasSelfTail f) then f
        else
            let mutable next = 1 + List.fold (fun m (p: VReg) -> max m p.Id) (exprMaxVReg f.Body) f.Params
            let fresh =
                f.Params |> List.map (fun p ->
                    let v = VReg.like next p
                    next <- next + 1
                    v)
            let rename = Map.ofList (List.zip f.Params fresh)
            let reg (v: VReg) = match Map.tryFind v rename with Some r -> r | None -> v
            let atom = function Vreg v -> Vreg(reg v) | a -> a
            let loopLabel = "__self_tail_" + f.Name
            let body =
                f.Body |> rewriteBottomUp (fun _ child e ->
                    match e with
                    | Call(_, _, args, _) when isSelfTail f e -> GotoArgs(loopLabel, List.map atom args)
                    | _ -> mapNode reg child e)
            let entry = GotoArgs(loopLabel, f.Params |> List.map Vreg)
            { f with Body = MultiLabel [ ("__self_tail_entry_" + f.Name, [], entry); (loopLabel, fresh, body) ] }
    { program with Functions = program.Functions |> List.map convert }

// ============================================================================
// Wave 3: General Sibling & Mutual Tail-Call Optimization (TCO)
// ============================================================================

/// Rewrite remaining tail-position direct calls (`Call(r, callee, args, Return(Vreg r))`)
/// into first-class `TailCall(callee, args)` nodes when caller & callee have compatible
/// direct-call ABIs and stack layouts (so mutual recursion like `even`/`odd` or multi-state
/// FSMs executes via direct `JMP` in O(1) stack space!).
/// `overflowCountOf`: for direct-register-ABI functions, the number of stack-overflow args;
/// absent functions use stack-only ABI with `Params.Length` stack args.
/// `returnsFloatOf`: true for functions returning their result in `FReg.F0` instead of `Reg.R0`.
let rewriteSiblingTailCallsWithAbis
    (jsCallConvention: bool)
    (overflowCountOf: Map<string, int>)
    (returnsFloatOf: Map<string, bool>)
    (program: Program) : Program =
    let hasCatch (body: Expr) =
        let mutable found = false
        let work = System.Collections.Generic.Stack<Expr>()
        work.Push body
        while not found && work.Count <> 0 do
            match work.Pop() with
            | PushCatch _ | PushCatchFrame _ | PopCatch _ -> found <- true
            | e -> iterExprSteps work.Push e
        found
    let rec tailResult (v: VReg) (e: Expr) =
        match e with
        | Return(Vreg r) -> r = v
        | LetAtom(w, Vreg r, rest) when r = v -> tailResult w rest
        | _ -> false
    let usesDirect (f: FunDef) = (not jsCallConvention) || f.DirectCallAbi
    let funcsByName = System.Collections.Generic.Dictionary<string, FunDef>(System.StringComparer.Ordinal)
    for f in program.Functions do funcsByName.[f.Name] <- f
    let stackArgsOf (f: FunDef) =
        match Map.tryFind f.Name overflowCountOf with
        | Some ovf -> ovf
        | None -> f.Params.Length
    let retFloatOf (name: string) =
        Map.tryFind name returnsFloatOf |> Option.defaultValue false
    let canTailCallFrom (caller: FunDef) (calleeName: string) (argCount: int) =
        match funcsByName.TryGetValue calleeName with
        | true, callee ->
            not callee.ThisParam
            && usesDirect callee
            && argCount = callee.Params.Length
            && retFloatOf caller.Name = retFloatOf callee.Name
            && stackArgsOf callee <= stackArgsOf caller
        | false, _ -> false
    let convert (f: FunDef) =
        if f.ThisParam || not (usesDirect f) || hasCatch f.Body then f
        else
            let body' =
                f.Body |> rewriteBottomUp (fun changed child e ->
                    match e with
                    | Call(v, calleeName, args, rest) when tailResult v rest && canTailCallFrom f calleeName args.Length ->
                        TailCall(calleeName, args)
                    | _ when changed -> mapChildren child e
                    | _ -> e)
            if obj.ReferenceEquals(body', f.Body) then f else { f with Body = body' }
    { program with Functions = program.Functions |> List.map convert }

let rewriteSiblingTailCalls (jsCallConvention: bool) (directRegCallFuncs: Set<string>) (program: Program) : Program =
    let ovf = directRegCallFuncs |> Seq.map (fun name -> name, 0) |> Map.ofSeq
    rewriteSiblingTailCallsWithAbis jsCallConvention ovf Map.empty program

// ============================================================================
// Wave 3: Switch Recognition (CaseRawBool equality chains -> LowIR.Switch)
// ============================================================================

/// Collapse linear chains of >= 3 `CaseRawBool` equality comparisons against distinct
/// constant integer literals on the same `VReg` into `LowIR.Switch(Vreg scrutinee, cases, default)`.
/// LowCodeGen lowers `Switch` to O(1) PIC jump tables (dense >= 4 cases) or O(log N) balanced
/// binary decision trees (sparse cases).
let recognizeSwitchesInExpr (expr: Expr) : Expr =
    // Count uses of each VReg so we only elide the temporary compare VReg when single-use.
    let useCounts = System.Collections.Generic.Dictionary<int, int>()
    iterRegisters (fun v ->
        match useCounts.TryGetValue v.Id with
        | true, n -> useCounts.[v.Id] <- n + 1
        | false, _ -> useCounts.[v.Id] <- 1) expr

    let tryExtractEqTest (e: Expr) : (VReg * Width * int64 * Expr * Expr) option =
        match e with
        | LetPrim(c, LowOp(ICmp((W64 | W32 as w), (Eq | Ne as cmp))), [Vreg x; Lit k], CaseRawBool(Vreg c2, thn, els))
        | LetPrim(c, LowOp(ICmp((W64 | W32 as w), (Eq | Ne as cmp))), [Lit k; Vreg x], CaseRawBool(Vreg c2, thn, els))
            when c = c2 && c <> x && useCounts.[c.Id] = 2 ->
            if cmp = Eq then Some(x, w, k, thn, els)
            else Some(x, w, k, els, thn)
        | _ -> None

    let normalizeKey (w: Width) (k: int64) =
        match w with
        | W32 -> int64 (int32 k)
        | _ -> k

    let rec tryCollectChain (target: VReg) (width: Width) (seen: System.Collections.Generic.HashSet<int64>) (acc: ResizeArray<int64 * Expr>) (cur: Expr) : Expr =
        match cur with
        | Switch(w2, Vreg x2, innerCases, innerDef) when x2 = target && w2 = width ->
            for (k, arm) in innerCases do
                let key = normalizeKey w2 k
                if seen.Add key then acc.Add(key, arm)
            tryCollectChain target width seen acc innerDef
        | _ ->
            match tryExtractEqTest cur with
            | Some(x, w, k, matchedArm, fallthrough) when x = target && w = width ->
                let key = normalizeKey w k
                if seen.Add key then
                    acc.Add(key, matchedArm)
                tryCollectChain target width seen acc fallthrough
            | _ -> cur

    expr |> rewriteBottomUp (fun changed child e ->
        let e' = if changed then mapChildren child e else e
        match tryExtractEqTest e' with
        | Some(x, w, k, arm0, rest0) ->
            let seen = System.Collections.Generic.HashSet<int64>()
            let cases = ResizeArray<int64 * Expr>()
            let k0 = normalizeKey w k
            seen.Add k0 |> ignore
            cases.Add(k0, arm0)
            let defBranch = tryCollectChain x w seen cases rest0
            if cases.Count >= 3 then
                Switch(w, Vreg x, List.ofSeq cases, defBranch)
            else
                e'
        | _ -> e')

let recognizeSwitches (program: Program) : Program =
    { Functions = program.Functions |> List.map (fun f -> { f with Body = recognizeSwitchesInExpr f.Body })
      Main = recognizeSwitchesInExpr program.Main }

/// Insert safe-point preemption polls (`LowBuiltin "__rbt_preempt_poll"`) at
/// loop back-edges and entries of non-leaf functions, skipping any function
/// matched by `skipFunc` (e.g. `[<NoAlloc>]`, `[<NoPreempt>]`, SysV exports).
/// Must run after `selfTailCallsToLoops` and before safepoint/address passes.
let insertPreemptPolls (skipFunc: string -> bool) (program: Program) : Program =
    let hasCallOrBackEdge (body: Expr) : bool =
        let mutable found = false
        let rec scan (seen: Set<string>) (e: Expr) =
            if not found then
                match e with
                | Call _ | TailCall _ | TailJump _ | CallIndirect _ | CallDirect _ | JsCall _ | JsCallIndirect _ ->
                    found <- true
                | Goto target when seen.Contains target -> found <- true
                | GotoArgs(target, _) when seen.Contains target -> found <- true
                | Label(name, b) -> scan (seen.Add name) b
                | MultiLabel blocks ->
                    let mutable s = seen
                    for (name, _, b) in blocks do
                        s <- s.Add name
                        scan s b
                | _ -> iterExprSteps (scan seen) e
        scan Set.empty body
        found
    // Only a tiny forwarding thunk can use its callee's first instruction
    // as its own entry check. Bound the argument shuffle, and never rely
    // on another thunk: even recursion can defer by at most one call.
    let forwardingTarget (f: FunDef) =
        match f.Body with
        | Call(v, target, args, Return(Vreg result))
            when v = result && args.Length <= 6 && f.Params.Length <= 6 -> ValueSome target
        | _ -> ValueNone
    let entries = System.Collections.Generic.Dictionary<string, struct (bool * bool)>()
    for f in program.Functions do
        if not (skipFunc f.Name) then
            let need = hasCallOrBackEdge f.Body
            match entries.TryGetValue f.Name with
            | true, struct (previous, _) ->
                // Ambiguous definitions cannot discharge another function's check.
                entries.[f.Name] <- struct (previous || need, false)
            | _ ->
                entries.[f.Name] <- struct (need, need && (forwardingTarget f).IsNone)
    let instrument (f: FunDef) : FunDef =
        match entries.TryGetValue f.Name with
        | false, _ -> f
        | true, struct (needEntry, _) ->
            let mutable next = 1 + List.fold (fun m (p: VReg) -> max m p.Id) (exprMaxVReg f.Body) f.Params
            let freshDummy () =
                let v = VReg.stated next ValueKind.Int
                next <- next + 1
                v
            let wrapPoll rest =
                LetPrim(freshDummy (), LowBuiltin "__rbt_preempt_poll", [], rest)
            let rec rw (seen: Set<string>) (e: Expr) : Expr =
                match e with
                | Goto target when seen.Contains target -> wrapPoll e
                | GotoArgs(target, _) when seen.Contains target -> wrapPoll e
                | LetAtom(v, a, b) -> LetAtom(v, a, rw seen b)
                | LetPrim(v, LowBuiltin "__rbt_preempt_poll", [], b) ->
                    // An explicit check already covers the immediately
                    // following back-edge. Keep any live poll results (zero).
                    let rec checkedTail = function
                        | LetPrim(w, LowBuiltin "__rbt_preempt_poll", [], rest) ->
                            LetAtom(w, Lit 0L, checkedTail rest)
                        | (Goto _ | GotoArgs _) as jump -> jump
                        | rest -> rw seen rest
                    LetPrim(v, LowBuiltin "__rbt_preempt_poll", [], checkedTail b)
                | LetPrim(v, p, args, b) -> LetPrim(v, p, args, rw seen b)
                | LetLoad(v, w, ptr, b) -> LetLoad(v, w, ptr, rw seen b)
                | Store(w, ptr, vl, b) -> Store(w, ptr, vl, rw seen b)
                | LetPtrAdd(v, ptr, off, b) -> LetPtrAdd(v, ptr, off, rw seen b)
                | LetHeapLoad(v, w, ptr, off, b) -> LetHeapLoad(v, w, ptr, off, rw seen b)
                | HeapStore(w, ptr, off, vl, b) -> HeapStore(w, ptr, off, vl, rw seen b)
                | LetAllocPtr(v, b) -> LetAllocPtr(v, rw seen b)
                | SetAllocPtr(a, b) -> SetAllocPtr(a, rw seen b)
                | LetStackAlloc(v, bytes, b) -> LetStackAlloc(v, bytes, rw seen b)
                | LetFuncAddr(v, n, b) -> LetFuncAddr(v, n, rw seen b)
                | LetArgCount(v, b) -> LetArgCount(v, rw seen b)
                | LetArgsBase(v, b) -> LetArgsBase(v, rw seen b)
                | LetICGet(v, obj, ph, ic, b) -> LetICGet(v, obj, ph, ic, rw seen b)
                | LetICSet(v, obj, k, vl, ph, ic, st, b) -> LetICSet(v, obj, k, vl, ph, ic, st, rw seen b)
                | LetJsNewArray(v, elems, b) -> LetJsNewArray(v, elems, rw seen b)
                | LetHeapRecord(v, recd, elems, b) -> LetHeapRecord(v, recd, elems, rw seen b)
                | Call(v, n, args, b) -> Call(v, n, args, rw seen b)
                | CallIndirect(v, a, args, b) -> CallIndirect(v, a, args, rw seen b)
                | CallDirect(v, a, args, b) -> CallDirect(v, a, args, rw seen b)
                | JsCall(v, n, t, args, b) -> JsCall(v, n, t, args, rw seen b)
                | JsCallIndirect(v, a, t, args, b) -> JsCallIndirect(v, a, t, args, rw seen b)
                | PushCatchFrame(ctx, h, b, after) -> PushCatchFrame(ctx, h, rw seen b, rw seen after)
                | PushCatch(h, b) -> PushCatch(h, rw seen b)
                | PopCatch b -> PopCatch(rw seen b)
                | CaseTaggedBool(c, t, fl) -> CaseTaggedBool(c, rw seen t, rw seen fl)
                | CaseRawBool(c, t, fl) -> CaseRawBool(c, rw seen t, rw seen fl)
                | Switch(w, s, cases, def) -> Switch(w, s, cases |> List.map (fun (k, arm) -> k, rw seen arm), rw seen def)
                | Loop(vars, inits, cond, b, after) -> Loop(vars, inits, cond, rw seen b, rw seen after)
                | Label(name, b) -> Label(name, rw (seen.Add name) b)
                | MultiLabel blocks ->
                    let mutable s = seen
                    let outBlocks =
                        blocks |> List.map (fun (name, pars, b) ->
                            s <- s.Add name
                            (name, pars, rw s b))
                    MultiLabel outBlocks
                | TailCall _ -> wrapPoll e
                | Return _ | TailJump _ | Throw _ | ThrowWithUnwind _ | Goto _ | GotoArgs _ -> e
            let body = rw Set.empty f.Body
            let entry =
                match body with
                | LetPrim(_, LowBuiltin "__rbt_preempt_poll", [], _) -> body
                | _ when not needEntry -> body
                | _ ->
                    match forwardingTarget f with
                    | ValueSome target ->
                        match entries.TryGetValue target with
                        | true, struct (_, true) -> body
                        | _ -> wrapPoll body
                    | ValueNone -> wrapPoll body
            { f with Body = entry }
    { program with Functions = program.Functions |> List.map instrument }

// ============================================================================
// Value kinds
// ============================================================================

let private isFloatIntrinsic = function
    | FloatSqrt | FloatSin | FloatCos | FloatTan
    | FloatLog | FloatLog2 | FloatLog10 | FloatExp
    | FloatCbrt | FloatPow | FloatAtan2 | FloatHypot
    | FloatAsin | FloatAcos | FloatAtan
    | FloatSinh | FloatCosh | FloatTanh
    | FloatLog1p | FloatExpm1
    | FloatAsinh | FloatAcosh | FloatAtanh
    | FloatFromInt
    | FloatAdd | FloatSub | FloatMul | FloatDiv
    | FloatCeil | FloatFloor | FloatTrunc | FloatNearest
    | FloatMin | FloatMax
    | Float32Add | Float32Sub | Float32Mul | Float32Div
    | Float32Sqrt
    | Float32FromInt
    | Float32Ceil | Float32Floor | Float32Trunc | Float32Nearest
    | Float32Min | Float32Max
    | Float32ToFloat64 | Float64ToFloat32 -> true
    | MemBarrier
    | FloatToInt | FloatCmp | Float32ToInt | Float32Cmp
    | IClz _ | ICtz _ | IPopcnt _ | IRotl _ | IRotr _
    | SymbolAddress _ -> false

/// The register `id` bound to the result of `prim`, with the kind the primitive's form and the
/// builtin metadata state: a sized integer operation an integer, an intrinsic an integer or float
/// bits, a heap record a reference, a builtin its declared result kind, a source-language operation
/// a tagged value. A builtin whose result kind nothing declares must be bound to an identifier that
/// states it.
let primResult (id: int) (prim: Primop) : VReg =
    match prim with
    | LowOp _ -> VReg.stated id ValueKind.Int
    | LowIntrinsic intr -> VReg.stated id (if isFloatIntrinsic intr then ValueKind.Float else ValueKind.Int)
    | LowBuiltin _
    | LowSemanticBuiltin _ ->
        match primopBuiltinName prim with
        | Some name when isHeapRecordConstructorName name -> VReg.stated id ValueKind.Ref
        | Some name ->
            match BuiltinMetadata.resultValueKind name with
            | Some kind -> VReg.stated id kind
            | None -> failwithf "LowIR: the result of builtin %s is bound to v%d, which states no kind" name id
        | None -> failwithf "LowIR: the result of a builtin is bound to v%d, which states no kind" id
    | _ -> VReg.stated id ValueKind.Value

/// The kind of a join of incoming registers (ValueKind.join).
let private joinRegisterKinds (a: VReg) (b: VReg) =
    let kind, _ = ValueKind.join a.Kind b.Kind
    kind, KindSource.Stated

/// Resolve the pending registers of `expr` - the parameters of the labels built in it, and copies
/// of them - to the join of what flows into them: their assignments (`LetAtom`) and the arguments
/// of the jumps to their labels (`GotoArgs`), iterated to a fixpoint over the label's own jumps.
/// A literal contributes nothing; a register only literals flow into is a stated integer (a tagged
/// constant or a permanent-space offset: never a reference the collector moves). Called where a
/// producer builds a label, on the expression that holds the label and every jump to it.
let resolvePendingKinds (expr: Expr) : Expr =
    let incoming = System.Collections.Generic.Dictionary<int, ResizeArray<Atom>>()
    let addIncoming (v: VReg) a =
        if VReg.isPending v then
            match incoming.TryGetValue v.Id with
            | true, l -> l.Add a
            | false, _ -> let l = ResizeArray() in l.Add a; incoming.[v.Id] <- l
    let labelParams = System.Collections.Generic.Dictionary<string, VReg list>(System.StringComparer.Ordinal)
    let gotos = ResizeArray<string * Atom list>()
    let work = System.Collections.Generic.Stack<Expr>()
    work.Push expr
    while work.Count > 0 do
        let e = work.Pop()
        match e with
        | LetAtom(v, a, _) -> addIncoming v a
        | MultiLabel blocks ->
            for (name, pars, _) in blocks do
                if not pars.IsEmpty then labelParams.[name] <- pars
                for p in pars do
                    if VReg.isPending p && not (incoming.ContainsKey p.Id) then incoming.[p.Id] <- ResizeArray()
        | Loop(vars, inits, _, _, _) -> List.iter2 addIncoming vars inits
        | GotoArgs(name, args) -> gotos.Add((name, args))
        | _ -> ()
        iterExprSteps (fun c -> work.Push c) e
    for (name, args) in gotos do
        match labelParams.TryGetValue name with
        | true, pars ->
            for (p, a) in List.zip (List.truncate args.Length pars) (List.truncate pars.Length args) do
                addIncoming p a
        | false, _ -> ()
    if incoming.Count = 0 then expr
    else
        let resolved = System.Collections.Generic.Dictionary<int, VReg>()
        let mutable changed = true
        let mutable rounds = 0
        while changed && rounds < 100 do
            changed <- false
            rounds <- rounds + 1
            for kv in incoming do
                let mutable acc : VReg voption = ValueNone
                for a in kv.Value do
                    let src =
                        match a with
                        | Lit _ -> ValueNone
                        | Vreg s when VReg.isPending s ->
                            match resolved.TryGetValue s.Id with
                            | true, r -> ValueSome r
                            | false, _ -> ValueNone
                        | Vreg s -> ValueSome s
                    match src, acc with
                    | ValueSome s, ValueNone -> acc <- ValueSome(VReg(kv.Key, s.Kind, s.Source))
                    | ValueSome s, ValueSome cur ->
                        let kind, source = joinRegisterKinds cur s
                        acc <- ValueSome(VReg(kv.Key, kind, source))
                    | ValueNone, _ -> ()
                match acc with
                | ValueSome r ->
                    match resolved.TryGetValue kv.Key with
                    | true, old when old.Kind = r.Kind && old.Source = r.Source -> ()
                    | _ -> resolved.[kv.Key] <- r; changed <- true
                | ValueNone -> ()
        for kv in incoming do
            if not (resolved.ContainsKey kv.Key) then resolved.[kv.Key] <- VReg.stated kv.Key ValueKind.Int
        let reg (v: VReg) =
            if VReg.isPending v then
                match resolved.TryGetValue v.Id with
                | true, r -> r
                | false, _ -> v
            else v
        let mutable pending = false
        let check v = if VReg.isPending v && resolved.ContainsKey v.Id then pending <- true
        rewriteBottomUp (fun changed child e ->
            pending <- false
            nodeRegisters e check
            if pending then mapNode reg child e
            elif changed then mapChildren child e
            else e) expr

/// Kind errors of a function: a register number with two kinds, a register left pending, and a
/// join whose incoming kinds conflict (a root kind meeting a non-root kind) or are not covered by
/// the parameter's kind. Empty when the kinds are consistent.
let verifyKinds (name: string) (pars: VReg list) (body: Expr) : string list =
    let errors = ResizeArray<string>()
    let seen = System.Collections.Generic.Dictionary<int, VReg>()
    let note (v: VReg) =
        match seen.TryGetValue v.Id with
        | true, first when first.Kind <> v.Kind || first.Source <> v.Source ->
            if errors.Count < 20 then
                errors.Add(sprintf "%s: v%d is %s/%A and %s/%A" name v.Id (ValueKind.name first.Kind) first.Source (ValueKind.name v.Kind) v.Source)
        | true, _ -> ()
        | false, _ ->
            seen.[v.Id] <- v
            if VReg.isPending v then errors.Add(sprintf "%s: v%d is still pending" name v.Id)
    List.iter note pars
    iterRegisters note body
    let labelParams = System.Collections.Generic.Dictionary<string, VReg list>(System.StringComparer.Ordinal)
    let checkInto (p: VReg) (a: Atom) =
        match a with
        | Vreg s ->
            let kind, conflict = ValueKind.join p.Kind s.Kind
            if (conflict || kind <> p.Kind) && errors.Count < 20 then
                errors.Add(sprintf "%s: v%d (%s) receives v%d (%s)" name p.Id (ValueKind.name p.Kind) s.Id (ValueKind.name s.Kind))
        | Lit _ -> ()
    let work = System.Collections.Generic.Stack<Expr>()
    work.Push body
    let gotos = ResizeArray<string * Atom list>()
    while work.Count > 0 do
        let e = work.Pop()
        match e with
        | MultiLabel blocks -> for (n, pars, _) in blocks do if not pars.IsEmpty then labelParams.[n] <- pars
        | GotoArgs(n, args) -> gotos.Add((n, args))
        | Loop(vars, inits, _, _, _) -> List.iter2 checkInto vars inits
        | _ -> ()
        iterExprSteps (fun c -> work.Push c) e
    for (n, args) in gotos do
        match labelParams.TryGetValue n with
        | true, pars -> for (p, a) in List.zip (List.truncate args.Length pars) (List.truncate pars.Length args) do checkInto p a
        | false, _ -> ()
    List.ofSeq errors
