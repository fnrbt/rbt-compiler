/// Clean JavaScript AST → HighLang translator
/// No closure machinery — ClosureConvert.fs handles closures on Core IR.
/// No name-based dispatch — all names are opaque per CLAUDE.md.
/// Functions always emit Lambda/LetRec; the closure conversion pass handles captures.
module Js.Compile.JsToHL

open Js.Lang.Ast
open System.Runtime.InteropServices
open Js.Runtime.Context
module Builtins = Js.Runtime.Builtins
module NetRuntime = Js.Runtime.NetRuntime
open Js.IR.Types
open Js.IR.Ident
module Id = Js.IR.Ident
module HL = Js.IR.HighLang

[<DllImport("libc", EntryPoint = "mmap", SetLastError = true)>]
extern nativeint private icArenaMmap(nativeint addr, unativeint length, int prot, int flags, int fd, int64 offset)

// ============================================================================
// Global Name Registry
// ============================================================================

// Global Name Registry removed — globals now live on globalThis and are
// discovered dynamically from the globalStore (NetRuntime).

// ============================================================================
// Special Values (tagged value representation)
// ============================================================================

module SpecialValues =
    open Js.Value.Tagged
    let nullValue () = Tag.Null
    let undefinedValue () = Tag.Undefined
    let trueValue () = Tag.True
    let falseValue () = Tag.False

let private jsUndefined = HL.Const(SpecialValues.undefinedValue())

/// Check if a number can be represented as a Smi (29-bit signed integer with 3-bit tag)
let canBeSmi (n: float) : bool =
    n = System.Math.Floor(n) &&
    n >= -268435456.0 &&
    n <= 268435455.0

// ============================================================================
// Declared Name Collection (for free variable detection / var hoisting)
// ============================================================================

/// Collect all variable/function names declared in statements.
/// Recurses into blocks, if/for/while/try/switch so that var declarations
/// (which hoist to function scope in JS) are captured.
let collectAllDeclaredNames (stmts: Stmt list) : Set<string> =
    let names = ResizeArray<string>()
    let rec walk (stmt: Stmt) =
        match stmt with
        | SVar(name, _) -> names.Add(name)
        | SFunction(name, _, _) | SAsyncFunction(name, _, _) | SGeneratorFunction(name, _, _) -> names.Add(name)
        | SBlock stmts | SSeq stmts -> stmts |> List.iter walk
        | SIf(_, t, e) -> walk t; match e with Some e -> walk e | None -> ()
        | SWhile(_, body) | SDoWhile(body, _) -> walk body
        | SFor(init, _, _, body) ->
            match init with Some i -> walk i | None -> ()
            walk body
        | SForIn(varDecl, _, body) | SForOf(varDecl, _, body) ->
            match varDecl with ForVar n | ForLet n | ForConst n -> names.Add(n) | ForExisting _ -> ()
            walk body
        | STry(tryBody, exnVar, catchBody, finallyBody) ->
            tryBody |> List.iter walk
            names.Add(exnVar)
            catchBody |> List.iter walk
            match finallyBody with Some stmts -> stmts |> List.iter walk | None -> ()
        | SSwitch(_, cases) ->
            cases |> List.iter (fun case -> case.Body |> List.iter walk)
        | SWith(_, body) -> body |> List.iter walk
        | SLabel(_, body) -> walk body
        | SExport(ExportDecl inner) -> walk inner
        | _ -> ()
    stmts |> List.iter walk
    Set.ofSeq names

/// Collect only 'var'-declared names (for hoisting).
/// In JS, 'var' declarations are hoisted to the top of the enclosing function/program.
/// 'let'/'const' are NOT hoisted (temporal dead zone).
let private collectVarHoistNames (stmts: Stmt list) : string list =
    let names = ResizeArray<string>()
    let rec walk (stmt: Stmt) =
        match stmt with
        | SVar(name, _) -> names.Add(name)
        | SFunction(name, _, _) | SAsyncFunction(name, _, _) | SGeneratorFunction(name, _, _) -> names.Add(name)
        | SBlock stmts | SSeq stmts -> stmts |> List.iter walk
        | SIf(_, t, e) -> walk t; match e with Some e -> walk e | None -> ()
        | SWhile(_, body) | SDoWhile(body, _) -> walk body
        | SFor(init, _, _, body) ->
            match init with Some i -> walk i | None -> ()
            walk body
        | SForIn(varDecl, _, body) | SForOf(varDecl, _, body) ->
            match varDecl with ForVar n -> names.Add(n) | _ -> ()
            walk body
        | STry(tryBody, _, catchBody, finallyBody) ->
            tryBody |> List.iter walk
            catchBody |> List.iter walk
            match finallyBody with Some stmts -> stmts |> List.iter walk | None -> ()
        | SSwitch(_, cases) ->
            cases |> List.iter (fun case -> case.Body |> List.iter walk)
        | SWith(_, body) -> body |> List.iter walk
        | SLabel(_, body) -> walk body
        | _ -> ()
    stmts |> List.iter walk
    names |> Seq.distinct |> Seq.toList

/// Collect let/const names declared directly at this level (not recursive into blocks).
/// These are block-scoped and need fresh ident renaming + HL.Let bindings.
let rec private collectDirectLetConst (stmts: Stmt list) : string list =
    stmts |> List.collect (function
        | SLet(name, _) | SConst(name, _) -> [name]
        | SSeq inner -> collectDirectLetConst inner
        | SFor(Some init, _, _, _) ->
            match init with
            | SLet(name, _) | SConst(name, _) -> [name]
            | SSeq inner -> collectDirectLetConst inner
            | _ -> []
        | _ -> [])

/// Collect names that become visible immediately within the current block scope.
/// This includes let/const plus direct function declarations inside the block/try body.
let rec private collectDirectScopedNames (stmts: Stmt list) : string list =
    stmts |> List.collect (function
        | SLet(name, _) | SConst(name, _) -> [name]
        | SFunction(name, _, _) | SAsyncFunction(name, _, _) | SGeneratorFunction(name, _, _) -> [name]
        | SSeq inner -> collectDirectScopedNames inner
        | SFor(Some init, _, _, _) ->
            match init with
            | SLet(name, _) | SConst(name, _) -> [name]
            | SSeq inner -> collectDirectScopedNames inner
            | _ -> []
        | _ -> [])

/// Collect only `let` names (not `const`). Used to determine which names need
/// HL.Let(undefined) pre-declaration. Const names are initialized via HL.Let(value)
/// at their declaration site, so pre-declaring them creates a spurious SSet mutation.
let rec private collectDirectLetOnly (stmts: Stmt list) : string list =
    stmts |> List.collect (function
        | SLet(name, _) -> [name]
        | SSeq inner -> collectDirectLetOnly inner
        | SFor(Some init, _, _, _) ->
            match init with
            | SLet(name, _) -> [name]
            | SSeq inner -> collectDirectLetOnly inner
            | _ -> []
        | _ -> [])

// ============================================================================
// Shape Registry (for IC pre-registration)
// ============================================================================

type ShapeRegistryAdapter(registry: Js.Object.Shape.ShapeRegistry) =
    member _.GetOrCreate(slots: Map<string, int>) =
        let propNames =
            slots |> Map.toList |> List.sortBy snd |> List.map fst
        registry.GetOrCreateShape(propNames) |> ignore

    member _.GetOrCreateWithProto(slots: Map<string, int>) =
        let propNames =
            slots |> Map.toList |> List.sortBy snd |> List.map fst
        registry.GetOrCreateShapeWithProto(propNames) |> ignore

// ============================================================================
// IC Data Allocator (for inline cache property gets)
// ============================================================================

/// Allocates polymorphic IC data slots in a chunked bump arena.
/// Absolute addresses are baked into compiled code, so the arena base must never move.
/// Keep IC data in one contiguous native reservation so runtime bounds checks and GC
/// invalidation can treat it as a single region.
type ICDataAllocator() =
    let slotSize = 80  // 72 bytes IC data + 4 bytes propNameStr + 4 bytes padding
    let arenaReservationSize = 1024L * 1024L * 1024L  // 1GB virtual reservation
    let arenaSlots = int (arenaReservationSize / int64 slotSize)

    let arenaBase =
        let p = icArenaMmap(nativeint 0, unativeint arenaReservationSize, 1 ||| 2, 0x02 ||| 0x20, -1, 0L)
        if p = nativeint -1 then
            failwithf "IC arena mmap failed: %d" (Marshal.GetLastWin32Error())
        // Touch only the currently-used slot pages; the rest stays virtual.
        writeCtx64 (int ContextOffsets.ICDataBase) (int64 p)
        writeCtx64 (int ContextOffsets.ICSlotCount) 0L
        p
    let mutable nextSlot = 0

    /// Allocate an IC data slot, pre-initialized as monomorphic.
    member _.Allocate() : nativeint =
        if nextSlot >= arenaSlots then
            failwithf "IC arena exhausted: %d slots (slot size %d)" arenaSlots slotSize
        let addr = arenaBase + nativeint (nextSlot * slotSize)
        nextSlot <- nextSlot + 1
        // Pre-initialize: entryCount=1, state=1 (monomorphic), shapeId=sentinel, byteOffset=8
        // ShapeId sentinel 0xDEADBEEF: lower byte 0xEF != 2 (object heap tag), so it
        // can never match a real shape ID.  This prevents false IC hits on arrays/strings
        // whose offset-4 bytes happen to be 0 (empty array padding, etc).
        Marshal.WriteInt32(addr, 1)
        Marshal.WriteInt32(addr + 4n, 1)
        Marshal.WriteInt64(addr + 8n, 0xDEADBEEFL)
        Marshal.WriteInt32(addr + 16n, 8)
        writeCtx64 (int ContextOffsets.ICSlotCount) (int64 nextSlot)
        addr

    member _.ArenaBase = int64 arenaBase
    member _.SlotCount = int64 nextSlot

    interface System.IDisposable with
        member _.Dispose() = ()

/// Module-level IC data allocator (lives for the process lifetime)
let private icDataAllocator = ICDataAllocator()


/// Public accessor for baseline JIT to allocate IC data slots
let allocICSlot () : nativeint = icDataAllocator.Allocate()
let getICDataBase () : int64 = icDataAllocator.ArenaBase
let getICSlotCount () : int64 = icDataAllocator.SlotCount

let rec private hoistTopLevelLetRecBindings (expr: HL.Expr) : (Ident * Ident list * Ident option * HL.Expr) list * HL.Expr =
    match expr with
    | HL.LetRec(bindings, body) ->
        let (more, body2) = hoistTopLevelLetRecBindings body
        (bindings @ more, body2)
    | HL.Seq(a, b) ->
        let (ab, a2) = hoistTopLevelLetRecBindings a
        let (bb, b2) = hoistTopLevelLetRecBindings b
        (ab @ bb, HL.Seq(a2, b2))
    | HL.Set(name, HL.LetRec(bindings, body)) ->
        let (more, body2) = hoistTopLevelLetRecBindings body
        (bindings @ more, HL.Set(name, body2))
    | _ -> ([], expr)

// ============================================================================
// Compilation Context (minimal)
// ============================================================================

type CompileCtx = {
    FreshCounter: int ref
    /// All names declared in the current scope (for hoisting detection)
    DeclaredVars: Set<string>
    /// Block-scope renames: JS name → HL Ident (for let/const alpha-renaming)
    Renames: Map<string, Ident>
    /// Vars from enclosing function scopes (NOT global scope).
    /// Only these propagate into inner function contexts.
    FunctionScopeVars: Set<string>
    /// Current loop nesting depth (for break/continue depth)
    LoopDepth: int
    /// Number of HL.Block frames (switch, non-loop labels) between here and nearest loop.
    /// Unlabeled continue must skip past these to reach the loop.
    BlockNestingInLoop: int
    /// Label -> (loop depth, optional for-loop increment expr)
    Labels: Map<string, int * HL.Expr option>
    /// For-loop increment expression for unlabeled continue
    ForLoopIncr: HL.Expr option
    /// Accumulated LetRec bindings (name, params, rest, body)
    Functions: ResizeArray<Ident * Ident list * Ident option * HL.Expr>
    /// Top-level var names that live on globalThis (reads/writes go through IC/obj_set_prop)
    GlobalVarNames: Set<string>
    /// Stable HL binder for JS `this` in the current body.
    ThisIdent: Ident
    /// Stable HL binder for the compilation unit's live global object.
    GlobalThisIdent: Ident
    /// Global values from prelude (Array, Math, etc.)
    Globals: Map<string, int64>
    /// Whether ordinary globals may be folded from the managed global store.
    /// Page scripts must keep this off so reads observe the live page global.
    AllowGlobalConstFold: bool
    /// Route named property reads through the builtin path instead of HL.JsPropGet.
    /// Baseline uses HL.JsPropGet for ICs; optimizing uses the builtin path until
    /// its direct lowering is fixed.
    PreferBuiltinNamedGet: bool
    /// Pre-computed FuncTable indices for escaping functions
    FuncTableIndices: System.Collections.Generic.Dictionary<string, int>
    /// Shape registry for IC pre-registration
    Shapes: ShapeRegistryAdapter
    /// In async function context: Some(promiseVar)
    AsyncPromiseVar: Ident option
    /// In generator function context: Some(genStateVar)
    GeneratorStateVar: Ident option
    /// Function parameter counts for rest param handling
    FunctionParamCounts: System.Collections.Generic.Dictionary<string, int>
    /// Functions with rest params: funcName -> rest start index
    RestParamFunctions: System.Collections.Generic.Dictionary<string, int>
    /// Pending finally calls to run before break/continue (from enclosing try/finally)
    /// Each entry is (finCall, loopDepthAtTryEntry) — only applies when break/continue
    /// exits past the try body boundary
    PendingFinallyCalls: (HL.Expr * int) list
    /// Strict-mode status for the current script/function body.
    IsStrictMode: bool
}

/// Function expression JS-visible names: maps gen ident label → original JS name
/// E.g. "baz_42$1" → "baz" for `var f = function baz() {}`
let private funcExprJsNames = System.Collections.Generic.Dictionary<string, string>()

let private fresh (ctx: CompileCtx) (prefix: string) : Ident =
    ctx.FreshCounter.Value <- ctx.FreshCounter.Value + 1
    Id.gen (sprintf "%s_%d" prefix ctx.FreshCounter.Value)

/// Private field symbol materialization: EPrivateSymbol(id) → Id.gen variable
/// The symbol is created by a SPrivateSymbolDecl statement at class level.
let private privateSymbolIdents = System.Collections.Generic.Dictionary<int, Ident>()

/// Heap-tagged values (tag=000, non-zero) are not GC-stable as compile-time constants.
let private isGcStableGlobalConst (value: int64) : bool =
    value = 0L
    || (((value &&& 7L) <> 0L)
        && value <> Js.Value.Tagged.Tag.Undefined)

/// Browser/live host globals must be read from the current global object.
/// The managed global store can be stale or intentionally incomplete for these,
/// and folding them to compile-time constants can freeze them to `undefined`.
let private liveHostGlobalNames : Set<string> =
    Set.ofList [
        "document"
        "customElements"
        "navigator"
        "location"
        "history"
        "screen"
        "fetch"
        "localStorage"
        "sessionStorage"
        "requestAnimationFrame"
        "cancelAnimationFrame"
        "matchMedia"
        "getComputedStyle"
    ]

/// Resolve a JS variable name through the block-scope rename map
let private resolveName (ctx: CompileCtx) (name: string) : Ident =
    match Map.tryFind name ctx.Renames with
    | Some freshName -> freshName
    | None -> Id.src name

/// Get current globals from prelude store
let private getPreludeGlobals () : Map<string, int64> =
    Js.Runtime.NetRuntime.getGlobalStore()

let private makeCtx (shapes: ShapeRegistryAdapter) =
    { FreshCounter = ref 0
      DeclaredVars = Set.empty
      Renames = Map.empty
      FunctionScopeVars = Set.empty
      LoopDepth = 0
      BlockNestingInLoop = 0
      Labels = Map.empty
      ForLoopIncr = None
      Functions = ResizeArray()
      GlobalVarNames = Set.empty
      ThisIdent = Id.gen "this"
      GlobalThisIdent = Id.gen "globalThis"
      Globals = getPreludeGlobals()
      AllowGlobalConstFold = true
      PreferBuiltinNamedGet = false
      FuncTableIndices = System.Collections.Generic.Dictionary()
      Shapes = shapes
      AsyncPromiseVar = None
      GeneratorStateVar = None
      FunctionParamCounts = System.Collections.Generic.Dictionary()
      RestParamFunctions = System.Collections.Generic.Dictionary()
      PendingFinallyCalls = []
      IsStrictMode = false }

let private hasUseStrictDirective (stmts: Stmt list) =
    let rec loop xs =
        match xs with
        | SExpr(EString "use strict") :: _ -> true
        | SExpr(EString _) :: rest -> loop rest
        | _ -> false
    loop stmts

let private callThisArg (ctx: CompileCtx) =
    if ctx.IsStrictMode then
        HL.Const(SpecialValues.undefinedValue())
    elif ctx.GeneratorStateVar.IsSome then
        HL.Builtin("load_global_this", [])
    else
        HL.Var ctx.GlobalThisIdent

/// Extend the current local scope with direct let/const bindings without
/// alpha-renaming them. HLUniquify assigns binder identity later.
let private enterDirectLetConstScope (stmts: Stmt list) (ctx: CompileCtx) =
    let letConstNames = collectDirectLetConst stmts |> List.distinct
    let scopedNames = collectDirectScopedNames stmts |> List.distinct
    if scopedNames.IsEmpty then
        ctx, id
    else
        let scopedNameSet = scopedNames |> Set.ofList
        let ctx' =
            { ctx with
                DeclaredVars = Set.union ctx.DeclaredVars scopedNameSet
                FunctionScopeVars = Set.union ctx.FunctionScopeVars scopedNameSet
                GlobalVarNames = Set.difference ctx.GlobalVarNames scopedNameSet }
        let wrap code =
            List.foldBack (fun name acc -> HL.Let([Id.src name], jsUndefined, acc)) letConstNames code
        ctx', wrap

// ============================================================================
// Heap Allocation Helpers
// ============================================================================

module HeapTags =
    let HeapNumber = 0L
    let String = 1L
    let Object = 2L
    let Function = 3L
    let Array = 4L
    /// Magic byte in bits 8-15 of every heap object header.
    /// The GC checks this to reject false-positive stack pointers.
    let HeaderMagic = 0x42L <<< 8  // 0x4200
    let mkHeader (tag: int64) (slotCount: int64) : int64 =
        tag ||| HeaderMagic ||| (slotCount <<< 16)

/// Emit IR for string allocation (bump pointer)
let private emitStringAlloc (ctx: CompileCtx) (str: string) : HL.Expr * HL.Expr list =
    let ptrTmp = fresh ctx "strptr"
    let newPtrTmp = fresh ctx "newptr"
    let numChars = int64 str.Length
    let rawSize = 4L + numChars * 2L
    let size = (rawSize + 7L) &&& ~~~7L
    let header = HeapTags.mkHeader HeapTags.String numChars
    let allocStmts = [
        HL.Set(ptrTmp, HL.AllocPtr)
        HL.Set(fresh ctx "_", HL.Store(W32, HL.Var ptrTmp, HL.Const header))
        HL.Set(newPtrTmp, HL.AllocPtrSet(HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const size])))
    ]
    let charStmts =
        str.ToCharArray()
        |> Array.mapi (fun i ch ->
            let offset = 4L + int64 i * 2L
            HL.Set(fresh ctx "_", HL.Store(W16, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const offset]), HL.Const (int64 (uint16 ch)))))
        |> Array.toList
    (HL.Op(ISub W64, [HL.Var ptrTmp; HL.HeapBase]), allocStmts @ charStmts)

/// Emit IR for heap number allocation
let private emitHeapNumberAlloc (ctx: CompileCtx) (value: float) : HL.Expr * HL.Expr list =
    let ptrTmp = fresh ctx "numptr"
    let newPtrTmp = fresh ctx "newptr"
    let size = 16L
    let valueBits = System.BitConverter.DoubleToInt64Bits(value)
    let header = HeapTags.mkHeader HeapTags.HeapNumber 0L
    let stmts = [
        HL.Set(ptrTmp, HL.AllocPtr)
        HL.Set(fresh ctx "_", HL.Store(W32, HL.Var ptrTmp, HL.Const header))
        HL.Set(fresh ctx "_", HL.Store(W64, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const 4L]), HL.Const valueBits))
        HL.Set(newPtrTmp, HL.AllocPtrSet(HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const size])))
    ]
    (HL.Op(ISub W64, [HL.Var ptrTmp; HL.HeapBase]), stmts)

/// Cache for permanent property name strings (allocated once, never GC'd).
/// Maps property name → heap offset (int64).
let private permStringCache = System.Collections.Generic.Dictionary<string, int64>()
let private traceGetPropStr = false

let private getPropLog fmt =
    Printf.kprintf (fun s -> if traceGetPropStr then eprintfn "%s" s) fmt

/// Get or allocate a permanent heap string for a property name.
/// Returns the heap offset ready for use as an obj_set_prop argument.
let private getPermanentPropString (prop: string) : int64 =
    match permStringCache.TryGetValue(prop) with
    | true, offset ->
        getPropLog "[getPropStr] cache hit '%s' -> offset=%d (0x%X)" prop offset offset
        offset
    | false, _ ->
        let heap = Js.Runtime.Heap.get()
        let ptr = heap.AllocPermanentString(prop)
        let offset = int64 ptr - int64 Js.Value.Tagged.heapBase
        getPropLog "[getPropStr] alloc '%s' ptr=0x%X heapBase=0x%X offset=%d (0x%X)" prop (int64 ptr) (int64 Js.Value.Tagged.heapBase) offset offset
        permStringCache.[prop] <- offset
        offset

/// Emit globalThis assignment for a variable (syncs local → globalThis)
let private emitGlobalVarSet (ctx: CompileCtx) (name: string) : HL.Expr list =
    let nameOffset = getPermanentPropString name
    let tmp = fresh ctx "gs"
    let globalThisObj =
        if ctx.GeneratorStateVar.IsSome then HL.Builtin("load_global_this", [])
        else HL.Var ctx.GlobalThisIdent
    [HL.Set(tmp, HL.Builtin("obj_set_prop",
        [globalThisObj; HL.Const nameOffset; HL.Var (Id.src name)]))]


/// Emit promise allocation for async functions
let private emitPromiseAlloc (ctx: CompileCtx) : HL.Expr * HL.Expr list =
    let ptrTmp = fresh ctx "promptr"
    let newPtrTmp = fresh ctx "newptr"
    let size = 24L
    let headerVal = 2L ||| (4L <<< 16)
    let stmts = [
        HL.Set(ptrTmp, HL.AllocPtr)
        HL.Set(fresh ctx "_", HL.Store(W32, HL.Var ptrTmp, HL.Const headerVal))
        HL.Set(fresh ctx "_", HL.Store(W32, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const 4L]), HL.Const 0L))
        HL.Set(fresh ctx "_", HL.Store(W32, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const 8L]), HL.Const 1L))
        HL.Set(fresh ctx "_", HL.Store(W32, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const 12L]), HL.Const 0L))
        HL.Set(fresh ctx "_", HL.Store(W32, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const 16L]), HL.Const 0L))
        HL.Set(newPtrTmp, HL.AllocPtrSet(HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const size])))
    ]
    (HL.Op(ISub W64, [HL.Var ptrTmp; HL.HeapBase]), stmts)

/// Get or allocate a FuncTable index for a function name (SMI-encoded)
let private getFuncTableSmi (ctx: CompileCtx) (funcName: string) : int64 =
    let idx =
        match ctx.FuncTableIndices.TryGetValue(funcName) with
        | true, i -> i
        | false, _ ->
            let i = Js.Runtime.FuncTable.allocSlot()
            ctx.FuncTableIndices.[funcName] <- i
            i
    (int64 idx <<< 3) ||| 1L

/// Emit rest parameter prologue
let private emitRestParamPrologue (ctx: CompileCtx) (restVarName: Ident) (skipCount: int) : HL.Expr list =
    let rawArgc = fresh ctx "rawArgc"
    let argsBase = fresh ctx "argsBase"
    let smiUserArgc = fresh ctx "smiUserArgc"
    let byteOff = fresh ctx "byteOff"
    let smiIdx = fresh ctx "smiIdx"
    let argVal = fresh ctx "argVal"
    let smiMaxOff = fresh ctx "smiMaxOff"
    let smiSkipDelta = int64 (skipCount * 8)
    let byteOffStart = int64 (skipCount * 8)
    let prologue = [
        HL.Set(rawArgc, HL.Builtin("js_arg_count", []))
        HL.Set(argsBase, HL.Builtin("js_args_base", []))
        HL.Set(smiMaxOff, HL.Op(IOr W64, [HL.Op(IShl W64, [HL.Var rawArgc; HL.Const 3L]); HL.Const 1L]))
        HL.Set(smiUserArgc, if smiSkipDelta > 0L then HL.Op(ISub W64, [HL.Var smiMaxOff; HL.Const smiSkipDelta]) else HL.Var smiMaxOff)
        HL.Set(restVarName, HL.Builtin("arr_alloc", [HL.Var smiUserArgc]))
        HL.Set(byteOff, HL.Const byteOffStart)
        HL.Set(smiIdx, HL.Const 1L)
    ]
    let loopBody = HL.seqList [
        HL.Set(argVal, HL.Load(W64, HL.Op(IAdd W64, [HL.Var argsBase; HL.Var byteOff])))
        HL.Set(fresh ctx "_", HL.Builtin("arr_set", [HL.Var restVarName; HL.Var smiIdx; HL.Var argVal]))
        HL.Set(byteOff, HL.Op(IAdd W64, [HL.Var byteOff; HL.Const 8L]))
        HL.Set(smiIdx, HL.Op(IAdd W64, [HL.Var smiIdx; HL.Const 8L]))
    ]
    let loopCond = HL.JsOp(JsLt, [HL.Var smiIdx; HL.Var smiUserArgc])
    prologue @ [HL.While(loopCond, loopBody)]

// ============================================================================
// Condition Truthiness
// ============================================================================

/// Check if an AST expression produces a tagged boolean
let private isBooleanExpr (expr: Expr) =
    match expr with
    | EBinary(op, _, _) ->
        match op with
        | BinOp.Lt | BinOp.Gt | BinOp.Le | BinOp.Ge
        | BinOp.Eq | BinOp.Ne | BinOp.StrictEq | BinOp.StrictNe
        | BinOp.In | BinOp.InstanceOf -> true
        | _ -> false
    | EUnary(UnaryOp.Not, _) -> true
    | EBool _ -> true
    | _ -> false

/// Wrap a condition with !! for proper JS truthiness (if not already boolean)
let private ensureBoolCond (condExpr: Expr) (c: HL.Expr) =
    if isBooleanExpr condExpr then c
    else HL.Builtin("js_not", [HL.Builtin("js_not", [c])])

// ============================================================================
// Property Access Helpers (ICGet for gets, builtins for sets/creates)
// ============================================================================

/// Resolve forwarding pointers on an object before property access.
/// Relocated arrays (from push/splice) leave forwarding markers (tag=7).
let private emitFollowFwd (ctx: CompileCtx) (obj: HL.Expr) : HL.Expr * HL.Expr list =
    let resolved = fresh ctx "fwd"
    (HL.Var resolved, [HL.Set(resolved, HL.Builtin("follow_fwd", [obj]))])

let private debugNullishGuard (kind: string) (obj: HL.Expr) (detail: string) =
    match System.Environment.GetEnvironmentVariable("JS_DEBUG_NULLISH_GUARDS") with
    | null | "" -> ()
    | _ ->
        eprintfn "[nullish-guard] kind=%s detail=%s obj=%s" kind detail (HL.prettyPrint obj)

let private emitNullishThrow (ctx: CompileCtx) (kind: string) (detail: string) (objTmp: Ident) (objExprText: string) (typeErrorObj: HL.Expr) : HL.Expr =
    match System.Environment.GetEnvironmentVariable("JS_DEBUG_NULLISH_GUARD_THROWS") with
    | null | "" -> HL.Throw(0, [typeErrorObj])
    | _ ->
        let msg = sprintf "[nullish-throw] kind=%s detail=%s obj=%s expr=%s" kind detail (Id.toLabel objTmp) objExprText
        let (msgExpr, msgPre) = emitStringAlloc ctx msg
        let objTypeTmp = fresh ctx "ngt"
        HL.seqList (
            msgPre @
            [HL.Builtin("console_log", [msgExpr])
             HL.Set(objTypeTmp, HL.Builtin("typeof_to_str", [HL.Var objTmp]))
             HL.Builtin("console_log", [HL.Var objTypeTmp])
             HL.Builtin("console_log_val", [HL.Var objTmp])
             HL.Throw(0, [typeErrorObj])])

/// Emit property GET using HL.JsPropGet so baseline can use ICGet.
/// Returns (resultExpr, prefixStmts) where resultExpr is the property value
let private emitPropGet (ctx: CompileCtx) (obj: HL.Expr) (prop: string) : HL.Expr * HL.Expr list =
    debugNullishGuard "named-get" obj prop
    Js.Runtime.StructuredClone.registerPropertyName prop
    let objTmp = fresh ctx "pgo"
    let valTmp = fresh ctx "pgv"
    let tmp = fresh ctx "pgt"
    let isNullish = HL.Op(ICmp(W64, Eq), [HL.Op(IAnd W64, [HL.Var objTmp; HL.Const 0xFFFFFFFFFFFFFFFEL]); HL.Const 2L])
    let typeErrorObj =
        HL.If(HL.Op(ICmp(W64, Eq), [HL.Var objTmp; HL.Const 2L]),
              HL.Load(W64, HL.PtrAdd(HL.CtxPtr, HL.Const 232L)),
              HL.Load(W64, HL.PtrAdd(HL.CtxPtr, HL.Const 240L)))
    let objExprText = HL.prettyPrint obj
    if ctx.PreferBuiltinNamedGet then
        let nameOffset = getPermanentPropString prop
        (HL.Var valTmp,
         [HL.Set(objTmp, obj)
          HL.If(isNullish, (emitNullishThrow ctx "named-get" prop objTmp objExprText typeErrorObj), HL.Const 0L)
          HL.Set(tmp, HL.Builtin("obj_get_by_name", [HL.Var objTmp; HL.Const nameOffset]))
          HL.Set(valTmp,
            HL.If(HL.Op(ICmp(W64, Eq), [HL.Op(IAnd W64, [HL.Var tmp; HL.Const 0xFFFFFFFFL]); HL.Const 0x7L]),
                  HL.Builtin("invoke_accessor_getter", [HL.Const 3L]),
                  HL.Var tmp))])
    else
        (HL.Var valTmp,
         [HL.Set(objTmp, obj)
          HL.If(isNullish, (emitNullishThrow ctx "named-get" prop objTmp objExprText typeErrorObj), HL.Const 0L)
          HL.Set(valTmp, HL.JsPropGet(HL.Var objTmp, prop))])

/// Emit property SET using obj_set_prop builtin
/// Returns prefixStmts (no result value needed — sets are side effects)
/// Checks for setter sentinel (0x7) and invokes accessor setter if detected
let private emitPropSet (ctx: CompileCtx) (obj: HL.Expr) (prop: string) (value: HL.Expr) : HL.Expr list =
    debugNullishGuard "named-set" obj prop
    Js.Runtime.StructuredClone.registerPropertyName prop
    let nameOffset = getPermanentPropString prop
    let objTmp = fresh ctx "pso"
    let tmp = fresh ctx "ps"
    let setterTmp = fresh ctx "pss"
    let isNullish = HL.Op(ICmp(W64, Eq), [HL.Op(IAnd W64, [HL.Var objTmp; HL.Const 0xFFFFFFFFFFFFFFFEL]); HL.Const 2L])
    let typeErrorObj =
        HL.If(HL.Op(ICmp(W64, Eq), [HL.Var objTmp; HL.Const 2L]),
              HL.Load(W64, HL.PtrAdd(HL.CtxPtr, HL.Const 232L)),
              HL.Load(W64, HL.PtrAdd(HL.CtxPtr, HL.Const 240L)))
    let objExprText = HL.prettyPrint obj
    [HL.Set(objTmp, obj)
     HL.If(isNullish, (emitNullishThrow ctx "named-set" prop objTmp objExprText typeErrorObj), HL.Const 0L)
     HL.Set(tmp, HL.Builtin("obj_set_prop", [HL.Var objTmp; HL.Const nameOffset; value]))
     HL.Set(setterTmp,
        HL.If(HL.JsOp(Js.IR.Types.JsStrictEq, [HL.Var tmp; HL.Const 0x7L]),
              HL.Builtin("invoke_accessor_setter", [HL.Const 3L]),
              HL.Const 3L))]

/// Emit key-to-string conversion for dynamic property access.
/// JS semantics: obj[expr] stringifies the key, except for symbols
/// which are converted to internal "@@N" or "@@s<ptr>" keys by to_string.
let private emitKeyToString (ctx: CompileCtx) (key: HL.Expr) : HL.Expr * HL.Expr list =
    let strKey = fresh ctx "skey"
    (HL.Var strKey, [HL.Set(strKey, HL.Builtin("to_string", [key]))])

let private tryLiteralIndexKey (key: HL.Expr) : int64 option =
    match key with
    | HL.Lit(HL.LInt n) when n >= 0L -> Some n
    | HL.Lit(HL.LFloat f) when System.Double.IsFinite(f) && f >= 0.0 && f = System.Math.Truncate(f) -> Some(int64 f)
    | _ -> None

let private tryLiteralIndexExpr (expr: Expr) : int64 option =
    match expr with
    | ENumber n when canBeSmi n && n >= 0.0 && n = System.Math.Truncate(n) -> Some(int64 n)
    | _ -> None

/// Emit dynamic property GET using obj_get_by_name builtin
/// Checks for proxy/accessor sentinel (0x7) and dispatches via invoke_accessor_getter
/// Throws TypeError if obj is null or undefined (matching spec behavior)
let private emitPropGetDyn (ctx: CompileCtx) (obj: HL.Expr) (key: HL.Expr) : HL.Expr * HL.Expr list =
    let objTmp = fresh ctx "dgpo"
    let tmp = fresh ctx "dgp"
    let valTmp = fresh ctx "dgpv"
    // null=2, undefined=3; (val & ~1) == 2 catches both
    let isNullish = HL.Op(ICmp(W64, Eq), [HL.Op(IAnd W64, [HL.Var objTmp; HL.Const 0xFFFFFFFFFFFFFFFEL]); HL.Const 2L])
    // Read pre-built TypeError from context: null→offset 232, undefined→offset 240
    let typeErrorObj =
        HL.If(HL.Op(ICmp(W64, Eq), [HL.Var objTmp; HL.Const 2L]),
              HL.Load(W64, HL.PtrAdd(HL.CtxPtr, HL.Const 232L)),
              HL.Load(W64, HL.PtrAdd(HL.CtxPtr, HL.Const 240L)))
    let objExprText = HL.prettyPrint obj
    match tryLiteralIndexKey key with
    | Some n ->
        debugNullishGuard "dyn-get-index" obj (string n)
        let arrCheck = HL.Builtin("arr_is_array", [HL.Var objTmp])
        let smiIdx = HL.Const ((n <<< 3) ||| 1L)
        let (strKey, keyPre) = emitKeyToString ctx smiIdx
        (HL.Var valTmp,
         keyPre @ [
            HL.Set(objTmp, obj)
            HL.If(isNullish, (emitNullishThrow ctx "dyn-get-index" (string n) objTmp objExprText typeErrorObj), HL.Const 0L)
            HL.Set(tmp,
                HL.If(HL.Op(ICmp(W64, Ne), [arrCheck; HL.Const(SpecialValues.falseValue())]),
                      HL.Builtin("arr_get", [HL.Var objTmp; smiIdx]),
                      HL.Builtin("obj_get_by_name", [HL.Var objTmp; strKey])))
            HL.Set(valTmp,
                HL.If(HL.Op(ICmp(W64, Eq), [HL.Op(IAnd W64, [HL.Var tmp; HL.Const 0xFFFFFFFFL]); HL.Const 0x7L]),
                      HL.Builtin("invoke_accessor_getter", [HL.Const 3L]),
                      HL.Var tmp))
         ])
    | None ->
        debugNullishGuard "dyn-get" obj (HL.prettyPrint key)
        let (strKey, keyPre) = emitKeyToString ctx key
        (HL.Var valTmp, keyPre @
         [HL.Set(objTmp, obj)
          // Throw TypeError if null or undefined
          HL.If(isNullish, (emitNullishThrow ctx "dyn-get" (HL.prettyPrint key) objTmp objExprText typeErrorObj), HL.Const 0L)
          // Normal path
          HL.Set(tmp, HL.Builtin("obj_get_by_name", [HL.Var objTmp; strKey]))
          HL.Set(valTmp,
            HL.If(HL.Op(ICmp(W64, Eq), [HL.Op(IAnd W64, [HL.Var tmp; HL.Const 0xFFFFFFFFL]); HL.Const 0x7L]),
                  HL.Builtin("invoke_accessor_getter", [HL.Const 3L]),
                  HL.Var tmp))])

/// Emit dynamic property SET using obj_set_prop builtin
/// Checks for setter sentinel (0x7) and invokes accessor setter if detected
/// Throws TypeError if obj is null or undefined (matching spec behavior)
let private emitPropSetDyn (ctx: CompileCtx) (obj: HL.Expr) (key: HL.Expr) (value: HL.Expr) : HL.Expr list =
    let objTmp = fresh ctx "dpso"
    let tmp = fresh ctx "dps"
    let setterTmp = fresh ctx "dpss"
    let isNullish = HL.Op(ICmp(W64, Eq), [HL.Op(IAnd W64, [HL.Var objTmp; HL.Const 0xFFFFFFFFFFFFFFFEL]); HL.Const 2L])
    let typeErrorObj =
        HL.If(HL.Op(ICmp(W64, Eq), [HL.Var objTmp; HL.Const 2L]),
              HL.Load(W64, HL.PtrAdd(HL.CtxPtr, HL.Const 232L)),
              HL.Load(W64, HL.PtrAdd(HL.CtxPtr, HL.Const 240L)))
    let objExprText = HL.prettyPrint obj
    match tryLiteralIndexKey key with
    | Some n ->
        debugNullishGuard "dyn-set-index" obj (string n)
        let arrCheck = HL.Builtin("arr_is_array", [HL.Var objTmp])
        let smiIdx = HL.Const ((n <<< 3) ||| 1L)
        let (strKey, keyPre) = emitKeyToString ctx smiIdx
        keyPre @ [
            HL.Set(objTmp, obj)
            HL.If(isNullish, (emitNullishThrow ctx "dyn-set-index" (string n) objTmp objExprText typeErrorObj), HL.Const 0L)
            HL.Set(tmp,
                HL.If(HL.Op(ICmp(W64, Ne), [arrCheck; HL.Const(SpecialValues.falseValue())]),
                      HL.Builtin("arr_set", [HL.Var objTmp; smiIdx; value]),
                      HL.Builtin("obj_set_prop", [HL.Var objTmp; strKey; value])))
            HL.Set(setterTmp, HL.Const 3L)
        ]
    | None ->
        debugNullishGuard "dyn-set" obj (HL.prettyPrint key)
        let (strKey, keyPre) = emitKeyToString ctx key
        keyPre @ [HL.Set(objTmp, obj)
                  HL.If(isNullish, (emitNullishThrow ctx "dyn-set" (HL.prettyPrint key) objTmp objExprText typeErrorObj), HL.Const 0L)
                  HL.Set(tmp, HL.Builtin("obj_set_prop", [HL.Var objTmp; strKey; value]))
                  HL.Set(setterTmp,
                    HL.If(HL.JsOp(Js.IR.Types.JsStrictEq, [HL.Var tmp; HL.Const 0x7L]),
                          HL.Builtin("invoke_accessor_setter", [HL.Const 3L]),
                          HL.Const 3L))]

/// Read a global variable from globalThis via IC
let private emitGlobalVarRead (ctx: CompileCtx) (name: string) : HL.Expr * HL.Expr list =
    let globalThisObj =
        if ctx.GeneratorStateVar.IsSome then HL.Builtin("load_global_this", [])
        else HL.Var ctx.GlobalThisIdent
    let (v, vpre) = emitPropGet ctx globalThisObj name
    (v, vpre)

/// Write a global variable to globalThis via obj_set_prop
let private emitGlobalVarWrite (ctx: CompileCtx) (name: string) (value: HL.Expr) : HL.Expr list =
    let nameOffset = getPermanentPropString name
    let tmp = fresh ctx "gs"
    let globalThisObj =
        if ctx.GeneratorStateVar.IsSome then HL.Builtin("load_global_this", [])
        else HL.Var ctx.GlobalThisIdent
    [HL.Set(tmp, HL.Builtin("obj_set_prop",
        [globalThisObj; HL.Const nameOffset; value]))]

/// Emit new empty object using obj_create_default builtin (gets Object.prototype from ctx)
let private emitNewObject (ctx: CompileCtx) : HL.Expr * HL.Expr list =
    let tmp = fresh ctx "nobj"
    (HL.Var tmp, [HL.Set(tmp, HL.Builtin("obj_create_default", [HL.Const 0L]))])

/// Emit new array with elements using arr_alloc + arr_set builtins
let private emitNewArray (ctx: CompileCtx) (elems: HL.Expr list) : HL.Expr * HL.Expr list =
    let len = List.length elems
    let smiLen = (int64 len <<< 3) ||| 1L
    let arrTmp = fresh ctx "narr"
    let allocCode = [HL.Set(arrTmp, HL.Builtin("arr_alloc", [HL.Const smiLen]))]
    let setCode =
        elems |> List.mapi (fun i elem ->
            let smiIdx = (int64 i <<< 3) ||| 1L
            HL.Set(fresh ctx "_", HL.Builtin("arr_set", [HL.Var arrTmp; HL.Const smiIdx; elem])))
    (HL.Var arrTmp, allocCode @ setCode)

// ============================================================================
// Expression Compilation
// ============================================================================

/// Compile JS expression to HL IR
/// Returns (expr, prefix_stmts) where prefix_stmts must execute before expr
let rec compileExpr (ctx: CompileCtx) (expr: Expr) : HL.Expr * HL.Expr list =
    match expr with
    // --- Literals ---
    | ENumber n ->
        if canBeSmi n then
            let smi = (int64 n <<< 3) ||| Js.Value.Tagged.Tag.Smi
            (HL.Const smi, [])
        else
            emitHeapNumberAlloc ctx n

    | EBool true -> (HL.Const(SpecialValues.trueValue()), [])
    | EBool false -> (HL.Const(SpecialValues.falseValue()), [])
    | ENull -> (HL.Const(SpecialValues.nullValue()), [])
    | EUndefined -> (HL.Const(SpecialValues.undefinedValue()), [])

    | EString str -> emitStringAlloc ctx str

    | EThis -> (HL.Var ctx.ThisIdent, [])

    // --- Variables ---
    | EVar name ->
        // Check block-scope renames first (let/const alpha-renaming)
        match Map.tryFind name ctx.Renames with
        | Some freshName -> (HL.Var freshName, [])
        | None ->
            if name = "globalThis" || name = "window" || name = "self" then
                (HL.Builtin("load_global_this", []), [])
            elif Set.contains name liveHostGlobalNames then
                emitGlobalVarRead ctx name
            else
                match Map.tryFind name ctx.Globals with
                | Some value when ctx.AllowGlobalConstFold
                                   && not (Set.contains name ctx.DeclaredVars)
                                   && isGcStableGlobalConst value ->
                    (HL.Const value, [])
                | _ ->
                    if Set.contains name ctx.FunctionScopeVars || Set.contains name ctx.DeclaredVars then
                        (HL.Var (Id.src name), [])
                    elif Set.contains name ctx.GlobalVarNames then
                        // Global variable: read from globalThis
                        emitGlobalVarRead ctx name
                    else
                        // Free variable: read from globalThis
                        emitGlobalVarRead ctx name

    // --- Binary operators ---
    | EBinary(op, left, right) -> compileBinaryOp ctx op left right

    // --- Unary operators ---
    | EUnary(op, operand) -> compileUnaryOp ctx op operand

    // --- Property access ---
    | EProperty(obj, prop) ->
        let (o, pre) = compileExpr ctx obj
        let oTmp = fresh ctx "po"
        let (v, vpre) = emitPropGet ctx (HL.Var oTmp) prop
        (v, pre @ [HL.Set(oTmp, o)] @ vpre)

    // --- Index access ---
    | EIndex(arr, idx) ->
        let (a, pre1) = compileExpr ctx arr
        let aTmp = fresh ctx "ia"
        match idx with
        | EString s ->
            let (v, vpre) = emitPropGet ctx (HL.Var aTmp) s
            (v, pre1 @ [HL.Set(aTmp, a)] @ vpre)
        | _ ->
            match tryLiteralIndexExpr idx with
            | Some n ->
                let (v, vpre) = emitPropGetDyn ctx (HL.Var aTmp) (HL.Lit(HL.LInt n))
                (v, pre1 @ [HL.Set(aTmp, a)] @ vpre)
            | None ->
                let (i, pre2) = compileExpr ctx idx
                let iTmp = fresh ctx "ii"
                let (v, vpre) = emitPropGetDyn ctx (HL.Var aTmp) (HL.Var iTmp)
                (v, pre1 @ pre2 @ [HL.Set(aTmp, a); HL.Set(iTmp, i)] @ vpre)

    // --- Assignment ---
    | EAssign(target, value) -> compileAssign ctx target value

    // --- Compound assignment ---
    | ECompoundAssign(op, target, value) -> compileCompoundAssign ctx op target value

    // --- Ternary ---
    | ETernary(cond, thenE, elseE) ->
        let (c, pre) = compileExpr ctx cond
        let condE = ensureBoolCond cond c
        let tmp = fresh ctx "tern"
        let (t, tpre) = compileExpr ctx thenE
        let (e, epre) = compileExpr ctx elseE
        (HL.Var tmp, pre @ [HL.Set(tmp,
            HL.If(condE,
                HL.seqList(tpre @ [t]),
                HL.seqList(epre @ [e])))])

    // --- Function calls ---
    | ECall(callee, args) -> compileCall ctx callee args

    // --- New ---
    | ENew(ctor, args) -> compileNew ctx ctor args

    // --- Array literal ---
    | EArray elems ->
        let hasSpread = elems |> List.exists (function ESpread _ -> true | _ -> false)
        if hasSpread then
            // Build array with spread elements
            let arrTmp = fresh ctx "arr"
            let (emptyArr, emptyArrPre) = emitNewArray ctx []
            let mutable pre = emptyArrPre @ [HL.Set(arrTmp, emptyArr)]
            for elem in elems do
                match elem with
                | ESpread inner ->
                    let (e, epre) = compileExpr ctx inner
                    // Spread: convert source to array via Array.from (handles iterables),
                    // then iterate with index/length.
                    let srcTmp = fresh ctx "src"
                    let srcArr = fresh ctx "srcarr"
                    let srcLen = fresh ctx "srclen"
                    let srcVal = fresh ctx "srcval"
                    let srcIdx = fresh ctx "srcidx"
                    let one = HL.Const((1L <<< 3) ||| 1L)
                    // Array.from(src) — converts iterables (Set, Map, generators) to plain arrays
                    let (arrayFromExpr, arrayFromPre) = emitGlobalVarRead ctx "Array"
                    let arrayFromTmp = fresh ctx "arrFrom"
                    let (fromMethod, fromPre) = emitPropGet ctx (HL.Var arrayFromTmp) "from"
                    let fromTmp = fresh ctx "fromFn"
                    let convertedTmp = fresh ctx "converted"
                    let (lenExpr, lenPre) = emitPropGet ctx (HL.Var srcArr) "length"
                    let (valExpr, valPre) = emitPropGetDyn ctx (HL.Var srcArr) (HL.Var srcIdx)
                    pre <- pre @ epre @ [
                        HL.Set(srcTmp, e)
                    ] @ arrayFromPre @ [
                        HL.Set(arrayFromTmp, arrayFromExpr)
                    ] @ fromPre @ [
                        HL.Set(fromTmp, fromMethod)
                        HL.Set(srcArr, HL.Call(HL.Var fromTmp, [HL.Var arrayFromTmp; HL.Var srcTmp]))
                    ] @ lenPre @ [
                        HL.Set(srcLen, lenExpr)
                        HL.Set(srcIdx, HL.Const((0L <<< 3) ||| 1L))
                        HL.Loop(HL.seqList [
                            HL.If(HL.JsOp(JsLt, [HL.Var srcIdx; HL.Var srcLen]),
                                HL.seqList (valPre @ [
                                    HL.Set(srcVal, valExpr)
                                    HL.Set(fresh ctx "_", HL.Builtin("arr_push", [HL.Var arrTmp; HL.Var srcVal]))
                                    HL.Set(srcIdx, HL.JsOp(JsAdd, [HL.Var srcIdx; one]))
                                    HL.Continue 0
                                ]),
                                HL.Break(0, []))
                        ])
                    ]
                | _ ->
                    let (e, epre) = compileExpr ctx elem
                    pre <- pre @ epre @ [HL.Set(fresh ctx "_", HL.Builtin("arr_push", [HL.Var arrTmp; e]))]
            (HL.Var arrTmp, pre)
        else
            let compiledElems = elems |> List.map (compileExpr ctx)
            let pre = compiledElems |> List.collect snd
            let elemExprs = compiledElems |> List.map fst
            let (arr, arrPre) = emitNewArray ctx elemExprs
            (arr, pre @ arrPre)

    // --- Object literal ---
    | EObject props -> compileObjectLiteral ctx props

    // --- Function expression ---
    | EFunction(name, parms, body) -> compileFunctionExpr ctx name parms body false false false
    | EArrowFunction(parms, body) -> compileFunctionExpr ctx None parms body false false true
    | EAsyncFunction(name, parms, body) -> compileFunctionExpr ctx name parms body true false false
    | EGeneratorFunction(name, parms, body) -> compileFunctionExpr ctx name parms body false true false

    // --- Await ---
    | EAwait inner ->
        // Desugar to call __awaitSync(value) which extracts resolved promise values
        let (e, pre) = compileExpr ctx inner
        let (awaitFn, awaitPre) = emitGlobalVarRead ctx "__awaitSync"
        let globalThisObj =
            if ctx.GeneratorStateVar.IsSome then HL.Builtin("load_global_this", [])
            else HL.Var ctx.GlobalThisIdent
        let result = fresh ctx "awaited"
        let callExpr = HL.Call(awaitFn, [globalThisObj; e])
        (HL.Var result, pre @ awaitPre @ [HL.Set(result, callExpr)])

    // --- Yield ---
    | EYield inner ->
        let (e, pre) = compileExpr ctx inner
        let genState = match ctx.GeneratorStateVar with Some gs -> gs | None -> Id.gen "genState"
        (HL.Yield(e, genState), pre)

    | EYieldStar inner ->
        // yield* expr desugars to: iterate inner, yield each value, return final value
        // Implemented directly at HL level to avoid AST re-compilation issues
        let (iterExpr, iterPre) = compileExpr ctx inner
        let genState = match ctx.GeneratorStateVar with Some gs -> gs | None -> Id.gen "genState"
        let iterVar = fresh ctx "ysi"
        let ysVal = fresh ctx "ysv"
        let nextMethodVar = fresh ctx "ysm"
        let resVar = fresh ctx "ysr"
        let doneVar = fresh ctx "ysd"
        let valVar = fresh ctx "ysval"
        let yieldTmp = fresh ctx "ysy"
        // Get .next method from iterator
        let (nextExpr, nextPre) = emitPropGet ctx (HL.Var iterVar) "next"
        // Get .done from result
        let (doneExpr, donePre) = emitPropGet ctx (HL.Var resVar) "done"
        // Get .value from result
        let (valExpr, valPre) = emitPropGet ctx (HL.Var resVar) "value"
        // Get .value for yield (need a separate read since valVar is used for break path)
        let (yieldValExpr, yieldValPre) = emitPropGet ctx (HL.Var resVar) "value"
        let loopBody = HL.seqList (
            // res = iter.next()
            [HL.Set(resVar, HL.Call(HL.Var nextMethodVar, [HL.Var iterVar]))]
            // done = res.done
            @ donePre @ [HL.Set(doneVar, doneExpr)]
            // if (done) { ysVal = res.value; break; } else { yield res.value; }
            @ [HL.If(HL.Var doneVar,
                HL.seqList (valPre @ [HL.Set(ysVal, valExpr); HL.Break(0, [])]),
                HL.seqList (yieldValPre @ [HL.Set(yieldTmp, HL.Yield(yieldValExpr, genState)); HL.Continue 0]))])
        (HL.Var ysVal,
         iterPre @ [HL.Set(iterVar, iterExpr)]
         @ [HL.Set(ysVal, jsUndefined)]
         @ nextPre @ [HL.Set(nextMethodVar, nextExpr)]
         @ [HL.Loop(loopBody)])

    // --- Template literal ---
    | ETemplateLiteral(parts, exprs) -> compileTemplateLiteral ctx parts exprs

    // --- Spread ---
    | ESpread e ->
        // Spread as standalone expression: just compile the inner value
        // The spread semantics are handled by the containing context (array/call)
        compileExpr ctx e

    // --- Comma ---
    | EComma exprs ->
        match exprs with
        | [] -> (jsUndefined, [])
        | [single] -> compileExpr ctx single
        | _ ->
            let allButLast = exprs |> List.take (exprs.Length - 1)
            let lastExpr = List.last exprs
            let preParts = allButLast |> List.collect (fun e ->
                let (v, pre) = compileExpr ctx e
                pre @ [v])
            let (last, lastPre) = compileExpr ctx lastExpr
            (last, preParts @ lastPre)

    // --- Regex ---
    | ERegex(pattern, flags) ->
        let (patExpr, pre1) = emitStringAlloc ctx pattern
        let (flagsExpr, pre2) = emitStringAlloc ctx flags
        let patTmp = fresh ctx "rpat"
        let flagsTmp = fresh ctx "rflags"
        (HL.Builtin("regex_compile", [HL.Var patTmp; HL.Var flagsTmp]),
         pre1 @ pre2 @ [HL.Set(patTmp, patExpr); HL.Set(flagsTmp, flagsExpr)])

    // --- Builtin call (prelude $ syntax) ---
    | EBuiltinCall("this_arg", []) ->
        // $this_arg() → read __this from calling convention
        (HL.Var ctx.ThisIdent, [])

    | EBuiltinCall("obj_get_by_name", [obj; key]) ->
        let (o, opre) = compileExpr ctx obj
        let (k, kpre) = compileExpr ctx key
        let objTmp = fresh ctx "bgo"
        let keyTmp = fresh ctx "bgk"
        let (vExpr, vPre) = emitPropGetDyn ctx (HL.Var objTmp) (HL.Var keyTmp)
        let valTmp = fresh ctx "bgv"
        (HL.Var valTmp, opre @ kpre @ [
            HL.Set(objTmp, o)
            HL.Set(keyTmp, k)
        ] @ vPre @ [
            HL.Set(valTmp, vExpr)
        ])

    | EBuiltinCall("obj_set_prop", [obj; key; value]) ->
        let (o, opre) = compileExpr ctx obj
        let (k, kpre) = compileExpr ctx key
        let (v, vpre) = compileExpr ctx value
        let objTmp = fresh ctx "bso"
        let keyTmp = fresh ctx "bsk"
        let valTmp = fresh ctx "bsv"
        let setPre = emitPropSetDyn ctx (HL.Var objTmp) (HL.Var keyTmp) (HL.Var valTmp)
        (HL.Var valTmp, opre @ kpre @ vpre @ [
            HL.Set(objTmp, o)
            HL.Set(keyTmp, k)
            HL.Set(valTmp, v)
        ] @ setPre)

    | EBuiltinCall("obj_get_prop_flags", [obj; key]) ->
        let (o, opre) = compileExpr ctx obj
        let (k, kpre) = compileExpr ctx key
        let objTmp = fresh ctx "bgfo"
        let keyTmp = fresh ctx "bgfk"
        let flagsTmp = fresh ctx "bgff"
        let (strKey, keyStrPre) = emitKeyToString ctx (HL.Var keyTmp)
        let flagsExpr = HL.Builtin("obj_get_prop_flags", [HL.Var objTmp; strKey])
        (HL.Var flagsTmp, opre @ kpre @ [
            HL.Set(objTmp, o)
            HL.Set(keyTmp, k)
        ] @ keyStrPre @ [
            HL.Set(flagsTmp, flagsExpr)
        ])

    | EBuiltinCall("obj_set_prop_flags", [obj; key; flags]) ->
        let (o, opre) = compileExpr ctx obj
        let (k, kpre) = compileExpr ctx key
        let (f, fpre) = compileExpr ctx flags
        let objTmp = fresh ctx "bsfo"
        let keyTmp = fresh ctx "bsfk"
        let flagsTmp = fresh ctx "bsff"
        let trashTmp = fresh ctx "bsfr"
        let (strKey, keyStrPre) = emitKeyToString ctx (HL.Var keyTmp)
        (HL.Var trashTmp, opre @ kpre @ fpre @ [
            HL.Set(objTmp, o)
            HL.Set(keyTmp, k)
            HL.Set(flagsTmp, f)
        ] @ keyStrPre @ [
            HL.Set(trashTmp, HL.Builtin("obj_set_prop_flags", [HL.Var objTmp; strKey; HL.Var flagsTmp]))
        ])

    | EBuiltinCall(name, args) ->
        let compiledArgs = args |> List.map (compileExpr ctx)
        let pre = compiledArgs |> List.collect snd
        let argExprs = compiledArgs |> List.map fst
        (HL.Builtin(name, argExprs), pre)

    | EPrivateSymbol id ->
        let ident =
            match privateSymbolIdents.TryGetValue(id) with
            | true, existing -> existing
            | false, _ ->
                // Lazily create ident — may be referenced before SPrivateSymbolDecl runs (hoisting)
                let newIdent = fresh ctx "ps"
                privateSymbolIdents.[id] <- newIdent
                newIdent
        (HL.Var ident, [])

// ============================================================================
// Binary Operator Compilation
// ============================================================================

and private compileBinaryOp (ctx: CompileCtx) (op: BinOp) (left: Expr) (right: Expr) : HL.Expr * HL.Expr list =
    let compileSimple jsOp =
        let (l, lpre) = compileExpr ctx left
        let (r, rpre) = compileExpr ctx right
        (HL.JsOp(jsOp, [l; r]), lpre @ rpre)
    let compileBuiltin name =
        let (l, lpre) = compileExpr ctx left
        let (r, rpre) = compileExpr ctx right
        (HL.Builtin(name, [l; r]), lpre @ rpre)
    match op with
    // Short-circuit operators
    | BinOp.And ->
        let (l, lpre) = compileExpr ctx left
        let tmp = fresh ctx "and"
        let (r, rpre) = compileExpr ctx right
        let boolL = ensureBoolCond left l
        (HL.Var tmp, lpre @ [HL.Set(tmp, l); HL.If(boolL, HL.seqList(rpre @ [HL.Set(tmp, r)]), HL.seqList [])])
    | BinOp.Or ->
        let (l, lpre) = compileExpr ctx left
        let tmp = fresh ctx "or"
        let (r, rpre) = compileExpr ctx right
        let boolL = ensureBoolCond left l
        (HL.Var tmp, lpre @ [HL.Set(tmp, l); HL.If(boolL, HL.seqList [], HL.seqList(rpre @ [HL.Set(tmp, r)]))])
    | BinOp.NullCoalesce ->
        let (l, lpre) = compileExpr ctx left
        let tmp = fresh ctx "nc"
        let (r, rpre) = compileExpr ctx right
        // Check: tmp === null || tmp === undefined
        let isNull = HL.JsOp(JsStrictEq, [HL.Var tmp; HL.Const(SpecialValues.nullValue())])
        let isUndef = HL.JsOp(JsStrictEq, [HL.Var tmp; HL.Const(SpecialValues.undefinedValue())])
        let isNullish = HL.JsOp(JsOr, [isNull; isUndef])
        (HL.Var tmp, lpre @ [HL.Set(tmp, l); HL.If(isNullish, HL.seqList(rpre @ [HL.Set(tmp, r)]), HL.seqList [])])
    // Arithmetic
    | BinOp.Add -> compileSimple JsAdd
    | BinOp.Sub -> compileSimple JsSub
    | BinOp.Mul -> compileSimple JsMul
    | BinOp.Div -> compileSimple JsDiv
    | BinOp.Mod -> compileSimple JsMod
    | BinOp.Exp -> compileBuiltin "math_pow"
    // Comparisons
    | BinOp.Lt -> compileSimple JsLt
    | BinOp.Gt -> compileSimple JsGt
    | BinOp.Le -> compileSimple JsLe
    | BinOp.Ge -> compileSimple JsGe
    | BinOp.Eq -> compileSimple JsEq
    | BinOp.Ne -> compileSimple JsNe
    | BinOp.StrictEq -> compileSimple JsStrictEq
    | BinOp.StrictNe -> compileSimple JsStrictNe
    // Bitwise — call runtime builtins that handle both SMI and float operands
    | BinOp.BitAnd ->
        let (l, lpre) = compileExpr ctx left
        let (r, rpre) = compileExpr ctx right
        (HL.Builtin("js_bitand", [l; r]), lpre @ rpre)
    | BinOp.BitOr ->
        let (l, lpre) = compileExpr ctx left
        let (r, rpre) = compileExpr ctx right
        (HL.Builtin("js_bitor", [l; r]), lpre @ rpre)
    | BinOp.BitXor ->
        let (l, lpre) = compileExpr ctx left
        let (r, rpre) = compileExpr ctx right
        (HL.Builtin("js_bitxor", [l; r]), lpre @ rpre)
    | BinOp.Shl ->
        let (l, lpre) = compileExpr ctx left
        let (r, rpre) = compileExpr ctx right
        (HL.Builtin("js_shl", [l; r]), lpre @ rpre)
    | BinOp.Shr ->
        let (l, lpre) = compileExpr ctx left
        let (r, rpre) = compileExpr ctx right
        (HL.Builtin("js_shr", [l; r]), lpre @ rpre)
    | BinOp.UShr ->
        let (l, lpre) = compileExpr ctx left
        let (r, rpre) = compileExpr ctx right
        (HL.Builtin("js_ushr", [l; r]), lpre @ rpre)
    // In: "prop" in obj → check if property exists
    // Three-step: 1) Proxy has trap check
    //             2) obj_get_prop_flags for own shape props
    //             3) IC-based property get fallback (handles array indices + prototype chain)
    | BinOp.In ->
        let (l, lpre) = compileExpr ctx left
        let (r, rpre) = compileExpr ctx right
        let objTmp = fresh ctx "inobj"
        let resTmp = fresh ctx "inres"
        let (strKey, keyPre) = emitKeyToString ctx l
        // Check for Proxy has trap first
        let proxyCheckTmp = fresh ctx "proxyIn"
        let proxyCheckExpr = HL.Builtin("proxy_check_in", [HL.Var objTmp; strKey])
        let proxyHasResultTmp = fresh ctx "proxyHasR"
        let proxyPath = HL.seqList [
            HL.Set(proxyHasResultTmp, HL.Builtin("invoke_accessor_getter", [HL.Const 3L]))
            HL.Set(resTmp, HL.JsOp(JsNot, [HL.JsOp(JsNot, [HL.Var proxyHasResultTmp])]))
        ]
        // Normal path: check own props first, then use IC get for array indices + proto chain
        let flagsTmp = fresh ctx "inflags"
        let notFoundSmi = int64 ((-1 <<< 3) ||| 1) // Smi(-1) = -7
        let flagsExpr = HL.Builtin("obj_get_prop_flags", [HL.Var objTmp; strKey])
        let isOwn = HL.Op(ICmp(W64, Ne), [HL.Var flagsTmp; HL.Const notFoundSmi])
        // Fallback: IC-based get handles array indices and proto chain
        let valTmp = fresh ctx "inval"
        let (getExpr, getPre) = emitPropGetDyn ctx (HL.Var objTmp) l
        let deletedSentinel = Js.Value.Tagged.Tag.Reserved2
        let isDeleted = HL.Op(ICmp(W64, Eq), [HL.Op(IAnd W64, [HL.Var valTmp; HL.Const 0xFFFFFFFFL]); HL.Const deletedSentinel])
        let isUndef = HL.Op(ICmp(W64, Eq), [HL.Var valTmp; HL.Const(SpecialValues.undefinedValue())])
        // Fallback: IC-based get handles array indices and proto chain.
        // Note: undefined values in arrays (from holes or explicit) are treated as "not found"
        // by this fallback — an acceptable trade-off since proper hole tracking isn't implemented.
        let protoResult = HL.If(isDeleted, HL.Const(SpecialValues.falseValue()),
                            HL.If(isUndef, HL.Const(SpecialValues.falseValue()), HL.Const(SpecialValues.trueValue())))
        let normalPath = HL.If(isOwn, HL.Set(resTmp, HL.Const(SpecialValues.trueValue())),
                              HL.seqList (getPre @ [HL.Set(valTmp, getExpr); HL.Set(resTmp, protoResult)]))
        let isSentinel = HL.Op(ICmp(W64, Eq), [HL.Op(IAnd W64, [HL.Var proxyCheckTmp; HL.Const 0xFFFFFFFFL]); HL.Const 0x7L])
        let fullCheck = HL.If(isSentinel, proxyPath,
                            HL.seqList [HL.Set(flagsTmp, flagsExpr); normalPath])
        (HL.Var resTmp, lpre @ rpre @ [HL.Set(objTmp, r)] @ keyPre @
            [HL.Set(resTmp, HL.Const(SpecialValues.falseValue()))
             HL.Set(proxyCheckTmp, proxyCheckExpr)
             fullCheck])
    | BinOp.InstanceOf ->
        let (l, lpre) = compileExpr ctx left
        let (r, rpre) = compileExpr ctx right
        let instofFnTmp = fresh ctx "iinstof_fn"
        let resultTmp = fresh ctx "iinstof_res"
        let helperKey = getPermanentPropString "__js_instanceof"
        let globalThisObj =
            if ctx.GeneratorStateVar.IsSome then HL.Builtin("load_global_this", [])
            else HL.Var ctx.GlobalThisIdent
        let helperExpr = HL.Builtin("obj_get_by_name", [globalThisObj; HL.Const helperKey])
        (HL.Var resultTmp,
         lpre @ rpre @
         [ HL.Set(instofFnTmp, helperExpr)
           HL.Set(resultTmp, HL.Call(HL.Var instofFnTmp, [globalThisObj; l; r]))
         ])

// ============================================================================
// Unary Operator Compilation
// ============================================================================

and private compileUnaryOp (ctx: CompileCtx) (op: UnaryOp) (operand: Expr) : HL.Expr * HL.Expr list =
    match op with
    | Neg ->
        let (e, pre) = compileExpr ctx operand
        // Coerce to number first (handles strings, booleans, etc.), then negate
        let tmp = fresh ctx "neg_num"
        let coerced = HL.Let([tmp], HL.Builtin("to_number", [e]), HL.JsOp(JsNeg, [HL.Var tmp]))
        (coerced, pre)
    | Pos ->
        // Compile +x as a call to Number(x) which handles valueOf via __toNumber
        compileExpr ctx (ECall(EVar "Number", [operand]))
    | Not ->
        let (e, pre) = compileExpr ctx operand
        (HL.Builtin("js_not", [e]), pre)
    | TypeOf ->
        let (e, pre) = compileExpr ctx operand
        (HL.Builtin("typeof_to_str", [e]), pre)
    | BitNot ->
        let (e, pre) = compileExpr ctx operand
        (HL.Builtin("js_bitnot", [e]), pre)
    | Void ->
        let (e, pre) = compileExpr ctx operand
        (jsUndefined, pre @ [e])
    | Delete ->
        // Use Reserved2 tag (0b111 = 7) as deleted sentinel — distinct from undefined
        let deletedSentinel = Js.Value.Tagged.Tag.Reserved2
        // TEMPORARY: simplified delete that avoids uninitialized variable warnings
        // TODO: fix the full delete implementation's variable scoping
        match operand with
        | EProperty(obj, prop) ->
            let (o, pre) = compileExpr ctx obj
            let nameOffset = getPermanentPropString prop
            let flagsTmp = fresh ctx "dflg"
            let resultTmp = fresh ctx "delr"
            let trash1 = fresh ctx "_"
            let trash2 = fresh ctx "_"
            let smiNegOne = int64 ((-1 <<< 3) ||| 1)
            let configurableBitSmi = 32L
            (HL.Var resultTmp,
             pre @ [
                HL.Set(resultTmp, HL.Const(SpecialValues.falseValue()));
                HL.Set(trash1, HL.Const 0L);
                HL.Set(trash2, HL.Const 0L);
                HL.Set(flagsTmp, HL.Builtin("obj_get_prop_flags", [o; HL.Const nameOffset]));
                HL.If(HL.Op(ICmp(W64, Eq), [HL.Var flagsTmp; HL.Const smiNegOne]),
                    HL.Set(resultTmp, HL.Const(SpecialValues.trueValue())),
                    HL.If(HL.Op(ICmp(W64, Ne), [HL.Op(IAnd W64, [HL.Var flagsTmp; HL.Const configurableBitSmi]); HL.Const 0L]),
                        HL.seqList [
                            HL.Set(trash1, HL.Builtin("obj_set_prop_flags", [o; HL.Const nameOffset; HL.Const(int64 ((7 <<< 3) ||| 1))]));
                            HL.Set(trash2, HL.Builtin("obj_set_prop", [o; HL.Const nameOffset; HL.Const deletedSentinel]));
                            HL.Set(resultTmp, HL.Const(SpecialValues.trueValue()))],
                        HL.Set(resultTmp, HL.Const(SpecialValues.falseValue()))))
             ])
        | EIndex(obj, idx) ->
            let (o, pre1) = compileExpr ctx obj
            let (i, pre2) = compileExpr ctx idx
            let objTmp = fresh ctx "delobj"
            let idxTmp = fresh ctx "delidx"
            let resultTmp = fresh ctx "delr"
            let flagsTmp = fresh ctx "dflg"
            let trash1 = fresh ctx "_"
            let trash2 = fresh ctx "_"
            let trash3 = fresh ctx "_"
            let smiNegOne = int64 ((-1 <<< 3) ||| 1)
            let configurableBitSmi = 32L
            let (strKey, keyPre) = emitKeyToString ctx i
            // Convert strKey to a pre-computed tmp so it's not inside the If
            let strKeyTmp = fresh ctx "dsk"
            let isArr = HL.Builtin("arr_is_array", [HL.Var objTmp])
            let isSmi = HL.Op(ICmp(W64, Eq), [HL.Op(IAnd W64, [HL.Var idxTmp; HL.Const 7L]); HL.Const 1L])
            let arrDelete = HL.seqList [
                HL.Set(trash1, HL.Builtin("arr_set", [HL.Var objTmp; HL.Var idxTmp; HL.Const deletedSentinel]));
                HL.Set(resultTmp, HL.Const(SpecialValues.trueValue()))
            ]
            let doDelete =
                HL.seqList [
                    HL.Set(flagsTmp, HL.Builtin("obj_get_prop_flags", [HL.Var objTmp; HL.Var strKeyTmp]));
                    HL.If(HL.Op(ICmp(W64, Eq), [HL.Var flagsTmp; HL.Const smiNegOne]),
                        HL.Set(resultTmp, HL.Const(SpecialValues.trueValue())),
                        HL.If(HL.Op(ICmp(W64, Ne), [HL.Op(IAnd W64, [HL.Var flagsTmp; HL.Const configurableBitSmi]); HL.Const 0L]),
                            HL.seqList [
                                HL.Set(trash2, HL.Builtin("obj_set_prop_flags", [HL.Var objTmp; HL.Var strKeyTmp; HL.Const(int64 ((7 <<< 3) ||| 1))]));
                                HL.Set(trash3, HL.Builtin("obj_set_prop", [HL.Var objTmp; HL.Var strKeyTmp; HL.Const deletedSentinel]));
                                HL.Set(resultTmp, HL.Const(SpecialValues.trueValue()))],
                            HL.Set(resultTmp, HL.Const(SpecialValues.falseValue()))))
                ]
            (HL.Var resultTmp,
             pre1 @ pre2 @ [
                HL.Set(objTmp, o)
                HL.Set(idxTmp, i)
                HL.Set(resultTmp, HL.Const(SpecialValues.falseValue()))
                HL.Set(flagsTmp, HL.Const 0L)
                HL.Set(trash1, HL.Const 0L)
                HL.Set(trash2, HL.Const 0L)
                HL.Set(trash3, HL.Const 0L)
             ] @ keyPre @ [
                HL.Set(strKeyTmp, strKey)
                HL.If(HL.Op(ICmp(W64, Ne), [isArr; HL.Const(SpecialValues.falseValue())]),
                    HL.If(isSmi, arrDelete, doDelete),
                    doDelete)
             ])
        | _ ->
            let (_, pre) = compileExpr ctx operand
            (HL.Const(SpecialValues.trueValue()), pre)

    // Pre/Post increment/decrement
    | PreInc -> compilePrePostIncDec ctx operand true true
    | PreDec -> compilePrePostIncDec ctx operand true false
    | PostInc -> compilePrePostIncDec ctx operand false true
    | PostDec -> compilePrePostIncDec ctx operand false false

/// Compile pre/post increment/decrement
and private compilePrePostIncDec (ctx: CompileCtx) (operand: Expr) (isPre: bool) (isInc: bool) : HL.Expr * HL.Expr list =
    let one = HL.Const((1L <<< 3) ||| 1L) // Smi 1
    let jsOp = if isInc then JsAdd else JsSub
    // Helper: convert value to number and apply ++/-- arithmetic
    // JS spec requires ToNumeric() before increment/decrement, so we call to_number
    // to avoid JsAdd doing string concatenation on string operands
    let emitIncDec oldVal newVal =
        let numVal = fresh ctx "num"
        [HL.Set(numVal, HL.Builtin("to_number", [HL.Var oldVal]))
         HL.Set(newVal, HL.JsOp(jsOp, [HL.Var numVal; one]))]
    match operand with
    | EVar name ->
        match Map.tryFind name ctx.Renames with
        | Some freshName ->
            let oldVal = fresh ctx "old"
            let newVal = fresh ctx "new"
            let pre =
                [HL.Set(oldVal, HL.Var freshName)]
                @ emitIncDec oldVal newVal
                @ [HL.Set(freshName, HL.Var newVal)]
            if isPre then (HL.Var newVal, pre)
            else (HL.Var oldVal, pre)
        | None ->
            let isGlobalLike =
                Set.contains name ctx.GlobalVarNames || not (Set.contains name ctx.DeclaredVars)
            if isGlobalLike then
                let oldVal = fresh ctx "old"
                let newVal = fresh ctx "new"
                let (readExpr, readPre) = emitGlobalVarRead ctx name
                let writePre = emitGlobalVarWrite ctx name (HL.Var newVal)
                let pre =
                    readPre @ [HL.Set(oldVal, readExpr)] @ emitIncDec oldVal newVal @ writePre
                if isPre then (HL.Var newVal, pre)
                else (HL.Var oldVal, pre)
            else
                let oldVal = fresh ctx "old"
                let newVal = fresh ctx "new"
                let srcName = Id.src name
                let pre =
                    [HL.Set(oldVal, HL.Var srcName)]
                    @ emitIncDec oldVal newVal
                    @ [HL.Set(srcName, HL.Var newVal)]
                if isPre then (HL.Var newVal, pre)
                else (HL.Var oldVal, pre)
    | EProperty(obj, prop) ->
        let (o, opre) = compileExpr ctx obj
        let objTmp = fresh ctx "obj"
        let oldVal = fresh ctx "old"
        let newVal = fresh ctx "new"
        let (getExpr, getPre) = emitPropGet ctx (HL.Var objTmp) prop
        let setPre = emitPropSet ctx (HL.Var objTmp) prop (HL.Var newVal)
        let pre =
            opre
            @ [HL.Set(objTmp, o)]
            @ getPre
            @ [HL.Set(oldVal, getExpr)]
            @ emitIncDec oldVal newVal
            @ setPre
        if isPre then (HL.Var newVal, pre)
        else (HL.Var oldVal, pre)
    | EIndex(arr, idx) ->
        let (a, apre) = compileExpr ctx arr
        let (i, ipre) = compileExpr ctx idx
        let arrTmp = fresh ctx "arr"
        let idxTmp = fresh ctx "idx"
        let oldVal = fresh ctx "old"
        let newVal = fresh ctx "new"
        let (getExpr, getPre) = emitPropGetDyn ctx (HL.Var arrTmp) (HL.Var idxTmp)
        let setPre = emitPropSetDyn ctx (HL.Var arrTmp) (HL.Var idxTmp) (HL.Var newVal)
        let pre =
            apre @ ipre
            @ [HL.Set(arrTmp, a); HL.Set(idxTmp, i)]
            @ getPre
            @ [HL.Set(oldVal, getExpr)]
            @ emitIncDec oldVal newVal
            @ setPre
        if isPre then (HL.Var newVal, pre)
        else (HL.Var oldVal, pre)
    | _ ->
        let (e, pre) = compileExpr ctx operand
        (HL.JsOp(jsOp, [e; one]), pre)

// ============================================================================
// Assignment Compilation
// ============================================================================

and private compileAssign (ctx: CompileCtx) (target: Expr) (value: Expr) : HL.Expr * HL.Expr list =
    match target with
    // Nested indexed assignment a[i][j] = v:
    // Lower explicitly to avoid composing nested EIndex read/write temporaries via compileExpr,
    // which can corrupt dynamic writes in hot nested-loop patterns.
    | EIndex(EIndex(baseArr, baseIdx), idx) ->
        let (b, bpre) = compileExpr ctx baseArr
        let (bi, bipre) = compileExpr ctx baseIdx
        let (i, ipre) = compileExpr ctx idx
        let (v, vpre) = compileExpr ctx value
        let bTmp = fresh ctx "ba"
        let biTmp = fresh ctx "bi"
        let innerTmp = fresh ctx "inner"
        let iTmp = fresh ctx "si"
        let tmp = fresh ctx "setv"
        let (innerExpr, innerPre) = emitPropGetDyn ctx (HL.Var bTmp) (HL.Var biTmp)
        let setPre = emitPropSetDyn ctx (HL.Var innerTmp) (HL.Var iTmp) (HL.Var tmp)
        (HL.Var tmp,
            bpre @ bipre @ ipre @ vpre @
            [HL.Set(bTmp, b); HL.Set(biTmp, bi)] @
            innerPre @
            [HL.Set(innerTmp, innerExpr); HL.Set(iTmp, i); HL.Set(tmp, v)] @
            setPre)
    | EVar name ->
        let (v, pre) = compileExpr ctx value
        // Check block-scope renames first
        match Map.tryFind name ctx.Renames with
        | Some freshName ->
            (HL.Var freshName, pre @ [HL.Set(freshName, v)])
        | None ->
        if Set.contains name ctx.GlobalVarNames then
            // Global variable: write through globalThis
            let tmp = fresh ctx "gsv"
            (HL.Var tmp, pre @ [HL.Set(tmp, v)] @ emitGlobalVarWrite ctx name (HL.Var tmp))
        elif not (Set.contains name ctx.DeclaredVars) then
            // Free variable: write through globalThis (consistent with reads)
            let tmp = fresh ctx "gsv"
            (HL.Var tmp, pre @ [HL.Set(tmp, v)] @ emitGlobalVarWrite ctx name (HL.Var tmp))
        else
            let srcName = Id.src name
            (HL.Var srcName, pre @ [HL.Set(srcName, v)])
    | EProperty(obj, prop) ->
        let (o, pre1) = compileExpr ctx obj
        let (v, pre2) = compileExpr ctx value
        let oTmp = fresh ctx "so"
        let tmp = fresh ctx "setv"
        let setPre = emitPropSet ctx (HL.Var oTmp) prop (HL.Var tmp)
        (HL.Var tmp, pre1 @ pre2 @ [HL.Set(oTmp, o); HL.Set(tmp, v)] @ setPre)
    | EIndex(arr, idx) ->
        let (a, pre1) = compileExpr ctx arr
        let (i, pre2) = compileExpr ctx idx
        let (v, pre3) = compileExpr ctx value
        let tmp = fresh ctx "setv"
        let aTmp = fresh ctx "sa"
        let iTmp = fresh ctx "si"
        let setPre = emitPropSetDyn ctx (HL.Var aTmp) (HL.Var iTmp) (HL.Var tmp)
        (HL.Var tmp, pre1 @ pre2 @ pre3 @ [HL.Set(aTmp, a); HL.Set(iTmp, i); HL.Set(tmp, v)] @ setPre)
    | _ ->
        // Destructuring or other pattern — just compile value
        compileExpr ctx value

// ============================================================================
// Compound Assignment
// ============================================================================

and private compileCompoundAssign (ctx: CompileCtx) (op: CompoundOp) (target: Expr) (value: Expr) : HL.Expr * HL.Expr list =
    let binOp = compoundToBinOp op
    match target with
    | EVar name ->
        let (rhs, rpre) = compileExpr ctx value
        let oldVal = fresh ctx "old"
        let newVal = fresh ctx "new"
        match Map.tryFind name ctx.Renames with
        | Some freshName ->
            let (opExpr, opPre) = compileBinaryOpDirect ctx binOp (HL.Var oldVal) rhs
            (HL.Var newVal, rpre @ [HL.Set(oldVal, HL.Var freshName)] @ opPre @ [HL.Set(newVal, opExpr); HL.Set(freshName, HL.Var newVal)])
        | None ->
            let isGlobalLike =
                Set.contains name ctx.GlobalVarNames || not (Set.contains name ctx.DeclaredVars)
            if isGlobalLike then
                // Global variable or undeclared/free variable: read/write through globalThis
                let (readExpr, readPre) = emitGlobalVarRead ctx name
                let (opExpr, opPre) = compileBinaryOpDirect ctx binOp (HL.Var oldVal) rhs
                (HL.Var newVal, rpre @ readPre @ [HL.Set(oldVal, readExpr)] @ opPre @ [HL.Set(newVal, opExpr)] @ emitGlobalVarWrite ctx name (HL.Var newVal))
            else
                let srcName = Id.src name
                let (opExpr, opPre) = compileBinaryOpDirect ctx binOp (HL.Var oldVal) rhs
                (HL.Var newVal, rpre @ [HL.Set(oldVal, HL.Var srcName)] @ opPre @ [HL.Set(newVal, opExpr); HL.Set(srcName, HL.Var newVal)])

    | EProperty(obj, prop) ->
        let (o, pre1) = compileExpr ctx obj
        let (v, pre2) = compileExpr ctx value
        let objTmp = fresh ctx "obj"
        let oldVal = fresh ctx "old"
        let newVal = fresh ctx "new"
        let (getExpr, getPre) = emitPropGet ctx (HL.Var objTmp) prop
        let setPre = emitPropSet ctx (HL.Var objTmp) prop (HL.Var newVal)
        let (opExpr, opPre) = compileBinaryOpDirect ctx binOp (HL.Var oldVal) v
        (HL.Var newVal, pre1 @ pre2 @ [
            HL.Set(objTmp, o)
        ] @ getPre @ [
            HL.Set(oldVal, getExpr)
        ] @ opPre @ [
            HL.Set(newVal, opExpr)
        ] @ setPre)

    | EIndex(arr, idx) ->
        let (a, pre1) = compileExpr ctx arr
        let (i, pre2) = compileExpr ctx idx
        let (v, pre3) = compileExpr ctx value
        let arrTmp = fresh ctx "arr"
        let idxTmp = fresh ctx "idx"
        let oldVal = fresh ctx "old"
        let newVal = fresh ctx "new"
        let (getExpr, getPre) = emitPropGetDyn ctx (HL.Var arrTmp) (HL.Var idxTmp)
        let setPre = emitPropSetDyn ctx (HL.Var arrTmp) (HL.Var idxTmp) (HL.Var newVal)
        let (opExpr, opPre) = compileBinaryOpDirect ctx binOp (HL.Var oldVal) v
        (HL.Var newVal, pre1 @ pre2 @ pre3 @ [
            HL.Set(arrTmp, a)
            HL.Set(idxTmp, i)
        ] @ getPre @ [
            HL.Set(oldVal, getExpr)
        ] @ opPre @ [
            HL.Set(newVal, opExpr)
        ] @ setPre)

    | _ -> compileExpr ctx value

/// Convert CompoundOp to BinOp
and private compoundToBinOp (op: CompoundOp) : BinOp =
    match op with
    | AddAssign -> BinOp.Add | SubAssign -> BinOp.Sub | MulAssign -> BinOp.Mul
    | DivAssign -> BinOp.Div | ModAssign -> BinOp.Mod | ExpAssign -> BinOp.Exp
    | BitAndAssign -> BinOp.BitAnd | BitOrAssign -> BinOp.BitOr | BitXorAssign -> BinOp.BitXor
    | ShlAssign -> BinOp.Shl | ShrAssign -> BinOp.Shr | UShrAssign -> BinOp.UShr
    | AndAssign -> BinOp.And | OrAssign -> BinOp.Or | NullCoalesceAssign -> BinOp.NullCoalesce

/// Compile a binary operation on already-compiled HL expressions (no AST re-compilation)
and private compileBinaryOpDirect (ctx: CompileCtx) (op: BinOp) (l: HL.Expr) (r: HL.Expr) : HL.Expr * HL.Expr list =
    match op with
    | BinOp.Add -> (HL.JsOp(JsAdd, [l; r]), [])
    | BinOp.Sub -> (HL.JsOp(JsSub, [l; r]), [])
    | BinOp.Mul -> (HL.JsOp(JsMul, [l; r]), [])
    | BinOp.Div -> (HL.JsOp(JsDiv, [l; r]), [])
    | BinOp.Mod -> (HL.JsOp(JsMod, [l; r]), [])
    | BinOp.Exp -> (HL.Builtin("math_pow", [l; r]), [])
    | BinOp.Lt -> (HL.JsOp(JsLt, [l; r]), [])
    | BinOp.Gt -> (HL.JsOp(JsGt, [l; r]), [])
    | BinOp.Le -> (HL.JsOp(JsLe, [l; r]), [])
    | BinOp.Ge -> (HL.JsOp(JsGe, [l; r]), [])
    | BinOp.Eq -> (HL.JsOp(JsEq, [l; r]), [])
    | BinOp.Ne -> (HL.JsOp(JsNe, [l; r]), [])
    | BinOp.StrictEq -> (HL.JsOp(JsStrictEq, [l; r]), [])
    | BinOp.StrictNe -> (HL.JsOp(JsStrictNe, [l; r]), [])
    | BinOp.BitAnd -> (HL.Builtin("js_bitand", [l; r]), [])
    | BinOp.BitOr -> (HL.Builtin("js_bitor", [l; r]), [])
    | BinOp.BitXor -> (HL.Builtin("js_bitxor", [l; r]), [])
    | BinOp.Shl -> (HL.Builtin("js_shl", [l; r]), [])
    | BinOp.Shr -> (HL.Builtin("js_shr", [l; r]), [])
    | BinOp.UShr -> (HL.Builtin("js_ushr", [l; r]), [])
    | BinOp.And ->
        let tmp = fresh ctx "and"
        (HL.Var tmp, [HL.Set(tmp, l); HL.If(HL.Builtin("js_not", [HL.Builtin("js_not", [HL.Var tmp])]), HL.Set(tmp, r), HL.seqList [])])
    | BinOp.Or ->
        let tmp = fresh ctx "or"
        (HL.Var tmp, [HL.Set(tmp, l); HL.If(HL.Builtin("js_not", [HL.Builtin("js_not", [HL.Var tmp])]), HL.seqList [], HL.Set(tmp, r))])
    | BinOp.NullCoalesce ->
        let tmp = fresh ctx "nc"
        let isNull = HL.JsOp(JsStrictEq, [HL.Var tmp; HL.Const(SpecialValues.nullValue())])
        let isUndef = HL.JsOp(JsStrictEq, [HL.Var tmp; HL.Const(SpecialValues.undefinedValue())])
        let isNullish = HL.JsOp(JsOr, [isNull; isUndef])
        (HL.Var tmp, [HL.Set(tmp, l); HL.If(isNullish, HL.Set(tmp, r), HL.seqList [])])
    | BinOp.In ->
        let objTmp = fresh ctx "inobj"
        let resTmp = fresh ctx "inres"
        let (strKey, keyPre) = emitKeyToString ctx l
        let flagsTmp = fresh ctx "inflags"
        let flagsExpr = HL.Builtin("obj_get_prop_flags", [HL.Var objTmp; strKey])
        let notFoundSmi = int64 ((-1 <<< 3) ||| 1) // Smi(-1) = -7
        let isOwn = HL.Op(ICmp(W64, Ne), [HL.Var flagsTmp; HL.Const notFoundSmi])
        let valTmp = fresh ctx "inval"
        let (getExpr, getPre) = emitPropGetDyn ctx (HL.Var objTmp) l
        let isUndef = HL.Op(ICmp(W64, Eq), [HL.Var valTmp; HL.Const(SpecialValues.undefinedValue())])
        let protoResult = HL.If(isUndef, HL.Const(SpecialValues.falseValue()), HL.Const(SpecialValues.trueValue()))
        let fullCheck = HL.If(isOwn, HL.Set(resTmp, HL.Const(SpecialValues.trueValue())),
                              HL.seqList (getPre @ [HL.Set(valTmp, getExpr); HL.Set(resTmp, protoResult)]))
        (HL.Var resTmp, [HL.Set(objTmp, r)] @ keyPre @ [HL.Set(resTmp, HL.Const(SpecialValues.falseValue())); HL.Set(flagsTmp, flagsExpr); fullCheck])
    | BinOp.InstanceOf ->
        let instofFnTmp = fresh ctx "iinstof_fn"
        let resultTmp = fresh ctx "iinstof_res"
        let helperKey = getPermanentPropString "__js_instanceof"
        let globalThisObj =
            if ctx.GeneratorStateVar.IsSome then HL.Builtin("load_global_this", [])
            else HL.Var ctx.GlobalThisIdent
        let helperExpr = HL.Builtin("obj_get_by_name", [globalThisObj; HL.Const helperKey])
        (HL.Var resultTmp,
         [ HL.Set(instofFnTmp, helperExpr)
           HL.Set(resultTmp, HL.Call(HL.Var instofFnTmp, [globalThisObj; l; r]))
         ])

// ============================================================================
// Function Call Compilation
// ============================================================================

/// Build an args array from a list of expressions that may contain spreads
and private buildSpreadArgs (ctx: CompileCtx) (args: Expr list) : HL.Expr * HL.Expr list =
    let arrTmp = fresh ctx "sargs"
    let (emptyArr, emptyArrPre) = emitNewArray ctx []
    let mutable pre = emptyArrPre @ [HL.Set(arrTmp, emptyArr)]
    for arg in args do
        match arg with
        | ESpread inner ->
            let (e, epre) = compileExpr ctx inner
            // Convert source to array via Array.from (handles iterables)
            let srcTmp = fresh ctx "src"
            let srcArr = fresh ctx "srcarr"
            let srcLen = fresh ctx "srclen"
            let srcVal = fresh ctx "srcval"
            let srcIdx = fresh ctx "srcidx"
            let one = HL.Const((1L <<< 3) ||| 1L)
            let (arrayFromExpr, arrayFromPre) = emitGlobalVarRead ctx "Array"
            let arrayFromTmp = fresh ctx "arrFrom"
            let (fromMethod, fromPre) = emitPropGet ctx (HL.Var arrayFromTmp) "from"
            let fromTmp = fresh ctx "fromFn"
            let (lenExpr, lenPre) = emitPropGet ctx (HL.Var srcArr) "length"
            let (valExpr, valPre) = emitPropGetDyn ctx (HL.Var srcArr) (HL.Var srcIdx)
            pre <- pre @ epre @ [
                HL.Set(srcTmp, e)
            ] @ arrayFromPre @ [
                HL.Set(arrayFromTmp, arrayFromExpr)
            ] @ fromPre @ [
                HL.Set(fromTmp, fromMethod)
                HL.Set(srcArr, HL.Call(HL.Var fromTmp, [HL.Var arrayFromTmp; HL.Var srcTmp]))
            ] @ lenPre @ [
                HL.Set(srcLen, lenExpr)
                HL.Set(srcIdx, HL.Const((0L <<< 3) ||| 1L))
                HL.Loop(HL.seqList [
                    HL.If(HL.JsOp(JsLt, [HL.Var srcIdx; HL.Var srcLen]),
                        HL.seqList (valPre @ [
                            HL.Set(srcVal, valExpr)
                            HL.Set(fresh ctx "_", HL.Builtin("arr_push", [HL.Var arrTmp; HL.Var srcVal]))
                            HL.Set(srcIdx, HL.JsOp(JsAdd, [HL.Var srcIdx; one]))
                            HL.Continue 0
                        ]),
                        HL.Break(0, []))
                ])
            ]
        | _ ->
            let (e, epre) = compileExpr ctx arg
            pre <- pre @ epre @ [HL.Set(fresh ctx "_", HL.Builtin("arr_push", [HL.Var arrTmp; e]))]
    (HL.Var arrTmp, pre)

/// Compile arguments left-to-right, binding each to a temporary so that
/// later arguments' side effects don't corrupt earlier argument values.
and private compileArgsSequential (ctx: CompileCtx) (args: Expr list) : HL.Expr list * HL.Expr list =
    let compiled = args |> List.map (compileExpr ctx)
    let hasSideEffects = compiled |> List.exists (fun (_, p) -> not (List.isEmpty p))
    if not hasSideEffects then
        // Fast path: no side effects, no temps needed
        (compiled |> List.map fst, [])
    else
        // Bind each argument to a temp in order
        let mutable pre = []
        let mutable exprs = []
        for (e, p) in compiled do
            pre <- pre @ p
            let tmp = fresh ctx "arg"
            pre <- pre @ [HL.Set(tmp, e)]
            exprs <- exprs @ [HL.Var tmp]
        (exprs, pre)

and private compileDirectWindowDefineProperty (ctx: CompileCtx) (obj: Expr) (key: Expr) (descProps: (PropKey * Expr) list) : HL.Expr * HL.Expr list =
    let findProp name =
        descProps
        |> List.tryPick (function
            | PropName k, v when k = name -> Some v
            | _ -> None)
    let compileOpt exprOpt defaultExpr =
        match exprOpt with
        | Some e ->
            let (v, pre) = compileExpr ctx e
            let tmp = fresh ctx "dp"
            (HL.Var tmp, pre @ [HL.Set(tmp, v)])
        | None -> (defaultExpr, [])
    let (objExpr, objPre) = compileExpr ctx obj
    let (keyExpr, keyPre) = compileExpr ctx key
    let objTmp = fresh ctx "dp_obj"
    let keyTmp = fresh ctx "dp_key"
    let mainKeyStrTmp = fresh ctx "dp_keystr"
    let getterPrefixTmp = fresh ctx "dp_getprefix"
    let setterPrefixTmp = fresh ctx "dp_setprefix"
    let (getterExpr, getterPre) = compileOpt (findProp "get") (HL.Lit HL.LUndefined)
    let (setterExpr, setterPre) = compileOpt (findProp "set") (HL.Lit HL.LUndefined)
    let (valueExpr, valuePre) = compileOpt (findProp "value") (HL.Lit HL.LUndefined)
    let (enumExpr, enumPre) = compileOpt (findProp "enumerable") (HL.Const(SpecialValues.falseValue()))
    let (confExpr, confPre) = compileOpt (findProp "configurable") (HL.Const(SpecialValues.falseValue()))
    let (writExpr, writPre) = compileOpt (findProp "writable") (HL.Const(SpecialValues.falseValue()))
    let (getterPrefixExpr, getterPrefixPre) = emitStringAlloc ctx "__get_"
    let (setterPrefixExpr, setterPrefixPre) = emitStringAlloc ctx "__set_"
    let hasValue = findProp "value" |> Option.isSome
    let getterDefined = HL.JsOp(JsStrictNe, [getterExpr; HL.Const(SpecialValues.undefinedValue())])
    let setterDefined = HL.JsOp(JsStrictNe, [setterExpr; HL.Const(SpecialValues.undefinedValue())])
    let isAccessor = HL.JsOp(JsOr, [getterDefined; setterDefined])
    let (mainKeyStrExpr, mainKeyStrPre) = emitKeyToString ctx (HL.Var keyTmp)
    let getterKeyExpr = HL.JsOp(JsAdd, [HL.Var getterPrefixTmp; HL.Var keyTmp])
    let setterKeyExpr = HL.JsOp(JsAdd, [HL.Var setterPrefixTmp; HL.Var keyTmp])
    let setMainGetter = [HL.Set(fresh ctx "_", HL.Builtin("obj_set_prop", [HL.Var objTmp; HL.Var mainKeyStrTmp; getterExpr]))]
    let setMainUndef = [HL.Set(fresh ctx "_", HL.Builtin("obj_set_prop", [HL.Var objTmp; HL.Var mainKeyStrTmp; HL.Lit HL.LUndefined]))]
    let setGetter = [HL.Set(fresh ctx "_", HL.Builtin("obj_set_prop", [HL.Var objTmp; getterKeyExpr; getterExpr]))]
    let setSetter = [HL.Set(fresh ctx "_", HL.Builtin("obj_set_prop", [HL.Var objTmp; setterKeyExpr; setterExpr]))]
    let setValue = [HL.Set(fresh ctx "_", HL.Builtin("obj_set_prop", [HL.Var objTmp; HL.Var mainKeyStrTmp; valueExpr]))]
    let setFlags bitsExpr =
        [HL.Set(fresh ctx "_", HL.Builtin("obj_set_prop_flags", [HL.Var objTmp; HL.Var mainKeyStrTmp; bitsExpr]))]
    let smiZero = HL.Const 1L
    let smiFlag (bit: int64) = HL.Const((bit <<< 3) ||| 1L)
    let addFlagExpr (bit: int64) (condAst: Expr option) (condExpr: HL.Expr) =
        let cond =
            match condAst with
            | Some ast -> ensureBoolCond ast condExpr
            | None -> condExpr
        HL.If(cond, smiFlag bit, smiZero)
    let sumFlags (terms: HL.Expr list) =
        terms |> List.fold (fun acc term -> HL.JsOp(JsAdd, [acc; term])) smiZero
    let accessorFlagsExpr =
        sumFlags [
            addFlagExpr 2L (findProp "enumerable") enumExpr
            addFlagExpr 4L (findProp "configurable") confExpr
            HL.If(getterDefined, smiFlag 8L, smiZero)
            HL.If(setterDefined, smiFlag 16L, smiZero)
        ]
    let valueFlagsExpr =
        sumFlags [
            addFlagExpr 1L (findProp "writable") writExpr
            addFlagExpr 2L (findProp "enumerable") enumExpr
            addFlagExpr 4L (findProp "configurable") confExpr
        ]
    let accessorBody =
        [HL.If(getterDefined,
               HL.seqList (setMainGetter @
                           setGetter),
               HL.seqList setMainUndef)] @
        [HL.If(setterDefined,
               HL.seqList setSetter,
               HL.seqList [])] @
        setFlags accessorFlagsExpr
    let valueBody =
        (if hasValue then setValue else []) @
        setFlags valueFlagsExpr
    (HL.Var objTmp,
        objPre @ keyPre @ getterPre @ setterPre @ valuePre @ enumPre @ confPre @ writPre @ getterPrefixPre @ setterPrefixPre @ [
            HL.Set(objTmp, objExpr)
            HL.Set(keyTmp, keyExpr)
        ] @ mainKeyStrPre @ [
            HL.Set(getterPrefixTmp, getterPrefixExpr)
            HL.Set(setterPrefixTmp, setterPrefixExpr)
            HL.Set(mainKeyStrTmp, mainKeyStrExpr)
            HL.If(isAccessor, HL.seqList accessorBody, HL.seqList valueBody)
        ])

and private compileCall (ctx: CompileCtx) (callee: Expr) (args: Expr list) : HL.Expr * HL.Expr list =
    let hasSpread = args |> List.exists (function ESpread _ -> true | _ -> false)
    match callee with
    // IIFE: function(params){body}(args) or (()=>{body})(args) — desugar to var + call
    // to avoid LetRec-in-Call-position which breaks the CPS pipeline in large scopes
    | EFunction _
    | EArrowFunction _
    | EAsyncFunction _
    | EGeneratorFunction _ ->
        let (fExpr, fPre) = compileExpr ctx callee
        let callThis = callThisArg ctx
        if hasSpread then
            let iifeId = fresh ctx "iife"
            let (argsArr, argsPre) = buildSpreadArgs ctx args
            let resultTmp = fresh ctx "call"
            (HL.Var resultTmp, fPre @ [HL.Set(iifeId, fExpr)]
                @ argsPre @ [HL.Set(resultTmp, HL.Builtin("fn_apply", [HL.Var iifeId; callThis; argsArr]))])
        else
            let (argExprs, argsPre) = compileArgsSequential ctx args
            let resultTmp = fresh ctx "call"
            // Place the call inside the LetRec body so the IIFE function doesn't escape.
            // Previously, the function was stored in a variable (escaping use) then called
            // through that variable. This caused the IIFE to be closure-converted with its
            // own env parameter, shadowing the outer env. Calls to outer closure-converted
            // functions from inside the IIFE would then lack the required env argument.
            match fExpr with
            | HL.LetRec(bindings, _) ->
                let iifeFuncName = let (n,_,_,_) = List.head bindings in n
                (HL.Var resultTmp, fPre @ argsPre @
                    [HL.Set(resultTmp, HL.LetRec(bindings, HL.Call(HL.Var iifeFuncName, [callThis] @ argExprs)))])
            | _ ->
                let iifeId = fresh ctx "iife"
                (HL.Var resultTmp, fPre @ [HL.Set(iifeId, fExpr)]
                    @ argsPre @ [HL.Set(resultTmp, HL.Call(HL.Var iifeId, [callThis] @ argExprs))])
    // Method call: obj.method(args) → get method, call with obj as __this
    | EProperty(EVar "Object", "defineProperty") ->
        match args with
        | [objArg; keyArg; EObject descProps]
            when not hasSpread &&
                 (match objArg with | EVar "window" | EVar "globalThis" -> true | _ -> false) ->
            compileDirectWindowDefineProperty ctx objArg keyArg descProps
        | _ ->
            let objTmp = fresh ctx "obj"
            let methodTmp = fresh ctx "method"
            let resultTmp = fresh ctx "call"
            let (o, opre) = compileExpr ctx (EVar "Object")
            let (mExpr, mPre) = emitPropGet ctx (HL.Var objTmp) "defineProperty"
            if hasSpread then
                let (argsArr, argsPre) = buildSpreadArgs ctx args
                (HL.Var resultTmp,
                    opre @ [HL.Set(objTmp, o)] @ mPre @ [HL.Set(methodTmp, mExpr)]
                    @ argsPre @ [HL.Set(resultTmp, HL.Builtin("fn_apply", [HL.Var methodTmp; HL.Var objTmp; argsArr]))])
            else
                let (argExprs, argsPre) = compileArgsSequential ctx args
                (HL.Var resultTmp,
                    opre @ [HL.Set(objTmp, o)] @ mPre @ [HL.Set(methodTmp, mExpr)]
                    @ argsPre @ [HL.Set(resultTmp, HL.Call(HL.Var methodTmp, [HL.Var objTmp] @ argExprs))])

    | EProperty(obj, methodName) ->
        let (o, opre) = compileExpr ctx obj
        let objTmp = fresh ctx "obj"
        let methodTmp = fresh ctx "method"
        let resultTmp = fresh ctx "call"
        let (mExpr, mPre) = emitPropGet ctx (HL.Var objTmp) methodName
        if hasSpread then
            let (argsArr, argsPre) = buildSpreadArgs ctx args
            (HL.Var resultTmp, opre @ [HL.Set(objTmp, o)] @ mPre @ [HL.Set(methodTmp, mExpr)]
                @ argsPre @ [HL.Set(resultTmp, HL.Builtin("fn_apply", [HL.Var methodTmp; HL.Var objTmp; argsArr]))])
        else
            let (argExprs, argsPre) = compileArgsSequential ctx args
            (HL.Var resultTmp, opre @ [HL.Set(objTmp, o)] @ mPre @ [HL.Set(methodTmp, mExpr)]
                @ argsPre @ [HL.Set(resultTmp, HL.Call(HL.Var methodTmp, [HL.Var objTmp] @ argExprs))])

    // Index call: obj[expr](args)
    | EIndex(obj, idx) ->
        let (o, opre) = compileExpr ctx obj
        let (i, ipre) = compileExpr ctx idx
        let objTmp = fresh ctx "obj"
        let idxTmp = fresh ctx "idx"
        let methodTmp = fresh ctx "method"
        let thisTmp = fresh ctx "thisv"
        let resultTmp = fresh ctx "call"
        let (mExpr, mPre) = emitPropGetDyn ctx (HL.Var objTmp) (HL.Var idxTmp)
        if hasSpread then
            let (argsArr, argsPre) = buildSpreadArgs ctx args
            (HL.Var resultTmp,
                opre @ ipre @ [
                    HL.Set(objTmp, o)
                    HL.Set(idxTmp, i)
                ] @ mPre @ [
                    HL.Set(methodTmp, mExpr)
                    HL.Set(thisTmp, HL.Var objTmp)
                ] @ argsPre @ [
                    HL.Set(resultTmp, HL.Builtin("fn_apply", [HL.Var methodTmp; HL.Var thisTmp; argsArr]))
                ])
        else
            let (argExprs, argsPre) = compileArgsSequential ctx args
            (HL.Var resultTmp,
                opre @ ipre @ [
                    HL.Set(objTmp, o)
                    HL.Set(idxTmp, i)
                ] @ mPre @ [
                    HL.Set(methodTmp, mExpr)
                    HL.Set(thisTmp, HL.Var objTmp)
                ] @ argsPre @ [
                    HL.Set(resultTmp, HL.Call(HL.Var methodTmp, [HL.Var thisTmp] @ argExprs))
                ])

    // General call: expr(args) → call with globalThis as __this (sloppy mode)
    | _ ->
        let (f, fpre) = compileExpr ctx callee
        let callThis = callThisArg ctx
        if hasSpread then
            let (argsArr, argsPre) = buildSpreadArgs ctx args
            let resultTmp = fresh ctx "call"
            (HL.Var resultTmp, fpre @ argsPre @ [HL.Set(resultTmp, HL.Builtin("fn_apply", [f; callThis; argsArr]))])
        else
            let (argExprs, argsPre) = compileArgsSequential ctx args
            let resultTmp = fresh ctx "call"
            (HL.Var resultTmp, fpre @ argsPre @ [HL.Set(resultTmp, HL.Call(f, [callThis] @ argExprs))])

// ============================================================================
// New Expression Compilation
// ============================================================================

and private compileNew (ctx: CompileCtx) (ctor: Expr) (args: Expr list) : HL.Expr * HL.Expr list =
    let (c, cpre) = compileExpr ctx ctor
    let hasSpread = args |> List.exists (function ESpread _ -> true | _ -> false)
    let ctorTmp = fresh ctx "ctor"
    let newObjTmp = fresh ctx "newobj"
    let resultTmp = fresh ctx "newres"
    let ctorResultTmp = fresh ctx "cres"
    let protoTmp = fresh ctx "proto"
    let (protoExpr, protoPre) = emitPropGet ctx (HL.Var ctorTmp) "prototype"
    if hasSpread then
        // Build spread args array, then call constructor with apply-like semantics
        let (argsArr, argsPre) = buildSpreadArgs ctx args
        let argsArrTmp = fresh ctx "sarr"
        let argsLen = fresh ctx "slen"
        let (lenExpr, lenPre) = emitPropGet ctx (HL.Var argsArrTmp) "length"
        (HL.Var resultTmp, cpre @ argsPre @ [
            HL.Set(ctorTmp, c)
            HL.Set(argsArrTmp, argsArr)
        ] @ protoPre @ [
            HL.Set(protoTmp, protoExpr)
            HL.Set(newObjTmp, HL.Builtin("obj_create", [HL.Var protoTmp]))
        ] @ lenPre @ [
            HL.Set(argsLen, lenExpr)
            HL.Set(ctorResultTmp, HL.Builtin("fn_apply", [HL.Var ctorTmp; HL.Var newObjTmp; HL.Var argsArrTmp]))
            HL.Set(resultTmp,
                HL.If(HL.Op(ICmp(W64, Eq), [HL.Builtin("is_ctor_result", [HL.Var ctorResultTmp]); HL.Const 5L]),
                    HL.Var ctorResultTmp,
                    HL.Var newObjTmp))
        ])
    else
        let (argExprs, argsPre) = compileArgsSequential ctx args
        let (protoExpr2, protoPre2) = emitPropGet ctx (HL.Var ctorTmp) "prototype"
        (HL.Var resultTmp, cpre @ argsPre @ [
            HL.Set(ctorTmp, c)
        ] @ protoPre2 @ [
            HL.Set(protoTmp, protoExpr2)
            HL.Set(newObjTmp, HL.Builtin("obj_create", [HL.Var protoTmp]))
            HL.Set(ctorResultTmp, HL.Call(HL.Var ctorTmp, [HL.Var newObjTmp] @ argExprs))
            HL.Set(resultTmp,
                HL.If(HL.Op(ICmp(W64, Eq), [HL.Builtin("is_ctor_result", [HL.Var ctorResultTmp]); HL.Const 5L]),
                    HL.Var ctorResultTmp,
                    HL.Var newObjTmp))
        ])

// ============================================================================
// Object Literal Compilation
// ============================================================================

and private compileObjectLiteral (ctx: CompileCtx) (props: (PropKey * Expr) list) : HL.Expr * HL.Expr list =
    // Pre-register shape for static objects
    let staticNames = props |> List.choose (fun (k, _) -> match k with PropName n | PropGetter n | PropSetter n -> Some n | _ -> None)
    if staticNames.Length = props.Length then
        let slots = staticNames |> List.mapi (fun i n -> (n, i)) |> Map.ofList
        ctx.Shapes.GetOrCreate(slots)

    // All objects: create empty object + set properties
    let objTmp = fresh ctx "obj"
    let (objExpr, objPre) = emitNewObject ctx
    let mutable pre = objPre @ [HL.Set(objTmp, objExpr)]
    for (key, value) in props do
        let (v, vpre) = compileExpr ctx value
        pre <- pre @ vpre
        match key with
        | PropName name ->
            pre <- pre @ emitPropSet ctx (HL.Var objTmp) name v
        | PropGetter name ->
            // Set the getter function as the property value, then mark it as getter via flags
            pre <- pre @ emitPropSet ctx (HL.Var objTmp) name v
            let nameOffset = getPermanentPropString name
            // Raw flags 15: bits 0-2=7 (writable,enumerable,configurable), bit 3=8 (getter)
            // Smi(15) = (15 << 3) | 1 = 121
            let flagsSmi = HL.Const 121L
            let fTmp = fresh ctx "gsf"
            pre <- pre @ [HL.Set(fTmp, HL.Builtin("obj_set_prop_flags", [HL.Var objTmp; HL.Const nameOffset; flagsSmi]))]
        | PropSetter name ->
            // Check if getter was already defined for this property (it would be earlier in the prop list)
            let hasGetter = props |> List.exists (fun (k, _) -> match k with PropGetter n when n = name -> true | _ -> false)
            if hasGetter then
                // Getter+setter pair: getter is in main slot, setter goes to __set_<name>
                let setterPropName = "__set_" + name
                pre <- pre @ emitPropSet ctx (HL.Var objTmp) setterPropName v
                let nameOffset = getPermanentPropString name
                // Set getter+setter+w+e+c flags: 8+16+7 = 31. Smi(31) = 249
                let flagsSmi = HL.Const 249L
                let fTmp = fresh ctx "ssf"
                pre <- pre @ [HL.Set(fTmp, HL.Builtin("obj_set_prop_flags", [HL.Var objTmp; HL.Const nameOffset; flagsSmi]))]
            else
                // Setter-only: store setter fn in main slot, set setter flag
                pre <- pre @ emitPropSet ctx (HL.Var objTmp) name v
                let nameOffset = getPermanentPropString name
                // Raw flags 23: setter(16) + w+e+c(7). Smi(23) = 185
                let flagsSmi = HL.Const 185L
                let fTmp = fresh ctx "ssf"
                pre <- pre @ [HL.Set(fTmp, HL.Builtin("obj_set_prop_flags", [HL.Var objTmp; HL.Const nameOffset; flagsSmi]))]
        | PropExpr keyExpr ->
            let (k, kpre) = compileExpr ctx keyExpr
            pre <- pre @ kpre @ emitPropSetDyn ctx (HL.Var objTmp) k v
        | PropSpread ->
            // Spread: copy all props from value onto obj using for..in pattern
            let spreadSrc = fresh ctx "spsrc"
            let spreadKeys = fresh ctx "spkeys"
            let spreadLen = fresh ctx "splen"
            let spreadIdx = fresh ctx "spidx"
            let spreadKey = fresh ctx "spkey"
            let spreadVal = fresh ctx "spval"
            let one = HL.Const((1L <<< 3) ||| 1L)
            let (lenExpr, lenPre) = emitPropGet ctx (HL.Var spreadKeys) "length"
            let (keyExpr, keyGetPre) = emitPropGetDyn ctx (HL.Var spreadKeys) (HL.Var spreadIdx)
            let (valExpr, valGetPre) = emitPropGetDyn ctx (HL.Var spreadSrc) (HL.Var spreadKey)
            let setDynPre = emitPropSetDyn ctx (HL.Var objTmp) (HL.Var spreadKey) (HL.Var spreadVal)
            pre <- pre @ [
                HL.Set(spreadSrc, v)
                HL.Set(spreadKeys, HL.Builtin("obj_keys_enum", [HL.Var spreadSrc]))
            ] @ lenPre @ [
                HL.Set(spreadLen, lenExpr)
                HL.Set(spreadIdx, HL.Const((0L <<< 3) ||| 1L))
                HL.Loop(HL.seqList [
                    HL.If(HL.JsOp(JsLt, [HL.Var spreadIdx; HL.Var spreadLen]),
                        HL.seqList (keyGetPre @ [
                            HL.Set(spreadKey, keyExpr)
                        ] @ valGetPre @ [
                            HL.Set(spreadVal, valExpr)
                        ] @ setDynPre @ [
                            HL.Set(spreadIdx, HL.JsOp(JsAdd, [HL.Var spreadIdx; one]))
                            HL.Continue 0
                        ]),
                        HL.Break(0, []))
                ])
            ]
    (HL.Var objTmp, pre)

// ============================================================================
// Function Expression Compilation
// ============================================================================

and private compileFunctionExpr (ctx: CompileCtx) (name: string option) (parms: string list) (body: Stmt list) (isAsync: bool) (isGenerator: bool) (isArrow: bool) : HL.Expr * HL.Expr list =
    // Clean rest params
    let (cleanParms, restParam) =
        match parms with
        | [] -> ([], None)
        | _ ->
            let last = List.last parms
            if last.StartsWith("...") then
                let restName = last.Substring(3)
                (parms |> List.take (parms.Length - 1), Some restName)
            else
                (parms, None)

    // All JS functions take __this as first parameter (calling convention).
    // Arrow functions get a throwaway name so `this` in body captures enclosing scope's this.
    let thisParam = if isArrow then fresh ctx "arrowThis" else Id.gen "this"
    let allParams = thisParam :: (cleanParms |> List.map Id.src)

    // Record param count for the function.
    // Named function expressions need a distinct internal binder. Using the source
    // name directly here makes the function's self-name collide with an outer
    // variable of the same name in shapes like `var f = function f() {}`.
    let funcName = match name with Some n -> fresh ctx n | None -> fresh ctx "anon"
    let funcLabel = Id.toLabel funcName

    ctx.FunctionParamCounts.[funcLabel] <- cleanParms.Length
    // Record JS-visible name for function expressions (used by function.name)
    match name with
    | Some n -> ignore(funcExprJsNames.Remove(funcLabel)); funcExprJsNames.Add(funcLabel, n)
    | None -> ()
    let restParamId = restParam |> Option.map Id.src
    match restParam with
    | Some _ -> ctx.RestParamFunctions.[funcLabel] <- cleanParms.Length
    | None -> ()

    if isGenerator then
        // compileGeneratorFunction adds to ctx.Functions (hoisted); undo for expressions
        let countBefore = ctx.Functions.Count
        let _ = compileGeneratorFunction ctx funcName allParams cleanParms restParamId body
        // Remove the hoisted binding and wrap in inline LetRec instead
        if ctx.Functions.Count > countBefore then
            let binding = ctx.Functions.[ctx.Functions.Count - 1]
            ctx.Functions.RemoveAt(ctx.Functions.Count - 1)
            (HL.LetRec([binding], HL.Var funcName), [])
        else
            (HL.Var funcName, [])
    else

    // Collect declared names in function body (var + functions only — they hoist)
    let bodyDeclared = collectAllDeclaredNames body
    // Collect body-level let/const names (block-scoped, need HL.Let bindings)
    let bodyLetConst = collectDirectLetConst body |> Set.ofList

    // Create inner context for function body
    // Only propagate FunctionScopeVars (not global DeclaredVars) so inner functions
    // access globals via globalThis rather than capturing them as free variables.
    // ownVarJsNames = JS names locally declared (params, var, body-level let/const)
    let paramJsNames = allParams |> List.map Id.name |> Set.ofList
    let restJsName = match restParam with Some r -> Set.singleton r | None -> Set.empty
    // Named function expressions: the function name is visible inside the body (for recursion)
    let funcExprName = match name with Some n -> Set.singleton n | None -> Set.empty
    let ownVarJsNames = Set.union paramJsNames
                            (Set.union bodyDeclared
                                (Set.union bodyLetConst
                                    (Set.union restJsName funcExprName)))
    // ownVars = HL names (for DeclaredVars/FunctionScopeVars). Includes fresh HL names
    // from parent Renames for captured block-scoped variables.
    let capturedRenames = ctx.Renames |> Map.filter (fun k _ -> not (Set.contains k ownVarJsNames))
    let capturedHlNames = capturedRenames |> Map.toList |> List.map (snd >> Id.toLabel) |> Set.ofList
    let ownVars = Set.union ownVarJsNames capturedHlNames
    let innerFuncScope = Set.union ctx.FunctionScopeVars ownVars
    let mutable innerRenames = capturedRenames
    match name with
    | Some n -> innerRenames <- Map.add n funcName innerRenames
    | None -> ()
    let varHoistNames = collectVarHoistNames body
    let innerStrict = ctx.IsStrictMode || hasUseStrictDirective body
    let innerCtx = { ctx with
                        DeclaredVars = innerFuncScope
                        Renames = innerRenames
                        FunctionScopeVars = innerFuncScope
                        GlobalVarNames = Set.difference ctx.GlobalVarNames ownVars
                        ThisIdent = if isArrow then ctx.ThisIdent else thisParam
                        LoopDepth = 0
                        BlockNestingInLoop = 0
                        Labels = Map.empty
                        ForLoopIncr = None
                        Functions = ResizeArray()
                        AsyncPromiseVar = if isAsync then Some (fresh ctx "asyncProm") else None
                        GeneratorStateVar = None
                        IsStrictMode = innerStrict }

    // Compile function body
    let bodyExpr = compileBody innerCtx body restParamId cleanParms.Length isAsync false

    // Hoist var declarations and body-level let/const to the top of the function body.
    // Use HL.Let so these are properly bound — HL.Set must always target bound variables.
    let innerFuncs = List.ofSeq innerCtx.Functions
    let innerBody =
        if List.isEmpty innerFuncs then bodyExpr
        else HL.LetRec(innerFuncs |> List.rev, bodyExpr)
    let bodyLetNames = collectDirectLetConst body
    let withLetConst =
        List.foldBack (fun name acc -> HL.Let([Id.src name], jsUndefined, acc)) bodyLetNames innerBody
    let fullBody =
        List.foldBack (fun name acc -> HL.Let([Id.src name], jsUndefined, acc)) varHoistNames withLetConst

    // Emit inline LetRec at the use site (NOT hoisted to enclosing function).
    // This ensures ClosureConvert places EMakeClosure where captured vars are in scope.
    // Function DECLARATIONS are hoisted separately via compileFunctionDecl.
    (HL.LetRec([(funcName, allParams, restParamId, fullBody)], HL.Var funcName), [])

/// Compile generator function: creates outer wrapper that returns {next, return, throw} iterator
and private compileGeneratorFunction (ctx: CompileCtx) (funcName: Ident) (allParams: Ident list) (cleanParms: string list) (restParam: Ident option) (body: Stmt list) : HL.Expr * HL.Expr list =
    let gsVar = fresh ctx "genState"
    let bodyFuncName = fresh ctx "gen_body"
    let nextFuncName = fresh ctx "gen_next"
    let returnFuncName = fresh ctx "gen_return"
    let throwFuncName = fresh ctx "gen_throw"

    // Collect declared names in function body (var + functions only — they hoist)
    let bodyDeclared = collectAllDeclaredNames body
    let bodyLetConst = collectDirectLetConst body |> Set.ofList

    // The body function needs its OWN genState variable name, distinct from gsVar.
    let bodyGsVar = fresh ctx "bodyGS"
    let bodyExtraParams : Ident list = bodyGsVar :: (cleanParms |> List.map Id.src)
    let bodyThisParam = Id.gen "this"
    let bodyGenInputParam = Id.gen "genInput"
    let bodyParams : Ident list = [bodyThisParam; bodyGenInputParam] @ bodyExtraParams
    let bodyParamJsNames = bodyParams |> List.map Id.name |> Set.ofList
    let ownVarJsNames = Set.union bodyParamJsNames (Set.union bodyDeclared bodyLetConst)
    let capturedRenames = ctx.Renames |> Map.filter (fun k _ -> not (Set.contains k ownVarJsNames))
    let bodyRenames = capturedRenames
    let capturedHlNames = bodyRenames |> Map.toList |> List.map (snd >> Id.toLabel) |> Set.ofList
    let bodyOwnVars = Set.union ownVarJsNames capturedHlNames
    let bodyFuncScope = Set.union ctx.FunctionScopeVars bodyOwnVars
    let bodyGsLabel = Id.toLabel bodyGsVar
    let bodyCtx = { ctx with
                      DeclaredVars = Set.union bodyFuncScope (Set.singleton bodyGsLabel)
                      Renames = bodyRenames
                      FunctionScopeVars = Set.union bodyFuncScope (Set.singleton bodyGsLabel)
                      GlobalVarNames = Set.difference ctx.GlobalVarNames bodyOwnVars
                      ThisIdent = bodyThisParam
                      LoopDepth = 0
                      BlockNestingInLoop = 0
                      Labels = Map.empty
                      ForLoopIncr = None
                      Functions = ResizeArray()
                      AsyncPromiseVar = None
                      GeneratorStateVar = Some bodyGsVar }

    // Compile body function (without generator prologue - genState is set by outer function)
    let bodyExpr = compileBody bodyCtx body restParam cleanParms.Length false false

    let bodyInnerFuncs = List.ofSeq bodyCtx.Functions
    let varHoistNames = collectVarHoistNames body
    let bodyLetNames2 = collectDirectLetConst body
    let bodyWithFuncs =
        if List.isEmpty bodyInnerFuncs then bodyExpr
        else HL.LetRec(bodyInnerFuncs |> List.rev, bodyExpr)
    let bodyWithLetConst =
        List.foldBack (fun name acc -> HL.Let([Id.src name], jsUndefined, acc)) bodyLetNames2 bodyWithFuncs
    let fullBodyExpr =
        HL.seqList [
            List.foldBack (fun name acc -> HL.Let([Id.src name], jsUndefined, acc)) varHoistNames bodyWithLetConst
        ]

    // Helpers for building {value, done} iterator result objects
    let valuePropOff = getPermanentPropString "value"
    let donePropOff = getPermanentPropString "done"
    let emitIterResult valExpr doneExpr =
        let objTmp = fresh ctx "iterRes"
        let vsTmp = fresh ctx "_vs"
        let dsTmp = fresh ctx "_ds"
        (HL.Var objTmp,
         [HL.Set(objTmp, HL.Builtin("obj_create_default", [HL.Const 0L]))
          HL.Set(vsTmp, HL.Builtin("obj_set_prop", [HL.Var objTmp; HL.Const valuePropOff; valExpr]))
          HL.Set(dsTmp, HL.Builtin("obj_set_prop", [HL.Var objTmp; HL.Const donePropOff; doneExpr]))])

    // Build done check: read status from genState, convert to boolean
    let emitDoneCheck () =
        let genPtrTmp = fresh ctx "gp"
        let statusTmp = fresh ctx "gs"
        let doneBoolTmp = fresh ctx "db"
        (HL.Var doneBoolTmp,
         [HL.Set(genPtrTmp, HL.Op(IAdd W64, [HL.Var gsVar; HL.HeapBase]))
          HL.Set(statusTmp, HL.Load(W32, HL.Op(IAdd W64, [HL.Var genPtrTmp; HL.Const 8L])))
          HL.Set(doneBoolTmp,
            HL.If(HL.Op(ICmp(W64, Eq), [HL.Var statusTmp; HL.Const 1L]),
                  HL.Const(SpecialValues.falseValue()),
                  HL.Const(SpecialValues.trueValue())))])

    // === Build next function body ===
    let nextBody =
        let genPtrVar = fresh ctx "gnp"
        let statusVar = fresh ctx "gns"
        let contOffVar = fresh ctx "gnc"
        let resultVar = fresh ctx "gnr"
        let resultVar2 = fresh ctx "gnr2"

        // Helper: emit continuation resume code
        // Call continuation closure directly — pipeline's LClosureCall handles
        // extracting funcIdx from the closure and passing it as __env
        let resumeCode =
            let (doneExpr, doneStmts) = emitDoneCheck()
            let (irObj, irStmts) = emitIterResult (HL.Var resultVar) doneExpr
            HL.seqList ([
                // Tentatively mark done
                HL.Store(W32, HL.Op(IAdd W64, [HL.Var genPtrVar; HL.Const 8L]), HL.Const 9L)
                HL.Store(W32, HL.Op(IAdd W64, [HL.Var genPtrVar; HL.Const 12L]), HL.Const 0L)
                // Call continuation closure — [thisArg, resumeValue]
                // LClosureCall inserts closure as __env automatically
                HL.Set(resultVar, HL.Call(HL.Var contOffVar, [jsUndefined; HL.Var (Id.gen "nextInput")]))
            ] @ doneStmts @ irStmts @ [HL.Return [irObj]])

        // Helper: emit first-call code (call body function)
        // Pass gsVar and outer params as explicit arguments so body has no free vars
        // Note: pass gsVar (outer scope) as the value for bodyGsVar (body's param)
        let firstCallCode =
            let (doneExpr, doneStmts) = emitDoneCheck()
            let (irObj, irStmts) = emitIterResult (HL.Var resultVar2) doneExpr
            let bodyCallArgs = [jsUndefined; jsUndefined; HL.Var gsVar] @ (cleanParms |> List.map (fun p -> HL.Var (Id.src p)))
            HL.seqList ([
                // Tentatively mark done before calling body.
                // If body yields, gen_save_cont restores active status.
                // If body returns without yielding, done stays set.
                HL.Store(W32, HL.Op(IAdd W64, [HL.Var genPtrVar; HL.Const 8L]), HL.Const 9L)
                HL.Set(resultVar2, HL.Call(HL.Var bodyFuncName, bodyCallArgs))
            ] @ doneStmts @ irStmts @ [HL.Return [irObj]])

        // Done result
        let (doneObj, doneObjStmts) = emitIterResult jsUndefined (HL.Const(SpecialValues.trueValue()))

        HL.seqList [
            HL.Set(genPtrVar, HL.Op(IAdd W64, [HL.Var gsVar; HL.HeapBase]))
            HL.Set(statusVar, HL.Load(W32, HL.Op(IAdd W64, [HL.Var genPtrVar; HL.Const 8L])))
            HL.If(HL.Op(ICmp(W64, Eq), [HL.Var statusVar; HL.Const 1L]),
                // Active
                HL.seqList [
                    HL.Set(contOffVar, HL.Load(W32, HL.Op(IAdd W64, [HL.Var genPtrVar; HL.Const 12L])))
                    HL.If(HL.Var contOffVar,
                        resumeCode,
                        firstCallCode)
                ],
                // Done
                HL.seqList (doneObjStmts @ [HL.Return [doneObj]]))
        ]

    // === Build return function body ===
    let returnBody =
        let (irObj, irStmts) = emitIterResult (HL.Var (Id.gen "retVal")) (HL.Const(SpecialValues.trueValue()))
        let doneTmp = fresh ctx "_grd"
        HL.seqList ([
            HL.Set(doneTmp, HL.Builtin("gen_set_done", [HL.Var gsVar]))
        ] @ irStmts @ [HL.Return [irObj]])

    // === Build throw function body ===
    let throwBody =
        let genPtrVar = fresh ctx "gtp"
        let statusVar = fresh ctx "gts"
        let contOffVar = fresh ctx "gtc"
        let resultVar = fresh ctx "gtr"

        // Done result
        let (doneObj, doneObjStmts) = emitIterResult jsUndefined (HL.Const(SpecialValues.trueValue()))

        HL.seqList [
            HL.Set(genPtrVar, HL.Op(IAdd W64, [HL.Var gsVar; HL.HeapBase]))
            HL.Set(statusVar, HL.Load(W32, HL.Op(IAdd W64, [HL.Var genPtrVar; HL.Const 8L])))
            HL.If(HL.Op(ICmp(W64, Eq), [HL.Var statusVar; HL.Const 1L]),
                // Active
                HL.seqList [
                    HL.Set(contOffVar, HL.Load(W32, HL.Op(IAdd W64, [HL.Var genPtrVar; HL.Const 12L])))
                    HL.If(HL.Var contOffVar,
                        // Has continuation: store error, resume
                        HL.seqList [
                            // Store error in throwPending (offset 16)
                            HL.Store(W32, HL.Op(IAdd W64, [HL.Var genPtrVar; HL.Const 16L]),
                                     HL.Op(IAnd W64, [HL.Var (Id.gen "throwErr"); HL.Const 0xFFFFFFFFL]))
                            // Tentatively mark done
                            HL.Store(W32, HL.Op(IAdd W64, [HL.Var genPtrVar; HL.Const 8L]), HL.Const 9L)
                            HL.Store(W32, HL.Op(IAdd W64, [HL.Var genPtrVar; HL.Const 12L]), HL.Const 0L)
                            // Resume continuation closure directly
                            HL.Set(resultVar, HL.Call(HL.Var contOffVar, [jsUndefined; jsUndefined]))
                            // Build result object
                            (let (doneExpr, doneStmts) = emitDoneCheck()
                             let (irObj, irStmts) = emitIterResult (HL.Var resultVar) doneExpr
                             HL.seqList (doneStmts @ irStmts @ [HL.Return [irObj]]))
                        ],
                        // No continuation: mark done, return {value: undefined, done: true}
                        HL.seqList [
                            HL.Store(W32, HL.Op(IAdd W64, [HL.Var genPtrVar; HL.Const 8L]), HL.Const 9L)
                            (HL.seqList (doneObjStmts @ [HL.Return [doneObj]]))
                        ])
                ],
                // Already done
                (let (dObj2, dStmts2) = emitIterResult jsUndefined (HL.Const(SpecialValues.trueValue()))
                 HL.seqList (dStmts2 @ [HL.Return [dObj2]])))
        ]

    // === Build outer function body ===
    // Creates genState, defines inner functions, returns iterator object
    let nextPropOff = getPermanentPropString "next"
    let returnPropOff = getPermanentPropString "return"
    let throwPropOff = getPermanentPropString "throw"
    let objTmp = fresh ctx "genObj"
    let nsTmp = fresh ctx "_gns"
    let rsTmp = fresh ctx "_grs"
    let tsTmp = fresh ctx "_gts"

    // Register param counts for inner functions
    // body takes _genInput + gsVar + cleanParms as non-this params
    ctx.FunctionParamCounts.[Id.toLabel bodyFuncName] <- 1 + bodyExtraParams.Length
    ctx.FunctionParamCounts.[Id.toLabel nextFuncName] <- 1
    ctx.FunctionParamCounts.[Id.toLabel returnFuncName] <- 1
    ctx.FunctionParamCounts.[Id.toLabel throwFuncName] <- 1

    // [Symbol.iterator]() => this — makes generators conformant iterator protocol
    let symIterFuncName = fresh ctx "gen_symIter"
    let nextThisParam = Id.gen "this"
    let nextInputParam = Id.gen "nextInput"
    let returnThisParam = Id.gen "this"
    let returnValParam = Id.gen "retVal"
    let throwThisParam = Id.gen "this"
    let throwErrParam = Id.gen "throwErr"
    let symIterThisParam = Id.gen "this"
    let symIterBody = HL.Return [HL.Var symIterThisParam]
    ctx.FunctionParamCounts.[Id.toLabel symIterFuncName] <- 0
    let symIterPropOff = getPermanentPropString "@@1"  // Symbol.iterator internal key

    let outerBody = HL.seqList [
        HL.Set(gsVar, HL.Builtin("gen_create", [HL.Const 0L]))
        HL.LetRec([
            (bodyFuncName, bodyParams, None, fullBodyExpr)
            (nextFuncName, [nextThisParam; nextInputParam], None, nextBody)
            (returnFuncName, [returnThisParam; returnValParam], None, returnBody)
            (throwFuncName, [throwThisParam; throwErrParam], None, throwBody)
            (symIterFuncName, [symIterThisParam], None, symIterBody)
        ],
        HL.seqList [
            HL.Set(objTmp, HL.Builtin("obj_create_default", [HL.Const 0L]))
            HL.Set(nsTmp, HL.Builtin("obj_set_prop", [HL.Var objTmp; HL.Const nextPropOff; HL.Var nextFuncName]))
            HL.Set(rsTmp, HL.Builtin("obj_set_prop", [HL.Var objTmp; HL.Const returnPropOff; HL.Var returnFuncName]))
            HL.Set(tsTmp, HL.Builtin("obj_set_prop", [HL.Var objTmp; HL.Const throwPropOff; HL.Var throwFuncName]))
            HL.Set(fresh ctx "_gsi", HL.Builtin("obj_set_prop", [HL.Var objTmp; HL.Const symIterPropOff; HL.Var symIterFuncName]))
            HL.Return [HL.Var objTmp]
        ])
    ]

    // Add outer function to parent's LetRec bindings
    ctx.Functions.Add((funcName, allParams, restParam, outerBody))

    (HL.Var funcName, [])

/// Compile function body statements
and private compileBody (ctx: CompileCtx) (body: Stmt list) (restParam: Ident option) (normalParamCount: int) (isAsync: bool) (isGenerator: bool) : HL.Expr =
    // Prologue: rest param handling
    let restPrologue =
        match restParam with
        | Some restName ->
            // Skip count: normal params (not __this, since that comes from this slot)
            emitRestParamPrologue ctx restName normalParamCount
        | None -> []

    // Async: allocate promise
    let asyncPrologue =
        if isAsync then
            match ctx.AsyncPromiseVar with
            | Some promVar ->
                let (promExpr, promPre) = emitPromiseAlloc ctx
                promPre @ [HL.Set(promVar, promExpr)]
            | None -> []
        else []

    // Generator: initialize state
    let genPrologue =
        if isGenerator then
            match ctx.GeneratorStateVar with
            | Some gsVar -> [HL.Set(gsVar, HL.Const 0L)]
            | None -> []
        else []

    // Separate function declarations from other statements
    let (funcStmts, mainStmts) =
        body |> List.partition (function
            | SFunction _ | SAsyncFunction _ | SGeneratorFunction _ -> true
            | _ -> false)

    // Compile inner function declarations
    let funcInitCode = funcStmts |> List.map (compileStmt ctx)

    // Compile main statements
    let mainCode = mainStmts |> List.map (compileStmt ctx)

    // JS functions without explicit return should return undefined
    // For async functions, implicit return must be a resolved Promise
    let implicitReturn =
        if isAsync then
            let promTmp = fresh ctx "aprom"
            let (newObj, newObjPre) = emitNewObject ctx
            let stateKey = getPermanentPropString "__state"
            let valueKey = getPermanentPropString "__value"
            let childrenKey = getPermanentPropString "__children"
            let onFulfilledKey = getPermanentPropString "__onFulfilled"
            let onRejectedKey = getPermanentPropString "__onRejected"
            let protoKey = getPermanentPropString "__proto__"
            let promProto = fresh ctx "pproto"
            let (promProtoExpr, promProtoPre) = emitGlobalVarRead ctx "_PromProto"
            let resolvedSmi = int64 ((0 <<< 3) ||| 1)
            newObjPre @ [HL.Set(promTmp, newObj)] @
                [HL.Set(fresh ctx "_", HL.Builtin("obj_set_prop", [HL.Var promTmp; HL.Const stateKey; HL.Const resolvedSmi]))] @
                [HL.Set(fresh ctx "_", HL.Builtin("obj_set_prop", [HL.Var promTmp; HL.Const valueKey; jsUndefined]))] @
                [HL.Set(fresh ctx "_", HL.Builtin("obj_set_prop", [HL.Var promTmp; HL.Const childrenKey; jsUndefined]))] @
                [HL.Set(fresh ctx "_", HL.Builtin("obj_set_prop", [HL.Var promTmp; HL.Const onFulfilledKey; jsUndefined]))] @
                [HL.Set(fresh ctx "_", HL.Builtin("obj_set_prop", [HL.Var promTmp; HL.Const onRejectedKey; jsUndefined]))] @
                promProtoPre @
                [HL.Set(promProto, promProtoExpr)] @
                [HL.Set(fresh ctx "_", HL.Builtin("obj_set_prop", [HL.Var promTmp; HL.Const protoKey; HL.Var promProto]))] @
                [HL.Return [HL.Var promTmp]]
        else
            [HL.Return [jsUndefined]]
    HL.seqList (restPrologue @ asyncPrologue @ genPrologue @ funcInitCode @ mainCode @ implicitReturn)

// ============================================================================
// Template Literal Compilation
// ============================================================================

and private compileTemplateLiteral (ctx: CompileCtx) (parts: string list) (exprs: Expr list) : HL.Expr * HL.Expr list =
    // Build string concatenation: part0 + expr0 + part1 + expr1 + ...
    let mutable result: HL.Expr option = None
    let mutable allPre = []

    for i in 0 .. parts.Length - 1 do
        if parts.[i].Length > 0 then
            let (partStr, partPre) = emitStringAlloc ctx parts.[i]
            allPre <- allPre @ partPre
            result <- Some (match result with
                           | None -> partStr
                           | Some prev -> HL.JsOp(JsAdd, [prev; partStr]))

        if i < exprs.Length then
            let (e, epre) = compileExpr ctx exprs.[i]
            allPre <- allPre @ epre
            // Convert expression to string via JsAdd with existing string (triggers ToPrimitive/toString)
            result <- Some (match result with
                           | None ->
                               // No string part yet: use "" + expr to coerce to string
                               let (emptyStr, emptyPre) = emitStringAlloc ctx ""
                               allPre <- allPre @ emptyPre
                               HL.JsOp(JsAdd, [emptyStr; e])
                           | Some prev -> HL.JsOp(JsAdd, [prev; e]))

    match result with
    | Some r -> (r, allPre)
    | None ->
        let (empty, emptyPre) = emitStringAlloc ctx ""
        (empty, emptyPre)

// ============================================================================
// Statement Compilation
// ============================================================================

/// Compile JS statement to HL IR
and compileStmt (ctx: CompileCtx) (stmt: Stmt) : HL.Expr =
    match stmt with
    // --- Variable declarations ---
    | SVar(name, init) ->
        if Set.contains name ctx.GlobalVarNames then
            // Global variable: write directly to globalThis
            match init with
            | Some expr ->
                let (v, pre) = compileExpr ctx expr
                let tmp = fresh ctx "gvi"
                HL.seqList (pre @ [HL.Set(tmp, v)] @ emitGlobalVarWrite ctx name (HL.Var tmp))
            | None ->
                // var declarations without initializer are no-ops (hoisted already)
                HL.seqList []
        else
            let hlName = resolveName ctx name
            match init with
            | Some expr ->
                let (v, pre) = compileExpr ctx expr
                HL.seqList (pre @ [HL.Set(hlName, v)])
            | None ->
                // var declarations without initializer are no-ops at their declaration site.
                // The variable is already initialized to undefined by hoisting at the top
                // of the enclosing function/program scope. Re-setting here would clobber
                // any value assigned before the declaration (e.g. `q = 42; var q;`).
                HL.seqList []

    | SLet(name, init) ->
        let hlName = resolveName ctx name
        match init with
        | Some expr ->
            let (v, pre) = compileExpr ctx expr
            HL.seqList (pre @ [HL.Set(hlName, v)])
        | None ->
            HL.Set(hlName, jsUndefined)

    | SConst(name, expr) ->
        let hlName = resolveName ctx name
        let (v, pre) = compileExpr ctx expr
        HL.seqList (pre @ [HL.Set(hlName, v)])

    // --- Expression statement ---
    | SExpr expr ->
        let (v, pre) = compileExpr ctx expr
        HL.seqList (pre @ [v])

    // --- Block ---
    | SBlock stmts ->
        let blockCtx, wrapBlock = enterDirectLetConstScope stmts ctx
        let compiled = stmts |> List.map (compileStmt blockCtx)
        compiled |> HL.seqList |> wrapBlock

    // --- Non-scoping sequence (destructuring desugaring) ---
    | SSeq stmts ->
        let compiled = stmts |> List.map (compileStmt ctx)
        HL.seqList compiled

    // --- If ---
    | SIf(cond, thenBr, elseBr) ->
        let (c, pre) = compileExpr ctx cond
        let condE = ensureBoolCond cond c
        let thenCode = compileStmt ctx thenBr
        let elseCode = match elseBr with Some e -> compileStmt ctx e | None -> HL.seqList []
        HL.seqList (pre @ [HL.If(condE, thenCode, elseCode)])

    // --- While ---
    | SWhile(cond, body) ->
        let savedLoopDepth = ctx.LoopDepth
        let savedForLoopIncr = ctx.ForLoopIncr
        let ctx = { ctx with LoopDepth = ctx.LoopDepth + 1; BlockNestingInLoop = 0; ForLoopIncr = None }
        let (c, cpre) = compileExpr ctx cond
        let condE = ensureBoolCond cond c
        let bodyCode = compileStmt ctx body
        let result = HL.Loop(HL.If(condE, HL.Seq(bodyCode, HL.Continue 0), HL.Break(0, [])))
        // If cond has prefix stmts, they need to run each iteration
        if cpre.IsEmpty then result
        else HL.Loop(HL.seqList(cpre @ [HL.If(condE, HL.Seq(bodyCode, HL.Continue 0), HL.Break(0, []))]))

    // --- Do-While ---
    | SDoWhile(body, cond) ->
        let ctx = { ctx with LoopDepth = ctx.LoopDepth + 1; BlockNestingInLoop = 0; ForLoopIncr = None }
        let bodyCode = compileStmt ctx body
        let (c, cpre) = compileExpr ctx cond
        let condE = ensureBoolCond cond c
        HL.Loop(HL.seqList([bodyCode] @ cpre @ [HL.If(condE, HL.Continue 0, HL.Break(0, []))]))

    // --- For ---
    | SFor(init, cond, incr, body) ->
        // Check if init declares a let/const (block-scoped to the for loop)
        let forLetInfo =
            match init with
            | Some(SLet(name, _)) | Some(SConst(name, _)) -> Some name
            | _ -> None
        match forLetInfo with
        | None ->
            // No let/const init — normal for loop (var or no init)
            let initCode = match init with Some s -> compileStmt ctx s | None -> HL.seqList []
            // Compile increment TWICE: once for ForLoopIncr (used by continue),
            // once for end-of-loop (avoids sharing HL subtree with same variable names)
            let incrExprForContinue = match incr with
                                      | Some e ->
                                          let (v, pre) = compileExpr ctx e
                                          Some (HL.seqList (pre @ [v]))
                                      | None -> None
            let incrExprForEnd = match incr with
                                 | Some e ->
                                     let (v, pre) = compileExpr ctx e
                                     Some (HL.seqList (pre @ [v]))
                                 | None -> None
            let ctx = { ctx with LoopDepth = ctx.LoopDepth + 1; BlockNestingInLoop = 0; ForLoopIncr = incrExprForContinue }
            let bodyCode = compileStmt ctx body
            let condCheck =
                match cond with
                | Some c ->
                    let (cv, cpre) = compileExpr ctx c
                    let condE = ensureBoolCond c cv
                    HL.seqList(cpre @ [HL.If(condE, HL.seqList [], HL.Break(0, []))])
                | None -> HL.seqList []
            let incrCode = match incrExprForEnd with Some e -> e | None -> HL.seqList []
            let result = HL.Seq(initCode, HL.Loop(HL.seqList [condCheck; bodyCode; incrCode; HL.Continue 0]))
            result
        | Some jsName ->
            // for (let/const i = ...) — per-iteration scoping for closures
            // Two variables: loopName (bridge across iterations) and iterName (per-iteration copy)
            let loopName = fresh ctx (jsName + "_loop")
            let iterName = fresh ctx jsName
            let allFreshLabels = Set.ofList [Id.toLabel loopName; Id.toLabel iterName]
            let baseCtx = { ctx with DeclaredVars = Set.union ctx.DeclaredVars allFreshLabels
                                     FunctionScopeVars = Set.union ctx.FunctionScopeVars allFreshLabels }
            // Init: compile with i → loopName (sets initial value on loop bridge var)
            let initCtx = { baseCtx with Renames = Map.add jsName loopName baseCtx.Renames }
            let initCode = match init with Some s -> compileStmt initCtx s | None -> HL.seqList []
            // Increment: compile with i → loopName (operates on bridge var)
            let incrCtx = initCtx
            let rawIncrExpr =
                match incr with
                | Some e ->
                    let (v, pre) = compileExpr incrCtx e
                    Some (HL.seqList (pre @ [v]))
                | None -> None
            // Body + condition: compile with i → iterName (per-iteration variable)
            let iterCtx = { baseCtx with Renames = Map.add jsName iterName baseCtx.Renames }
            // ForLoopIncr for continue: copy-back + increment
            let copyBack = HL.Set(loopName, HL.Var iterName)
            let forLoopIncr =
                match rawIncrExpr with
                | Some incr -> Some (HL.seqList [copyBack; incr])
                | None -> Some copyBack
            let loopCtx = { iterCtx with LoopDepth = iterCtx.LoopDepth + 1; BlockNestingInLoop = 0; ForLoopIncr = forLoopIncr }
            let bodyCode = compileStmt loopCtx body
            let condCheck =
                match cond with
                | Some c ->
                    let (cv, cpre) = compileExpr iterCtx c
                    let condE = ensureBoolCond c cv
                    HL.seqList(cpre @ [HL.If(condE, HL.seqList [], HL.Break(0, []))])
                | None -> HL.seqList []
            let incrCode = match rawIncrExpr with Some e -> e | None -> HL.seqList []
            // Structure: Let([loopName], undef, Seq(init, Loop(Let([iterName], loopName, ...body...) copyBack incrCode Continue)))
            let loopBody =
                HL.Let([iterName], HL.Var loopName,
                    HL.seqList [condCheck; bodyCode; copyBack])
            let loop = HL.Loop(HL.seqList [loopBody; incrCode; HL.Continue 0])
            HL.Let([loopName], jsUndefined, HL.Seq(initCode, loop))

    // --- For-In ---
    | SForIn(varDecl, obj, body) ->
        let varName = match varDecl with ForVar n | ForLet n | ForConst n | ForExisting n -> n
        let isLetConst = match varDecl with ForLet _ | ForConst _ -> true | _ -> false
        let isExisting = match varDecl with ForExisting _ -> true | _ -> false
        let (hlVarName, ctx) =
            if isLetConst then
                let fn = fresh ctx varName
                let fnLabel = Id.toLabel fn
                (fn, { ctx with Renames = Map.add varName fn ctx.Renames
                                DeclaredVars = Set.add fnLabel ctx.DeclaredVars
                                FunctionScopeVars = Set.add fnLabel ctx.FunctionScopeVars })
            else (resolveName ctx varName, ctx)
        let (o, opre) = compileExpr ctx obj
        let iterTmp = fresh ctx "iter"
        let lenTmp = fresh ctx "len"
        let idxTmp = fresh ctx "idx"
        let one = HL.Const((1L <<< 3) ||| 1L)
        let incrExpr = HL.Set(idxTmp, HL.JsOp(JsAdd, [HL.Var idxTmp; one]))
        let ctx = { ctx with LoopDepth = ctx.LoopDepth + 1; BlockNestingInLoop = 0; ForLoopIncr = Some incrExpr }
        let bodyCode = compileStmt ctx body
        let (lenExpr, lenPre) = emitPropGet ctx (HL.Var iterTmp) "length"
        let (valExpr, valPre) = emitPropGetDyn ctx (HL.Var iterTmp) (HL.Var idxTmp)
        // Write the iteration variable. For ForExisting or ForVar that lives on
        // globalThis, write through globalThis so the body (which reads from
        // globalThis) sees the value. ForLet/ForConst are block-scoped and
        // always use the renamed local variable directly.
        let assignCode =
            if isLetConst then
                // let/const: always write to the block-scoped renamed variable
                [HL.Set(hlVarName, valExpr)]
            elif isExisting then
                match Map.tryFind varName ctx.Renames with
                | Some freshName ->
                    [HL.Set(freshName, valExpr)]
                | None ->
                if Set.contains varName ctx.DeclaredVars && not (Set.contains varName ctx.GlobalVarNames) then
                    [HL.Set(Id.src varName, valExpr)]
                else
                    // Global or undeclared: write through globalThis
                    let valTmp = fresh ctx "fival"
                    [HL.Set(valTmp, valExpr)] @ emitGlobalVarWrite ctx varName (HL.Var valTmp)
            else if Set.contains varName ctx.GlobalVarNames then
                // ForVar at top-level: var is on globalThis, must write through globalThis
                let valTmp = fresh ctx "fival"
                [HL.Set(valTmp, valExpr)] @ emitGlobalVarWrite ctx varName (HL.Var valTmp)
            else
                [HL.Set(hlVarName, valExpr)]
        // Call __forin_keys(obj) which walks the prototype chain
        let forinFnTmp = fresh ctx "fifn"
        let (forinFnExpr, forinPre) = emitGlobalVarRead ctx "__forin_keys"
        let result = HL.seqList (opre @ forinPre @ [
            HL.Set(forinFnTmp, forinFnExpr)
            HL.Set(iterTmp, HL.Call(HL.Var forinFnTmp, [jsUndefined; o]))
        ] @ lenPre @ [
            HL.Set(lenTmp, lenExpr)
            HL.Set(idxTmp, HL.Const((0L <<< 3) ||| 1L))
            HL.Loop(HL.seqList [
                HL.If(HL.JsOp(JsLt, [HL.Var idxTmp; HL.Var lenTmp]),
                    HL.seqList (valPre @ assignCode @ [
                        bodyCode
                        HL.Set(idxTmp, HL.JsOp(JsAdd, [HL.Var idxTmp; one]))
                        HL.Continue 0
                    ]),
                    HL.Break(0, []))
            ])
        ])
        if isLetConst then HL.Let([hlVarName], jsUndefined, result) else result

    // --- For-Of ---
    | SForOf(varDecl, iterable, body) ->
        let varName = match varDecl with ForVar n | ForLet n | ForConst n | ForExisting n -> n
        let isLetConst = match varDecl with ForLet _ | ForConst _ -> true | _ -> false
        let (hlVarName, ctx) =
            if isLetConst then
                let fn = fresh ctx varName
                let fnLabel = Id.toLabel fn
                (fn, { ctx with Renames = Map.add varName fn ctx.Renames
                                DeclaredVars = Set.add fnLabel ctx.DeclaredVars
                                FunctionScopeVars = Set.add fnLabel ctx.FunctionScopeVars })
            else (resolveName ctx varName, ctx)
        let (iter, ipre) = compileExpr ctx iterable
        let arrTmp = fresh ctx "arr"
        let lenTmp = fresh ctx "len"
        let idxTmp = fresh ctx "idx"
        let one = HL.Const((1L <<< 3) ||| 1L)
        let incrExpr = HL.Set(idxTmp, HL.JsOp(JsAdd, [HL.Var idxTmp; one]))
        let ctx = { ctx with LoopDepth = ctx.LoopDepth + 1; BlockNestingInLoop = 0; ForLoopIncr = Some incrExpr }
        let bodyCode = compileStmt ctx body
        let (lenExpr, lenPre) = emitPropGet ctx (HL.Var arrTmp) "length"
        let (valExpr, valPre) = emitPropGetDyn ctx (HL.Var arrTmp) (HL.Var idxTmp)
        // For..of iterates array-like — just index from 0 to length
        let isExisting = match varDecl with ForExisting _ -> true | _ -> false
        let ofAssignCode =
            if isLetConst then
                [HL.Set(hlVarName, valExpr)]
            elif isExisting then
                match Map.tryFind varName ctx.Renames with
                | Some freshName -> [HL.Set(freshName, valExpr)]
                | None ->
                if Set.contains varName ctx.DeclaredVars && not (Set.contains varName ctx.GlobalVarNames) then
                    [HL.Set(Id.src varName, valExpr)]
                else
                    let valTmp = fresh ctx "foval"
                    [HL.Set(valTmp, valExpr)] @ emitGlobalVarWrite ctx varName (HL.Var valTmp)
            else if Set.contains varName ctx.GlobalVarNames then
                let valTmp = fresh ctx "foval"
                [HL.Set(valTmp, valExpr)] @ emitGlobalVarWrite ctx varName (HL.Var valTmp)
            else
                [HL.Set(hlVarName, valExpr)]
        let result = HL.seqList (ipre @ [
            HL.Set(arrTmp, HL.Call(HL.Var(Id.src "__forOf"), [iter]))
        ] @ lenPre @ [
            HL.Set(lenTmp, lenExpr)
            HL.Set(idxTmp, HL.Const((0L <<< 3) ||| 1L))
            HL.Loop(HL.seqList [
                HL.If(HL.JsOp(JsLt, [HL.Var idxTmp; HL.Var lenTmp]),
                    HL.seqList (valPre @ ofAssignCode @ [
                        bodyCode
                        HL.Set(idxTmp, HL.JsOp(JsAdd, [HL.Var idxTmp; one]))
                        HL.Continue 0
                    ]),
                    HL.Break(0, []))
            ])
        ])
        if isLetConst then HL.Let([hlVarName], jsUndefined, result) else result

    // --- Switch ---
    | SSwitch(expr, cases) ->
        let (e, pre) = compileExpr ctx expr
        let switchTmp = fresh ctx "switch"
        let savedLoopDepth = ctx.LoopDepth
        let ctx = { ctx with LoopDepth = ctx.LoopDepth + 1; BlockNestingInLoop = ctx.BlockNestingInLoop + 1 }
        // Compile switch as Block with two-phase approach for correct default handling.
        // Two-phase switch: first find which case index matches, then execute
        // bodies from that index onward (for fall-through). This correctly handles
        // default in the middle — all cases are checked before falling back to default.
        let matchIdx = fresh ctx "midx"
        let defaultIdx = cases |> List.tryFindIndex (fun c -> c.Test.IsNone)
        let numCases = List.length cases
        // Phase 1: find which case index to start executing from
        let idxChecks =
            cases |> List.mapi (fun i case ->
                match case.Test with
                | Some test ->
                    let (t, tpre) = compileExpr ctx test
                    tpre @ [
                        HL.If(HL.Op(ICmp(W64, Eq), [HL.Var matchIdx; HL.Const(int64 numCases <<< 1 ||| 1L)]),
                            HL.If(HL.JsOp(JsStrictEq, [HL.Var switchTmp; t]),
                                HL.Set(matchIdx, HL.Const(int64 i <<< 1 ||| 1L)),
                                HL.seqList []),
                            HL.seqList [])
                    ]
                | None -> []) |> List.collect id
        // If no case matched, fall back to default index
        let defaultFallback =
            match defaultIdx with
            | Some di ->
                [HL.If(HL.Op(ICmp(W64, Eq), [HL.Var matchIdx; HL.Const(int64 numCases <<< 1 ||| 1L)]),
                    HL.Set(matchIdx, HL.Const(int64 di <<< 1 ||| 1L)),
                    HL.seqList [])]
            | None -> []
        // Collect let/const names from all case bodies (switch has single block scope)
        let allCaseStmts = cases |> List.collect (fun c -> c.Body)
        let switchLetConst = collectDirectLetConst allCaseStmts
        let ctx =
            if switchLetConst.IsEmpty then ctx
            else
                let freshNames = switchLetConst |> List.map (fun name -> (name, fresh ctx name))
                let freshLabelSet = freshNames |> List.map (snd >> Id.toLabel) |> Set.ofList
                let newRenames = freshNames |> List.fold (fun m (jsName, hlName) -> Map.add jsName hlName m) ctx.Renames
                { ctx with Renames = newRenames
                           DeclaredVars = Set.union ctx.DeclaredVars freshLabelSet
                           FunctionScopeVars = Set.union ctx.FunctionScopeVars freshLabelSet }
        // Phase 2: execute bodies from matchIdx onward (fall-through)
        let bodyExec =
            cases |> List.mapi (fun i case ->
                let caseBody = case.Body |> List.map (compileStmt ctx) |> HL.seqList
                // Execute if matchIdx <= i (i.e., this case is at or after matched index)
                // Since we use SMI encoding (val <<< 1 ||| 1), compare directly
                let iVal = int64 i <<< 1 ||| 1L
                [HL.If(HL.Op(ICmp(W64, Le), [HL.Var matchIdx; HL.Const(iVal)]),
                    caseBody, HL.seqList [])]
            ) |> List.collect id
        // matchIdx starts at numCases (meaning "no match")
        let initIdx = int64 numCases <<< 1 ||| 1L
        let switchBodyInner = HL.seqList ([HL.Set(matchIdx, HL.Const(initIdx))] @ idxChecks @ defaultFallback @ bodyExec)
        // Wrap with HL.Let bindings for switch-scoped let/const declarations
        let switchBody =
            if switchLetConst.IsEmpty then switchBodyInner
            else
                List.foldBack (fun name acc -> HL.Let([Id.src name], jsUndefined, acc)) switchLetConst switchBodyInner

        HL.seqList (pre @ [HL.Set(switchTmp, e); HL.Block(switchBody)])

    // --- Function declarations ---
    | SFunction(name, parms, body) ->
        compileFunctionDecl ctx name parms body false false

    | SAsyncFunction(name, parms, body) ->
        compileFunctionDecl ctx name parms body true false

    | SGeneratorFunction(name, parms, body) ->
        compileFunctionDecl ctx name parms body false true

    // --- Return ---
    | SReturn(Some expr) ->
        let (v, pre) = compileExpr ctx expr
        match ctx.AsyncPromiseVar with
        | Some _ ->
            // Async function: return a proper JS Promise.resolve(value)
            // Emit: var p = {__state: 0, __value: value, __children: undefined, ...}
            // p.__proto__ = _PromProto
            let promTmp = fresh ctx "aprom"
            let (newObj, newObjPre) = emitNewObject ctx
            let stateKey = getPermanentPropString "__state"
            let valueKey = getPermanentPropString "__value"
            let childrenKey = getPermanentPropString "__children"
            let onFulfilledKey = getPermanentPropString "__onFulfilled"
            let onRejectedKey = getPermanentPropString "__onRejected"
            let protoKey = getPermanentPropString "__proto__"
            let promProto = fresh ctx "pproto"
            let (promProtoExpr, promProtoPre) = emitGlobalVarRead ctx "_PromProto"
            let resolvedSmi = int64 ((0 <<< 3) ||| 1) // Smi(0) = resolved state
            HL.seqList(pre @ newObjPre @ [HL.Set(promTmp, newObj)] @
                [HL.Set(fresh ctx "_", HL.Builtin("obj_set_prop", [HL.Var promTmp; HL.Const stateKey; HL.Const resolvedSmi]))] @
                [HL.Set(fresh ctx "_", HL.Builtin("obj_set_prop", [HL.Var promTmp; HL.Const valueKey; v]))] @
                [HL.Set(fresh ctx "_", HL.Builtin("obj_set_prop", [HL.Var promTmp; HL.Const childrenKey; jsUndefined]))] @
                [HL.Set(fresh ctx "_", HL.Builtin("obj_set_prop", [HL.Var promTmp; HL.Const onFulfilledKey; jsUndefined]))] @
                [HL.Set(fresh ctx "_", HL.Builtin("obj_set_prop", [HL.Var promTmp; HL.Const onRejectedKey; jsUndefined]))] @
                promProtoPre @
                [HL.Set(promProto, promProtoExpr)] @
                [HL.Set(fresh ctx "_", HL.Builtin("obj_set_prop", [HL.Var promTmp; HL.Const protoKey; HL.Var promProto]))] @
                [HL.Return [HL.Var promTmp]])
        | None ->
            HL.seqList (pre @ [HL.Return [v]])

    | SReturn None ->
        match ctx.AsyncPromiseVar with
        | Some _ ->
            // Async function: return Promise.resolve(undefined)
            let promTmp = fresh ctx "aprom"
            let (newObj, newObjPre) = emitNewObject ctx
            let stateKey = getPermanentPropString "__state"
            let valueKey = getPermanentPropString "__value"
            let childrenKey = getPermanentPropString "__children"
            let onFulfilledKey = getPermanentPropString "__onFulfilled"
            let onRejectedKey = getPermanentPropString "__onRejected"
            let protoKey = getPermanentPropString "__proto__"
            let promProto = fresh ctx "pproto"
            let (promProtoExpr, promProtoPre) = emitGlobalVarRead ctx "_PromProto"
            let resolvedSmi = int64 ((0 <<< 3) ||| 1) // Smi(0) = resolved state
            HL.seqList(newObjPre @ [HL.Set(promTmp, newObj)] @
                [HL.Set(fresh ctx "_", HL.Builtin("obj_set_prop", [HL.Var promTmp; HL.Const stateKey; HL.Const resolvedSmi]))] @
                [HL.Set(fresh ctx "_", HL.Builtin("obj_set_prop", [HL.Var promTmp; HL.Const valueKey; jsUndefined]))] @
                [HL.Set(fresh ctx "_", HL.Builtin("obj_set_prop", [HL.Var promTmp; HL.Const childrenKey; jsUndefined]))] @
                [HL.Set(fresh ctx "_", HL.Builtin("obj_set_prop", [HL.Var promTmp; HL.Const onFulfilledKey; jsUndefined]))] @
                [HL.Set(fresh ctx "_", HL.Builtin("obj_set_prop", [HL.Var promTmp; HL.Const onRejectedKey; jsUndefined]))] @
                promProtoPre @
                [HL.Set(promProto, promProtoExpr)] @
                [HL.Set(fresh ctx "_", HL.Builtin("obj_set_prop", [HL.Var promTmp; HL.Const protoKey; HL.Var promProto]))] @
                [HL.Return [HL.Var promTmp]])
        | None ->
            HL.Return [jsUndefined]

    // --- Break/Continue ---
    | SBreak labelOpt ->
        let breakExpr =
            match labelOpt with
            | Some label ->
                match Map.tryFind label ctx.Labels with
                | Some (labelDepth, _) ->
                    let depth = ctx.LoopDepth - labelDepth - 1
                    HL.Break(depth, [])
                | None -> HL.Break(0, [])
            | None -> HL.Break(0, [])
        // Prepend pending finally calls that the break exits past
        let breakDepth = match breakExpr with HL.Break(d, _) -> d | _ -> 0
        let targetLoopDepth = ctx.LoopDepth - breakDepth - 1
        let applicableCalls = ctx.PendingFinallyCalls |> List.choose (fun (call, tryLoopDepth) ->
            if targetLoopDepth < tryLoopDepth then Some call else None)
        match applicableCalls with
        | [] -> breakExpr
        | calls -> HL.seqList (calls @ [breakExpr])

    | SContinue labelOpt ->
        // First determine the continue depth
        let contDepth =
            match labelOpt with
            | Some label ->
                match Map.tryFind label ctx.Labels with
                | Some (labelDepth, _) -> ctx.LoopDepth - labelDepth - 1
                | None -> ctx.BlockNestingInLoop
            | None -> ctx.BlockNestingInLoop
        let incrExpr =
            match labelOpt with
            | Some label ->
                match Map.tryFind label ctx.Labels with
                | Some (_, incrOpt) -> incrOpt
                | None -> ctx.ForLoopIncr
            | None -> ctx.ForLoopIncr
        // Prepend pending finally calls that the continue exits past
        // Finally must run BEFORE the for-loop increment
        let targetLoopDepth = ctx.LoopDepth - contDepth  // continue targets same loop, not parent
        let applicableCalls = ctx.PendingFinallyCalls |> List.choose (fun (call, tryLoopDepth) ->
            if targetLoopDepth <= tryLoopDepth then Some call else None)
        let contExpr =
            match incrExpr with
            | Some incr -> HL.Seq(incr, HL.Continue contDepth)
            | None -> HL.Continue contDepth
        match applicableCalls with
        | [] -> contExpr
        | calls ->
            // For continue: calls must run before increment
            match incrExpr with
            | Some incr -> HL.seqList (applicableCalls @ [incr; HL.Continue contDepth])
            | None -> HL.seqList (applicableCalls @ [HL.Continue contDepth])

    // --- Throw ---
    | SThrow expr ->
        let (v, pre) = compileExpr ctx expr
        HL.seqList (pre @ [HL.Throw(0, [v])])

    // --- Try/Catch/Finally ---
    | STry(tryBody, exnVar, catchBody, finallyBody) ->
        // Alpha-rename let/const in a block of statements, returning (ctx', wrapFn)
        // where wrapFn wraps compiled code with HL.Let bindings for the fresh names
        let alphaRenameLetConst stmts baseCtx =
            enterDirectLetConstScope stmts baseCtx
        // In generator bodies, use inline finally (no letrec function) to avoid
        // boxing bugs where closure conversion of the fin function + generator CPS
        // continuations interact badly. Outside generators, use letrec for efficiency.
        let useInlineFinally = ctx.GeneratorStateVar.IsSome

        // For try/finally, allocate the finally function name BEFORE compiling the try body
        // so that break/continue inside try can call it via PendingFinallyCalls
        let finFuncName = match finallyBody with
                          | Some _ when not useInlineFinally -> Some (fresh ctx "fin")
                          | _ -> None
        let thisVar = HL.Var ctx.ThisIdent
        let finCallExpr = match finFuncName with Some fn -> Some (HL.Call(HL.Var fn, [thisVar])) | None -> None

        // For inline finally in generators, compile the finally stmts now so we can use
        // the compiled code as the PendingFinallyCalls expression
        let inlineFinallyCode =
            match finallyBody with
            | Some finallyStmts when useInlineFinally ->
                let finCtx, finWrap = alphaRenameLetConst finallyStmts ctx
                Some (finallyStmts |> List.map (compileStmt finCtx) |> HL.seqList |> finWrap)
            | _ -> None

        let tryCtx0, tryWrap = alphaRenameLetConst tryBody ctx
        let pendingExpr = match finCallExpr with
                          | Some fc -> Some fc
                          | None -> match inlineFinallyCode with Some fc -> Some fc | None -> None
        let tryCtx = match pendingExpr with
                     | Some fc -> { tryCtx0 with PendingFinallyCalls = (fc, ctx.LoopDepth) :: tryCtx0.PendingFinallyCalls }
                     | None -> tryCtx0
        let tryCode = tryBody |> List.map (compileStmt tryCtx) |> HL.seqList |> tryWrap

        match finallyBody with
        | Some finallyStmts ->
            // === Finally desugaring ===
            // JS finally must run on normal completion, return, and throw.
            let finExnVar = fresh ctx "finEx"

            // Check if the finally body contains a return statement.
            // If so, per JS spec, finally's return overrides try/catch's return.
            let rec stmtContainsReturn s =
                match s with
                | SReturn _ -> true
                | SIf(_, thn, els) ->
                    stmtContainsReturn thn
                    || (match els with Some e -> stmtContainsReturn e | None -> false)
                | SBlock stmts' -> stmts' |> List.exists stmtContainsReturn
                | SLabel(_, inner) -> stmtContainsReturn inner
                | STry(t, _, c, f) ->
                    t |> List.exists stmtContainsReturn
                    || c |> List.exists stmtContainsReturn
                    || (match f with Some fs -> fs |> List.exists stmtContainsReturn | None -> false)
                | SSwitch(_, cases) ->
                    cases |> List.exists (fun sc -> sc.Body |> List.exists stmtContainsReturn)
                // Don't recurse into function bodies — those are inner functions
                | SFunction _ -> false
                | _ -> false
            let finallyHasReturn = finallyStmts |> List.exists stmtContainsReturn

            // Compile finally body (reuse inlineFinallyCode if available)
            let finallyCode =
                match inlineFinallyCode with
                | Some code -> code
                | None ->
                    let finCtx, finWrap = alphaRenameLetConst finallyStmts ctx
                    finallyStmts |> List.map (compileStmt finCtx) |> HL.seqList |> finWrap

            // When finally has its own return, use flag vars to communicate the override.
            // finDidReturn: false = no, true = yes
            // finRetVal: the value from finally's return
            let finDidReturn = if finallyHasReturn then Some (fresh ctx "finDid") else None
            let finRetVal = if finallyHasReturn then Some (fresh ctx "finVal") else None

            // Transform HL.Return inside the finally code (for inline mode):
            // Instead of returning from the function, set the flag + value.
            let rec transformFinallyReturns (e: HL.Expr) : HL.Expr =
                match e with
                | HL.Return values ->
                    let retVal = match values with [v] -> v | [] -> jsUndefined | _ -> List.head values
                    HL.seqList [
                        HL.Set(finDidReturn.Value, HL.Lit(HL.LBool true))
                        HL.Set(finRetVal.Value, retVal)
                    ]
                | HL.LetRec(bindings, body) ->
                    HL.LetRec(bindings, transformFinallyReturns body)
                | HL.Lambda _ -> e
                | HL.Seq(a, b) -> HL.Seq(transformFinallyReturns a, transformFinallyReturns b)
                | HL.Let(names, value, body) -> HL.Let(names, transformFinallyReturns value, transformFinallyReturns body)
                | HL.Set(name, value) -> HL.Set(name, transformFinallyReturns value)
                | HL.If(c, t, el) -> HL.If(transformFinallyReturns c, transformFinallyReturns t, transformFinallyReturns el)
                | HL.Block(body) -> HL.Block(transformFinallyReturns body)
                | HL.Loop(body) -> HL.Loop(transformFinallyReturns body)
                | HL.Try(body, catches, catchAll) ->
                    HL.Try(transformFinallyReturns body,
                           catches |> List.map (fun (tag, binds, handler) -> (tag, binds, transformFinallyReturns handler)),
                           catchAll |> Option.map transformFinallyReturns)
                | _ -> e

            let finallyCodeForFin =
                if finallyHasReturn then transformFinallyReturns finallyCode
                else finallyCode

            // Build finCall: either a function call (letrec mode) or inline code (generator mode)
            let finCall =
                if useInlineFinally then finallyCode
                else HL.Call(HL.Var finFuncName.Value, [thisVar])

            // After running finally: check if finally did its own return
            let finCallThenCheckReturn retExpr =
                if finallyHasReturn then
                    HL.Seq(finCall,
                        HL.If(HL.Var finDidReturn.Value,
                            HL.Return [HL.Var finRetVal.Value],
                            retExpr))
                else
                    HL.Seq(finCall, retExpr)

            // Transform HL.Return → run finally then return (unless fin overrides)
            // Does NOT recurse into LetRec/Lambda bodies (inner function returns)
            let rec transformReturns (e: HL.Expr) : HL.Expr =
                match e with
                | HL.Return values ->
                    let retVal = match values with [v] -> v | [] -> jsUndefined | _ -> List.head values
                    // Evaluate retVal first, then call finally, then return
                    let tmp = fresh ctx "retv"
                    HL.Let([tmp], retVal,
                        finCallThenCheckReturn (HL.Return [HL.Var tmp]))
                | HL.LetRec(bindings, body) ->
                    HL.LetRec(bindings, transformReturns body)
                | HL.Lambda _ -> e
                | HL.Seq(a, b) -> HL.Seq(transformReturns a, transformReturns b)
                | HL.Let(names, value, body) -> HL.Let(names, transformReturns value, transformReturns body)
                | HL.Set(name, value) -> HL.Set(name, transformReturns value)
                | HL.If(c, t, el) -> HL.If(transformReturns c, transformReturns t, transformReturns el)
                | HL.Block(body) -> HL.Block(transformReturns body)
                | HL.Loop(body) -> HL.Loop(transformReturns body)
                | HL.Try(body, catches, catchAll) ->
                    HL.Try(transformReturns body,
                           catches |> List.map (fun (tag, binds, handler) -> (tag, binds, transformReturns handler)),
                           catchAll |> Option.map transformReturns)
                | _ -> e

            let hasCatchClause = exnVar <> ""  // empty string = no catch clause (parser convention)

            let innerCode =
                if hasCatchClause then
                    // try { BODY } catch(e) { CATCH } finally { FIN }
                    // Inner try-catch with returns transformed in both bodies
                    // Catch variable is block-scoped — rename it to avoid conflict with outer vars
                    let catchId = Id.gen (exnVar + "_catch")
                    let catchCtx0, catchWrap = alphaRenameLetConst catchBody ctx
                    let catchCtx = { catchCtx0 with Renames = Map.add exnVar catchId catchCtx0.Renames }
                    let catchCode = catchBody |> List.map (compileStmt catchCtx) |> HL.seqList |> catchWrap
                    HL.Try(transformReturns tryCode,
                           [(0, [catchId], transformReturns catchCode)], None)
                else
                    // try { BODY } finally { FIN } (no catch clause)
                    transformReturns tryCode

            // Outer: try { inner } catch(finEx) { fin(); rethrow (unless fin overrides) }
            let outerHandler =
                if finallyHasReturn then
                    HL.Seq(finCall,
                        HL.If(HL.Var finDidReturn.Value,
                            HL.Return [HL.Var finRetVal.Value],
                            HL.Throw(0, [HL.Var finExnVar])))
                else
                    HL.Seq(finCall, HL.Throw(0, [HL.Var finExnVar]))
            let outerTry = HL.Try(innerCode, [(0, [finExnVar], outerHandler)], None)

            // Normal completion path
            let normalCompletion =
                if finallyHasReturn then
                    HL.Seq(finCall,
                        HL.If(HL.Var finDidReturn.Value,
                            HL.Return [HL.Var finRetVal.Value],
                            jsUndefined))
                else finCall

            if useInlineFinally then
                // Generator mode: inline finally code, no letrec function
                let body = HL.Seq(outerTry, normalCompletion)
                if finallyHasReturn then
                    HL.Let([finDidReturn.Value], HL.Lit(HL.LBool false),
                        HL.Let([finRetVal.Value], jsUndefined, body))
                else body
            else
                // Non-generator mode: letrec fin function
                let finFuncName = finFuncName.Value
                let finThisParam = Id.gen "this"
                let body = HL.LetRec(
                                [(finFuncName, [finThisParam], None, HL.Seq(finallyCodeForFin, jsUndefined))],
                                HL.Seq(outerTry, normalCompletion))
                if finallyHasReturn then
                    HL.Let([finDidReturn.Value], HL.Lit(HL.LBool false),
                        HL.Let([finRetVal.Value], jsUndefined, body))
                else body

        | None ->
            // No finally — simple try/catch
            // Catch variable is block-scoped — rename to avoid conflict with outer vars
            let catchId = Id.gen (exnVar + "_catch")
            let catchCtx0, catchWrap = alphaRenameLetConst catchBody ctx
            let catchCtx = { catchCtx0 with Renames = Map.add exnVar catchId catchCtx0.Renames }
            let catchCode = catchBody |> List.map (compileStmt catchCtx) |> HL.seqList |> catchWrap
            HL.Try(tryCode, [(0, [catchId], catchCode)], None)

    // --- Label ---
    | SLabel(label, inner) ->
        match inner with
        | SFor(_, _, incr, _) ->
            // Labeled for-loop: pre-compute the increment for labeled continue
            let incrExpr = match incr with
                           | Some e -> let (v, pre) = compileExpr ctx e in Some (HL.seqList (pre @ [v]))
                           | None -> None
            let ctx = { ctx with Labels = Map.add label (ctx.LoopDepth, incrExpr) ctx.Labels }
            compileStmt ctx inner
        | SWhile _ | SDoWhile _ | SForIn _ | SForOf _ ->
            // Labeled loop (no increment to capture)
            let ctx = { ctx with Labels = Map.add label (ctx.LoopDepth, None) ctx.Labels }
            compileStmt ctx inner
        | _ ->
            // Non-loop label: use Block
            let savedLabels = ctx.Labels
            let ctx = { ctx with Labels = Map.add label (ctx.LoopDepth, None) ctx.Labels; LoopDepth = ctx.LoopDepth + 1; BlockNestingInLoop = ctx.BlockNestingInLoop + 1 }
            let result = compileStmt ctx inner
            HL.Block(result)

    // --- With statement (desugared to scope check) ---
    | SWith(expr, body) ->
        let withVar = "__with_" + string ctx.LoopDepth
        let (objVal, objPre) = compileExpr ctx expr
        // Pass enclosing scope names (params, vars) so with-desugaring doesn't rewrite them
        let enclosingScope = ctx.Renames |> Map.toSeq |> Seq.map fst |> Set.ofSeq
        let desugaredBody = Js.Lang.Ast.desugarWithBody withVar enclosingScope body
        let withVarId = Id.src withVar
        let bodyCtx = { ctx with Renames = Map.add withVar withVarId ctx.Renames }
        // Handle let/const declarations in with body (same as SBlock)
        let letConstNames = collectDirectLetConst desugaredBody
        let bodyCtx, letConstBindings =
            if letConstNames.IsEmpty then bodyCtx, []
            else
                let scopedNames = letConstNames |> Set.ofList
                let ctx' =
                    { bodyCtx with
                        DeclaredVars = Set.union bodyCtx.DeclaredVars scopedNames
                        FunctionScopeVars = Set.union bodyCtx.FunctionScopeVars scopedNames }
                ctx', (letConstNames |> List.map (fun name -> (name, Id.src name)))
        let bodyCode = desugaredBody |> List.map (compileStmt bodyCtx) |> HL.seqList
        let bodyWithLetConst =
            List.foldBack (fun (_, hlName) acc -> HL.Let([hlName], jsUndefined, acc)) letConstBindings bodyCode
        HL.seqList (objPre @ [HL.Let([withVarId], objVal, bodyWithLetConst)])

    // --- Empty ---
    | SEmpty -> HL.seqList []

    // --- Import/Export (handled at module level) ---
    | SImport _ -> HL.seqList []
    | SExport(ExportDecl inner) -> compileStmt ctx inner
    | SExport _ -> HL.seqList []
    | SPrivateSymbolDecl _ ->
        // Symbol creation is handled by HL.Let bindings at the program top level
        HL.seqList []

    | SExportDefault expr ->
        let (v, pre) = compileExpr ctx expr
        HL.seqList (pre @ [HL.Set(Id.src"default", v)])

/// Compile a function declaration as a LetRec binding
and private compileFunctionDecl (ctx: CompileCtx) (name: string) (parms: string list) (body: Stmt list) (isAsync: bool) (isGenerator: bool) : HL.Expr =
    // Clean rest params
    let (cleanParms, restParam) =
        match parms with
        | [] -> ([], None)
        | _ ->
            let last = List.last parms
            if last.StartsWith("...") then
                let restName = last.Substring(3)
                (parms |> List.take (parms.Length - 1), Some restName)
            else
                (parms, None)

    let thisParam = Id.gen "this"
    let allParams = thisParam :: (cleanParms |> List.map Id.src)
    let funcNameId = resolveName ctx name

    ctx.FunctionParamCounts.[name] <- cleanParms.Length
    let restParamId = restParam |> Option.map Id.src
    match restParam with
    | Some _ -> ctx.RestParamFunctions.[name] <- cleanParms.Length
    | None -> ()

    // Generator declarations use compileGeneratorFunction (same as generator expressions)
    if isGenerator then
        compileGeneratorFunction ctx funcNameId allParams cleanParms restParamId body |> ignore
        HL.seqList []
    else

    // Collect declared names in function body (var + functions only — they hoist)
    let bodyDeclared = collectAllDeclaredNames body
    let bodyLetConst = collectDirectLetConst body |> Set.ofList

    // Create inner context — inherit parent Renames for captured block-scoped vars,
    // but remove entries shadowed by local declarations
    let paramJsNames = allParams |> List.map Id.name |> Set.ofList
    let restJsName = match restParam with Some r -> Set.singleton r | None -> Set.empty
    let ownVarJsNames = Set.union paramJsNames
                            (Set.union bodyDeclared
                                (Set.union bodyLetConst restJsName))
    let capturedRenames = ctx.Renames |> Map.filter (fun k _ -> not (Set.contains k ownVarJsNames))
    let capturedHlNames = capturedRenames |> Map.toList |> List.map (snd >> Id.toLabel) |> Set.ofList
    let ownVars = Set.union ownVarJsNames capturedHlNames
    let innerFuncScope = Set.union ctx.FunctionScopeVars ownVars
    let innerRenames = capturedRenames
    let varHoistNames = collectVarHoistNames body
    let bodyLetConstNames = collectDirectLetConst body
    let innerCtx = { ctx with
                        DeclaredVars = innerFuncScope
                        Renames = innerRenames
                        FunctionScopeVars = innerFuncScope
                        GlobalVarNames = Set.difference ctx.GlobalVarNames ownVars
                        ThisIdent = thisParam
                        LoopDepth = 0
                        BlockNestingInLoop = 0
                        Labels = Map.empty
                        ForLoopIncr = None
                        Functions = ResizeArray()
                        AsyncPromiseVar = if isAsync then Some (fresh ctx "asyncProm") else None
                        GeneratorStateVar = None }

    // Compile function body
    let bodyExpr = compileBody innerCtx body restParamId cleanParms.Length isAsync false

    // Hoist var declarations and body-level let/const to the top of the function body.
    let innerFuncs = List.ofSeq innerCtx.Functions
    let innerBody =
        if List.isEmpty innerFuncs then bodyExpr
        else HL.LetRec(innerFuncs |> List.rev, bodyExpr)
    let bodyLetNames3 = collectDirectLetConst body
    let withLetConst =
        List.foldBack (fun vname acc -> HL.Let([Id.src vname], jsUndefined, acc)) bodyLetNames3 innerBody
    let fullBody =
        List.foldBack (fun vname acc -> HL.Let([Id.src vname], jsUndefined, acc)) varHoistNames withLetConst

    // Add to parent's Functions list
    ctx.Functions.Add((funcNameId, allParams, restParamId, fullBody))

    // Function declarations in JS evaluate to undefined
    HL.seqList []

// ============================================================================
// Shape Pre-registration
// ============================================================================

/// Pre-register shapes from all object literals in the program
let rec private preRegisterShapesExpr (shapes: ShapeRegistryAdapter) (expr: Expr) : unit =
    match expr with
    | EObject props ->
        let hasComputed = props |> List.exists (fun (k, _) -> match k with PropExpr _ -> true | _ -> false)
        let hasSpread = props |> List.exists (fun (k, _) -> match k with PropSpread -> true | _ -> false)
        if not hasComputed && not hasSpread then
            let layout = props |> List.mapi (fun i (k, _) ->
                (match k with PropName n | PropGetter n | PropSetter n -> n | PropExpr _ | PropSpread -> ""), i) |> Map.ofList
            shapes.GetOrCreate(layout)
        props |> List.iter (fun (k, v) ->
            match k with PropExpr e -> preRegisterShapesExpr shapes e | _ -> ()
            preRegisterShapesExpr shapes v)
    | EArray elems -> elems |> List.iter (preRegisterShapesExpr shapes)
    | EBinary(_, l, r) -> preRegisterShapesExpr shapes l; preRegisterShapesExpr shapes r
    | EUnary(_, e) -> preRegisterShapesExpr shapes e
    | ECall(callee, args) ->
        preRegisterShapesExpr shapes callee
        args |> List.iter (preRegisterShapesExpr shapes)
    | EProperty(e, _) -> preRegisterShapesExpr shapes e
    | EAssign(l, r) -> preRegisterShapesExpr shapes l; preRegisterShapesExpr shapes r
    | ECompoundAssign(_, l, r) -> preRegisterShapesExpr shapes l; preRegisterShapesExpr shapes r
    | ETernary(c, t, e) ->
        preRegisterShapesExpr shapes c; preRegisterShapesExpr shapes t; preRegisterShapesExpr shapes e
    | EIndex(a, i) -> preRegisterShapesExpr shapes a; preRegisterShapesExpr shapes i
    | ENew(c, args) -> preRegisterShapesExpr shapes c; args |> List.iter (preRegisterShapesExpr shapes)
    | EFunction(_, _, body) | EArrowFunction(_, body) | EAsyncFunction(_, _, body) | EGeneratorFunction(_, _, body) ->
        body |> List.iter (preRegisterShapesStmt shapes)
    | ETemplateLiteral(_, exprs) -> exprs |> List.iter (preRegisterShapesExpr shapes)
    | ESpread e -> preRegisterShapesExpr shapes e
    | EComma exprs -> exprs |> List.iter (preRegisterShapesExpr shapes)
    | _ -> ()

and private preRegisterShapesStmt (shapes: ShapeRegistryAdapter) (stmt: Stmt) : unit =
    match stmt with
    | SVar(_, Some e) | SLet(_, Some e) | SConst(_, e) -> preRegisterShapesExpr shapes e
    | SVar(_, None) | SLet(_, None) -> ()
    | SExpr e -> preRegisterShapesExpr shapes e
    | SBlock stmts | SSeq stmts -> stmts |> List.iter (preRegisterShapesStmt shapes)
    | SIf(c, t, e) ->
        preRegisterShapesExpr shapes c
        preRegisterShapesStmt shapes t
        e |> Option.iter (preRegisterShapesStmt shapes)
    | SWhile(c, b) -> preRegisterShapesExpr shapes c; preRegisterShapesStmt shapes b
    | SDoWhile(b, c) -> preRegisterShapesExpr shapes c; preRegisterShapesStmt shapes b
    | SFor(init, cond, incr, body) ->
        init |> Option.iter (preRegisterShapesStmt shapes)
        cond |> Option.iter (preRegisterShapesExpr shapes)
        incr |> Option.iter (preRegisterShapesExpr shapes)
        preRegisterShapesStmt shapes body
    | SReturn(Some e) -> preRegisterShapesExpr shapes e
    | SReturn None -> ()
    | SFunction(_, _, body) | SAsyncFunction(_, _, body) | SGeneratorFunction(_, _, body) ->
        body |> List.iter (preRegisterShapesStmt shapes)
    | SThrow e -> preRegisterShapesExpr shapes e
    | STry(tryBody, _, catchBody, finallyBody) ->
        tryBody |> List.iter (preRegisterShapesStmt shapes)
        catchBody |> List.iter (preRegisterShapesStmt shapes)
        finallyBody |> Option.iter (List.iter (preRegisterShapesStmt shapes))
    | SSwitch(expr, cases) ->
        preRegisterShapesExpr shapes expr
        for case in cases do
            case.Test |> Option.iter (preRegisterShapesExpr shapes)
            case.Body |> List.iter (preRegisterShapesStmt shapes)
    | SForIn(_, obj, body) -> preRegisterShapesExpr shapes obj; preRegisterShapesStmt shapes body
    | SForOf(_, iterable, body) -> preRegisterShapesExpr shapes iterable; preRegisterShapesStmt shapes body
    | SBreak _ | SContinue _ | SEmpty -> ()
    | SWith(expr, body) -> preRegisterShapesExpr shapes expr; body |> List.iter (preRegisterShapesStmt shapes)
    | SLabel(_, inner) -> preRegisterShapesStmt shapes inner
    | SExport(ExportDecl inner) -> preRegisterShapesStmt shapes inner
    | SExport _ -> ()
    | SExportDefault e -> preRegisterShapesExpr shapes e
    | SImport _ | SPrivateSymbolDecl _ -> ()

// ============================================================================
// Program Compilation (Entry Points)
// ============================================================================

/// Last compilation's function name → FuncTable index mapping
let mutable private lastFuncTableIndices: Map<string, int> = Map.empty

/// Get the FuncTable indices from the last compileProgramToIR call
let getLastFuncTableIndices () = lastFuncTableIndices

/// Get JS-visible name for a function ident (used by LowerToLowIR for function.name)
let getFuncExprJsName (label: string) : string option =
    match funcExprJsNames.TryGetValue(label) with
    | true, n -> Some n
    | false, _ -> None

/// Compile JS program to IR Module (functions + main)
let compileProgramToIRWithRegistryWithOptions
    (allowGlobalConstFold: bool)
    (preferBuiltinNamedGet: bool)
    (shapeRegistry: Js.Object.Shape.ShapeRegistry)
    (program: Program)
    : HL.Module =
    let shapes = ShapeRegistryAdapter(shapeRegistry)
    let ctx =
        { makeCtx shapes with
            AllowGlobalConstFold = allowGlobalConstFold
            PreferBuiltinNamedGet = preferBuiltinNamedGet }

    // Generated function labels restart from a fresh counter on each compile, so
    // this name table must not leak across sequential page-script compilations.
    funcExprJsNames.Clear()
    // Clear private symbol idents from previous compilations
    privateSymbolIdents.Clear()

    // Pre-register shapes from all object literals
    program |> List.iter (preRegisterShapesStmt shapes)

    // Flatten top-level SBlocks/SSeqs that start with SFunction
    let program =
        program |> List.collect (function
            | SBlock(stmts) when (match stmts with SFunction _ :: _ -> true | _ -> false) -> stmts
            | SSeq(stmts) -> stmts
            | s -> [s])

    // Lift simple top-level `var x = function(){...}` initializers into real
    // top-level function declarations so the lazy pipeline can treat them as
    // deferrable bindings instead of burying them inside the giant wrapper body.
    let liftedProgram =
        program
        |> List.map (function
            | SVar(name, Some(EFunction(None, parms, body))) -> SFunction(name, parms, body)
            | SVar(name, Some(EAsyncFunction(None, parms, body))) -> SAsyncFunction(name, parms, body)
            | SVar(name, Some(EGeneratorFunction(None, parms, body))) -> SGeneratorFunction(name, parms, body)
            | stmt -> stmt)

    // Separate function declarations from other statements
    let (funcStmts, mainStmts) =
        liftedProgram |> List.partition (function
            | SFunction _ | SAsyncFunction _ | SGeneratorFunction _ -> true
            | _ -> false)

    // Collect all function names
    let funcNames =
        funcStmts |> List.choose (function
            | SFunction(name, _, _) | SAsyncFunction(name, _, _) | SGeneratorFunction(name, _, _) -> Some name
            | _ -> None)
        |> Set.ofList

    // Collect all declared names in the top-level scope (var + functions hoist)
    let declaredVars = collectAllDeclaredNames liftedProgram
    // Also include top-level let/const in declaredVars so they compile as local vars
    let topLetConst = collectDirectLetConst mainStmts |> Set.ofList
    let declaredVars = Set.union declaredVars topLetConst

    // Collect top-level var names that live on globalThis
    // Must recurse into all compound statements (try/if/for/while/switch)
    // because var declarations hoist to function scope in JS
    let globalVarNames = collectVarHoistNames mainStmts |> Set.ofList

    // DEBUG: dump top-level scope info for module graph
    if declaredVars.Count > 10 then
        let shortNames = declaredVars |> Set.filter (fun n -> n.Length <= 2) |> Set.toList
        if shortNames.Length > 0 then
            eprintfn "[MODGRAPH-DBG] declaredVars has %d names, %d short (<=2 chars): %s" declaredVars.Count shortNames.Length (String.concat ", " (List.truncate 50 shortNames))
        let globalShort = globalVarNames |> Set.filter (fun n -> n.Length <= 2) |> Set.toList
        if globalShort.Length > 0 then
            eprintfn "[MODGRAPH-DBG] globalVarNames has %d short: %s" globalShort.Length (String.concat ", " (List.truncate 50 globalShort))

    // Initialize context
    // Include top-level let/const and top-level function declarations in
    // FunctionScopeVars so nested function bodies capture them lexically
    // instead of reading them back from globalThis.
    // Without this, helpers declared at top level of the bridge prelude can
    // be compiled as globalThis reads inside other bridge functions, which is
    // wrong for sibling function references like bridgeWrapNode/bridgeProtoForTag.
    let topFunctionScopeVars =
        Set.union topLetConst funcNames
    let ctx =
        { ctx with
            DeclaredVars = declaredVars
            GlobalVarNames = globalVarNames
            FunctionScopeVars = topFunctionScopeVars
            IsStrictMode = hasUseStrictDirective mainStmts }

    // Pre-create idents for all private symbol declarations (must happen before
    // hoisted functions are compiled, since they may reference EPrivateSymbol)
    let rec collectPrivateSymbolDecls stmts =
        for stmt in stmts do
            match stmt with
            | SPrivateSymbolDecl id ->
                if not (privateSymbolIdents.ContainsKey(id)) then
                    privateSymbolIdents.[id] <- fresh ctx "ps"
            | SBlock ss | SSeq ss -> collectPrivateSymbolDecls ss
            | _ -> ()
    collectPrivateSymbolDecls liftedProgram

    // Compile function declarations
    let funcInitCode = funcStmts |> List.map (compileStmt ctx)

    // Emit globalThis assignment for top-level functions
    let globalFuncNames = funcNames |> Set.toList
    let globalSets =
        if globalFuncNames.IsEmpty then []
        else
            globalFuncNames |> List.collect (fun name -> emitGlobalVarSet ctx name)

    // Compile main code
    // Global vars now write directly to globalThis via the SVar handler,
    // so no separate emitGlobalVarSet is needed.
    let compileMainStmt stmt = compileStmt ctx stmt

    let compileMainStmts stmts =
        match List.rev stmts with
        | [] -> HL.seqList []
        | lastStmt :: restRev ->
            let rest = List.rev restRev
            let restCompiled = rest |> List.map compileMainStmt
            let lastCompiled =
                match lastStmt with
                | SExpr expr ->
                    let (e, pre) = compileExpr ctx expr
                    HL.seqList(pre @ [HL.Return [e]])
                | other -> compileMainStmt other
            HL.seqList(restCompiled @ [lastCompiled])

    // Build main body
    let mainBody = HL.seqList (funcInitCode @ globalSets @ [compileMainStmts mainStmts])
    let (liftedMainFuncs, mainBody) = hoistTopLevelLetRecBindings mainBody

    let funcs = (List.ofSeq ctx.Functions |> List.rev) @ liftedMainFuncs

    // Save FuncTable indices for post-JIT patching
    let ftIndices = System.Collections.Generic.Dictionary<string, int>()
    for kv in ctx.FuncTableIndices do
        ftIndices.[kv.Key] <- kv.Value
    lastFuncTableIndices <- ftIndices |> Seq.map (fun kv -> (kv.Key, kv.Value)) |> Map.ofSeq

    // Hoist var declarations and let/const with proper HL.Let bindings.
    // Global vars write to globalThis (property set, not HL.Set).
    // Local vars/let/const get HL.Let bindings so HL.Set always targets bound vars.
    let varHoistNames = collectVarHoistNames mainStmts
    let topLetConstNames = collectDirectLetConst mainStmts
    let (localVarHoists, globalVarHoists) =
        varHoistNames |> List.partition (fun name -> not (Set.contains name globalVarNames))
    // NOTE: Do NOT hoist global vars to undefined on globalThis.
    // In standard JS, CreateGlobalVarBinding only creates the binding if it doesn't exist.
    // Writing undefined here would clobber values set by earlier scripts/sections
    // (e.g. bridge prelude section N+1 wiping globals set by section N).
    // Reading a non-existent globalThis property already returns undefined,
    // so the hoisting behavior is correct without the write.
    let globalVarHoistCode : HL.Expr list = []

    let mainWithFuncs =
        if List.isEmpty funcs then mainBody
        else HL.LetRec(funcs, mainBody)
    let topLetNames = collectDirectLetConst mainStmts
    let withLetConst =
        List.foldBack (fun name acc -> HL.Let([Id.src name], jsUndefined, acc)) topLetNames mainWithFuncs
    let withVarHoists =
        List.foldBack (fun name acc -> HL.Let([Id.src name], jsUndefined, acc)) localVarHoists withLetConst
    let withGlobalHoists =
        if globalVarHoistCode.IsEmpty then withVarHoists
        else HL.seqList(globalVarHoistCode @ [withVarHoists])
    // Wrap with HL.Let bindings for private field symbols (initialized via symbol_alloc builtin)
    let withPrivateSymbols =
        privateSymbolIdents |> Seq.fold (fun acc kv ->
            HL.Let([kv.Value], HL.Builtin("symbol_alloc", [HL.Const 0L]), acc)
        ) withGlobalHoists
    // Declare globalThis once at function top — GC forwards this stack slot automatically
    let withThisDecl =
        HL.Let([ctx.ThisIdent], HL.Builtin("load_global_this", []), withPrivateSymbols)
    let withGlobalThisDecl =
        HL.Let([ctx.GlobalThisIdent], HL.Builtin("load_global_this", []), withThisDecl)
    { HL.Main = withGlobalThisDecl }

let compileProgramToIRWithRegistry (shapeRegistry: Js.Object.Shape.ShapeRegistry) (program: Program) : HL.Module =
    compileProgramToIRWithRegistryWithOptions true false shapeRegistry program

/// Compile JS program (Stmt list) to HL.Expr (legacy, for simple expressions)
let compileProgram (program: Program) : HL.Expr =
    privateSymbolIdents.Clear()
    let ctx = makeCtx (ShapeRegistryAdapter(Js.Object.Shape.ShapeRegistry()))
    let declaredVars = collectAllDeclaredNames program
    let topLetConst = collectDirectLetConst program |> Set.ofList
    let ctx =
        { ctx with
            DeclaredVars = Set.union declaredVars topLetConst
            IsStrictMode = hasUseStrictDirective program }
    let compileWithReturn stmts =
        match List.rev stmts with
        | [] -> HL.seqList []
        | lastStmt :: restRev ->
            let rest = List.rev restRev
            let restCompiled = rest |> List.map (compileStmt ctx)
            let lastCompiled =
                match lastStmt with
                | SExpr expr ->
                    let (e, pre) = compileExpr ctx expr
                    HL.seqList(pre @ [HL.Return [e]])
                | other -> compileStmt ctx other
            HL.seqList(restCompiled @ [lastCompiled])
    // Declare both `this` and `globalThis` once at top level.
    HL.Let([ctx.GlobalThisIdent], HL.Builtin("load_global_this", []),
        HL.Let([ctx.ThisIdent], HL.Builtin("load_global_this", []), compileWithReturn program))

/// Compile to expression (legacy API)
let compileToExpr (program: Program) : HL.Expr =
    compileProgram program

/// Compile to full Module
let compileToModule (program: Program) : HL.Module =
    compileProgramToIRWithRegistry (Js.Object.Shape.ShapeRegistry()) program

// ============================================================================
// Module Graph Compilation
// ============================================================================

/// Mangle variable names in a statement for module scoping
/// Collect exported names from a declaration statement
let private exportedDeclNames (decl: Stmt) : string list =
    match decl with
    | SFunction(name, _, _) | SAsyncFunction(name, _, _) | SGeneratorFunction(name, _, _) -> [name]
    | SVar(name, _) | SLet(name, _) | SConst(name, _) -> [name]
    | SBlock stmts ->
        stmts |> List.collect (fun s ->
            match s with
            | SVar(n, _) | SLet(n, _) | SConst(n, _) | SFunction(n, _, _) -> [n]
            | _ -> [])
    | _ -> []

/// Compile a module graph (from ModuleLoader) to a single HL.Module.
/// Each non-entry module is wrapped in an IIFE for proper scope isolation.
/// Exports are returned as an object; imports destructure from that object.
let compileModuleGraphWithRegistry (shapeRegistry: Js.Object.Shape.ShapeRegistry) (modules: Js.Compile.ModuleLoader.ResolvedModule list) : HL.Module =
    let moduleIndex = modules |> List.mapi (fun i m -> (m.Path, i)) |> Map.ofList

    // Variable name for each module's exports object: __mod0, __mod1, etc.
    let modVar (idx: int) = sprintf "__mod%d" idx

    // Pre-compute fully resolved export names for each module (in topological order).
    // This is needed so that `export * from 'dep'` knows which names to re-export.
    let resolvedExportNames = Array.create modules.Length Set.empty<string>
    for i in 0 .. modules.Length - 1 do
        let m = modules.[i]
        let mutable names = m.Exports |> Map.toList |> List.map fst |> Set.ofList
        // Add names from export { x as y } from 'dep'
        for (_, specs) in m.ReExportFrom do
            for (_, exported) in specs do
                names <- Set.add exported names
        // Add names from export * from 'dep' (excluding default)
        for depPath in m.ReExportStar do
            if moduleIndex.ContainsKey(depPath) then
                let depIdx = moduleIndex.[depPath]
                for name in resolvedExportNames.[depIdx] do
                    if name <> "default" then
                        names <- Set.add name names
        resolvedExportNames.[i] <- names

    /// Build export properties for a module, including re-exports
    let buildExportProps (m: Js.Compile.ModuleLoader.ResolvedModule) =
        // Direct exports
        let mutable props =
            m.Exports |> Map.toList |> List.map (fun (exported, internalName) ->
                // Only use __default when it came from SExportDefault (both = "default")
                let varName = if exported = "default" && internalName = "default" then "__default" else internalName
                (PropName exported, EVar varName))
        // export { foo as bar } from 'dep'
        for (depPath, names) in m.ReExportFrom do
            if moduleIndex.ContainsKey(depPath) then
                let depIdx = moduleIndex.[depPath]
                let depVar = modVar depIdx
                for (local, exported) in names do
                    props <- (PropName exported, EProperty(EVar depVar, local)) :: props
        // export * from 'dep'
        for depPath in m.ReExportStar do
            if moduleIndex.ContainsKey(depPath) then
                let depIdx = moduleIndex.[depPath]
                let depVar = modVar depIdx
                for name in resolvedExportNames.[depIdx] do
                    if name <> "default" then
                        props <- (PropName name, EProperty(EVar depVar, name)) :: props
        props

    let allStmts =
        modules |> List.collect (fun m ->
            let idx = moduleIndex.[m.Path]
            let isEntry = idx = modules.Length - 1

            if isEntry then
                // Entry module: emit import bindings then body statements directly
                let importBindings =
                    m.Imports |> List.collect (fun (depPath, clause) ->
                        let depIdx = moduleIndex.[depPath]
                        let depVar = modVar depIdx
                        match clause with
                        | ImportNamed specs ->
                            specs |> List.map (fun (imported, local) ->
                                SVar(local, Some (EProperty(EVar depVar, imported))))
                        | ImportDefault local ->
                            [SVar(local, Some (EProperty(EVar depVar, "default")))]
                        | ImportNamespace local ->
                            [SVar(local, Some (EVar depVar))]
                        | ImportSideEffect -> [])

                let bodyStmts =
                    m.Ast |> List.choose (fun stmt ->
                        match stmt with
                        | SImport _ -> None
                        | SExport(ExportDecl decl) -> Some decl
                        | SExport(ExportNames _) -> None
                        | SExport(ExportFrom _) -> None
                        | SExport(ExportAllFrom _) -> None
                        | SExportDefault expr ->
                            Some (SVar("__default", Some expr))
                        | other -> Some other)

                // Build namespace object from entry module's exports (including re-exports)
                let exportProps = buildExportProps m
                let namespaceReturn =
                    if exportProps.IsEmpty then []
                    else [SReturn(Some (EObject exportProps))]

                importBindings @ bodyStmts @ namespaceReturn
            else
                // Non-entry module: wrap in IIFE, return exports object
                // var __modN = (function() { <body>; return { export1: export1, ... }; })();
                let bodyStmts =
                    m.Ast |> List.choose (fun stmt ->
                        match stmt with
                        | SImport _ -> None
                        | SExport(ExportDecl decl) -> Some decl
                        | SExport(ExportNames _) -> None
                        | SExport(ExportFrom _) -> None
                        | SExport(ExportAllFrom _) -> None
                        | SExportDefault expr ->
                            Some (SVar("__default", Some expr))
                        | other -> Some other)

                // Collect import bindings (inside the IIFE, referencing outer __modN vars)
                let importBindings =
                    m.Imports |> List.collect (fun (depPath, clause) ->
                        let depIdx = moduleIndex.[depPath]
                        let depVar = modVar depIdx
                        match clause with
                        | ImportNamed specs ->
                            specs |> List.map (fun (imported, local) ->
                                SVar(local, Some (EProperty(EVar depVar, imported))))
                        | ImportDefault local ->
                            [SVar(local, Some (EProperty(EVar depVar, "default")))]
                        | ImportNamespace local ->
                            [SVar(local, Some (EVar depVar))]
                        | ImportSideEffect -> [])

                // Build the return object with all exports (including re-exports)
                let exportProps = buildExportProps m
                let returnStmt = SReturn(Some (EObject exportProps))

                let iifeBody = importBindings @ bodyStmts @ [returnStmt]
                let iife = ECall(EFunction(None, [], iifeBody), [])
                // Cache module namespace by URL so shared deps aren't re-executed:
                // var __modN = __esmCache[url] || (__esmCache[url] = (function(){...})());
                let cacheKey = EString m.Path
                let cacheRead = EIndex(EVar "__esmCache", cacheKey)
                let cacheWrite = EAssign(EIndex(EVar "__esmCache", cacheKey), iife)
                [SVar(modVar idx, Some (EBinary(Or, cacheRead, cacheWrite)))])

    compileProgramToIRWithRegistry shapeRegistry allStmts

/// Compile JS program to IR Module with an isolated scratch shape registry.
let compileProgramToIR (program: Program) : HL.Module =
    compileProgramToIRWithRegistry (Js.Object.Shape.ShapeRegistry()) program

/// Compile a module graph using an isolated scratch shape registry.
let compileModuleGraph (modules: Js.Compile.ModuleLoader.ResolvedModule list) : HL.Module =
    compileModuleGraphWithRegistry (Js.Object.Shape.ShapeRegistry()) modules
