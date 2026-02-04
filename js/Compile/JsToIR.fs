/// Compile JavaScript AST to Imperative IR
/// Inlines intrinsics at IR level
module Js.Compile.JsToIR

open Js.Lang.Ast
open Js.Runtime.Context
open Js.Runtime.Builtins
// Alias the Intrinsic record type before Js.IR.Types shadows it
type JsIntrinsic = Js.Runtime.Builtins.Intrinsic
// Alias the module for functions like createICSlowPathIntrinsic
module Intrinsics = Js.Runtime.Builtins
open Js.IR.Types
// Alias for HighLang to avoid conflicts with Js.Lang.Ast.Expr
module HL = Js.IR.HighLang

// Special values using 3-bit tagging scheme
// No longer stored in heap - these are immediate values encoded in the tag bits
module SpecialValues =
    open Js.Value.Tagged

    /// Get the 64-bit tagged value for null (tag = 010)
    let nullValue () = Tag.Null
    /// Get the 64-bit tagged value for undefined (tag = 011)
    let undefinedValue () = Tag.Undefined
    /// Get the 64-bit tagged value for true (tag = 101)
    let trueValue () = Tag.True
    /// Get the 64-bit tagged value for false (tag = 100)
    let falseValue () = Tag.False

// ============================================================================
// Free Variable Analysis
// ============================================================================

/// Find free variables in an expression
let rec freeVarsExpr (expr: Expr) : Set<string> =
    match expr with
    | ENumber _ | EBool _ | ENull | EUndefined | EString _ | EThis -> Set.empty
    | EVar name -> Set.singleton name
    | EBinary(_, left, right) -> Set.union (freeVarsExpr left) (freeVarsExpr right)
    | EUnary(_, operand) -> freeVarsExpr operand
    | ECall(callee, args) ->
        // Don't count intrinsic names (starting with __) as free variables
        let calleeVars =
            match callee with
            | EVar name when name.StartsWith("__") -> Set.empty
            | _ -> freeVarsExpr callee
        let argVars = args |> List.map freeVarsExpr |> Set.unionMany
        Set.union calleeVars argVars
    | EProperty(obj, _) -> freeVarsExpr obj
    | EAssign(target, value) -> Set.union (freeVarsExpr target) (freeVarsExpr value)
    | ECompoundAssign(_, target, value) -> Set.union (freeVarsExpr target) (freeVarsExpr value)
    | ETernary(cond, thenE, elseE) ->
        Set.unionMany [freeVarsExpr cond; freeVarsExpr thenE; freeVarsExpr elseE]
    | EIndex(arr, idx) -> Set.union (freeVarsExpr arr) (freeVarsExpr idx)
    | EObject props ->
        props |> List.map (fun (_, v) -> freeVarsExpr v) |> Set.unionMany
    | EArray elems -> elems |> List.map freeVarsExpr |> Set.unionMany
    | ENew(ctor, args) ->
        let ctorVars = freeVarsExpr ctor
        let argVars = args |> List.map freeVarsExpr |> Set.unionMany
        Set.union ctorVars argVars
    | EFunction(name, params', body) ->
        // Function expression: free vars are those used but not in params
        let bodyVars = freeVarsStmts body
        let boundVars =
            match name with
            | Some n -> Set.add n (Set.ofList params')
            | None -> Set.ofList params'
        Set.difference bodyVars boundVars
    | EAwait expr -> freeVarsExpr expr
    | EAsyncFunction(name, params', body) ->
        // Async function expression: same as regular function
        let bodyVars = freeVarsStmts body
        let boundVars =
            match name with
            | Some n -> Set.add n (Set.ofList params')
            | None -> Set.ofList params'
        Set.difference bodyVars boundVars

/// Find free variables in a statement
and freeVarsStmt (stmt: Stmt) : Set<string> =
    match stmt with
    | SVar(name, init) | SLet(name, init) ->
        // Variable declaration binds name, init may use free vars
        let initVars = match init with Some e -> freeVarsExpr e | None -> Set.empty
        Set.remove name initVars
    | SConst(name, init) ->
        // const always has init
        Set.remove name (freeVarsExpr init)
    | SExpr expr -> freeVarsExpr expr
    | SBlock stmts -> freeVarsStmts stmts
    | SIf(cond, thenBr, elseBr) ->
        let condVars = freeVarsExpr cond
        let thenVars = freeVarsStmt thenBr
        let elseVars = match elseBr with Some s -> freeVarsStmt s | None -> Set.empty
        Set.unionMany [condVars; thenVars; elseVars]
    | SWhile(cond, body) -> Set.union (freeVarsExpr cond) (freeVarsStmt body)
    | SDoWhile(body, cond) -> Set.union (freeVarsExpr cond) (freeVarsStmt body)
    | SFor(init, cond, incr, body) ->
        let initVars = match init with Some s -> freeVarsStmt s | None -> Set.empty
        let condVars = match cond with Some e -> freeVarsExpr e | None -> Set.empty
        let incrVars = match incr with Some e -> freeVarsExpr e | None -> Set.empty
        let bodyVars = freeVarsStmt body
        Set.unionMany [initVars; condVars; incrVars; bodyVars]
    | SForIn(varDecl, obj, body) ->
        let varName = match varDecl with ForVar n | ForLet n | ForConst n -> n
        let objVars = freeVarsExpr obj
        let bodyVars = freeVarsStmt body |> Set.remove varName
        Set.union objVars bodyVars
    | SForOf(varDecl, iterable, body) ->
        let varName = match varDecl with ForVar n | ForLet n | ForConst n -> n
        let iterVars = freeVarsExpr iterable
        let bodyVars = freeVarsStmt body |> Set.remove varName
        Set.union iterVars bodyVars
    | SReturn expr -> match expr with Some e -> freeVarsExpr e | None -> Set.empty
    | SFunction(name, params', body) ->
        // Function declaration: binds name, params are local
        // Use freeVarsStmts to properly track local variable declarations
        let bodyVars = freeVarsStmts body
        let localVars = Set.ofList (name :: params')
        Set.difference bodyVars localVars
    | SAsyncFunction(name, params', body) ->
        // Async function declaration: same as regular function
        let bodyVars = freeVarsStmts body
        let localVars = Set.ofList (name :: params')
        Set.difference bodyVars localVars
    | SThrow expr -> freeVarsExpr expr
    | STry(tryBody, exnVar, catchBody, finallyBody) ->
        // Use freeVarsStmts to properly track local variable declarations
        let tryVars = freeVarsStmts tryBody
        let catchVars = freeVarsStmts catchBody
        let finallyVars = finallyBody |> Option.map freeVarsStmts |> Option.defaultValue Set.empty
        // exnVar is bound in catch body
        Set.unionMany [tryVars; Set.remove exnVar catchVars; finallyVars]
    | SSwitch(expr, cases) ->
        let exprVars = freeVarsExpr expr
        let caseVars =
            cases
            |> List.collect (fun c ->
                let testVars = c.Test |> Option.map freeVarsExpr |> Option.defaultValue Set.empty
                let bodyVars = freeVarsStmts c.Body
                [testVars; bodyVars])
            |> Set.unionMany
        Set.union exprVars caseVars
    | SBreak | SContinue | SEmpty -> Set.empty

/// Find free variables in a list of statements, accounting for sequential binding
and freeVarsStmts (stmts: Stmt list) : Set<string> =
    // Process statements in order, tracking what's bound
    let rec loop bound free = function
        | [] -> free
        | stmt :: rest ->
            let stmtFree = freeVarsStmt stmt
            // Free vars are those not already bound
            let newFree = Set.difference stmtFree bound
            // Add any new bindings from this statement
            let newBound =
                match stmt with
                | SVar(name, _) | SLet(name, _) -> Set.add name bound
                | SConst(name, _) -> Set.add name bound
                | SFunction(name, _, _) -> Set.add name bound
                | SAsyncFunction(name, _, _) -> Set.add name bound
                | _ -> bound
            loop newBound (Set.union free newFree) rest
    loop Set.empty Set.empty stmts

// ============================================================================
// Escape Analysis
// ============================================================================

/// Determines if a function escapes its defining scope.
/// A function escapes if it:
/// - Is returned from a function
/// - Is assigned to an object property
/// - Is assigned to an array element
/// - Is passed to another function (conservative)
/// Non-escaping functions can use lambda lifting (more efficient)
/// Escaping functions need heap-allocated closure objects

type EscapeCtx = {
    /// Functions known to escape
    mutable EscapingFunctions: Set<string>
    /// Current function being analyzed (for detecting returns)
    CurrentFunction: string option
}

/// Check if an expression might cause values to escape
let rec private escapeAnalysisExpr (ctx: EscapeCtx) (expr: Expr) : unit =
    match expr with
    | ENumber _ | EBool _ | ENull | EUndefined | EString _ | EThis -> ()
    | EVar name ->
        // If a variable name is used as a value (not just called), and it's a function,
        // it should be marked as escaping. We mark all variable references conservatively.
        // Non-function names will simply be ignored during compilation.
        ctx.EscapingFunctions <- Set.add name ctx.EscapingFunctions
    | EBinary(_, left, right) ->
        escapeAnalysisExpr ctx left
        escapeAnalysisExpr ctx right
    | EUnary(_, operand) -> escapeAnalysisExpr ctx operand
    | ECall(callee, args) ->
        // Don't mark the callee as escaping if it's a direct function call (EVar)
        // Direct calls like f() don't require f to escape, only value uses do
        match callee with
        | EVar _ -> ()  // Direct call - callee doesn't escape
        | _ -> escapeAnalysisExpr ctx callee
        // Arguments passed to function calls might escape (conservative)
        for arg in args do
            match arg with
            | EFunction(name, _, _) ->
                match name with
                | Some n -> ctx.EscapingFunctions <- Set.add n ctx.EscapingFunctions
                | None -> ()  // Anonymous functions always need closure if captured
            | _ -> ()
            escapeAnalysisExpr ctx arg
    | EProperty(obj, _) -> escapeAnalysisExpr ctx obj
    | EAssign(EProperty(obj, _), value) ->
        // Property assignment - value escapes
        escapeAnalysisExpr ctx obj
        match value with
        | EFunction(Some name, _, _) ->
            ctx.EscapingFunctions <- Set.add name ctx.EscapingFunctions
        | _ -> ()
        escapeAnalysisExpr ctx value
    | EAssign(EIndex(arr, idx), value) ->
        // Array assignment - value escapes
        escapeAnalysisExpr ctx arr
        escapeAnalysisExpr ctx idx
        match value with
        | EFunction(Some name, _, _) ->
            ctx.EscapingFunctions <- Set.add name ctx.EscapingFunctions
        | _ -> ()
        escapeAnalysisExpr ctx value
    | EAssign(target, value) ->
        escapeAnalysisExpr ctx target
        escapeAnalysisExpr ctx value
    | ECompoundAssign(_, target, value) ->
        escapeAnalysisExpr ctx target
        escapeAnalysisExpr ctx value
    | ETernary(cond, thenE, elseE) ->
        escapeAnalysisExpr ctx cond
        escapeAnalysisExpr ctx thenE
        escapeAnalysisExpr ctx elseE
    | EIndex(arr, idx) ->
        escapeAnalysisExpr ctx arr
        escapeAnalysisExpr ctx idx
    | EObject props ->
        // Object properties cause escaping
        for (_, v) in props do
            match v with
            | EFunction(Some name, _, _) ->
                ctx.EscapingFunctions <- Set.add name ctx.EscapingFunctions
            | EVar name ->
                // Variable reference in object property - if it's a function, it escapes
                ctx.EscapingFunctions <- Set.add name ctx.EscapingFunctions
            | _ -> ()
            escapeAnalysisExpr ctx v
    | EArray elems ->
        // Array elements cause escaping
        for elem in elems do
            match elem with
            | EFunction(Some name, _, _) ->
                ctx.EscapingFunctions <- Set.add name ctx.EscapingFunctions
            | _ -> ()
            escapeAnalysisExpr ctx elem
    | ENew(ctor, args) ->
        escapeAnalysisExpr ctx ctor
        for arg in args do escapeAnalysisExpr ctx arg
    | EFunction(name, params', body) ->
        // Analyze function body
        let innerCtx = { ctx with CurrentFunction = name }
        for stmt in body do escapeAnalysisStmt innerCtx stmt
    | EAwait expr -> escapeAnalysisExpr ctx expr
    | EAsyncFunction(name, params', body) ->
        // Analyze async function body
        let innerCtx = { ctx with CurrentFunction = name }
        for stmt in body do escapeAnalysisStmt innerCtx stmt

/// Check if a statement causes values to escape
and private escapeAnalysisStmt (ctx: EscapeCtx) (stmt: Stmt) : unit =
    match stmt with
    | SVar(_, Some expr) | SLet(_, Some expr) -> escapeAnalysisExpr ctx expr
    | SVar(_, None) | SLet(_, None) -> ()
    | SConst(_, expr) -> escapeAnalysisExpr ctx expr
    | SExpr expr -> escapeAnalysisExpr ctx expr
    | SBlock stmts -> for s in stmts do escapeAnalysisStmt ctx s
    | SIf(cond, thenBr, elseBr) ->
        escapeAnalysisExpr ctx cond
        escapeAnalysisStmt ctx thenBr
        elseBr |> Option.iter (escapeAnalysisStmt ctx)
    | SWhile(cond, body) ->
        escapeAnalysisExpr ctx cond
        escapeAnalysisStmt ctx body
    | SDoWhile(body, cond) ->
        escapeAnalysisExpr ctx cond
        escapeAnalysisStmt ctx body
    | SFor(init, cond, incr, body) ->
        init |> Option.iter (escapeAnalysisStmt ctx)
        cond |> Option.iter (escapeAnalysisExpr ctx)
        incr |> Option.iter (escapeAnalysisExpr ctx)
        escapeAnalysisStmt ctx body
    | SForIn(_, obj, body) ->
        escapeAnalysisExpr ctx obj
        escapeAnalysisStmt ctx body
    | SForOf(_, iterable, body) ->
        escapeAnalysisExpr ctx iterable
        escapeAnalysisStmt ctx body
    | SReturn (Some expr) ->
        // Returned values escape
        match expr with
        | EFunction(Some name, _, _) ->
            ctx.EscapingFunctions <- Set.add name ctx.EscapingFunctions
        | EVar name ->
            // If returning a variable that is a function, it escapes
            // We'd need to track variable types for this - for now, conservative
            ()
        | _ -> ()
        escapeAnalysisExpr ctx expr
    | SReturn None -> ()
    | SFunction(name, params', body) ->
        let innerCtx = { ctx with CurrentFunction = Some name }
        for s in body do escapeAnalysisStmt innerCtx s
    | SAsyncFunction(name, params', body) ->
        let innerCtx = { ctx with CurrentFunction = Some name }
        for s in body do escapeAnalysisStmt innerCtx s
    | SThrow expr -> escapeAnalysisExpr ctx expr
    | STry(tryBody, _, catchBody, finallyBody) ->
        for s in tryBody do escapeAnalysisStmt ctx s
        for s in catchBody do escapeAnalysisStmt ctx s
        finallyBody |> Option.iter (List.iter (escapeAnalysisStmt ctx))
    | SSwitch(expr, cases) ->
        escapeAnalysisExpr ctx expr
        for case in cases do
            case.Test |> Option.iter (escapeAnalysisExpr ctx)
            for s in case.Body do escapeAnalysisStmt ctx s
    | SBreak | SContinue | SEmpty -> ()

/// Analyze a program and return the set of escaping function names
let analyzeEscaping (program: Js.Lang.Ast.Program) : Set<string> =
    let ctx = { EscapingFunctions = Set.empty; CurrentFunction = None }
    for stmt in program do escapeAnalysisStmt ctx stmt
    ctx.EscapingFunctions

// ============================================================================
// Compilation Context
// ============================================================================

/// Property slot mapping: variable name -> (property name -> slot index)
type ObjectLayout = Map<string, Map<string, int>>

/// Shape registry: maps layout hash to shape ID and slot mapping
/// Shape = int64 (used as shape identifier in object header)
type Shape = {
    Id: int64
    Slots: Map<string, int>  // property name -> slot index
}

/// Shape registry adapter - uses global Js.Object.Shape.registry
/// but provides GetOrCreate interface for compiler use
type ShapeRegistryAdapter() =
    /// Get or create a shape for a given property list
    /// Returns the global Shape with proper ID
    member _.GetOrCreate(slots: Map<string, int>) : Shape =
        // Convert map to ordered property list (sorted by slot index)
        let propNames =
            slots
            |> Map.toList
            |> List.sortBy snd  // Sort by slot index
            |> List.map fst     // Get property names in order
        // Use global registry to create/get shape
        let globalShape = Js.Object.Shape.registry.GetOrCreateShape(propNames)
        // Convert to local Shape type
        { Id = globalShape.Id
          Slots = slots }

    /// Look up shape by ID in global registry
    member _.TryGetById(id: int64) : Shape option =
        match Js.Object.Shape.registry.GetShape(id) with
        | Some gs ->
            // Convert from global Shape to local Shape
            let slots = gs.PropertyMap |> Seq.map (fun kv -> kv.Key, kv.Value) |> Map.ofSeq
            Some { Id = gs.Id; Slots = slots }
        | None -> None

    /// Get all shapes from global registry
    member _.All() : Shape list =
        Js.Object.Shape.registry.AllShapes()
        |> List.map (fun gs ->
            let slots = gs.PropertyMap |> Seq.map (fun kv -> kv.Key, kv.Value) |> Map.ofSeq
            { Id = gs.Id; Slots = slots })

/// Alias for backward compatibility
type ShapeRegistry = ShapeRegistryAdapter

/// Polymorphic IC data entry layout (72 bytes, pinned in memory):
/// [0:4]  = entryCount (int32)
/// [4:4]  = state (int32): 0=uninit, 1=mono, 2=poly, 3=mega
/// [8:16] = entry0: [shapeId:8][byteOffset:4][pad:4]
/// [24:16] = entry1
/// [40:16] = entry2
/// [56:16] = entry3
type ICDataAllocator() =
    // Allocate 16KB buffer for polymorphic IC data (approx 227 IC slots at 72 bytes each)
    let polyICSlotSize = 72
    let buffer = Array.zeroCreate<byte> (16 * 1024)
    let handle = System.Runtime.InteropServices.GCHandle.Alloc(buffer, System.Runtime.InteropServices.GCHandleType.Pinned)
    let baseAddr = handle.AddrOfPinnedObject()
    let mutable nextSlot = 0

    /// Allocate a polymorphic IC data slot and return its address
    /// Pre-initializes with one entry (monomorphic state)
    /// Slot index is converted to byte offset: 4 + slotIdx * 4 (32-bit slots)
    member _.Allocate(expectedShapeId: int64, expectedSlotIndex: int) : nativeint =
        if nextSlot >= 227 then
            failwith "IC data buffer exhausted"
        let offset = nextSlot * polyICSlotSize
        nextSlot <- nextSlot + 1

        let addr = nativeint (int64 baseAddr + int64 offset)

        // Pre-initialize as monomorphic (1 entry)
        // EntryCount = 1
        System.Runtime.InteropServices.Marshal.WriteInt32(addr, 1)
        // State = 1 (monomorphic)
        System.Runtime.InteropServices.Marshal.WriteInt32(addr + 4n, 1)
        // Entry0.ShapeId at offset 8 (8 bytes)
        System.Runtime.InteropServices.Marshal.WriteInt64(addr + 8n, expectedShapeId)
        // Entry0.ByteOffset at offset 16 (4 bytes) - 32-bit slot layout
        // Object layout: [0:header(8B)][8:slot0(4B)][12:slot1(4B)]...
        let byteOffset = 8 + expectedSlotIndex * 4
        System.Runtime.InteropServices.Marshal.WriteInt32(addr + 16n, byteOffset)

        addr

    /// Get base address of IC data buffer
    member _.BaseAddress = baseAddr

    /// Free the pinned buffer (call on dispose)
    member _.Free() =
        handle.Free()

    interface System.IDisposable with
        member this.Dispose() = this.Free()

type CompileCtx = {
    /// Intrinsic registry (None = user code, intrinsics not allowed)
    Intrinsics: IntrinsicRegistry option
    /// Local variables in scope (for closure analysis)
    Locals: Set<string>
    /// Parameters of current function
    Params: Set<string>
    /// Known function names (to distinguish calls)
    KnownFunctions: Set<string>
    /// Captured variables for each function (lambda lifting)
    mutable FunctionCaptures: Map<string, string list>
    /// Object property layouts: var name -> (prop name -> slot index)
    mutable ObjectLayouts: ObjectLayout
    /// Collected function definitions
    mutable Functions: HL.FunDef list
    /// Fresh variable counter
    mutable FreshCounter: int
    /// Shape registry for IC support
    Shapes: ShapeRegistry
    /// IC data allocator
    ICData: ICDataAllocator
    /// Functions that escape their defining scope (need closure objects)
    EscapingFunctions: Set<string>
    /// Closure layouts: function name -> (closure var name -> slot index)
    /// Slot 0 is function pointer, slots 1+ are captured variables
    mutable ClosureLayouts: Map<string, Map<string, int>>
    /// Variables declared with const (immutable)
    mutable ConstVars: Set<string>
    /// Variables that hold closure objects (from function expressions)
    mutable ClosureVars: Set<string>
    /// In async function context: Some(promiseVar) means return should resolve the promise
    AsyncPromiseVar: string option
    /// Global values from prelude (Array, Math, Promise, etc.)
    /// Maps global name -> int64 value (heap pointer or immediate)
    Globals: Map<string, int64>
}

let fresh (ctx: CompileCtx) (prefix: string) =
    ctx.FreshCounter <- ctx.FreshCounter + 1
    sprintf "%s_%d" prefix ctx.FreshCounter

/// Get current globals from prelude store
/// Returns a map of global name -> int64 value
let private getPreludeGlobals () : Map<string, int64> =
    // Try to get globals from the runtime builtins store
    // TODO: Add Array and Promise when prelude supports them
    let globalNames = ["Math"]
    globalNames
    |> List.choose (fun name ->
        match Js.Runtime.Builtins.tryGetGlobal name with
        | Some value -> Some (name, value)
        | None -> None)
    |> Map.ofList

let makeCtx (intrinsics: IntrinsicRegistry option) (escaping: Set<string>) =
    { Intrinsics = intrinsics
      Locals = Set.empty
      Params = Set.empty
      KnownFunctions = Set.empty
      FunctionCaptures = Map.empty
      ObjectLayouts = Map.empty
      Functions = []
      FreshCounter = 0
      Shapes = ShapeRegistry()
      ICData = ICDataAllocator()
      EscapingFunctions = escaping
      ClosureLayouts = Map.empty
      ConstVars = Set.empty
      ClosureVars = Set.empty
      AsyncPromiseVar = None
      Globals = getPreludeGlobals() }

// ============================================================================
// Heap Object Tag Constants
// ============================================================================

// Match HeapTag values from Tagged.fs
module HeapTags =
    let HeapNumber = 0L  // boxed double
    let String = 1L      // string
    let Object = 2L      // object
    let Function = 3L    // function/closure

// ============================================================================
// Inlined Object Operations (always available, not user-exposed)
// These emit IR directly without going through the intrinsic mechanism
// ============================================================================

/// Emit IR for string allocation (bump pointer)
/// String layout: [tag:4][len:4][char0:1][char1:1]...
/// Returns: (resultExpr, prefixStmts) where result is tagged pointer
let emitStringAlloc (ctx: CompileCtx) (str: string) : HL.Expr * HL.Expr list =
    let ptrTmp = fresh ctx "strptr"
    let newPtrTmp = fresh ctx "newptr"
    let numChars = int64 str.Length
    // Size = 8 (header: tag + len) + numChars, rounded up to 8-byte alignment
    let rawSize = 8L + numChars
    let size = (rawSize + 7L) &&& ~~~7L

    // Build statements to allocate and initialize
    let allocStmts = [
        // Capture current alloc pointer
        HL.Set(ptrTmp, HL.AllocPtr)
        // Initialize tag field (4 bytes at offset 0)
        HL.Set(fresh ctx "_", HL.Store(W32, HL.Var ptrTmp, HL.Const HeapTags.String))
        // Initialize length field (4 bytes at offset 4)
        HL.Set(fresh ctx "_", HL.Store(W32, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const 4L]), HL.Const numChars))
        // Bump alloc pointer
        HL.Set(newPtrTmp, HL.AllocPtrSet(HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const size])))
    ]

    // Generate stores for each character (1 byte each starting at offset 8)
    let charStmts =
        str.ToCharArray()
        |> Array.mapi (fun i ch ->
            let offset = 8L + int64 i
            HL.Set(fresh ctx "_", HL.Store(W8, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const offset]), HL.Const (int64 (byte ch)))))
        |> Array.toList

    // Return heap pointer (already has tag=000 due to 8-byte alignment)
    (HL.Var ptrTmp, allocStmts @ charStmts)

/// Emit IR for heap number allocation (for floats and large integers)
/// HeapNumber layout: [header:8][value:8] where header = [tag:8][flags:8][reserved:16][payload:32]
/// Returns: (resultExpr, prefixStmts) where result is tagged pointer
let emitHeapNumberAlloc (ctx: CompileCtx) (value: float) : HL.Expr * HL.Expr list =
    let ptrTmp = fresh ctx "numptr"
    let newPtrTmp = fresh ctx "newptr"
    // Size = 8 (header) + 8 (float) = 16 bytes
    let size = 16L

    // Convert double to int64 bits
    let valueBits = System.BitConverter.DoubleToInt64Bits(value)

    // Build 64-bit header: [tag:8][flags:8][reserved:16][payload:32]
    // HeapTag.Number = 0, so header is just 0L for a simple HeapNumber
    let header = int64 HeapTags.HeapNumber  // tag in lowest byte

    let stmts = [
        // Capture current alloc pointer
        HL.Set(ptrTmp, HL.AllocPtr)
        // Initialize 64-bit header at offset 0
        HL.Set(fresh ctx "_", HL.Store(W64, HL.Var ptrTmp, HL.Const header))
        // Store float value at offset 8 (as 64-bit integer bits)
        HL.Set(fresh ctx "_", HL.Store(W64, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const 8L]), HL.Const valueBits))
        // Bump alloc pointer
        HL.Set(newPtrTmp, HL.AllocPtrSet(HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const size])))
    ]

    // Return heap pointer (already has tag=000 due to 8-byte alignment)
    (HL.Var ptrTmp, stmts)

/// Emit IR for promise allocation
/// Promise layout: [State:4][Value:4][Continuation:8] = 16 bytes
/// State: 0=resolved, 1=pending, 2=rejected
/// Returns: (resultExpr, prefixStmts) where result is heap pointer
let emitPromiseAlloc (ctx: CompileCtx) : HL.Expr * HL.Expr list =
    let ptrTmp = fresh ctx "promptr"
    let newPtrTmp = fresh ctx "newptr"
    let size = 16L  // 4 + 4 + 8 = 16 bytes

    let stmts = [
        // Capture current alloc pointer
        HL.Set(ptrTmp, HL.AllocPtr)
        // Initialize State = 1 (pending) at offset 0
        HL.Set(fresh ctx "_", HL.Store(W32, HL.Var ptrTmp, HL.Const 1L))
        // Initialize Value = 0 at offset 4
        HL.Set(fresh ctx "_", HL.Store(W32, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const 4L]), HL.Const 0L))
        // Initialize Continuation = 0 at offset 8
        HL.Set(fresh ctx "_", HL.Store(W64, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const 8L]), HL.Const 0L))
        // Bump alloc pointer
        HL.Set(newPtrTmp, HL.AllocPtrSet(HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const size])))
    ]

    // Return heap pointer (already has tag=000 due to 8-byte alignment)
    (HL.Var ptrTmp, stmts)

/// Check if a number can be represented as a Smi (29-bit signed integer with 3-bit tag)
let canBeSmi (n: float) : bool =
    n = System.Math.Floor(n) &&
    n >= -268435456.0 &&  // -2^28
    n <= 268435455.0      // 2^28 - 1

/// Convert a comparison result (0/1) to proper JS boolean (true/false heap values)
/// ICmp returns 0 or 1, but JS needs the special true/false heap pointers
let wrapBoolean (cmpResult: HL.Expr) : HL.Expr =
    // if cmpResult then trueValue else falseValue
    HL.If(cmpResult,
          HL.Const(SpecialValues.trueValue()),
          HL.Const(SpecialValues.falseValue()))

/// Unwrap a wrapBoolean pattern to get the raw comparison result.
/// If expr is If(cmp, TRUE, FALSE), return cmp. Otherwise return expr.
/// This is needed because wrapBoolean returns 5 (TRUE) or 4 (FALSE),
/// but both are non-zero, so using a wrapped boolean directly as a condition fails.
let unwrapBoolean (expr: HL.Expr) : HL.Expr =
    match expr with
    | HL.If(cmp, HL.Lit(HL.LInt thenVal), HL.Lit(HL.LInt elseVal)) ->
        // Check if this matches the wrapBoolean pattern (If(cmp, TRUE=5, FALSE=4))
        if thenVal = SpecialValues.trueValue() && elseVal = SpecialValues.falseValue() then
            cmp
        else
            expr
    | _ -> expr

/// Emit IR for strict equality comparison (===)
/// Calls __strict_eq builtin which handles string content comparison.
let emitStrictEq (ctx: CompileCtx) (left: HL.Expr) (right: HL.Expr) : HL.Expr * HL.Expr list =
    // Call the __strict_eq builtin which:
    // 1. Checks reference equality (fast path)
    // 2. If both are strings, compares content
    // 3. Otherwise returns 0 (not equal)
    // Builtin returns 0/1, wrap to JS true/false
    (wrapBoolean (HL.Builtin("__strict_eq", [left; right])), [])

/// Emit IR for object allocation (bump pointer)
/// Object layout: [shape:8][slot0:4][slot1:4]... (64-bit shape, 32-bit compressed slots)
/// Uses AllocPtr/AllocPtrSet which map to R12 at codegen
/// Returns: (resultExpr, prefixStmts) where result is tagged pointer
let emitObjAlloc (ctx: CompileCtx) (numSlots: SlotIndex) (shapeId: int64) : HL.Expr * HL.Expr list =
    let ptrTmp = fresh ctx "ptr"
    let newPtrTmp = fresh ctx "newptr"
    // Size = 8 (shape) + numSlots * 4, rounded up to 8-byte alignment
    let rawSize = 8L + numSlots * 4L
    let size = (rawSize + 7L) &&& ~~~7L  // Round up to 8
    let stmts = [
        // Capture current alloc pointer (reads R12)
        HL.Set(ptrTmp, HL.AllocPtr)
        // Initialize shape with the shape ID (64-bit to match JsObject.readShapeId)
        HL.Set(fresh ctx "_", HL.Store(W64, HL.Var ptrTmp, HL.Const shapeId))
        // Bump alloc pointer for next allocation (writes R12)
        HL.Set(newPtrTmp, HL.AllocPtrSet(HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const size])))
    ]
    // Return heap pointer (already has tag=000 due to 8-byte alignment)
    (HL.Var ptrTmp, stmts)

/// Emit IR for object slot read (32-bit compressed, decompress to 64-bit)
/// obj: tagged pointer, slotIdx: slot index
/// Compression: heap pointers (tag=000, non-zero) have heapBase subtracted; add it back
/// Other values (Smi, null, undefined, true, false) are sign-extended
/// Returns: value from slot (decompressed)
let emitObjGet (ctx: CompileCtx) (objExpr: HL.Expr) (slotIdxExpr: HL.Expr) : HL.Expr * HL.Expr list =
    let ptrTmp = fresh ctx "ptr"
    let addrTmp = fresh ctx "addr"
    let compressedTmp = fresh ctx "compressed"
    let signbitTmp = fresh ctx "signbit"
    let signExtended = fresh ctx "signext"
    let tagTmp = fresh ctx "tag"
    let isHeapPtr = fresh ctx "isheap"
    let stmts = [
        // With 3-bit tagging, heap pointers have tag=000 (8-byte aligned), no untagging needed
        HL.Set(ptrTmp, objExpr)
        // addr = ptr + 8 + slotIdx * 4 (8-byte header, 4-byte slots)
        HL.Set(addrTmp, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Op(IAdd W64, [HL.Const 8L; HL.Op(IMul W64, [slotIdxExpr; HL.Const 4L])])]))
        // Load 32-bit compressed value
        HL.Set(compressedTmp, HL.Load(W32, HL.Var addrTmp))
        // Sign-extend: check bit 31
        HL.Set(signbitTmp, HL.Op(IAnd W64, [HL.Var compressedTmp; HL.Const 0x80000000L]))
        // Sign-extended value
        HL.Set(signExtended, HL.Op(IOr W64, [HL.Var compressedTmp;
            HL.Op(IMul W64, [HL.Op(ICmp(W64, Gt), [HL.Var signbitTmp; HL.Const 0L]); HL.Const 0xFFFFFFFF00000000L])]))
        // Check if heap pointer: tag=000 and non-zero
        HL.Set(tagTmp, HL.Op(IAnd W64, [HL.Var signExtended; HL.Const 7L]))
        HL.Set(isHeapPtr, HL.Op(IAnd W64, [
            HL.Op(ICmp (W64, Eq), [HL.Var tagTmp; HL.Const 0L])
            HL.Op(ICmp (W64, Ne), [HL.Var signExtended; HL.Const 0L])
        ]))
    ]
    // Result: if heap pointer, add heapBase; else use sign-extended value
    // heapBase is added only when isHeapPtr is true (1)
    let result = HL.Op(IAdd W64, [HL.Var signExtended;
        HL.Op(IMul W64, [HL.Var isHeapPtr; HL.HeapBase])])
    (result, stmts)

/// Emit IR for object slot write (compress 64-bit to 32-bit)
/// obj: tagged pointer, slotIdx: slot index, value: value to write
/// Compression: heap pointers (tag=000, non-zero) have heapBase subtracted
/// Returns: the original value (for chaining)
let emitObjSet (ctx: CompileCtx) (objExpr: HL.Expr) (slotIdxExpr: HL.Expr) (valueExpr: HL.Expr) : HL.Expr * HL.Expr list =
    let ptrTmp = fresh ctx "ptr"
    let addrTmp = fresh ctx "addr"
    let valTmp = fresh ctx "val"
    let tagTmp = fresh ctx "tag"
    let isHeapPtr = fresh ctx "isheap"
    let compressedTmp = fresh ctx "comp"
    let stmts = [
        // Capture value first (in case valueExpr has side effects)
        HL.Set(valTmp, valueExpr)
        // With 3-bit tagging, heap pointers have tag=000 (8-byte aligned), no untagging needed
        HL.Set(ptrTmp, objExpr)
        // addr = ptr + 8 + slotIdx * 4 (8-byte header, 4-byte slots)
        HL.Set(addrTmp, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Op(IAdd W64, [HL.Const 8L; HL.Op(IMul W64, [slotIdxExpr; HL.Const 4L])])]))
        // Check if heap pointer: tag=000 and non-zero
        HL.Set(tagTmp, HL.Op(IAnd W64, [HL.Var valTmp; HL.Const 7L]))
        HL.Set(isHeapPtr, HL.Op(IAnd W64, [
            HL.Op(ICmp (W64, Eq), [HL.Var tagTmp; HL.Const 0L])
            HL.Op(ICmp (W64, Ne), [HL.Var valTmp; HL.Const 0L])
        ]))
        // Compress: if heap pointer, subtract heapBase; else use as-is
        // compressed = val - (heapBase * isHeapPtr)
        HL.Set(compressedTmp, HL.Op(ISub W64, [HL.Var valTmp;
            HL.Op(IMul W64, [HL.Var isHeapPtr; HL.HeapBase])]))
        // Store 32-bit compressed value
        HL.Set(fresh ctx "_", HL.Store(W32, HL.Var addrTmp, HL.Var compressedTmp))
    ]
    (HL.Var valTmp, stmts)

// ============================================================================
// Closure Object Operations
// ============================================================================

/// Shape ID for closure objects (special marker)
/// Closures have shape 0xFFFFFFFF (distinguished from regular objects)
let closureShapeId = 0x7FFFFFFFL  // Max positive 32-bit signed value

/// Emit IR for closure allocation (bump pointer)
/// Closure layout: [shape:4][pad:4][funcPtr:8][captured0:4][captured1:4]...
/// Function pointer is stored as 64-bit at offset 8 (for alignment)
/// Returns: (resultExpr, prefixStmts) where result is tagged pointer
let emitClosureAlloc (ctx: CompileCtx) (numCaptures: int) : HL.Expr * HL.Expr list =
    let ptrTmp = fresh ctx "closptr"
    let newPtrTmp = fresh ctx "newptr"
    // Size = 4 (shape) + 4 (pad) + 8 (funcPtr) + numCaptures * 4, rounded up to 8
    let rawSize = 4L + 4L + 8L + (int64 numCaptures) * 4L
    let size = (rawSize + 7L) &&& ~~~7L
    let stmts = [
        HL.Set(ptrTmp, HL.AllocPtr)
        // Initialize shape with closure shape ID
        HL.Set(fresh ctx "_", HL.Store(W32, HL.Var ptrTmp, HL.Const closureShapeId))
        // Bump alloc pointer
        HL.Set(newPtrTmp, HL.AllocPtrSet(HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const size])))
    ]
    // Return heap pointer (already has tag=000 due to 8-byte alignment)
    (HL.Var ptrTmp, stmts)

/// Emit IR to set closure function pointer (at offset 8, 64-bit)
let emitClosureSetFunc (ctx: CompileCtx) (closureExpr: HL.Expr) (funcAddrExpr: HL.Expr) : HL.Expr list =
    let ptrTmp = fresh ctx "cptr"
    let addrTmp = fresh ctx "faddr"
    [
        // With 3-bit tagging, heap pointers have tag=000, so no untagging needed
        HL.Set(ptrTmp, closureExpr)
        HL.Set(addrTmp, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const 8L]))   // Skip shape+padding, point to funcPtr
        HL.Set(fresh ctx "_", HL.Store(W64, HL.Var addrTmp, funcAddrExpr))
    ]

/// Emit IR to set closure captured variable (slot starts at offset 16)
let emitClosureSetCapture (ctx: CompileCtx) (closureExpr: HL.Expr) (captureIdx: int) (valueExpr: HL.Expr) : HL.Expr list =
    let ptrTmp = fresh ctx "cptr"
    let addrTmp = fresh ctx "caddr"
    let offset = 16L + (int64 captureIdx) * 4L  // shape + pad + funcPtr (8) + captureIdx * 4
    [
        // With 3-bit tagging, heap pointers have tag=000, no untagging needed
        HL.Set(ptrTmp, closureExpr)
        HL.Set(addrTmp, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const offset]))
        HL.Set(fresh ctx "_", HL.Store(W32, HL.Var addrTmp, valueExpr))
    ]

/// Emit IR to get closure function pointer (64-bit at offset 8)
let emitClosureGetFunc (ctx: CompileCtx) (closureExpr: HL.Expr) : HL.Expr * HL.Expr list =
    let ptrTmp = fresh ctx "cptr"
    let addrTmp = fresh ctx "faddr"
    let resultTmp = fresh ctx "funcptr"
    let stmts = [
        // With 3-bit tagging, heap pointers have tag=000, no untagging needed
        HL.Set(ptrTmp, closureExpr)
        HL.Set(addrTmp, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const 8L]))
        // Load 64-bit function pointer
        HL.Set(resultTmp, HL.Load(W64, HL.Var addrTmp))
    ]
    (HL.Var resultTmp, stmts)

/// Emit IR to get closure captured variable (captures start at offset 16)
let emitClosureGetCapture (ctx: CompileCtx) (closureExpr: HL.Expr) (captureIdx: int) : HL.Expr * HL.Expr list =
    let ptrTmp = fresh ctx "cptr"
    let addrTmp = fresh ctx "caddr"
    let compressedTmp = fresh ctx "compressed"
    let signbitTmp = fresh ctx "signbit"
    let offset = 16L + (int64 captureIdx) * 4L  // shape+pad+funcPtr(8) = 16, then captures
    let stmts = [
        // With 3-bit tagging, heap pointers have tag=000, no untagging needed
        HL.Set(ptrTmp, closureExpr)
        HL.Set(addrTmp, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const offset]))
        HL.Set(compressedTmp, HL.Load(W32, HL.Var addrTmp))
        HL.Set(signbitTmp, HL.Op(IAnd W64, [HL.Var compressedTmp; HL.Const 0x80000000L]))
    ]
    // Sign-extend
    let result = HL.Op(IOr W64, [HL.Var compressedTmp;
        HL.Op(IMul W64, [HL.Op(ICmp(W64, Gt), [HL.Var signbitTmp; HL.Const 0L]); HL.Const 0xFFFFFFFF00000000L])])
    (result, stmts)

// ============================================================================
// Intrinsic Inlining
// ============================================================================

/// Substitute variables in Expr
let rec substExpr (subst: Map<string, HL.Expr>) (expr: HL.Expr) : HL.Expr =
    match expr with
    | HL.Lit _ -> expr
    | HL.Var v ->
        match Map.tryFind v subst with
        | Some e -> e
        | None -> expr
    | HL.Op(op, args) ->
        HL.Op(op, List.map (substExpr subst) args)
    | HL.Intrinsic(intr, args) ->
        HL.Intrinsic(intr, List.map (substExpr subst) args)
    | HL.Builtin(name, args) ->
        HL.Builtin(name, List.map (substExpr subst) args)
    | HL.JsOp(op, args) ->
        HL.JsOp(op, List.map (substExpr subst) args)
    | HL.Load(size, ptr) ->
        HL.Load(size, substExpr subst ptr)
    | HL.Store(size, ptr, value) ->
        HL.Store(size, substExpr subst ptr, substExpr subst value)
    | HL.Call(name, args) ->
        HL.Call(name, List.map (substExpr subst) args)
    | HL.CallIndirect(addr, args) ->
        HL.CallIndirect(substExpr subst addr, List.map (substExpr subst) args)
    | HL.Builtin(name, args) ->
        HL.Builtin(name, List.map (substExpr subst) args)
    | HL.ICGet(obj, propHash, icDataAddr) ->
        HL.ICGet(substExpr subst obj, propHash, icDataAddr)
    | HL.FuncAddr _ -> expr  // Function name is constant
    | HL.This -> expr  // 'this' is not a variable
    | HL.JsCall(func, thisArg, args) ->
        HL.JsCall(func, substExpr subst thisArg, List.map (substExpr subst) args)
    | HL.JsCallIndirect(addr, thisArg, args) ->
        HL.JsCallIndirect(substExpr subst addr, substExpr subst thisArg, List.map (substExpr subst) args)
    // JS structural operations
    | HL.JsPropGet(obj, prop) ->
        HL.JsPropGet(substExpr subst obj, prop)
    | HL.JsPropGetDyn(obj, key) ->
        HL.JsPropGetDyn(substExpr subst obj, substExpr subst key)
    | HL.JsPropSet(obj, prop, value) ->
        HL.JsPropSet(substExpr subst obj, prop, substExpr subst value)
    | HL.JsPropSetDyn(obj, key, value) ->
        HL.JsPropSetDyn(substExpr subst obj, substExpr subst key, substExpr subst value)
    | HL.JsArrayGet(arr, idx) ->
        HL.JsArrayGet(substExpr subst arr, substExpr subst idx)
    | HL.JsArraySet(arr, idx, value) ->
        HL.JsArraySet(substExpr subst arr, substExpr subst idx, substExpr subst value)
    | HL.JsNewArray(elems) ->
        HL.JsNewArray(List.map (substExpr subst) elems)
    | HL.JsNewObject(props) ->
        HL.JsNewObject(props |> List.map (fun (name, value) -> (name, substExpr subst value)))
    // Control flow constructs (from TypedPtr intrinsics)
    | HL.Let(vars, value, body) ->
        // Remove bound vars from subst for body (shadowing)
        let subst' = vars |> List.fold (fun s v -> Map.remove v s) subst
        HL.Let(vars, substExpr subst value, substExpr subst' body)
    | HL.Seq(a, b) ->
        HL.Seq(substExpr subst a, substExpr subst b)
    | HL.If(cond, thenBr, elseBr) ->
        HL.If(substExpr subst cond, substExpr subst thenBr, substExpr subst elseBr)
    | HL.Set(v, value) ->
        // Set doesn't substitute the variable name, just the value
        HL.Set(v, substExpr subst value)
    | HL.Loop body ->
        HL.Loop(substExpr subst body)
    | HL.Break(level, values) ->
        HL.Break(level, List.map (substExpr subst) values)
    | HL.Continue level ->
        HL.Continue level
    | HL.Return values ->
        HL.Return(List.map (substExpr subst) values)
    | HL.Lambda(paramNames, body) ->
        // Remove params from subst for body
        let subst' = paramNames |> List.fold (fun s v -> Map.remove v s) subst
        HL.Lambda(paramNames, substExpr subst' body)
    | HL.LetRec(bindings, body) ->
        // Remove all bound names from subst
        let names = bindings |> List.map (fun (n, _, _) -> n)
        let subst' = names |> List.fold (fun s v -> Map.remove v s) subst
        let bindings' = bindings |> List.map (fun (n, ps, b) ->
            let subst'' = ps |> List.fold (fun s v -> Map.remove v s) subst'
            (n, ps, substExpr subst'' b))
        HL.LetRec(bindings', substExpr subst' body)
    | HL.Block body ->
        HL.Block(substExpr subst body)
    | HL.Await(promise, asyncPromise) ->
        HL.Await(substExpr subst promise, asyncPromise)

/// Collect all variables assigned (Set) in an expression (local variables)
let rec collectAssignedVars (expr: HL.Expr) : Set<string> =
    match expr with
    | HL.Lit _ | HL.Var _ | HL.This | HL.FuncAddr _ -> Set.empty
    | HL.Set(v, value) -> Set.add v (collectAssignedVars value)
    | HL.Let(_, value, body) -> Set.union (collectAssignedVars value) (collectAssignedVars body)
    | HL.LetRec(bindings, body) ->
        let bindingVars = bindings |> List.map (fun (_, _, b) -> collectAssignedVars b) |> Set.unionMany
        Set.union bindingVars (collectAssignedVars body)
    | HL.Lambda(_, body) -> collectAssignedVars body
    | HL.Seq(a, b) -> Set.union (collectAssignedVars a) (collectAssignedVars b)
    | HL.If(c, t, e) -> Set.unionMany [collectAssignedVars c; collectAssignedVars t; collectAssignedVars e]
    | HL.Loop body -> collectAssignedVars body
    | HL.Break(_, values) -> values |> List.map collectAssignedVars |> Set.unionMany
    | HL.Continue _ -> Set.empty
    | HL.Return values -> values |> List.map collectAssignedVars |> Set.unionMany
    | HL.Op(_, args) -> args |> List.map collectAssignedVars |> Set.unionMany
    | HL.Load(_, ptr) -> collectAssignedVars ptr
    | HL.Store(_, ptr, value) -> Set.union (collectAssignedVars ptr) (collectAssignedVars value)
    | HL.JsOp(_, args) -> args |> List.map collectAssignedVars |> Set.unionMany
    | HL.JsPropGet(obj, _) -> collectAssignedVars obj
    | HL.JsPropSet(obj, _, value) -> Set.union (collectAssignedVars obj) (collectAssignedVars value)
    | HL.JsPropGetDyn(obj, key) -> Set.union (collectAssignedVars obj) (collectAssignedVars key)
    | HL.JsPropSetDyn(obj, key, value) -> Set.unionMany [collectAssignedVars obj; collectAssignedVars key; collectAssignedVars value]
    | HL.JsArrayGet(arr, idx) -> Set.union (collectAssignedVars arr) (collectAssignedVars idx)
    | HL.JsArraySet(arr, idx, value) -> Set.unionMany [collectAssignedVars arr; collectAssignedVars idx; collectAssignedVars value]
    | HL.JsNewArray elems -> elems |> List.map collectAssignedVars |> Set.unionMany
    | HL.JsNewObject props -> props |> List.map (snd >> collectAssignedVars) |> Set.unionMany
    | HL.Call(_, args) -> args |> List.map collectAssignedVars |> Set.unionMany
    | HL.CallIndirect(addr, args) -> Set.union (collectAssignedVars addr) (args |> List.map collectAssignedVars |> Set.unionMany)
    | HL.Builtin(_, args) -> args |> List.map collectAssignedVars |> Set.unionMany
    | HL.Intrinsic(_, args) -> args |> List.map collectAssignedVars |> Set.unionMany
    | HL.Throw(_, payload) -> payload |> List.map collectAssignedVars |> Set.unionMany
    | HL.Try(body, catches, catchAll) ->
        let bodyVars = collectAssignedVars body
        let catchVars = catches |> List.map (fun (_, bindings, handler) ->
            Set.union (Set.ofList bindings) (collectAssignedVars handler)) |> Set.unionMany
        let catchAllVars = catchAll |> Option.map collectAssignedVars |> Option.defaultValue Set.empty
        Set.unionMany [bodyVars; catchVars; catchAllVars]
    | HL.Rethrow _ -> Set.empty
    | HL.JsCall(_, thisArg, args) -> Set.union (collectAssignedVars thisArg) (args |> List.map collectAssignedVars |> Set.unionMany)
    | HL.JsCallIndirect(addr, thisArg, args) -> Set.unionMany [collectAssignedVars addr; collectAssignedVars thisArg; args |> List.map collectAssignedVars |> Set.unionMany]
    | HL.ICGet(obj, _, _) -> collectAssignedVars obj
    | HL.Await(promise, _) -> collectAssignedVars promise

/// Rename all local variables to fresh names
let renameLocals (ctx: CompileCtx) (paramNames: string list) (body: HL.Expr) : HL.Expr =
    let localVars = collectAssignedVars body
    // Exclude parameters (they're substituted separately)
    let localsToRename = Set.difference localVars (Set.ofList paramNames)
    // Build rename map: oldName -> freshName
    let renameMap =
        localsToRename
        |> Set.toList
        |> List.map (fun v -> (v, fresh ctx v))
        |> Map.ofList
    // Rename in body (substitute old names with Var(newName))
    let renameSubst = renameMap |> Map.map (fun _ newName -> HL.Var newName)
    // Substitute and also rename LHS of Set
    let rec renameExpr (expr: HL.Expr) : HL.Expr =
        match expr with
        | HL.Set(v, value) ->
            let newV = Map.tryFind v renameMap |> Option.defaultValue v
            HL.Set(newV, substExpr renameSubst value)
        | _ -> substExpr renameSubst expr
    renameExpr body

/// Inline an intrinsic call, returning Expr
/// The intrinsic body is an Expr, we need to convert to expression context
let inlineIntrinsic (ctx: CompileCtx) (intr: JsIntrinsic) (args: HL.Expr list) : HL.Expr * HL.Expr list =
    // First rename all local variables to fresh names to avoid collisions
    let renamedBody = renameLocals ctx intr.Parameters intr.Body

    // Build substitution map: param -> arg
    let subst =
        List.zip intr.Parameters args
        |> Map.ofList

    // Substitute parameters in renamed body
    let body = substExpr subst renamedBody

    // Simple extraction: look for Return at the end of a flat Seq
    // Or treat the body as an expression if it's a simple operation
    //
    // IMPORTANT: We DON'T extract prefix from inside Let bodies because
    // the prefix might reference variables bound by outer Lets. Instead,
    // we only extract prefix from top-level Seq chains, and rebuild Lets
    // around the final result (keeping all statements inside the Let scope).
    let rec extractReturn (expr: HL.Expr) : HL.Expr option * HL.Expr list =
        match expr with
        | HL.Return [e] -> (Some e, [])
        | HL.Seq(a, b) ->
            let (result, suffix) = extractReturn b
            match result with
            | Some _ -> (result, a :: suffix)
            | None -> (None, [expr])
        // Let: recurse into body, but keep ALL statements inside the Let
        // by wrapping the extracted result expression
        | HL.Let(vars, value, body) ->
            let (result, prefix) = extractReturnKeepingScope body
            match result with
            | Some e -> (Some (HL.Let(vars, value, e)), prefix)
            | None -> (None, [expr])
        // If: recurse into both branches, combine results
        | HL.If(cond, thenBr, elseBr) ->
            let (thenResult, _) = extractReturnKeepingScope thenBr
            let (elseResult, _) = extractReturnKeepingScope elseBr
            match thenResult, elseResult with
            | Some thenE, Some elseE -> (Some (HL.If(cond, thenE, elseE)), [])
            | _ -> (None, [expr])
        // Simple expression cases - treat as the result directly
        | HL.Var _ | HL.Lit _ | HL.Op(_, _) | HL.Load(_, _) -> (Some expr, [])
        | _ -> (None, [expr])
    // Helper: extract return but DON'T split out prefix statements
    // This keeps all statements inside their variable scope
    and extractReturnKeepingScope (expr: HL.Expr) : HL.Expr option * HL.Expr list =
        match expr with
        | HL.Return [e] -> (Some e, [])
        | HL.Seq(a, b) ->
            let (result, _) = extractReturnKeepingScope b
            match result with
            | Some e -> (Some (HL.Seq(a, e)), [])  // Keep 'a' in the Seq, don't extract
            | None -> (None, [])
        | HL.Let(vars, value, body) ->
            let (result, _) = extractReturnKeepingScope body
            match result with
            | Some e -> (Some (HL.Let(vars, value, e)), [])
            | None -> (None, [])
        // If: recurse into both branches
        | HL.If(cond, thenBr, elseBr) ->
            let (thenResult, _) = extractReturnKeepingScope thenBr
            let (elseResult, _) = extractReturnKeepingScope elseBr
            match thenResult, elseResult with
            | Some thenE, Some elseE -> (Some (HL.If(cond, thenE, elseE)), [])
            | _ -> (None, [])
        | HL.Var _ | HL.Lit _ | HL.Op(_, _) | HL.Load(_, _) -> (Some expr, [])
        | _ -> (None, [])

    match extractReturn body with
    | (Some e, prefix) -> (e, prefix)
    | (None, _) ->
        // Complex intrinsic - should be a function call instead
        failwithf "Intrinsic '%s' has complex control flow - should be compiled as function" intr.Name

// ============================================================================
// JS AST to Expr/Expr
// ============================================================================

/// Compile JS expression to Expr
/// Returns (expr, prefix_stmts) where prefix_stmts are statements that must execute before
let rec compileExpr (ctx: CompileCtx) (expr: Expr) : HL.Expr * HL.Expr list =
    match expr with
    | ENumber n ->
        // Check if it can be represented as Smi (29-bit signed integer with 3-bit tag)
        if canBeSmi n then
            // Convert to Smi representation: (n << 3) | 1 (tag = 001)
            let smi = (int64 n <<< 3) ||| Js.Value.Tagged.Tag.Smi
            (HL.Const smi, [])
        else
            // Allocate HeapNumber for float or large integer
            emitHeapNumberAlloc ctx n

    | EBool true -> (HL.Const(SpecialValues.trueValue()), [])
    | EBool false -> (HL.Const(SpecialValues.falseValue()), [])
    | ENull -> (HL.Const(SpecialValues.nullValue()), [])
    | EUndefined -> (HL.Const(SpecialValues.undefinedValue()), [])

    | EString str ->
        // Allocate string on heap with [tag:4][len:4][chars...]
        emitStringAlloc ctx str

    | EVar name ->
        // Check if it's a global from prelude (Array, Math, Promise, etc.)
        match Map.tryFind name ctx.Globals with
        | Some value ->
            // Global found - return as constant (baked into code)
            (HL.Const value, [])
        | None ->
            // Regular variable
            (HL.Var name, [])

    | EBinary(op, left, right) ->
        let (l, lPre) = compileExpr ctx left
        let (r, rPre) = compileExpr ctx right

        // Smi arithmetic with 3-bit tagging (tag = 001):
        // Smi value = (n << 3) | 1
        // - Add: ((a>>3) + (b>>3)) << 3 | 1 = untag, add, retag
        // - Sub: ((a>>3) - (b>>3)) << 3 | 1 = untag, sub, retag
        // - Mul: ((a>>3) * (b>>3)) << 3 | 1 = untag both, mul, retag
        // - Div: ((a>>3) / (b>>3)) << 3 | 1 = untag both, div, retag
        // Optimization: (a-1) + (b-1) + 2 = a + b simplifies add/sub
        // Actually for add: (a<<3|1) + (b<<3|1) - 1 = ((a+b)<<3|1)
        let result =
            match op with
            | BinOp.Add ->
                // (a + b - 1) gives correct Smi result
                HL.Op(ISub W64, [HL.Op(IAdd W64, [l; r]); HL.Const 1L])
            | BinOp.Sub ->
                // (a - b + 1) gives correct Smi result
                HL.Op(IAdd W64, [HL.Op(ISub W64, [l; r]); HL.Const 1L])
            | BinOp.Mul ->
                // Untag both, multiply, retag: ((a>>3) * (b>>3)) << 3 | 1
                let aVal = HL.Op(IShr W64, [l; HL.Const 3L])
                let bVal = HL.Op(IShr W64, [r; HL.Const 3L])
                let product = HL.Op(IMul W64, [aVal; bVal])
                HL.Op(IOr W64, [HL.Op(IShl W64, [product; HL.Const 3L]); HL.Const 1L])
            | BinOp.Div ->
                // Untag both, divide, retag: ((a>>3) / (b>>3)) << 3 | 1
                let aVal = HL.Op(IShr W64, [l; HL.Const 3L])
                let bVal = HL.Op(IShr W64, [r; HL.Const 3L])
                let quotient = HL.Op(IDiv W64, [aVal; bVal])
                HL.Op(IOr W64, [HL.Op(IShl W64, [quotient; HL.Const 3L]); HL.Const 1L])
            | BinOp.Mod ->
                // Untag both, mod, retag: ((a>>3) % (b>>3)) << 3 | 1
                let aVal = HL.Op(IShr W64, [l; HL.Const 3L])
                let bVal = HL.Op(IShr W64, [r; HL.Const 3L])
                let remainder = HL.JsOp(JsMod, [aVal; bVal])
                HL.Op(IOr W64, [HL.Op(IShl W64, [remainder; HL.Const 3L]); HL.Const 1L])
            | BinOp.Lt -> wrapBoolean (HL.Op(ICmp(W64, Lt), [l; r]))
            | BinOp.Le -> wrapBoolean (HL.Op(ICmp(W64, Le), [l; r]))
            | BinOp.Gt -> wrapBoolean (HL.Op(ICmp(W64, Gt), [l; r]))
            | BinOp.Ge -> wrapBoolean (HL.Op(ICmp(W64, Ge), [l; r]))
            | BinOp.Eq -> wrapBoolean (HL.Op(ICmp(W64, Eq), [l; r]))  // TODO: type coercion
            | BinOp.Ne -> wrapBoolean (HL.Op(ICmp(W64, Ne), [l; r]))  // TODO: type coercion
            // Strict equality handled below with extra prefix
            | BinOp.StrictEq | BinOp.StrictNe -> HL.Const 0L  // placeholder
            | BinOp.And -> HL.Op(IAnd W64, [l; r])
            | BinOp.Or -> HL.Op(IOr W64, [l; r])
            // Bitwise operators with 3-bit tagging (Smi = (n << 3) | 1)
            // Need to untag, perform operation, retag
            | BinOp.BitAnd ->
                // Untag both, AND, retag
                let untagL = HL.Op(IShr W64, [l; HL.Const 3L])
                let untagR = HL.Op(IShr W64, [r; HL.Const 3L])
                let result = HL.Op(IAnd W64, [untagL; untagR])
                HL.Op(IOr W64, [HL.Op(IShl W64, [result; HL.Const 3L]); HL.Const Js.Value.Tagged.Tag.Smi])
            | BinOp.BitOr ->
                // Untag both, OR, retag
                let untagL = HL.Op(IShr W64, [l; HL.Const 3L])
                let untagR = HL.Op(IShr W64, [r; HL.Const 3L])
                let result = HL.Op(IOr W64, [untagL; untagR])
                HL.Op(IOr W64, [HL.Op(IShl W64, [result; HL.Const 3L]); HL.Const Js.Value.Tagged.Tag.Smi])
            | BinOp.BitXor ->
                // Untag both, XOR, retag
                let untagL = HL.Op(IShr W64, [l; HL.Const 3L])
                let untagR = HL.Op(IShr W64, [r; HL.Const 3L])
                let result = HL.Op(IXor W64, [untagL; untagR])
                HL.Op(IOr W64, [HL.Op(IShl W64, [result; HL.Const 3L]); HL.Const Js.Value.Tagged.Tag.Smi])
            | BinOp.Shl ->
                // Untag both, shift left, retag
                let untagL = HL.Op(IShr W64, [l; HL.Const 3L])
                let untagR = HL.Op(IShr W64, [r; HL.Const 3L])
                let result = HL.Op(IShl W64, [untagL; untagR])
                HL.Op(IOr W64, [HL.Op(IShl W64, [result; HL.Const 3L]); HL.Const Js.Value.Tagged.Tag.Smi])
            | BinOp.Shr ->
                // Untag both, shift right, retag
                let untagL = HL.Op(IShr W64, [l; HL.Const 3L])
                let untagR = HL.Op(IShr W64, [r; HL.Const 3L])
                let result = HL.Op(IShr W64, [untagL; untagR])
                HL.Op(IOr W64, [HL.Op(IShl W64, [result; HL.Const 3L]); HL.Const Js.Value.Tagged.Tag.Smi])

        // Handle strict equality - pointer equality for now
        // TODO: String content comparison requires compiled function call
        match op with
        | BinOp.StrictEq ->
            let (eqExpr, eqPre) = emitStrictEq ctx l r
            (eqExpr, lPre @ rPre @ eqPre)
        | BinOp.StrictNe ->
            let (eqExpr, eqPre) = emitStrictEq ctx l r
            let neExpr = HL.Op(ISub W64, [HL.Const 1L; eqExpr])
            (neExpr, lPre @ rPre @ eqPre)
        | _ ->
            (result, lPre @ rPre)

    | EUnary(UnaryOp.Neg, operand) ->
        let (e, pre) = compileExpr ctx operand
        // Smi negation: -(n<<3|1) + 2 = (-n<<3)|1
        // Formula: 0 - e + 2
        (HL.Op(IAdd W64, [HL.Op(ISub W64, [HL.Const 0L; e]); HL.Const 2L]), pre)

    | EUnary(UnaryOp.Not, operand) ->
        let (e, pre) = compileExpr ctx operand
        // Logical not: if e then 0 else 1
        let tmp = fresh ctx "not"
        let stmt = HL.If(e, HL.Set(tmp, HL.Const 0L), HL.Set(tmp, HL.Const 1L))
        (HL.Var tmp, pre @ [stmt])

    | EUnary(UnaryOp.TypeOf, operand) ->
        // typeof returns a type indicator using new 3-bit tagging
        // Type codes as Smis (shifted left by 3, tag = 001):
        // "undefined" = (0 << 3) | 1 = 1
        // "boolean"   = (1 << 3) | 1 = 9
        // "number"    = (2 << 3) | 1 = 17
        // "string"    = (3 << 3) | 1 = 25
        // "object"    = (4 << 3) | 1 = 33
        // "function"  = (5 << 3) | 1 = 41
        let (e, pre) = compileExpr ctx operand
        let typeofResult = fresh ctx "typeofval"

        // Extract 3-bit tag: tag = e & 7
        let valueTag = HL.Op(IAnd W64, [e; HL.Const Js.Value.Tagged.Tag.Mask])

        // With 3-bit tagging:
        // 000 = Heap pointer
        // 001 = Smi (number)
        // 010 = null
        // 011 = undefined
        // 100 = false (boolean)
        // 101 = true (boolean)
        let stmts = [
            // Default to "undefined"
            HL.Set(typeofResult, HL.Const 1L)

            // Check for Smi (tag = 001) -> "number"
            HL.If(HL.Op(ICmp(W64, Eq), [valueTag; HL.Const Js.Value.Tagged.Tag.Smi]),
                HL.Set(typeofResult, HL.Const 17L),
                HL.Lit(HL.LInt 0L))

            // Check for null (tag = 010) -> "object" (JS quirk)
            HL.If(HL.Op(ICmp(W64, Eq), [valueTag; HL.Const Js.Value.Tagged.Tag.Null]),
                HL.Set(typeofResult, HL.Const 33L),
                HL.Lit(HL.LInt 0L))

            // Check for undefined (tag = 011) -> "undefined"
            HL.If(HL.Op(ICmp(W64, Eq), [valueTag; HL.Const Js.Value.Tagged.Tag.Undefined]),
                HL.Set(typeofResult, HL.Const 1L),
                HL.Lit(HL.LInt 0L))

            // Check for boolean (tag = 10x) -> "boolean"
            // (tag & 0b110) == 0b100 means tag is 100 or 101
            HL.If(HL.Op(ICmp(W64, Eq), [HL.Op(IAnd W64, [valueTag; HL.Const 0b110L]); HL.Const 0b100L]),
                HL.Set(typeofResult, HL.Const 9L),
                HL.Lit(HL.LInt 0L))

            // Check for heap (tag = 000 and value != 0) -> check heap tag
            HL.If(HL.Op(IAnd W64, [
                    HL.Op(ICmp(W64, Eq), [valueTag; HL.Const Js.Value.Tagged.Tag.Heap]);
                    HL.Op(ICmp(W64, Ne), [e; HL.Const 0L])]),
                HL.seqList [
                    // Load heap object tag byte
                    let heapTag = HL.Load(W8, e)
                    // HeapNumber(0) -> "number"
                    HL.If(HL.Op(ICmp(W64, Eq), [heapTag; HL.Const 0L]),
                        HL.Set(typeofResult, HL.Const 17L),
                        HL.Lit(HL.LInt 0L))
                    // String(1) -> "string"
                    HL.If(HL.Op(ICmp(W64, Eq), [heapTag; HL.Const 1L]),
                        HL.Set(typeofResult, HL.Const 25L),
                        HL.Lit(HL.LInt 0L))
                    // Object(2) -> "object"
                    HL.If(HL.Op(ICmp(W64, Eq), [heapTag; HL.Const 2L]),
                        HL.Set(typeofResult, HL.Const 33L),
                        HL.Lit(HL.LInt 0L))
                    // Function(3) -> "function"
                    HL.If(HL.Op(ICmp(W64, Eq), [heapTag; HL.Const 3L]),
                        HL.Set(typeofResult, HL.Const 41L),
                        HL.Lit(HL.LInt 0L))
                    // Array(4) -> "object"
                    HL.If(HL.Op(ICmp(W64, Eq), [heapTag; HL.Const 4L]),
                        HL.Set(typeofResult, HL.Const 33L),
                        HL.Lit(HL.LInt 0L))
                ],
                HL.Lit(HL.LInt 0L))
        ]
        (HL.Var typeofResult, pre @ stmts)

    | EUnary(UnaryOp.BitNot, operand) ->
        let (e, pre) = compileExpr ctx operand
        // ~x for Smi with 3-bit tag: untag (>>3), bitwise not, retag (<<3 | 1)
        let untagged = HL.Op(IShr W64, [e; HL.Const 3L])
        let notted = HL.Op(IXor W64, [untagged; HL.Const -1L])  // XOR with -1 is bitwise NOT
        let retagged = HL.Op(IOr W64, [HL.Op(IShl W64, [notted; HL.Const 3L]); HL.Const Js.Value.Tagged.Tag.Smi])
        (retagged, pre)

    | EUnary(UnaryOp.PreInc, operand) ->
        // ++x: x = x + 1; return x
        // For Smi with 3-bit tag, +1 means +8 (because values are shifted by 3)
        match operand with
        | EVar name ->
            if Set.contains name ctx.ConstVars then
                failwithf "Cannot assign to const variable '%s'" name
            let incr = HL.Op(IAdd W64, [HL.Var name; HL.Const 8L])
            (incr, [HL.Set(name, incr)])
        | EProperty(EVar objName, prop) ->
            // ++obj.prop with known layout
            match Map.tryFind objName ctx.ObjectLayouts with
            | Some layout ->
                match Map.tryFind prop layout with
                | Some slotIdx ->
                    let oldVal = fresh ctx "oldval"
                    let newVal = fresh ctx "newval"
                    let slotConst = HL.Const (int64 slotIdx)
                    let (getExpr, getStmts) = emitObjGet ctx (HL.Var objName) slotConst
                    let (_, setStmts) = emitObjSet ctx (HL.Var objName) slotConst (HL.Var newVal)
                    (HL.Var newVal, getStmts @
                        [HL.Set(oldVal, getExpr); HL.Set(newVal, HL.Op(IAdd W64, [HL.Var oldVal; HL.Const 8L]))] @
                        setStmts)
                | None -> (HL.Const 0L, [])
            | None -> (HL.Const 0L, [])
        | EIndex(arr, idx) ->
            // ++arr[i]: get value, add 1, set value, return new value
            let (arrExpr, arrPre) = compileExpr ctx arr
            let (idxExpr, idxPre) = compileExpr ctx idx
            let arrTmp = fresh ctx "arr"
            let idxTmp = fresh ctx "idx"
            let oldVal = fresh ctx "oldval"
            let newVal = fresh ctx "newval"

            // For array access, use direct slot operations
            // Index needs to be converted: Smi idx >> 3 (untag), then +1 for slot offset (slot 0 is length)
            let slotIdx = HL.Op(IAdd W64, [HL.Op(IShr W64, [HL.Var idxTmp; HL.Const 3L]); HL.Const 1L])

            let (getExpr, getStmts) = emitObjGet ctx (HL.Var arrTmp) slotIdx
            let (_, setStmts) = emitObjSet ctx (HL.Var arrTmp) slotIdx (HL.Var newVal)

            (HL.Var newVal, arrPre @ idxPre @
                [HL.Set(arrTmp, arrExpr); HL.Set(idxTmp, idxExpr)] @
                getStmts @ [HL.Set(oldVal, getExpr); HL.Set(newVal, HL.Op(IAdd W64, [HL.Var oldVal; HL.Const 8L]))] @
                setStmts)
        | _ ->
            (HL.Const 0L, [])

    | EUnary(UnaryOp.PreDec, operand) ->
        // --x: x = x - 1; return x
        match operand with
        | EVar name ->
            if Set.contains name ctx.ConstVars then
                failwithf "Cannot assign to const variable '%s'" name
            let decr = HL.Op(ISub W64, [HL.Var name; HL.Const 8L])
            (decr, [HL.Set(name, decr)])
        | EProperty(EVar objName, prop) ->
            // --obj.prop with known layout
            match Map.tryFind objName ctx.ObjectLayouts with
            | Some layout ->
                match Map.tryFind prop layout with
                | Some slotIdx ->
                    let oldVal = fresh ctx "oldval"
                    let newVal = fresh ctx "newval"
                    let slotConst = HL.Const (int64 slotIdx)
                    let (getExpr, getStmts) = emitObjGet ctx (HL.Var objName) slotConst
                    let (_, setStmts) = emitObjSet ctx (HL.Var objName) slotConst (HL.Var newVal)
                    (HL.Var newVal, getStmts @
                        [HL.Set(oldVal, getExpr); HL.Set(newVal, HL.Op(ISub W64, [HL.Var oldVal; HL.Const 8L]))] @
                        setStmts)
                | None -> (HL.Const 0L, [])
            | None -> (HL.Const 0L, [])
        | EIndex(arr, idx) ->
            // --arr[i]
            let (arrExpr, arrPre) = compileExpr ctx arr
            let (idxExpr, idxPre) = compileExpr ctx idx
            let arrTmp = fresh ctx "arr"
            let idxTmp = fresh ctx "idx"
            let oldVal = fresh ctx "oldval"
            let newVal = fresh ctx "newval"
            let slotIdx = HL.Op(IAdd W64, [HL.Op(IShr W64, [HL.Var idxTmp; HL.Const 3L]); HL.Const 1L])
            let (getExpr, getStmts) = emitObjGet ctx (HL.Var arrTmp) slotIdx
            let (_, setStmts) = emitObjSet ctx (HL.Var arrTmp) slotIdx (HL.Var newVal)
            (HL.Var newVal, arrPre @ idxPre @
                [HL.Set(arrTmp, arrExpr); HL.Set(idxTmp, idxExpr)] @
                getStmts @ [HL.Set(oldVal, getExpr); HL.Set(newVal, HL.Op(ISub W64, [HL.Var oldVal; HL.Const 8L]))] @
                setStmts)
        | _ ->
            (HL.Const 0L, [])

    | EUnary(UnaryOp.PostInc, operand) ->
        // x++: tmp = x; x = x + 1; return tmp
        match operand with
        | EVar name ->
            if Set.contains name ctx.ConstVars then
                failwithf "Cannot assign to const variable '%s'" name
            let tmp = fresh ctx "postinc"
            let incr = HL.Op(IAdd W64, [HL.Var name; HL.Const 8L])
            (HL.Var tmp, [HL.Set(tmp, HL.Var name); HL.Set(name, incr)])
        | EProperty(EVar objName, prop) ->
            // obj.prop++ with known layout: return old value, store new value
            match Map.tryFind objName ctx.ObjectLayouts with
            | Some layout ->
                match Map.tryFind prop layout with
                | Some slotIdx ->
                    let oldVal = fresh ctx "oldval"
                    let newVal = fresh ctx "newval"
                    let slotConst = HL.Const (int64 slotIdx)
                    let (getExpr, getStmts) = emitObjGet ctx (HL.Var objName) slotConst
                    let (_, setStmts) = emitObjSet ctx (HL.Var objName) slotConst (HL.Var newVal)
                    (HL.Var oldVal, getStmts @
                        [HL.Set(oldVal, getExpr); HL.Set(newVal, HL.Op(IAdd W64, [HL.Var oldVal; HL.Const 8L]))] @
                        setStmts)
                | None -> (HL.Const 0L, [])
            | None -> (HL.Const 0L, [])
        | EIndex(arr, idx) ->
            // arr[i]++: return old value, store new value
            let (arrExpr, arrPre) = compileExpr ctx arr
            let (idxExpr, idxPre) = compileExpr ctx idx
            let arrTmp = fresh ctx "arr"
            let idxTmp = fresh ctx "idx"
            let oldVal = fresh ctx "oldval"
            let newVal = fresh ctx "newval"
            let slotIdx = HL.Op(IAdd W64, [HL.Op(IShr W64, [HL.Var idxTmp; HL.Const 3L]); HL.Const 1L])
            let (getExpr, getStmts) = emitObjGet ctx (HL.Var arrTmp) slotIdx
            let (_, setStmts) = emitObjSet ctx (HL.Var arrTmp) slotIdx (HL.Var newVal)
            (HL.Var oldVal, arrPre @ idxPre @
                [HL.Set(arrTmp, arrExpr); HL.Set(idxTmp, idxExpr)] @
                getStmts @ [HL.Set(oldVal, getExpr); HL.Set(newVal, HL.Op(IAdd W64, [HL.Var oldVal; HL.Const 8L]))] @
                setStmts)
        | _ ->
            (HL.Const 0L, [])

    | EUnary(UnaryOp.PostDec, operand) ->
        // x--: tmp = x; x = x - 1; return tmp
        match operand with
        | EVar name ->
            if Set.contains name ctx.ConstVars then
                failwithf "Cannot assign to const variable '%s'" name
            let tmp = fresh ctx "postdec"
            let decr = HL.Op(ISub W64, [HL.Var name; HL.Const 8L])
            (HL.Var tmp, [HL.Set(tmp, HL.Var name); HL.Set(name, decr)])
        | EProperty(EVar objName, prop) ->
            // obj.prop-- with known layout: return old value, store new value
            match Map.tryFind objName ctx.ObjectLayouts with
            | Some layout ->
                match Map.tryFind prop layout with
                | Some slotIdx ->
                    let oldVal = fresh ctx "oldval"
                    let newVal = fresh ctx "newval"
                    let slotConst = HL.Const (int64 slotIdx)
                    let (getExpr, getStmts) = emitObjGet ctx (HL.Var objName) slotConst
                    let (_, setStmts) = emitObjSet ctx (HL.Var objName) slotConst (HL.Var newVal)
                    (HL.Var oldVal, getStmts @
                        [HL.Set(oldVal, getExpr); HL.Set(newVal, HL.Op(ISub W64, [HL.Var oldVal; HL.Const 8L]))] @
                        setStmts)
                | None -> (HL.Const 0L, [])
            | None -> (HL.Const 0L, [])
        | EIndex(arr, idx) ->
            // arr[i]--: return old value, store new value
            let (arrExpr, arrPre) = compileExpr ctx arr
            let (idxExpr, idxPre) = compileExpr ctx idx
            let arrTmp = fresh ctx "arr"
            let idxTmp = fresh ctx "idx"
            let oldVal = fresh ctx "oldval"
            let newVal = fresh ctx "newval"
            let slotIdx = HL.Op(IAdd W64, [HL.Op(IShr W64, [HL.Var idxTmp; HL.Const 3L]); HL.Const 1L])
            let (getExpr, getStmts) = emitObjGet ctx (HL.Var arrTmp) slotIdx
            let (_, setStmts) = emitObjSet ctx (HL.Var arrTmp) slotIdx (HL.Var newVal)
            (HL.Var oldVal, arrPre @ idxPre @
                [HL.Set(arrTmp, arrExpr); HL.Set(idxTmp, idxExpr)] @
                getStmts @ [HL.Set(oldVal, getExpr); HL.Set(newVal, HL.Op(ISub W64, [HL.Var oldVal; HL.Const 8L]))] @
                setStmts)
        | _ ->
            (HL.Const 0L, [])

    | ECall(EVar name, args) when name.StartsWith("__") ->
        // Intrinsic call - inline if in prelude mode
        match ctx.Intrinsics with
        | Some registry ->
            match tryFind registry name with
            | Some intr ->
                // Compile arguments
                let (argExprs, argPres) =
                    args |> List.map (compileExpr ctx) |> List.unzip
                let allPre = List.concat argPres

                // Inline the intrinsic
                let (result, intrPre) = inlineIntrinsic ctx intr argExprs

                (result, allPre @ intrPre)

            | None ->
                failwithf "Unknown intrinsic: %s" name
        | None ->
            failwithf "Intrinsic %s not allowed outside prelude" name

    | ECall(EVar name, args) ->
        // Check if this might be a closure call (function stored in variable)
        let isClosure = Set.contains name ctx.EscapingFunctions || Set.contains name ctx.ClosureVars
        if isClosure then
            // This is a call through a closure variable
            // Load function pointer from closure, then call with closure as first arg
            let (argExprs, argPres) = args |> List.map (compileExpr ctx) |> List.unzip
            let closureTmp = fresh ctx "closure"
            let (funcPtr, funcPtrStmts) = emitClosureGetFunc ctx (HL.Var closureTmp)
            let closureArg = HL.Var closureTmp  // Closure is passed as first arg
            let allStmts = List.concat argPres @ [HL.Set(closureTmp, HL.Var name)] @ funcPtrStmts
            (HL.CallIndirect(funcPtr, closureArg :: argExprs), allStmts)
        else
            // Regular function call (lambda lifted)
            let (argExprs, argPres) = args |> List.map (compileExpr ctx) |> List.unzip

            // Check for lambda-lifted captures
            let capturedArgs =
                match Map.tryFind name ctx.FunctionCaptures with
                | Some captures -> captures |> List.map HL.Var
                | None -> []

            // Add captured variables to call
            (HL.Call(name, argExprs @ capturedArgs), List.concat argPres)

    | ECall(EProperty(EVar objName, methodName), args) when Map.containsKey objName ctx.Globals ->
        // Method call on known global (Math.min, etc.)
        // Use direct slot access since we know the shape at compile time
        let globalAddr = ctx.Globals.[objName]
        let objPtr = nativeint globalAddr
        let shapeId = Js.Object.JsObject.readShapeId objPtr
        match Js.Object.Shape.registry.GetShape(int64 shapeId) with
        | Some shape ->
            match shape.PropertyMap.TryGetValue(methodName) with
            | true, slotIdx ->
                // Compile arguments
                let (argExprs, argPres) = args |> List.map (compileExpr ctx) |> List.unzip

                // Direct slot read for method
                let methodTmp = fresh ctx "method"
                let slotConst = HL.Const (int64 slotIdx)
                let (getExpr, getStmts) = emitObjGet ctx (HL.Const globalAddr) slotConst

                // Extract function pointer from closure
                let (funcPtr, funcPtrStmts) = emitClosureGetFunc ctx (HL.Var methodTmp)

                let allPre =
                    List.concat argPres @
                    getStmts @
                    [HL.Set(methodTmp, getExpr)] @
                    funcPtrStmts

                // Call with closure as first argument
                (HL.CallIndirect(funcPtr, HL.Var methodTmp :: argExprs), allPre)
            | false, _ ->
                // Method not found on global - return undefined
                (HL.Const Js.Value.Tagged.jsUndefined, [])
        | None ->
            failwithf "Global '%s' has unknown shape %d" objName shapeId

    | ECall(EProperty(obj, methodName), args) ->
        // Method call: obj.method(args)
        // 1. Evaluate obj (becomes 'this')
        // 2. Get method from obj.methodName via IC
        // 3. Extract function pointer from method (assuming closure)
        // 4. Call with this=obj

        // Compile object expression
        let (objExpr, objPre) = compileExpr ctx obj

        // Save object to temp (it becomes 'this' and is also used for property access)
        let objTmp = fresh ctx "recv"

        // Compile arguments
        let (argExprs, argPres) = args |> List.map (compileExpr ctx) |> List.unzip

        // Get method using IC (same as property access)
        let expectedShape =
            ctx.Shapes.All()
            |> List.tryPick (fun shape ->
                match Map.tryFind methodName shape.Slots with
                | Some slotIdx -> Some (shape.Id, slotIdx)
                | None -> None)

        let (shapeId, slotOffset) =
            match expectedShape with
            | Some (id, slot) -> (id, slot)
            | None ->
                let newShape = ctx.Shapes.GetOrCreate(Map.ofList [(methodName, 0)])
                (newShape.Id, 0)

        let icAddr = ctx.ICData.Allocate(shapeId, slotOffset)
        let propHash = Intrinsics.hashPropertyName methodName

        // Get method value via IC, then extract function pointer
        let methodTmp = fresh ctx "method"
        let getMethodStmt = HL.Set(methodTmp, HL.ICGet(HL.Var objTmp, propHash, int64 icAddr))

        // Extract function pointer from closure (method at slot 0 = offset 4)
        let (funcPtr, funcPtrStmts) = emitClosureGetFunc ctx (HL.Var methodTmp)

        let allPre =
            objPre @
            [HL.Set(objTmp, objExpr)] @
            List.concat argPres @
            [getMethodStmt] @
            funcPtrStmts

        // Call with closure as first argument (closure-based functions expect it)
        (HL.CallIndirect(funcPtr, HL.Var methodTmp :: argExprs), allPre)

    | ECall(EFunction(_, _, _) as funcExpr, args) ->
        // IIFE: immediately invoked function expression
        // Compile the function expression, then call it
        let (closureExpr, closurePre) = compileExpr ctx funcExpr
        let closureTmp = fresh ctx "iifeClos"

        // Compile arguments
        let (argExprs, argPre) =
            args |> List.map (compileExpr ctx)
            |> List.unzip
            |> fun (exprs, pres) -> (exprs, List.concat pres)

        // Extract function pointer from closure (closureExpr is the closure pointer)
        // Bind closure to temp, then load function pointer from it
        let (funcPtr, funcPtrStmts) = emitClosureGetFunc ctx (HL.Var closureTmp)

        // Call with closure as first argument (closure-based functions expect it)
        let allStmts = closurePre @ argPre @ [HL.Set(closureTmp, closureExpr)] @ funcPtrStmts
        (HL.CallIndirect(funcPtr, HL.Var closureTmp :: argExprs), allStmts)

    | ECall(_, _) ->
        // Other complex calls not yet supported
        (HL.Const 0L, [])  // TODO

    | EProperty(EVar objName, prop) ->
        // Property access on known variable: look up slot from layout
        match Map.tryFind objName ctx.ObjectLayouts with
        | Some layout ->
            match Map.tryFind prop layout with
            | Some slotIdx ->
                // Use inlined object slot read (fast path - known shape)
                let slotConst = HL.Const (int64 slotIdx)
                let (getExpr, getStmts) = emitObjGet ctx (HL.Var objName) slotConst
                (getExpr, getStmts)
            | None ->
                failwithf "Property '%s' not found on object '%s'" prop objName
        | None ->
            // Check if this is a global from prelude (Math, Array, etc.)
            match Map.tryFind objName ctx.Globals with
            | Some globalAddr ->
                // Global object - query shape from global registry at compile time
                // and emit direct slot read for efficiency
                let objPtr = nativeint globalAddr
                let shapeId = Js.Object.JsObject.readShapeId objPtr
                match Js.Object.Shape.registry.GetShape(shapeId) with
                | Some shape ->
                    match shape.PropertyMap.TryGetValue(prop) with
                    | true, slotIdx ->
                        // Direct slot read: header(8) + slot*4
                        let slotConst = HL.Const (int64 slotIdx)
                        let (getExpr, getStmts) = emitObjGet ctx (HL.Const globalAddr) slotConst
                        (getExpr, getStmts)
                    | false, _ ->
                        // Property not found on global - return undefined
                        (HL.Const Js.Value.Tagged.jsUndefined, [])
                | None ->
                    // Shape not found - shouldn't happen
                    failwithf "Global '%s' has unknown shape %d" objName shapeId

            | None ->
                // Unknown layout (e.g., function parameter) - use inline cache
                // Try to find a shape that has this property
                let expectedShape =
                    ctx.Shapes.All()
                    |> List.tryPick (fun shape ->
                        match Map.tryFind prop shape.Slots with
                        | Some slotIdx -> Some (shape.Id, slotIdx)
                        | None -> None)

                let (shapeId, slotOffset) =
                    match expectedShape with
                    | Some (id, slot) -> (id, slot)
                    | None ->
                        // Create a shape for this property at slot 0
                        let newShape = ctx.Shapes.GetOrCreate(Map.ofList [(prop, 0)])
                        (newShape.Id, 0)

                // Allocate IC data and pre-initialize with expected shape
                let icAddr = ctx.ICData.Allocate(shapeId, slotOffset)

                // Hash the property name for slow path lookup
                let propHash = Intrinsics.hashPropertyName prop

                // Use ICGet for inline cache property access
                (HL.ICGet(HL.Var objName, propHash, int64 icAddr), [])

    | EProperty(obj, prop) ->
        // Dynamic property access on computed expression - use inline cache
        let (objExpr, objPre) = compileExpr ctx obj

        // Try to find a shape that has this property
        let expectedShape =
            ctx.Shapes.All()
            |> List.tryPick (fun shape ->
                match Map.tryFind prop shape.Slots with
                | Some slotIdx -> Some (shape.Id, slotIdx)
                | None -> None)

        let (shapeId, slotOffset) =
            match expectedShape with
            | Some (id, slot) -> (id, slot)
            | None ->
                // Create a shape for this property at slot 0
                let newShape = ctx.Shapes.GetOrCreate(Map.ofList [(prop, 0)])
                (newShape.Id, 0)

        // Allocate IC data and pre-initialize
        let icAddr = ctx.ICData.Allocate(shapeId, slotOffset)

        // Hash the property name for slow path lookup
        let propHash = Intrinsics.hashPropertyName prop

        // Store obj in temp var, then use ICGet
        let objTmp = fresh ctx "obj"
        (HL.ICGet(HL.Var objTmp, propHash, int64 icAddr), objPre @ [HL.Set(objTmp, objExpr)])

    | EAssign(EVar name, value) ->
        // Check for const reassignment
        if Set.contains name ctx.ConstVars then
            failwithf "Cannot assign to const variable '%s'" name

        let (v, pre) = compileExpr ctx value
        // Assignment is an expression that returns the value
        (v, pre @ [HL.Set(name, v)])

    | EAssign(EProperty(EVar objName, prop), value) ->
        // Property assignment on known variable
        match Map.tryFind objName ctx.ObjectLayouts with
        | Some layout ->
            match Map.tryFind prop layout with
            | Some slotIdx ->
                let (valExpr, valPre) = compileExpr ctx value
                let slotConst = HL.Const (int64 slotIdx)
                // Use inlined object slot write
                let (setExpr, setStmts) = emitObjSet ctx (HL.Var objName) slotConst valExpr
                (setExpr, valPre @ setStmts)
            | None ->
                failwithf "Property '%s' not found on object '%s'" prop objName
        | None ->
            failwithf "Object '%s' has no known layout" objName

    | EAssign(_, _) ->
        (HL.Const 0L, [])  // TODO: other assignments

    | ECompoundAssign(op, EVar name, value) ->
        // x op= value  →  x = x op value
        if Set.contains name ctx.ConstVars then
            failwithf "Cannot assign to const variable '%s'" name
        let (v, vPre) = compileExpr ctx value
        let binOp =
            match op with
            | AddAssign -> BinOp.Add
            | SubAssign -> BinOp.Sub
            | MulAssign -> BinOp.Mul
            | DivAssign -> BinOp.Div
            | ModAssign -> BinOp.Mod
            | BitAndAssign -> BinOp.BitAnd
            | BitOrAssign -> BinOp.BitOr
            | BitXorAssign -> BinOp.BitXor
            | ShlAssign -> BinOp.Shl
            | ShrAssign -> BinOp.Shr
        // Compile as x = x op value
        let (result, resultPre) = compileExpr ctx (EBinary(binOp, EVar name, value))
        (result, vPre @ resultPre @ [HL.Set(name, result)])

    | ECompoundAssign(op, EProperty(EVar objName, prop), value) ->
        // obj.prop op= value with known layout
        match Map.tryFind objName ctx.ObjectLayouts with
        | Some layout ->
            match Map.tryFind prop layout with
            | Some slotIdx ->
                let (valExpr, valPre) = compileExpr ctx value
                let oldVal = fresh ctx "oldval"
                let newVal = fresh ctx "newval"
                let slotConst = HL.Const (int64 slotIdx)
                let (getExpr, getStmts) = emitObjGet ctx (HL.Var objName) slotConst

                // Convert compound op to binary op
                let binOp =
                    match op with
                    | AddAssign -> BinOp.Add
                    | SubAssign -> BinOp.Sub
                    | MulAssign -> BinOp.Mul
                    | DivAssign -> BinOp.Div
                    | ModAssign -> BinOp.Mod
                    | BitAndAssign -> BinOp.BitAnd
                    | BitOrAssign -> BinOp.BitOr
                    | BitXorAssign -> BinOp.BitXor
                    | ShlAssign -> BinOp.Shl
                    | ShrAssign -> BinOp.Shr

                // Compute new value: oldVal op value
                let (opResult, opPre) = compileExpr ctx (EBinary(binOp, EVar oldVal, value))
                let (_, setStmts) = emitObjSet ctx (HL.Var objName) slotConst (HL.Var newVal)

                // Bind oldVal so the binary op can reference it
                (HL.Var newVal, valPre @ getStmts @
                    [HL.Set(oldVal, getExpr)] @ opPre @
                    [HL.Set(newVal, opResult)] @ setStmts)
            | None -> (HL.Const 0L, [])
        | None -> (HL.Const 0L, [])

    | ECompoundAssign(op, EIndex(arr, idx), value) ->
        // arr[i] op= value
        let (arrExpr, arrPre) = compileExpr ctx arr
        let (idxExpr, idxPre) = compileExpr ctx idx
        let (valExpr, valPre) = compileExpr ctx value
        let arrTmp = fresh ctx "arr"
        let idxTmp = fresh ctx "idx"
        let oldVal = fresh ctx "oldval"
        let newVal = fresh ctx "newval"
        let slotIdx = HL.Op(IAdd W64, [HL.Op(IShr W64, [HL.Var idxTmp; HL.Const 3L]); HL.Const 1L])

        let (getExpr, getStmts) = emitObjGet ctx (HL.Var arrTmp) slotIdx

        // Convert compound op to binary op
        let binOp =
            match op with
            | AddAssign -> BinOp.Add
            | SubAssign -> BinOp.Sub
            | MulAssign -> BinOp.Mul
            | DivAssign -> BinOp.Div
            | ModAssign -> BinOp.Mod
            | BitAndAssign -> BinOp.BitAnd
            | BitOrAssign -> BinOp.BitOr
            | BitXorAssign -> BinOp.BitXor
            | ShlAssign -> BinOp.Shl
            | ShrAssign -> BinOp.Shr

        // Compute new value: oldVal op value
        let (opResult, opPre) = compileExpr ctx (EBinary(binOp, EVar oldVal, value))
        let (_, setStmts) = emitObjSet ctx (HL.Var arrTmp) slotIdx (HL.Var newVal)

        (HL.Var newVal, arrPre @ idxPre @ valPre @
            [HL.Set(arrTmp, arrExpr); HL.Set(idxTmp, idxExpr)] @
            getStmts @ [HL.Set(oldVal, getExpr)] @ opPre @
            [HL.Set(newVal, opResult)] @ setStmts)

    | ECompoundAssign(_, _, _) ->
        // Other compound assignments not yet supported
        (HL.Const 0L, [])

    | ETernary(cond, thenE, elseE) ->
        let (c, cPre) = compileExpr ctx cond
        let (t, tPre) = compileExpr ctx thenE
        let (e, ePre) = compileExpr ctx elseE
        let tmp = fresh ctx "tern"
        // Use unwrapBoolean to get raw 0/1 comparison if c is a wrapped boolean
        let stmt = HL.If(unwrapBoolean c,
            HL.seqList(tPre @ [HL.Set(tmp, t)]),
            HL.seqList(ePre @ [HL.Set(tmp, e)]))
        (HL.Var tmp, cPre @ [stmt])

    | EObject props ->
        // Object literal: {x: 1, y: 2}
        // Build compile-time layout: prop name -> slot index
        let layout =
            props
            |> List.mapi (fun i (name, _) -> (name, i))
            |> Map.ofList

        // Get or create shape for this layout
        let shape = ctx.Shapes.GetOrCreate(layout)

        let objTmp = fresh ctx "obj"
        let numSlots = int64 props.Length

        // Allocate object using bump pointer allocation with shape ID
        let (allocExpr, allocPre) = emitObjAlloc ctx numSlots shape.Id
        let objAlloc = allocPre @ [HL.Set(objTmp, allocExpr)]

        // Set each property using inlined IR
        let propStmts =
            props |> List.mapi (fun slotIdx (_, valueExpr) ->
                let (valE, valPre) = compileExpr ctx valueExpr
                let slotConst = HL.Const (int64 slotIdx)
                let (_, setStmts) = emitObjSet ctx (HL.Var objTmp) slotConst valE
                valPre @ setStmts)
            |> List.concat

        (HL.Var objTmp, objAlloc @ propStmts)

    | EArray elems ->
        // Array literal: [1, 2, 3]
        // Similar to object but with integer indices
        // Arrays use shape ID 0 (special case for indexed access)
        let arrTmp = fresh ctx "arr"
        let numElems = int64 elems.Length

        // Allocate array using bump pointer allocation with shape ID 0
        let (allocExpr, allocPre) = emitObjAlloc ctx numElems 0L
        let arrAlloc = allocPre @ [HL.Set(arrTmp, allocExpr)]

        let elemStmts =
            elems |> List.mapi (fun i elem ->
                let (elemE, elemPre) = compileExpr ctx elem
                let idxConst = HL.Const (int64 i)
                let (_, setStmts) = emitObjSet ctx (HL.Var arrTmp) idxConst elemE
                elemPre @ setStmts)
            |> List.concat

        (HL.Var arrTmp, arrAlloc @ elemStmts)

    | EIndex(arr, idx) ->
        // Array access: arr[idx]
        // Index is a Smi with 3-bit tag, convert to slot index: idx >> 3
        let (arrExpr, arrPre) = compileExpr ctx arr
        let (idxExpr, idxPre) = compileExpr ctx idx
        let slotIdxTmp = fresh ctx "slotIdx"
        let slotIdxStmt = HL.Set(slotIdxTmp, HL.Op(IShr W64, [idxExpr; HL.Const 3L]))
        let (getExpr, getStmts) = emitObjGet ctx arrExpr (HL.Var slotIdxTmp)
        (getExpr, arrPre @ idxPre @ [slotIdxStmt] @ getStmts)

    | EThis ->
        // Read 'this' from stack frame
        (HL.This, [])

    | ENew(ctor, args) ->
        // new Ctor(args):
        // 1. Evaluate constructor
        // 2. Allocate new object
        // 3. Set __proto__ to Ctor.prototype
        // 4. Call Ctor with this=newObj
        // 5. Return newObj (simplified - ignoring constructor return)

        // Compile constructor expression
        let (ctorExpr, ctorPre) = compileExpr ctx ctor
        let ctorTmp = fresh ctx "ctor"

        // Compile arguments
        let (argExprs, argPres) = args |> List.map (compileExpr ctx) |> List.unzip

        // Allocate new object with empty shape (shape 0 = no properties yet)
        // Will have at least slot 0 for __proto__
        let (newObjExpr, allocStmts) = emitObjAlloc ctx 8L 0L  // 8 slots, shape 0
        let newObjTmp = fresh ctx "newobj"

        // Get Ctor.prototype using IC
        let protoShape =
            ctx.Shapes.All()
            |> List.tryPick (fun shape ->
                match Map.tryFind "prototype" shape.Slots with
                | Some slotIdx -> Some (shape.Id, slotIdx)
                | None -> None)

        let (protoShapeId, protoSlotOffset) =
            match protoShape with
            | Some (id, slot) -> (id, slot)
            | None ->
                let newShape = ctx.Shapes.GetOrCreate(Map.ofList [("prototype", 0)])
                (newShape.Id, 0)

        let protoIcAddr = ctx.ICData.Allocate(protoShapeId, protoSlotOffset)
        let protoPropHash = Intrinsics.hashPropertyName "prototype"

        let protoTmp = fresh ctx "proto"
        let getProtoStmt = HL.Set(protoTmp, HL.ICGet(HL.Var ctorTmp, protoPropHash, int64 protoIcAddr))

        // Set newObj.__proto__ (slot 0) to prototype
        let (_, setProtoStmts) = emitObjSet ctx (HL.Var newObjTmp) (HL.Const 0L) (HL.Var protoTmp)

        // Extract function pointer from constructor (assuming it's a closure)
        let (funcPtr, funcPtrStmts) = emitClosureGetFunc ctx (HL.Var ctorTmp)

        // Call constructor with this=newObj
        // The constructor's return value is ignored for simplicity
        let callResultTmp = fresh ctx "ctorret"

        let allPre =
            ctorPre @
            [HL.Set(ctorTmp, ctorExpr)] @
            List.concat argPres @
            allocStmts @
            [HL.Set(newObjTmp, newObjExpr)] @
            [getProtoStmt] @
            setProtoStmts @
            funcPtrStmts

        // JsCallIndirect returns the result, but we return newObj
        // We need to sequence: call constructor, then return newObj
        // Use a sequence trick: assign call result to temp, then result is newObj
        let callExpr = HL.JsCallIndirect(funcPtr, HL.Var newObjTmp, argExprs)

        // Return the new object (the call result is in callResultTmp but we ignore it)
        // We need to express this as: let _ = call(...); newObj
        // In our IR, expressions don't have sequencing, so we'll use the pre statements
        // and have the expression just be the newObj
        // But JsCallIndirect is an expression... we need to execute it somehow

        // Actually, the result of the whole ENew should be newObj, but we need to
        // execute the constructor call for its side effects.
        // Let's add the call to the pre-statements via Assign
        (HL.Var newObjTmp, allPre @ [HL.Set(callResultTmp, callExpr)])

    | EFunction(maybeName, parameters, body) ->
        // Function expression: creates a closure object at runtime
        // Always creates a closure since function expressions are first-class values

        // Generate a unique name for the function
        let funcName =
            match maybeName with
            | Some n -> n + "_" + string ctx.FreshCounter
            | None -> fresh ctx "anon"

        // Calculate captured variables (free vars minus params and function name)
        // Use freeVarsStmts to properly track local variable declarations
        let bodyFreeVars = freeVarsStmts body
        let paramSet = Set.ofList parameters
        let captured =
            bodyFreeVars
            |> Set.remove funcName  // Named function expressions can reference themselves
            |> fun s -> Set.difference s paramSet
            |> fun s -> Set.difference s ctx.KnownFunctions
            |> Set.toList
            |> List.sort  // Deterministic order

        // Function takes closure as first parameter (for accessing captures)
        let closureParam = "__closure"
        let liftedParams = closureParam :: parameters

        // Store closure layout for accessing captures
        let closureLayout =
            captured |> List.mapi (fun i v -> (v, i)) |> Map.ofList
        ctx.ClosureLayouts <- Map.add funcName closureLayout ctx.ClosureLayouts

        // Compile function body - captures are loaded from closure
        let funcCtx = { ctx with
                          Params = Set.ofList liftedParams
                          Locals = Set.empty
                          KnownFunctions = Set.add funcName ctx.KnownFunctions }

        // Generate capture loading preamble
        let captureLoads =
            captured |> List.mapi (fun i capturedVar ->
                let (loadExpr, loadStmts) = emitClosureGetCapture funcCtx (HL.Var closureParam) i
                loadStmts @ [HL.Set(capturedVar, loadExpr)]
            ) |> List.concat

        let bodyStmts = body |> List.map (compileStmt funcCtx)
        let funcBody = HL.seqList (captureLoads @ bodyStmts)

        let funDef: HL.FunDef = {
            Name = funcName
            Params = liftedParams
            ResultCount = 1  // JS functions return single value
            Body = funcBody
        }
        ctx.Functions <- funDef :: ctx.Functions

        // At runtime, allocate closure and store function pointer + captures
        let closureTmp = fresh ctx "fnClos"
        let (closureAlloc, allocStmts) = emitClosureAlloc ctx (List.length captured)
        let funcPtrStmts = emitClosureSetFunc ctx (HL.Var closureTmp) (HL.FuncAddr funcName)
        let captureStmts =
            captured |> List.mapi (fun i capturedVar ->
                emitClosureSetCapture ctx (HL.Var closureTmp) i (HL.Var capturedVar)
            ) |> List.concat

        // Return closure pointer as the expression value
        let allStmts = allocStmts @ [HL.Set(closureTmp, closureAlloc)] @ funcPtrStmts @ captureStmts
        (HL.Var closureTmp, allStmts)

    | EAwait(promise) ->
        // Await expression: generate HL.Await which goes through CPS conversion
        // CPS will expand it to proper control flow using promise intrinsics:
        // - If resolved: get value and continue
        // - If pending: save continuation, return async function's promise
        //
        // await can only be used inside async functions
        let (promiseExpr, promisePre) = compileExpr ctx promise

        match ctx.AsyncPromiseVar with
        | Some asyncPromise ->
            // Inside async function: generate proper HL.Await
            // The CPS conversion will handle suspension/resumption
            let resultTmp = fresh ctx "awaited"
            (HL.Var resultTmp, promisePre @ [
                HL.Set(resultTmp, HL.Await(promiseExpr, asyncPromise))
            ])
        | None ->
            // Outside async function: await on SMI returns directly,
            // await on resolved promise returns value (synchronous fallback)
            let valueTmp = fresh ctx "awaitValue"
            let resultTmp = fresh ctx "awaited"

            // Check if value is SMI (LSB=0)
            let isSmi = HL.Op(ICmp(W64, Eq), [
                HL.Op(IAnd(W64), [HL.Var valueTmp; HL.Lit(HL.LInt 1L)])
                HL.Lit(HL.LInt 0L)
            ])

            // For non-SMI, try to get resolved value synchronously
            let promiseValue =
                match ctx.Intrinsics with
                | Some registry ->
                    let stateTmp = fresh ctx "promiseState"
                    let valueTmpResult = fresh ctx "promiseVal"
                    let stateIntr = tryFind registry "__promise_get_state"
                    let valueIntr = tryFind registry "__promise_get_value"
                    match stateIntr, valueIntr with
                    | Some getStateIntr, Some getValueIntr ->
                        let (stateExpr, statePre) = inlineIntrinsic ctx getStateIntr [HL.Var valueTmp]
                        let (valueExpr, valuePre) = inlineIntrinsic ctx getValueIntr [HL.Var valueTmp]
                        HL.seqList (
                            statePre @
                            [HL.Set(stateTmp, stateExpr)] @
                            valuePre @
                            [HL.Set(valueTmpResult,
                                HL.If(
                                    HL.Op(ICmp(W64, Eq), [HL.Var stateTmp; HL.Lit(HL.LInt 0L)]),
                                    valueExpr,
                                    HL.Lit(HL.LInt 0L)  // Pending/rejected: return 0 (sync fallback)
                                ));
                             HL.Var valueTmpResult]
                        )
                    | _ -> HL.Lit(HL.LInt 0L)
                | None -> HL.Lit(HL.LInt 0L)

            (HL.Var resultTmp, promisePre @ [
                HL.Set(valueTmp, promiseExpr)
                HL.Set(resultTmp,
                    HL.If(isSmi,
                        HL.Var valueTmp,
                        promiseValue))
            ])

    | EAsyncFunction(maybeName, parameters, body) ->
        // Async function expression: similar to regular function but returns a promise
        // The function body is wrapped in promise creation and await handling

        // Generate a unique name for the async function
        let funcName =
            match maybeName with
            | Some n -> "async_" + n + "_" + string ctx.FreshCounter
            | None -> fresh ctx "async_anon"

        // Calculate captured variables
        // Use freeVarsStmts to properly track local variable declarations
        let bodyFreeVars = freeVarsStmts body
        let paramSet = Set.ofList parameters
        let captured =
            bodyFreeVars
            |> Set.remove funcName
            |> fun s -> Set.difference s paramSet
            |> fun s -> Set.difference s ctx.KnownFunctions
            |> Set.toList
            |> List.sort

        // Function takes closure as first parameter
        let closureParam = "__closure"
        let liftedParams = closureParam :: parameters

        // Store closure layout
        let closureLayout =
            captured |> List.mapi (fun i v -> (v, i)) |> Map.ofList
        ctx.ClosureLayouts <- Map.add funcName closureLayout ctx.ClosureLayouts

        // Generate promise variable name BEFORE creating funcCtx so it's available
        let promiseTmp = fresh ctx "asyncPromise"

        // Compile function body with async context (includes AsyncPromiseVar)
        let funcCtx = { ctx with
                          Params = Set.ofList liftedParams
                          Locals = Set.empty
                          KnownFunctions = Set.add funcName ctx.KnownFunctions
                          AsyncPromiseVar = Some promiseTmp }

        // Generate capture loading preamble
        let captureLoads =
            captured |> List.mapi (fun i capturedVar ->
                let (loadExpr, loadStmts) = emitClosureGetCapture funcCtx (HL.Var closureParam) i
                loadStmts @ [HL.Set(capturedVar, loadExpr)]
            ) |> List.concat

        // Inline __promise_create intrinsic
        // Note: __promise_create takes unit () as parameter, so pass a dummy value
        let (promiseCreateExpr, promiseCreatePre) =
            match funcCtx.Intrinsics with
            | Some registry ->
                match tryFind registry "__promise_create" with
                | Some createIntr ->
                    inlineIntrinsic funcCtx createIntr [HL.Const 0L]  // Unit arg
                | None ->
                    failwith "__promise_create intrinsic not found"
            | None ->
                // Fallback: emit promise allocation directly
                emitPromiseAlloc funcCtx

        // Compile body statements (which may contain await expressions)
        // The body will use SReturn which will resolve the promise and return it
        let bodyStmts = body |> List.map (compileStmt funcCtx)

        // Async function body: capture loads, create promise, run body
        // Body's return statements will resolve the promise via AsyncPromiseVar
        // Add a fallback return in case there's no explicit return
        let asyncBody = HL.seqList (
            captureLoads @
            promiseCreatePre @
            [HL.Set(promiseTmp, promiseCreateExpr)] @
            bodyStmts @
            // Fallback: if body falls through without return, return unresolved promise
            [HL.Return [HL.Var promiseTmp]]
        )

        let funDef: HL.FunDef = {
            Name = funcName
            Params = liftedParams
            ResultCount = 1
            Body = asyncBody
        }
        ctx.Functions <- funDef :: ctx.Functions

        // At runtime, allocate closure and store function pointer + captures
        let closureTmp = fresh ctx "asyncClos"
        let (closureAlloc, allocStmts) = emitClosureAlloc ctx (List.length captured)
        let funcPtrStmts = emitClosureSetFunc ctx (HL.Var closureTmp) (HL.FuncAddr funcName)
        let captureStmts =
            captured |> List.mapi (fun i capturedVar ->
                emitClosureSetCapture ctx (HL.Var closureTmp) i (HL.Var capturedVar)
            ) |> List.concat

        let allStmts = allocStmts @ [HL.Set(closureTmp, closureAlloc)] @ funcPtrStmts @ captureStmts
        (HL.Var closureTmp, allStmts)

/// Compile JS statement to HL.Expr
/// Also collects function definitions into ctx.Functions
and compileStmt (ctx: CompileCtx) (stmt: Stmt) : HL.Expr =
    match stmt with
    | SVar(name, init) | SLet(name, init) ->
        // var and let both compile to local variable assignment
        // Block scoping for let is handled at a higher level
        match init with
        | Some (EObject props) ->
            // Object literal: track the layout for property access
            let layout =
                props
                |> List.mapi (fun i (propName, _) -> (propName, i))
                |> Map.ofList
            ctx.ObjectLayouts <- Map.add name layout ctx.ObjectLayouts

            let (e, pre) = compileExpr ctx (EObject props)
            HL.seqList(pre @ [HL.Set(name, e)])

        | Some (EArray elems) ->
            // Array literal: treated as object with numeric slot indices
            // Layout not needed for index access (computed at runtime)
            let (e, pre) = compileExpr ctx (EArray elems)
            HL.seqList(pre @ [HL.Set(name, e)])

        | Some (EFunction _ | EAsyncFunction _ as expr) ->
            // Function expression: track that this variable holds a closure
            ctx.ClosureVars <- Set.add name ctx.ClosureVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])
        | Some expr ->
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])
        | None ->
            HL.Set(name, HL.Const 0L)  // undefined

    | SConst(name, init) ->
        // const must have initializer (enforced by parser)
        // Track as const for reassignment check
        ctx.ConstVars <- Set.add name ctx.ConstVars
        match init with
        | EObject props ->
            let layout =
                props
                |> List.mapi (fun i (propName, _) -> (propName, i))
                |> Map.ofList
            ctx.ObjectLayouts <- Map.add name layout ctx.ObjectLayouts

            let (e, pre) = compileExpr ctx (EObject props)
            HL.seqList(pre @ [HL.Set(name, e)])

        | EArray elems ->
            let (e, pre) = compileExpr ctx (EArray elems)
            HL.seqList(pre @ [HL.Set(name, e)])

        | EFunction _ | EAsyncFunction _ as expr ->
            // Function expression: track that this variable holds a closure
            ctx.ClosureVars <- Set.add name ctx.ClosureVars
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

        | expr ->
            let (e, pre) = compileExpr ctx expr
            HL.seqList(pre @ [HL.Set(name, e)])

    | SExpr expr ->
        let (e, pre) = compileExpr ctx expr
        // Expression statement - execute for side effects, discard result
        // IMPORTANT: We must execute `e` too, because it may contain side effects
        // (e.g., intrinsics with Store operations nested inside Let chains)
        // Bind result to _ to execute and discard
        HL.seqList(pre @ [HL.Let(["_"], e, HL.Lit(HL.LInt 0L))])

    | SBlock stmts ->
        HL.seqList(List.map (compileStmt ctx) stmts)

    | SIf(cond, thenBr, elseBr) ->
        let (c, cPre) = compileExpr ctx cond
        let thenStmt = compileStmt ctx thenBr
        let elseStmt = match elseBr with Some s -> compileStmt ctx s | None -> HL.seqList []
        // Use unwrapBoolean to get raw 0/1 comparison if c is a wrapped boolean
        HL.seqList(cPre @ [HL.If(unwrapBoolean c, thenStmt, elseStmt)])

    | SWhile(cond, body) ->
        let (c, cPre) = compileExpr ctx cond
        let bodyStmt = compileStmt ctx body
        // For while, condition prefix needs to be inside loop
        // Use unwrapBoolean to get raw 0/1 comparison if c is a wrapped boolean
        HL.While(unwrapBoolean c, HL.seqList [bodyStmt; HL.seqList cPre])

    | SDoWhile(body, cond) ->
        // do { body } while (cond)  →  body; while(cond) { body }
        let (c, cPre) = compileExpr ctx cond
        let bodyStmt = compileStmt ctx body
        // Execute body once, then loop
        // Use unwrapBoolean to get raw 0/1 comparison if c is a wrapped boolean
        let unwrappedC = unwrapBoolean c
        HL.seqList [bodyStmt; HL.seqList cPre; HL.While(unwrappedC, HL.seqList [bodyStmt; HL.seqList cPre])]

    | SFor(init, cond, incr, body) ->
        // Desugar: init; while(cond) { body; incr }
        let initStmt = match init with Some s -> compileStmt ctx s | None -> HL.seqList []
        let (c, _) = match cond with Some e -> compileExpr ctx e | None -> (HL.Const 1L, [])
        let bodyStmt = compileStmt ctx body
        let incrStmt = match incr with
                       | Some e -> let (_, pre) = compileExpr ctx e in HL.seqList pre
                       | None -> HL.seqList []
        // Use unwrapBoolean to get raw 0/1 comparison if c is a wrapped boolean
        HL.seqList [initStmt; HL.While(unwrapBoolean c, HL.seqList [bodyStmt; incrStmt])]

    | SForIn(varDecl, obj, body) ->
        // for-in: iterate over property names
        let varName = match varDecl with ForVar n | ForLet n | ForConst n -> n

        // Try to get property names from compile-time layout if available
        match obj with
        | EVar objName ->
            match Map.tryFind objName ctx.ObjectLayouts with
            | Some layout ->
                // Known layout - enumerate properties at compile time
                // Create an array of property key Smis (hashes) and iterate
                let propNames = layout |> Map.toList |> List.map fst

                // Emit: for each property name, assign to var and execute body
                // This is loop unrolling since we know properties at compile time
                let isConst = match varDecl with ForConst _ -> true | _ -> false
                let stmts =
                    propNames |> List.collect (fun propName ->
                        // varName = propName (as string index/hash for now)
                        // In full impl, would be actual string value
                        // For simplicity, use property hash as Smi
                        let propHash = Intrinsics.hashPropertyName propName
                        let bodyCtx = { ctx with ConstVars = if isConst then Set.add varName ctx.ConstVars else ctx.ConstVars }
                        let bodyStmt = compileStmt bodyCtx body
                        [HL.Set(varName, HL.Const(propHash * 2L)); bodyStmt]  // *2 for Smi
                    )
                HL.seqList stmts
            | None ->
                // Unknown layout - evaluate obj for side effects only (stub)
                let (_, objPre) = compileExpr ctx obj
                HL.seqList objPre
        | _ ->
            // Complex object expression - evaluate for side effects only (stub)
            let (_, objPre) = compileExpr ctx obj
            HL.seqList objPre

    | SForOf(varDecl, iterable, body) ->
        // for-of for arrays: for (var x of arr) body
        // Desugar to: for (var i = 0; i < arr.length; i++) { var x = arr[i]; body }
        let varName = match varDecl with ForVar n | ForLet n | ForConst n -> n
        let (arrExpr, arrPre) = compileExpr ctx iterable
        let arrTmp = fresh ctx "arr"
        let idxTmp = fresh ctx "idx"
        let lenTmp = fresh ctx "len"

        // Get array length (property access on "length")
        let lenShape =
            ctx.Shapes.All()
            |> List.tryPick (fun shape ->
                match Map.tryFind "length" shape.Slots with
                | Some slotIdx -> Some (shape.Id, slotIdx)
                | None -> None)
        let (lenShapeId, lenSlotOffset) =
            match lenShape with
            | Some (id, slot) -> (id, slot)
            | None ->
                let newShape = ctx.Shapes.GetOrCreate(Map.ofList [("length", 0)])
                (newShape.Id, 0)
        let lenIcAddr = ctx.ICData.Allocate(lenShapeId, lenSlotOffset)
        let lenPropHash = Intrinsics.hashPropertyName "length"

        // Initialize: arr = iterable, idx = 0 (Smi with 3-bit tag), len = arr.length
        let initStmts = arrPre @ [
            HL.Set(arrTmp, arrExpr)
            HL.Set(idxTmp, HL.Const Js.Value.Tagged.Tag.Smi)  // Smi 0 = (0 << 3) | 1 = 1
            HL.Set(lenTmp, HL.ICGet(HL.Var arrTmp, lenPropHash, int64 lenIcAddr))
        ]

        // Condition: idx < len (both are Smis)
        // Smi comparison: a < b when a < b (shift doesn't matter for <)
        let condExpr = HL.Op(ICmp(W64, Lt), [HL.Var idxTmp; HL.Var lenTmp])

        // Body: var x = arr[idx]; original body; idx = idx + 8 (Smi increment with 3-bit tag)
        // Array index: slot = idx >> 3 (untag Smi)
        let slotIdxTmp = fresh ctx "slotIdx"
        let (getExpr, getStmts) = emitObjGet ctx (HL.Var arrTmp) (HL.Var slotIdxTmp)

        let bodyStmt = compileStmt ctx body
        let loopBody = HL.seqList [
            // slotIdx = idx >> 3 (convert Smi to integer index with 3-bit untagging)
            HL.Set(slotIdxTmp, HL.Op(IShr W64, [HL.Var idxTmp; HL.Const 3L]))
            // Get stmts set up the value
            HL.seqList getStmts
            // x = arr[slotIdx]
            HL.Set(varName, getExpr)
            // Original body
            bodyStmt
            // idx += 8 (Smi increment by 1 = add 8 to raw value with 3-bit tag)
            HL.Set(idxTmp, HL.Op(IAdd W64, [HL.Var idxTmp; HL.Const 8L]))
        ]

        HL.seqList(initStmts @ [HL.While(condExpr, loopBody)])

    | SReturn expr ->
        match ctx.AsyncPromiseVar with
        | Some promiseVar ->
            // In async function: resolve the promise and return it
            let (valueExpr, pre) =
                match expr with
                | Some e -> compileExpr ctx e
                | None -> (HL.Const(SpecialValues.undefinedValue()), [])

            // Promise resolution: set state=0 (resolved) and value
            // Promise layout is: [state:W32 @ 0][value:W32 @ 4][continuation:W64 @ 8]
            // Note: promises have different layout than regular objects - no shape header
            let ptrTmp = fresh ctx "promisePtr"
            let valTmp = fresh ctx "resolveVal"
            let resolveStmts = [
                // Capture value first
                HL.Set(valTmp, valueExpr)
                // Untag promise pointer: ptr = promise & ~1
                // With 3-bit tagging, heap pointers have tag=000, no untagging needed
                HL.Set(ptrTmp, HL.Var promiseVar)
                // Store state=0 (resolved) at offset 0
                HL.Store(W32, HL.Var ptrTmp, HL.Const 0L)
                // Store compressed value at offset 4 (ptr + 4)
                HL.Store(W32, HL.Op(IAdd W64, [HL.Var ptrTmp; HL.Const 4L]),
                         HL.Op(IAnd W64, [HL.Var valTmp; HL.Const 0xFFFFFFFFL]))
            ]

            HL.seqList(pre @ resolveStmts @ [HL.Return [HL.Var promiseVar]])

        | None ->
            // Normal function: just return the value
            match expr with
            | Some e ->
                let (v, pre) = compileExpr ctx e
                HL.seqList(pre @ [HL.Return [v]])
            | None ->
                HL.Return [HL.Const 0L]  // undefined

    | SFunction(name, parameters, body) ->
        // Compute free variables (captured from enclosing scope)
        // Use freeVarsStmts to properly track local variable declarations
        let bodyFreeVars = freeVarsStmts body
        let paramSet = Set.ofList parameters

        // Free vars are those not bound by parameters and not the function itself
        let captured =
            bodyFreeVars
            |> Set.remove name  // Recursive calls aren't captures
            |> fun s -> Set.difference s paramSet
            |> fun s -> Set.difference s ctx.KnownFunctions  // Other functions aren't captures
            |> Set.toList
            |> List.sort  // Deterministic order

        // Check if this function escapes
        let escapes = Set.contains name ctx.EscapingFunctions

        if escapes then
            // Escaping function: create closure object at runtime (even without captures)
            // The function itself takes closure as first parameter
            let closureParam = "__closure"
            let liftedParams = closureParam :: parameters

            // Store closure layout for accessing captures
            let closureLayout =
                captured |> List.mapi (fun i v -> (v, i)) |> Map.ofList
            ctx.ClosureLayouts <- Map.add name closureLayout ctx.ClosureLayouts

            // Compile function body - captures are loaded from closure
            let funcCtx = { ctx with
                              Params = Set.ofList liftedParams
                              Locals = Set.empty
                              KnownFunctions = Set.add name ctx.KnownFunctions }

            // Generate capture loading preamble
            let captureLoads =
                captured |> List.mapi (fun i capturedVar ->
                    let (loadExpr, loadStmts) = emitClosureGetCapture funcCtx (HL.Var closureParam) i
                    loadStmts @ [HL.Set(capturedVar, loadExpr)]
                ) |> List.concat

            let bodyStmts = body |> List.map (compileStmt funcCtx)
            let funcBody = HL.seqList (captureLoads @ bodyStmts)

            let funDef: HL.FunDef = {
                Name = name
                Params = liftedParams
                ResultCount = 1
                Body = funcBody
            }
            ctx.Functions <- funDef :: ctx.Functions

            // At runtime, allocate closure and store function pointer + captures
            let closureTmp = fresh ctx "clos"
            let (closureAlloc, allocStmts) = emitClosureAlloc ctx (List.length captured)
            let funcPtrStmts = emitClosureSetFunc ctx (HL.Var closureTmp) (HL.FuncAddr name)
            let captureStmts =
                captured |> List.mapi (fun i capturedVar ->
                    emitClosureSetCapture ctx (HL.Var closureTmp) i (HL.Var capturedVar)
                ) |> List.concat

            HL.seqList (allocStmts @ [HL.Set(closureTmp, closureAlloc)] @ funcPtrStmts @ captureStmts @ [HL.Set(name, HL.Var closureTmp)])
        else
            // Non-escaping or no captures: use lambda lifting (more efficient)
            ctx.FunctionCaptures <- Map.add name captured ctx.FunctionCaptures

            // Lambda lifting: add captured vars as extra parameters
            let liftedParams = parameters @ captured

            // Compile function body with lifted parameters
            let funcCtx = { ctx with
                              Params = Set.ofList liftedParams
                              Locals = Set.empty
                              KnownFunctions = Set.add name ctx.KnownFunctions }

            let bodyStmts = body |> List.map (compileStmt funcCtx)
            let funcBody = HL.seqList bodyStmts

            // Add to function list with lifted parameters
            let funDef: HL.FunDef = {
                Name = name
                Params = liftedParams
                ResultCount = 1
                Body = funcBody
            }
            ctx.Functions <- funDef :: ctx.Functions

            // Function declaration is a no-op at runtime (hoisted)
            HL.seqList []

    | SAsyncFunction(name, parameters, body) ->
        // Async function declaration: similar to regular function but returns a promise
        // Use freeVarsStmts to properly track local variable declarations
        let bodyFreeVars = freeVarsStmts body
        let paramSet = Set.ofList parameters

        let captured =
            bodyFreeVars
            |> Set.remove name
            |> fun s -> Set.difference s paramSet
            |> fun s -> Set.difference s ctx.KnownFunctions
            |> Set.toList
            |> List.sort

        // Always use closure approach for async functions (they need to capture state)
        let closureParam = "__closure"
        let liftedParams = closureParam :: parameters

        let closureLayout =
            captured |> List.mapi (fun i v -> (v, i)) |> Map.ofList
        ctx.ClosureLayouts <- Map.add name closureLayout ctx.ClosureLayouts

        // Generate promise variable name BEFORE creating funcCtx
        let promiseTmp = fresh ctx "asyncPromise"

        let funcCtx = { ctx with
                          Params = Set.ofList liftedParams
                          Locals = Set.empty
                          KnownFunctions = Set.add name ctx.KnownFunctions
                          AsyncPromiseVar = Some promiseTmp }

        let captureLoads =
            captured |> List.mapi (fun i capturedVar ->
                let (loadExpr, loadStmts) = emitClosureGetCapture funcCtx (HL.Var closureParam) i
                loadStmts @ [HL.Set(capturedVar, loadExpr)]
            ) |> List.concat

        // Inline __promise_create intrinsic
        // Note: __promise_create takes unit () as parameter, so pass a dummy value
        let (promiseCreateExpr, promiseCreatePre) =
            match funcCtx.Intrinsics with
            | Some registry ->
                match tryFind registry "__promise_create" with
                | Some createIntr ->
                    inlineIntrinsic funcCtx createIntr [HL.Const 0L]  // Unit arg
                | None ->
                    failwith "__promise_create intrinsic not found"
            | None ->
                // Fallback: emit promise allocation directly
                emitPromiseAlloc funcCtx

        // Compile body statements - SReturn will handle promise resolution
        let bodyStmts = body |> List.map (compileStmt funcCtx)

        let asyncBody = HL.seqList (
            captureLoads @
            promiseCreatePre @
            [HL.Set(promiseTmp, promiseCreateExpr)] @
            bodyStmts @
            // Fallback return if body falls through
            [HL.Return [HL.Var promiseTmp]]
        )

        let funDef: HL.FunDef = {
            Name = name
            Params = liftedParams
            ResultCount = 1
            Body = asyncBody
        }
        ctx.Functions <- funDef :: ctx.Functions

        // Mark the async function name as a closure variable so calls use closure calling convention
        ctx.ClosureVars <- Set.add name ctx.ClosureVars

        // At runtime, allocate closure
        let closureTmp = fresh ctx "asyncClos"
        let (closureAlloc, allocStmts) = emitClosureAlloc ctx (List.length captured)
        let funcPtrStmts = emitClosureSetFunc ctx (HL.Var closureTmp) (HL.FuncAddr name)
        let captureStmts =
            captured |> List.mapi (fun i capturedVar ->
                emitClosureSetCapture ctx (HL.Var closureTmp) i (HL.Var capturedVar)
            ) |> List.concat

        HL.seqList (allocStmts @ [HL.Set(closureTmp, closureAlloc)] @ funcPtrStmts @ captureStmts @ [HL.Set(name, HL.Var closureTmp)])

    | SThrow expr ->
        let (e, pre) = compileExpr ctx expr
        // Use tag 0 for JS exceptions (generic exception)
        HL.seqList(pre @ [HL.Throw(0, [e])])

    | STry(tryBody, exnVar, catchBody, finallyBody) ->
        let tryStmt = HL.seqList(tryBody |> List.map (compileStmt ctx))
        let catchStmt = HL.seqList(catchBody |> List.map (compileStmt ctx))
        // Use tag 0 for generic catch, bind exception to exnVar
        let tryCatch = HL.Try(tryStmt, [(0, [exnVar], catchStmt)], None)
        match finallyBody with
        | Some finBody ->
            // For finally: execute finally in both normal and exception paths
            // Simple approach: try-catch wraps original, finally runs after
            // TODO: proper finally semantics with re-throw
            let finallyStmt = HL.seqList(finBody |> List.map (compileStmt ctx))
            HL.seqList [tryCatch; finallyStmt]
        | None -> tryCatch

    | SSwitch(expr, cases) ->
        // Compile switch as chained if-else with fall-through
        // switch(x) { case 1: a; case 2: b; default: c }
        // → if (x == 1) { a; b; c } else if (x == 2) { b; c } else { c }
        let (switchVal, switchPre) = compileExpr ctx expr
        let switchTmp = fresh ctx "switch"

        // Group cases: each case falls through to subsequent cases unless there's a break
        // For simplicity, we'll collect all statements from each case onwards
        let collectFallThrough (cases: SwitchCase list) (startIdx: int) : Stmt list =
            cases
            |> List.skip startIdx
            |> List.collect (fun c -> c.Body)

        // Find default case index
        let defaultIdx = cases |> List.tryFindIndex (fun c -> c.Test.IsNone)

        // Build if-else chain
        let rec buildChain idx =
            if idx >= List.length cases then
                // No more cases - emit default if exists
                match defaultIdx with
                | Some di ->
                    let defaultStmts = collectFallThrough cases di
                    HL.seqList(defaultStmts |> List.map (compileStmt ctx))
                | None -> HL.seqList []
            else
                let case = cases.[idx]
                match case.Test with
                | Some testExpr ->
                    // case X: ...
                    let (testVal, testPre) = compileExpr ctx testExpr
                    let cond = HL.Op(ICmp(W64, Eq), [HL.Var switchTmp; testVal])
                    let thenBranch =
                        let stmts = collectFallThrough cases idx
                        HL.seqList(stmts |> List.map (compileStmt ctx))
                    let elseBranch = buildChain (idx + 1)
                    HL.seqList(testPre @ [HL.If(cond, thenBranch, elseBranch)])
                | None ->
                    // default: - skip it here, handled at the end of chain
                    buildChain (idx + 1)

        HL.seqList(switchPre @ [HL.Set(switchTmp, switchVal)] @ [buildChain 0])

    | SBreak | SContinue | SEmpty ->
        HL.seqList []

// ============================================================================
// Program Compilation
// ============================================================================

/// Pre-register shapes from all object literals in the program
/// This ensures shapes exist before compiling functions (which are hoisted)
let rec private preRegisterShapesExpr (ctx: CompileCtx) (expr: Js.Lang.Ast.Expr) : unit =
    match expr with
    | Js.Lang.Ast.EObject props ->
        // Register shape for this object literal
        let layout = props |> List.mapi (fun i (name, _) -> (name, i)) |> Map.ofList
        ctx.Shapes.GetOrCreate(layout) |> ignore
        // Also scan property values
        props |> List.iter (fun (_, v) -> preRegisterShapesExpr ctx v)
    | Js.Lang.Ast.EArray elems ->
        elems |> List.iter (preRegisterShapesExpr ctx)
    | Js.Lang.Ast.EBinary(_, l, r) ->
        preRegisterShapesExpr ctx l
        preRegisterShapesExpr ctx r
    | Js.Lang.Ast.EUnary(_, e) -> preRegisterShapesExpr ctx e
    | Js.Lang.Ast.ECall(callee, args) ->
        preRegisterShapesExpr ctx callee
        args |> List.iter (preRegisterShapesExpr ctx)
    | Js.Lang.Ast.EProperty(e, _) -> preRegisterShapesExpr ctx e
    | Js.Lang.Ast.EAssign(l, r) ->
        preRegisterShapesExpr ctx l
        preRegisterShapesExpr ctx r
    | Js.Lang.Ast.ECompoundAssign(_, l, r) ->
        preRegisterShapesExpr ctx l
        preRegisterShapesExpr ctx r
    | Js.Lang.Ast.ETernary(c, t, e) ->
        preRegisterShapesExpr ctx c
        preRegisterShapesExpr ctx t
        preRegisterShapesExpr ctx e
    | Js.Lang.Ast.EIndex(a, i) ->
        preRegisterShapesExpr ctx a
        preRegisterShapesExpr ctx i
    | Js.Lang.Ast.ENew(c, args) ->
        preRegisterShapesExpr ctx c
        args |> List.iter (preRegisterShapesExpr ctx)
    | Js.Lang.Ast.EFunction(_, _, body) ->
        body |> List.iter (preRegisterShapesStmt ctx)
    | _ -> ()

and private preRegisterShapesStmt (ctx: CompileCtx) (stmt: Js.Lang.Ast.Stmt) : unit =
    match stmt with
    | Js.Lang.Ast.SVar(_, Some e) | Js.Lang.Ast.SLet(_, Some e) -> preRegisterShapesExpr ctx e
    | Js.Lang.Ast.SVar(_, None) | Js.Lang.Ast.SLet(_, None) -> ()
    | Js.Lang.Ast.SConst(_, e) -> preRegisterShapesExpr ctx e
    | Js.Lang.Ast.SExpr e -> preRegisterShapesExpr ctx e
    | Js.Lang.Ast.SBlock stmts -> stmts |> List.iter (preRegisterShapesStmt ctx)
    | Js.Lang.Ast.SIf(c, t, e) ->
        preRegisterShapesExpr ctx c
        preRegisterShapesStmt ctx t
        e |> Option.iter (preRegisterShapesStmt ctx)
    | Js.Lang.Ast.SWhile(c, b) ->
        preRegisterShapesExpr ctx c
        preRegisterShapesStmt ctx b
    | Js.Lang.Ast.SDoWhile(b, c) ->
        preRegisterShapesExpr ctx c
        preRegisterShapesStmt ctx b
    | Js.Lang.Ast.SFor(init, cond, incr, body) ->
        init |> Option.iter (preRegisterShapesStmt ctx)
        cond |> Option.iter (preRegisterShapesExpr ctx)
        incr |> Option.iter (preRegisterShapesExpr ctx)
        preRegisterShapesStmt ctx body
    | Js.Lang.Ast.SReturn(Some e) -> preRegisterShapesExpr ctx e
    | Js.Lang.Ast.SReturn None -> ()
    | Js.Lang.Ast.SFunction(_, _, body) -> body |> List.iter (preRegisterShapesStmt ctx)
    | Js.Lang.Ast.SAsyncFunction(_, _, body) -> body |> List.iter (preRegisterShapesStmt ctx)
    | Js.Lang.Ast.SThrow e -> preRegisterShapesExpr ctx e
    | Js.Lang.Ast.STry(tryBody, _, catchBody, finallyBody) ->
        tryBody |> List.iter (preRegisterShapesStmt ctx)
        catchBody |> List.iter (preRegisterShapesStmt ctx)
        finallyBody |> Option.iter (List.iter (preRegisterShapesStmt ctx))
    | Js.Lang.Ast.SSwitch(expr, cases) ->
        preRegisterShapesExpr ctx expr
        for case in cases do
            case.Test |> Option.iter (preRegisterShapesExpr ctx)
            case.Body |> List.iter (preRegisterShapesStmt ctx)
    | Js.Lang.Ast.SForIn(_, obj, body) ->
        preRegisterShapesExpr ctx obj
        preRegisterShapesStmt ctx body
    | Js.Lang.Ast.SForOf(_, iterable, body) ->
        preRegisterShapesExpr ctx iterable
        preRegisterShapesStmt ctx body
    | Js.Lang.Ast.SBreak | Js.Lang.Ast.SContinue | Js.Lang.Ast.SEmpty -> ()

/// Compile JS program to IR Module (functions + main)
let compileProgramToIR (intrinsics: IntrinsicRegistry option) (program: Js.Lang.Ast.Program) : HL.Module =
    // Run escape analysis first to determine which functions need closures
    let escaping = analyzeEscaping program
    let ctx = makeCtx intrinsics escaping

    // Pre-register shapes from all object literals
    // This ensures shapes exist before compiling functions (which are hoisted)
    program |> List.iter (preRegisterShapesStmt ctx)

    // Separate function declarations from other statements
    let (funcStmts, mainStmts) =
        program |> List.partition (function SFunction _ -> true | _ -> false)

    // First pass: collect all function names
    let funcNames =
        funcStmts
        |> List.choose (function SFunction(name, _, _) -> Some name | _ -> None)
        |> Set.ofList

    // Initialize context with known function names
    let ctx = { ctx with KnownFunctions = funcNames }

    // Compile function declarations (adds to ctx.Functions with lambda lifting)
    // For escaping functions, this returns closure allocation code that must run
    let funcInitCode = funcStmts |> List.map (compileStmt ctx)

    // Compile main code - last expression becomes return value
    let compileMainStmts stmts =
        match List.rev stmts with
        | [] -> HL.seqList []
        | lastStmt :: restRev ->
            let rest = List.rev restRev
            let restCompiled = rest |> List.map (compileStmt ctx)
            // For the last statement, if it's an expression, return its value
            let lastCompiled =
                match lastStmt with
                | SExpr expr ->
                    let (e, pre) = compileExpr ctx expr
                    HL.seqList(pre @ [HL.Return [e]])
                | other -> compileStmt ctx other
            HL.seqList(restCompiled @ [lastCompiled])
    // Prepend function initialization (closure allocation) to main body
    let mainBody = HL.seqList (funcInitCode @ [compileMainStmts mainStmts])

    { Functions = List.rev ctx.Functions  // Reverse to preserve order
      Main = mainBody }

/// Compile JS program (Stmt list) to HL.Expr (legacy, for simple expressions)
let compileProgram (intrinsics: IntrinsicRegistry option) (program: Js.Lang.Ast.Program) : HL.Expr =
    let escaping = analyzeEscaping program
    let ctx = makeCtx intrinsics escaping
    // Compile with last expression as return value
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
    compileWithReturn program

/// Compile with intrinsics (for prelude)
let compilePrelude (registry: IntrinsicRegistry) (program: Js.Lang.Ast.Program) : HL.Expr =
    compileProgram (Some registry) program

/// Compile without intrinsics (for user code)
let compileUser (program: Js.Lang.Ast.Program) : HL.Expr =
    compileProgram None program

/// Compile with intrinsics to full Module
let compilePreludeToProgram (registry: IntrinsicRegistry) (program: Js.Lang.Ast.Program) : HL.Module =
    compileProgramToIR (Some registry) program

/// Compile user code to full Module
let compileUserToProgram (program: Js.Lang.Ast.Program) : HL.Module =
    compileProgramToIR None program
