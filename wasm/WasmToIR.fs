/// WASM to HighLang Translation
/// Uses compile-time partial evaluation to recover expression trees from WASM stack bytecode
module WasmEngine.ToIR

open Js.IR.Types  // Width types: W8, W32, W64
module Wasm = WasmEngine.Ast
module HL = Js.IR.HighLang
module Ident = Js.IR.Ident

// ============================================================================
// Compile-Time Partial Evaluation
// ============================================================================
// WASM is statically height-checked - it's really a postfix serialization of
// expression trees. We recover the tree structure by "executing" at compile
// time with Expr as the domain instead of values.

/// Block kind for control flow
type BlockKind =
    | BlockBlock    // Block: break exits, no continue
    | BlockLoop     // Loop: continue restarts, break exits
    | BlockIf       // If: similar to block

/// Compilation context
type Context = {
    /// Expression stack (top = head) - the key insight is we track Expr, not variables
    Stack: HL.Expr list
    /// Local variable names
    Locals: Js.IR.Ident.Ident list
    /// Global variable names
    Globals: Js.IR.Ident.Ident list
    /// Memory base pointer expression
    MemBase: HL.Expr
    /// Function table base pointer expression (for call_indirect)
    FuncTable: HL.Expr
    /// Module function types
    FuncTypes: Wasm.FuncType list
    /// Type index for each function
    FuncTypeIndices: int list
    /// Type index for each imported function
    ImportFuncTypes: int list
    /// Number of imported functions
    NumImportedFuncs: int
    /// Control flow block stack (head = depth 0)
    Blocks: BlockKind list
    /// Fresh variable counter
    FreshCounter: int ref
}

let fresh (ctx: Context) (prefix: string) =
    let n = !ctx.FreshCounter
    ctx.FreshCounter := n + 1
    sprintf "%s_%d" prefix n

let push (ctx: Context) (e: HL.Expr) =
    { ctx with Stack = e :: ctx.Stack }

let pop (ctx: Context) =
    match ctx.Stack with
    | e :: rest -> e, { ctx with Stack = rest }
    | [] -> failwith "Stack underflow"

let pop2 (ctx: Context) =
    let b, ctx1 = pop ctx
    let a, ctx2 = pop ctx1
    a, b, ctx2

let popN (n: int) (ctx: Context) =
    let rec go n ctx acc =
        if n = 0 then (List.rev acc, ctx)
        else
            let e, ctx' = pop ctx
            go (n - 1) ctx' (e :: acc)
    go n ctx []

let peek (ctx: Context) =
    match ctx.Stack with
    | e :: _ -> e
    | [] -> failwith "Stack underflow"

// ============================================================================
// Instruction Translation
// ============================================================================

/// Translate a single instruction
/// Returns: continuation function that wraps the rest of the code
/// The continuation pattern handles local.set which needs to wrap subsequent code
let rec translateInstr (ctx: Context) (instr: Wasm.Instr) : (HL.Expr -> HL.Expr) * Context =
    match instr with
    // ========== Constants ==========
    // Push constant expressions directly onto the stack
    | Wasm.I32Const n ->
        id, push ctx (HL.Const (int64 n))

    | Wasm.I64Const n ->
        id, push ctx (HL.Const n)

    | Wasm.F32Const n ->
        let bits = System.BitConverter.SingleToInt32Bits(n)
        id, push ctx (HL.Const (int64 bits))

    | Wasm.F64Const n ->
        let bits = System.BitConverter.DoubleToInt64Bits(n)
        id, push ctx (HL.Const bits)

    // ========== Local Variables ==========
    // local.get pushes a Var expression
    | Wasm.LocalGet idx ->
        let local = ctx.Locals.[idx]
        id, push ctx (HL.Var local)

    // local.set pops value and wraps rest in Set expression
    | Wasm.LocalSet idx ->
        let local = ctx.Locals.[idx]
        let value, ctx1 = pop ctx
        let wrap body = HL.Seq(HL.Set(local, value), body)
        wrap, ctx1

    // local.tee is like set but keeps value on stack
    | Wasm.LocalTee idx ->
        let local = ctx.Locals.[idx]
        let value = peek ctx  // Don't pop
        let wrap body = HL.Seq(HL.Set(local, value), body)
        wrap, ctx

    // ========== Global Variables ==========
    | Wasm.GlobalGet idx ->
        let globalVar = ctx.Globals.[idx]
        id, push ctx (HL.Var globalVar)

    | Wasm.GlobalSet idx ->
        let globalVar = ctx.Globals.[idx]
        let value, ctx1 = pop ctx
        let wrap body = HL.Seq(HL.Set(globalVar, value), body)
        wrap, ctx1

    // ========== i32 Arithmetic ==========
    // These are pure operations - just build nested expressions
    | Wasm.I32Add ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IAdd W32, [a; b]))

    | Wasm.I32Sub ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ISub W32, [a; b]))

    | Wasm.I32Mul ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IMul W32, [a; b]))

    | Wasm.I32DivS ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IDiv W32, [a; b]))

    | Wasm.I32DivU ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IDivU W32, [a; b]))

    | Wasm.I32RemS ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IRem W32, [a; b]))

    | Wasm.I32RemU ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IRemU W32, [a; b]))

    | Wasm.I32And ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IAnd W32, [a; b]))

    | Wasm.I32Or ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IOr W32, [a; b]))

    | Wasm.I32Xor ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IXor W32, [a; b]))

    | Wasm.I32Shl ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IShl W32, [a; b]))

    | Wasm.I32ShrS ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IShr W32, [a; b]))

    | Wasm.I32ShrU ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IShrU W32, [a; b]))

    // ========== i32 Comparison ==========
    | Wasm.I32Eqz ->
        let a, ctx1 = pop ctx
        id, push ctx1 (HL.Op(ICmp(W32, Eq), [a; HL.Const 0L]))

    | Wasm.I32Eq ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmp(W32, Eq), [a; b]))

    | Wasm.I32Ne ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmp(W32, Ne), [a; b]))

    | Wasm.I32LtS ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmp(W32, Lt), [a; b]))

    | Wasm.I32LtU ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmpU(W32, Lt), [a; b]))

    | Wasm.I32GtS ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmp(W32, Gt), [a; b]))

    | Wasm.I32GtU ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmpU(W32, Gt), [a; b]))

    | Wasm.I32LeS ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmp(W32, Le), [a; b]))

    | Wasm.I32LeU ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmpU(W32, Le), [a; b]))

    | Wasm.I32GeS ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmp(W32, Ge), [a; b]))

    | Wasm.I32GeU ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmpU(W32, Ge), [a; b]))

    // ========== i64 Arithmetic ==========
    | Wasm.I64Add ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IAdd W64, [a; b]))

    | Wasm.I64Sub ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ISub W64, [a; b]))

    | Wasm.I64Mul ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IMul W64, [a; b]))

    | Wasm.I64DivS ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IDiv W64, [a; b]))

    | Wasm.I64DivU ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IDivU W64, [a; b]))

    | Wasm.I64RemS ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IRem W64, [a; b]))

    | Wasm.I64RemU ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IRemU W64, [a; b]))

    | Wasm.I64And ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IAnd W64, [a; b]))

    | Wasm.I64Or ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IOr W64, [a; b]))

    | Wasm.I64Xor ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IXor W64, [a; b]))

    | Wasm.I64Shl ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IShl W64, [a; b]))

    | Wasm.I64ShrS ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IShr W64, [a; b]))

    | Wasm.I64ShrU ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(IShrU W64, [a; b]))

    // ========== i64 Comparison ==========
    | Wasm.I64Eqz ->
        let a, ctx1 = pop ctx
        id, push ctx1 (HL.Op(ICmp(W64, Eq), [a; HL.Const 0L]))

    | Wasm.I64Eq ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmp(W64, Eq), [a; b]))

    | Wasm.I64Ne ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmp(W64, Ne), [a; b]))

    | Wasm.I64LtS ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmp(W64, Lt), [a; b]))

    | Wasm.I64LtU ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmpU(W64, Lt), [a; b]))

    | Wasm.I64GtS ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmp(W64, Gt), [a; b]))

    | Wasm.I64GtU ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmpU(W64, Gt), [a; b]))

    | Wasm.I64LeS ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmp(W64, Le), [a; b]))

    | Wasm.I64LeU ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmpU(W64, Le), [a; b]))

    | Wasm.I64GeS ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmp(W64, Ge), [a; b]))

    | Wasm.I64GeU ->
        let a, b, ctx1 = pop2 ctx
        id, push ctx1 (HL.Op(ICmpU(W64, Ge), [a; b]))

    // ========== Memory Operations ==========
    | Wasm.I32Load memArg ->
        let addr, ctx1 = pop ctx
        let effectiveAddr =
            if memArg.Offset = 0 then
                HL.PtrAdd(ctx.MemBase, addr)
            else
                HL.PtrAdd(ctx.MemBase, HL.Op(IAdd W64, [addr; HL.Const (int64 memArg.Offset)]))
        id, push ctx1 (HL.Load(W32, effectiveAddr))

    | Wasm.I64Load memArg ->
        let addr, ctx1 = pop ctx
        let effectiveAddr =
            if memArg.Offset = 0 then
                HL.PtrAdd(ctx.MemBase, addr)
            else
                HL.PtrAdd(ctx.MemBase, HL.Op(IAdd W64, [addr; HL.Const (int64 memArg.Offset)]))
        id, push ctx1 (HL.Load(W64, effectiveAddr))

    | Wasm.I32Load8S memArg | Wasm.I32Load8U memArg ->
        let addr, ctx1 = pop ctx
        let effectiveAddr =
            if memArg.Offset = 0 then
                HL.PtrAdd(ctx.MemBase, addr)
            else
                HL.PtrAdd(ctx.MemBase, HL.Op(IAdd W64, [addr; HL.Const (int64 memArg.Offset)]))
        id, push ctx1 (HL.Load(W8, effectiveAddr))

    | Wasm.I32Load16S memArg | Wasm.I32Load16U memArg ->
        let addr, ctx1 = pop ctx
        let effectiveAddr =
            if memArg.Offset = 0 then
                HL.PtrAdd(ctx.MemBase, addr)
            else
                HL.PtrAdd(ctx.MemBase, HL.Op(IAdd W64, [addr; HL.Const (int64 memArg.Offset)]))
        // Load 16 bits (as 32-bit load for now - TODO: proper 16-bit)
        id, push ctx1 (HL.Load(W32, effectiveAddr))

    | Wasm.I32Store memArg ->
        let value, ctx1 = pop ctx
        let addr, ctx2 = pop ctx1
        let effectiveAddr =
            if memArg.Offset = 0 then
                HL.PtrAdd(ctx.MemBase, addr)
            else
                HL.PtrAdd(ctx.MemBase, HL.Op(IAdd W64, [addr; HL.Const (int64 memArg.Offset)]))
        // Store is effectful - need to sequence it
        let wrap body = HL.Seq(HL.Store(W32, effectiveAddr, value), body)
        wrap, ctx2

    | Wasm.I64Store memArg ->
        let value, ctx1 = pop ctx
        let addr, ctx2 = pop ctx1
        let effectiveAddr =
            if memArg.Offset = 0 then
                HL.PtrAdd(ctx.MemBase, addr)
            else
                HL.PtrAdd(ctx.MemBase, HL.Op(IAdd W64, [addr; HL.Const (int64 memArg.Offset)]))
        let wrap body = HL.Seq(HL.Store(W64, effectiveAddr, value), body)
        wrap, ctx2

    | Wasm.I32Store8 memArg ->
        let value, ctx1 = pop ctx
        let addr, ctx2 = pop ctx1
        let effectiveAddr =
            if memArg.Offset = 0 then
                HL.PtrAdd(ctx.MemBase, addr)
            else
                HL.PtrAdd(ctx.MemBase, HL.Op(IAdd W64, [addr; HL.Const (int64 memArg.Offset)]))
        let wrap body = HL.Seq(HL.Store(W8, effectiveAddr, value), body)
        wrap, ctx2

    // ========== Parametric ==========
    | Wasm.Drop ->
        let _, ctx1 = pop ctx
        id, ctx1

    | Wasm.Select ->
        let cond, ctx1 = pop ctx
        let falseVal, ctx2 = pop ctx1
        let trueVal, ctx3 = pop ctx2
        // if cond != 0 then trueVal else falseVal
        id, push ctx3 (HL.If(cond, trueVal, falseVal))

    // ========== Control Flow ==========
    | Wasm.Nop ->
        id, ctx

    | Wasm.Unreachable ->
        // Trap - return 0
        id, { ctx with Stack = [HL.Return [HL.Const 0L]] }

    | Wasm.Block(bt, body) ->
        // Block creates a target for Break(0) - use HL.Block
        let ctx1 = { ctx with Blocks = BlockBlock :: ctx.Blocks }
        let bodyExpr = translateInstrsToExpr ctx1 body
        let ctx2 = { ctx with Blocks = ctx.Blocks }  // Restore block stack

        // Check if block has a result type
        match bt with
        | Wasm.BlockVal _ | Wasm.BlockTypeIdx _ ->
            // Block with result - body expression is the result
            id, push ctx2 (HL.Block bodyExpr)
        | Wasm.BlockEmpty ->
            // Block without result - wrap in Seq to discard result
            let wrap rest = HL.Seq(HL.Block bodyExpr, rest)
            wrap, ctx2

    | Wasm.Loop(bt, body) ->
        // Loop creates a target for Continue(0) (restart) and Break(0) (exit)
        let ctx1 = { ctx with Blocks = BlockLoop :: ctx.Blocks }
        let bodyExpr = translateInstrsToExpr ctx1 body
        let ctx2 = { ctx with Blocks = ctx.Blocks }

        // WASM loop: body executed repeatedly via Continue, Break exits
        // Add implicit Continue at end so fall-through loops
        let loopBody = HL.Seq(bodyExpr, HL.Continue 0)

        match bt with
        | Wasm.BlockVal _ | Wasm.BlockTypeIdx _ ->
            id, push ctx2 (HL.Loop loopBody)
        | Wasm.BlockEmpty ->
            let wrap rest = HL.Seq(HL.Loop loopBody, rest)
            wrap, ctx2

    | Wasm.If(bt, thenBody, elseBody) ->
        let cond, ctx1 = pop ctx

        let ctx2 = { ctx1 with Blocks = BlockIf :: ctx1.Blocks }
        let thenExpr = translateInstrsToExpr ctx2 thenBody
        let elseExpr = translateInstrsToExpr ctx2 elseBody
        let ctx3 = { ctx1 with Blocks = ctx.Blocks }

        match bt with
        | Wasm.BlockVal _ | Wasm.BlockTypeIdx _ ->
            // If with result - both branches return value
            id, push ctx3 (HL.If(cond, thenExpr, elseExpr))
        | Wasm.BlockEmpty ->
            // If without result
            let wrap rest = HL.Seq(HL.If(cond, thenExpr, elseExpr), rest)
            wrap, ctx3

    | Wasm.Br labelIdx ->
        // Branch to label at depth labelIdx
        // In WASM, br to a block exits it, br to a loop continues it
        let targetKind = ctx.Blocks.[labelIdx]
        match targetKind with
        | BlockLoop ->
            // br to loop = continue (restart loop)
            id, { ctx with Stack = [HL.Continue labelIdx] }
        | BlockBlock | BlockIf ->
            // br to block = break (exit block with value if any)
            let value =
                match ctx.Stack with
                | v :: _ -> v
                | [] -> HL.Const 0L
            id, { ctx with Stack = [HL.Break(labelIdx, [value])] }

    | Wasm.BrIf labelIdx ->
        // br_if: if condition is true, branch; otherwise continue with next instruction
        // This returns a wrap function that wraps the continuation in an If
        let cond, ctx1 = pop ctx
        let targetKind = ctx.Blocks.[labelIdx]
        match targetKind with
        | BlockLoop ->
            // Conditional continue: if cond then continue else <rest>
            let wrap rest = HL.If(cond, HL.Continue labelIdx, rest)
            wrap, ctx1
        | BlockBlock | BlockIf ->
            // Conditional break: if cond then break else <rest>
            let value =
                match ctx1.Stack with
                | v :: _ -> v
                | [] -> HL.Const 0L
            let wrap rest = HL.If(cond, HL.Break(labelIdx, [value]), rest)
            wrap, ctx1

    | Wasm.Return ->
        let value =
            match ctx.Stack with
            | v :: _ -> v
            | [] -> HL.Const 0L
        id, { ctx with Stack = [HL.Return [value]] }

    | Wasm.Call funcIdx ->
        // Check if calling imported function or defined function
        if funcIdx < ctx.NumImportedFuncs then
            // Calling an import - use stub
            let funcName = Ident.gen (sprintf "__wasm_import_%d" funcIdx)
            let typeIdx = ctx.ImportFuncTypes.[funcIdx]
            let funcType = ctx.FuncTypes.[typeIdx]
            let arity = funcType.Params.Length

            let args, ctx1 = popN arity ctx
            let callExpr = HL.Call(HL.Var funcName, ctx.MemBase :: args)

            if funcType.Results.Length > 0 then
                id, push ctx1 callExpr
            else
                let wrap rest = HL.Seq(callExpr, rest)
                wrap, ctx1
        else
            // Calling defined function
            let actualIdx = funcIdx - ctx.NumImportedFuncs
            let funcName = Ident.gen (sprintf "__wasm_func_%d" actualIdx)
            let typeIdx = ctx.FuncTypeIndices.[actualIdx]
            let funcType = ctx.FuncTypes.[typeIdx]
            let arity = funcType.Params.Length

            let args, ctx1 = popN arity ctx
            let callExpr = HL.Call(HL.Var funcName, ctx.MemBase :: args)  // Include mem_base as first arg

            if funcType.Results.Length > 0 then
                id, push ctx1 callExpr
            else
                let wrap rest = HL.Seq(callExpr, rest)
                wrap, ctx1

    | Wasm.CallIndirect(typeIdx, _tableIdx) ->
        // Pop table index, look up function address, call indirectly
        let funcType = ctx.FuncTypes.[typeIdx]
        let arity = funcType.Params.Length

        // Pop table index first (it's on top)
        let tableIdx, ctx1 = pop ctx
        // Then pop arguments
        let args, ctx2 = popN arity ctx1

        // Load function address from table: func_table[tableIdx * 8]
        let offset = HL.Op(IMul W64, [tableIdx; HL.Const 8L])
        let addr = HL.Load(W64, HL.PtrAdd(ctx.FuncTable, offset))

        // Indirect call with mem_base as first arg
        let callExpr = HL.Call(addr, ctx.MemBase :: args)

        if funcType.Results.Length > 0 then
            id, push ctx2 callExpr
        else
            let wrap rest = HL.Seq(callExpr, rest)
            wrap, ctx2

    // ========== Conversions ==========
    | Wasm.I32WrapI64 ->
        let a, ctx1 = pop ctx
        // Truncate to 32 bits
        id, push ctx1 (HL.Op(IAnd W64, [a; HL.Const 0xFFFFFFFFL]))

    | Wasm.I64ExtendI32S ->
        let a, ctx1 = pop ctx
        // Sign-extend 32 to 64 - for now just pass through
        id, push ctx1 a

    | Wasm.I64ExtendI32U ->
        let a, ctx1 = pop ctx
        // Zero-extend
        id, push ctx1 (HL.Op(IAnd W64, [a; HL.Const 0xFFFFFFFFL]))

    // ========== Fallback ==========
    | instr ->
        failwithf "TODO: Unimplemented instruction: %A" instr

/// Translate a sequence of instructions to a single expression
and translateInstrsToExpr (ctx: Context) (instrs: Wasm.Instr list) : HL.Expr =
    match instrs with
    | [] ->
        // Empty instruction sequence - return top of stack or unit
        match ctx.Stack with
        | v :: _ -> v
        | [] -> HL.Const 0L

    | [instr] ->
        // Single instruction
        let wrap, ctx1 = translateInstr ctx instr
        let result =
            match ctx1.Stack with
            | v :: _ -> v
            | [] -> HL.Const 0L
        wrap result

    | instr :: rest ->
        // Multiple instructions - translate first, wrap rest
        let wrap, ctx1 = translateInstr ctx instr
        let restExpr = translateInstrsToExpr ctx1 rest
        wrap restExpr

// ============================================================================
// Function Translation
// ============================================================================

/// Translate a WASM function to a LetRec-compatible tuple (name, params, rest, body)
let translateFunc (m: Wasm.Module) (funcIdx: int) (func: Wasm.Func) : Js.IR.Ident.Ident * Js.IR.Ident.Ident list * Js.IR.Ident.Ident option * HL.Expr =
    let funcType = m.Types.[func.TypeIdx]

    // Create local variable names
    let paramLocals = funcType.Params |> List.mapi (fun i _ -> Ident.gen (sprintf "param_%d" i))
    let bodyLocalCount = func.Locals |> List.sumBy (fun l -> l.Count)
    let bodyLocals = [0..bodyLocalCount-1] |> List.map (fun i -> Ident.gen (sprintf "local_%d" i))
    let allLocals = paramLocals @ bodyLocals

    // Count imported globals
    let numImportedGlobals =
        m.Imports |> List.filter (fun imp ->
            match imp.Desc with Wasm.ImportGlobal _ -> true | _ -> false) |> List.length

    // Create global variable names (imported + defined)
    let globals =
        let imported = [0..numImportedGlobals-1] |> List.map (fun i -> Ident.gen (sprintf "global_import_%d" i))
        let defined = m.Globals |> List.mapi (fun i _ -> Ident.gen (sprintf "global_%d" i))
        imported @ defined

    // Get imported function type indices
    let importFuncTypes =
        m.Imports |> List.choose (fun imp ->
            match imp.Desc with
            | Wasm.ImportFunc typeIdx -> Some typeIdx
            | _ -> None)

    let numImportedFuncs = importFuncTypes.Length

    let ctx = {
        Stack = []
        Locals = allLocals
        Globals = globals
        MemBase = HL.Var (Ident.gen "mem_base")
        FuncTable = HL.Var (Ident.gen "func_table")
        FuncTypes = m.Types
        FuncTypeIndices = m.Functions
        ImportFuncTypes = importFuncTypes
        NumImportedFuncs = numImportedFuncs
        Blocks = []
        FreshCounter = ref 0
    }

    // Translate body
    let bodyExpr = translateInstrsToExpr ctx func.Body

    // Initialize imported globals to 0 (stubs)
    let importedGlobalNames =
        [0..numImportedGlobals-1] |> List.map (fun i -> Ident.gen (sprintf "global_import_%d" i))

    // Initialize locals and imported globals to 0 and wrap body
    let withLocals =
        (bodyLocals @ importedGlobalNames)
        |> List.fold (fun body localName ->
            HL.Let([localName], HL.Const 0L, body)) bodyExpr

    // Wrap in return if function has result
    let finalBody =
        if funcType.Results.Length > 0 then
            HL.Return [withLocals]
        else
            HL.Seq(withLocals, HL.Return [HL.Const 0L])

    (Ident.gen (sprintf "__wasm_func_%d" funcIdx),
     Ident.gen "mem_base" :: paramLocals,  // Memory base + params
     None,
     finalBody)

/// Generate stub functions for imports (return 0) as LetRec-compatible tuples
let generateImportStubs (m: Wasm.Module) : (Js.IR.Ident.Ident * Js.IR.Ident.Ident list * Js.IR.Ident.Ident option * HL.Expr) list =
    let mutable idx = 0
    m.Imports |> List.choose (fun imp ->
        match imp.Desc with
        | Wasm.ImportFunc typeIdx ->
            let funcType = m.Types.[typeIdx]
            let paramNames =
                Ident.gen "mem_base" :: (funcType.Params |> List.mapi (fun i _ -> Ident.gen (sprintf "param_%d" i)))
            let stub =
                (Ident.gen (sprintf "__wasm_import_%d" idx),
                 paramNames,
                 None,
                 HL.Return [HL.Const 0L])
            idx <- idx + 1
            Some stub
        | _ -> None)

/// Translate with test arguments for the main function
let translateModuleWithArgs (m: Wasm.Module) (testArgs: int64 list) : HL.Module =
    // Generate stubs for imports
    let importStubs = generateImportStubs m

    // Translate defined functions
    let funcs = m.Code |> List.mapi (translateFunc m)

    // Count imported functions for proper export index calculation
    let numImportedFuncs =
        m.Imports |> List.filter (fun imp ->
            match imp.Desc with Wasm.ImportFunc _ -> true | _ -> false) |> List.length

    // Find start function or use first export
    let mainBody =
        match m.Start with
        | Some startIdx ->
            let funcType = m.Types.[m.Functions.[startIdx]]
            let args = HL.Const 0L :: (testArgs |> List.map HL.Const)
            HL.Return [HL.Call(HL.Var(Ident.gen (sprintf "__wasm_func_%d" startIdx)), args)]
        | None ->
            // Find first exported function
            match m.Exports |> List.tryPick (fun e ->
                match e.Desc with Wasm.ExportFunc i -> Some i | _ -> None) with
            | Some exportedIdx ->
                // exportedIdx includes imports - need to adjust for our naming
                let actualIdx = exportedIdx - numImportedFuncs
                let funcName =
                    if exportedIdx < numImportedFuncs then
                        Ident.gen (sprintf "__wasm_import_%d" exportedIdx)
                    else
                        Ident.gen (sprintf "__wasm_func_%d" actualIdx)
                // mem_base + test arguments
                let args = HL.Const 0L :: (testArgs |> List.map HL.Const)
                HL.Return [HL.Call(HL.Var funcName, args)]
            | None -> HL.Return [HL.Const 0L]

    let allFuncs = importStubs @ funcs
    if List.isEmpty allFuncs then
        { Main = mainBody }
    else
        { Main = HL.LetRec(allFuncs, mainBody) }

/// Translate entire WASM module to HighLang module (no test args)
let translateModule (m: Wasm.Module) : HL.Module =
    translateModuleWithArgs m []
