/// CPS Compilation Pipeline
/// Orchestrates the full compilation from HighLang to CPS
///
/// Pipeline:
///   Source IR (HighLang)
///    → ANF
///    → Closure Conversion + Boxing
///    → EH Scaffolding (invoke-style)
///    → NeedOut / Join Parameter Analysis
///    → CPS Conversion
///    → Code Generation
///
/// Runtime EH Model:
/// - Handler stack: linked list of active exception handlers
/// - Active handler register: points to current top of handler stack
/// - On throw: walk handler stack, find matching catch, restore frame, jump
module Js.IR.CpsPipeline

open Js.IR.Types

module HL = Js.IR.HighLang
module ANF = Js.IR.ANF
module CPS = Js.IR.CpsConvert
module LIN = Js.IR.Linearity
module LOW = Js.IR.LowIR
module LOWER = Js.IR.LowerToLowIR

// ============================================================================
// Runtime Exception Handling Data Structures
// ============================================================================

/// Exception handler frame layout on the stack
/// [prev_handler:8][handler_addr:8][frame_ptr:8][tag_mask:8]
/// - prev_handler: pointer to previous handler in chain
/// - handler_addr: code address to jump to on exception
/// - frame_ptr: saved stack/frame pointer for unwinding
/// - tag_mask: bitmask of exception tags this handler catches (0 = catch-all)
module EhRuntime =
    /// Size of exception handler frame in bytes
    let HandlerFrameSize = 32L

    /// Offset of prev_handler field
    let PrevHandlerOffset = 0L

    /// Offset of handler_addr field
    let HandlerAddrOffset = 8L

    /// Offset of frame_ptr field
    let FramePtrOffset = 16L

    /// Offset of tag_mask field
    let TagMaskOffset = 24L

    /// Reserved context offset for active handler pointer
    /// This would be in a thread-local context structure
    let ActiveHandlerCtxOffset = 0L

    /// Generate code to push a handler frame
    /// ctx: context pointer, handlerAddr: label to jump to, tagMask: caught tags
    let pushHandler (ctx: string) (handlerAddr: string) (tagMask: int64) : HL.Expr =
        let frame = "eh_frame"
        let prev = "eh_prev"
        HL.seqList [
            // Allocate frame on stack (bump allocator or use stack)
            HL.Let([frame], HL.Builtin("AllocEhFrame", []), HL.Var frame)
            // Load previous handler
            HL.Let([prev], HL.Load(W64, HL.Op(IAdd W64, [HL.Var ctx; HL.lit ActiveHandlerCtxOffset])), HL.Var prev)
            // Store prev_handler
            HL.Store(W64, HL.Op(IAdd W64, [HL.Var frame; HL.lit PrevHandlerOffset]), HL.Var prev)
            // Store handler_addr
            HL.Store(W64, HL.Op(IAdd W64, [HL.Var frame; HL.lit HandlerAddrOffset]), HL.FuncAddr handlerAddr)
            // Store frame_ptr (current RBP)
            HL.Store(W64, HL.Op(IAdd W64, [HL.Var frame; HL.lit FramePtrOffset]), HL.Builtin("GetFramePtr", []))
            // Store tag_mask
            HL.Store(W64, HL.Op(IAdd W64, [HL.Var frame; HL.lit TagMaskOffset]), HL.lit tagMask)
            // Update active handler
            HL.Store(W64, HL.Op(IAdd W64, [HL.Var ctx; HL.lit ActiveHandlerCtxOffset]), HL.Var frame)
            // Return unit
            HL.Lit(HL.LInt 0L)
        ]

    /// Generate code to pop a handler frame (normal completion)
    let popHandler (ctx: string) : HL.Expr =
        let frame = "eh_frame"
        let prev = "eh_prev"
        HL.seqList [
            // Load current handler
            HL.Let([frame], HL.Load(W64, HL.Op(IAdd W64, [HL.Var ctx; HL.lit ActiveHandlerCtxOffset])), HL.Var frame)
            // Load previous handler
            HL.Let([prev], HL.Load(W64, HL.Op(IAdd W64, [HL.Var frame; HL.lit PrevHandlerOffset])), HL.Var prev)
            // Update active handler to previous
            HL.Store(W64, HL.Op(IAdd W64, [HL.Var ctx; HL.lit ActiveHandlerCtxOffset]), HL.Var prev)
            // Free frame (if using allocator)
            HL.Builtin("FreeEhFrame", [HL.Var frame])
        ]

    /// Generate code to throw an exception
    /// ctx: context pointer, tag: exception tag, payload: exception value
    let throwExn (ctx: string) (tag: int) (payload: string) : HL.Expr =
        let handler = "eh_handler"
        let tagMask = "eh_tag_mask"
        let handlerAddr = "eh_addr"
        let framePtr = "eh_fp"
        let checkLoop = "eh_check"
        HL.seqList [
            // Load active handler
            HL.Let([handler], HL.Load(W64, HL.Op(IAdd W64, [HL.Var ctx; HL.lit ActiveHandlerCtxOffset])), HL.Var handler)
            // Loop to find matching handler
            HL.Loop(
                HL.seqList [
                    // Check if handler is null (uncaught)
                    HL.If(HL.Op(ICmp(W64, Eq), [HL.Var handler; HL.lit 0L]),
                        // Uncaught exception - abort
                        HL.Builtin("AbortUncaughtException", [HL.lit (int64 tag); HL.Var payload]),
                        HL.seqList [
                            // Load tag_mask
                            HL.Let([tagMask], HL.Load(W64, HL.Op(IAdd W64, [HL.Var handler; HL.lit TagMaskOffset])), HL.Var tagMask)
                            // Check if this handler catches our tag
                            // 0 = catch-all, otherwise check bit
                            HL.If(HL.Op(IOr W64, [
                                    HL.Op(ICmp(W64, Eq), [HL.Var tagMask; HL.lit 0L])  // catch-all
                                    HL.Op(IAnd W64, [HL.Var tagMask; HL.lit (1L <<< tag)])  // specific tag
                                ]),
                                HL.seqList [
                                    // Found matching handler
                                    // Store exception payload in context for handler to access
                                    HL.Builtin("StoreExnPayload", [HL.Var ctx; HL.lit (int64 tag); HL.Var payload])
                                    // Load handler address
                                    HL.Let([handlerAddr], HL.Load(W64, HL.Op(IAdd W64, [HL.Var handler; HL.lit HandlerAddrOffset])), HL.Var handlerAddr)
                                    // Load saved frame pointer
                                    HL.Let([framePtr], HL.Load(W64, HL.Op(IAdd W64, [HL.Var handler; HL.lit FramePtrOffset])), HL.Var framePtr)
                                    // Restore frame and jump to handler
                                    HL.Builtin("UnwindAndJump", [HL.Var framePtr; HL.Var handlerAddr])
                                ],
                                HL.seqList [
                                    // Not matching, try previous handler
                                    HL.Let([handler], HL.Load(W64, HL.Op(IAdd W64, [HL.Var handler; HL.lit PrevHandlerOffset])), HL.Var handler)
                                    HL.Continue 0
                                ])
                        ])
                ])
        ]

// ============================================================================
// Pipeline stages
// ============================================================================

/// Pass 1: ANF conversion
let pass1_anf (m: HL.Module) : ANF.AModule =
    ANF.anfModule m

/// Pass 2: CPS conversion (from ANF directly)
let pass2_cpsConvert (m: ANF.AModule) : CPS.CpsProgram =
    CPS.convertModule m

/// Pass 3: Linearization (insert LetDup/Drop for single-use vars)
let pass3_linearize (p: CPS.CpsProgram) : LIN.LProgram =
    LIN.linearizeProgram p

/// Pass 4: Lower to LowIR (vregs, heap ops)
let pass4_lowerToLowIR (p: LIN.LProgram) : LOW.Program =
    LOWER.lowerProgram p

// ============================================================================
// Full pipeline
// ============================================================================

/// Compilation result with intermediate representations
type CompileResult = {
    ANF: ANF.AModule
    CPS: CPS.CpsProgram
    Linear: LIN.LProgram
    LowIR: LOW.Program
}

/// Run the full compilation pipeline
let compile (m: HL.Module) : CompileResult =
    // Pass 1: ANF
    let anf = pass1_anf m

    // Pass 2: CPS conversion
    let cps = pass2_cpsConvert anf

    // Pass 3: Linearization
    let linear = pass3_linearize cps

    // Pass 4: Lower to LowIR
    let lowIR = pass4_lowerToLowIR linear

    { ANF = anf
      CPS = cps
      Linear = linear
      LowIR = lowIR }

/// Compile a single expression (for REPL/testing)
let compileExpr (e: HL.Expr) : LOW.Expr =
    let m = { HL.Functions = []; HL.Main = e }
    let result = compile m
    result.LowIR.Main

// ============================================================================
// Debugging/visualization helpers
// ============================================================================

/// Print all intermediate representations
let dumpPipeline (m: HL.Module) : unit =
    let result = compile m

    printfn "=== Source (HighLang) ==="
    printfn "%s" (HL.prettyPrint m.Main)
    printfn ""

    printfn "=== Pass 1: ANF ==="
    printfn "%s" (ANF.prettyExpr result.ANF.Main)
    printfn ""

    printfn "=== Pass 5: CPS ==="
    printfn "%s" (CPS.prettyProgram result.CPS)
    printfn ""

// ============================================================================
// Operation classification for EH
// ============================================================================

/// Classify whether an operation may throw
let mayThrow (op: HL.Expr) : bool =
    match op with
    // Calls may throw
    | HL.Call _ | HL.CallIndirect _ -> true
    | HL.JsCall _ | HL.JsCallIndirect _ -> true
    | HL.Builtin _ -> true

    // JS operations may throw (type coercion, property access)
    | HL.JsOp _ -> true
    | HL.JsPropGet _ | HL.JsPropSet _ -> true
    | HL.JsPropGetDyn _ | HL.JsPropSetDyn _ -> true
    | HL.JsArrayGet _ | HL.JsArraySet _ -> true

    // Explicit throw
    | HL.Throw _ -> true

    // Allocation may throw OOM
    | HL.JsNewArray _ | HL.JsNewObject _ -> true

    // Pure operations don't throw
    | HL.Op _ -> false
    | HL.Load _ | HL.Store _ -> false  // Assume no trapping
    | HL.Lit _ | HL.Var _ -> false
    | HL.Let _ | HL.Set _ | HL.Seq _ -> false
    | HL.If _ | HL.Block _ | HL.Loop _ -> false
    | HL.Break _ | HL.Continue _ | HL.Return _ -> false

    | _ -> true  // Conservative default

/// Classify whether an operation is pure (no side effects)
let isPure (op: HL.Expr) : bool =
    match op with
    | HL.Lit _ | HL.Var _ -> true
    | HL.Op _ -> true  // Arithmetic is pure
    | HL.JsOp(JsAdd, _) | HL.JsOp(JsSub, _) | HL.JsOp(JsMul, _) -> true  // Pure JS ops
    | HL.JsOp(JsEq, _) | HL.JsOp(JsNe, _) | HL.JsOp(JsLt, _) -> true
    | HL.JsOp(JsLe, _) | HL.JsOp(JsGt, _) | HL.JsOp(JsGe, _) -> true
    | HL.JsOp(JsNot, _) | HL.JsOp(JsTypeOf, _) -> true
    | HL.FuncAddr _ -> true
    | HL.This -> true
    | _ -> false

// ============================================================================
// Example: compile a simple function with exception handling
// ============================================================================

/// Example: try { f() } catch { g() }
let exampleTryCatch () =
    let body = HL.Call("f", [])
    let catchHandler = HL.Call("g", [])
    let tryExpr = HL.Try(body, [(0, [], catchHandler)], None)
    let m = { HL.Functions = []; HL.Main = tryExpr }
    dumpPipeline m

/// Example: loop with break
let exampleLoop () =
    let body =
        HL.If(HL.Op(ICmp(W64, Lt), [HL.Var "x"; HL.lit 10L]),
            HL.seqList [
                HL.Set("x", HL.Op(IAdd W64, [HL.Var "x"; HL.lit 1L]))
                HL.Continue 0
            ],
            HL.Break(0, [HL.Var "x"]))
    let loop = HL.Let(["x"], HL.lit 0L, HL.Loop(body))
    let m = { HL.Functions = []; HL.Main = loop }
    dumpPipeline m

/// Example: closure with captured mutable variable
let exampleClosure () =
    // let counter = 0 in
    // let inc = fun() -> counter := counter + 1; counter in
    // inc(); inc(); inc()
    let incBody =
        HL.seqList [
            HL.Set("counter", HL.Op(IAdd W64, [HL.Var "counter"; HL.lit 1L]))
            HL.Var "counter"
        ]
    let expr =
        HL.Let(["counter"], HL.lit 0L,
            HL.Let(["inc"], HL.Lambda([], incBody),
                HL.seqList [
                    HL.CallIndirect(HL.Var "inc", [])
                    HL.CallIndirect(HL.Var "inc", [])
                    HL.CallIndirect(HL.Var "inc", [])
                ]))
    let m = { HL.Functions = []; HL.Main = expr }
    dumpPipeline m
