/// Demo of System F# function system
/// Functions can be compiled and called, all addresses are explicit
module Js.IR.FunctionDemo

open System
open System.Reflection
open System.Runtime.InteropServices
open Microsoft.FSharp.Quotations
open Microsoft.FSharp.Quotations.Patterns
open Js.IR.NamedFunctions
open Js.Asm.Backend
open Js.Asm.BackendInterface
open Js.Asm.StructuredAsm
open Js.Asm.Encoding
open Js.Asm.X64Codec
open Js.Asm.Jit

/// Alias for HighLang to avoid conflicts with Quotations.Expr
module HL = Js.IR.HighLang
module Pipeline = Js.IR.Pipeline
module Linearity = Js.IR.Linearity
module LowerToLowIR = Js.IR.LowerToLowIR

// ============================================================================
// Marker functions (System F# function signatures)
// These define the interface - the body is a placeholder
// ============================================================================

/// Double a number
let double (x: int64) : int64 = failwith "marker"

/// Add two numbers
let addTwo (a: int64) (b: int64) : int64 = failwith "marker"

/// Subtract two numbers
let sub (a: int64) (b: int64) : int64 = failwith "marker"

/// Multiply two numbers
let mul (a: int64) (b: int64) : int64 = failwith "marker"

// ============================================================================
// Compiler functions (no global state)
// ============================================================================

/// Get MethodInfo from a quotation (handles curried functions)
let rec methodInfoOf (expr: Expr) : MethodInfo =
    match expr with
    | Lambda(_, body) -> methodInfoOf body  // Unwrap nested lambdas
    | Call(_, mi, _) -> mi
    | _ -> failwithf "Cannot extract MethodInfo from: %A" expr

/// Transform a single expression through the full pipeline
let transformExprToLowIR (expr: HL.Expr) : Js.IR.LowIR.Expr =
    let hlModule: HL.Module = { Main = expr }
    let cpsModule = Pipeline.compile hlModule
    let linearModule = Linearity.linearizeProgram cpsModule
    let lowModule = LowerToLowIR.lowerProgram linearModule false false
    lowModule.Main

/// Transform a program through the full pipeline
let transformProgramToLowIR (prog: HL.Module) : Js.IR.LowIR.Program =
    let cpsModule = Pipeline.compile prog
    let linearModule = Linearity.linearizeProgram cpsModule
    LowerToLowIR.lowerProgram linearModule false false

/// Compile a function body with parameters to a CPS expression
let transformWithParams (paramNames: string list) (stmt: HL.Expr) : LinearCps.Expr =
    // This function is no longer used - we go directly to LowIR
    failwith "transformWithParams is deprecated - use transformExprToLowIR instead"

/// Compile a function with parameters to machine code bytes
let compileWithParams (backend: IBackend) (paramCount: int) (expr: Js.IR.LowIR.Expr) : byte[] =
    let ctx : LowCodeGen.AllocCtx = {
        FreeRegs = LowCodeGen.allocatableRegs
        FreeStackSlots = []
        VRegLoc = System.Collections.Generic.Dictionary()
        VRegBindCounts = System.Collections.Generic.Dictionary()
        RootKinds = System.Collections.Generic.Dictionary()
        KnownAllocPtrs = System.Collections.Generic.HashSet()
        KnownFreshHeapRefs = System.Collections.Generic.HashSet()
        GcHomes = System.Collections.Generic.Dictionary()
        ReleaseProtected = System.Collections.Generic.HashSet()
        LabelLiveIns = Map.empty
        FreeVRegsCache = System.Collections.Generic.Dictionary()
        VRegRootFacts = Set.empty
        LabelRefCounts = Map.empty
        FunctionReturnRoots = Map.empty
        FunctionParamRoots = Map.empty
        FunctionMaySafepoints = Map.empty
        DirectRegCallAbiFunctions = Set.empty
        AllocSafepointRoots = LowCodeGen.computeAllocSafepointRoots expr
        NextAllocSafepoint = 0
        JsCallSafepointRoots = LowCodeGen.computeJsCallSafepointRoots expr
        NextJsCallSafepoint = 0
        StackOffset = -8
        InitialStackOffset = 0
        ExnChainSlot = None
        IsMainEntry = true  // For standalone function demo
        AllocatedCallerSaved = System.Collections.Generic.HashSet()
        GcStackMapCount = 0
        GcStackMapRootSlots = 0
        GcStackMapBitmapWords = 0
        LocalRaReleases = 0
        LocalRaRegReuses = 0
        LocalRaStackReuses = 0
    }

    // Allocate locations for parameter vregs
    for i in 0 .. paramCount - 1 do
        let _ = LowCodeGen.allocate ctx i
        ()

    let body = LowCodeGen.compile ctx Types.BuiltinRegistry.empty expr

    // Load parameters from stack into their allocated locations
    let loadParams =
        [0 .. paramCount - 1] |> List.map (fun i ->
            let loc = ctx.VRegLoc.[i]
            let paramStackOffset = 16 + i * 8  // [rbp+16], [rbp+24], ...
            match loc with
            | LowCodeGen.InReg reg ->
                if paramStackOffset <= 127 then
                    Instr(movRegMemDisp8 reg Reg.RBP (int8 paramStackOffset))
                else
                    Instr(movRegMemDisp32 reg Reg.RBP paramStackOffset)
            | LowCodeGen.Stack stackOffset ->
                seqList [
                    if paramStackOffset <= 127 then
                        Instr(movRegMemDisp8 Reg.RAX Reg.RBP (int8 paramStackOffset))
                    else
                        Instr(movRegMemDisp32 Reg.RAX Reg.RBP paramStackOffset)
                    LowCodeGen.storeTo ctx (LowCodeGen.Stack stackOffset)
                ])
        |> seqList

    let full = seqList [
        Instr(X64.push Reg.RBP)
        Instr(X64.movRegReg Reg.RBP Reg.RSP)
        Instr(X64.subImm32 Reg.RSP 256)
        loadParams
        body
    ]

    Js.Asm.StructuredAsm.compile backend "<main>" full

/// Compile a quotation (lambda) to machine code bytes
let compileQuotation (backend: IBackend) (bodyExpr: Expr) : byte[] =
    let (paramNames, impStmt) = compileFunctionBody bodyExpr
    // Wrap in a LetRec function definition
    let hlModule: HL.Module = {
        Main = HL.LetRec([(Js.IR.Ident.gen "lambda", paramNames |> List.map Js.IR.Ident.gen, None, impStmt)], HL.Return [HL.Const 0L])
    }
    let lowProg = transformProgramToLowIR hlModule
    // Get the function and compile it
    let lowFun = lowProg.Functions |> List.find (fun f -> f.Name = "lambda")
    LowCodeGen.compileFunctionToBytes backend Types.BuiltinRegistry.empty lowFun

/// Compile functions and return a dictionary of MethodInfo -> address
/// Keyed by marker function, not string
let compileFunctions (jit: JitCompiler) (backend: IBackend) (funcs: (Expr * Expr) list) : System.Collections.Generic.Dictionary<MethodInfo, nativeint> =
    let dict = System.Collections.Generic.Dictionary<MethodInfo, nativeint>()
    for (markerExpr, bodyExpr) in funcs do
        let mi = methodInfoOf markerExpr
        let code = compileQuotation backend bodyExpr
        let addr = jit.WriteCode(code)
        printfn "  %s: %d bytes at 0x%X" mi.Name code.Length addr
        dict.[mi] <- addr
    dict

// ============================================================================
// Demo
// ============================================================================

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type TestFunc = delegate of unit -> int64

let runDemos() =
    printfn ""
    printfn "=========================================="
    printfn "SYSTEM F# FUNCTION DEMO"
    printfn "=========================================="
    printfn ""

    let backend = X64Backend() :> IBackend
    let jit = new JitCompiler(1024 * 1024)

    // Define functions as (marker, body) pairs
    // marker: quotation of marker function (for MethodInfo key)
    // body: lambda quotation with implementation
    let systemFuncs : (Expr * Expr) list = [
        (<@ double @> :> Expr),  (<@ fun x -> x + x @> :> Expr)
        (<@ addTwo @> :> Expr),  (<@ fun a b -> a + b @> :> Expr)
        (<@ sub @> :> Expr),     (<@ fun a b -> a - b @> :> Expr)
        (<@ mul @> :> Expr),     (<@ fun a b -> a * b @> :> Expr)
    ]

    // Compile all functions in one fold
    printfn "Compiling system functions..."
    let funcAddrs = compileFunctions jit backend systemFuncs
    printfn ""

    // Helper to get address by marker function
    let addrOf expr = funcAddrs.[methodInfoOf expr]

    // Test calling these functions via indirect calls
    printfn "Testing indirect calls:"

    // Test 1: double(21) = 42
    printfn ""
    printfn "Test 1: double(21) = 42"
    let doubleAddr = addrOf <@ double @>
    let test1Stmt = HL.Return [HL.Call(HL.Lit(HL.LInt (int64 doubleAddr)), [HL.Lit(HL.LInt 21L)])]
    let test1Low = transformExprToLowIR test1Stmt
    let test1Code = LowCodeGen.compileToBytes backend Types.BuiltinRegistry.empty test1Low
    let test1Addr = jit.WriteCode(test1Code)
    let test1Func = Marshal.GetDelegateForFunctionPointer<TestFunc>(test1Addr)
    let result1 = test1Func.Invoke()
    printfn "  Result: %d" result1
    if result1 = 42L then printfn "  PASS" else printfn "  FAIL (expected 42)"

    // Test 2: addTwo(10, 32) = 42
    printfn ""
    printfn "Test 2: addTwo(10, 32) = 42"
    let addTwoAddr = addrOf <@ addTwo @>
    let test2Stmt = HL.Return [HL.Call(HL.Lit(HL.LInt (int64 addTwoAddr)), [HL.Lit(HL.LInt 10L); HL.Lit(HL.LInt 32L)])]
    let test2Low = transformExprToLowIR test2Stmt
    let test2Code = LowCodeGen.compileToBytes backend Types.BuiltinRegistry.empty test2Low
    let test2Addr = jit.WriteCode(test2Code)
    let test2Func = Marshal.GetDelegateForFunctionPointer<TestFunc>(test2Addr)
    let result2 = test2Func.Invoke()
    printfn "  Result: %d" result2
    if result2 = 42L then printfn "  PASS" else printfn "  FAIL (expected 42)"

    // Test 3: sub(7, 3) = 4
    printfn ""
    printfn "Test 3: sub(7, 3) = 4"
    let subAddr = addrOf <@ sub @>
    let test3Stmt = HL.Return [HL.Call(HL.Lit(HL.LInt (int64 subAddr)), [HL.Lit(HL.LInt 7L); HL.Lit(HL.LInt 3L)])]
    let test3Low = transformExprToLowIR test3Stmt
    let test3Code = LowCodeGen.compileToBytes backend Types.BuiltinRegistry.empty test3Low
    let test3Addr = jit.WriteCode(test3Code)
    let test3Func = Marshal.GetDelegateForFunctionPointer<TestFunc>(test3Addr)
    let result3 = test3Func.Invoke()
    printfn "  Result: %d" result3
    if result3 = 4L then printfn "  PASS" else printfn "  FAIL (expected 4)"

    // Test 4: mul(6, 7) = 42
    printfn ""
    printfn "Test 4: mul(6, 7) = 42"
    let mulAddr = addrOf <@ mul @>
    let test4Stmt = HL.Return [HL.Call(HL.Lit(HL.LInt (int64 mulAddr)), [HL.Lit(HL.LInt 6L); HL.Lit(HL.LInt 7L)])]
    let test4Low = transformExprToLowIR test4Stmt
    let test4Code = LowCodeGen.compileToBytes backend Types.BuiltinRegistry.empty test4Low
    let test4Addr = jit.WriteCode(test4Code)
    let test4Func = Marshal.GetDelegateForFunctionPointer<TestFunc>(test4Addr)
    let result4 = test4Func.Invoke()
    printfn "  Result: %d" result4
    if result4 = 42L then printfn "  PASS" else printfn "  FAIL (expected 42)"

    // Test 5: Local function - let helper x = x + 1 in helper 41
    printfn ""
    printfn "Test 5: Local function (let helper x = x + 1 in helper 41) = 42"
    let prog5 = compileToProgram <@
        let helper x = x + 1
        helper 41
    @>
    let lowProg5 = transformProgramToLowIR prog5
    let code5 = LowCodeGen.compileProgramToBytes backend Types.BuiltinRegistry.empty lowProg5 false
    let addr5 = jit.WriteCode(code5)
    let func5 = Marshal.GetDelegateForFunctionPointer<TestFunc>(addr5)
    let result5 = func5.Invoke()
    printfn "  Result: %d" result5
    if result5 = 42L then printfn "  PASS" else printfn "  FAIL (expected 42)"

    // Test 6: Local function with captured variable (lambda lifting)
    printfn ""
    printfn "Test 6: Captured var (let offset = 10 in let add x = x + offset in add 32) = 42"
    let prog6 = compileToProgram <@
        let offset = 10
        let add x = x + offset
        add 32
    @>
    let lowProg6 = transformProgramToLowIR prog6
    let code6 = LowCodeGen.compileProgramToBytes backend Types.BuiltinRegistry.empty lowProg6 false
    let addr6 = jit.WriteCode(code6)
    let func6 = Marshal.GetDelegateForFunctionPointer<TestFunc>(addr6)
    let result6 = func6.Invoke()
    printfn "  Result: %d" result6
    if result6 = 42L then printfn "  PASS" else printfn "  FAIL (expected 42)"

    printfn ""
    printfn "=========================================="
    printfn "Compiled function addresses:"
    for kvp in funcAddrs do
        printfn "  %s: 0x%X" kvp.Key.Name kvp.Value
    printfn "=========================================="
