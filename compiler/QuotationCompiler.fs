/// Compile F# quotations to machine code via CPS
module Js.IR.QuotationCompiler

open Microsoft.FSharp.Quotations
open Microsoft.FSharp.Quotations.Patterns
open Microsoft.FSharp.Quotations.DerivedPatterns
open Js.IR.Types
open Js.IR.LinearCodeGen
open Js.Asm.Backend
open System.Runtime.InteropServices

/// Alias for HighLang to avoid conflicts with Quotations.Expr
module HL = Js.IR.HighLang

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type CompiledFunc = delegate of unit -> int64

/// Convert F# quotation to our imperative expression AST
let rec quotationToImp (expr: Expr) : HL.Expr =
    match expr with
    | Int32 n -> HL.Lit (HL.LInt (int64 n))
    | Int64 n -> HL.Lit (HL.LInt n)

    | Var v -> HL.Var v.Name

    // Arithmetic operations - default to W64 for F# int64
    | SpecificCall <@ (+) @> (_, _, [left; right]) ->
        HL.Op(IAdd W64, [quotationToImp left; quotationToImp right])

    | SpecificCall <@ (-) @> (_, _, [left; right]) ->
        HL.Op(ISub W64, [quotationToImp left; quotationToImp right])

    | SpecificCall <@ (*) @> (_, _, [left; right]) ->
        HL.Op(IMul W64, [quotationToImp left; quotationToImp right])

    | SpecificCall <@ (/) @> (_, _, [left; right]) ->
        HL.Op(IDiv W64, [quotationToImp left; quotationToImp right])

    // Comparison operations - default to W64
    | SpecificCall <@ (>) @> (_, _, [left; right]) ->
        HL.Op(ICmp(W64, Gt), [quotationToImp left; quotationToImp right])

    | SpecificCall <@ (<) @> (_, _, [left; right]) ->
        HL.Op(ICmp(W64, Lt), [quotationToImp left; quotationToImp right])

    | SpecificCall <@ (>=) @> (_, _, [left; right]) ->
        HL.Op(ICmp(W64, Ge), [quotationToImp left; quotationToImp right])

    | SpecificCall <@ (<=) @> (_, _, [left; right]) ->
        HL.Op(ICmp(W64, Le), [quotationToImp left; quotationToImp right])

    | SpecificCall <@ (=) @> (_, _, [left; right]) ->
        HL.Op(ICmp(W64, Eq), [quotationToImp left; quotationToImp right])

    // Bitwise operations
    | SpecificCall <@ (&&&) @> (_, _, [left; right]) ->
        HL.Op(IAnd W64, [quotationToImp left; quotationToImp right])

    | SpecificCall <@ (|||) @> (_, _, [left; right]) ->
        HL.Op(IOr W64, [quotationToImp left; quotationToImp right])

    | SpecificCall <@ (^^^) @> (_, _, [left; right]) ->
        HL.Op(IXor W64, [quotationToImp left; quotationToImp right])

    | SpecificCall <@ (<<<) @> (_, _, [left; right]) ->
        HL.Op(IShl W64, [quotationToImp left; quotationToImp right])

    | SpecificCall <@ (>>>) @> (_, _, [left; right]) ->
        HL.Op(IShr W64, [quotationToImp left; quotationToImp right])

    | NewArray(elemType, elements) ->
        // Array literal: [| e1; e2; ... |]
        let size = HL.Lit (HL.LInt (int64 (List.length elements)))
        let init = if elements.IsEmpty then HL.Lit (HL.LInt 0L) else quotationToImp elements.[0]
        HL.Builtin("NewArray", [size; init])

    | Call(None, methodInfo, [arr; idx]) when methodInfo.Name = "GetArray" ->
        // Array indexing: arr.[i]
        HL.Builtin("ArrayGet", [quotationToImp arr; quotationToImp idx])

    | NewTuple(elements) | NewUnionCase(_, elements) ->
        // Tuple or record creation: (e1, e2, ...)
        HL.Builtin("NewRecord", List.map quotationToImp elements)

    | TupleGet(tuple, idx) ->
        // Tuple field access: fst, snd, or Item1, Item2, etc.
        HL.Builtin("FieldGet", [quotationToImp tuple; HL.Lit (HL.LInt (int64 idx))])

    | Call(None, methodInfo, [Var v]) when methodInfo.Name = "Fst" ->
        // fst of a variable: field access
        HL.Builtin("FieldGet", [HL.Var v.Name; HL.Lit (HL.LInt 0L)])

    | Call(None, methodInfo, [Var v]) when methodInfo.Name = "Snd" ->
        // snd of a variable: field access
        HL.Builtin("FieldGet", [HL.Var v.Name; HL.Lit (HL.LInt 1L)])

    | Call(None, methodInfo, [tuple]) when methodInfo.Name = "Fst" ->
        // fst of complex expression
        HL.Builtin("FieldGet", [quotationToImp tuple; HL.Lit (HL.LInt 0L)])

    | Call(None, methodInfo, [tuple]) when methodInfo.Name = "Snd" ->
        // snd of complex expression
        HL.Builtin("FieldGet", [quotationToImp tuple; HL.Lit (HL.LInt 1L)])

    | PropertyGet(Some obj, propInfo, []) ->
        // Record field access by property name
        let fieldIdx =
            if propInfo.Name.StartsWith("Item") then
                let numStr = propInfo.Name.Substring(4)
                (int numStr) - 1
            else 0
        HL.Builtin("FieldGet", [quotationToImp obj; HL.Lit (HL.LInt (int64 fieldIdx))])

    // Memory intrinsics - recognize by method name
    | Call(None, mi, [ptr; offset]) when mi.Name = "memRead64" ->
        HL.Intrinsic(MemRead64, [quotationToImp ptr; quotationToImp offset])

    | Call(None, mi, [ptr; offset; value]) when mi.Name = "memWrite64" ->
        HL.Intrinsic(MemWrite64, [quotationToImp ptr; quotationToImp offset; quotationToImp value])

    | Call(None, mi, []) when mi.Name = "memBarrier" ->
        HL.Intrinsic(MemBarrier, [])

    | Call(None, mi, [a; b]) when mi.Name = "bitAnd" ->
        HL.Op(IAnd W64, [quotationToImp a; quotationToImp b])

    | Call(None, mi, [a; b]) when mi.Name = "bitOr" ->
        HL.Op(IOr W64, [quotationToImp a; quotationToImp b])

    | _ -> failwithf "Unsupported expression in quotation: %A" expr

/// Convert quotation with statements to imperative statements
let rec quotationToStmt (expr: Expr) : HL.Expr =
    match expr with
    | Let(var, NewTuple elements, body) ->
        // Tuple binding: bind tuple, then evaluate body
        HL.Let([var.Name], HL.Builtin("NewRecord", List.map quotationToImp elements), quotationToStmt body)

    | Let(var, value, body) ->
        // Let binding
        HL.Let([var.Name], quotationToImp value, quotationToStmt body)

    | IfThenElse(cond, thenBranch, elseBranch) ->
        HL.If(quotationToImp cond, quotationToStmt thenBranch, quotationToStmt elseBranch)

    | Sequential(first, second) ->
        HL.Seq(quotationToStmt first, quotationToStmt second)

    | PropertySet(None, propInfo, [], value) when propInfo.Name.Contains("set_") ->
        // Mutable assignment: x <- value
        let varName = propInfo.Name.Replace("set_", "")
        HL.Seq(HL.Set(varName, quotationToImp value), HL.Lit(HL.LInt 0L))

    // Terminal expression becomes return
    | expr ->
        HL.Return [quotationToImp expr]

/// Compile quotation to machine code and return executable function
let compileQuotation (expr: Expr) : CompiledFunc =
    printfn "=========================================="
    printfn "F# QUOTATION → MACHINE CODE"
    printfn "=========================================="
    printfn ""

    printfn "F# QUOTATION:"
    printfn "%A" expr
    printfn ""

    // Convert to imperative AST
    let impStmt = quotationToStmt expr
    printfn "IMPERATIVE AST:"
    printfn "%s" (HL.prettyPrint impStmt)
    printfn ""

    // Analyze modifications
    let modified = HL.modifiedVars impStmt
    printfn "MODIFIED VARIABLES: %A" modified
    printfn ""

    // Transform to linear CPS
    let cps = HL.transform impStmt
    printfn "LINEAR CPS:"
    for line in (LinearCps.prettyPrint cps).Split('\n') do
        printfn "  %s" line
    printfn ""

    // Lower to Low IR (eliminates LetDup, converts to vregs)
    let lowIR = LowIR.lower cps
    printfn "LOW IR (virtual registers):"
    printfn "  %A" lowIR
    printfn ""

    // Compile to machine code
    let backend = X64Backend() :> Js.Asm.BackendInterface.IBackend
    let code = LowCodeGen.compileToBytes backend lowIR
    printfn "MACHINE CODE: %d bytes" code.Length
    printfn ""

    // Execute
    let jit = new Js.Asm.Jit.JitCompiler(64 * 1024)
    let addr = jit.WriteCode(code)
    let func = Marshal.GetDelegateForFunctionPointer<CompiledFunc>(addr)
    func

/// Compile and run a quotation, returning the result
let compileAndRun (expr: Expr<int>) : int64 =
    let func = compileQuotation expr.Raw
    let result = func.Invoke()
    printfn "RESULT: %d" result
    printfn "=========================================="
    printfn ""
    result
