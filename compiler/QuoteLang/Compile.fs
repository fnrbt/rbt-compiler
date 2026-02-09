/// QuoteLang Compiler: F# quotation to IR compiler
/// Translates F# quotations (<@ ... @>) to imperative IR (HighLang)
module Js.QuoteLang.Compile

open System
open System.Reflection
open System.Collections.Generic
open Microsoft.FSharp.Quotations
open Microsoft.FSharp.Quotations.Patterns
open Microsoft.FSharp.Quotations.DerivedPatterns
open Microsoft.FSharp.Reflection
open Js.IR.Types
open Js.IR.StructLayout

/// Alias for HighLang to avoid conflicts with Quotations.Expr
module HL = Js.IR.HighLang

// ============================================================================
// Builtin Registry Integration
// ============================================================================

/// HashSet of registered builtin MethodInfos (uses reference equality)
/// This is populated by BuiltinRegistry when builtins are registered
let private registeredBuiltins = HashSet<MethodInfo>()

/// Check if a MethodInfo is a registered builtin
let isRegisteredBuiltin (mi: MethodInfo) : bool =
    registeredBuiltins.Contains(mi)

/// Register a MethodInfo as a builtin (called by BuiltinRegistry)
let registerBuiltinMethod (mi: MethodInfo) : unit =
    registeredBuiltins.Add(mi) |> ignore

// Markers are defined in QuoteLang.fs - compiler recognizes them by name

// ============================================================================
// Type tracking during compilation
// ============================================================================

/// Tracked type information for a variable
type TrackedType =
    | TInt64
    | TInt32
    | TInt8
    | TPtr                           // Untyped pointer
    | TStructPtr of StructLayout     // Pointer to struct
    | TArrayPtr of LayoutType        // Pointer to array elements (full type info)
    | TJsVal                         // JsVal discriminated union
    | THeapVal                       // HeapVal discriminated union

/// Type environment
type TypeEnv = Map<string, TrackedType>

/// Compilation context for tracking local functions
type CompileCtx = {
    TypeEnv: TypeEnv
    LocalFuncs: Set<string>  // Names of lifted local functions
    FuncFreeVars: Map<string, string list>  // Function name -> extra params (captured vars)
}

let emptyCtx = { TypeEnv = Map.empty; LocalFuncs = Set.empty; FuncFreeVars = Map.empty }

// ============================================================================
// Quotation to Expr with type tracking
// ============================================================================

/// Convert quotation to imperative expression with struct/array support
let rec quotationToImpTyped (env: TypeEnv) (expr: Expr) : HL.Expr * TrackedType * TypeEnv =
    match expr with
    | DerivedPatterns.Int32 n -> (HL.Lit (HL.LInt (int64 n)), TInt64, env)
    | DerivedPatterns.Int64 n -> (HL.Lit (HL.LInt n), TInt64, env)

    // Value patterns for literals and constants
    | Patterns.Value (obj, ty) ->
        match obj with
        | null when ty = typeof<unit> -> (HL.Lit(HL.LInt 0L), TInt64, env)
        | null -> (HL.Lit(HL.LInt 0L), TInt64, env)
        | :? int64 as n -> (HL.Lit(HL.LInt n), TInt64, env)
        | :? int32 as n -> (HL.Lit(HL.LInt (int64 n)), TInt32, env)
        | :? int as n -> (HL.Lit(HL.LInt (int64 n)), TInt32, env)
        | :? bool as b -> (HL.Lit(HL.LInt (if b then 1L else 0L)), TInt64, env)
        | :? char as c -> (HL.Lit(HL.LInt (int64 c)), TInt64, env)
        | :? string as s -> (HL.Lit(HL.LString s), TInt64, env)
        | :? unit -> (HL.Lit(HL.LInt 0L), TInt64, env)
        | _ -> failwithf "Unsupported value: %A (type: %s)" obj (ty.Name)

    | Var v ->
        let typ = Map.tryFind v.Name env |> Option.defaultValue TInt64
        (HL.Var v.Name, typ, env)

    // fromPtr<T>(ptr) - reinterpret pointer as struct
    | Call(None, mi, [ptrExpr]) when mi.Name = "fromPtr" ->
        let (ptrImp, _, env') = quotationToImpTyped env ptrExpr
        let structType = mi.GetGenericArguments().[0]
        let layout = getStructLayout structType
        // fromPtr is a no-op - just pass through the pointer with type info
        (ptrImp, TStructPtr layout, env')

    // fromPtrArray<T>(ptr, len) - reinterpret pointer as array
    | Call(None, mi, [ptrExpr; _lenExpr]) when mi.Name = "fromPtrArray" ->
        let (ptrImp, _, env') = quotationToImpTyped env ptrExpr
        let elemType = mi.GetGenericArguments().[0]
        let elemLayout = typeToLayout elemType
        (ptrImp, TArrayPtr elemLayout, env')

    // toPtr(value) - extract pointer from typed reference
    | Call(None, mi, [valueExpr]) when mi.Name = "toPtr" ->
        let (valueImp, _, env') = quotationToImpTyped env valueExpr
        (valueImp, TPtr, env')

    // load8/load32/load64 (nativeint address)
    | Call(None, mi, [ptrExpr]) when mi.Name = "load8" ->
        let (ptrImp, _, env') = quotationToImpTyped env ptrExpr
        (HL.Load(W8, ptrImp), TInt64, env')

    | Call(None, mi, [ptrExpr]) when mi.Name = "load32" ->
        let (ptrImp, _, env') = quotationToImpTyped env ptrExpr
        (HL.Load(W32, ptrImp), TInt64, env')

    | Call(None, mi, [ptrExpr]) when mi.Name = "load64" ->
        let (ptrImp, _, env') = quotationToImpTyped env ptrExpr
        (HL.Load(W64, ptrImp), TInt64, env')

    // load8i/load32i/load64i (int64 address)
    | Call(None, mi, [addrExpr]) when mi.Name = "load8i" ->
        let (addrImp, _, env') = quotationToImpTyped env addrExpr
        (HL.Load(W8, addrImp), TInt64, env')

    | Call(None, mi, [addrExpr]) when mi.Name = "load32i" ->
        let (addrImp, _, env') = quotationToImpTyped env addrExpr
        (HL.Load(W32, addrImp), TInt64, env')

    | Call(None, mi, [addrExpr]) when mi.Name = "load64i" ->
        let (addrImp, _, env') = quotationToImpTyped env addrExpr
        (HL.Load(W64, addrImp), TInt64, env')

    // Ignore - evaluate for side effects, return unit (0)
    | Call(None, mi, [arg]) when mi.Name = "Ignore" ->
        let (argImp, _, env') = quotationToImpTyped env arg
        // Evaluate arg for side effects, result is unit (0)
        (HL.Seq(argImp, HL.Lit(HL.LInt 0L)), TInt64, env')

    // store8/store32/store64
    | Call(None, mi, [ptrExpr; valueExpr]) when mi.Name = "store8" ->
        let (ptrImp, _, env') = quotationToImpTyped env ptrExpr
        let (valueImp, _, env'') = quotationToImpTyped env' valueExpr
        (HL.Store(W8, ptrImp, valueImp), TInt64, env'')

    | Call(None, mi, [ptrExpr; valueExpr]) when mi.Name = "store32" ->
        let (ptrImp, _, env') = quotationToImpTyped env ptrExpr
        let (valueImp, _, env'') = quotationToImpTyped env' valueExpr
        (HL.Store(W32, ptrImp, valueImp), TInt64, env'')

    | Call(None, mi, [ptrExpr; valueExpr]) when mi.Name = "store64" ->
        let (ptrImp, _, env') = quotationToImpTyped env ptrExpr
        let (valueImp, _, env'') = quotationToImpTyped env' valueExpr
        (HL.Store(W64, ptrImp, valueImp), TInt64, env'')

    // store8i/store32i/store64i (int64 address)
    | Call(None, mi, [addrExpr; valueExpr]) when mi.Name = "store8i" ->
        let (addrImp, _, env') = quotationToImpTyped env addrExpr
        let (valueImp, _, env'') = quotationToImpTyped env' valueExpr
        (HL.Store(W8, addrImp, valueImp), TInt64, env'')

    | Call(None, mi, [addrExpr; valueExpr]) when mi.Name = "store32i" ->
        let (addrImp, _, env') = quotationToImpTyped env addrExpr
        let (valueImp, _, env'') = quotationToImpTyped env' valueExpr
        (HL.Store(W32, addrImp, valueImp), TInt64, env'')

    | Call(None, mi, [addrExpr; valueExpr]) when mi.Name = "store64i" ->
        let (addrImp, _, env') = quotationToImpTyped env addrExpr
        let (valueImp, _, env'') = quotationToImpTyped env' valueExpr
        (HL.Store(W64, addrImp, valueImp), TInt64, env'')

    // memBarrier - memory fence for lock-free data structures
    | Call(None, mi, []) when mi.Name = "memBarrier" ->
        (HL.Intrinsic(MemBarrier, []), TInt64, env)

    // callIndirect1/2/3 - indirect function calls
    | Call(None, mi, [funcPtrExpr; arg1Expr]) when mi.Name = "callIndirect1" ->
        let (funcPtrImp, _, env') = quotationToImpTyped env funcPtrExpr
        let (arg1Imp, _, env'') = quotationToImpTyped env' arg1Expr
        (HL.CallIndirect(funcPtrImp, [arg1Imp]), TInt64, env'')

    | Call(None, mi, [funcPtrExpr; arg1Expr; arg2Expr]) when mi.Name = "callIndirect2" ->
        let (funcPtrImp, _, env') = quotationToImpTyped env funcPtrExpr
        let (arg1Imp, _, env'') = quotationToImpTyped env' arg1Expr
        let (arg2Imp, _, env''') = quotationToImpTyped env'' arg2Expr
        (HL.CallIndirect(funcPtrImp, [arg1Imp; arg2Imp]), TInt64, env''')

    | Call(None, mi, [funcPtrExpr; arg1Expr; arg2Expr; arg3Expr]) when mi.Name = "callIndirect3" ->
        let (funcPtrImp, _, env') = quotationToImpTyped env funcPtrExpr
        let (arg1Imp, _, env'') = quotationToImpTyped env' arg1Expr
        let (arg2Imp, _, env''') = quotationToImpTyped env'' arg2Expr
        let (arg3Imp, _, env'''') = quotationToImpTyped env''' arg3Expr
        (HL.CallIndirect(funcPtrImp, [arg1Imp; arg2Imp; arg3Imp]), TInt64, env'''')

    // sizeOf<T>
    | Call(None, mi, []) when mi.Name = "sizeOf" ->
        let elemType = mi.GetGenericArguments().[0]
        let layout = typeToLayout elemType
        let size = layoutSize layout
        (HL.Lit (HL.LInt (int64 size)), TInt64, env)

    // allocPtr() - get current heap allocation pointer
    | Call(None, mi, []) when mi.Name = "allocPtr" ->
        (HL.Builtin("AllocPtr", []), TInt64, env)

    // allocPtrSet(value) - set heap allocation pointer, return old value
    | Call(None, mi, [valueExpr]) when mi.Name = "allocPtrSet" ->
        let (valueImp, _, env') = quotationToImpTyped env valueExpr
        (HL.Builtin("AllocPtrSet", [valueImp]), TInt64, env')

    // heapBase() - get heap base register (R14)
    | Call(None, mi, []) when mi.Name = "heapBase" ->
        (HL.Builtin("HeapBase", []), TInt64, env)

    // Static property/module value access (e.g., Sizes.TrieLeaf)
    | PropertyGet(None, propInfo, []) ->
        // Try to evaluate at compile time
        let value = propInfo.GetValue(null)
        match value with
        | :? int64 as v -> (HL.Lit (HL.LInt v), TInt64, env)
        | :? int32 as v -> (HL.Lit (HL.LInt (int64 v)), TInt32, env)
        | :? int as v -> (HL.Lit (HL.LInt (int64 v)), TInt32, env)
        | _ -> failwithf "Unsupported static property type: %A = %A" propInfo.PropertyType value

    // Struct field access: obj.Field
    | PropertyGet(Some objExpr, propInfo, []) ->
        let (objImp, objType, env') = quotationToImpTyped env objExpr
        match objType with
        | TStructPtr layout ->
            // Known struct type - compute field offset
            let fieldName = propInfo.Name
            match findField layout fieldName with
            | Some field ->
                let fieldSize = layoutSize field.Type
                let loadWidth = match fieldSize with
                                | 1 -> W8
                                | 2 -> W32  // We don't have 16-bit load yet
                                | 4 -> W32
                                | 8 -> W64
                                | _ -> W64
                if field.Offset = 0 then
                    (HL.Load(loadWidth, objImp), TInt64, env')
                else
                    let ptrWithOffset = HL.Op(IAdd W64, [objImp; HL.Lit (HL.LInt (int64 field.Offset))])
                    (HL.Load(loadWidth, ptrWithOffset), TInt64, env')
            | None ->
                failwithf "Field '%s' not found in struct '%s'" fieldName layout.Name
        | _ ->
            // Fall back to record field access by index
            let fieldIdx =
                if propInfo.Name.StartsWith("Item") then
                    let numStr = propInfo.Name.Substring(4)
                    (int numStr) - 1
                else 0
            (HL.Builtin("FieldGet", [objImp; HL.Lit (HL.LInt (int64 fieldIdx))]), TInt64, env')

    // Array indexing: arr.[i]
    | Call(None, mi, [arrExpr; idxExpr]) when mi.Name = "GetArray" ->
        let (arrImp, arrType, env') = quotationToImpTyped env arrExpr
        let (idxImp, _, env'') = quotationToImpTyped env' idxExpr
        match arrType with
        | TArrayPtr elemLayout ->
            // Typed array - compute offset: ptr + idx * elemSize
            let elemSize = layoutSize elemLayout
            let loadWidth = match elemSize with
                            | 1 -> W8
                            | 4 -> W32
                            | 8 -> W64
                            | _ -> W64
            if elemSize = 1 then
                // No multiplication needed
                let addr = HL.Op(IAdd W64, [arrImp; idxImp])
                (HL.Load(loadWidth, addr), TInt64, env'')
            else
                // Multiply index by element size
                let scaledIdx = HL.Op(IMul W64, [idxImp; HL.Lit (HL.LInt (int64 elemSize))])
                let addr = HL.Op(IAdd W64, [arrImp; scaledIdx])
                (HL.Load(loadWidth, addr), TInt64, env'')
        | _ ->
            // Fall back to stack-allocated array access
            (HL.Builtin("ArrayGet", [arrImp; idxImp]), TInt64, env'')

    // Arithmetic: +, -, *, /
    | SpecificCall <@ (+) @> (_, _, [left; right]) ->
        let (leftImp, _, env') = quotationToImpTyped env left
        let (rightImp, _, env'') = quotationToImpTyped env' right
        (HL.Op(IAdd W64, [leftImp; rightImp]), TInt64, env'')

    | SpecificCall <@ (-) @> (_, _, [left; right]) ->
        let (leftImp, _, env') = quotationToImpTyped env left
        let (rightImp, _, env'') = quotationToImpTyped env' right
        (HL.Op(ISub W64, [leftImp; rightImp]), TInt64, env'')

    | SpecificCall <@ (*) @> (_, _, [left; right]) ->
        let (leftImp, _, env') = quotationToImpTyped env left
        let (rightImp, _, env'') = quotationToImpTyped env' right
        (HL.Op(IMul W64, [leftImp; rightImp]), TInt64, env'')

    | SpecificCall <@ (/) @> (_, _, [left; right]) ->
        let (leftImp, _, env') = quotationToImpTyped env left
        let (rightImp, _, env'') = quotationToImpTyped env' right
        (HL.Op(IDiv W64, [leftImp; rightImp]), TInt64, env'')

    | SpecificCall <@ (%) @> (_, _, [left; right]) ->
        let (leftImp, _, env') = quotationToImpTyped env left
        let (rightImp, _, env'') = quotationToImpTyped env' right
        (HL.Op(IRem W64, [leftImp; rightImp]), TInt64, env'')

    // Unary negation: -x becomes 0 - x
    | Call(None, mi, [arg]) when mi.Name = "op_UnaryNegation" ->
        let (argImp, _, env') = quotationToImpTyped env arg
        (HL.Op(ISub W64, [HL.Lit (HL.LInt 0L); argImp]), TInt64, env')

    // Comparisons
    | SpecificCall <@ (=) @> (_, _, [left; right]) ->
        let (leftImp, _, env') = quotationToImpTyped env left
        let (rightImp, _, env'') = quotationToImpTyped env' right
        (HL.Op(ICmp(W64, Eq), [leftImp; rightImp]), TInt64, env'')

    | SpecificCall <@ (<>) @> (_, _, [left; right]) ->
        let (leftImp, _, env') = quotationToImpTyped env left
        let (rightImp, _, env'') = quotationToImpTyped env' right
        (HL.Op(ICmp(W64, Ne), [leftImp; rightImp]), TInt64, env'')

    | SpecificCall <@ (<) @> (_, _, [left; right]) ->
        let (leftImp, _, env') = quotationToImpTyped env left
        let (rightImp, _, env'') = quotationToImpTyped env' right
        (HL.Op(ICmp(W64, Lt), [leftImp; rightImp]), TInt64, env'')

    | SpecificCall <@ (<=) @> (_, _, [left; right]) ->
        let (leftImp, _, env') = quotationToImpTyped env left
        let (rightImp, _, env'') = quotationToImpTyped env' right
        (HL.Op(ICmp(W64, Le), [leftImp; rightImp]), TInt64, env'')

    | SpecificCall <@ (>) @> (_, _, [left; right]) ->
        let (leftImp, _, env') = quotationToImpTyped env left
        let (rightImp, _, env'') = quotationToImpTyped env' right
        (HL.Op(ICmp(W64, Gt), [leftImp; rightImp]), TInt64, env'')

    | SpecificCall <@ (>=) @> (_, _, [left; right]) ->
        let (leftImp, _, env') = quotationToImpTyped env left
        let (rightImp, _, env'') = quotationToImpTyped env' right
        (HL.Op(ICmp(W64, Ge), [leftImp; rightImp]), TInt64, env'')

    // Bitwise operations
    | SpecificCall <@ (&&&) @> (_, _, [left; right]) ->
        let (leftImp, _, env') = quotationToImpTyped env left
        let (rightImp, _, env'') = quotationToImpTyped env' right
        (HL.Op(IAnd W64, [leftImp; rightImp]), TInt64, env'')

    | SpecificCall <@ (|||) @> (_, _, [left; right]) ->
        let (leftImp, _, env') = quotationToImpTyped env left
        let (rightImp, _, env'') = quotationToImpTyped env' right
        (HL.Op(IOr W64, [leftImp; rightImp]), TInt64, env'')

    | SpecificCall <@ (^^^) @> (_, _, [left; right]) ->
        let (leftImp, _, env') = quotationToImpTyped env left
        let (rightImp, _, env'') = quotationToImpTyped env' right
        (HL.Op(IXor W64, [leftImp; rightImp]), TInt64, env'')

    | SpecificCall <@ (<<<) @> (_, _, [left; right]) ->
        let (leftImp, _, env') = quotationToImpTyped env left
        let (rightImp, _, env'') = quotationToImpTyped env' right
        (HL.Op(IShl W64, [leftImp; rightImp]), TInt64, env'')

    | SpecificCall <@ (>>>) @> (_, _, [left; right]) ->
        let (leftImp, _, env') = quotationToImpTyped env left
        let (rightImp, _, env'') = quotationToImpTyped env' right
        (HL.Op(IShr W64, [leftImp; rightImp]), TInt64, env'')

    // Bitwise NOT (~~~)
    | SpecificCall <@ (~~~) @> (_, _, [arg]) ->
        let (argImp, _, env') = quotationToImpTyped env arg
        // Implement as XOR with -1 (all bits set)
        (HL.Op(IXor W64, [argImp; HL.Lit (HL.LInt -1L)]), TInt64, env')

    // ========================================================================
    // Conditional expressions (if-then-else, &&, ||)
    // ========================================================================

    // If-then-else as expression
    | IfThenElse(cond, thenExpr, elseExpr) ->
        let (condImp, _, env') = quotationToImpTyped env cond
        let (thenImp, thenType, env'') = quotationToImpTyped env' thenExpr
        let (elseImp, _, env''') = quotationToImpTyped env'' elseExpr
        // Case codegen normalizes both tagged (4/5) and C-booleans (0/1) via OR 4
        (HL.If(condImp, thenImp, elseImp), thenType, env''')

    // Boolean && (short-circuit AND) - F# compiles to IfThenElse but we can also match directly
    | SpecificCall <@ (&&) @> (_, _, [left; right]) ->
        let (leftImp, _, env') = quotationToImpTyped env left
        let (rightImp, _, env'') = quotationToImpTyped env' right
        // a && b = if a then b else false
        (HL.If(leftImp, rightImp, HL.Lit (HL.LInt 0L)), TInt64, env'')

    // Boolean || (short-circuit OR)
    | SpecificCall <@ (||) @> (_, _, [left; right]) ->
        let (leftImp, _, env') = quotationToImpTyped env left
        let (rightImp, _, env'') = quotationToImpTyped env' right
        // a || b = if a then true (1) else b
        (HL.If(leftImp, HL.Lit (HL.LInt 1L), rightImp), TInt64, env'')

    // Boolean not
    | SpecificCall <@ not @> (_, _, [arg]) ->
        let (argImp, _, env') = quotationToImpTyped env arg
        // not x = x == 0 (comparing to 0 gives 1 if false, 0 if true... wait that's backwards)
        // not x = 1 - x (for boolean 0/1 values)
        (HL.Op(ISub W64, [HL.Lit (HL.LInt 1L); argImp]), TInt64, env')

    // ========================================================================
    // Pipe operator and type conversions
    // ========================================================================

    // |> (pipe right): x |> f = f x
    | Call(None, mi, [arg; func]) when mi.Name = "op_PipeRight" ->
        // Apply the function to the argument
        match func with
        | Lambda(param, body) ->
            // Check if body uses the parameter
            let usesParam = body.GetFreeVars() |> Seq.exists (fun v -> v = param)
            if usesParam then
                // Normal case: substitute argument for parameter in body
                let substituted = body.Substitute(fun v -> if v = param then Some arg else None)
                quotationToImpTyped env substituted
            else
                // Body doesn't use param (e.g., ignore) - evaluate arg for side effects, then body
                let (argImp, _, env') = quotationToImpTyped env arg
                let (bodyImp, bodyType, env'') = quotationToImpTyped env' body
                (HL.Seq(argImp, bodyImp), bodyType, env'')
        | _ ->
            // Non-lambda function - compile arg and func, then use CallIndirect
            let (argImp, argType, env') = quotationToImpTyped env arg
            let (funcImp, _, env'') = quotationToImpTyped env' func
            (HL.CallIndirect(funcImp, [argImp]), TInt64, env'')

    // int64: 'T -> int64 (type conversion)
    | Call(None, mi, [arg]) when mi.Name = "ToInt64" || (mi.Name = "op_Explicit" && mi.ReturnType = typeof<int64>) ->
        let (argImp, argType, env') = quotationToImpTyped env arg
        // If arg is int32, sign-extend by shifting left then right (arithmetic)
        // Or we can just use the value as-is since Load W32 already sign-extends
        match argType with
        | TInt32 ->
            // Sign extend 32-bit to 64-bit: (x << 32) >> 32 (arithmetic shift)
            let shifted = HL.Op(IShl W64, [argImp; HL.Lit (HL.LInt 32L)])
            let extended = HL.Op(IShr W64, [shifted; HL.Lit (HL.LInt 32L)])
            (extended, TInt64, env')
        | TInt8 ->
            // Sign extend 8-bit to 64-bit: (x << 56) >> 56
            let shifted = HL.Op(IShl W64, [argImp; HL.Lit (HL.LInt 56L)])
            let extended = HL.Op(IShr W64, [shifted; HL.Lit (HL.LInt 56L)])
            (extended, TInt64, env')
        | _ -> (argImp, TInt64, env')  // Already 64-bit or unknown

    // int32: 'T -> int32 (type conversion)
    | Call(None, mi, [arg]) when mi.Name = "ToInt32" || mi.Name = "ToInt" ->
        let (argImp, argType, env') = quotationToImpTyped env arg
        // Truncate to 32 bits by masking with 0xFFFFFFFF
        (HL.Op(IAnd W64, [argImp; HL.Lit (HL.LInt 0xFFFFFFFFL)]), TInt32, env')

    // ========================================================================
    // Typed pointer functions (from TypedPtr module)
    // ========================================================================

    // deref: Ptr<'T> -> 'T (load through typed pointer)
    // Also matches: !*p (op_TwiddleBangMultiply)
    | Call(None, mi, [ptrExpr]) when mi.Name = "deref" || mi.Name = "op_TwiddleBangMultiply" ->
        let (ptrImp, ptrType, env') = quotationToImpTyped env ptrExpr
        // Get element type from generic arg of Ptr<'T>
        let elemType = mi.GetGenericArguments().[0]
        let elemLayout = typeToLayout elemType
        let elemSize = layoutSize elemLayout
        let loadWidth = match elemSize with
                        | 1 -> W8
                        | 4 -> W32
                        | 8 -> W64
                        | _ -> W64
        let resultType = match elemSize with
                         | 1 -> TInt8
                         | 4 -> TInt32
                         | _ -> TInt64
        (HL.Load(loadWidth, ptrImp), resultType, env')

    // fieldPtr: ('T -> 'F) -> Ptr<'T> -> Ptr<'F> (get pointer to struct field)
    // Also matches: p .*-> (fun x -> x.Field) (op_DotMultiplyMinusGreater)
    | Call(None, mi, [fieldLambda; ptrExpr]) when mi.Name = "fieldPtr" ->
        let (ptrImp, ptrType, env') = quotationToImpTyped env ptrExpr
        // Extract field name from lambda
        let fieldName, fieldType =
            match fieldLambda with
            | Lambda(_, PropertyGet(_, pi, _)) -> pi.Name, pi.PropertyType
            | Lambda(_, FieldGet(_, fi)) -> fi.Name, fi.FieldType
            | _ -> failwithf "Expected field access lambda, got: %A" fieldLambda
        // Get struct type from first generic arg
        let structType = mi.GetGenericArguments().[0]
        let structLayout = getStructLayout structType
        match findField structLayout fieldName with
        | Some field ->
            let offset = field.Offset
            let ptr = if offset = 0 then ptrImp
                      else HL.Op(IAdd W64, [ptrImp; HL.Lit (HL.LInt (int64 offset))])
            // Result type is pointer to field type
            let resultType = match field.Type with
                             | Struct s -> TStructPtr s
                             | _ -> TPtr
            (ptr, resultType, env')
        | None -> failwithf "Field '%s' not found in struct '%s'" fieldName structLayout.Name

    // p .*-> f (infix operator version - args are swapped)
    | Call(None, mi, [ptrExpr; fieldLambda]) when mi.Name = "op_DotMultiplyMinusGreater" ->
        let (ptrImp, ptrType, env') = quotationToImpTyped env ptrExpr
        // Extract field name from lambda
        let fieldName, fieldType =
            match fieldLambda with
            | Lambda(_, PropertyGet(_, pi, _)) -> pi.Name, pi.PropertyType
            | Lambda(_, FieldGet(_, fi)) -> fi.Name, fi.FieldType
            | _ -> failwithf "Expected field access lambda, got: %A" fieldLambda
        // Get struct type from first generic arg
        let structType = mi.GetGenericArguments().[0]
        let structLayout = getStructLayout structType
        match findField structLayout fieldName with
        | Some field ->
            let offset = field.Offset
            let ptr = if offset = 0 then ptrImp
                      else HL.Op(IAdd W64, [ptrImp; HL.Lit (HL.LInt (int64 offset))])
            // Result type is pointer to field type
            let resultType = match field.Type with
                             | Struct s -> TStructPtr s
                             | _ -> TPtr
            (ptr, resultType, env')
        | None -> failwithf "Field '%s' not found in struct '%s'" fieldName structLayout.Name

    // elemPtr: Arr<'T> -> int64 -> Ptr<'T> (get pointer to array element)
    // Also matches: arr .@. i (op_DotAtDot)
    | Call(None, mi, [arrExpr; idxExpr]) when mi.Name = "elemPtr" || mi.Name = "op_DotAtDot" ->
        let (arrImp, arrType, env') = quotationToImpTyped env arrExpr
        let (idxImp, _, env'') = quotationToImpTyped env' idxExpr
        // Get element type from generic arg of Arr<'T>
        let elemType = mi.GetGenericArguments().[0]
        let elemLayout = typeToLayout elemType
        let elemSize = layoutSize elemLayout
        // Compute address: base + idx * elemSize
        let addr = if elemSize = 1 then
                       HL.Op(IAdd W64, [arrImp; idxImp])
                   else
                       let scaledIdx = HL.Op(IMul W64, [idxImp; HL.Lit (HL.LInt (int64 elemSize))])
                       HL.Op(IAdd W64, [arrImp; scaledIdx])
        // Result is typed pointer
        let resultType = match elemLayout with
                         | Struct s -> TStructPtr s
                         | _ -> TPtr
        (addr, resultType, env'')

    // ptrAdd: int64 -> Ptr<'T> -> Ptr<'T> (pointer arithmetic, offset in bytes)
    | Call(None, mi, [offsetExpr; ptrExpr]) when mi.Name = "ptrAdd" ->
        let (ptrImp, ptrType, env') = quotationToImpTyped env ptrExpr
        let (offsetImp, _, env'') = quotationToImpTyped env' offsetExpr
        let addr = HL.Op(IAdd W64, [ptrImp; offsetImp])
        (addr, ptrType, env'')  // Preserve pointer type

    // p .+. offset (op_DotPlusDot)
    | Call(None, mi, [ptrExpr; offsetExpr]) when mi.Name = "op_DotPlusDot" ->
        let (ptrImp, ptrType, env') = quotationToImpTyped env ptrExpr
        let (offsetImp, _, env'') = quotationToImpTyped env' offsetExpr
        let addr = HL.Op(IAdd W64, [ptrImp; offsetImp])
        (addr, ptrType, env'')

    // ptr<'T>(addr) - create typed pointer from raw address
    | Call(None, mi, [addrExpr]) when mi.Name = "ptr" ->
        let (addrImp, _, env') = quotationToImpTyped env addrExpr
        let elemType = mi.GetGenericArguments().[0]
        let elemLayout = typeToLayout elemType
        let resultType = match elemLayout with
                         | Struct s -> TStructPtr s
                         | _ -> TPtr
        (addrImp, resultType, env')

    // arr<'T>(base, len) - create typed array from base + length
    | Call(None, mi, [baseExpr; _lenExpr]) when mi.Name = "arr" ->
        let (baseImp, _, env') = quotationToImpTyped env baseExpr
        let elemType = mi.GetGenericArguments().[0]
        let elemLayout = typeToLayout elemType
        (baseImp, TArrayPtr elemLayout, env')

    // raw(ptr) - extract raw address from typed pointer
    | Call(None, mi, [ptrExpr]) when mi.Name = "raw" ->
        let (ptrImp, _, env') = quotationToImpTyped env ptrExpr
        (ptrImp, TInt64, env')

    // cast<'U>(ptr) - cast pointer type
    | Call(None, mi, [ptrExpr]) when mi.Name = "cast" ->
        let (ptrImp, _, env') = quotationToImpTyped env ptrExpr
        let targetType = mi.GetGenericArguments().[0]  // First generic arg is target type
        let targetLayout = typeToLayout targetType
        let resultType = match targetLayout with
                         | Struct s -> TStructPtr s
                         | _ -> TPtr
        (ptrImp, resultType, env')

    // basePtr(arr) - get base pointer from array
    | Call(None, mi, [arrExpr]) when mi.Name = "basePtr" ->
        let (arrImp, arrType, env') = quotationToImpTyped env arrExpr
        let elemType = mi.GetGenericArguments().[0]
        let elemLayout = typeToLayout elemType
        let resultType = match elemLayout with
                         | Struct s -> TStructPtr s
                         | _ -> TPtr
        (arrImp, resultType, env')

    // arrLen(arr) - get array length
    | Call(None, mi, [arrExpr]) when mi.Name = "arrLen" ->
        let (arrImp, _, env') = quotationToImpTyped env arrExpr
        // For Arr struct, length is second field (offset 8)
        let lenAddr = HL.Op(IAdd W64, [arrImp; HL.Lit (HL.LInt 8L)])
        (HL.Load(W64, lenAddr), TInt64, env')

    // sizeOf<'T>() - compile-time size
    | Call(None, mi, []) when mi.Name = "sizeOf" ->
        let elemType = mi.GetGenericArguments().[0]
        let elemLayout = typeToLayout elemType
        let size = layoutSize elemLayout
        (HL.Lit (HL.LInt (int64 size)), TInt64, env)

    // ========================================================================
    // JsVal/HeapVal discriminator intrinsics
    // ========================================================================

    // jsVal: int64 -> JsVal (discriminate by 3 low tag bits)
    | Call(None, mi, [arg]) when mi.Name = "jsVal" && mi.DeclaringType.Name = "JsTypes" ->
        let (argImp, _, env') = quotationToImpTyped env arg
        // The discriminator returns the raw value - pattern matching extracts the DU case
        (argImp, TJsVal, env')

    // heapVal: int64 -> HeapVal (discriminate by header tag byte)
    | Call(None, mi, [arg]) when mi.Name = "heapVal" && mi.DeclaringType.Name = "JsTypes" ->
        let (argImp, _, env') = quotationToImpTyped env arg
        // The discriminator returns the raw pointer - pattern matching extracts the DU case
        (argImp, THeapVal, env')

    // toRaw: JsVal -> int64 (convert DU back to raw)
    | Call(None, mi, [arg]) when mi.Name = "toRaw" && mi.DeclaringType.Name = "JsTypes" ->
        let (argImp, _, env') = quotationToImpTyped env arg
        (argImp, TInt64, env')

    // ========================================================================
    // Builtin call recognition (MethodInfo-based)
    // ========================================================================

    // Check if this is a call to a registered builtin marker function
    | Call(None, mi, args) when isRegisteredBuiltin mi ->
        let compiledArgs = args |> List.map (fun a ->
            let (imp, _, _) = quotationToImpTyped env a
            imp)
        (HL.Builtin(mi.Name, compiledArgs), TInt64, env)

    // UnionCaseTest - for pattern matching on DUs
    // Returns comparison result (used in If condition)
    | UnionCaseTest(target, unionCase) ->
        let (targetImp, _, _) = quotationToImpTyped env target
        // JsVal tag constants: Heap=0, Smi=1, Null=2, Undefined=3, False=4, True=5
        // HeapVal tag constants (header byte): Number=0, String=1, Object=2, Function=3, Array=4
        match unionCase.Name with
        | "Null" ->
            let tagExpr = HL.Op(IAnd W64, [targetImp; HL.Lit (HL.LInt Tag.Mask)])
            (HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt Tag.Null)]), TInt64, env)
        | "Undefined" ->
            let tagExpr = HL.Op(IAnd W64, [targetImp; HL.Lit (HL.LInt Tag.Mask)])
            (HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt Tag.Undefined)]), TInt64, env)
        | "Bool" ->
            // Bool is 100 or 101, so (tag &&& 6) = 4
            let tagExpr = HL.Op(IAnd W64, [targetImp; HL.Lit (HL.LInt Tag.Mask)])
            let maskedTag = HL.Op(IAnd W64, [tagExpr; HL.Lit (HL.LInt (Tag.False ||| Tag.True))])
            (HL.Op(ICmp(W64, Eq), [maskedTag; HL.Lit (HL.LInt Tag.False)]), TInt64, env)
        | "Smi" ->
            let tagExpr = HL.Op(IAnd W64, [targetImp; HL.Lit (HL.LInt Tag.Mask)])
            (HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt Tag.Smi)]), TInt64, env)
        | "Heap" ->
            // Heap is tag = 0 and value != 0
            let tagExpr = HL.Op(IAnd W64, [targetImp; HL.Lit (HL.LInt Tag.Mask)])
            let isTagZero = HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt Tag.Heap)])
            (isTagZero, TInt64, env)
        // HeapVal cases (header byte)
        | "Number" ->
            let loadTag = HL.Load(W8, targetImp)
            (HL.Op(ICmp(W64, Eq), [loadTag; HL.Lit (HL.LInt HeapTag.Number)]), TInt64, env)
        | "String" ->
            let loadTag = HL.Load(W8, targetImp)
            (HL.Op(ICmp(W64, Eq), [loadTag; HL.Lit (HL.LInt HeapTag.String)]), TInt64, env)
        | "Object" ->
            let loadTag = HL.Load(W8, targetImp)
            (HL.Op(ICmp(W64, Eq), [loadTag; HL.Lit (HL.LInt HeapTag.Object)]), TInt64, env)
        | "Function" ->
            let loadTag = HL.Load(W8, targetImp)
            (HL.Op(ICmp(W64, Eq), [loadTag; HL.Lit (HL.LInt HeapTag.Function)]), TInt64, env)
        | "Array" ->
            let loadTag = HL.Load(W8, targetImp)
            (HL.Op(ICmp(W64, Eq), [loadTag; HL.Lit (HL.LInt HeapTag.Array)]), TInt64, env)
        | other -> failwithf "Unsupported union case: %s" other

    // ========================================================================
    // TypedPtr Accessor Module Functions
    // F# quotations capture inline functions as calls, so we need explicit handlers
    // ========================================================================

    // JsObject.header: int64 -> Ptr<JsObjectHeader>
    | Call(None, mi, [addrExpr]) when mi.Name = "header" && mi.DeclaringType.Name = "JsObject" ->
        let (addrImp, _, env') = quotationToImpTyped env addrExpr
        (addrImp, TStructPtr (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsObjectHeader>), env')

    // JsObject.slots: Ptr<JsObjectHeader> -> int64 -> Arr<JsObjectSlot>
    | Call(None, mi, [hdrExpr; nExpr]) when mi.Name = "slots" && mi.DeclaringType.Name = "JsObject" ->
        let (hdrImp, _, env') = quotationToImpTyped env hdrExpr
        let (_, _, env'') = quotationToImpTyped env' nExpr  // n is for type info only
        let slotsAddr = HL.Op(IAdd W64, [hdrImp; HL.Lit (HL.LInt 4L)])  // ObjectHeader = 4 bytes
        (slotsAddr, TArrayPtr (Struct (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsObjectSlot>)), env'')

    // JsObject.shapeId: Ptr<JsObjectHeader> -> int32
    | Call(None, mi, [hdrExpr]) when mi.Name = "shapeId" && mi.DeclaringType.Name = "JsObject" ->
        let (hdrImp, _, env') = quotationToImpTyped env hdrExpr
        (HL.Load(W32, hdrImp), TInt32, env')  // ShapeId is at offset 0

    // JsArray.header: int64 -> Ptr<JsArrayHeader>
    | Call(None, mi, [addrExpr]) when mi.Name = "header" && mi.DeclaringType.Name = "JsArray" ->
        let (addrImp, _, env') = quotationToImpTyped env addrExpr
        (addrImp, TStructPtr (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsArrayHeader>), env')

    // JsArray.elems: Ptr<JsArrayHeader> -> Arr<JsArrayElem>
    | Call(None, mi, [hdrExpr]) when mi.Name = "elems" && mi.DeclaringType.Name = "JsArray" ->
        let (hdrImp, _, env') = quotationToImpTyped env hdrExpr
        // Elements start after 8-byte header (tag:4 + length:4)
        let elemsAddr = HL.Op(IAdd W64, [hdrImp; HL.Lit (HL.LInt 8L)])
        (elemsAddr, TArrayPtr (Struct (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsArrayElem>)), env')

    // JsArray.elemsN: Ptr<JsArrayHeader> -> int64 -> Arr<JsArrayElem>
    | Call(None, mi, [hdrExpr; _nExpr]) when mi.Name = "elemsN" && mi.DeclaringType.Name = "JsArray" ->
        let (hdrImp, _, env') = quotationToImpTyped env hdrExpr
        let elemsAddr = HL.Op(IAdd W64, [hdrImp; HL.Lit (HL.LInt 8L)])
        (elemsAddr, TArrayPtr (Struct (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsArrayElem>)), env')

    // JsArray.tag: Ptr<JsArrayHeader> -> int32
    | Call(None, mi, [hdrExpr]) when mi.Name = "tag" && mi.DeclaringType.Name = "JsArray" ->
        let (hdrImp, _, env') = quotationToImpTyped env hdrExpr
        (HL.Load(W32, hdrImp), TInt32, env')  // Tag is at offset 0

    // JsArray.length: Ptr<JsArrayHeader> -> int32
    | Call(None, mi, [hdrExpr]) when mi.Name = "length" && mi.DeclaringType.Name = "JsArray" ->
        let (hdrImp, _, env') = quotationToImpTyped env hdrExpr
        let lenAddr = HL.Op(IAdd W64, [hdrImp; HL.Lit (HL.LInt 4L)])  // Length at offset 4
        (HL.Load(W32, lenAddr), TInt32, env')

    // JsArray.setLength: Ptr<JsArrayHeader> -> int32 -> unit
    | Call(None, mi, [hdrExpr; lenExpr]) when mi.Name = "setLength" && mi.DeclaringType.Name = "JsArray" ->
        let (hdrImp, _, env') = quotationToImpTyped env hdrExpr
        let (lenImp, _, env'') = quotationToImpTyped env' lenExpr
        let lenAddr = HL.Op(IAdd W64, [hdrImp; HL.Lit (HL.LInt 4L)])
        (HL.Store(W32, lenAddr, lenImp), TInt64, env'')

    // JsString.header: int64 -> Ptr<JsStringHeader>
    | Call(None, mi, [addrExpr]) when mi.Name = "header" && mi.DeclaringType.Name = "JsString" ->
        let (addrImp, _, env') = quotationToImpTyped env addrExpr
        (addrImp, TStructPtr (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsStringHeader>), env')

    // JsString.chars: Ptr<JsStringHeader> -> Arr<JsStringChar>
    | Call(None, mi, [hdrExpr]) when mi.Name = "chars" && mi.DeclaringType.Name = "JsString" ->
        let (hdrImp, _, env') = quotationToImpTyped env hdrExpr
        let charsAddr = HL.Op(IAdd W64, [hdrImp; HL.Lit (HL.LInt 8L)])  // StringHeader = 8 bytes
        (charsAddr, TArrayPtr (Struct (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsStringChar>)), env')

    // JsString.charsN: Ptr<JsStringHeader> -> int64 -> Arr<JsStringChar>
    | Call(None, mi, [hdrExpr; _nExpr]) when mi.Name = "charsN" && mi.DeclaringType.Name = "JsString" ->
        let (hdrImp, _, env') = quotationToImpTyped env hdrExpr
        let charsAddr = HL.Op(IAdd W64, [hdrImp; HL.Lit (HL.LInt 8L)])
        (charsAddr, TArrayPtr (Struct (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsStringChar>)), env')

    // JsString.tag: Ptr<JsStringHeader> -> int32
    | Call(None, mi, [hdrExpr]) when mi.Name = "tag" && mi.DeclaringType.Name = "JsString" ->
        let (hdrImp, _, env') = quotationToImpTyped env hdrExpr
        (HL.Load(W32, hdrImp), TInt32, env')

    // JsString.length: Ptr<JsStringHeader> -> int32
    | Call(None, mi, [hdrExpr]) when mi.Name = "length" && mi.DeclaringType.Name = "JsString" ->
        let (hdrImp, _, env') = quotationToImpTyped env hdrExpr
        let lenAddr = HL.Op(IAdd W64, [hdrImp; HL.Lit (HL.LInt 4L)])
        (HL.Load(W32, lenAddr), TInt32, env')

    // JsNumber.header: int64 -> Ptr<JsNumberHeader>
    | Call(None, mi, [addrExpr]) when mi.Name = "header" && mi.DeclaringType.Name = "JsNumber" ->
        let (addrImp, _, env') = quotationToImpTyped env addrExpr
        (addrImp, TStructPtr (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsNumberHeader>), env')

    // JsNumber.valuePtr: Ptr<JsNumberHeader> -> Ptr<JsNumberValue>
    | Call(None, mi, [hdrExpr]) when mi.Name = "valuePtr" && mi.DeclaringType.Name = "JsNumber" ->
        let (hdrImp, _, env') = quotationToImpTyped env hdrExpr
        let valAddr = HL.Op(IAdd W64, [hdrImp; HL.Lit (HL.LInt 8L)])  // NumberHeader = 8 bytes
        (valAddr, TStructPtr (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsNumberValue>), env')

    // JsNumber.bits: Ptr<JsNumberHeader> -> int64
    | Call(None, mi, [hdrExpr]) when mi.Name = "bits" && mi.DeclaringType.Name = "JsNumber" ->
        let (hdrImp, _, env') = quotationToImpTyped env hdrExpr
        let bitsAddr = HL.Op(IAdd W64, [hdrImp; HL.Lit (HL.LInt 8L)])
        (HL.Load(W64, bitsAddr), TInt64, env')

    // JsNumber.setBits: Ptr<JsNumberHeader> -> int64 -> unit
    | Call(None, mi, [hdrExpr; bitsExpr]) when mi.Name = "setBits" && mi.DeclaringType.Name = "JsNumber" ->
        let (hdrImp, _, env') = quotationToImpTyped env hdrExpr
        let (bitsImp, _, env'') = quotationToImpTyped env' bitsExpr
        let bitsAddr = HL.Op(IAdd W64, [hdrImp; HL.Lit (HL.LInt 8L)])
        (HL.Store(W64, bitsAddr, bitsImp), TInt64, env'')

    // ========================================================================
    // Let expressions (for struct temporaries from deref)
    // ========================================================================

    // Special case: Let(v, deref(ptr), FieldGet(v, field)) -> load from ptr+offset
    // This handles F#'s pattern of copying structs before field access
    | Let(var, value, FieldGet(Some(Var v), fi)) when v = var ->
        // Check if value is a deref or pipe-to-deref expression
        let rec extractDerefPtr expr =
            match expr with
            // Direct deref call
            | Call(None, mi, [ptrExpr]) when mi.Name = "deref" ->
                Some (ptrExpr, mi.GetGenericArguments().[0])
            // Piped: ptr |> deref
            | Call(None, mi, [ptrExpr; Lambda(_, Call(None, derefMi, _))])
                when mi.Name = "op_PipeRight" && derefMi.Name = "deref" ->
                Some (ptrExpr, derefMi.GetGenericArguments().[0])
            | _ -> None
        match extractDerefPtr value with
        | Some (ptrExpr, structType) ->
            let (ptrImp, _, env') = quotationToImpTyped env ptrExpr
            let structLayout = getStructLayout structType
            match findField structLayout fi.Name with
            | Some field ->
                let addr = if field.Offset = 0 then ptrImp
                           else HL.Op(IAdd W64, [ptrImp; HL.Lit (HL.LInt (int64 field.Offset))])
                let fieldSize = layoutSize field.Type
                let loadWidth = match fieldSize with
                                | 1 -> W8
                                | 4 -> W32
                                | 8 -> W64
                                | _ -> W64
                let resultType = match fieldSize with
                                 | 1 -> TInt8
                                 | 4 -> TInt32
                                 | _ -> TInt64
                (HL.Load(loadWidth, addr), resultType, env')
            | None -> failwithf "Field '%s' not found in struct '%s'" fi.Name structLayout.Name
        | None ->
            // Not a deref, compile normally with general Let handler
            let (valueImp, valueType, env') = quotationToImpTyped env value
            let env'' = Map.add var.Name valueType env'
            let bodyExpr = Expr.FieldGet(Expr.Var var, fi)
            let (bodyImp, bodyType, env''') = quotationToImpTyped env'' bodyExpr
            (HL.Let([var.Name], valueImp, bodyImp), bodyType, env''')

    // General Let expression handler
    | Let(var, value, body) ->
        let (valueImp, valueType, env') = quotationToImpTyped env value
        let env'' = Map.add var.Name valueType env'
        let (bodyImp, bodyType, env''') = quotationToImpTyped env'' body
        (HL.Let([var.Name], valueImp, bodyImp), bodyType, env''')

    // FieldGet on a struct variable - load from the struct's address + field offset
    // This handles accessing fields on struct values stored in variables
    | FieldGet(Some(Var v), fi) ->
        match Map.tryFind v.Name env with
        | Some (TStructPtr structLayout) ->
            match findField structLayout fi.Name with
            | Some field ->
                let varRef = HL.Var v.Name
                let addr = if field.Offset = 0 then varRef
                           else HL.Op(IAdd W64, [varRef; HL.Lit (HL.LInt (int64 field.Offset))])
                let fieldSize = layoutSize field.Type
                let loadWidth = match fieldSize with
                                | 1 -> W8
                                | 4 -> W32
                                | 8 -> W64
                                | _ -> W64
                let resultType = match fieldSize with
                                 | 1 -> TInt8
                                 | 4 -> TInt32
                                 | _ -> TInt64
                (HL.Load(loadWidth, addr), resultType, env)
            | None -> failwithf "Field '%s' not found in struct '%s'" fi.Name structLayout.Name
        | _ ->
            // Variable not a struct pointer - just load the field value
            // This happens when the struct is stored as a value
            let varRef = HL.Var v.Name
            (varRef, TInt64, env)

    // ========================================================================
    // High-level JsVal helpers (inline compilation)
    // ========================================================================

    // mkSmi: int64 -> int64 = (n << 3) | 1
    | Call(None, mi, [arg]) when mi.Name = "mkSmi" ->
        let (argImp, _, env') = quotationToImpTyped env arg
        let shifted = HL.Op(IShl W64, [argImp; HL.Lit (HL.LInt 3L)])
        (HL.Op(IOr W64, [shifted; HL.Lit (HL.LInt 1L)]), TInt64, env')

    // decodeSmi: int64 -> int64 = v >>> 3 (arithmetic right shift)
    | Call(None, mi, [arg]) when mi.Name = "decodeSmi" ->
        let (argImp, _, env') = quotationToImpTyped env arg
        (HL.Op(IShr W64, [argImp; HL.Lit (HL.LInt 3L)]), TInt64, env')

    // toAbsolute: int64 -> int64 = offset + heapBase
    | Call(None, mi, [arg]) when mi.Name = "toAbsolute" ->
        let (argImp, _, env') = quotationToImpTyped env arg
        (HL.Op(IAdd W64, [argImp; HL.Builtin("HeapBase", [])]), TInt64, env')

    // toOffset: int64 -> int64 = absPtr - heapBase
    | Call(None, mi, [arg]) when mi.Name = "toOffset" ->
        let (argImp, _, env') = quotationToImpTyped env arg
        (HL.Op(ISub W64, [argImp; HL.Builtin("HeapBase", [])]), TInt64, env')

    // signExtend32: int64 -> int64 = (x << 32) >> 32
    | Call(None, mi, [arg]) when mi.Name = "signExtend32" ->
        let (argImp, _, env') = quotationToImpTyped env arg
        let shifted = HL.Op(IShl W64, [argImp; HL.Lit (HL.LInt 32L)])
        (HL.Op(IShr W64, [shifted; HL.Lit (HL.LInt 32L)]), TInt64, env')

    // inRange: int64 -> int64 -> int64 -> int64 = (value >= lo && value < hi) ? 1 : 0
    | Call(None, mi, [valueExpr; loExpr; hiExpr]) when mi.Name = "inRange" ->
        let (valueImp, _, env') = quotationToImpTyped env valueExpr
        let (loImp, _, env'') = quotationToImpTyped env' loExpr
        let (hiImp, _, env''') = quotationToImpTyped env'' hiExpr
        let geLo = HL.Op(ICmp(W64, Ge), [valueImp; loImp])
        let ltHi = HL.Op(ICmp(W64, Lt), [valueImp; hiImp])
        (HL.Op(IAnd W64, [geLo; ltHi]), TInt64, env''')

    // ========================================================================
    // Str module: high-level string operations
    // ========================================================================

    // Str.open_: int64 → int64 (heap offset → absolute pointer)
    | Call(None, mi, [arg]) when mi.Name = "open_" && mi.DeclaringType.Name = "Str" ->
        let (argImp, _, env') = quotationToImpTyped env arg
        (HL.Op(IAdd W64, [argImp; HL.Builtin("HeapBase", [])]), TInt64, env')

    // Str.length: int64 → int64 (upper 16 bits of header at offset 0)
    | Call(None, mi, [arg]) when mi.Name = "length" && mi.DeclaringType.Name = "Str" ->
        let (argImp, _, env') = quotationToImpTyped env arg
        (HL.Op(IShrU W64, [HL.Load(W32, argImp); HL.Lit (HL.LInt 16L)]), TInt64, env')

    // Str.get: int64 → int64 → int64 (load8 at offset 4 + i)
    | Call(None, mi, [sExpr; iExpr]) when mi.Name = "get" && mi.DeclaringType.Name = "Str" ->
        let (sImp, _, env') = quotationToImpTyped env sExpr
        let (iImp, _, env'') = quotationToImpTyped env' iExpr
        let addr = HL.Op(IAdd W64, [sImp; HL.Op(IAdd W64, [HL.Lit (HL.LInt 4L); iImp])])
        (HL.Load(W8, addr), TInt64, env'')

    // Str.set: int64 → int64 → int64 → unit (store8 at offset 4 + i)
    | Call(None, mi, [sExpr; iExpr; chExpr]) when mi.Name = "set" && mi.DeclaringType.Name = "Str" ->
        let (sImp, _, env') = quotationToImpTyped env sExpr
        let (iImp, _, env'') = quotationToImpTyped env' iExpr
        let (chImp, _, env''') = quotationToImpTyped env'' chExpr
        let addr = HL.Op(IAdd W64, [sImp; HL.Op(IAdd W64, [HL.Lit (HL.LInt 4L); iImp])])
        (HL.Store(W8, addr, chImp), TInt64, env''')

    // Str.create: int64 → int64 (alloc + write uniform header, return absolute ptr)
    | Call(None, mi, [lenExpr]) when mi.Name = "create" && mi.DeclaringType.Name = "Str" ->
        let (lenImp, _, env') = quotationToImpTyped env lenExpr
        let v = "__str_alloc"
        // header = tag(1) | (len << 16)
        let header = HL.Op(IOr W64, [HL.Lit (HL.LInt 1L); HL.Op(IShl W64, [lenImp; HL.Lit (HL.LInt 16L)])])
        (HL.Let([v], HL.Builtin("AllocPtr", []),
            HL.Seq(HL.Store(W32, HL.Var v, header),
                HL.Var v)), TInt64, env')

    // Str.finish: int64 → int64 (read len from uniform header, align(4+len), bump alloc, return offset)
    | Call(None, mi, [sExpr]) when mi.Name = "finish" && mi.DeclaringType.Name = "Str" ->
        let (sImp, _, env') = quotationToImpTyped env sExpr
        // len = load32(s) >>> 16; total = 4 + len; aligned = (total+7) & ~7; allocPtrSet(s+aligned); s - heapBase
        let len = HL.Op(IShrU W64, [HL.Load(W32, sImp); HL.Lit (HL.LInt 16L)])
        let total = HL.Op(IAdd W64, [HL.Lit (HL.LInt 4L); len])
        let aligned = HL.Op(IAnd W64, [HL.Op(IAdd W64, [total; HL.Lit (HL.LInt 7L)]); HL.Lit (HL.LInt -8L)])
        let bump = HL.Builtin("AllocPtrSet", [HL.Op(IAdd W64, [sImp; aligned])])
        let offset = HL.Op(ISub W64, [sImp; HL.Builtin("HeapBase", [])])
        (HL.Seq(bump, offset), TInt64, env')

    // Str.copy: dst dstOff src srcOff len → unit (byte copy loop)
    | Call(None, mi, [dstExpr; dstOffExpr; srcExpr; srcOffExpr; lenExpr])
        when mi.Name = "copy" && mi.DeclaringType.Name = "Str" ->
        let (dstImp, _, e1) = quotationToImpTyped env dstExpr
        let (dstOffImp, _, e2) = quotationToImpTyped e1 dstOffExpr
        let (srcImp, _, e3) = quotationToImpTyped e2 srcExpr
        let (srcOffImp, _, e4) = quotationToImpTyped e3 srcOffExpr
        let (lenImp, _, e5) = quotationToImpTyped e4 lenExpr
        // let __i = 0 in let __len = len in loop { if __i < __len then store8(dst+4+dstOff+__i, load8(src+4+srcOff+__i)); __i++; continue else break }
        let iVar = "__copy_i"
        let endVar = "__copy_len"
        let srcAddr = HL.Op(IAdd W64, [srcImp; HL.Op(IAdd W64, [HL.Lit (HL.LInt 4L); HL.Op(IAdd W64, [srcOffImp; HL.Var iVar])])])
        let dstAddr = HL.Op(IAdd W64, [dstImp; HL.Op(IAdd W64, [HL.Lit (HL.LInt 4L); HL.Op(IAdd W64, [dstOffImp; HL.Var iVar])])])
        let copyOne = HL.Store(W8, dstAddr, HL.Load(W8, srcAddr))
        let loopBody =
            HL.If(HL.Op(ICmp(W64, Lt), [HL.Var iVar; HL.Var endVar]),
                HL.Seq(copyOne,
                    HL.Seq(HL.Set(iVar, HL.Op(IAdd W64, [HL.Var iVar; HL.Lit (HL.LInt 1L)])),
                        HL.Continue 0)),
                HL.Break(0, []))
        (HL.Let([iVar], HL.Lit (HL.LInt 0L),
            HL.Let([endVar], lenImp,
                HL.Loop(loopBody))), TInt64, e5)

    // Str.literal: string → int64 (compile-time string → alloc + byte stores + finish)
    | Call(None, mi, [Patterns.Value((:? string as s), _)])
        when mi.Name = "literal" && mi.DeclaringType.Name = "Str" ->
        let bytes = System.Text.Encoding.UTF8.GetBytes(s)
        let len = bytes.Length
        let v = "__str_lit"
        // allocPtr, write uniform header, write each byte, align, bump, return offset
        let mutable body : HL.Expr = HL.Var v  // will be wrapped
        // Build byte stores from end to start (so we can nest Seq right-associatively)
        let header = 1L ||| (int64 len <<< 16)  // tag=1 | slotCount=len
        let stores = [
            yield HL.Store(W32, HL.Var v, HL.Lit (HL.LInt header))  // uniform header
            for i = 0 to len - 1 do
                let addr = HL.Op(IAdd W64, [HL.Var v; HL.Lit (HL.LInt (int64 (4 + i)))])
                yield HL.Store(W8, addr, HL.Lit (HL.LInt (int64 bytes.[i])))
        ]
        let alignedSize = (4 + len + 7) &&& ~~~7
        let bump = HL.Builtin("AllocPtrSet", [HL.Op(IAdd W64, [HL.Var v; HL.Lit (HL.LInt (int64 alignedSize))])])
        let offset = HL.Op(ISub W64, [HL.Var v; HL.Builtin("HeapBase", [])])
        let allStmts = stores @ [bump; offset]
        let seqAll = allStmts |> List.rev |> List.reduce (fun acc s -> HL.Seq(s, acc))
        (HL.Let([v], HL.Builtin("AllocPtr", []), seqAll), TInt64, env)

    // Str.sub: int64 → int64 → int64 → int64 (create + copy + finish in one)
    | Call(None, mi, [sExpr; startExpr; lenExpr])
        when mi.Name = "sub" && mi.DeclaringType.Name = "Str" ->
        let (sImp, _, e1) = quotationToImpTyped env sExpr
        let (startImp, _, e2) = quotationToImpTyped e1 startExpr
        let (lenImp, _, e3) = quotationToImpTyped e2 lenExpr
        // newStr = allocPtr(); write uniform header; copy bytes; align+bump; return offset
        let v = "__str_sub"
        let iVar = "__sub_i"
        let endVar = "__sub_len"
        let srcAddr = HL.Op(IAdd W64, [sImp; HL.Op(IAdd W64, [HL.Lit (HL.LInt 4L); HL.Op(IAdd W64, [startImp; HL.Var iVar])])])
        let dstAddr = HL.Op(IAdd W64, [HL.Var v; HL.Op(IAdd W64, [HL.Lit (HL.LInt 4L); HL.Var iVar])])
        let copyOne = HL.Store(W8, dstAddr, HL.Load(W8, srcAddr))
        let loopBody =
            HL.If(HL.Op(ICmp(W64, Lt), [HL.Var iVar; HL.Var endVar]),
                HL.Seq(copyOne,
                    HL.Seq(HL.Set(iVar, HL.Op(IAdd W64, [HL.Var iVar; HL.Lit (HL.LInt 1L)])),
                        HL.Continue 0)),
                HL.Break(0, []))
        let readLen = HL.Op(IShrU W64, [HL.Load(W32, HL.Var v); HL.Lit (HL.LInt 16L)])
        let total = HL.Op(IAdd W64, [HL.Lit (HL.LInt 4L); readLen])
        let aligned = HL.Op(IAnd W64, [HL.Op(IAdd W64, [total; HL.Lit (HL.LInt 7L)]); HL.Lit (HL.LInt -8L)])
        let bump = HL.Builtin("AllocPtrSet", [HL.Op(IAdd W64, [HL.Var v; aligned])])
        let offset = HL.Op(ISub W64, [HL.Var v; HL.Builtin("HeapBase", [])])
        // header = tag(1) | (len << 16)
        let header = HL.Op(IOr W64, [HL.Lit (HL.LInt 1L); HL.Op(IShl W64, [lenImp; HL.Lit (HL.LInt 16L)])])
        (HL.Let([v], HL.Builtin("AllocPtr", []),
            HL.Seq(HL.Store(W32, HL.Var v, header),
                HL.Let([iVar], HL.Lit (HL.LInt 0L),
                    HL.Let([endVar], lenImp,
                        HL.Seq(HL.Loop(loopBody),
                            HL.Seq(bump, offset)))))), TInt64, e3)

    // Str.find: int64 → int64 → int64 → int64 (find substring, return index or -1)
    | Call(None, mi, [sExpr; searchExpr; fromExpr])
        when mi.Name = "find" && mi.DeclaringType.Name = "Str" ->
        let (sImp, _, e1) = quotationToImpTyped env sExpr
        let (searchImp, _, e2) = quotationToImpTyped e1 searchExpr
        let (fromImp, _, e3) = quotationToImpTyped e2 fromExpr
        // Emit: let found = -1; let i = from; while i <= sLen - searchLen do
        //   let matches = 1; let k = 0; while k < searchLen do
        //     if s[i+k] != search[k] then matches = 0; k = searchLen
        //     k++
        //   if matches && found == -1 then found = i; i = sLen
        //   i++
        // found
        let foundVar = "__find_found"
        let iVar = "__find_i"
        let kVar = "__find_k"
        let matchVar = "__find_match"
        let sLenVar = "__find_slen"
        let srLenVar = "__find_srlen"
        let lit n = HL.Lit (HL.LInt n)
        let sGet idx = HL.Load(W8, HL.Op(IAdd W64, [sImp; HL.Op(IAdd W64, [lit 4L; idx])]))
        let srGet idx = HL.Load(W8, HL.Op(IAdd W64, [searchImp; HL.Op(IAdd W64, [lit 4L; idx])]))
        // Inner loop: compare bytes
        let innerBody =
            HL.If(HL.Op(ICmp(W64, Lt), [HL.Var kVar; HL.Var srLenVar]),
                HL.Seq(
                    HL.If(HL.Op(ICmp(W64, Ne), [sGet (HL.Op(IAdd W64, [HL.Var iVar; HL.Var kVar])); srGet (HL.Var kVar)]),
                        HL.Seq(HL.Set(matchVar, lit 0L), HL.Set(kVar, HL.Var srLenVar)),
                        lit 0L),
                    HL.Seq(HL.Set(kVar, HL.Op(IAdd W64, [HL.Var kVar; lit 1L])),
                        HL.Continue 0)),
                HL.Break(0, []))
        // Outer loop
        let outerBody =
            HL.If(HL.Op(ICmp(W64, Le), [HL.Var iVar; HL.Op(ISub W64, [HL.Var sLenVar; HL.Var srLenVar])]),
                HL.Seq(HL.Set(matchVar, lit 1L),
                    HL.Seq(HL.Set(kVar, lit 0L),
                        HL.Seq(HL.Loop(innerBody),
                            HL.Seq(
                                HL.If(HL.Op(ICmp(W64, Eq), [HL.Var matchVar; lit 1L]),
                                    HL.Seq(
                                        HL.If(HL.Op(ICmp(W64, Eq), [HL.Var foundVar; lit -1L]),
                                            HL.Set(foundVar, HL.Var iVar), lit 0L),
                                        HL.Set(iVar, HL.Var sLenVar)),
                                    lit 0L),
                                HL.Seq(HL.Set(iVar, HL.Op(IAdd W64, [HL.Var iVar; lit 1L])),
                                    HL.Continue 0))))),
                HL.Break(0, []))
        let sLen = HL.Op(IShrU W64, [HL.Load(W32, sImp); lit 16L])
        let srLen = HL.Op(IShrU W64, [HL.Load(W32, searchImp); lit 16L])
        (HL.Let([foundVar], lit -1L,
            HL.Let([iVar], fromImp,
                HL.Let([kVar], lit 0L,
                    HL.Let([matchVar], lit 1L,
                        HL.Let([sLenVar], sLen,
                            HL.Let([srLenVar], srLen,
                                HL.Seq(HL.Loop(outerBody), HL.Var foundVar))))))), TInt64, e3)

    // Str.char: int64 → int64 (create 1-byte string, return JsVal offset)
    | Call(None, mi, [codeExpr]) when mi.Name = "char" && mi.DeclaringType.Name = "Str" ->
        let (codeImp, _, env') = quotationToImpTyped env codeExpr
        let v = "__str_char"
        let header = 1L ||| (1L <<< 16)  // tag=1, slotCount=1
        let storeHeader = HL.Store(W32, HL.Var v, HL.Lit (HL.LInt header))
        let storeByte = HL.Store(W8, HL.Op(IAdd W64, [HL.Var v; HL.Lit (HL.LInt 4L)]), codeImp)
        let bump = HL.Builtin("AllocPtrSet", [HL.Op(IAdd W64, [HL.Var v; HL.Lit (HL.LInt 8L)])])  // 4+1 aligned to 8
        let offset = HL.Op(ISub W64, [HL.Var v; HL.Builtin("HeapBase", [])])
        (HL.Let([v], HL.Builtin("AllocPtr", []),
            HL.Seq(storeHeader, HL.Seq(storeByte, HL.Seq(bump, offset)))), TInt64, env')

    // ========================================================================
    // Utf8 module: code-point-level UTF-8 operations
    // ========================================================================

    // Utf8.decode: dataBase → bytePos → (codePoint << 3) | byteWidth
    | Call(None, mi, [baseExpr; posExpr]) when mi.Name = "decode" && mi.DeclaringType.Name = "Utf8" ->
        let (baseImp, _, e1) = quotationToImpTyped env baseExpr
        let (posImp, _, e2) = quotationToImpTyped e1 posExpr
        let lit n = HL.Lit (HL.LInt n)
        let b0Var = "__utf8_b0"
        let b1Var = "__utf8_b1"
        let b2Var = "__utf8_b2"
        let b3Var = "__utf8_b3"
        let cpVar = "__utf8_cp"
        let addr0 = HL.Op(IAdd W64, [baseImp; posImp])
        let addr1 = HL.Op(IAdd W64, [addr0; lit 1L])
        let addr2 = HL.Op(IAdd W64, [addr0; lit 2L])
        let addr3 = HL.Op(IAdd W64, [addr0; lit 3L])
        // b0 = load8(base + pos)
        // if b0 < 0x80: return (b0 << 3) | 1
        // if b0 < 0xE0: b1; cp = ((b0 & 0x1F) << 6) | (b1 & 0x3F); return (cp << 3) | 2
        // if b0 < 0xF0: b1,b2; cp = ((b0 & 0x0F) << 12) | ((b1 & 0x3F) << 6) | (b2 & 0x3F); return (cp << 3) | 3
        // else: b1,b2,b3; cp = ((b0 & 0x07) << 18) | ((b1 & 0x3F) << 12) | ((b2 & 0x3F) << 6) | (b3 & 0x3F); return (cp << 3) | 4
        let result4byte =
            HL.Let([b1Var], HL.Load(W8, addr1),
                HL.Let([b2Var], HL.Load(W8, addr2),
                    HL.Let([b3Var], HL.Load(W8, addr3),
                        HL.Let([cpVar],
                            HL.Op(IOr W64, [
                                HL.Op(IOr W64, [
                                    HL.Op(IShl W64, [HL.Op(IAnd W64, [HL.Var b0Var; lit 0x07L]); lit 18L]);
                                    HL.Op(IShl W64, [HL.Op(IAnd W64, [HL.Var b1Var; lit 0x3FL]); lit 12L])]);
                                HL.Op(IOr W64, [
                                    HL.Op(IShl W64, [HL.Op(IAnd W64, [HL.Var b2Var; lit 0x3FL]); lit 6L]);
                                    HL.Op(IAnd W64, [HL.Var b3Var; lit 0x3FL])])]),
                            HL.Op(IOr W64, [HL.Op(IShl W64, [HL.Var cpVar; lit 3L]); lit 4L])))))
        let result3byte =
            HL.Let([b1Var], HL.Load(W8, addr1),
                HL.Let([b2Var], HL.Load(W8, addr2),
                    HL.Let([cpVar],
                        HL.Op(IOr W64, [
                            HL.Op(IShl W64, [HL.Op(IAnd W64, [HL.Var b0Var; lit 0x0FL]); lit 12L]);
                            HL.Op(IOr W64, [
                                HL.Op(IShl W64, [HL.Op(IAnd W64, [HL.Var b1Var; lit 0x3FL]); lit 6L]);
                                HL.Op(IAnd W64, [HL.Var b2Var; lit 0x3FL])])]),
                        HL.Op(IOr W64, [HL.Op(IShl W64, [HL.Var cpVar; lit 3L]); lit 3L]))))
        let result2byte =
            HL.Let([b1Var], HL.Load(W8, addr1),
                HL.Let([cpVar],
                    HL.Op(IOr W64, [
                        HL.Op(IShl W64, [HL.Op(IAnd W64, [HL.Var b0Var; lit 0x1FL]); lit 6L]);
                        HL.Op(IAnd W64, [HL.Var b1Var; lit 0x3FL])]),
                    HL.Op(IOr W64, [HL.Op(IShl W64, [HL.Var cpVar; lit 3L]); lit 2L])))
        let result1byte =
            HL.Op(IOr W64, [HL.Op(IShl W64, [HL.Var b0Var; lit 3L]); lit 1L])
        let decodeBody =
            HL.If(HL.Op(ICmp(W64, Lt), [HL.Var b0Var; lit 0x80L]),
                result1byte,
                HL.If(HL.Op(ICmp(W64, Lt), [HL.Var b0Var; lit 0xE0L]),
                    result2byte,
                    HL.If(HL.Op(ICmp(W64, Lt), [HL.Var b0Var; lit 0xF0L]),
                        result3byte,
                        result4byte)))
        (HL.Let([b0Var], HL.Load(W8, addr0), decodeBody), TInt64, e2)

    // Utf8.encode: dataBase → bytePos → codePoint → bytesWritten (1-4)
    | Call(None, mi, [baseExpr; posExpr; cpExpr]) when mi.Name = "encode" && mi.DeclaringType.Name = "Utf8" ->
        let (baseImp, _, e1) = quotationToImpTyped env baseExpr
        let (posImp, _, e2) = quotationToImpTyped e1 posExpr
        let (cpImp, _, e3) = quotationToImpTyped e2 cpExpr
        let lit n = HL.Lit (HL.LInt n)
        let cpVar = "__utf8e_cp"
        let addr0 = HL.Op(IAdd W64, [baseImp; posImp])
        let addr1 = HL.Op(IAdd W64, [addr0; lit 1L])
        let addr2 = HL.Op(IAdd W64, [addr0; lit 2L])
        let addr3 = HL.Op(IAdd W64, [addr0; lit 3L])
        // 1-byte: cp < 0x80: store cp; return 1
        let enc1 =
            HL.Seq(HL.Store(W8, addr0, HL.Var cpVar), lit 1L)
        // 2-byte: cp < 0x800: store (0xC0 | (cp >> 6)), (0x80 | (cp & 0x3F)); return 2
        let enc2 =
            HL.Seq(HL.Store(W8, addr0, HL.Op(IOr W64, [lit 0xC0L; HL.Op(IShr W64, [HL.Var cpVar; lit 6L])])),
                HL.Seq(HL.Store(W8, addr1, HL.Op(IOr W64, [lit 0x80L; HL.Op(IAnd W64, [HL.Var cpVar; lit 0x3FL])])),
                    lit 2L))
        // 3-byte: cp < 0x10000
        let enc3 =
            HL.Seq(HL.Store(W8, addr0, HL.Op(IOr W64, [lit 0xE0L; HL.Op(IShr W64, [HL.Var cpVar; lit 12L])])),
                HL.Seq(HL.Store(W8, addr1, HL.Op(IOr W64, [lit 0x80L; HL.Op(IAnd W64, [HL.Op(IShr W64, [HL.Var cpVar; lit 6L]); lit 0x3FL])])),
                    HL.Seq(HL.Store(W8, addr2, HL.Op(IOr W64, [lit 0x80L; HL.Op(IAnd W64, [HL.Var cpVar; lit 0x3FL])])),
                        lit 3L)))
        // 4-byte: cp >= 0x10000
        let enc4 =
            HL.Seq(HL.Store(W8, addr0, HL.Op(IOr W64, [lit 0xF0L; HL.Op(IShr W64, [HL.Var cpVar; lit 18L])])),
                HL.Seq(HL.Store(W8, addr1, HL.Op(IOr W64, [lit 0x80L; HL.Op(IAnd W64, [HL.Op(IShr W64, [HL.Var cpVar; lit 12L]); lit 0x3FL])])),
                    HL.Seq(HL.Store(W8, addr2, HL.Op(IOr W64, [lit 0x80L; HL.Op(IAnd W64, [HL.Op(IShr W64, [HL.Var cpVar; lit 6L]); lit 0x3FL])])),
                        HL.Seq(HL.Store(W8, addr3, HL.Op(IOr W64, [lit 0x80L; HL.Op(IAnd W64, [HL.Var cpVar; lit 0x3FL])])),
                            lit 4L))))
        let encodeBody =
            HL.If(HL.Op(ICmp(W64, Lt), [HL.Var cpVar; lit 0x80L]),
                enc1,
                HL.If(HL.Op(ICmp(W64, Lt), [HL.Var cpVar; lit 0x800L]),
                    enc2,
                    HL.If(HL.Op(ICmp(W64, Lt), [HL.Var cpVar; lit 0x10000L]),
                        enc3,
                        enc4)))
        (HL.Let([cpVar], cpImp, encodeBody), TInt64, e3)

    // ========================================================================
    // Arr module: high-level array operations
    // ========================================================================

    // Arr.open_: int64 → int64 (heap offset → absolute pointer)
    | Call(None, mi, [arg]) when mi.Name = "open_" && mi.DeclaringType.Name = "Arr" ->
        let (argImp, _, env') = quotationToImpTyped env arg
        (HL.Op(IAdd W64, [argImp; HL.Builtin("HeapBase", [])]), TInt64, env')

    // Arr.length: int64 → int64 (upper 16 bits of header at offset 0)
    | Call(None, mi, [arg]) when mi.Name = "length" && mi.DeclaringType.Name = "Arr" ->
        let (argImp, _, env') = quotationToImpTyped env arg
        (HL.Op(IShrU W64, [HL.Load(W32, argImp); HL.Lit (HL.LInt 16L)]), TInt64, env')

    // Arr.get: int64 → int64 → int64 (load32 at offset 4 + i*4)
    | Call(None, mi, [aExpr; iExpr]) when mi.Name = "get" && mi.DeclaringType.Name = "Arr" ->
        let (aImp, _, env') = quotationToImpTyped env aExpr
        let (iImp, _, env'') = quotationToImpTyped env' iExpr
        let addr = HL.Op(IAdd W64, [aImp; HL.Op(IAdd W64, [HL.Lit (HL.LInt 4L); HL.Op(IMul W64, [iImp; HL.Lit (HL.LInt 4L)])])])
        (HL.Load(W32, addr), TInt64, env'')

    // Arr.set: int64 → int64 → int64 → unit (store32 at offset 4 + i*4)
    | Call(None, mi, [aExpr; iExpr; vExpr]) when mi.Name = "set" && mi.DeclaringType.Name = "Arr" ->
        let (aImp, _, env') = quotationToImpTyped env aExpr
        let (iImp, _, env'') = quotationToImpTyped env' iExpr
        let (vImp, _, env''') = quotationToImpTyped env'' vExpr
        let addr = HL.Op(IAdd W64, [aImp; HL.Op(IAdd W64, [HL.Lit (HL.LInt 4L); HL.Op(IMul W64, [iImp; HL.Lit (HL.LInt 4L)])])])
        (HL.Store(W32, addr, vImp), TInt64, env''')

    // Arr.setLength: int64 → int64 → unit (update upper 16 bits of header)
    | Call(None, mi, [aExpr; nExpr]) when mi.Name = "setLength" && mi.DeclaringType.Name = "Arr" ->
        let (aImp, _, env') = quotationToImpTyped env aExpr
        let (nImp, _, env'') = quotationToImpTyped env' nExpr
        // header = (load32(a) & 0xFFFF) | (n << 16)
        let oldLow = HL.Op(IAnd W64, [HL.Load(W32, aImp); HL.Lit (HL.LInt 0xFFFFL)])
        let newHeader = HL.Op(IOr W64, [oldLow; HL.Op(IShl W64, [nImp; HL.Lit (HL.LInt 16L)])])
        (HL.Store(W32, aImp, newHeader), TInt64, env'')

    // Arr.create: int64 → int64 (alloc + write uniform header, return absolute ptr)
    | Call(None, mi, [countExpr]) when mi.Name = "create" && mi.DeclaringType.Name = "Arr" ->
        let (countImp, _, env') = quotationToImpTyped env countExpr
        let v = "__arr_alloc"
        // header = tag(4) | (count << 16)
        let header = HL.Op(IOr W64, [HL.Lit (HL.LInt 4L); HL.Op(IShl W64, [countImp; HL.Lit (HL.LInt 16L)])])
        (HL.Let([v], HL.Builtin("AllocPtr", []),
            HL.Seq(HL.Store(W32, HL.Var v, header),
                HL.Var v)), TInt64, env')

    // Arr.finish: int64 → int64 (read len from header, align(4+len*4), bump alloc, return offset)
    | Call(None, mi, [aExpr]) when mi.Name = "finish" && mi.DeclaringType.Name = "Arr" ->
        let (aImp, _, env') = quotationToImpTyped env aExpr
        let len = HL.Op(IShrU W64, [HL.Load(W32, aImp); HL.Lit (HL.LInt 16L)])
        let total = HL.Op(IAdd W64, [HL.Lit (HL.LInt 4L); HL.Op(IMul W64, [len; HL.Lit (HL.LInt 4L)])])
        let aligned = HL.Op(IAnd W64, [HL.Op(IAdd W64, [total; HL.Lit (HL.LInt 7L)]); HL.Lit (HL.LInt -8L)])
        let bump = HL.Builtin("AllocPtrSet", [HL.Op(IAdd W64, [aImp; aligned])])
        let offset = HL.Op(ISub W64, [aImp; HL.Builtin("HeapBase", [])])
        (HL.Seq(bump, offset), TInt64, env')

    // Arr.copy: dst dstIdx src srcIdx len → unit (element copy loop, 32-bit elements)
    | Call(None, mi, [dstExpr; dstIdxExpr; srcExpr; srcIdxExpr; lenExpr])
        when mi.Name = "copy" && mi.DeclaringType.Name = "Arr" ->
        let (dstImp, _, e1) = quotationToImpTyped env dstExpr
        let (dstIdxImp, _, e2) = quotationToImpTyped e1 dstIdxExpr
        let (srcImp, _, e3) = quotationToImpTyped e2 srcExpr
        let (srcIdxImp, _, e4) = quotationToImpTyped e3 srcIdxExpr
        let (lenImp, _, e5) = quotationToImpTyped e4 lenExpr
        let iVar = "__arrcopy_i"
        let endVar = "__arrcopy_len"
        let srcAddr = HL.Op(IAdd W64, [srcImp; HL.Op(IAdd W64, [HL.Lit (HL.LInt 4L); HL.Op(IMul W64, [HL.Op(IAdd W64, [srcIdxImp; HL.Var iVar]); HL.Lit (HL.LInt 4L)])])])
        let dstAddr = HL.Op(IAdd W64, [dstImp; HL.Op(IAdd W64, [HL.Lit (HL.LInt 4L); HL.Op(IMul W64, [HL.Op(IAdd W64, [dstIdxImp; HL.Var iVar]); HL.Lit (HL.LInt 4L)])])])
        let copyOne = HL.Store(W32, dstAddr, HL.Load(W32, srcAddr))
        let loopBody =
            HL.If(HL.Op(ICmp(W64, Lt), [HL.Var iVar; HL.Var endVar]),
                HL.Seq(copyOne,
                    HL.Seq(HL.Set(iVar, HL.Op(IAdd W64, [HL.Var iVar; HL.Lit (HL.LInt 1L)])),
                        HL.Continue 0)),
                HL.Break(0, []))
        (HL.Let([iVar], HL.Lit (HL.LInt 0L),
            HL.Let([endVar], lenImp,
                HL.Loop(loopBody))), TInt64, e5)

    // ========================================================================
    // Num module: HeapNumber operations
    // ========================================================================

    // Num.create: int64 → int64 (alloc 16 bytes, write uniform header + bits, return offset)
    | Call(None, mi, [bitsExpr]) when mi.Name = "create" && mi.DeclaringType.Name = "Num" ->
        let (bitsImp, _, env') = quotationToImpTyped env bitsExpr
        let v = "__num_alloc"
        let storeHeader = HL.Store(W32, HL.Var v, HL.Lit (HL.LInt 0L))  // uniform header: tag=0, slotCount=0
        let storeBits = HL.Store(W64, HL.Op(IAdd W64, [HL.Var v; HL.Lit (HL.LInt 4L)]), bitsImp)
        let bump = HL.Builtin("AllocPtrSet", [HL.Op(IAdd W64, [HL.Var v; HL.Lit (HL.LInt 16L)])])
        let offset = HL.Op(ISub W64, [HL.Var v; HL.Builtin("HeapBase", [])])
        (HL.Let([v], HL.Builtin("AllocPtr", []),
            HL.Seq(storeHeader, HL.Seq(storeBits, HL.Seq(bump, offset)))), TInt64, env')

    // Num.bits: int64 → int64 (load64 at offset 4)
    | Call(None, mi, [arg]) when mi.Name = "bits" && mi.DeclaringType.Name = "Num" ->
        let (argImp, _, env') = quotationToImpTyped env arg
        (HL.Load(W64, HL.Op(IAdd W64, [argImp; HL.Lit (HL.LInt 4L)])), TInt64, env')

    // ========================================================================
    // Lambda and Application (local helper functions)
    // ========================================================================

    // Lambda: fun x -> body
    | Lambda(var, body) ->
        let env' = Map.add var.Name TInt64 env
        let (bodyImp, _, _) = quotationToImpTyped env' body
        (HL.Lambda([var.Name], bodyImp), TInt64, env)

    // Application: f x (collect all args for nested applications)
    | Application(_, _) ->
        let rec collectArgs expr =
            match expr with
            | Application(f, arg) ->
                let (func, args) = collectArgs f
                (func, args @ [arg])
            | _ -> (expr, [])
        let (func, args) = collectArgs expr
        let compiledArgs = args |> List.map (fun a -> let (imp, _, _) = quotationToImpTyped env a in imp)
        match func with
        | Var v ->
            (HL.Call(v.Name, compiledArgs), TInt64, env)
        | _ ->
            let (funcImp, _, _) = quotationToImpTyped env func
            (HL.CallIndirect(funcImp, compiledArgs), TInt64, env)

    // ========================================================================
    // For loops: for i = start to end_ do body
    // ========================================================================
    | ForIntegerRangeLoop(var, startExpr, endExpr, body) ->
        let (startImp, _, env') = quotationToImpTyped env startExpr
        let (endImp, _, env'') = quotationToImpTyped env' endExpr
        let env''' = Map.add var.Name TInt64 env''
        let (bodyImp, _, _) = quotationToImpTyped env''' body
        let endVar = sprintf "__end_%s" var.Name
        // let i = start in let __end = end_ in loop { if i <= __end then { body; i := i + 1; continue } else break }
        let loopBody =
            HL.If(
                HL.Op(ICmp(W64, Le), [HL.Var var.Name; HL.Var endVar]),
                HL.Seq(bodyImp,
                    HL.Seq(HL.Set(var.Name, HL.Op(IAdd W64, [HL.Var var.Name; HL.Lit (HL.LInt 1L)])),
                        HL.Continue 0)),
                HL.Break(0, []))
        (HL.Let([var.Name], startImp,
            HL.Let([endVar], endImp,
                HL.Loop(loopBody))), TInt64, env'')

    // ========================================================================
    // LetRecursive: let rec f x = ... and g y = ... in body
    // ========================================================================
    | LetRecursive(bindings, body) ->
        let hlBindings = bindings |> List.map (fun (var, expr) ->
            // Each binding should be a lambda: var = fun params -> body
            let rec extractLambda acc e =
                match e with
                | Lambda(p, b) -> extractLambda (p.Name :: acc) b
                | _ -> (List.rev acc, e)
            let (paramNames, funcBody) = extractLambda [] expr
            let env' = paramNames |> List.fold (fun e p -> Map.add p TInt64 e) env
            let (bodyImp, _, _) = quotationToImpTyped env' funcBody
            (var.Name, paramNames, bodyImp))
        let (mainImp, mainType, env') = quotationToImpTyped env body
        (HL.LetRec(hlBindings, mainImp), mainType, env')

    | _ -> failwithf "Unsupported expression in typed quotation: %A" expr

// ============================================================================
// Context-aware compilation (handles local functions)
// ============================================================================

/// Collect arguments from nested Applications
let rec collectAppArgs (expr: Expr) : Expr * Expr list =
    match expr with
    | Application(f, arg) ->
        let (func, args) = collectAppArgs f
        (func, args @ [arg])
    | _ -> (expr, [])

/// Convert quotation to imperative expression with local function support
let rec quotationToImpWithCtx (ctx: CompileCtx) (expr: Expr) : HL.Expr * TrackedType * CompileCtx =
    match expr with
    // Application - check if it's a call to a local function
    | Application(_, _) ->
        let (func, args) = collectAppArgs expr
        match func with
        | Var v when Set.contains v.Name ctx.LocalFuncs ->
            // Call to a local function
            let (argImps, ctx') =
                args |> List.fold (fun (imps, c) arg ->
                    let (imp, _, c') = quotationToImpWithCtx c arg
                    (imps @ [imp], c')
                ) ([], ctx)
            // Add captured variables as extra arguments
            let extraArgs =
                ctx.FuncFreeVars
                |> Map.tryFind v.Name
                |> Option.defaultValue []
                |> List.map HL.Var
            (HL.Call(v.Name, argImps @ extraArgs), TInt64, ctx')
        | _ ->
            failwithf "Unsupported application: %A" expr

    // Delegate to the basic version for other cases
    | _ ->
        let (imp, typ, env') = quotationToImpTyped ctx.TypeEnv expr
        (imp, typ, { ctx with TypeEnv = env' })

/// Convert quotation statement with local function support
let rec quotationToStmtWithCtx (ctx: CompileCtx) (expr: Expr) : HL.Expr * CompileCtx =
    match expr with
    | Let(var, value, body) ->
        let (valueImp, valueType, ctx') = quotationToImpWithCtx ctx value
        let ctx'' = { ctx' with TypeEnv = Map.add var.Name valueType ctx'.TypeEnv }
        let (bodyStmt, ctx''') = quotationToStmtWithCtx ctx'' body
        (HL.Let([var.Name], valueImp, bodyStmt), ctx''')

    | IfThenElse(cond, thenBranch, elseBranch) ->
        let (condImp, _, ctx') = quotationToImpWithCtx ctx cond
        let (thenStmt, _) = quotationToStmtWithCtx ctx' thenBranch
        let (elseStmt, _) = quotationToStmtWithCtx ctx' elseBranch
        // Case codegen normalizes both tagged (4/5) and C-booleans (0/1) via OR 4
        (HL.If(condImp, thenStmt, elseStmt), ctx')

    | Sequential(first, second) ->
        let (firstStmt, ctx') = quotationToStmtWithCtx ctx first
        let (secondStmt, ctx'') = quotationToStmtWithCtx ctx' second
        (HL.Seq(firstStmt, secondStmt), ctx'')

    | WhileLoop(cond, body) ->
        let (condImp, _, ctx') = quotationToImpWithCtx ctx cond
        let (bodyStmt, _) = quotationToStmtWithCtx ctx' body
        // while cond do body → loop { if cond then { body; continue } else break }
        // Case codegen normalizes both tagged (4/5) and C-booleans (0/1) via OR 4
        (HL.Loop(HL.If(condImp, HL.Seq(bodyStmt, HL.Continue 0), HL.Break(0, []))), ctx')

    // Mutable variable assignment: x <- value
    | VarSet(var, value) ->
        let (valueImp, _, ctx') = quotationToImpWithCtx ctx value
        // Set mutates var, returns the assigned value, sequence with unit
        (HL.Seq(HL.Set(var.Name, valueImp), HL.Lit(HL.LInt 0L)), ctx')

    // Sequential with application - the app is not terminal, discard result
    | Sequential(Application(_, _) as app, rest) ->
        let (appImp, _, ctx') = quotationToImpWithCtx ctx app
        let (restStmt, ctx'') = quotationToStmtWithCtx ctx' rest
        // Use Let with _ to discard result
        (HL.Let(["_"], appImp, restStmt), ctx'')

    // Terminal expression (including Application - return the result)
    | expr ->
        let (imp, _, ctx') = quotationToImpWithCtx ctx expr
        (HL.Return [imp], ctx')

// ============================================================================
// JsVal/HeapVal Pattern Matching Compilation
// ============================================================================

// Tag constants for JsVal (3 low bits) — use Tag module from Js.IR.Types
// Tag constants for HeapVal (header byte) — use HeapTag module from Js.IR.Types

/// Check if an expression is a JsVal match (contains jsVal discriminator call)
let rec isJsValMatch (expr: Expr) : bool =
    match expr with
    | IfThenElse(cond, _, elseExpr) ->
        containsJsValCall cond || isJsValMatch elseExpr
    | _ -> false

and containsJsValCall (expr: Expr) : bool =
    match expr with
    | Call(None, mi, _) when mi.Name = "jsVal" && mi.DeclaringType.Name = "JsTypes" -> true
    | Call(None, mi, [left; right]) when mi.Name = "op_Equality" ->
        containsJsValCall left || containsJsValCall right
    | SpecificCall <@ (=) @> (_, _, [left; right]) ->
        containsJsValCall left || containsJsValCall right
    | _ -> false

/// Check if an expression is a HeapVal match
let rec isHeapValMatch (expr: Expr) : bool =
    match expr with
    | IfThenElse(cond, _, elseExpr) ->
        containsHeapValCall cond || isHeapValMatch elseExpr
    | _ -> false

and containsHeapValCall (expr: Expr) : bool =
    match expr with
    | Call(None, mi, _) when mi.Name = "heapVal" && mi.DeclaringType.Name = "JsTypes" -> true
    | Call(None, mi, [left; right]) when mi.Name = "op_Equality" ->
        containsHeapValCall left || containsHeapValCall right
    | SpecificCall <@ (=) @> (_, _, [left; right]) ->
        containsHeapValCall left || containsHeapValCall right
    | _ -> false

/// Extract the discriminated variable from a match expression
let rec extractMatchTarget (expr: Expr) : Expr option =
    match expr with
    | IfThenElse(cond, _, _) -> extractTargetFromCond cond
    | _ -> None

and extractTargetFromCond (expr: Expr) : Expr option =
    match expr with
    | Call(None, mi, [arg]) when mi.Name = "jsVal" || mi.Name = "heapVal" -> Some arg
    | SpecificCall <@ (=) @> (_, _, [left; _]) -> extractTargetFromCond left
    | Call(None, mi, [left; _]) when mi.Name = "op_Equality" -> extractTargetFromCond left
    | _ -> None

/// Convert quotation statement with type tracking
/// NOTE: This function and the JsVal/HeapVal match compilers are mutually recursive
let rec quotationToStmtTyped (env: TypeEnv) (expr: Expr) : HL.Expr * TypeEnv =
    match expr with
    | Let(var, value, body) ->
        let (valueImp, valueType, env') = quotationToImpTyped env value
        let env'' = Map.add var.Name valueType env'
        let (bodyStmt, env''') = quotationToStmtTyped env'' body
        (HL.Let([var.Name], valueImp, bodyStmt), env''')

    | IfThenElse(cond, thenBranch, elseBranch) ->
        // Check if this is a JsVal or HeapVal match expression
        if isJsValMatch expr then
            compileJsValMatch env expr
        elif isHeapValMatch expr then
            compileHeapValMatch env expr
        else
            let (condImp, _, env') = quotationToImpTyped env cond
            let (thenStmt, _) = quotationToStmtTyped env' thenBranch
            let (elseStmt, _) = quotationToStmtTyped env' elseBranch
            (HL.If(condImp, thenStmt, elseStmt), env')

    | Sequential(first, second) ->
        let (firstStmt, env') = quotationToStmtTyped env first
        let (secondStmt, env'') = quotationToStmtTyped env' second
        (HL.Seq(firstStmt, secondStmt), env'')

    | WhileLoop(cond, body) ->
        let (condImp, _, env') = quotationToImpTyped env cond
        let (bodyStmt, _) = quotationToStmtTyped env' body
        // while cond do body → loop { if cond then { body; continue } else break }
        (HL.Loop(HL.If(condImp, HL.Seq(bodyStmt, HL.Continue 0), HL.Break(0, []))), env')

    // For loop: for i = start to end_ do body
    | ForIntegerRangeLoop(var, startExpr, endExpr, body) ->
        let (startImp, _, env') = quotationToImpTyped env startExpr
        let (endImp, _, env'') = quotationToImpTyped env' endExpr
        let env''' = Map.add var.Name TInt64 env''
        let (bodyStmt, _) = quotationToStmtTyped env''' body
        let endVar = sprintf "__end_%s" var.Name
        let loopBody =
            HL.If(
                HL.Op(ICmp(W64, Le), [HL.Var var.Name; HL.Var endVar]),
                HL.Seq(bodyStmt,
                    HL.Seq(HL.Set(var.Name, HL.Op(IAdd W64, [HL.Var var.Name; HL.Lit (HL.LInt 1L)])),
                        HL.Continue 0)),
                HL.Break(0, []))
        (HL.Let([var.Name], startImp,
            HL.Let([endVar], endImp,
                HL.Loop(loopBody))), env'')

    // LetRecursive: let rec f x = ... in body
    | LetRecursive(bindings, body) ->
        let hlBindings = bindings |> List.map (fun (var, expr) ->
            let rec extractLambda acc e =
                match e with
                | Lambda(p, b) -> extractLambda (p.Name :: acc) b
                | _ -> (List.rev acc, e)
            let (paramNames, funcBody) = extractLambda [] expr
            let env' = paramNames |> List.fold (fun e p -> Map.add p TInt64 e) env
            let (bodyImp, _, _) = quotationToImpTyped env' funcBody
            (var.Name, paramNames, bodyImp))
        let (mainStmt, env') = quotationToStmtTyped env body
        (HL.LetRec(hlBindings, mainStmt), env')

    // Mutable variable assignment: x <- value
    | VarSet(var, value) ->
        let (valueImp, _, env') = quotationToImpTyped env value
        // Set mutates var, returns the assigned value, sequence with unit
        (HL.Seq(HL.Set(var.Name, valueImp), HL.Lit(HL.LInt 0L)), env')

    // Store to struct field: obj.Field <- value
    | PropertySet(Some objExpr, propInfo, [], valueExpr) ->
        let (objImp, objType, env') = quotationToImpTyped env objExpr
        let (valueImp, _, env'') = quotationToImpTyped env' valueExpr
        match objType with
        | TStructPtr layout ->
            let fieldName = propInfo.Name
            match findField layout fieldName with
            | Some field ->
                let fieldSize = layoutSize field.Type
                let storeWidth = match fieldSize with
                                 | 1 -> W8
                                 | 4 -> W32
                                 | 8 -> W64
                                 | _ -> W64
                let ptr = if field.Offset = 0 then objImp
                          else HL.Op(IAdd W64, [objImp; HL.Lit (HL.LInt (int64 field.Offset))])
                // Store expression - bind result to _ to discard
                let storeExpr = HL.Store(storeWidth, ptr, valueImp)
                (HL.Let(["_"], storeExpr, HL.Lit(HL.LInt 0L)), env'')
            | None ->
                failwithf "Field '%s' not found in struct '%s'" fieldName layout.Name
        | _ ->
            failwithf "Cannot assign to field on non-struct type"

    // Store to array element: arr.[i] <- value
    | Call(None, mi, [arrExpr; idxExpr; valueExpr]) when mi.Name = "SetArray" ->
        let (arrImp, arrType, env') = quotationToImpTyped env arrExpr
        let (idxImp, _, env'') = quotationToImpTyped env' idxExpr
        let (valueImp, _, env''') = quotationToImpTyped env'' valueExpr
        match arrType with
        | TArrayPtr elemLayout ->
            let elemSize = layoutSize elemLayout
            let storeWidth = match elemSize with
                             | 1 -> W8
                             | 4 -> W32
                             | 8 -> W64
                             | _ -> W64
            let addr = if elemSize = 1 then HL.Op(IAdd W64, [arrImp; idxImp])
                       else HL.Op(IAdd W64, [arrImp; HL.Op(IMul W64, [idxImp; HL.Lit (HL.LInt (int64 elemSize))])])
            let storeExpr = HL.Store(storeWidth, addr, valueImp)
            (HL.Let(["_"], storeExpr, HL.Lit(HL.LInt 0L)), env''')
        | _ ->
            failwithf "Cannot index non-array type"

    // ========================================================================
    // Typed pointer store functions
    // ========================================================================

    // store: Ptr<'T> -> 'T -> unit (store through pointer)
    // Also matches: p *<- v (op_MultiplyLessMinus)
    | Call(None, mi, [ptrExpr; valueExpr]) when mi.Name = "store" || mi.Name = "op_MultiplyLessMinus" ->
        let (ptrImp, ptrType, env') = quotationToImpTyped env ptrExpr
        let (valueImp, _, env'') = quotationToImpTyped env' valueExpr
        // Get element type from generic arg
        let elemType = mi.GetGenericArguments().[0]
        let elemLayout = typeToLayout elemType
        let elemSize = layoutSize elemLayout
        let storeWidth = match elemSize with
                         | 1 -> W8
                         | 4 -> W32
                         | 8 -> W64
                         | _ -> W64
        let storeExpr = HL.Store(storeWidth, ptrImp, valueImp)
        (HL.Let(["_"], storeExpr, HL.Lit(HL.LInt 0L)), env'')

    // modify: Ptr<'T> -> ('T -> 'T) -> unit (load, apply f, store)
    | Call(None, mi, [ptrExpr; funcExpr]) when mi.Name = "modify" ->
        let (ptrImp, ptrType, env') = quotationToImpTyped env ptrExpr
        // Get element type from generic arg
        let elemType = mi.GetGenericArguments().[0]
        let elemLayout = typeToLayout elemType
        let elemSize = layoutSize elemLayout
        let width = match elemSize with
                    | 1 -> W8
                    | 4 -> W32
                    | 8 -> W64
                    | _ -> W64
        // Load current value
        let loadExpr = HL.Load(width, ptrImp)
        // Apply function (inline the lambda body with substitution)
        let newValueExpr =
            match funcExpr with
            | Lambda(v, body) ->
                // Compile body with v bound to loaded value
                let env'' = Map.add v.Name TInt64 env'
                let (bodyImp, _, _) = quotationToImpTyped env'' body
                // Substitute the load for the variable reference
                HL.Let([v.Name], loadExpr, bodyImp)
            | _ -> failwithf "Expected lambda for modify operator"
        // Store new value
        let storeExpr = HL.Let(["_newVal"], newValueExpr,
                            HL.Store(width, ptrImp, HL.Var "_newVal"))
        (HL.Let(["_"], storeExpr, HL.Lit(HL.LInt 0L)), env')

    // Ignore - side-effect only statement (must NOT wrap in Return!)
    | Call(None, mi, [arg]) when mi.Name = "Ignore" ->
        let (argImp, _, env') = quotationToImpTyped env arg
        // Evaluate arg for side effects, result is unit (0)
        (HL.Seq(argImp, HL.Lit(HL.LInt 0L)), env')

    // JsArray.setLength: Ptr<JsArrayHeader> -> int32 -> unit (statement version)
    | Call(None, mi, [hdrExpr; lenExpr]) when mi.Name = "setLength" && mi.DeclaringType.Name = "JsArray" ->
        let (hdrImp, _, env') = quotationToImpTyped env hdrExpr
        let (lenImp, _, env'') = quotationToImpTyped env' lenExpr
        let lenAddr = HL.Op(IAdd W64, [hdrImp; HL.Lit (HL.LInt 4L)])
        let storeExpr = HL.Store(W32, lenAddr, lenImp)
        (HL.Let(["_"], storeExpr, HL.Lit(HL.LInt 0L)), env'')

    // JsNumber.setBits: Ptr<JsNumberHeader> -> int64 -> unit (statement version)
    | Call(None, mi, [hdrExpr; bitsExpr]) when mi.Name = "setBits" && mi.DeclaringType.Name = "JsNumber" ->
        let (hdrImp, _, env') = quotationToImpTyped env hdrExpr
        let (bitsImp, _, env'') = quotationToImpTyped env' bitsExpr
        let bitsAddr = HL.Op(IAdd W64, [hdrImp; HL.Lit (HL.LInt 8L)])
        let storeExpr = HL.Store(W64, bitsAddr, bitsImp)
        (HL.Let(["_"], storeExpr, HL.Lit(HL.LInt 0L)), env'')

    // Pipe to ignore: x |> ignore - side-effect only statement
    | Call(None, mi, [arg; func]) when mi.Name = "op_PipeRight" ->
        match func with
        | Lambda(param, body) ->
            // Check if body uses the parameter
            let usesParam = body.GetFreeVars() |> Seq.exists (fun v -> v = param)
            if usesParam then
                // Normal pipe - substitute and compile as statement
                let substituted = body.Substitute(fun v -> if v = param then Some arg else None)
                quotationToStmtTyped env substituted
            else
                // Body doesn't use param (e.g., ignore) - evaluate arg for side effects only
                let (argImp, _, env') = quotationToImpTyped env arg
                (HL.Seq(argImp, HL.Lit(HL.LInt 0L)), env')
        | _ ->
            // Non-lambda function - compile as expression (implicit return)
            let (imp, _, env') = quotationToImpTyped env expr
            (imp, env')

    // Terminal expression - no explicit Return needed, ANF/CPS handle implicit returns
    | expr ->
        let (imp, _, env') = quotationToImpTyped env expr
        (imp, env')

/// Compile a JsVal match expression
/// Converts: match jsVal x with | Null -> e1 | Undefined -> e2 | Bool b -> e3 | Smi n -> e4 | Heap p -> e5
/// To: let tag = x &&& 7 in if tag = 2 then e1 elif tag = 3 then e2 elif (tag &&& 6) = 4 then e3 elif tag = 1 then e4 else e5
and compileJsValMatch (env: TypeEnv) (expr: Expr) : HL.Expr * TypeEnv =
    // First, extract the target variable from the match
    let targetVar =
        match extractMatchTarget expr with
        | Some (Var v) -> v.Name
        | Some e -> failwithf "JsVal match target must be a variable, got: %A" e
        | None -> failwith "Could not extract JsVal match target"

    // Now compile the cascading if-else to a tag-based switch
    let tagExpr = HL.Op(IAnd W64, [HL.Var targetVar; HL.Lit (HL.LInt Tag.Mask)])
    compileJsValCases env targetVar tagExpr expr

and compileJsValCases (env: TypeEnv) (targetVar: string) (tagExpr: HL.Expr) (expr: Expr) : HL.Expr * TypeEnv =
    match expr with
    | IfThenElse(cond, thenBranch, elseBranch) ->
        // Check what case this condition represents
        match detectJsValCase cond with
        | Some "Null" ->
            let (thenImp, env') = quotationToStmtTyped env thenBranch
            let (elseImp, _) = compileJsValCases env targetVar tagExpr elseBranch
            // tag = 2 (Null)
            let cmp = HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt Tag.Null)])
            (HL.If(cmp, thenImp, elseImp), env')
        | Some "Undefined" ->
            let (thenImp, env') = quotationToStmtTyped env thenBranch
            let (elseImp, _) = compileJsValCases env targetVar tagExpr elseBranch
            // tag = 3 (Undefined)
            let cmp = HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt Tag.Undefined)])
            (HL.If(cmp, thenImp, elseImp), env')
        | Some "Bool" ->
            // Extract bound variable for boolean value
            let boolVar = extractBoundVar cond "Bool"
            // Bool case: tag is 4 (false) or 5 (true), check (tag &&& 6) = 4
            let isBool = HL.Op(ICmp(W64, Eq), [HL.Op(IAnd W64, [tagExpr; HL.Lit (HL.LInt (Tag.False ||| Tag.True))]); HL.Lit (HL.LInt Tag.False)])
            // Bind bool value: (tag &&& 1) = 1 means true
            let boolValue = HL.Op(IAnd W64, [tagExpr; HL.Lit (HL.LInt 1L)])
            let env' = Map.add boolVar TInt64 env
            let (thenImp, env'') = quotationToStmtTyped env' thenBranch
            let (elseImp, _) = compileJsValCases env targetVar tagExpr elseBranch
            (HL.If(isBool, HL.Let([boolVar], boolValue, thenImp), elseImp), env'')
        | Some "Smi" ->
            // Extract bound variable for Smi value
            let smiVar = extractBoundVar cond "Smi"
            // Smi case: tag = 1
            let isSmi = HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt Tag.Smi)])
            // Bind Smi value: value >>> 3
            let smiValue = HL.Op(IShr W64, [HL.Var targetVar; HL.Lit (HL.LInt 3L)])
            let env' = Map.add smiVar TInt32 env
            let (thenImp, env'') = quotationToStmtTyped env' thenBranch
            let (elseImp, _) = compileJsValCases env targetVar tagExpr elseBranch
            (HL.If(isSmi, HL.Let([smiVar], smiValue, thenImp), elseImp), env'')
        | Some "Heap" ->
            // Extract bound variable for heap pointer
            let heapVar = extractBoundVar cond "Heap"
            // Heap case: tag = 0 and value != 0
            let isHeap = HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt Tag.Heap)])
            let notZero = HL.Op(ICmp(W64, Ne), [HL.Var targetVar; HL.Lit (HL.LInt 0L)])
            let isValidHeap = HL.Op(IAnd W64, [isHeap; notZero])
            // Bind heap pointer: convert offset to absolute address (offset + heapBase)
            let absPtr = HL.Op(IAdd W64, [HL.Var targetVar; HL.Builtin("HeapBase", [])])
            let env' = Map.add heapVar TInt64 env
            let (thenImp, env'') = quotationToStmtTyped env' thenBranch
            let (elseImp, _) = compileJsValCases env targetVar tagExpr elseBranch
            (HL.If(isValidHeap, HL.Let([heapVar], absPtr, thenImp), elseImp), env'')
        | _ ->
            // Unknown case - treat as default
            quotationToStmtTyped env thenBranch
    | _ ->
        // Default case (or non-matching expression)
        quotationToStmtTyped env expr

and detectJsValCase (cond: Expr) : string option =
    // Look for patterns like: jsVal x = Null, jsVal x = Bool b, etc.
    match cond with
    | SpecificCall <@ (=) @> (_, _, [left; right]) ->
        detectCaseFromUnion right
    | Call(None, mi, [left; right]) when mi.Name = "op_Equality" ->
        detectCaseFromUnion right
    | _ -> None

and detectCaseFromUnion (expr: Expr) : string option =
    match expr with
    | NewUnionCase(uci, _) -> Some uci.Name
    | _ -> None

and extractBoundVar (cond: Expr) (caseName: string) : string =
    match cond with
    | SpecificCall <@ (=) @> (_, _, [_; right]) ->
        extractVarFromUnion right caseName
    | Call(None, mi, [_; right]) when mi.Name = "op_Equality" ->
        extractVarFromUnion right caseName
    | _ -> "_"

and extractVarFromUnion (expr: Expr) (caseName: string) : string =
    match expr with
    | NewUnionCase(uci, [Var v]) when uci.Name = caseName -> v.Name
    | NewUnionCase(uci, []) when uci.Name = caseName -> "_"  // No bound variable
    | _ -> "_"

/// Compile a HeapVal match expression
/// Converts: match heapVal p with | Number n -> e1 | String(len, s) -> e2 | ...
/// To: let tag = load8(p) in if tag = 0 then e1 elif tag = 1 then e2 ...
and compileHeapValMatch (env: TypeEnv) (expr: Expr) : HL.Expr * TypeEnv =
    // Extract the target pointer variable
    let targetVar =
        match extractMatchTarget expr with
        | Some (Var v) -> v.Name
        | Some e -> failwithf "HeapVal match target must be a variable, got: %A" e
        | None -> failwith "Could not extract HeapVal match target"

    // Load the header tag byte
    let tagExpr = HL.Load(W8, HL.Var targetVar)
    compileHeapValCases env targetVar tagExpr expr

and compileHeapValCases (env: TypeEnv) (targetVar: string) (tagExpr: HL.Expr) (expr: Expr) : HL.Expr * TypeEnv =
    match expr with
    | IfThenElse(cond, thenBranch, elseBranch) ->
        match detectHeapValCase cond with
        | Some "Number" ->
            let ptrVar = extractHeapValVar cond "Number" 0
            let isNumber = HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt HeapTag.Number)])
            let env' = Map.add ptrVar TPtr env
            let (thenImp, env'') = quotationToStmtTyped env' thenBranch
            let (elseImp, _) = compileHeapValCases env targetVar tagExpr elseBranch
            (HL.If(isNumber, HL.Let([ptrVar], HL.Var targetVar, thenImp), elseImp), env'')
        | Some "String" ->
            let lenVar = extractHeapValVar cond "String" 0
            let ptrVar = extractHeapValVar cond "String" 1
            let isString = HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt HeapTag.String)])
            // Load length from header (offset 4, 32-bit)
            let lenExpr = HL.Load(W32, HL.Op(IAdd W64, [HL.Var targetVar; HL.Lit (HL.LInt 4L)]))
            let env' = Map.add lenVar TInt32 (Map.add ptrVar TPtr env)
            let (thenImp, env'') = quotationToStmtTyped env' thenBranch
            let (elseImp, _) = compileHeapValCases env targetVar tagExpr elseBranch
            (HL.If(isString, HL.Let([lenVar], lenExpr, HL.Let([ptrVar], HL.Var targetVar, thenImp)), elseImp), env'')
        | Some "Object" ->
            let shapeVar = extractHeapValVar cond "Object" 0
            let ptrVar = extractHeapValVar cond "Object" 1
            let isObject = HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt HeapTag.Object)])
            // Load shapeId from header (offset 4, 32-bit)
            let shapeExpr = HL.Load(W32, HL.Op(IAdd W64, [HL.Var targetVar; HL.Lit (HL.LInt 4L)]))
            let env' = Map.add shapeVar TInt32 (Map.add ptrVar TPtr env)
            let (thenImp, env'') = quotationToStmtTyped env' thenBranch
            let (elseImp, _) = compileHeapValCases env targetVar tagExpr elseBranch
            (HL.If(isObject, HL.Let([shapeVar], shapeExpr, HL.Let([ptrVar], HL.Var targetVar, thenImp)), elseImp), env'')
        | Some "Function" ->
            let funcIdVar = extractHeapValVar cond "Function" 0
            let ptrVar = extractHeapValVar cond "Function" 1
            let isFunction = HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt HeapTag.Function)])
            // Load funcId from header (offset 4, 32-bit)
            let funcIdExpr = HL.Load(W32, HL.Op(IAdd W64, [HL.Var targetVar; HL.Lit (HL.LInt 4L)]))
            let env' = Map.add funcIdVar TInt32 (Map.add ptrVar TPtr env)
            let (thenImp, env'') = quotationToStmtTyped env' thenBranch
            let (elseImp, _) = compileHeapValCases env targetVar tagExpr elseBranch
            (HL.If(isFunction, HL.Let([funcIdVar], funcIdExpr, HL.Let([ptrVar], HL.Var targetVar, thenImp)), elseImp), env'')
        | Some "Array" ->
            let lenVar = extractHeapValVar cond "Array" 0
            let ptrVar = extractHeapValVar cond "Array" 1
            let isArray = HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt HeapTag.Array)])
            // Load length from header (offset 4, 32-bit)
            let lenExpr = HL.Load(W32, HL.Op(IAdd W64, [HL.Var targetVar; HL.Lit (HL.LInt 4L)]))
            let env' = Map.add lenVar TInt32 (Map.add ptrVar TPtr env)
            let (thenImp, env'') = quotationToStmtTyped env' thenBranch
            let (elseImp, _) = compileHeapValCases env targetVar tagExpr elseBranch
            (HL.If(isArray, HL.Let([lenVar], lenExpr, HL.Let([ptrVar], HL.Var targetVar, thenImp)), elseImp), env'')
        | _ ->
            quotationToStmtTyped env thenBranch
    | _ ->
        quotationToStmtTyped env expr

and detectHeapValCase (cond: Expr) : string option =
    match cond with
    | SpecificCall <@ (=) @> (_, _, [_; right]) ->
        detectCaseFromUnion right
    | Call(None, mi, [_; right]) when mi.Name = "op_Equality" ->
        detectCaseFromUnion right
    | _ -> None

and extractHeapValVar (cond: Expr) (caseName: string) (idx: int) : string =
    match cond with
    | SpecificCall <@ (=) @> (_, _, [_; right]) ->
        extractVarFromHeapValUnion right caseName idx
    | Call(None, mi, [_; right]) when mi.Name = "op_Equality" ->
        extractVarFromHeapValUnion right caseName idx
    | _ -> "_"

and extractVarFromHeapValUnion (expr: Expr) (caseName: string) (idx: int) : string =
    match expr with
    | NewUnionCase(uci, args) when uci.Name = caseName ->
        if idx < args.Length then
            match args.[idx] with
            | Var v -> v.Name
            | _ -> "_"
        else "_"
    | _ -> "_"

/// Top-level: compile typed quotation to imperative statement
let compileTypedQuotation (expr: Expr) : HL.Expr =
    let (stmt, _) = quotationToStmtTyped Map.empty expr
    stmt
