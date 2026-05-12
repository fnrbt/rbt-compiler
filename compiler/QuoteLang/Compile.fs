/// QuoteLang Compiler: F# quotation to IR compiler
/// Translates F# quotations (<@ ... @>) to imperative IR (HighLang)
module Js.QuoteLang.Compile

open System
open System.Reflection
open System.Collections.Generic
open Microsoft.FSharp.Quotations
open Microsoft.FSharp.Quotations.ExprShape
open Microsoft.FSharp.Quotations.Patterns
open Microsoft.FSharp.Quotations.DerivedPatterns
open Microsoft.FSharp.Reflection
open Js.IR.Types
open Js.IR.StructLayout

module Ident = Js.IR.Ident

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
    | TInt16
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

let private zext32To64 (expr: HL.Expr) =
    HL.Op(IAnd W64, [expr; HL.Lit (HL.LInt 0xFFFFFFFFL)])

let private flattenSequential (expr: Expr) =
    let pending = Stack<Expr>()
    let parts = ResizeArray<Expr>()
    pending.Push(expr)
    while pending.Count > 0 do
        match pending.Pop() with
        | Sequential(first, second) ->
            pending.Push(second)
            pending.Push(first)
        | part ->
            parts.Add(part)
    parts |> Seq.toList

let private buildSequential (parts: HL.Expr list) =
    match parts with
    | [] -> HL.Lit(HL.LInt 0L)
    | first :: rest -> rest |> List.fold (fun acc part -> HL.Seq(acc, part)) first

let private compileSequential
    (compileOne: TypeEnv -> Expr -> HL.Expr * TrackedType * TypeEnv)
    (env: TypeEnv)
    (expr: Expr)
    : HL.Expr * TrackedType * TypeEnv =
    let mutable curEnv = env
    let mutable curType = TInt64
    let compiled = ResizeArray<HL.Expr>()
    for part in flattenSequential expr do
        let (imp, typ, nextEnv) = compileOne curEnv part
        compiled.Add(imp)
        curType <- typ
        curEnv <- nextEnv
    (buildSequential (compiled |> Seq.toList), curType, curEnv)

// ============================================================================
// JsVal/HeapVal Pattern Matching Helpers
// ============================================================================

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

// ============================================================================
// Width inference helpers
// ============================================================================

/// Pick operand width from two tracked types: both TInt32 → W32, else W64
let private inferWidth (a: TrackedType) (b: TrackedType) : Width =
    match a, b with
    | TInt32, TInt32 -> W32
    | _ -> W64

/// Result type from an arithmetic operation at a given width
let private resultType (w: Width) : TrackedType =
    match w with W32 -> TInt32 | _ -> TInt64

/// Map F# System.Type to TrackedType
let private typeToTracked (ty: System.Type) : TrackedType =
    if ty = typeof<int32> || ty = typeof<int> then TInt32
    elif ty = typeof<int64> then TInt64
    else TInt64

// ============================================================================
// Quotation to Expr with type tracking
// ============================================================================

/// Compile quotation to HL expression with type tracking
let rec compileExpr (env: TypeEnv) (expr: Expr) : HL.Expr * TrackedType * TypeEnv =
    match expr with
    | DerivedPatterns.Int32 n -> (HL.Lit (HL.LInt (int64 n)), TInt32, env)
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
        (HL.Var (Ident.gen v.Name), typ, env)

    // fromPtr<T>(ptr) - reinterpret pointer as struct
    | Call(None, mi, [ptrExpr]) when mi.Name = "fromPtr" ->
        let (ptrImp, _, env') = compileExpr env ptrExpr
        let structType = mi.GetGenericArguments().[0]
        let layout = getStructLayout structType
        // fromPtr is a no-op - just pass through the pointer with type info
        (ptrImp, TStructPtr layout, env')

    // fromPtrArray<T>(ptr, len) - reinterpret pointer as array
    | Call(None, mi, [ptrExpr; _lenExpr]) when mi.Name = "fromPtrArray" ->
        let (ptrImp, _, env') = compileExpr env ptrExpr
        let elemType = mi.GetGenericArguments().[0]
        let elemLayout = typeToLayout elemType
        (ptrImp, TArrayPtr elemLayout, env')

    // toPtr(value) - extract pointer from typed reference
    | Call(None, mi, [valueExpr]) when mi.Name = "toPtr" ->
        let (valueImp, _, env') = compileExpr env valueExpr
        (valueImp, TPtr, env')

    // load8/load16/load32/load64 (nativeint address)
    | Call(None, mi, [ptrExpr]) when mi.Name = "load8" ->
        let (ptrImp, _, env') = compileExpr env ptrExpr
        (HL.Load(W8, ptrImp), TInt64, env')

    | Call(None, mi, [ptrExpr]) when mi.Name = "load16" ->
        let (ptrImp, _, env') = compileExpr env ptrExpr
        (HL.Load(W16, ptrImp), TInt64, env')

    | Call(None, mi, [ptrExpr]) when mi.Name = "load32" ->
        let (ptrImp, _, env') = compileExpr env ptrExpr
        (HL.Load(W32, ptrImp), TInt64, env')

    | Call(None, mi, [ptrExpr]) when mi.Name = "load64" ->
        let (ptrImp, _, env') = compileExpr env ptrExpr
        (HL.Load(W64, ptrImp), TInt64, env')

    // load8i/load32i/load64i (int64 address)
    | Call(None, mi, [addrExpr]) when mi.Name = "load8i" ->
        let (addrImp, _, env') = compileExpr env addrExpr
        (HL.Load(W8, addrImp), TInt64, env')

    | Call(None, mi, [addrExpr]) when mi.Name = "load16i" ->
        let (addrImp, _, env') = compileExpr env addrExpr
        (HL.Load(W16, addrImp), TInt64, env')

    | Call(None, mi, [addrExpr]) when mi.Name = "load32i" ->
        let (addrImp, _, env') = compileExpr env addrExpr
        (HL.Load(W32, addrImp), TInt64, env')

    | Call(None, mi, [addrExpr]) when mi.Name = "load64i" ->
        let (addrImp, _, env') = compileExpr env addrExpr
        (HL.Load(W64, addrImp), TInt64, env')

    // Ignore - evaluate for side effects, return unit (0)
    | Call(None, mi, [arg]) when mi.Name = "Ignore" ->
        let (argImp, _, env') = compileExpr env arg
        // Evaluate arg for side effects, result is unit (0)
        (HL.Seq(argImp, HL.Lit(HL.LInt 0L)), TInt64, env')

    // store8/store16/store32/store64
    | Call(None, mi, [ptrExpr; valueExpr]) when mi.Name = "store8" ->
        let (ptrImp, _, env') = compileExpr env ptrExpr
        let (valueImp, _, env'') = compileExpr env' valueExpr
        (HL.Store(W8, ptrImp, valueImp), TInt64, env'')

    | Call(None, mi, [ptrExpr; valueExpr]) when mi.Name = "store16" ->
        let (ptrImp, _, env') = compileExpr env ptrExpr
        let (valueImp, _, env'') = compileExpr env' valueExpr
        (HL.Store(W16, ptrImp, valueImp), TInt64, env'')

    | Call(None, mi, [ptrExpr; valueExpr]) when mi.Name = "store32" ->
        let (ptrImp, _, env') = compileExpr env ptrExpr
        let (valueImp, _, env'') = compileExpr env' valueExpr
        (HL.Store(W32, ptrImp, valueImp), TInt64, env'')

    | Call(None, mi, [ptrExpr; valueExpr]) when mi.Name = "store64" ->
        let (ptrImp, _, env') = compileExpr env ptrExpr
        let (valueImp, _, env'') = compileExpr env' valueExpr
        (HL.Store(W64, ptrImp, valueImp), TInt64, env'')

    // store8i/store16i/store32i/store64i (int64 address)
    | Call(None, mi, [addrExpr; valueExpr]) when mi.Name = "store8i" ->
        let (addrImp, _, env') = compileExpr env addrExpr
        let (valueImp, _, env'') = compileExpr env' valueExpr
        (HL.Store(W8, addrImp, valueImp), TInt64, env'')

    | Call(None, mi, [addrExpr; valueExpr]) when mi.Name = "store16i" ->
        let (addrImp, _, env') = compileExpr env addrExpr
        let (valueImp, _, env'') = compileExpr env' valueExpr
        (HL.Store(W16, addrImp, valueImp), TInt64, env'')

    | Call(None, mi, [addrExpr; valueExpr]) when mi.Name = "store32i" ->
        let (addrImp, _, env') = compileExpr env addrExpr
        let (valueImp, _, env'') = compileExpr env' valueExpr
        (HL.Store(W32, addrImp, valueImp), TInt64, env'')

    | Call(None, mi, [addrExpr; valueExpr]) when mi.Name = "store64i" ->
        let (addrImp, _, env') = compileExpr env addrExpr
        let (valueImp, _, env'') = compileExpr env' valueExpr
        (HL.Store(W64, addrImp, valueImp), TInt64, env'')

    // memBarrier - memory fence for lock-free data structures
    | Call(None, mi, []) when mi.Name = "memBarrier" ->
        (HL.Intrinsic(MemBarrier, []), TInt64, env)

    // numToStr - convert heap number to heap string via managed trampoline
    | Call(None, mi, [absPtrExpr]) when mi.Name = "numToStr" ->
        let (absPtrImp, _, env') = compileExpr env absPtrExpr
        (HL.Builtin("num_to_str", [absPtrImp]), TInt64, env')

    // callIndirect1/2/3/4 - indirect function calls (used by Intrinsics and Builtins)
    | Call(None, mi, [funcPtrExpr; arg1Expr]) when mi.Name = "callIndirect1" ->
        let (funcPtrImp, _, env') = compileExpr env funcPtrExpr
        let (arg1Imp, _, env'') = compileExpr env' arg1Expr
        (HL.Call(funcPtrImp, [arg1Imp]), TInt64, env'')

    | Call(None, mi, [funcPtrExpr; arg1Expr; arg2Expr]) when mi.Name = "callIndirect2" ->
        let (funcPtrImp, _, env') = compileExpr env funcPtrExpr
        let (arg1Imp, _, env'') = compileExpr env' arg1Expr
        let (arg2Imp, _, env''') = compileExpr env'' arg2Expr
        (HL.Call(funcPtrImp, [arg1Imp; arg2Imp]), TInt64, env''')

    | Call(None, mi, [funcPtrExpr; arg1Expr; arg2Expr; arg3Expr]) when mi.Name = "callIndirect3" ->
        let (funcPtrImp, _, env') = compileExpr env funcPtrExpr
        let (arg1Imp, _, env'') = compileExpr env' arg1Expr
        let (arg2Imp, _, env''') = compileExpr env'' arg2Expr
        let (arg3Imp, _, env'''') = compileExpr env''' arg3Expr
        (HL.Call(funcPtrImp, [arg1Imp; arg2Imp; arg3Imp]), TInt64, env'''')

    | Call(None, mi, [funcPtrExpr; arg1Expr; arg2Expr; arg3Expr; arg4Expr]) when mi.Name = "callIndirect4" ->
        let (funcPtrImp, _, env') = compileExpr env funcPtrExpr
        let (arg1Imp, _, env'') = compileExpr env' arg1Expr
        let (arg2Imp, _, env''') = compileExpr env'' arg2Expr
        let (arg3Imp, _, env'''') = compileExpr env''' arg3Expr
        let (arg4Imp, _, env''''') = compileExpr env'''' arg4Expr
        (HL.Call(funcPtrImp, [arg1Imp; arg2Imp; arg3Imp; arg4Imp]), TInt64, env''''')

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
        let (valueImp, _, env') = compileExpr env valueExpr
        (HL.Builtin("AllocPtrSet", [valueImp]), TInt64, env')

    // heapBase() - get heap base register (R14)
    | Call(None, mi, []) when mi.Name = "heapBase" ->
        (HL.Builtin("HeapBase", []), TInt64, env)

    // contextBase() - get context pointer register (R13)
    | Call(None, mi, []) when mi.Name = "contextBase" ->
        (HL.Builtin("CtxPtr", []), TInt64, env)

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
        let (objImp, objType, env') = compileExpr env objExpr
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
        let (arrImp, arrType, env') = compileExpr env arrExpr
        let (idxImp, _, env'') = compileExpr env' idxExpr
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
        let (leftImp, leftTy, env') = compileExpr env left
        let (rightImp, rightTy, env'') = compileExpr env' right
        let w = inferWidth leftTy rightTy
        (HL.Op(IAdd w, [leftImp; rightImp]), resultType w, env'')

    | SpecificCall <@ (-) @> (_, _, [left; right]) ->
        let (leftImp, leftTy, env') = compileExpr env left
        let (rightImp, rightTy, env'') = compileExpr env' right
        let w = inferWidth leftTy rightTy
        (HL.Op(ISub w, [leftImp; rightImp]), resultType w, env'')

    | SpecificCall <@ (*) @> (_, _, [left; right]) ->
        let (leftImp, leftTy, env') = compileExpr env left
        let (rightImp, rightTy, env'') = compileExpr env' right
        let w = inferWidth leftTy rightTy
        (HL.Op(IMul w, [leftImp; rightImp]), resultType w, env'')

    | SpecificCall <@ (/) @> (_, _, [left; right]) ->
        let (leftImp, leftTy, env') = compileExpr env left
        let (rightImp, rightTy, env'') = compileExpr env' right
        let w = inferWidth leftTy rightTy
        (HL.Op(IDiv w, [leftImp; rightImp]), resultType w, env'')

    | SpecificCall <@ (%) @> (_, _, [left; right]) ->
        let (leftImp, leftTy, env') = compileExpr env left
        let (rightImp, rightTy, env'') = compileExpr env' right
        let w = inferWidth leftTy rightTy
        (HL.Op(IRem w, [leftImp; rightImp]), resultType w, env'')

    // Unary negation: -x becomes 0 - x
    | Call(None, mi, [arg]) when mi.Name = "op_UnaryNegation" ->
        let (argImp, argTy, env') = compileExpr env arg
        let w = inferWidth argTy argTy
        (HL.Op(ISub w, [HL.Lit (HL.LInt 0L); argImp]), resultType w, env')

    // Comparisons
    | SpecificCall <@ (=) @> (_, _, [left; right]) ->
        let (leftImp, leftTy, env') = compileExpr env left
        let (rightImp, rightTy, env'') = compileExpr env' right
        let w = inferWidth leftTy rightTy
        (HL.Op(ICmp(w, Eq), [leftImp; rightImp]), TInt64, env'')

    | SpecificCall <@ (<>) @> (_, _, [left; right]) ->
        let (leftImp, leftTy, env') = compileExpr env left
        let (rightImp, rightTy, env'') = compileExpr env' right
        let w = inferWidth leftTy rightTy
        (HL.Op(ICmp(w, Ne), [leftImp; rightImp]), TInt64, env'')

    | SpecificCall <@ (<) @> (_, _, [left; right]) ->
        let (leftImp, leftTy, env') = compileExpr env left
        let (rightImp, rightTy, env'') = compileExpr env' right
        let w = inferWidth leftTy rightTy
        (HL.Op(ICmp(w, Lt), [leftImp; rightImp]), TInt64, env'')

    | SpecificCall <@ (<=) @> (_, _, [left; right]) ->
        let (leftImp, leftTy, env') = compileExpr env left
        let (rightImp, rightTy, env'') = compileExpr env' right
        let w = inferWidth leftTy rightTy
        (HL.Op(ICmp(w, Le), [leftImp; rightImp]), TInt64, env'')

    | SpecificCall <@ (>) @> (_, _, [left; right]) ->
        let (leftImp, leftTy, env') = compileExpr env left
        let (rightImp, rightTy, env'') = compileExpr env' right
        let w = inferWidth leftTy rightTy
        (HL.Op(ICmp(w, Gt), [leftImp; rightImp]), TInt64, env'')

    | SpecificCall <@ (>=) @> (_, _, [left; right]) ->
        let (leftImp, leftTy, env') = compileExpr env left
        let (rightImp, rightTy, env'') = compileExpr env' right
        let w = inferWidth leftTy rightTy
        (HL.Op(ICmp(w, Ge), [leftImp; rightImp]), TInt64, env'')

    // Bitwise operations
    | SpecificCall <@ (&&&) @> (_, _, [left; right]) ->
        let (leftImp, leftTy, env') = compileExpr env left
        let (rightImp, rightTy, env'') = compileExpr env' right
        let w = inferWidth leftTy rightTy
        (HL.Op(IAnd w, [leftImp; rightImp]), resultType w, env'')

    | SpecificCall <@ (|||) @> (_, _, [left; right]) ->
        let (leftImp, leftTy, env') = compileExpr env left
        let (rightImp, rightTy, env'') = compileExpr env' right
        let w = inferWidth leftTy rightTy
        (HL.Op(IOr w, [leftImp; rightImp]), resultType w, env'')

    | SpecificCall <@ (^^^) @> (_, _, [left; right]) ->
        let (leftImp, leftTy, env') = compileExpr env left
        let (rightImp, rightTy, env'') = compileExpr env' right
        let w = inferWidth leftTy rightTy
        (HL.Op(IXor w, [leftImp; rightImp]), resultType w, env'')

    | SpecificCall <@ (<<<) @> (_, _, [left; right]) ->
        let (leftImp, leftTy, env') = compileExpr env left
        let (rightImp, rightTy, env'') = compileExpr env' right
        let w = inferWidth leftTy rightTy
        (HL.Op(IShl w, [leftImp; rightImp]), resultType w, env'')

    | SpecificCall <@ (>>>) @> (_, _, [left; right]) ->
        let (leftImp, leftTy, env') = compileExpr env left
        let (rightImp, rightTy, env'') = compileExpr env' right
        let w = inferWidth leftTy rightTy
        (HL.Op(IShr w, [leftImp; rightImp]), resultType w, env'')

    // Bitwise NOT (~~~)
    | SpecificCall <@ (~~~) @> (_, _, [arg]) ->
        let (argImp, argTy, env') = compileExpr env arg
        let w = inferWidth argTy argTy
        // Implement as XOR with -1 (all bits set)
        (HL.Op(IXor w, [argImp; HL.Lit (HL.LInt -1L)]), resultType w, env')

    // ========================================================================
    // Conditional expressions (if-then-else, &&, ||)
    // ========================================================================

    // If-then-else as expression
    | IfThenElse(cond, thenExpr, elseExpr) ->
        // Check if this is a JsVal or HeapVal match expression
        if isJsValMatch expr then
            compileJsValMatch env expr
        elif isHeapValMatch expr then
            compileHeapValMatch env expr
        else
            let (condImp, _, env') = compileExpr env cond
            let (thenImp, thenType, env'') = compileExpr env' thenExpr
            let (elseImp, _, env''') = compileExpr env'' elseExpr
            // Case codegen normalizes both tagged (4/5) and C-booleans (0/1) via OR 4
            (HL.If(condImp, thenImp, elseImp), thenType, env''')

    // Boolean && (short-circuit AND) - F# compiles to IfThenElse but we can also match directly
    | SpecificCall <@ (&&) @> (_, _, [left; right]) ->
        let (leftImp, _, env') = compileExpr env left
        let (rightImp, _, env'') = compileExpr env' right
        // a && b = if a then b else false
        (HL.If(leftImp, rightImp, HL.Lit (HL.LInt 0L)), TInt64, env'')

    // Boolean || (short-circuit OR)
    | SpecificCall <@ (||) @> (_, _, [left; right]) ->
        let (leftImp, _, env') = compileExpr env left
        let (rightImp, _, env'') = compileExpr env' right
        // a || b = if a then true (1) else b
        (HL.If(leftImp, HL.Lit (HL.LInt 1L), rightImp), TInt64, env'')

    // Boolean not
    | SpecificCall <@ not @> (_, _, [arg]) ->
        let (argImp, _, env') = compileExpr env arg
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
                compileExpr env substituted
            else
                // Body doesn't use param (e.g., ignore) - evaluate arg for side effects, then body
                let (argImp, _, env') = compileExpr env arg
                let (bodyImp, bodyType, env'') = compileExpr env' body
                (HL.Seq(argImp, bodyImp), bodyType, env'')
        | _ ->
            // Non-lambda function - compile arg and func, then use CallIndirect
            let (argImp, argType, env') = compileExpr env arg
            let (funcImp, _, env'') = compileExpr env' func
            (HL.Call(funcImp, [argImp]), TInt64, env'')

    // int64: 'T -> int64 (type conversion)
    | Call(None, mi, [arg]) when mi.Name = "ToInt64" || (mi.Name = "op_Explicit" && mi.ReturnType = typeof<int64>) ->
        let (argImp, argType, env') = compileExpr env arg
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
        | TInt16 ->
            // Zero extend 16-bit to 64-bit: mask with 0xFFFF (unsigned code units)
            (HL.Op(IAnd W64, [argImp; HL.Lit (HL.LInt 0xFFFFL)]), TInt64, env')
        | _ -> (argImp, TInt64, env')  // Already 64-bit or unknown

    // int32: 'T -> int32 (type conversion)
    | Call(None, mi, [arg]) when mi.Name = "ToInt32" || mi.Name = "ToInt" ->
        let (argImp, argType, env') = compileExpr env arg
        // Sign-extend from 32 to 64 bits: shift left 32, arithmetic shift right 32
        let shifted = HL.Op(IShl W64, [argImp; HL.Lit (HL.LInt 32L)])
        (HL.Op(IShr W64, [shifted; HL.Lit (HL.LInt 32L)]), TInt32, env')

    // ========================================================================
    // Typed pointer functions (from TypedPtr module)
    // ========================================================================

    // deref: Ptr<'T> -> 'T (load through typed pointer)
    // Also matches: !*p (op_TwiddleBangMultiply)
    | Call(None, mi, [ptrExpr]) when mi.Name = "deref" || mi.Name = "op_TwiddleBangMultiply" ->
        let (ptrImp, ptrType, env') = compileExpr env ptrExpr
        // Get element type from generic arg of Ptr<'T>
        let elemType = mi.GetGenericArguments().[0]
        let elemLayout = typeToLayout elemType
        let elemSize = layoutSize elemLayout
        let loadWidth = match elemSize with
                        | 1 -> W8
                        | 2 -> W16
                        | 4 -> W32
                        | 8 -> W64
                        | _ -> W64
        let resultType = match elemSize with
                         | 1 -> TInt8
                         | 2 -> TInt16
                         | 4 -> TInt32
                         | _ -> TInt64
        (HL.Load(loadWidth, ptrImp), resultType, env')

    // fieldPtr: ('T -> 'F) -> Ptr<'T> -> Ptr<'F> (get pointer to struct field)
    // Also matches: p .*-> (fun x -> x.Field) (op_DotMultiplyMinusGreater)
    | Call(None, mi, [fieldLambda; ptrExpr]) when mi.Name = "fieldPtr" ->
        let (ptrImp, ptrType, env') = compileExpr env ptrExpr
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
        let (ptrImp, ptrType, env') = compileExpr env ptrExpr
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
        let (arrImp, arrType, env') = compileExpr env arrExpr
        let (idxImp, _, env'') = compileExpr env' idxExpr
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
        let (ptrImp, ptrType, env') = compileExpr env ptrExpr
        let (offsetImp, _, env'') = compileExpr env' offsetExpr
        let addr = HL.Op(IAdd W64, [ptrImp; offsetImp])
        (addr, ptrType, env'')  // Preserve pointer type

    // p .+. offset (op_DotPlusDot)
    | Call(None, mi, [ptrExpr; offsetExpr]) when mi.Name = "op_DotPlusDot" ->
        let (ptrImp, ptrType, env') = compileExpr env ptrExpr
        let (offsetImp, _, env'') = compileExpr env' offsetExpr
        let addr = HL.Op(IAdd W64, [ptrImp; offsetImp])
        (addr, ptrType, env'')

    // ptr<'T>(addr) - create typed pointer from raw address
    | Call(None, mi, [addrExpr]) when mi.Name = "ptr" ->
        let (addrImp, _, env') = compileExpr env addrExpr
        let elemType = mi.GetGenericArguments().[0]
        let elemLayout = typeToLayout elemType
        let resultType = match elemLayout with
                         | Struct s -> TStructPtr s
                         | _ -> TPtr
        (addrImp, resultType, env')

    // header(addr) - typed pointer constructor wrapper used by accessor modules
    | Call(None, mi, [addrExpr]) when mi.Name = "header" ->
        let (addrImp, _, env') = compileExpr env addrExpr
        if not mi.ReturnType.IsGenericType then
            failwithf "header wrapper must return Ptr<_>, got %A" mi.ReturnType
        let elemType = mi.ReturnType.GetGenericArguments().[0]
        let elemLayout = typeToLayout elemType
        let resultType =
            match elemLayout with
            | Struct s -> TStructPtr s
            | _ -> TPtr
        (addrImp, resultType, env')

    // Typed field-pointer wrappers used by memory accessor modules
    | Call(None, mi, [ptrExpr])
        when mi.Name = "propCountPtr"
          || mi.Name = "objectSizePtr"
          || mi.Name = "flagsPtr"
          || mi.Name = "validityCellIdxPtr"
          || mi.Name = "nameHashPtr"
          || mi.Name = "slotIndexPtr"
          || mi.Name = "nameStrPtr"
          || mi.Name = "nameSymbolPtr" ->
        let (ptrImp, _, env') = compileExpr env ptrExpr
        let structType =
            let pt = mi.GetParameters().[0].ParameterType
            if pt.IsGenericType then pt.GetGenericArguments().[0]
            else failwithf "Expected Ptr<_> parameter for %s, got %A" mi.Name pt
        let fieldName =
            match mi.Name with
            | "propCountPtr" -> "PropCount"
            | "objectSizePtr" -> "ObjectSize"
            | "flagsPtr" -> "Flags"
            | "validityCellIdxPtr" -> "ValidityCellIdx"
            | "nameHashPtr" -> "NameHash"
            | "slotIndexPtr" -> "SlotIndex"
            | "nameStrPtr" -> "NameStr"
            | "nameSymbolPtr" -> "NameSymbol"
            | _ -> failwithf "Unhandled typed ptr wrapper %s" mi.Name
        let structLayout = getStructLayout structType
        match findField structLayout fieldName with
        | Some field ->
            let ptr =
                if field.Offset = 0 then ptrImp
                else HL.Op(IAdd W64, [ptrImp; HL.Lit(HL.LInt(int64 field.Offset))])
            let resultType =
                match field.Type with
                | Struct s -> TStructPtr s
                | _ -> TPtr
            (ptr, resultType, env')
        | None ->
            failwithf "Field '%s' not found in struct '%s'" fieldName structLayout.Name

    // Shape.props(hdr) - array view over property descriptors in a shape block
    | Call(None, mi, [hdrExpr]) when mi.Name = "props" ->
        let (hdrImp, _, env') = compileExpr env hdrExpr
        let baseAddr = HL.Op(IAdd W64, [hdrImp; HL.Lit(HL.LInt Js.QuoteLang.TypedPtr.Sizes.ShapeHeader)])
        let elemLayout = typeToLayout typeof<Js.QuoteLang.TypedPtr.NativePropDescriptor>
        (baseAddr, TArrayPtr elemLayout, env')

    // Shape.propPtr(hdr, i) - pointer to property descriptor in a shape block
    | Call(None, mi, [hdrExpr; idxExpr]) when mi.Name = "propPtr" ->
        let (hdrImp, _, env') = compileExpr env hdrExpr
        let (idxImp, _, env'') = compileExpr env' idxExpr
        let baseAddr = HL.Op(IAdd W64, [hdrImp; HL.Lit(HL.LInt Js.QuoteLang.TypedPtr.Sizes.ShapeHeader)])
        let scaledIdx = HL.Op(IMul W64, [idxImp; HL.Lit(HL.LInt Js.QuoteLang.TypedPtr.Sizes.ShapePropDesc)])
        let addr = HL.Op(IAdd W64, [baseAddr; scaledIdx])
        let resultType =
            match typeToLayout typeof<Js.QuoteLang.TypedPtr.NativePropDescriptor> with
            | Struct s -> TStructPtr s
            | _ -> TPtr
        (addr, resultType, env'')

    // Shape.nextBlockPtr(hdr) - pointer to overflow link slot in a shape block
    | Call(None, mi, [hdrExpr]) when mi.Name = "nextBlockPtr" ->
        let (hdrImp, _, env') = compileExpr env hdrExpr
        let linkOffset =
            Js.QuoteLang.TypedPtr.Sizes.ShapeHeader
            + int64 Js.QuoteLang.TypedPtr.Sizes.ShapePropsPerBlock * Js.QuoteLang.TypedPtr.Sizes.ShapePropDesc
        let addr = HL.Op(IAdd W64, [hdrImp; HL.Lit(HL.LInt linkOffset)])
        (addr, TPtr, env')

    // arr<'T>(base, len) - create typed array from base + length
    | Call(None, mi, [baseExpr; _lenExpr]) when mi.Name = "arr" ->
        let (baseImp, _, env') = compileExpr env baseExpr
        let elemType = mi.GetGenericArguments().[0]
        let elemLayout = typeToLayout elemType
        (baseImp, TArrayPtr elemLayout, env')

    // raw(ptr) - extract raw address from typed pointer
    | Call(None, mi, [ptrExpr]) when mi.Name = "raw" ->
        let (ptrImp, _, env') = compileExpr env ptrExpr
        (ptrImp, TInt64, env')

    // cast<'U>(ptr) - cast pointer type
    | Call(None, mi, [ptrExpr]) when mi.Name = "cast" ->
        let (ptrImp, _, env') = compileExpr env ptrExpr
        let targetType = mi.GetGenericArguments().[0]  // First generic arg is target type
        let targetLayout = typeToLayout targetType
        let resultType = match targetLayout with
                         | Struct s -> TStructPtr s
                         | _ -> TPtr
        (ptrImp, resultType, env')

    // basePtr(arr) - get base pointer from array
    | Call(None, mi, [arrExpr]) when mi.Name = "basePtr" ->
        let (arrImp, arrType, env') = compileExpr env arrExpr
        let elemType = mi.GetGenericArguments().[0]
        let elemLayout = typeToLayout elemType
        let resultType = match elemLayout with
                         | Struct s -> TStructPtr s
                         | _ -> TPtr
        (arrImp, resultType, env')

    // arrLen(arr) - get array length
    | Call(None, mi, [arrExpr]) when mi.Name = "arrLen" ->
        let (arrImp, _, env') = compileExpr env arrExpr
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
        let (argImp, _, env') = compileExpr env arg
        // The discriminator returns the raw value - pattern matching extracts the DU case
        (argImp, TJsVal, env')

    // heapVal: int64 -> HeapVal (discriminate by header tag byte)
    | Call(None, mi, [arg]) when mi.Name = "heapVal" && mi.DeclaringType.Name = "JsTypes" ->
        let (argImp, _, env') = compileExpr env arg
        // The discriminator returns the raw pointer - pattern matching extracts the DU case
        (argImp, THeapVal, env')

    // toRaw: JsVal -> int64 (convert DU back to raw)
    | Call(None, mi, [arg]) when mi.Name = "toRaw" && mi.DeclaringType.Name = "JsTypes" ->
        let (argImp, _, env') = compileExpr env arg
        (argImp, TInt64, env')

    // ========================================================================
    // Builtin call recognition (MethodInfo-based)
    // ========================================================================

    // Check if this is a call to a registered builtin marker function
    | Call(None, mi, args) when isRegisteredBuiltin mi ->
        let compiledArgs = args |> List.map (fun a ->
            let (imp, _, _) = compileExpr env a
            imp)
        let retType = typeToTracked mi.ReturnType
        (HL.Builtin(mi.Name, compiledArgs), retType, env)

    // UnionCaseTest - for pattern matching on DUs
    // Returns comparison result (used in If condition)
    | UnionCaseTest(target, unionCase) ->
        let (targetImp, _, _) = compileExpr env target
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
        let (addrImp, _, env') = compileExpr env addrExpr
        (addrImp, TStructPtr (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsObjectHeader>), env')

    // JsObject.slots: Ptr<JsObjectHeader> -> int64 -> Arr<JsObjectSlot>
    | Call(None, mi, [hdrExpr; nExpr]) when mi.Name = "slots" && mi.DeclaringType.Name = "JsObject" ->
        let (hdrImp, _, env') = compileExpr env hdrExpr
        let (_, _, env'') = compileExpr env' nExpr  // n is for type info only
        let slotsAddr = HL.Op(IAdd W64, [hdrImp; HL.Lit (HL.LInt 4L)])  // ObjectHeader = 4 bytes
        (slotsAddr, TArrayPtr (Struct (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsObjectSlot>)), env'')

    // JsObject.shapeId: Ptr<JsObjectHeader> -> int32
    | Call(None, mi, [hdrExpr]) when mi.Name = "shapeId" && mi.DeclaringType.Name = "JsObject" ->
        let (hdrImp, _, env') = compileExpr env hdrExpr
        (HL.Load(W32, hdrImp), TInt32, env')  // ShapeId is at offset 0

    // JsArray.header: int64 -> Ptr<JsArrayHeader>
    | Call(None, mi, [addrExpr]) when mi.Name = "header" && mi.DeclaringType.Name = "JsArray" ->
        let (addrImp, _, env') = compileExpr env addrExpr
        (addrImp, TStructPtr (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsArrayHeader>), env')

    // JsArray.elems: Ptr<JsArrayHeader> -> Arr<JsArrayElem>
    | Call(None, mi, [hdrExpr]) when mi.Name = "elems" && mi.DeclaringType.Name = "JsArray" ->
        let (hdrImp, _, env') = compileExpr env hdrExpr
        // Elements start after 8-byte header (packed:4 + companion:4)
        let elemsAddr = HL.Op(IAdd W64, [hdrImp; HL.Lit (HL.LInt 8L)])
        (elemsAddr, TArrayPtr (Struct (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsArrayElem>)), env')

    // JsArray.elemsN: Ptr<JsArrayHeader> -> int64 -> Arr<JsArrayElem>
    | Call(None, mi, [hdrExpr; _nExpr]) when mi.Name = "elemsN" && mi.DeclaringType.Name = "JsArray" ->
        let (hdrImp, _, env') = compileExpr env hdrExpr
        let elemsAddr = HL.Op(IAdd W64, [hdrImp; HL.Lit (HL.LInt 8L)])
        (elemsAddr, TArrayPtr (Struct (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsArrayElem>)), env')

    // JsArray.tag: Ptr<JsArrayHeader> -> int32 (low byte of packed header)
    | Call(None, mi, [hdrExpr]) when mi.Name = "tag" && mi.DeclaringType.Name = "JsArray" ->
        let (hdrImp, _, env') = compileExpr env hdrExpr
        (HL.Load(W8, hdrImp), TInt32, env')  // Tag is byte 0 of packed header

    // JsArray.length: Ptr<JsArrayHeader> -> int32 (bits 16-31 of packed header)
    | Call(None, mi, [hdrExpr]) when mi.Name = "length" && mi.DeclaringType.Name = "JsArray" ->
        let (hdrImp, _, env') = compileExpr env hdrExpr
        let headerWord = HL.Load(W32, hdrImp)  // Packed header at offset 0
        (HL.Op(IShrU W64, [headerWord; HL.Lit (HL.LInt 16L)]), TInt32, env')

    // JsArray.setLength: Ptr<JsArrayHeader> -> int32 -> unit (update bits 16-31 of packed header)
    | Call(None, mi, [hdrExpr; lenExpr]) when mi.Name = "setLength" && mi.DeclaringType.Name = "JsArray" ->
        let (hdrImp, _, env') = compileExpr env hdrExpr
        let (lenImp, _, env'') = compileExpr env' lenExpr
        // Read current header, clear length bits, OR in new length
        let curHeader = HL.Load(W32, hdrImp)
        let cleared = HL.Op(IAnd W64, [curHeader; HL.Lit (HL.LInt 0xFFFFL)])
        let shiftedLen = HL.Op(IShl W64, [lenImp; HL.Lit (HL.LInt 16L)])
        let newHeader = HL.Op(IOr W64, [cleared; shiftedLen])
        (HL.Store(W32, hdrImp, newHeader), TInt64, env'')

    // JsString.header: int64 -> Ptr<JsStringHeader>
    | Call(None, mi, [addrExpr]) when mi.Name = "header" && mi.DeclaringType.Name = "JsString" ->
        let (addrImp, _, env') = compileExpr env addrExpr
        (addrImp, TStructPtr (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsStringHeader>), env')

    // JsString.chars: Ptr<JsStringHeader> -> Arr<JsStringChar>
    | Call(None, mi, [hdrExpr]) when mi.Name = "chars" && mi.DeclaringType.Name = "JsString" ->
        let (hdrImp, _, env') = compileExpr env hdrExpr
        let charsAddr = HL.Op(IAdd W64, [hdrImp; HL.Lit (HL.LInt 4L)])  // StringHeader = 4 bytes (packed)
        (charsAddr, TArrayPtr (Struct (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsStringChar>)), env')

    // JsString.charsN: Ptr<JsStringHeader> -> int64 -> Arr<JsStringChar>
    | Call(None, mi, [hdrExpr; _nExpr]) when mi.Name = "charsN" && mi.DeclaringType.Name = "JsString" ->
        let (hdrImp, _, env') = compileExpr env hdrExpr
        let charsAddr = HL.Op(IAdd W64, [hdrImp; HL.Lit (HL.LInt 4L)])  // StringHeader = 4 bytes (packed)
        (charsAddr, TArrayPtr (Struct (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsStringChar>)), env')

    // JsString.tag: Ptr<JsStringHeader> -> int32 (low byte of packed header)
    | Call(None, mi, [hdrExpr]) when mi.Name = "tag" && mi.DeclaringType.Name = "JsString" ->
        let (hdrImp, _, env') = compileExpr env hdrExpr
        (HL.Load(W8, hdrImp), TInt32, env')  // Tag is byte 0 of packed header

    // JsString.length: Ptr<JsStringHeader> -> int32 (bits 16-31 of packed header)
    | Call(None, mi, [hdrExpr]) when mi.Name = "length" && mi.DeclaringType.Name = "JsString" ->
        let (hdrImp, _, env') = compileExpr env hdrExpr
        let headerWord = HL.Load(W32, hdrImp)  // Packed header at offset 0
        (HL.Op(IShrU W64, [headerWord; HL.Lit (HL.LInt 16L)]), TInt32, env')

    // JsNumber.header: int64 -> Ptr<JsNumberHeader>
    | Call(None, mi, [addrExpr]) when mi.Name = "header" && mi.DeclaringType.Name = "JsNumber" ->
        let (addrImp, _, env') = compileExpr env addrExpr
        (addrImp, TStructPtr (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsNumberHeader>), env')

    // JsNumber.valuePtr: Ptr<JsNumberHeader> -> Ptr<JsNumberValue>
    | Call(None, mi, [hdrExpr]) when mi.Name = "valuePtr" && mi.DeclaringType.Name = "JsNumber" ->
        let (hdrImp, _, env') = compileExpr env hdrExpr
        let valAddr = HL.Op(IAdd W64, [hdrImp; HL.Lit (HL.LInt 4L)])  // NumberHeader = 4 bytes (tag only)
        (valAddr, TStructPtr (getStructLayout typeof<Js.QuoteLang.TypedPtr.JsNumberValue>), env')

    // JsNumber.bits: Ptr<JsNumberHeader> -> int64
    | Call(None, mi, [hdrExpr]) when mi.Name = "bits" && mi.DeclaringType.Name = "JsNumber" ->
        let (hdrImp, _, env') = compileExpr env hdrExpr
        let bitsAddr = HL.Op(IAdd W64, [hdrImp; HL.Lit (HL.LInt 4L)])
        (HL.Load(W64, bitsAddr), TInt64, env')

    // JsNumber.setBits: Ptr<JsNumberHeader> -> int64 -> unit
    | Call(None, mi, [hdrExpr; bitsExpr]) when mi.Name = "setBits" && mi.DeclaringType.Name = "JsNumber" ->
        let (hdrImp, _, env') = compileExpr env hdrExpr
        let (bitsImp, _, env'') = compileExpr env' bitsExpr
        let bitsAddr = HL.Op(IAdd W64, [hdrImp; HL.Lit (HL.LInt 4L)])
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
            let (ptrImp, _, env') = compileExpr env ptrExpr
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
            let (valueImp, valueType, env') = compileExpr env value
            let env'' = Map.add var.Name valueType env'
            let bodyExpr = Expr.FieldGet(Expr.Var var, fi)
            let (bodyImp, bodyType, env''') = compileExpr env'' bodyExpr
            (HL.Let([Ident.gen var.Name], valueImp, bodyImp), bodyType, env''')

    // General Let expression handler
    | Let(var, value, body) ->
        let (valueImp, valueType, env') = compileExpr env value
        let env'' = Map.add var.Name valueType env'
        let (bodyImp, bodyType, env''') = compileExpr env'' body
        (HL.Let([Ident.gen var.Name], valueImp, bodyImp), bodyType, env''')

    // FieldGet on a struct variable - load from the struct's address + field offset
    // This handles accessing fields on struct values stored in variables
    | FieldGet(Some(Var v), fi) ->
        match Map.tryFind v.Name env with
        | Some (TStructPtr structLayout) ->
            match findField structLayout fi.Name with
            | Some field ->
                let varRef = HL.Var (Ident.gen v.Name)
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
            let varRef = HL.Var (Ident.gen v.Name)
            (varRef, TInt64, env)

    // ========================================================================
    // High-level JsVal helpers (inline compilation)
    // ========================================================================

    // mkSmi: (n: int32) -> int32 = (n << 3) | 1
    // Use W64 to preserve sign through 64-bit registers (32-bit ops zero-extend upper bits)
    | Call(None, mi, [arg]) when mi.Name = "mkSmi" ->
        let (argImp, _argTy, env') = compileExpr env arg
        let retTy = typeToTracked mi.ReturnType
        let shifted = HL.Op(IShl W64, [argImp; HL.Lit (HL.LInt 3L)])
        (HL.Op(IOr W64, [shifted; HL.Lit (HL.LInt 1L)]), retTy, env')

    // decodeSmi: (v: int32) -> int32 = v >>> 3 (arithmetic right shift)
    // The 32-bit Smi is zero-extended in a 64-bit register, so we must
    // sign-extend to 64-bit first, then arithmetic shift right by 3.
    | Call(None, mi, [arg]) when mi.Name = "decodeSmi" ->
        let (argImp, _argTy, env') = compileExpr env arg
        let retTy = typeToTracked mi.ReturnType
        let signExt = HL.Op(IShl W64, [argImp; HL.Lit (HL.LInt 32L)])
        let signExt = HL.Op(IShr W64, [signExt; HL.Lit (HL.LInt 32L)])
        (HL.Op(IShr W64, [signExt; HL.Lit (HL.LInt 3L)]), retTy, env')

    // toAbsolute: (offset: int32) -> int64 = offset + heapBase
    // Offsets are logically 32-bit even if a spilled vreg carries stale high bits.
    | Call(None, mi, [arg]) when mi.Name = "toAbsolute" ->
        let (argImp, _, env') = compileExpr env arg
        (HL.Op(IAdd W64, [zext32To64 argImp; HL.Builtin("HeapBase", [])]), TInt64, env')

    // toOffset: (absPtr: int64) -> int32 = absPtr - heapBase
    | Call(None, mi, [arg]) when mi.Name = "toOffset" ->
        let (argImp, _, env') = compileExpr env arg
        let retTy = typeToTracked mi.ReturnType
        (HL.Op(ISub W64, [argImp; HL.Builtin("HeapBase", [])]), retTy, env')

    // signExtend32: int64 -> int64 = (x << 32) >> 32
    | Call(None, mi, [arg]) when mi.Name = "signExtend32" ->
        let (argImp, _, env') = compileExpr env arg
        let shifted = HL.Op(IShl W64, [argImp; HL.Lit (HL.LInt 32L)])
        (HL.Op(IShr W64, [shifted; HL.Lit (HL.LInt 32L)]), TInt64, env')

    // inRange: int64 -> int64 -> int64 -> int64 = (value >= lo && value < hi) ? 1 : 0
    | Call(None, mi, [valueExpr; loExpr; hiExpr]) when mi.Name = "inRange" ->
        let (valueImp, _, env') = compileExpr env valueExpr
        let (loImp, _, env'') = compileExpr env' loExpr
        let (hiImp, _, env''') = compileExpr env'' hiExpr
        let geLo = HL.Op(ICmp(W64, Ge), [valueImp; loImp])
        let ltHi = HL.Op(ICmp(W64, Lt), [valueImp; hiImp])
        (HL.Op(IAnd W64, [geLo; ltHi]), TInt64, env''')

    // ========================================================================
    // Str module: high-level string operations
    // ========================================================================

    // Str.open_: int64 → int64 (heap offset → absolute pointer)
    | Call(None, mi, [arg]) when mi.Name = "open_" && mi.DeclaringType.Name = "Str" ->
        let (argImp, _, env') = compileExpr env arg
        (HL.Op(IAdd W64, [zext32To64 argImp; HL.Builtin("HeapBase", [])]), TInt64, env')

    // Str.length: int64 → int64 (upper 16 bits of header at offset 0)
    | Call(None, mi, [arg]) when mi.Name = "length" && mi.DeclaringType.Name = "Str" ->
        let (argImp, _, env') = compileExpr env arg
        (HL.Op(IShrU W64, [HL.Load(W32, argImp); HL.Lit (HL.LInt 16L)]), TInt64, env')

    // Str.get: int64 → int64 → int64 (load16 at offset 4 + i*2)
    | Call(None, mi, [sExpr; iExpr]) when mi.Name = "get" && mi.DeclaringType.Name = "Str" ->
        let (sImp, _, env') = compileExpr env sExpr
        let (iImp, _, env'') = compileExpr env' iExpr
        let byteOff = HL.Op(IShl W64, [iImp; HL.Lit (HL.LInt 1L)])
        let addr = HL.Op(IAdd W64, [sImp; HL.Op(IAdd W64, [HL.Lit (HL.LInt 4L); byteOff])])
        (HL.Load(W16, addr), TInt64, env'')

    // Str.set: int64 → int64 → int64 → unit (store16 at offset 4 + i*2)
    | Call(None, mi, [sExpr; iExpr; chExpr]) when mi.Name = "set" && mi.DeclaringType.Name = "Str" ->
        let (sImp, _, env') = compileExpr env sExpr
        let (iImp, _, env'') = compileExpr env' iExpr
        let (chImp, _, env''') = compileExpr env'' chExpr
        let byteOff = HL.Op(IShl W64, [iImp; HL.Lit (HL.LInt 1L)])
        let addr = HL.Op(IAdd W64, [sImp; HL.Op(IAdd W64, [HL.Lit (HL.LInt 4L); byteOff])])
        (HL.Store(W16, addr, chImp), TInt64, env''')

    // Str.create: int64 → int64 (alloc + write uniform header, return absolute ptr)
    | Call(None, mi, [lenExpr]) when mi.Name = "create" && mi.DeclaringType.Name = "Str" ->
        let (lenImp, _, env') = compileExpr env lenExpr
        let v = "__str_alloc"
        // header = tag(1) | magic(0x42<<8) | (len << 16)
        let header = HL.Op(IOr W64, [HL.Lit (HL.LInt 0x4201L); HL.Op(IShl W64, [lenImp; HL.Lit (HL.LInt 16L)])])
        (HL.Let([Ident.gen v], HL.Builtin("AllocPtr", []),
            HL.Seq(HL.Store(W32, HL.Var (Ident.gen v), header),
                HL.Var (Ident.gen v))), TInt64, env')

    // Str.finish: int64 → int64 (read len from uniform header, align(4+len*2), bump alloc, return offset)
    | Call(None, mi, [sExpr]) when mi.Name = "finish" && mi.DeclaringType.Name = "Str" ->
        let (sImp, _, env') = compileExpr env sExpr
        // len = load32(s) >>> 16; total = 4 + len*2; aligned = (total+7) & ~7; allocPtrSet(s+aligned); s - heapBase
        let len = HL.Op(IShrU W64, [HL.Load(W32, sImp); HL.Lit (HL.LInt 16L)])
        let byteLen = HL.Op(IShl W64, [len; HL.Lit (HL.LInt 1L)])
        let total = HL.Op(IAdd W64, [HL.Lit (HL.LInt 4L); byteLen])
        let aligned = HL.Op(IAnd W64, [HL.Op(IAdd W64, [total; HL.Lit (HL.LInt 7L)]); HL.Lit (HL.LInt -8L)])
        let bump = HL.Builtin("AllocPtrSet", [HL.Op(IAdd W64, [sImp; aligned])])
        let offset = HL.Op(ISub W64, [sImp; HL.Builtin("HeapBase", [])])
        (HL.Seq(bump, offset), TInt64, env')

    // Str.copy: dst dstOff src srcOff len → unit (W16 copy loop, 2-byte stride)
    | Call(None, mi, [dstExpr; dstOffExpr; srcExpr; srcOffExpr; lenExpr])
        when mi.Name = "copy" && mi.DeclaringType.Name = "Str" ->
        let (dstImp, _, e1) = compileExpr env dstExpr
        let (dstOffImp, _, e2) = compileExpr e1 dstOffExpr
        let (srcImp, _, e3) = compileExpr e2 srcExpr
        let (srcOffImp, _, e4) = compileExpr e3 srcOffExpr
        let (lenImp, _, e5) = compileExpr e4 lenExpr
        // i counts code units; byte offset = (srcOff + i) * 2
        let iVar = "__copy_i"
        let endVar = "__copy_len"
        let srcByteOff = HL.Op(IShl W64, [HL.Op(IAdd W64, [srcOffImp; HL.Var (Ident.gen iVar)]); HL.Lit (HL.LInt 1L)])
        let srcAddr = HL.Op(IAdd W64, [srcImp; HL.Op(IAdd W64, [HL.Lit (HL.LInt 4L); srcByteOff])])
        let dstByteOff = HL.Op(IShl W64, [HL.Op(IAdd W64, [dstOffImp; HL.Var (Ident.gen iVar)]); HL.Lit (HL.LInt 1L)])
        let dstAddr = HL.Op(IAdd W64, [dstImp; HL.Op(IAdd W64, [HL.Lit (HL.LInt 4L); dstByteOff])])
        let copyOne = HL.Store(W16, dstAddr, HL.Load(W16, srcAddr))
        let loopBody =
            HL.If(HL.Op(ICmp(W64, Lt), [HL.Var (Ident.gen iVar); HL.Var (Ident.gen endVar)]),
                HL.Seq(copyOne,
                    HL.Seq(HL.Set(Ident.gen iVar, HL.Op(IAdd W64, [HL.Var (Ident.gen iVar); HL.Lit (HL.LInt 1L)])),
                        HL.Continue 0)),
                HL.Break(0, []))
        (HL.Let([Ident.gen iVar], HL.Lit (HL.LInt 0L),
            HL.Let([Ident.gen endVar], lenImp,
                HL.Loop(loopBody))), TInt64, e5)

    // Str.literal: string → int64 (compile-time string → alloc + W16 stores + finish)
    | Call(None, mi, [Patterns.Value((:? string as s), _)])
        when mi.Name = "literal" && mi.DeclaringType.Name = "Str" ->
        let chars = s.ToCharArray()
        let len = chars.Length
        let v = "__str_lit"
        // allocPtr, write uniform header, write each code unit (W16), align, bump, return offset
        let header = 0x4201L ||| (int64 len <<< 16)  // tag=1 | magic=0x42 | slotCount=len
        let stores = [
            yield HL.Store(W32, HL.Var (Ident.gen v), HL.Lit (HL.LInt header))  // uniform header
            for i = 0 to len - 1 do
                let addr = HL.Op(IAdd W64, [HL.Var (Ident.gen v); HL.Lit (HL.LInt (int64 (4 + i * 2)))])
                yield HL.Store(W16, addr, HL.Lit (HL.LInt (int64 (uint16 chars.[i]))))
        ]
        let alignedSize = (4 + len * 2 + 7) &&& ~~~7
        let bump = HL.Builtin("AllocPtrSet", [HL.Op(IAdd W64, [HL.Var (Ident.gen v); HL.Lit (HL.LInt (int64 alignedSize))])])
        let offset = HL.Op(ISub W64, [HL.Var (Ident.gen v); HL.Builtin("HeapBase", [])])
        let allStmts = stores @ [bump; offset]
        let seqAll = allStmts |> List.rev |> List.reduce (fun acc s -> HL.Seq(s, acc))
        (HL.Let([Ident.gen v], HL.Builtin("AllocPtr", []), seqAll), TInt64, env)

    // Str.sub: int64 → int64 → int64 → int64 (create + W16 copy + finish in one)
    | Call(None, mi, [sExpr; startExpr; lenExpr])
        when mi.Name = "sub" && mi.DeclaringType.Name = "Str" ->
        let (sImp, _, e1) = compileExpr env sExpr
        let (startImp, _, e2) = compileExpr e1 startExpr
        let (lenImp, _, e3) = compileExpr e2 lenExpr
        // newStr = allocPtr(); write uniform header; copy code units (W16); align+bump; return offset
        let v = "__str_sub"
        let iVar = "__sub_i"
        let endVar = "__sub_len"
        // i counts code units; byte offset = (startImp + i) * 2 for src, i * 2 for dst
        let srcByteOff = HL.Op(IShl W64, [HL.Op(IAdd W64, [startImp; HL.Var (Ident.gen iVar)]); HL.Lit (HL.LInt 1L)])
        let srcAddr = HL.Op(IAdd W64, [sImp; HL.Op(IAdd W64, [HL.Lit (HL.LInt 4L); srcByteOff])])
        let dstByteOff = HL.Op(IShl W64, [HL.Var (Ident.gen iVar); HL.Lit (HL.LInt 1L)])
        let dstAddr = HL.Op(IAdd W64, [HL.Var (Ident.gen v); HL.Op(IAdd W64, [HL.Lit (HL.LInt 4L); dstByteOff])])
        let copyOne = HL.Store(W16, dstAddr, HL.Load(W16, srcAddr))
        let loopBody =
            HL.If(HL.Op(ICmp(W64, Lt), [HL.Var (Ident.gen iVar); HL.Var (Ident.gen endVar)]),
                HL.Seq(copyOne,
                    HL.Seq(HL.Set(Ident.gen iVar, HL.Op(IAdd W64, [HL.Var (Ident.gen iVar); HL.Lit (HL.LInt 1L)])),
                        HL.Continue 0)),
                HL.Break(0, []))
        let readLen = HL.Op(IShrU W64, [HL.Load(W32, HL.Var (Ident.gen v)); HL.Lit (HL.LInt 16L)])
        let byteLen = HL.Op(IShl W64, [readLen; HL.Lit (HL.LInt 1L)])
        let total = HL.Op(IAdd W64, [HL.Lit (HL.LInt 4L); byteLen])
        let aligned = HL.Op(IAnd W64, [HL.Op(IAdd W64, [total; HL.Lit (HL.LInt 7L)]); HL.Lit (HL.LInt -8L)])
        let bump = HL.Builtin("AllocPtrSet", [HL.Op(IAdd W64, [HL.Var (Ident.gen v); aligned])])
        let offset = HL.Op(ISub W64, [HL.Var (Ident.gen v); HL.Builtin("HeapBase", [])])
        // header = tag(1) | magic(0x42<<8) | (len << 16)
        let header = HL.Op(IOr W64, [HL.Lit (HL.LInt 0x4201L); HL.Op(IShl W64, [lenImp; HL.Lit (HL.LInt 16L)])])
        (HL.Let([Ident.gen v], HL.Builtin("AllocPtr", []),
            HL.Seq(HL.Store(W32, HL.Var (Ident.gen v), header),
                HL.Let([Ident.gen iVar], HL.Lit (HL.LInt 0L),
                    HL.Let([Ident.gen endVar], lenImp,
                        HL.Seq(HL.Loop(loopBody),
                            HL.Seq(bump, offset)))))), TInt64, e3)

    // Str.find: int64 → int64 → int64 → int64 (find substring, return index or -1)
    | Call(None, mi, [sExpr; searchExpr; fromExpr])
        when mi.Name = "find" && mi.DeclaringType.Name = "Str" ->
        let (sImp, _, e1) = compileExpr env sExpr
        let (searchImp, _, e2) = compileExpr e1 searchExpr
        let (fromImp, _, e3) = compileExpr e2 fromExpr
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
        let sGet idx = HL.Load(W16, HL.Op(IAdd W64, [sImp; HL.Op(IAdd W64, [lit 4L; HL.Op(IShl W64, [idx; lit 1L])])]))
        let srGet idx = HL.Load(W16, HL.Op(IAdd W64, [searchImp; HL.Op(IAdd W64, [lit 4L; HL.Op(IShl W64, [idx; lit 1L])])]))
        // Inner loop: compare bytes
        let innerBody =
            HL.If(HL.Op(ICmp(W64, Lt), [HL.Var (Ident.gen kVar); HL.Var (Ident.gen srLenVar)]),
                HL.Seq(
                    HL.If(HL.Op(ICmp(W64, Ne), [sGet (HL.Op(IAdd W64, [HL.Var (Ident.gen iVar); HL.Var (Ident.gen kVar)])); srGet (HL.Var (Ident.gen kVar))]),
                        HL.Seq(HL.Set(Ident.gen matchVar, lit 0L), HL.Set(Ident.gen kVar, HL.Var (Ident.gen srLenVar))),
                        lit 0L),
                    HL.Seq(HL.Set(Ident.gen kVar, HL.Op(IAdd W64, [HL.Var (Ident.gen kVar); lit 1L])),
                        HL.Continue 0)),
                HL.Break(0, []))
        // Outer loop
        let outerBody =
            HL.If(HL.Op(ICmp(W64, Le), [HL.Var (Ident.gen iVar); HL.Op(ISub W64, [HL.Var (Ident.gen sLenVar); HL.Var (Ident.gen srLenVar)])]),
                HL.Seq(HL.Set(Ident.gen matchVar, lit 1L),
                    HL.Seq(HL.Set(Ident.gen kVar, lit 0L),
                        HL.Seq(HL.Loop(innerBody),
                            HL.Seq(
                                HL.If(HL.Op(ICmp(W64, Eq), [HL.Var (Ident.gen matchVar); lit 1L]),
                                    HL.Seq(
                                        HL.If(HL.Op(ICmp(W64, Eq), [HL.Var (Ident.gen foundVar); lit -1L]),
                                            HL.Set(Ident.gen foundVar, HL.Var (Ident.gen iVar)), lit 0L),
                                        HL.Set(Ident.gen iVar, HL.Var (Ident.gen sLenVar))),
                                    lit 0L),
                                HL.Seq(HL.Set(Ident.gen iVar, HL.Op(IAdd W64, [HL.Var (Ident.gen iVar); lit 1L])),
                                    HL.Continue 0))))),
                HL.Break(0, []))
        let sLen = HL.Op(IShrU W64, [HL.Load(W32, sImp); lit 16L])
        let srLen = HL.Op(IShrU W64, [HL.Load(W32, searchImp); lit 16L])
        (HL.Let([Ident.gen foundVar], lit -1L,
            HL.Let([Ident.gen iVar], fromImp,
                HL.Let([Ident.gen kVar], lit 0L,
                    HL.Let([Ident.gen matchVar], lit 1L,
                        HL.Let([Ident.gen sLenVar], sLen,
                            HL.Let([Ident.gen srLenVar], srLen,
                                HL.Seq(HL.Loop(outerBody), HL.Var (Ident.gen foundVar)))))))), TInt64, e3)

    // Str.char: int64 → int64 (create 1-code-unit string, return JsVal offset)
    | Call(None, mi, [codeExpr]) when mi.Name = "char" && mi.DeclaringType.Name = "Str" ->
        let (codeImp, _, env') = compileExpr env codeExpr
        let v = "__str_char"
        let header = 0x4201L ||| (1L <<< 16)  // tag=1, magic=0x42, slotCount=1
        let storeHeader = HL.Store(W32, HL.Var (Ident.gen v), HL.Lit (HL.LInt header))
        let storeCodeUnit = HL.Store(W16, HL.Op(IAdd W64, [HL.Var (Ident.gen v); HL.Lit (HL.LInt 4L)]), codeImp)
        let bump = HL.Builtin("AllocPtrSet", [HL.Op(IAdd W64, [HL.Var (Ident.gen v); HL.Lit (HL.LInt 8L)])])  // 4+2 aligned to 8
        let offset = HL.Op(ISub W64, [HL.Var (Ident.gen v); HL.Builtin("HeapBase", [])])
        (HL.Let([Ident.gen v], HL.Builtin("AllocPtr", []),
            HL.Seq(storeHeader, HL.Seq(storeCodeUnit, HL.Seq(bump, offset)))), TInt64, env')

    // ========================================================================
    // Utf8 module: code-point-level UTF-8 operations
    // ========================================================================

    // Utf8.decode: dataBase → bytePos → (codePoint << 3) | byteWidth
    | Call(None, mi, [baseExpr; posExpr]) when mi.Name = "decode" && mi.DeclaringType.Name = "Utf8" ->
        let (baseImp, _, e1) = compileExpr env baseExpr
        let (posImp, _, e2) = compileExpr e1 posExpr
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
            HL.Let([Ident.gen b1Var], HL.Load(W8, addr1),
                HL.Let([Ident.gen b2Var], HL.Load(W8, addr2),
                    HL.Let([Ident.gen b3Var], HL.Load(W8, addr3),
                        HL.Let([Ident.gen cpVar],
                            HL.Op(IOr W64, [
                                HL.Op(IOr W64, [
                                    HL.Op(IShl W64, [HL.Op(IAnd W64, [HL.Var (Ident.gen b0Var); lit 0x07L]); lit 18L]);
                                    HL.Op(IShl W64, [HL.Op(IAnd W64, [HL.Var (Ident.gen b1Var); lit 0x3FL]); lit 12L])]);
                                HL.Op(IOr W64, [
                                    HL.Op(IShl W64, [HL.Op(IAnd W64, [HL.Var (Ident.gen b2Var); lit 0x3FL]); lit 6L]);
                                    HL.Op(IAnd W64, [HL.Var (Ident.gen b3Var); lit 0x3FL])])]),
                            HL.Op(IOr W64, [HL.Op(IShl W64, [HL.Var (Ident.gen cpVar); lit 3L]); lit 4L])))))
        let result3byte =
            HL.Let([Ident.gen b1Var], HL.Load(W8, addr1),
                HL.Let([Ident.gen b2Var], HL.Load(W8, addr2),
                    HL.Let([Ident.gen cpVar],
                        HL.Op(IOr W64, [
                            HL.Op(IShl W64, [HL.Op(IAnd W64, [HL.Var (Ident.gen b0Var); lit 0x0FL]); lit 12L]);
                            HL.Op(IOr W64, [
                                HL.Op(IShl W64, [HL.Op(IAnd W64, [HL.Var (Ident.gen b1Var); lit 0x3FL]); lit 6L]);
                                HL.Op(IAnd W64, [HL.Var (Ident.gen b2Var); lit 0x3FL])])]),
                        HL.Op(IOr W64, [HL.Op(IShl W64, [HL.Var (Ident.gen cpVar); lit 3L]); lit 3L]))))
        let result2byte =
            HL.Let([Ident.gen b1Var], HL.Load(W8, addr1),
                HL.Let([Ident.gen cpVar],
                    HL.Op(IOr W64, [
                        HL.Op(IShl W64, [HL.Op(IAnd W64, [HL.Var (Ident.gen b0Var); lit 0x1FL]); lit 6L]);
                        HL.Op(IAnd W64, [HL.Var (Ident.gen b1Var); lit 0x3FL])]),
                    HL.Op(IOr W64, [HL.Op(IShl W64, [HL.Var (Ident.gen cpVar); lit 3L]); lit 2L])))
        let result1byte =
            HL.Op(IOr W64, [HL.Op(IShl W64, [HL.Var (Ident.gen b0Var); lit 3L]); lit 1L])
        let decodeBody =
            HL.If(HL.Op(ICmp(W64, Lt), [HL.Var (Ident.gen b0Var); lit 0x80L]),
                result1byte,
                HL.If(HL.Op(ICmp(W64, Lt), [HL.Var (Ident.gen b0Var); lit 0xE0L]),
                    result2byte,
                    HL.If(HL.Op(ICmp(W64, Lt), [HL.Var (Ident.gen b0Var); lit 0xF0L]),
                        result3byte,
                        result4byte)))
        (HL.Let([Ident.gen b0Var], HL.Load(W8, addr0), decodeBody), TInt64, e2)

    // Utf8.encode: dataBase → bytePos → codePoint → bytesWritten (1-4)
    | Call(None, mi, [baseExpr; posExpr; cpExpr]) when mi.Name = "encode" && mi.DeclaringType.Name = "Utf8" ->
        let (baseImp, _, e1) = compileExpr env baseExpr
        let (posImp, _, e2) = compileExpr e1 posExpr
        let (cpImp, _, e3) = compileExpr e2 cpExpr
        let lit n = HL.Lit (HL.LInt n)
        let cpVar = "__utf8e_cp"
        let addr0 = HL.Op(IAdd W64, [baseImp; posImp])
        let addr1 = HL.Op(IAdd W64, [addr0; lit 1L])
        let addr2 = HL.Op(IAdd W64, [addr0; lit 2L])
        let addr3 = HL.Op(IAdd W64, [addr0; lit 3L])
        // 1-byte: cp < 0x80: store cp; return 1
        let enc1 =
            HL.Seq(HL.Store(W8, addr0, HL.Var (Ident.gen cpVar)), lit 1L)
        // 2-byte: cp < 0x800: store (0xC0 | (cp >> 6)), (0x80 | (cp & 0x3F)); return 2
        let enc2 =
            HL.Seq(HL.Store(W8, addr0, HL.Op(IOr W64, [lit 0xC0L; HL.Op(IShr W64, [HL.Var (Ident.gen cpVar); lit 6L])])),
                HL.Seq(HL.Store(W8, addr1, HL.Op(IOr W64, [lit 0x80L; HL.Op(IAnd W64, [HL.Var (Ident.gen cpVar); lit 0x3FL])])),
                    lit 2L))
        // 3-byte: cp < 0x10000
        let enc3 =
            HL.Seq(HL.Store(W8, addr0, HL.Op(IOr W64, [lit 0xE0L; HL.Op(IShr W64, [HL.Var (Ident.gen cpVar); lit 12L])])),
                HL.Seq(HL.Store(W8, addr1, HL.Op(IOr W64, [lit 0x80L; HL.Op(IAnd W64, [HL.Op(IShr W64, [HL.Var (Ident.gen cpVar); lit 6L]); lit 0x3FL])])),
                    HL.Seq(HL.Store(W8, addr2, HL.Op(IOr W64, [lit 0x80L; HL.Op(IAnd W64, [HL.Var (Ident.gen cpVar); lit 0x3FL])])),
                        lit 3L)))
        // 4-byte: cp >= 0x10000
        let enc4 =
            HL.Seq(HL.Store(W8, addr0, HL.Op(IOr W64, [lit 0xF0L; HL.Op(IShr W64, [HL.Var (Ident.gen cpVar); lit 18L])])),
                HL.Seq(HL.Store(W8, addr1, HL.Op(IOr W64, [lit 0x80L; HL.Op(IAnd W64, [HL.Op(IShr W64, [HL.Var (Ident.gen cpVar); lit 12L]); lit 0x3FL])])),
                    HL.Seq(HL.Store(W8, addr2, HL.Op(IOr W64, [lit 0x80L; HL.Op(IAnd W64, [HL.Op(IShr W64, [HL.Var (Ident.gen cpVar); lit 6L]); lit 0x3FL])])),
                        HL.Seq(HL.Store(W8, addr3, HL.Op(IOr W64, [lit 0x80L; HL.Op(IAnd W64, [HL.Var (Ident.gen cpVar); lit 0x3FL])])),
                            lit 4L))))
        let encodeBody =
            HL.If(HL.Op(ICmp(W64, Lt), [HL.Var (Ident.gen cpVar); lit 0x80L]),
                enc1,
                HL.If(HL.Op(ICmp(W64, Lt), [HL.Var (Ident.gen cpVar); lit 0x800L]),
                    enc2,
                    HL.If(HL.Op(ICmp(W64, Lt), [HL.Var (Ident.gen cpVar); lit 0x10000L]),
                        enc3,
                        enc4)))
        (HL.Let([Ident.gen cpVar], cpImp, encodeBody), TInt64, e3)

    // ========================================================================
    // Arr module: high-level array operations
    // ========================================================================

    // Arr.open_: int64 → int64 (heap offset → absolute pointer)
    // Follows forwarding pointers (heap tag 7) so relocated arrays are transparent.
    | Call(None, mi, [arg]) when mi.Name = "open_" && mi.DeclaringType.Name = "Arr" ->
        let (argImp, _, env') = compileExpr env arg
        let absVar = "__ao_a"
        let absExpr = HL.Op(IAdd W64, [zext32To64 argImp; HL.Builtin("HeapBase", [])])
        // Loop to follow forwarding chain: while tag==7, read forwarding offset at +4
        let loopBody =
            HL.If(HL.Op(ICmp(W64, Eq), [HL.Load(W8, HL.Var (Ident.gen absVar)); HL.Lit(HL.LInt 7L)]),
                HL.Seq(
                    HL.Set(Ident.gen absVar,
                        HL.Op(IAdd W64, [
                            zext32To64 (HL.Load(W32, HL.Op(IAdd W64, [HL.Var (Ident.gen absVar); HL.Lit(HL.LInt 4L)])));
                            HL.Builtin("HeapBase", [])])),
                    HL.Continue 0),
                HL.Break(0, []))
        (HL.Let([Ident.gen absVar], absExpr,
            HL.Seq(HL.Loop(loopBody), HL.Var (Ident.gen absVar))), TInt64, env')

    // Arr.length: int64 → int64 (upper 16 bits of header at offset 0)
    | Call(None, mi, [arg]) when mi.Name = "length" && mi.DeclaringType.Name = "Arr" ->
        let (argImp, _, env') = compileExpr env arg
        (HL.Op(IShrU W64, [HL.Load(W32, argImp); HL.Lit (HL.LInt 16L)]), TInt64, env')

    // Arr.get: int64 → int64 → int64 (load32 at offset 8 + i*4)
    | Call(None, mi, [aExpr; iExpr]) when mi.Name = "get" && mi.DeclaringType.Name = "Arr" ->
        let (aImp, _, env') = compileExpr env aExpr
        let (iImp, _, env'') = compileExpr env' iExpr
        let addr = HL.Op(IAdd W64, [aImp; HL.Op(IAdd W64, [HL.Lit (HL.LInt 8L); HL.Op(IMul W64, [iImp; HL.Lit (HL.LInt 4L)])])])
        (HL.Load(W32, addr), TInt64, env'')

    // Arr.set: int64 → int64 → int64 → unit (store32 at offset 8 + i*4)
    | Call(None, mi, [aExpr; iExpr; vExpr]) when mi.Name = "set" && mi.DeclaringType.Name = "Arr" ->
        let (aImp, _, env') = compileExpr env aExpr
        let (iImp, _, env'') = compileExpr env' iExpr
        let (vImp, _, env''') = compileExpr env'' vExpr
        let addr = HL.Op(IAdd W64, [aImp; HL.Op(IAdd W64, [HL.Lit (HL.LInt 8L); HL.Op(IMul W64, [iImp; HL.Lit (HL.LInt 4L)])])])
        (HL.Store(W32, addr, vImp), TInt64, env''')

    // Arr.setLength: int64 → int64 → unit (update upper 16 bits of header)
    | Call(None, mi, [aExpr; nExpr]) when mi.Name = "setLength" && mi.DeclaringType.Name = "Arr" ->
        let (aImp, _, env') = compileExpr env aExpr
        let (nImp, _, env'') = compileExpr env' nExpr
        // Bind both inputs once. `aExpr` is often `Arr.open_ arr`, which lowers to a
        // nontrivial forwarding-pointer walker. Reusing that tree directly in both the
        // load and the store makes the header update fragile and has been observed to
        // leave array length unchanged after push/pop.
        let aVar = Ident.gen "__arr_setlen_a"
        let nVar = Ident.gen "__arr_setlen_n"
        let aRef = HL.Var aVar
        let nRef = HL.Var nVar
        // header = (load32(a) & 0xFFFF) | (n << 16)
        let oldLow = HL.Op(IAnd W64, [HL.Load(W32, aRef); HL.Lit (HL.LInt 0xFFFFL)])
        let newHeader = HL.Op(IOr W64, [oldLow; HL.Op(IShl W64, [nRef; HL.Lit (HL.LInt 16L)])])
        (HL.Let([aVar], aImp,
            HL.Let([nVar], nImp,
                HL.Store(W32, aRef, newHeader))), TInt64, env'')

    // Arr.create: int64 → int64 (alloc + write uniform header + expando ptr, return absolute ptr)
    | Call(None, mi, [countExpr]) when mi.Name = "create" && mi.DeclaringType.Name = "Arr" ->
        let (countImp, _, env') = compileExpr env countExpr
        let v = Ident.gen "__arr_alloc"
        // header = tag(4) | magic(0x42<<8) | (count << 16)
        let header = HL.Op(IOr W64, [HL.Lit (HL.LInt 0x4204L); HL.Op(IShl W64, [countImp; HL.Lit (HL.LInt 16L)])])
        (HL.Let([v], HL.Builtin("AllocPtr", []),
            HL.Seq(HL.Store(W32, HL.Var v, header),
                HL.Seq(HL.Store(W32, HL.Op(IAdd W64, [HL.Var v; HL.Lit (HL.LInt 4L)]), HL.Lit (HL.LInt 0L)),
                    HL.Var v))), TInt64, env')

    // Arr.finish: int64 → int64 (read len from header, align(8+len*4), bump alloc, return offset)
    // Only bumps alloc pointer forward — never backward.  This prevents arr_push
    // from overwriting objects allocated after the array.
    | Call(None, mi, [aExpr]) when mi.Name = "finish" && mi.DeclaringType.Name = "Arr" ->
        let (aImp, _, env') = compileExpr env aExpr
        let len = HL.Op(IShrU W64, [HL.Load(W32, aImp); HL.Lit (HL.LInt 16L)])
        let total = HL.Op(IAdd W64, [HL.Lit (HL.LInt 8L); HL.Op(IMul W64, [len; HL.Lit (HL.LInt 4L)])])
        let aligned = HL.Op(IAnd W64, [HL.Op(IAdd W64, [total; HL.Lit (HL.LInt 7L)]); HL.Lit (HL.LInt -8L)])
        let newEnd = HL.Op(IAdd W64, [aImp; aligned])
        let v = "__arrfin_cur"
        let bump = HL.Let([Ident.gen v], HL.Builtin("AllocPtr", []),
            HL.If(HL.Op(ICmp(W64, Gt), [newEnd; HL.Var (Ident.gen v)]),
                HL.Builtin("AllocPtrSet", [newEnd]),
                HL.Lit(HL.LInt 0L)))
        let offset = HL.Op(ISub W64, [aImp; HL.Builtin("HeapBase", [])])
        (HL.Seq(bump, offset), TInt64, env')

    // Arr.copy: dst dstIdx src srcIdx len → unit (element copy loop, 32-bit elements)
    | Call(None, mi, [dstExpr; dstIdxExpr; srcExpr; srcIdxExpr; lenExpr])
        when mi.Name = "copy" && mi.DeclaringType.Name = "Arr" ->
        let (dstImp, _, e1) = compileExpr env dstExpr
        let (dstIdxImp, _, e2) = compileExpr e1 dstIdxExpr
        let (srcImp, _, e3) = compileExpr e2 srcExpr
        let (srcIdxImp, _, e4) = compileExpr e3 srcIdxExpr
        let (lenImp, _, e5) = compileExpr e4 lenExpr
        let iVar = "__arrcopy_i"
        let endVar = "__arrcopy_len"
        let srcAddr = HL.Op(IAdd W64, [srcImp; HL.Op(IAdd W64, [HL.Lit (HL.LInt 8L); HL.Op(IMul W64, [HL.Op(IAdd W64, [srcIdxImp; HL.Var (Ident.gen iVar)]); HL.Lit (HL.LInt 4L)])])])
        let dstAddr = HL.Op(IAdd W64, [dstImp; HL.Op(IAdd W64, [HL.Lit (HL.LInt 8L); HL.Op(IMul W64, [HL.Op(IAdd W64, [dstIdxImp; HL.Var (Ident.gen iVar)]); HL.Lit (HL.LInt 4L)])])])
        let copyOne = HL.Store(W32, dstAddr, HL.Load(W32, srcAddr))
        let loopBody =
            HL.If(HL.Op(ICmp(W64, Lt), [HL.Var (Ident.gen iVar); HL.Var (Ident.gen endVar)]),
                HL.Seq(copyOne,
                    HL.Seq(HL.Set(Ident.gen iVar, HL.Op(IAdd W64, [HL.Var (Ident.gen iVar); HL.Lit (HL.LInt 1L)])),
                        HL.Continue 0)),
                HL.Break(0, []))
        (HL.Let([Ident.gen iVar], HL.Lit (HL.LInt 0L),
            HL.Let([Ident.gen endVar], lenImp,
                HL.Loop(loopBody))), TInt64, e5)

    // ========================================================================
    // Num module: HeapNumber operations
    // ========================================================================

    // Num.create: int64 → int64 (alloc 16 bytes, write uniform header + bits, return offset)
    | Call(None, mi, [bitsExpr]) when mi.Name = "create" && mi.DeclaringType.Name = "Num" ->
        let (bitsImp, _, env') = compileExpr env bitsExpr
        let v = "__num_alloc"
        let storeHeader = HL.Store(W32, HL.Var (Ident.gen v), HL.Lit (HL.LInt 0x4200L))  // uniform header: tag=0, magic=0x42, slotCount=0
        let storeBits = HL.Store(W64, HL.Op(IAdd W64, [HL.Var (Ident.gen v); HL.Lit (HL.LInt 4L)]), bitsImp)
        let bump = HL.Builtin("AllocPtrSet", [HL.Op(IAdd W64, [HL.Var (Ident.gen v); HL.Lit (HL.LInt 16L)])])
        let offset = HL.Op(ISub W64, [HL.Var (Ident.gen v); HL.Builtin("HeapBase", [])])
        (HL.Let([Ident.gen v], HL.Builtin("AllocPtr", []),
            HL.Seq(storeHeader, HL.Seq(storeBits, HL.Seq(bump, offset)))), TInt64, env')

    // Num.bits: int64 → int64 (load64 at offset 4)
    | Call(None, mi, [arg]) when mi.Name = "bits" && mi.DeclaringType.Name = "Num" ->
        let (argImp, _, env') = compileExpr env arg
        (HL.Load(W64, HL.Op(IAdd W64, [argImp; HL.Lit (HL.LInt 4L)])), TInt64, env')

    // ========================================================================
    // Float module: SSE float intrinsics (markers compiled to inline SSE)
    // ========================================================================

    // Unary float ops: sqrt, sin, cos, tan, log, log2, log10, exp, cbrt, fromInt, toInt
    | Call(None, mi, [arg]) when mi.DeclaringType <> null && mi.DeclaringType.Name = "Float" ->
        let (argImp, _, env') = compileExpr env arg
        let intr = match mi.Name with
                   | "sqrt" -> FloatSqrt | "sin" -> FloatSin | "cos" -> FloatCos
                   | "tan" -> FloatTan | "log" -> FloatLog | "log2" -> FloatLog2
                   | "log10" -> FloatLog10 | "exp" -> FloatExp | "cbrt" -> FloatCbrt
                   | "asin" -> FloatAsin | "acos" -> FloatAcos | "atan" -> FloatAtan
                   | "sinh" -> FloatSinh | "cosh" -> FloatCosh | "tanh" -> FloatTanh
                   | "log1p" -> FloatLog1p | "expm1" -> FloatExpm1
                   | "asinh" -> FloatAsinh | "acosh" -> FloatAcosh | "atanh" -> FloatAtanh
                   | "fromInt" -> FloatFromInt | "toInt" -> FloatToInt
                   | _ -> failwithf "Unknown Float method: %s" mi.Name
        (HL.Intrinsic(intr, [argImp]), TInt64, env')

    // Binary float ops: pow, atan2, hypot, add, sub, mul, div, cmp
    | Call(None, mi, [arg1; arg2]) when mi.DeclaringType <> null && mi.DeclaringType.Name = "Float" ->
        let (arg1Imp, _, env') = compileExpr env arg1
        let (arg2Imp, _, env'') = compileExpr env' arg2
        let intr = match mi.Name with
                   | "pow" -> FloatPow | "atan2" -> FloatAtan2 | "hypot" -> FloatHypot
                   | "add" -> FloatAdd | "sub" -> FloatSub | "mul" -> FloatMul | "div" -> FloatDiv
                   | "cmp" -> FloatCmp
                   | _ -> failwithf "Unknown binary Float method: %s" mi.Name
        (HL.Intrinsic(intr, [arg1Imp; arg2Imp]), TInt64, env'')

    // ========================================================================
    // Lambda and Application (local helper functions)
    // ========================================================================

    // Lambda: fun x -> body
    | Lambda(var, body) ->
        let paramType = typeToTracked var.Type
        let env' = Map.add var.Name paramType env
        let (bodyImp, _, _) = compileExpr env' body
        (HL.Lambda([Ident.gen var.Name], None, bodyImp), TInt64, env)

    // Application: f x (collect all args for nested applications)
    | Application(_, _) ->
        let rec collectArgs expr =
            match expr with
            | Application(f, arg) ->
                let (func, args) = collectArgs f
                (func, args @ [arg])
            | _ -> (expr, [])
        let (func, args) = collectArgs expr
        let compiledArgs = args |> List.map (fun a -> let (imp, _, _) = compileExpr env a in imp)
        match func with
        | Var v ->
            (HL.Call(HL.Var (Ident.gen v.Name), compiledArgs), TInt64, env)
        | _ ->
            let (funcImp, _, _) = compileExpr env func
            (HL.Call(funcImp, compiledArgs), TInt64, env)

    // ========================================================================
    // For loops: for i = start to end_ do body
    // ========================================================================
    | ForIntegerRangeLoop(var, startExpr, endExpr, body) ->
        let (startImp, startTy, env') = compileExpr env startExpr
        let (endImp, _, env'') = compileExpr env' endExpr
        let varTy = typeToTracked var.Type
        let env''' = Map.add var.Name varTy env''
        let (bodyImp, _, _) = compileExpr env''' body
        let endVar = sprintf "__end_%s" var.Name
        let w = inferWidth varTy varTy
        // let i = start in let __end = end_ in loop { if i <= __end then { body; i := i + 1; continue } else break }
        let loopBody =
            HL.If(
                HL.Op(ICmp(w, Le), [HL.Var (Ident.gen var.Name); HL.Var (Ident.gen endVar)]),
                HL.Seq(bodyImp,
                    HL.Seq(HL.Set(Ident.gen var.Name, HL.Op(IAdd w, [HL.Var (Ident.gen var.Name); HL.Lit (HL.LInt 1L)])),
                        HL.Continue 0)),
                HL.Break(0, []))
        (HL.Let([Ident.gen var.Name], startImp,
            HL.Let([Ident.gen endVar], endImp,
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
            let (bodyImp, _, _) = compileExpr env' funcBody
            (Ident.gen var.Name, paramNames |> List.map Ident.gen, None, bodyImp))
        let (mainImp, mainType, env') = compileExpr env body
        (HL.LetRec(hlBindings, mainImp), mainType, env')

    // Sequential: expr1; expr2 (evaluate first for side effects, return second)
    | Sequential(first, second) ->
        compileSequential compileExpr env expr

    // ========================================================================
    // Statement-like patterns (return unit/TInt64)
    // ========================================================================

    // While loop: while cond do body
    | WhileLoop(cond, body) ->
        let (condImp, _, env') = compileExpr env cond
        let (bodyImp, _, _) = compileExpr env' body
        // while cond do body → loop { if cond then { body; continue } else break }
        (HL.Loop(HL.If(condImp, HL.Seq(bodyImp, HL.Continue 0), HL.Break(0, []))), TInt64, env')

    // Mutable variable assignment: x <- value
    | VarSet(var, value) ->
        let (valueImp, _, env') = compileExpr env value
        // Set mutates var, returns the assigned value, sequence with unit
        (HL.Seq(HL.Set(Ident.gen var.Name, valueImp), HL.Lit(HL.LInt 0L)), TInt64, env')

    // Store to struct field: obj.Field <- value
    | PropertySet(Some objExpr, propInfo, [], valueExpr) ->
        let (objImp, objType, env') = compileExpr env objExpr
        let (valueImp, _, env'') = compileExpr env' valueExpr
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
                (HL.Let([Ident.gen "_"], storeExpr, HL.Lit(HL.LInt 0L)), TInt64, env'')
            | None ->
                failwithf "Field '%s' not found in struct '%s'" fieldName layout.Name
        | _ ->
            failwithf "Cannot assign to field on non-struct type"

    // Store to array element: arr.[i] <- value
    | Call(None, mi, [arrExpr; idxExpr; valueExpr]) when mi.Name = "SetArray" ->
        let (arrImp, arrType, env') = compileExpr env arrExpr
        let (idxImp, _, env'') = compileExpr env' idxExpr
        let (valueImp, _, env''') = compileExpr env'' valueExpr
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
            (HL.Let([Ident.gen "_"], storeExpr, HL.Lit(HL.LInt 0L)), TInt64, env''')
        | _ ->
            failwithf "Cannot index non-array type"

    // Typed pointer store functions
    // store: Ptr<'T> -> 'T -> unit (store through pointer)
    // Also matches: p *<- v (op_MultiplyLessMinus)
    | Call(None, mi, [ptrExpr; valueExpr]) when mi.Name = "store" || mi.Name = "op_MultiplyLessMinus" ->
        let (ptrImp, ptrType, env') = compileExpr env ptrExpr
        let (valueImp, _, env'') = compileExpr env' valueExpr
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
        (HL.Let([Ident.gen "_"], storeExpr, HL.Lit(HL.LInt 0L)), TInt64, env'')

    // modify: Ptr<'T> -> ('T -> 'T) -> unit (load, apply f, store)
    | Call(None, mi, [ptrExpr; funcExpr]) when mi.Name = "modify" ->
        let (ptrImp, ptrType, env') = compileExpr env ptrExpr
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
                let (bodyImp, _, _) = compileExpr env'' body
                // Substitute the load for the variable reference
                HL.Let([Ident.gen v.Name], loadExpr, bodyImp)
            | _ -> failwithf "Expected lambda for modify operator"
        // Store new value
        let storeExpr = HL.Let([Ident.gen "_newVal"], newValueExpr,
                            HL.Store(width, ptrImp, HL.Var (Ident.gen "_newVal")))
        (HL.Let([Ident.gen "_"], storeExpr, HL.Lit(HL.LInt 0L)), TInt64, env')

    | _ -> failwithf "Unsupported expression in typed quotation: %A" expr

// ============================================================================
// JsVal/HeapVal Pattern Matching Compilation
// ============================================================================

// Tag constants for JsVal (3 low bits) — use Tag module from Js.IR.Types
// Tag constants for HeapVal (header byte) — use HeapTag module from Js.IR.Types

/// Compile a JsVal match expression
/// Converts: match jsVal x with | Null -> e1 | Undefined -> e2 | Bool b -> e3 | Smi n -> e4 | Heap p -> e5
/// To: let tag = x &&& 7 in if tag = 2 then e1 elif tag = 3 then e2 elif (tag &&& 6) = 4 then e3 elif tag = 1 then e4 else e5
and compileJsValMatch (env: TypeEnv) (expr: Expr) : HL.Expr * TrackedType * TypeEnv =
    // First, extract the target variable from the match
    let targetVar =
        match extractMatchTarget expr with
        | Some (Var v) -> v.Name
        | Some e -> failwithf "JsVal match target must be a variable, got: %A" e
        | None -> failwith "Could not extract JsVal match target"

    // Now compile the cascading if-else to a tag-based switch
    let tagExpr = HL.Op(IAnd W64, [HL.Var (Ident.gen targetVar); HL.Lit (HL.LInt Tag.Mask)])
    compileJsValCases env targetVar tagExpr expr

and compileJsValCases (env: TypeEnv) (targetVar: string) (tagExpr: HL.Expr) (expr: Expr) : HL.Expr * TrackedType * TypeEnv =
    match expr with
    | IfThenElse(cond, thenBranch, elseBranch) ->
        // Check what case this condition represents
        match detectJsValCase cond with
        | Some "Null" ->
            let (thenImp, _, env') = compileExpr env thenBranch
            let (elseImp, _, _) = compileJsValCases env targetVar tagExpr elseBranch
            // tag = 2 (Null)
            let cmp = HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt Tag.Null)])
            (HL.If(cmp, thenImp, elseImp), TInt64, env')
        | Some "Undefined" ->
            let (thenImp, _, env') = compileExpr env thenBranch
            let (elseImp, _, _) = compileJsValCases env targetVar tagExpr elseBranch
            // tag = 3 (Undefined)
            let cmp = HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt Tag.Undefined)])
            (HL.If(cmp, thenImp, elseImp), TInt64, env')
        | Some "Bool" ->
            // Extract bound variable for boolean value
            let boolVar = extractBoundVar cond "Bool"
            // Bool case: tag is 4 (false) or 5 (true), check (tag &&& 6) = 4
            let isBool = HL.Op(ICmp(W64, Eq), [HL.Op(IAnd W64, [tagExpr; HL.Lit (HL.LInt (Tag.False ||| Tag.True))]); HL.Lit (HL.LInt Tag.False)])
            // Bind bool value: (tag &&& 1) = 1 means true
            let boolValue = HL.Op(IAnd W64, [tagExpr; HL.Lit (HL.LInt 1L)])
            let env' = Map.add boolVar TInt64 env
            let (thenImp, _, env'') = compileExpr env' thenBranch
            let (elseImp, _, _) = compileJsValCases env targetVar tagExpr elseBranch
            (HL.If(isBool, HL.Let([Ident.gen boolVar], boolValue, thenImp), elseImp), TInt64, env'')
        | Some "Smi" ->
            // Extract bound variable for Smi value
            let smiVar = extractBoundVar cond "Smi"
            // Smi case: tag = 1
            let isSmi = HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt Tag.Smi)])
            // Bind Smi value: value >>> 3
            let smiValue = HL.Op(IShr W64, [HL.Var (Ident.gen targetVar); HL.Lit (HL.LInt 3L)])
            let env' = Map.add smiVar TInt32 env
            let (thenImp, _, env'') = compileExpr env' thenBranch
            let (elseImp, _, _) = compileJsValCases env targetVar tagExpr elseBranch
            (HL.If(isSmi, HL.Let([Ident.gen smiVar], smiValue, thenImp), elseImp), TInt64, env'')
        | Some "Heap" ->
            // Extract bound variable for heap pointer
            let heapVar = extractBoundVar cond "Heap"
            // Heap case: tag = 0 and value != 0
            let isHeap = HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt Tag.Heap)])
            let notZero = HL.Op(ICmp(W64, Ne), [HL.Var (Ident.gen targetVar); HL.Lit (HL.LInt 0L)])
            let isValidHeap = HL.Op(IAnd W64, [isHeap; notZero])
            // Bind heap pointer: convert offset to absolute address (offset + heapBase)
            let absPtr = HL.Op(IAdd W64, [HL.Var (Ident.gen targetVar); HL.Builtin("HeapBase", [])])
            let env' = Map.add heapVar TInt64 env
            let (thenImp, _, env'') = compileExpr env' thenBranch
            let (elseImp, _, _) = compileJsValCases env targetVar tagExpr elseBranch
            (HL.If(isValidHeap, HL.Let([Ident.gen heapVar], absPtr, thenImp), elseImp), TInt64, env'')
        | _ ->
            // Unknown case - treat as default
            compileExpr env thenBranch
    | _ ->
        // Default case (or non-matching expression)
        compileExpr env expr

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
and compileHeapValMatch (env: TypeEnv) (expr: Expr) : HL.Expr * TrackedType * TypeEnv =
    // Extract the target pointer variable
    let targetVar =
        match extractMatchTarget expr with
        | Some (Var v) -> v.Name
        | Some e -> failwithf "HeapVal match target must be a variable, got: %A" e
        | None -> failwith "Could not extract HeapVal match target"

    // Load the header tag byte
    let tagExpr = HL.Load(W8, HL.Var (Ident.gen targetVar))
    compileHeapValCases env targetVar tagExpr expr

and compileHeapValCases (env: TypeEnv) (targetVar: string) (tagExpr: HL.Expr) (expr: Expr) : HL.Expr * TrackedType * TypeEnv =
    match expr with
    | IfThenElse(cond, thenBranch, elseBranch) ->
        match detectHeapValCase cond with
        | Some "Number" ->
            let ptrVar = extractHeapValVar cond "Number" 0
            let isNumber = HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt HeapTag.Number)])
            let env' = Map.add ptrVar TPtr env
            let (thenImp, _, env'') = compileExpr env' thenBranch
            let (elseImp, _, _) = compileHeapValCases env targetVar tagExpr elseBranch
            (HL.If(isNumber, HL.Let([Ident.gen ptrVar], HL.Var (Ident.gen targetVar), thenImp), elseImp), TInt64, env'')
        | Some "String" ->
            let lenVar = extractHeapValVar cond "String" 0
            let ptrVar = extractHeapValVar cond "String" 1
            let isString = HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt HeapTag.String)])
            // Load length from header (offset 4, 32-bit)
            let lenExpr = HL.Load(W32, HL.Op(IAdd W64, [HL.Var (Ident.gen targetVar); HL.Lit (HL.LInt 4L)]))
            let env' = Map.add lenVar TInt32 (Map.add ptrVar TPtr env)
            let (thenImp, _, env'') = compileExpr env' thenBranch
            let (elseImp, _, _) = compileHeapValCases env targetVar tagExpr elseBranch
            (HL.If(isString, HL.Let([Ident.gen lenVar], lenExpr, HL.Let([Ident.gen ptrVar], HL.Var (Ident.gen targetVar), thenImp)), elseImp), TInt64, env'')
        | Some "Object" ->
            let shapeVar = extractHeapValVar cond "Object" 0
            let ptrVar = extractHeapValVar cond "Object" 1
            let isObject = HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt HeapTag.Object)])
            // Load shapeId from header (offset 4, 32-bit)
            let shapeExpr = HL.Load(W32, HL.Op(IAdd W64, [HL.Var (Ident.gen targetVar); HL.Lit (HL.LInt 4L)]))
            let env' = Map.add shapeVar TInt32 (Map.add ptrVar TPtr env)
            let (thenImp, _, env'') = compileExpr env' thenBranch
            let (elseImp, _, _) = compileHeapValCases env targetVar tagExpr elseBranch
            (HL.If(isObject, HL.Let([Ident.gen shapeVar], shapeExpr, HL.Let([Ident.gen ptrVar], HL.Var (Ident.gen targetVar), thenImp)), elseImp), TInt64, env'')
        | Some "Function" ->
            let funcIdVar = extractHeapValVar cond "Function" 0
            let ptrVar = extractHeapValVar cond "Function" 1
            let isFunction = HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt HeapTag.Function)])
            // Load funcId from header (offset 4, 32-bit)
            let funcIdExpr = HL.Load(W32, HL.Op(IAdd W64, [HL.Var (Ident.gen targetVar); HL.Lit (HL.LInt 4L)]))
            let env' = Map.add funcIdVar TInt32 (Map.add ptrVar TPtr env)
            let (thenImp, _, env'') = compileExpr env' thenBranch
            let (elseImp, _, _) = compileHeapValCases env targetVar tagExpr elseBranch
            (HL.If(isFunction, HL.Let([Ident.gen funcIdVar], funcIdExpr, HL.Let([Ident.gen ptrVar], HL.Var (Ident.gen targetVar), thenImp)), elseImp), TInt64, env'')
        | Some "Array" ->
            let lenVar = extractHeapValVar cond "Array" 0
            let ptrVar = extractHeapValVar cond "Array" 1
            let isArray = HL.Op(ICmp(W64, Eq), [tagExpr; HL.Lit (HL.LInt HeapTag.Array)])
            // Load length from header (offset 4, 32-bit)
            let lenExpr = HL.Load(W32, HL.Op(IAdd W64, [HL.Var (Ident.gen targetVar); HL.Lit (HL.LInt 4L)]))
            let env' = Map.add lenVar TInt32 (Map.add ptrVar TPtr env)
            let (thenImp, _, env'') = compileExpr env' thenBranch
            let (elseImp, _, _) = compileHeapValCases env targetVar tagExpr elseBranch
            (HL.If(isArray, HL.Let([Ident.gen lenVar], lenExpr, HL.Let([Ident.gen ptrVar], HL.Var (Ident.gen targetVar), thenImp)), elseImp), TInt64, env'')
        | _ ->
            compileExpr env thenBranch
    | _ ->
        compileExpr env expr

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

/// Compile quotation expression with local function support
let rec compileExprWithCtx (ctx: CompileCtx) (expr: Expr) : HL.Expr * TrackedType * CompileCtx =
    match expr with
    // Application - check if it's a call to a local function
    | Application(_, _) ->
        let (func, args) = collectAppArgs expr
        match func with
        | Var v when Set.contains v.Name ctx.LocalFuncs ->
            // Call to a local function
            let (argImps, ctx') =
                args |> List.fold (fun (imps, c) arg ->
                    let (imp, _, c') = compileExprWithCtx c arg
                    (imps @ [imp], c')
                ) ([], ctx)
            // Add captured variables as extra arguments
            let extraArgs =
                ctx.FuncFreeVars
                |> Map.tryFind v.Name
                |> Option.defaultValue []
                |> List.map (fun n -> HL.Var (Ident.gen n))
            (HL.Call(HL.Var (Ident.gen v.Name), argImps @ extraArgs), TInt64, ctx')
        | _ ->
            failwithf "Unsupported application: %A" expr

    // Delegate to the basic version for other cases
    | _ ->
        let (imp, typ, env') = compileExpr ctx.TypeEnv expr
        (imp, typ, { ctx with TypeEnv = env' })

/// Compile quotation statement with local function support (tracks CompileCtx)
let rec compileStmtWithCtx (ctx: CompileCtx) (expr: Expr) : HL.Expr * CompileCtx =
    match expr with
    | Let(var, value, body) ->
        let (valueImp, valueType, ctx') = compileExprWithCtx ctx value
        let ctx'' = { ctx' with TypeEnv = Map.add var.Name valueType ctx'.TypeEnv }
        let (bodyStmt, ctx''') = compileStmtWithCtx ctx'' body
        (HL.Let([Ident.gen var.Name], valueImp, bodyStmt), ctx''')

    | IfThenElse(cond, thenBranch, elseBranch) ->
        let (condImp, _, ctx') = compileExprWithCtx ctx cond
        let (thenStmt, _) = compileStmtWithCtx ctx' thenBranch
        let (elseStmt, _) = compileStmtWithCtx ctx' elseBranch
        // Case codegen normalizes both tagged (4/5) and C-booleans (0/1) via OR 4
        (HL.If(condImp, thenStmt, elseStmt), ctx')

    | Sequential(first, second) ->
        let (firstStmt, ctx') = compileStmtWithCtx ctx first
        let (secondStmt, ctx'') = compileStmtWithCtx ctx' second
        (HL.Seq(firstStmt, secondStmt), ctx'')

    | WhileLoop(cond, body) ->
        let (condImp, _, ctx') = compileExprWithCtx ctx cond
        let (bodyStmt, _) = compileStmtWithCtx ctx' body
        // while cond do body → loop { if cond then { body; continue } else break }
        // Case codegen normalizes both tagged (4/5) and C-booleans (0/1) via OR 4
        (HL.Loop(HL.If(condImp, HL.Seq(bodyStmt, HL.Continue 0), HL.Break(0, []))), ctx')

    // Mutable variable assignment: x <- value
    | VarSet(var, value) ->
        let (valueImp, _, ctx') = compileExprWithCtx ctx value
        // Set mutates var, returns the assigned value, sequence with unit
        (HL.Seq(HL.Set(Ident.gen var.Name, valueImp), HL.Lit(HL.LInt 0L)), ctx')

    // Sequential with application - the app is not terminal, discard result
    | Sequential(Application(_, _) as app, rest) ->
        let (appImp, _, ctx') = compileExprWithCtx ctx app
        let (restStmt, ctx'') = compileStmtWithCtx ctx' rest
        // Use Let with _ to discard result
        (HL.Let([Ident.gen "_"], appImp, restStmt), ctx'')

    // Terminal expression (including Application - return the result)
    | expr ->
        let (imp, _, ctx') = compileExprWithCtx ctx expr
        (HL.Return [imp], ctx')

// ============================================================================
// Restricted local helper function lowering
// ============================================================================

/// Extract parameters from nested lambdas
let rec private extractLambdaParams (expr: Expr) : Var list * Expr =
    match expr with
    | Lambda(param, body) ->
        let (moreParams, innerBody) = extractLambdaParams body
        (param :: moreParams, innerBody)
    | body -> ([], body)

/// Conservative free-variable analysis for restricted local helper lowering.
/// This only needs to support the subset used by builtin quotations.
let rec private helperFreeVars (expr: Expr) : Set<Var> =
    match expr with
    | Var v -> Set.singleton v
    | Lambda(param, body) -> Set.remove param (helperFreeVars body)
    | Let(v, value, body) ->
        Set.union (helperFreeVars value) (Set.remove v (helperFreeVars body))
    | LetRecursive(bindings, body) ->
        let bindingNames = bindings |> List.map fst |> Set.ofList
        let bindingFv =
            bindings
            |> List.map (fun (_, bindingExpr) -> helperFreeVars bindingExpr)
            |> Set.unionMany
        Set.difference (Set.union bindingFv (helperFreeVars body)) bindingNames
    | ShapeCombination(_, args) ->
        args |> List.map helperFreeVars |> Set.unionMany
    | ShapeLambda(param, body) ->
        Set.remove param (helperFreeVars body)
    | ShapeVar v ->
        Set.singleton v

/// Lower non-capturing let-bound lambdas into LetRecursive so the normal
/// QuoteLang compiler stays on the HL.LetRec path and avoids raw HL.Lambda.
let rec private lowerRestrictedLocalHelpers (expr: Expr) : Expr =
    match expr with
    | Let(funcVar, (Lambda(_, _) as lambdaExpr), body) ->
        let loweredLambda = lowerRestrictedLocalHelpers lambdaExpr
        let loweredBody = lowerRestrictedLocalHelpers body
        let (parameters, funcBody) = extractLambdaParams loweredLambda
        let paramSet = parameters |> Set.ofList
        let captured =
            helperFreeVars funcBody
            |> Set.remove funcVar
            |> Set.filter (fun v -> not (Set.contains v paramSet))
        if not (Set.isEmpty captured) then
            let names = captured |> Seq.map (fun v -> v.Name) |> String.concat ", "
            failwithf "QuoteLang local helper '%s' cannot capture outer variables (%s)" funcVar.Name names
        Expr.LetRecursive([(funcVar, loweredLambda)], loweredBody)
    | ShapeLambda(param, body) ->
        Expr.Lambda(param, lowerRestrictedLocalHelpers body)
    | ShapeCombination(shape, args) ->
        RebuildShapeCombination(shape, args |> List.map lowerRestrictedLocalHelpers)
    | ShapeVar _ ->
        expr

/// Top-level: compile typed quotation to imperative statement
let compileTypedQuotation (expr: Expr) : HL.Expr =
    let lowered = lowerRestrictedLocalHelpers expr
    let (result, _, _) = compileExpr Map.empty lowered
    result
