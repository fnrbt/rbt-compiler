/// Shared types for the compiler IR
module Js.IR.Types

/// Width of integer operations
type Width = W8 | W32 | W64

/// Comparison operations
type CmpOp = Eq | Ne | Lt | Le | Gt | Ge

/// Sized arithmetic/logic operations (emitted inline)
type Op =
    | IAdd of Width
    | ISub of Width
    | IMul of Width
    | IDiv of Width       // Signed division
    | IDivU of Width      // Unsigned division
    | IRem of Width       // Signed remainder
    | IRemU of Width      // Unsigned remainder
    | IAnd of Width
    | IOr of Width
    | IXor of Width
    | IShl of Width
    | IShr of Width       // Signed (arithmetic) shift right
    | IShrU of Width      // Unsigned (logical) shift right
    | ICmp of Width * CmpOp    // Signed comparison
    | ICmpU of Width * CmpOp   // Unsigned comparison

/// CPU-level intrinsics (emitted inline as special instructions)
/// This is a closed set - only specific CPU operations
/// Note: Load/Store/PtrAdd are first-class IR nodes, not intrinsics
type Intrinsic =
    | MemRead64          // Read int64 from ptr+offset
    | MemWrite64         // Write int64 to ptr+offset
    | MemBarrier         // Memory fence (mfence)

/// JS semantics operations (call runtime, may specialize later)
/// This is a closed set - uniform "op + args" pattern
/// Structural ops (property access, arrays, objects) are ImpExpr nodes instead
type JsOp =
    // Arithmetic (may need type coercion)
    | JsAdd | JsSub | JsMul | JsDiv | JsMod | JsNeg
    // Comparisons
    | JsEq | JsNe | JsStrictEq | JsStrictNe
    | JsLt | JsLe | JsGt | JsGe
    // Logical
    | JsAnd | JsOr | JsNot
    // Type
    | JsTypeOf

/// Builtin = string (open set, just function calls)
/// For runtime helpers that don't need compiler reasoning
type Builtin = string

/// Registry of pre-compiled builtin functions
/// Passed through compilation to resolve builtin calls to addresses
type BuiltinRegistry = {
    /// Try to get address of a builtin by name
    TryGetAddress: string -> int64 option
}

module BuiltinRegistry =
    /// Empty registry (no builtins registered)
    let empty = { TryGetAddress = fun _ -> None }

    /// Create registry from a map
    let fromMap (m: Map<string, int64>) =
        { TryGetAddress = fun name -> Map.tryFind name m }

    /// Check if a builtin is registered
    let isRegistered (reg: BuiltinRegistry) (name: string) =
        (reg.TryGetAddress name).IsSome

    /// Get address or fail
    let getAddress (reg: BuiltinRegistry) (name: string) =
        match reg.TryGetAddress name with
        | Some addr -> addr
        | None -> failwithf "Unknown builtin: %s" name
