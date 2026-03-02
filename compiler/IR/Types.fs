/// Shared types for the compiler IR
module Js.IR.Types

/// Width of integer operations
type Width = W8 | W16 | W32 | W64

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
/// Note: Load/Store are first-class IR nodes, not intrinsics
type Intrinsic =
    | MemBarrier         // Memory fence (mfence) - for lock-free data structures
    // f64 arithmetic
    | FloatSqrt          // sqrt(bits) → bits
    | FloatSin | FloatCos | FloatTan
    | FloatLog | FloatLog2 | FloatLog10 | FloatExp
    | FloatCbrt | FloatPow | FloatAtan2 | FloatHypot
    | FloatAsin | FloatAcos | FloatAtan
    | FloatSinh | FloatCosh | FloatTanh
    | FloatLog1p | FloatExpm1
    | FloatAsinh | FloatAcosh | FloatAtanh
    | FloatFromInt       // int → double bits
    | FloatAdd | FloatSub | FloatMul | FloatDiv  // binary float arithmetic
    | FloatToInt         // truncate double to int64
    | FloatCmp           // compare: -1, 0, 1
    // f64 rounding/min/max
    | FloatCeil | FloatFloor | FloatTrunc | FloatNearest
    | FloatMin | FloatMax
    // f32 arithmetic (single-precision)
    | Float32Add | Float32Sub | Float32Mul | Float32Div
    | Float32Sqrt
    | Float32FromInt     // int → f32 bits (in low 32 bits of int64)
    | Float32ToInt       // truncate f32 to int64
    | Float32Cmp         // compare f32: -1, 0, 1
    // f32 rounding/min/max
    | Float32Ceil | Float32Floor | Float32Trunc | Float32Nearest
    | Float32Min | Float32Max
    // Float conversions
    | Float32ToFloat64   // promote f32 bits → f64 bits
    | Float64ToFloat32   // demote f64 bits → f32 bits
    // Integer bit operations
    | IClz of Width      // count leading zeros
    | ICtz of Width      // count trailing zeros
    | IPopcnt of Width   // population count
    | IRotl of Width     // rotate left
    | IRotr of Width     // rotate right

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
    | JsAnd | JsOr | JsNot | JsNullCoalesce
    // Type
    | JsTypeOf

/// 3-bit tag values for the tagged value representation.
/// Must match js/Value/Tagged.fs Tag module.
module Tag =
    [<Literal>]
    let Heap      = 0b000L
    [<Literal>]
    let Smi       = 0b001L
    [<Literal>]
    let Null      = 0b010L
    [<Literal>]
    let Undefined = 0b011L
    [<Literal>]
    let False     = 0b100L
    [<Literal>]
    let True      = 0b101L
    [<Literal>]
    let Mask      = 0b111L

/// Heap object type tags (first byte of heap object header).
/// Must match js/Value/Tagged.fs HeapTag module.
module HeapTag =
    [<Literal>]
    let Number   = 0L
    [<Literal>]
    let String   = 1L
    [<Literal>]
    let Object   = 2L
    [<Literal>]
    let Function = 3L
    [<Literal>]
    let Array    = 4L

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
