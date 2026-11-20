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
    [<Literal>]
    let Symbol   = 5L
    [<Literal>]
    let RegExp   = 6L
    [<Literal>]
    let Forwarded = 7L
    [<Literal>]
    let FSharpAggregate = 10L
    // Backend storage primitives (Js.QuoteLang.TypedPtr.Offsets): a slots block and a bytes block.
    [<Literal>]
    let SlotsBlock = 12L
    [<Literal>]
    let BytesBlock = 13L

/// What a value bound to a LowIR register is. A backend concept: the collector's root maps
/// are to come from it, not from the name of anything.
///   Value    a tagged value word: a Smi, a constant or a heap reference (the tag decides at run time)
///   Ref      a value statically known to be a heap reference (a fresh allocation, a closure environment)
///   Int      a raw integer (or raw boolean); never a root
///   RawAddr  a derived heap or native address; never a root, re-derived across safepoints
///   Float    raw f64 bits; never a root
[<RequireQualifiedAccess; Struct>]
type ValueKind =
    | Value
    | Ref
    | Int
    | RawAddr
    | Float

/// Where a register's kind comes from.
///   Stated   its creator knows it (a front-end type, the node form, builtin metadata, a convention)
///   Assumed  its creator could not tell; the form's convention gives it (a 32-bit load holds a
///            tagged value, a sized operation an integer, a call of unknown result a tagged value)
///   Pending  a join parameter whose kind is the join of what flows into it, computed where the
///            label is built (LowIR.resolvePendingKinds); none is left in a finished function
[<RequireQualifiedAccess; Struct>]
type KindSource =
    | Stated
    | Assumed
    | Pending

[<CompilationRepresentation(CompilationRepresentationFlags.ModuleSuffix)>]
module ValueKind =
    let isRoot = function
        | ValueKind.Value | ValueKind.Ref -> true
        | ValueKind.Int | ValueKind.RawAddr | ValueKind.Float -> false

    let name = function
        | ValueKind.Value -> "value"
        | ValueKind.Ref -> "ref"
        | ValueKind.Int -> "int"
        | ValueKind.RawAddr -> "rawaddr"
        | ValueKind.Float -> "float"

    /// The kind of a join of two incoming kinds, and whether they conflict. Equal kinds join to
    /// themselves; Ref and Value to Value (a reference is a tagged value); Int and RawAddr to RawAddr,
    /// Int and Float to Int (none of them a root). A root kind meeting a non-root kind is a conflict:
    /// the join is Value (rooting the integer is the safe side), and the verifier reports it.
    let join (a: ValueKind) (b: ValueKind) : ValueKind * bool =
        match a, b with
        | x, y when x = y -> x, false
        | (ValueKind.Value | ValueKind.Ref), (ValueKind.Value | ValueKind.Ref) -> ValueKind.Value, false
        | (ValueKind.Value | ValueKind.Ref), _
        | _, (ValueKind.Value | ValueKind.Ref) -> ValueKind.Value, true
        | ValueKind.RawAddr, _
        | _, ValueKind.RawAddr -> ValueKind.RawAddr, false
        | _ -> ValueKind.Int, false

/// The kind of the value a load reads, as the load's creator states it (a layout field's
/// declared kind), carried by the load node down to the LowIR register it binds.
[<Struct>]
type LoadKind = LoadKind of ValueKind * KindSource

[<CompilationRepresentation(CompilationRepresentationFlags.ModuleSuffix)>]
module LoadKind =
    /// A load whose creator states nothing: by the width's convention, a 32-bit load holds a
    /// tagged value and a 64-bit one an integer (assumed); an 8- or 16-bit load holds an integer
    /// (stated: no reference is that narrow).
    let ofWidth (w: Width) =
        match w with
        | W8 | W16 -> LoadKind(ValueKind.Int, KindSource.Stated)
        | W32 -> LoadKind(ValueKind.Value, KindSource.Assumed)
        | W64 -> LoadKind(ValueKind.Int, KindSource.Assumed)
    /// A load of a field whose layout declares its kind.
    let stated (kind: ValueKind) = LoadKind(kind, KindSource.Stated)

/// Kinds a front-end states for the identifiers it binds (a QuoteLang variable of a known F#
/// type), read by the lowering to LowIR when it gives the identifier a register. Passes that
/// rename an identifier carry its kind over (`inheritKind`). An identifier stated with two
/// different kinds has none.
module IdentKinds =
    let private table = System.Collections.Generic.Dictionary<Js.IR.Ident.Ident, ValueKind>()
    let private conflicting = System.Collections.Generic.HashSet<Js.IR.Ident.Ident>()

    let declare (id: Js.IR.Ident.Ident) (kind: ValueKind) =
        lock table (fun () ->
            if not (conflicting.Contains id) then
                match table.TryGetValue id with
                | true, old when old <> kind ->
                    table.Remove id |> ignore
                    conflicting.Add id |> ignore
                | true, _ -> ()
                | false, _ -> table.[id] <- kind)

    let tryFind (id: Js.IR.Ident.Ident) : ValueKind option =
        lock table (fun () ->
            match table.TryGetValue id with
            | true, kind -> Some kind
            | false, _ -> None)

    let private results = System.Collections.Generic.Dictionary<Js.IR.Ident.Ident, ValueKind>()
    let private conflictingResults = System.Collections.Generic.HashSet<Js.IR.Ident.Ident>()

    /// The function `id` returns values of this kind (the front-end's declared result type).
    let declareResult (id: Js.IR.Ident.Ident) (kind: ValueKind) =
        lock results (fun () ->
            if not (conflictingResults.Contains id) then
                match results.TryGetValue id with
                | true, old when old <> kind ->
                    results.Remove id |> ignore
                    conflictingResults.Add id |> ignore
                | true, _ -> ()
                | false, _ -> results.[id] <- kind)

    /// The function `id` returns values whose kind its front-end cannot state: no function of
    /// that identifier has a result kind (identifiers of local functions repeat across units).
    let declareResultUnknown (id: Js.IR.Ident.Ident) =
        lock results (fun () ->
            results.Remove id |> ignore
            conflictingResults.Add id |> ignore)

    let tryResult (id: Js.IR.Ident.Ident) : ValueKind option =
        lock results (fun () ->
            match results.TryGetValue id with
            | true, kind -> Some kind
            | false, _ -> None)

    /// `fresh` renames `old`: it has the same kind.
    let inheritKind (old: Js.IR.Ident.Ident) (fresh: Js.IR.Ident.Ident) =
        match tryFind old with
        | Some kind -> declare fresh kind
        | None -> ()

/// Builtin = string (open set, just function calls)
/// For runtime helpers that don't need compiler reasoning
type Builtin = string

/// GC/safepoint behavior for a pre-compiled builtin call.
///
/// NoSafepoint means the call cannot allocate or run GC, so the codegen does
/// not need to publish a temporary root frame for the call. MaySafepoint is the
/// conservative default for unannotated builtins.
type BuiltinCallEffect =
    | NoSafepoint
    | MaySafepoint

type BuiltinInfo = {
    Address: int64
    Effect: BuiltinCallEffect
}

/// Boundary facts for optimizations that may only rewrite private code/data.
///
/// This is separate from effect metadata. A builtin can be pure/no-GC and still
/// be a pinned shared ABI entry whose name, arity, and implementation are not
/// private to the program being optimized.
type ProgramOptimizationContract = {
    WholeProgram: bool
    IsPinnedRuntimeContract: string -> bool
    IsPinnedFunction: string -> bool
}

module ProgramOptimizationContract =
    let openWorld =
        { WholeProgram = false
          IsPinnedRuntimeContract = fun _ -> false
          IsPinnedFunction = fun _ -> false }

/// Registry of pre-compiled builtin functions.
/// Passed through compilation to resolve builtin calls to addresses and to
/// decide whether a call can safepoint.
type BuiltinRegistry = {
    /// Try to get address of a builtin by name
    TryGetAddress: string -> int64 option
    /// Try to get safepoint effect of a builtin by name
    TryGetEffect: string -> BuiltinCallEffect option
}

module BuiltinRegistry =
    /// Empty registry (no builtins registered)
    let empty =
        { TryGetAddress = fun _ -> None
          TryGetEffect = fun _ -> None }

    /// Create registry from an address map. Entries are conservative.
    let fromMap (m: Map<string, int64>) =
        { TryGetAddress = fun name -> Map.tryFind name m
          TryGetEffect = fun name ->
              if Map.containsKey name m then Some MaySafepoint else None }

    /// Create registry from full builtin metadata.
    let fromInfoMap (m: Map<string, BuiltinInfo>) =
        { TryGetAddress = fun name -> Map.tryFind name m |> Option.map (fun info -> info.Address)
          TryGetEffect = fun name -> Map.tryFind name m |> Option.map (fun info -> info.Effect) }

    /// Check if a builtin is registered
    let isRegistered (reg: BuiltinRegistry) (name: string) =
        (reg.TryGetAddress name).IsSome

    /// Get address or fail
    let getAddress (reg: BuiltinRegistry) (name: string) =
        match reg.TryGetAddress name with
        | Some addr -> addr
        | None -> failwithf "Unknown builtin: %s" name

    /// Safepoint behavior for a registered builtin. Unknown effect is
    /// conservative so older registries remain GC-safe.
    let effect (reg: BuiltinRegistry) (name: string) =
        reg.TryGetEffect name |> Option.defaultValue MaySafepoint

    let maySafepoint (reg: BuiltinRegistry) (name: string) =
        effect reg name = MaySafepoint
