/// Spec-like builtin implementations using QuoteLang DU pattern matching
/// These builtins use the new JsVal/HeapVal discriminated unions for type-safe operations
module Js.Runtime.SpecBuiltins

open Js.Value.JsTypes
open Js.Value.Tagged
open Js.QuoteLang.TypedPtr
open Js.QuoteLang.QuoteLang
open Js.Runtime.BuiltinRegistry
module FloatI = Js.QuoteLang.Float

// ============================================================================
// Builtin Marker Functions
// These are the signatures that will be recognized by QuoteLang
// The actual implementations are provided via registerBuiltin
// ============================================================================

/// String content equality (byte-by-byte comparison)
let stringEqual (lenA: int32) (ptrA: int64) (lenB: int32) (ptrB: int64) : Val =
    failwith "builtin"

/// Allocate a string from a literal (returns JsVal as int32)
let allocString (hash: int64) : Val =
    failwith "builtin"

/// Strict equality (===) operator
let strictEqual (a: Val) (b: Val) : Val =
    failwith "builtin"

/// typeof operator
let typeofOp (x: Val) : Val =
    failwith "builtin"

/// ToBoolean abstract operation (truthiness)
let toBoolean (x: Val) : Val =
    failwith "builtin"

/// Abstract equality (==) with type coercion
let abstractEqual (a: Val) (b: Val) : Val =
    failwith "builtin"

/// JavaScript + operator (addition or string concatenation)
let jsAdd (a: Val) (b: Val) : Val =
    failwith "builtin"

/// JavaScript - operator (subtraction with coercion)
let jsSub (a: Val) (b: Val) : Val =
    failwith "builtin"

/// JavaScript < operator (less than with coercion)
let jsLessThan (a: Val) (b: Val) : Val =
    failwith "builtin"

/// JavaScript <= operator (less-than-or-equal with coercion)
let jsLessOrEqual (a: Val) (b: Val) : Val =
    failwith "builtin"

/// ToNumber abstract operation (ECMAScript 7.1.4)
let toNumber (x: Val) : Val =
    failwith "builtin"

/// Allocate a HeapNumber on the heap (bits are IEEE754 int64, returns Val)
let allocNumber (bits: int64) : Val =
    failwith "builtin"

/// Read a slot from a BaselineV4 Function's captured parent environment chain.
let baseline_env_slot_get (fnVal: Val) (depth: int64) (slot: int64) : Val =
    failwith "builtin"

/// Write a slot in a BaselineV4 Function's captured parent environment chain (with write barrier).
let baseline_env_slot_set (fnVal: Val) (depth: int64) (slot: int64) (newVal: Val) : Val =
    failwith "builtin"

module private EnvSlotOffsets =
    let OldGenBase = Js.Runtime.Context.ContextOffsets.OldGenBase
    let OldGenEnd = Js.Runtime.Context.ContextOffsets.OldGenEnd
    let YoungLimit = Js.Runtime.Context.ContextOffsets.YoungLimit
    let CardTableBase = Js.Runtime.Context.ContextOffsets.CardTableBase
    let CardSummaryBase = Js.Runtime.Context.ContextOffsets.CardSummaryBase
    let CardShift = Js.IR.RuntimeContextLayout.CardShift
    let SummaryShift = Js.IR.RuntimeContextLayout.CardSummaryShift

// ============================================================================
// String literal table for typeof results
// These are pre-allocated at initialization
// ============================================================================

// Hash values for typeof result strings (will be resolved to actual string pointers)
module TypeofStrings =
    let mutable numberPtr: Val = Val 0
    let mutable stringPtr: Val = Val 0
    let mutable booleanPtr: Val = Val 0
    let mutable undefinedPtr: Val = Val 0
    let mutable objectPtr: Val = Val 0
    let mutable functionPtr: Val = Val 0
    let mutable symbolPtr: Val = Val 0

// ============================================================================
// Heap tag constants (as int64 for QuoteLang)
// ============================================================================

module HeapTagI64 =
    let Number = Js.QuoteLang.TypedPtr.HeapTags.Number
    let String = Js.QuoteLang.TypedPtr.HeapTags.String
    let Object = Js.QuoteLang.TypedPtr.HeapTags.Object
    let Function = Js.QuoteLang.TypedPtr.HeapTags.Function
    let Array = Js.QuoteLang.TypedPtr.HeapTags.Array
    let Symbol = Js.QuoteLang.TypedPtr.HeapTags.Symbol
    let RegExp = Js.QuoteLang.TypedPtr.HeapTags.RegExp
    let Forwarded = Js.QuoteLang.TypedPtr.HeapTags.Forwarded
    let FSharpAggregate = Js.QuoteLang.TypedPtr.HeapTags.FSharpAggregate
    // Backend storage primitives (Js.QuoteLang.TypedPtr.Offsets): a slots block and a bytes block.
    let SlotsBlock = Js.QuoteLang.TypedPtr.HeapTags.SlotsBlock
    let BytesBlock = Js.QuoteLang.TypedPtr.HeapTags.BytesBlock

// ============================================================================
// IEEE 754 Float64 Bit Manipulation
// ============================================================================
//
// Float64 layout (64 bits):
//   [sign:1][exponent:11][mantissa:52]
//
// Special values:
//   +0       = 0x0000000000000000
//   -0       = 0x8000000000000000
//   +Inf     = 0x7FF0000000000000
//   -Inf     = 0xFFF0000000000000
//   NaN      = 0x7FF[non-zero mantissa] or 0xFFF[non-zero mantissa]
//   Quiet NaN = 0x7FF8000000000000 (canonical)
//
module Float64 =
    // Bit masks
    let SignMask     = 0x8000000000000000L
    let ExponentMask = 0x7FF0000000000000L
    let MantissaMask = 0x000FFFFFFFFFFFFFL
    let AbsMask      = 0x7FFFFFFFFFFFFFFFL  // Everything except sign

    // Special values
    let PositiveZero = 0x0000000000000000L
    let NegativeZero = 0x8000000000000000L
    let PositiveInf  = 0x7FF0000000000000L
    let NegativeInf  = 0xFFF0000000000000L
    let QuietNaN     = 0x7FF8000000000000L

    // Extract components (inline for use in quotations)
    let inline exponent (bits: int64) = (bits >>> 52) &&& 0x7FFL
    let inline mantissa (bits: int64) = bits &&& MantissaMask
    let inline IsNaN (bits: int64) = exponent bits = 0x7FFL && mantissa bits <> 0L
    let inline IsInfinity (bits: int64) = exponent bits = 0x7FFL && mantissa bits = 0L
    let inline isZero (bits: int64) = (bits &&& AbsMask) = 0L
    let inline isPositive (bits: int64) = (bits &&& SignMask) = 0L

// ============================================================================
// Registration
// ============================================================================

/// Register all spec-like builtins
/// Must be called after BuiltinRegistry.initialize
let register () =
    printfn "Registering spec builtins..."

    // =========================================================================
    // String equality (byte-by-byte comparison using accessor modules)
    // =========================================================================
    registerBuiltin
        <@ stringEqual @>
        <@ fun (lenA: int32) (ptrA: int64) (lenB: int32) (ptrB: int64) ->
            if lenA <> lenB then
                int32 Tag.False  // Different lengths, not equal
            else
                let hdrA = JsString.header ptrA
                let hdrB = JsString.header ptrB
                let charsA = JsString.charsN hdrA (int64 lenA)
                let charsB = JsString.charsN hdrB (int64 lenB)
                let mutable i = 0L
                let mutable equal = 1L
                while equal = 1L && i < int64 lenA do
                    let charA = (charsA .@. i) .*-> (fun c -> c.Char) |> deref
                    let charB = (charsB .@. i) .*-> (fun c -> c.Char) |> deref
                    if charA <> charB then
                        equal <- 0L
                    i <- i + 1L
                if equal = 1L then int32 Tag.True else int32 Tag.False
        @>

    // =========================================================================
    // IsStrictlyEqual (ECMAScript 7.2.16)
    // https://tc39.es/ecma262/#sec-isstrictlyequal
    //
    // 1. If Type(x) !== Type(y), return false
    // 2. If x is a Number, then:
    //    a. If x is NaN, return false
    //    b. If y is NaN, return false
    //    c. If x has same Number value as y, return true
    //    d. If x is +0 and y is -0, return true
    //    e. If x is -0 and y is +0, return true
    //    f. Return false
    // 3. Return SameValueNonNumber(x, y)
    // =========================================================================
    registerBuiltin
        <@ strictEqual @>
        <@ fun (a: Val) (b: Val) ->
            let numericBitsOrInvalid (v: Val) =
                let tag = int32 v &&& int32 Tag.Mask
                if tag = int32 Tag.Smi then
                    FloatI.fromInt (int64 (decodeSmi v))
                elif tag = int32 Tag.Heap && int32 v <> 0 then
                    let mutable abs = toAbsolute v
                    let mutable objTag0 = int64 (JsString.tag (JsString.header abs))
                    while objTag0 = HeapTagI64.Forwarded do
                        let fwdHdr = JsForwarding.header abs
                        let fwd = JsForwarding.forwarded fwdHdr
                        abs <- toAbsolute fwd
                        objTag0 <- int64 (JsString.tag (JsString.header abs))
                    if objTag0 = HeapTagI64.Number then
                        JsNumber.bits (JsNumber.header abs)
                    else
                        -1L
                else
                    -1L
            // Fast path: reference/bit equality (handles most primitives)
            if int32 a = int32 b then
                // But need to check for NaN === NaN case (should be false)
                let tagA = int32 a &&& int32 Tag.Mask
                if tagA = int32 Tag.Heap && int32 a <> 0 then
                    // Convert offset to absolute for heap access
                    let mutable absA = toAbsolute a
                    let mutable objTag0 = int64 (JsString.tag (JsString.header absA))
                    while objTag0 = HeapTagI64.Forwarded do
                        let fwdHdr = JsForwarding.header absA
                        let fwd = JsForwarding.forwarded fwdHdr
                        absA <- toAbsolute fwd
                        objTag0 <- int64 (JsString.tag (JsString.header absA))
                    // Use JsString.tag to read heap type (all heap objects have same tag layout)
                    let objTag = int64 (JsString.tag (JsString.header absA))
                    if objTag = HeapTagI64.Number then
                        let bits = JsNumber.bits (JsNumber.header absA)
                        // NaN: exponent=0x7FF and mantissa!=0
                        let exp = (bits >>> 52) &&& 0x7FFL
                        let man = bits &&& Float64.MantissaMask
                        if exp = 0x7FFL && man <> 0L then int32 Tag.False else int32 Tag.True
                    else int32 Tag.True
                else int32 Tag.True
            else
                let tagA = int32 a &&& int32 Tag.Mask
                let tagB = int32 b &&& int32 Tag.Mask
                // Different tags means different types
                if tagA <> tagB then
                    let bitsA = numericBitsOrInvalid a
                    let bitsB = numericBitsOrInvalid b
                    if bitsA <> -1L && bitsB <> -1L then
                        let expA = (bitsA >>> 52) &&& 0x7FFL
                        let manA = bitsA &&& Float64.MantissaMask
                        let expB = (bitsB >>> 52) &&& 0x7FFL
                        let manB = bitsB &&& Float64.MantissaMask
                        let isNaNA = expA = 0x7FFL && manA <> 0L
                        let isNaNB = expB = 0x7FFL && manB <> 0L
                        if isNaNA || isNaNB then int32 Tag.False
                        elif (bitsA &&& Float64.AbsMask) = (bitsB &&& Float64.AbsMask) then
                            if (bitsA &&& Float64.AbsMask) = 0L then int32 Tag.True
                            elif bitsA = bitsB then int32 Tag.True
                            else int32 Tag.False
                        else int32 Tag.False
                    else
                        int32 Tag.False
                elif tagA = int32 Tag.Smi then
                    // Both Smis but different values (already checked a = b)
                    int32 Tag.False
                elif tagA = int32 Tag.Heap then
                    // Convert offsets to absolute for heap access
                    let mutable absA = toAbsolute a
                    let mutable absB = toAbsolute b
                    let mutable objTagA0 = int64 (JsString.tag (JsString.header absA))
                    while objTagA0 = HeapTagI64.Forwarded do
                        let fwdHdr = JsForwarding.header absA
                        let fwd = JsForwarding.forwarded fwdHdr
                        absA <- toAbsolute fwd
                        objTagA0 <- int64 (JsString.tag (JsString.header absA))
                    let mutable objTagB0 = int64 (JsString.tag (JsString.header absB))
                    while objTagB0 = HeapTagI64.Forwarded do
                        let fwdHdr = JsForwarding.header absB
                        let fwd = JsForwarding.forwarded fwdHdr
                        absB <- toAbsolute fwd
                        objTagB0 <- int64 (JsString.tag (JsString.header absB))
                    let hdrA = JsString.header absA
                    let hdrB = JsString.header absB
                    let objTagA = int64 (JsString.tag hdrA)
                    let objTagB = int64 (JsString.tag hdrB)
                    if objTagA <> objTagB then
                        int32 Tag.False  // Different heap types
                    elif absA = absB && objTagA <> HeapTagI64.Number then
                        int32 Tag.True
                    elif load32int absA = Js.Runtime.BigInt.Header && load32int absB = Js.Runtime.BigInt.Header then
                        if bi_compare a b = 0L then int32 Tag.True else int32 Tag.False
                    elif objTagA = HeapTagI64.String then
                        let lenA = Str.length absA
                        let lenB = Str.length absB
                        if lenA <> lenB then
                            int32 Tag.False
                        else
                            let mutable i = 0L
                            let mutable equal = 1L
                            while equal = 1L && i < lenA do
                                if Str.get absA i <> Str.get absB i then
                                    equal <- 0L
                                i <- i + 1L
                            if equal = 1L then int32 Tag.True else int32 Tag.False
                    elif objTagA = HeapTagI64.Number then
                        // Number: check for NaN, then compare
                        let bitsA = JsNumber.bits (JsNumber.header absA)
                        let bitsB = JsNumber.bits (JsNumber.header absB)
                        // NaN !== anything (including NaN)
                        let expA = (bitsA >>> 52) &&& 0x7FFL
                        let manA = bitsA &&& Float64.MantissaMask
                        let expB = (bitsB >>> 52) &&& 0x7FFL
                        let manB = bitsB &&& Float64.MantissaMask
                        let isNaNA = expA = 0x7FFL && manA <> 0L
                        let isNaNB = expB = 0x7FFL && manB <> 0L
                        if isNaNA || isNaNB then int32 Tag.False
                        // +0 === -0 is true (compare absolute values)
                        elif (bitsA &&& Float64.AbsMask) = (bitsB &&& Float64.AbsMask) then
                            // Both zeros or same absolute value with same sign
                            if (bitsA &&& Float64.AbsMask) = 0L then int32 Tag.True  // Both zeros
                            elif bitsA = bitsB then int32 Tag.True  // Same value
                            else int32 Tag.False
                        else int32 Tag.False
                    else
                        // Object, Function, Array: reference equality only
                        int32 Tag.False
                else
                    // Null, Undefined: already checked a = b
                    int32 Tag.False
        @>

    // =========================================================================
    // typeof operator (accessor modules)
    // Returns a string representing the type of the operand
    // =========================================================================
    registerBuiltin
        <@ typeofOp @>
        <@ fun (x: Val) ->
            let tag = int32 x &&& int32 Tag.Mask
            if tag = int32 Tag.Null then
                // typeof null === "object" (historical quirk)
                TypeofStrings.objectPtr
            elif tag = int32 Tag.Undefined then
                TypeofStrings.undefinedPtr
            elif (tag &&& 0b110) = 0b100 then
                // Bool (100 or 101)
                TypeofStrings.booleanPtr
            elif tag = int32 Tag.Symbol then
                TypeofStrings.symbolPtr
            elif tag = int32 Tag.Smi then
                TypeofStrings.numberPtr
            elif tag = int32 Tag.Heap then
                // Convert offset to absolute for heap access
                let mutable absX = toAbsolute x
                let mutable objTag0 = int64 (JsString.tag (JsString.header absX))
                while objTag0 = HeapTagI64.Forwarded do
                    let fwdHdr = JsForwarding.header absX
                    let fwd = JsForwarding.forwarded fwdHdr
                    absX <- toAbsolute fwd
                    objTag0 <- int64 (JsString.tag (JsString.header absX))
                // Heap object - check header tag via accessor
                let objTag = int64 (JsString.tag (JsString.header absX))
                if objTag = HeapTagI64.Number then
                    TypeofStrings.numberPtr
                elif objTag = HeapTagI64.String then
                    TypeofStrings.stringPtr
                elif objTag = HeapTagI64.Function then
                    TypeofStrings.functionPtr
                elif objTag = HeapTagI64.Symbol then
                    TypeofStrings.symbolPtr
                else
                    // Object or Array
                    TypeofStrings.objectPtr
            else
                // Reserved tags - shouldn't happen
                TypeofStrings.undefinedPtr
        @>

    // =========================================================================
    // ToBoolean abstract operation (accessor modules)
    // JavaScript truthiness: false, null, undefined, 0, NaN, "" are falsy
    // Everything else is truthy
    // =========================================================================
    registerBuiltin
        <@ toBoolean @>
        <@ fun (x: Val) ->
            let tag = int32 x &&& int32 Tag.Mask
            if tag = int32 Tag.Null || tag = int32 Tag.Undefined then
                int32 Tag.False
            elif tag = int32 Tag.False then
                int32 Tag.False
            elif tag = int32 Tag.True then
                int32 Tag.True
            elif tag = int32 Tag.Smi then
                if (int32 x >>> 3) = 0 then int32 Tag.False else int32 Tag.True
            elif tag = int32 Tag.Heap then
                // Convert offset to absolute for heap access
                let absX = toAbsolute x
                let hdr = JsString.header absX
                let objTag = int64 (JsString.tag hdr)
                if objTag = HeapTagI64.Number then
                    // Number: +0, -0, and NaN are falsy
                    let bits = JsNumber.bits (JsNumber.header absX)
                    let IsZero = (bits &&& Float64.AbsMask) = 0L
                    let exp = (bits >>> 52) &&& 0x7FFL
                    let man = bits &&& Float64.MantissaMask
                    let IsNaN = exp = 0x7FFL && man <> 0L
                    if IsZero || IsNaN then int32 Tag.False else int32 Tag.True
                elif objTag = HeapTagI64.String then
                    let len = int64 (JsString.length hdr)
                    if len = 0L then int32 Tag.False else int32 Tag.True
                else
                    int32 Tag.True  // Objects always truthy
            else
                int32 Tag.False
        @>

    // =========================================================================
    // Abstract equality (==) with type coercion
    // Simplified version: just do reference equality for now
    // TODO: Add proper type coercion
    // =========================================================================
    registerBuiltin
        <@ abstractEqual @>
        <@ fun (a: Val) (b: Val) ->
            // Just reference equality for now
            // Full implementation would need type coercion
            if a = b then int32 Tag.True else int32 Tag.False
        @>

    // =========================================================================
    // JavaScript + operator (numeric addition for Smis)
    // Assumes both operands are Smis (type checked by caller)
    // =========================================================================
    registerBuiltin
        <@ jsAdd @>
        <@ fun (a: Val) (b: Val) ->
            // Smi + Smi: (a-1) + b preserves tag
            Val (int32 a + int32 b - 1)
        @>

    // =========================================================================
    // JavaScript - operator (subtraction)
    // Assumes both operands are Smis (type checked by caller)
    // =========================================================================
    registerBuiltin
        <@ jsSub @>
        <@ fun (a: Val) (b: Val) ->
            // Smi - Smi: a - b + 1 preserves tag
            Val (int32 a - int32 b + 1)
        @>

    // =========================================================================
    // Abstract Relational Comparison (ECMAScript 7.2.14) - Simplified
    // https://tc39.es/ecma262/#sec-abstract-relational-comparison
    //
    // Handles primitive numeric values and string-string lexicographic order.
    // TODO: Return an internal undefined/NaN relational result so <= and >= do
    // not have to approximate by inverting < for unsupported coercions.
    // =========================================================================
    registerBuiltin
        <@ jsLessThan @>
        <@ fun (a: Val) (b: Val) ->
            let nanBits = 0x7FF8000000000000L
            let tagA = int32 a &&& int32 Tag.Mask
            let tagB = int32 b &&& int32 Tag.Mask
            let mutable absA = 0L
            let mutable absB = 0L
            let mutable objTagA = -1L
            let mutable objTagB = -1L
            let mutable bitsA = nanBits
            let mutable bitsB = nanBits
            if tagA = int32 Tag.Smi then
                bitsA <- FloatI.fromInt (int64 (decodeSmi a))
            elif tagA = int32 Tag.Heap && int32 a <> 0 then
                absA <- toAbsolute a
                objTagA <- int64 (JsString.tag (JsString.header absA))
                while objTagA = HeapTagI64.Forwarded do
                    let fwdHdr = JsForwarding.header absA
                    let fwd = JsForwarding.forwarded fwdHdr
                    absA <- toAbsolute fwd
                    objTagA <- int64 (JsString.tag (JsString.header absA))
                if objTagA = HeapTagI64.Number then
                    bitsA <- JsNumber.bits (JsNumber.header absA)
            elif int32 a = int32 Tag.True then
                bitsA <- FloatI.fromInt 1L
            elif int32 a = int32 Tag.False || int32 a = int32 Tag.Null then
                bitsA <- FloatI.fromInt 0L
            if tagB = int32 Tag.Smi then
                bitsB <- FloatI.fromInt (int64 (decodeSmi b))
            elif tagB = int32 Tag.Heap && int32 b <> 0 then
                absB <- toAbsolute b
                objTagB <- int64 (JsString.tag (JsString.header absB))
                while objTagB = HeapTagI64.Forwarded do
                    let fwdHdr = JsForwarding.header absB
                    let fwd = JsForwarding.forwarded fwdHdr
                    absB <- toAbsolute fwd
                    objTagB <- int64 (JsString.tag (JsString.header absB))
                if objTagB = HeapTagI64.Number then
                    bitsB <- JsNumber.bits (JsNumber.header absB)
            elif int32 b = int32 Tag.True then
                bitsB <- FloatI.fromInt 1L
            elif int32 b = int32 Tag.False || int32 b = int32 Tag.Null then
                bitsB <- FloatI.fromInt 0L
            if objTagA = HeapTagI64.String && objTagB = HeapTagI64.String then
                let lenA = Str.length absA
                let lenB = Str.length absB
                let mutable i = 0L
                let mutable result = int32 Tag.False
                let mutable decided = 0L
                let minLen = if lenA < lenB then lenA else lenB
                while decided = 0L && i < minLen do
                    let ca = Str.get absA i
                    let cb = Str.get absB i
                    if ca < cb then
                        result <- int32 Tag.True
                        decided <- 1L
                    elif ca > cb then
                        result <- int32 Tag.False
                        decided <- 1L
                    else
                        i <- i + 1L
                if decided = 0L && lenA < lenB then int32 Tag.True else result
            else
                let expA = (bitsA >>> 52) &&& 0x7FFL
                let manA = bitsA &&& Float64.MantissaMask
                let expB = (bitsB >>> 52) &&& 0x7FFL
                let manB = bitsB &&& Float64.MantissaMask
                if (expA = 0x7FFL && manA <> 0L) || (expB = 0x7FFL && manB <> 0L) then
                    int32 Tag.False
                elif FloatI.cmp bitsA bitsB < 0L then
                    int32 Tag.True
                else
                    int32 Tag.False
        @>

    // =========================================================================
    // JavaScript <= operator. This cannot be implemented as `!(b < a)` because
    // Abstract Relational Comparison has an unordered result for NaN/undefined;
    // ordered <=/>= must return false for that case.
    // =========================================================================
    registerBuiltin
        <@ jsLessOrEqual @>
        <@ fun (a: Val) (b: Val) ->
            let nanBits = 0x7FF8000000000000L
            let tagA = int32 a &&& int32 Tag.Mask
            let tagB = int32 b &&& int32 Tag.Mask
            let mutable absA = 0L
            let mutable absB = 0L
            let mutable objTagA = -1L
            let mutable objTagB = -1L
            let mutable bitsA = nanBits
            let mutable bitsB = nanBits
            if tagA = int32 Tag.Smi then
                bitsA <- FloatI.fromInt (int64 (decodeSmi a))
            elif tagA = int32 Tag.Heap && int32 a <> 0 then
                absA <- toAbsolute a
                objTagA <- int64 (JsString.tag (JsString.header absA))
                while objTagA = HeapTagI64.Forwarded do
                    let fwdHdr = JsForwarding.header absA
                    let fwd = JsForwarding.forwarded fwdHdr
                    absA <- toAbsolute fwd
                    objTagA <- int64 (JsString.tag (JsString.header absA))
                if objTagA = HeapTagI64.Number then
                    bitsA <- JsNumber.bits (JsNumber.header absA)
            elif int32 a = int32 Tag.True then
                bitsA <- FloatI.fromInt 1L
            elif int32 a = int32 Tag.False || int32 a = int32 Tag.Null then
                bitsA <- FloatI.fromInt 0L
            if tagB = int32 Tag.Smi then
                bitsB <- FloatI.fromInt (int64 (decodeSmi b))
            elif tagB = int32 Tag.Heap && int32 b <> 0 then
                absB <- toAbsolute b
                objTagB <- int64 (JsString.tag (JsString.header absB))
                while objTagB = HeapTagI64.Forwarded do
                    let fwdHdr = JsForwarding.header absB
                    let fwd = JsForwarding.forwarded fwdHdr
                    absB <- toAbsolute fwd
                    objTagB <- int64 (JsString.tag (JsString.header absB))
                if objTagB = HeapTagI64.Number then
                    bitsB <- JsNumber.bits (JsNumber.header absB)
            elif int32 b = int32 Tag.True then
                bitsB <- FloatI.fromInt 1L
            elif int32 b = int32 Tag.False || int32 b = int32 Tag.Null then
                bitsB <- FloatI.fromInt 0L
            if objTagA = HeapTagI64.String && objTagB = HeapTagI64.String then
                let lenA = Str.length absA
                let lenB = Str.length absB
                let mutable i = 0L
                let mutable result = int32 Tag.False
                let mutable decided = 0L
                let minLen = if lenA < lenB then lenA else lenB
                while decided = 0L && i < minLen do
                    let ca = Str.get absA i
                    let cb = Str.get absB i
                    if ca < cb then
                        result <- int32 Tag.True
                        decided <- 1L
                    elif ca > cb then
                        result <- int32 Tag.False
                        decided <- 1L
                    else
                        i <- i + 1L
                if decided = 0L && lenA <= lenB then int32 Tag.True else result
            else
                let expA = (bitsA >>> 52) &&& 0x7FFL
                let manA = bitsA &&& Float64.MantissaMask
                let expB = (bitsB >>> 52) &&& 0x7FFL
                let manB = bitsB &&& Float64.MantissaMask
                if (expA = 0x7FFL && manA <> 0L) || (expB = 0x7FFL && manB <> 0L) then
                    int32 Tag.False
                elif FloatI.cmp bitsA bitsB <= 0L then
                    int32 Tag.True
                else
                    int32 Tag.False
        @>

    // =========================================================================
    // ToBoolean (ECMAScript 7.1.2) - accessor module version with DU pattern matching
    // https://tc39.es/ecma262/#sec-toboolean
    //
    // | Argument Type | Result |
    // |---------------|--------|
    // | Undefined     | false  |
    // | Null          | false  |
    // | Boolean       | argument unchanged |
    // | Number        | false if +0, -0, or NaN; otherwise true |
    // | String        | false if empty string; otherwise true |
    // | Object        | true |
    // =========================================================================
    registerBuiltin
        <@ toBoolean @>
        <@ fun (x: Val) ->
            match jsVal (int64 x) with
            | Null -> int32 Tag.False
            | Undefined -> int32 Tag.False
            | Bool b -> if b then int32 Tag.True else int32 Tag.False
            | Smi n -> if n = 0 then int32 Tag.False else int32 Tag.True
            | Heap p ->
                let hdr = JsString.header p
                let objTag = int64 (JsString.tag hdr)
                if objTag = HeapTagI64.Number then
                    // Number: false if +0, -0, or NaN
                    let bits = JsNumber.bits (JsNumber.header p)
                    let IsZero = (bits &&& Float64.AbsMask) = 0L
                    let exp = (bits >>> 52) &&& 0x7FFL
                    let man = bits &&& Float64.MantissaMask
                    let IsNaN = exp = 0x7FFL && man <> 0L
                    if IsZero || IsNaN then int32 Tag.False else int32 Tag.True
                elif objTag = HeapTagI64.String then
                    // String: false if empty
                    let len = int64 (JsString.length hdr)
                    if len = 0L then int32 Tag.False else int32 Tag.True
                else
                    // Object, Function, Array: always truthy
                    int32 Tag.True
        @>

    // =========================================================================
    // allocNumber - Allocate a HeapNumber (accessor modules)
    // Layout: [tag:4][padding:4][float64:8] = 16 bytes
    // =========================================================================
    registerBuiltin
        <@ allocNumber @>
        <@ fun (bits: int64) ->
            let addr = allocPtr()
            allocPtrSet (addr + 16L) |> ignore  // Advance alloc pointer (4 tag + 8 float64 = 12, aligned to 16)
            // Write header via accessor module: tag=0
            let hdr = JsNumber.header addr
            (hdr .*-> fun h -> h.Tag) *<- 0
            // Write float64 bits
            JsNumber.setBits hdr bits
            toOffset addr  // Return as offset from heap base (int32)
        @>

    // =========================================================================
    // ToNumber (ECMAScript 7.1.4) - accessor module version
    // https://tc39.es/ecma262/#sec-tonumber
    //
    // | Argument Type | Result |
    // |---------------|--------|
    // | Undefined     | NaN |
    // | Null          | +0 |
    // | Boolean       | 1 if true, 0 if false |
    // | Number        | argument unchanged |
    // | String        | StringToNumber (simplified: NaN for now) |
    // | Object        | ToPrimitive then ToNumber |
    // =========================================================================
    registerBuiltin
        <@ toNumber @>
        <@ fun (x: Val) ->
            match jsVal (int64 x) with
            | Undefined ->
                allocNumber Float64.QuietNaN
            | Null ->
                // +0 as Smi: (0 << 3) | 1 = 1
                mkSmi 0
            | Bool b ->
                // 1 or 0 as Smi
                if b then mkSmi 1 else mkSmi 0
            | Smi n ->
                // Already a number (small integer)
                x
            | Heap p ->
                let hdr = JsString.header p
                let objTag = int64 (JsString.tag hdr)
                if objTag = HeapTagI64.Number then
                    x  // Already a HeapNumber
                elif objTag = HeapTagI64.String then
                    // String → Number (simplified: 0 for empty, NaN for non-numeric)
                    let len = int64 (JsString.length hdr)
                    if len = 0L then mkSmi 0  // 0 as Smi
                    else allocNumber Float64.QuietNaN
                else
                    // Object → ToPrimitive then ToNumber (simplified: NaN)
                    allocNumber Float64.QuietNaN
        @>

    // =========================================================================
    // BaselineV4 parent environment slot accessors for non-local tiering
    // Function layout: [+16] = b4Env ref; b4Env layout: [+4] = parent, [+8 + slot*4] = value.
    // =========================================================================
    registerBuiltin
        <@ baseline_env_slot_get @>
        <@ fun (fnVal: Val) (depth: int64) (slot: int64) ->
            let mutable fnAbs = toAbsolute fnVal
            while load8i fnAbs = HeapTagI64.Forwarded do
                let fwd = load32i (fnAbs + 4L)
                fnAbs <- toAbsolute fwd
            let mutable envVal = load32i (fnAbs + 16L)
            let mutable envAbs = toAbsolute envVal
            while load8i envAbs = HeapTagI64.Forwarded do
                envVal <- load32i (envAbs + 4L)
                envAbs <- toAbsolute envVal
            let mutable rem = depth
            while rem > 0L do
                envVal <- load32i (envAbs + 4L)
                envAbs <- toAbsolute envVal
                while load8i envAbs = HeapTagI64.Forwarded do
                    envVal <- load32i (envAbs + 4L)
                    envAbs <- toAbsolute envVal
                rem <- rem - 1L
            let mutable res = load32i (envAbs + 8L + slot * 4L)
            let resBits = int64 res &&& 0xFFFFFFFFL
            if resBits <> 0L && (resBits &&& 7L) = 0L then
                let mutable resAbs = toAbsolute res
                while load8i resAbs = HeapTagI64.Forwarded do
                    res <- load32i (resAbs + 4L)
                    resAbs <- toAbsolute res
            res
        @>

    registerBuiltin
        <@ baseline_env_slot_set @>
        <@ fun (fnVal: Val) (depth: int64) (slot: int64) (newVal: Val) ->
            let mutable fnAbs = toAbsolute fnVal
            while load8i fnAbs = HeapTagI64.Forwarded do
                let fwd = load32i (fnAbs + 4L)
                fnAbs <- toAbsolute fwd
            let mutable envVal = load32i (fnAbs + 16L)
            let mutable envAbs = toAbsolute envVal
            while load8i envAbs = HeapTagI64.Forwarded do
                envVal <- load32i (envAbs + 4L)
                envAbs <- toAbsolute envVal
            let mutable rem = depth
            while rem > 0L do
                envVal <- load32i (envAbs + 4L)
                envAbs <- toAbsolute envVal
                while load8i envAbs = HeapTagI64.Forwarded do
                    envVal <- load32i (envAbs + 4L)
                    envAbs <- toAbsolute envVal
                rem <- rem - 1L
            let slotAddr = envAbs + 8L + slot * 4L
            store32i slotAddr (int32 newVal) |> ignore
            let nv = int64 newVal &&& 0xFFFFFFFFL
            let ctx = contextBase()
            let oldGenBase = load64i (ctx + EnvSlotOffsets.OldGenBase)
            let oldGenEnd = load64i (ctx + EnvSlotOffsets.OldGenEnd)
            if slotAddr >= oldGenBase && slotAddr < oldGenEnd then
                let youngLimit = load64i (ctx + EnvSlotOffsets.YoungLimit)
                if nv > 0L && (nv &&& 7L) = 0L && nv < youngLimit then
                    let rel = slotAddr - heapBase()
                    store8i (load64i (ctx + EnvSlotOffsets.CardTableBase) + (rel >>> EnvSlotOffsets.CardShift)) 1L |> ignore
                    store8i (load64i (ctx + EnvSlotOffsets.CardSummaryBase) + (rel >>> EnvSlotOffsets.SummaryShift)) 1L |> ignore
            newVal
        @>

    printfn "  registered spec builtins"

/// Initialize typeof string pointers (call after heap is ready)
let initTypeofStrings (heap: Js.Runtime.Heap.Heap) =
    TypeofStrings.numberPtr <- Val (int32 (heap.AllocPermanentStringValue("number").Bits))
    TypeofStrings.stringPtr <- Val (int32 (heap.AllocPermanentStringValue("string").Bits))
    TypeofStrings.booleanPtr <- Val (int32 (heap.AllocPermanentStringValue("boolean").Bits))
    TypeofStrings.undefinedPtr <- Val (int32 (heap.AllocPermanentStringValue("undefined").Bits))
    TypeofStrings.objectPtr <- Val (int32 (heap.AllocPermanentStringValue("object").Bits))
    TypeofStrings.functionPtr <- Val (int32 (heap.AllocPermanentStringValue("function").Bits))
    TypeofStrings.symbolPtr <- Val (int32 (heap.AllocPermanentStringValue("symbol").Bits))
