/// Spec-like builtin implementations using QuoteLang DU pattern matching
/// These builtins use the new JsVal/HeapVal discriminated unions for type-safe operations
module Js.Runtime.SpecBuiltins

open Js.Value.JsTypes
open Js.Value.Tagged
open Js.QuoteLang.TypedPtr
open Js.QuoteLang.QuoteLang
open Js.Runtime.BuiltinRegistry

// ============================================================================
// Builtin Marker Functions
// These are the signatures that will be recognized by QuoteLang
// The actual implementations are provided via registerBuiltin
// ============================================================================

/// String content equality (byte-by-byte comparison)
let stringEqual (lenA: int32) (ptrA: int64) (lenB: int32) (ptrB: int64) : int64 =
    failwith "builtin"

/// Allocate a string from a literal (returns JsVal as int64)
let allocString (hash: int64) : int64 =
    failwith "builtin"

/// Strict equality (===) operator
let strictEqual (a: int64) (b: int64) : int64 =
    failwith "builtin"

/// typeof operator
let typeofOp (x: int64) : int64 =
    failwith "builtin"

/// ToBoolean abstract operation (truthiness)
let toBoolean (x: int64) : int64 =
    failwith "builtin"

/// Abstract equality (==) with type coercion
let abstractEqual (a: int64) (b: int64) : int64 =
    failwith "builtin"

/// JavaScript + operator (addition or string concatenation)
let jsAdd (a: int64) (b: int64) : int64 =
    failwith "builtin"

/// JavaScript - operator (subtraction with coercion)
let jsSub (a: int64) (b: int64) : int64 =
    failwith "builtin"

/// JavaScript < operator (less than with coercion)
let jsLessThan (a: int64) (b: int64) : int64 =
    failwith "builtin"

// ============================================================================
// String literal table for typeof results
// These are pre-allocated at initialization
// ============================================================================

// Hash values for typeof result strings (will be resolved to actual string pointers)
module TypeofStrings =
    let mutable numberPtr: int64 = 0L
    let mutable stringPtr: int64 = 0L
    let mutable booleanPtr: int64 = 0L
    let mutable undefinedPtr: int64 = 0L
    let mutable objectPtr: int64 = 0L
    let mutable functionPtr: int64 = 0L

// ============================================================================
// Heap tag constants (as int64 for QuoteLang)
// ============================================================================

module HeapTagI64 =
    let Number = 0L
    let String = 1L
    let Object = 2L
    let Function = 3L
    let Array = 4L

// ============================================================================
// Registration
// ============================================================================

/// Register all spec-like builtins
/// Must be called after BuiltinRegistry.initialize
let register () =
    printfn "Registering spec builtins..."

    // =========================================================================
    // String equality (byte-by-byte comparison)
    // =========================================================================
    registerBuiltin
        <@ stringEqual @>
        <@ fun (lenA: int32) (ptrA: int64) (lenB: int32) (ptrB: int64) ->
            if lenA <> lenB then
                Tag.False  // Different lengths, not equal
            else
                // Compare bytes starting at offset 8 (after header)
                let dataA = ptrA + 8L
                let dataB = ptrB + 8L
                let mutable i = 0L
                let mutable equal = 1L
                while equal = 1L && i < int64 lenA do
                    if load8i (dataA + i) <> load8i (dataB + i) then
                        equal <- 0L
                    i <- i + 1L
                if equal = 1L then Tag.True else Tag.False
        @>

    // =========================================================================
    // Strict equality (===)
    // For primitives: value equality
    // For objects: reference equality
    // For strings: content equality
    // =========================================================================
    registerBuiltin
        <@ strictEqual @>
        <@ fun (a: int64) (b: int64) ->
            // Fast path: reference equality
            if a = b then
                Tag.True
            else
                // Extract tags
                let tagA = a &&& Tag.Mask
                let tagB = b &&& Tag.Mask
                // Different tags means different types (except Bool variants)
                if tagA <> tagB then
                    // Special case: both could be bools (100 or 101)
                    if (tagA &&& 0b110L) = 0b100L && (tagB &&& 0b110L) = 0b100L then
                        // Both are bools but different values
                        Tag.False
                    else
                        Tag.False
                elif tagA = Tag.Smi then
                    // Both are Smis - compare values (already checked a = b above)
                    Tag.False
                elif tagA = Tag.Heap then
                    // Both are heap pointers - check if same type
                    let objTagA = load8i a
                    let objTagB = load8i b
                    if objTagA <> objTagB then
                        Tag.False
                    elif objTagA = HeapTagI64.String then
                        // String comparison: compare content
                        let lenA = load32i (a + 4L)
                        let lenB = load32i (b + 4L)
                        stringEqual (int32 lenA) a (int32 lenB) b
                    elif objTagA = HeapTagI64.Number then
                        // HeapNumber comparison: compare float64 bits at offset 8
                        let valA = load64i (a + 8L)
                        let valB = load64i (b + 8L)
                        if valA = valB then Tag.True else Tag.False
                    else
                        // Objects, Functions, Arrays: reference equality only
                        Tag.False
                else
                    // Other primitive tags (Null, Undefined) - already checked a = b
                    Tag.False
        @>

    // =========================================================================
    // typeof operator
    // Returns a string representing the type of the operand
    // =========================================================================
    registerBuiltin
        <@ typeofOp @>
        <@ fun (x: int64) ->
            let tag = x &&& Tag.Mask
            if tag = Tag.Null then
                // typeof null === "object" (historical quirk)
                TypeofStrings.objectPtr
            elif tag = Tag.Undefined then
                TypeofStrings.undefinedPtr
            elif (tag &&& 0b110L) = 0b100L then
                // Bool (100 or 101)
                TypeofStrings.booleanPtr
            elif tag = Tag.Smi then
                TypeofStrings.numberPtr
            elif tag = Tag.Heap then
                // Heap object - check header tag
                let objTag = load8i x
                if objTag = HeapTagI64.Number then
                    TypeofStrings.numberPtr
                elif objTag = HeapTagI64.String then
                    TypeofStrings.stringPtr
                elif objTag = HeapTagI64.Function then
                    TypeofStrings.functionPtr
                else
                    // Object or Array
                    TypeofStrings.objectPtr
            else
                // Reserved tags - shouldn't happen
                TypeofStrings.undefinedPtr
        @>

    // =========================================================================
    // ToBoolean abstract operation
    // JavaScript truthiness: false, null, undefined, 0, NaN, "" are falsy
    // Everything else is truthy
    // =========================================================================
    registerBuiltin
        <@ toBoolean @>
        <@ fun (x: int64) ->
            let tag = x &&& Tag.Mask
            if tag = Tag.Null || tag = Tag.Undefined then
                Tag.False  // null and undefined are falsy
            elif tag = Tag.False then
                Tag.False  // false is falsy
            elif tag = Tag.True then
                Tag.True   // true is truthy
            elif tag = Tag.Smi then
                // 0 is falsy, non-zero is truthy
                if (x >>> 3) = 0L then Tag.False else Tag.True
            elif tag = Tag.Heap then
                // Check heap object type
                let objTag = load8i x
                if objTag = HeapTagI64.Number then
                    // Number: 0 and NaN are falsy
                    let bits = load64i (x + 8L)
                    // Check for 0.0 or NaN (simplified: just check for 0 bits)
                    if bits = 0L then Tag.False else Tag.True
                elif objTag = HeapTagI64.String then
                    // Empty string is falsy
                    let len = load32i (x + 4L)
                    if len = 0L then Tag.False else Tag.True
                else
                    // Objects, Functions, Arrays are always truthy
                    Tag.True
            else
                Tag.False  // Reserved tags - shouldn't happen
        @>

    // =========================================================================
    // Abstract equality (==) with type coercion
    // Simplified version: just do reference equality for now
    // TODO: Add proper type coercion
    // =========================================================================
    registerBuiltin
        <@ abstractEqual @>
        <@ fun (a: int64) (b: int64) ->
            // Just reference equality for now
            // Full implementation would need type coercion
            if a = b then Tag.True else Tag.False
        @>

    // =========================================================================
    // JavaScript + operator (numeric addition for Smis)
    // Assumes both operands are Smis (type checked by caller)
    // =========================================================================
    registerBuiltin
        <@ jsAdd @>
        <@ fun (a: int64) (b: int64) ->
            // Smi + Smi: (a-1) + b preserves tag
            // Because: a = (val_a << 3) | 1, b = (val_b << 3) | 1
            // (a - 1) + b = (val_a << 3) + (val_b << 3) + 1 = ((val_a + val_b) << 3) + 1
            a + b - 1L
        @>

    // =========================================================================
    // JavaScript - operator (subtraction)
    // Assumes both operands are Smis (type checked by caller)
    // =========================================================================
    registerBuiltin
        <@ jsSub @>
        <@ fun (a: int64) (b: int64) ->
            // Smi - Smi: a - b + 1 preserves tag
            // Because: a - b = ((val_a - val_b) << 3)
            // Adding 1 restores the Smi tag
            a - b + 1L
        @>

    // =========================================================================
    // JavaScript < operator (less than)
    // Assumes both operands are Smis (type checked by caller)
    // =========================================================================
    registerBuiltin
        <@ jsLessThan @>
        <@ fun (a: int64) (b: int64) ->
            // For Smis, direct comparison works because encoding preserves order
            if a < b then Tag.True else Tag.False
        @>

    // =========================================================================
    // TEST: Spec-like toBoolean using DU pattern matching
    // This uses the JsVal discriminated union with match syntax
    // =========================================================================
    printfn "  Testing DU pattern matching..."
    registerBuiltin
        <@ toBoolean @>  // Override the previous registration
        <@ fun (x: int64) ->
            match jsVal x with
            | Null -> Tag.False
            | Undefined -> Tag.False
            | Bool b -> if b then Tag.True else Tag.False
            | Smi n -> if n = 0 then Tag.False else Tag.True
            | Heap p ->
                // For heap objects, always truthy for now
                // Full impl would check for empty string, 0.0, NaN
                Tag.True
        @>

    printfn "  registered spec builtins"

/// Initialize typeof string pointers (call after heap is ready)
let initTypeofStrings (heap: Js.Runtime.Heap.Heap) =
    TypeofStrings.numberPtr <- int64 (heap.AllocString("number")) ||| Tag.Heap
    TypeofStrings.stringPtr <- int64 (heap.AllocString("string")) ||| Tag.Heap
    TypeofStrings.booleanPtr <- int64 (heap.AllocString("boolean")) ||| Tag.Heap
    TypeofStrings.undefinedPtr <- int64 (heap.AllocString("undefined")) ||| Tag.Heap
    TypeofStrings.objectPtr <- int64 (heap.AllocString("object")) ||| Tag.Heap
    TypeofStrings.functionPtr <- int64 (heap.AllocString("function")) ||| Tag.Heap
