/// QuoteLang markers: functions recognized by the quotation compiler
/// Users open this module to use markers in quotations
module Js.QuoteLang.QuoteLang

// ============================================================================
// Intrinsic functions (markers for the compiler)
// These are recognized by name in the quotation compiler
// ============================================================================

/// Reinterpret a pointer as a typed struct reference
/// Zero-cost at runtime - just provides type info for field access
let fromPtr<'T> (ptr: nativeint) : 'T = Unchecked.defaultof<'T>

/// Reinterpret a pointer as a typed array with given length
/// Zero-cost at runtime - just provides type info for indexing
let fromPtrArray<'T> (ptr: nativeint) (length: int) : 'T array = [||]

/// Get raw pointer from typed reference (for pointer arithmetic)
let toPtr<'T> (value: 'T) : nativeint = 0n

/// Load 8-bit value from pointer
let load8 (ptr: nativeint) : int64 = 0L

/// Load 32-bit value from pointer
let load32 (ptr: nativeint) : int64 = 0L

/// Load 64-bit value from pointer
let load64 (ptr: nativeint) : int64 = 0L

/// Store 8-bit value to pointer
let store8 (ptr: nativeint) (value: int64) : unit = ()

/// Store 32-bit value to pointer
let store32 (ptr: nativeint) (value: int64) : unit = ()

/// Store 64-bit value to pointer
let store64 (ptr: nativeint) (value: int64) : unit = ()

/// Size of type in bytes
let sizeOf<'T> : int = 0

/// Call function pointer with 1 argument
let callIndirect1 (funcPtr: int64) (arg1: int64) : int64 = 0L

/// Call function pointer with 2 arguments
let callIndirect2 (funcPtr: int64) (arg1: int64) (arg2: int64) : int64 = 0L

/// Call function pointer with 3 arguments
let callIndirect3 (funcPtr: int64) (arg1: int64) (arg2: int64) (arg3: int64) : int64 = 0L

/// Read allocation pointer
let allocPtr () : int64 = 0L

/// Set allocation pointer, returns old value
let allocPtrSet (value: int64) : int64 = 0L

/// Read heap base (R14 register)
let heapBase () : int64 = 0L

// ============================================================================
// Int64-address versions (for JS runtime where pointers are int64)
// ============================================================================

/// Load 8-bit value from int64 address
let load8i (addr: int64) : int64 = 0L

/// Load 32-bit value from int64 address
let load32i (addr: int64) : int64 = 0L

/// Load 64-bit value from int64 address
let load64i (addr: int64) : int64 = 0L

/// Store 8-bit value to int64 address, returns 0
let store8i (addr: int64) (value: int64) : int64 = 0L

/// Store 32-bit value to int64 address, returns 0
let store32i (addr: int64) (value: int64) : int64 = 0L

/// Store 64-bit value to int64 address, returns 0
let store64i (addr: int64) (value: int64) : int64 = 0L

/// Memory barrier (mfence) - ensures memory ordering for lock-free data structures
let memBarrier () : unit = ()

// ============================================================================
// Struct/Array markers
// ============================================================================

/// Get size of struct type (marker - for use in quotations)
let structSize<'T when 'T : struct> () : int64 = 0L

/// Get pointer to array element
let arrayElem<'T when 'T : struct> (baseAddr: int64) (index: int64) : int64 = 0L

/// Get pointer to struct field (resolved via reflection at compile time)
let fieldPtr<'T, 'F when 'T : struct> (structAddr: int64) (fieldGetter: 'T -> 'F) : int64 = 0L

/// Load struct field value (combines fieldPtr + load)
let fieldGet<'T, 'F when 'T : struct> (structAddr: int64) (fieldGetter: 'T -> 'F) : int64 = 0L

/// Store to struct field (combines fieldPtr + store)
let fieldSet<'T, 'F when 'T : struct> (structAddr: int64) (fieldGetter: 'T -> 'F) (value: int64) : int64 = 0L

/// Sign-extend 32-bit value to 64-bit
let signExtend32 (value: int64) : int64 = 0L

/// Check if value is in range [lo, hi)
let inRange (value: int64) (lo: int64) (hi: int64) : int64 = 0L
