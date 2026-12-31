/// QuoteLang markers: functions recognized by the quotation compiler
/// Users open this module to use markers in quotations
module Js.QuoteLang.QuoteLang

open System
open System.Reflection

/// The 32-bit form of a JS value (Js.QuoteLang.Val, defined before the heap layouts).
type Val = Js.QuoteLang.Val

/// Marker attribute: when placed on a stub function, the quotation compiler
/// auto-registers it at startup so any <@ ... @> quotation can call it as a
/// normal F# function and get an explicit semantic builtin call.
[<AttributeUsage(AttributeTargets.Method, Inherited = false)>]
type QuoteBuiltinAttribute() = inherit System.Attribute()

let private quoteBuiltinAttrType = typeof<QuoteBuiltinAttribute>

/// Marks the parameter of a DSL marker through which a quotation-local F#
/// function is handed to JavaScript as a function object. A local function
/// passed in such a position is a JS-callable function: JavaScript calls it
/// with a receiver, so its FIRST parameter is its `this`. The quotation
/// compiler reads this registration - never the parameter's name - to give the
/// function the receiver-taking calling convention.
[<AttributeUsage(AttributeTargets.Parameter, Inherited = false)>]
type JsCallableAttribute() = inherit System.Attribute()

let private registeredBuiltinAssemblies = System.Collections.Generic.HashSet<Assembly>()
let private builtinAssemblyLock = obj ()

/// Discover all methods decorated with [<QuoteBuiltin>] in a given assembly.
let discoverQuoteBuiltinsInAssembly (asm: Assembly) : System.Reflection.MethodInfo list =
    if isNull asm then []
    else
        let flags = BindingFlags.Public ||| BindingFlags.Static ||| BindingFlags.DeclaredOnly
        asm.GetTypes()
        |> Seq.collect (fun ty -> ty.GetMethods(flags))
        |> Seq.filter (fun mi ->
               mi.GetCustomAttributes(false) |> Seq.exists (fun a -> quoteBuiltinAttrType = a.GetType()))
        |> List.ofSeq

/// Register an external assembly containing [<QuoteBuiltin>] marker methods.
let registerBuiltinAssembly (asm: Assembly) : unit =
    if not (isNull asm) then
        lock builtinAssemblyLock (fun () ->
            registeredBuiltinAssemblies.Add(asm) |> ignore)

/// Discover all methods decorated with [<QuoteBuiltin>] in this assembly
/// and any registered external assemblies.
/// Called once at startup to populate the registration set.
let discoverQuoteBuiltins () : System.Reflection.MethodInfo list =
    let assemblies =
        lock builtinAssemblyLock (fun () ->
            let list = ResizeArray<Assembly>()
            list.Add(Assembly.GetExecutingAssembly())
            for asm in registeredBuiltinAssemblies do
                if not (list.Contains(asm)) then
                    list.Add(asm)
            list.ToArray())
    assemblies
    |> Seq.collect discoverQuoteBuiltinsInAssembly
    |> Seq.distinct
    |> List.ofSeq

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

/// Call function pointer with 4 arguments
let callIndirect4 (funcPtr: int64) (arg1: int64) (arg2: int64) (arg3: int64) (arg4: int64) : int64 = 0L

/// Convert heap number (absolute ptr) to heap string (absolute ptr)
let numToStr (absPtr: int64) : int64 = 0L

/// Regex VM: run bytecode on string, return 1 if matched, 0 if not.
/// On match, captures are written to capsBase; group 0 end is at capsBase+4.
[<QuoteBuiltin>]
let regexVmRun (bcBase: int64) (bcLen: int64) (strOff: Val) (flags: int64) (sp: int64) (numSlots: int64) (capsBase: int64) (stackBase: int64) : int64 = 0L

/// Regex exec helper implemented in JIT-compiled QuoteLang, not managed code.
[<QuoteBuiltin>]
let regex_exec_from (reOff: Val) (strOff: Val) (fromPos: int32) : Val = Val 0
[<QuoteBuiltin>]
let regex_exec_with_mode (reOff: Val) (strOff: Val) (fromPos: int32) (statefulMatch: int64) : Val = Val 0

/// Managed linear regex fast path for regular-subset patterns.
[<QuoteBuiltin>]
let regex_linear_exec (reOff: Val) (strOff: Val) (fromPos: int32) : Val = Val 0

/// Read allocation pointer
let allocPtr () : int64 = 0L

/// Set allocation pointer, returns old value
let allocPtrSet (value: int64) : int64 = 0L

/// Allocate `bytes` (zero-filled, committed) and return the absolute address:
/// the checked allocation - collects when the nursery is full, and a block that
/// still does not fit throws RangeError (or ends the process). For a block of
/// unbounded size, which must not be written at allocPtr() unchecked.
let allocBytes (bytes: int64) : int64 = 0L

/// Call the runtime's heap-exhausted handler (the one the checked allocation calls when a
/// block does not fit after a collection) with a reason code and an auxiliary word. It does not
/// return; with no handler configured the code traps. For a runtime without a JS engine, whose
/// allocators cannot throw the RangeError (HeapExhaustedReason).
let heapExhausted (reason: int64) (aux: int64) : int64 = 0L

/// The checked allocators of the backend's storage primitives (docs/HEAP-LAYOUTS.md,
/// TypedPtr.Offsets): a zero-filled slots block of `count` traced 32-bit slots, and a
/// zero-filled bytes block of `count` elements of `width` bytes (1, 2, 4 or 8). Both
/// collect (allocBytes), go to old space when the nursery cannot take them, and throw the
/// RangeError for a size no block can have. They return the reference.
[<QuoteBuiltin>]
let heap_slots_alloc (count: int64) : Val = Val 0

[<QuoteBuiltin>]
let heap_bytes_alloc (count: int64) (width: int64) : Val = Val 0

[<QuoteBuiltin>]
let bi_compare (_a: Val) (_b: Val) : int64 = 0L

[<QuoteBuiltin>]
let bi_from_i64 (_bits: int64) : Val = Val 0

[<QuoteBuiltin>]
let bi_from_smi (_v: Val) : Val = Val 0

[<QuoteBuiltin>]
let bi_to_smi_or_self (_v: Val) : Val = Val 0

[<QuoteBuiltin>]
let bi_from_float (_bits: int64) : Val = Val 0

[<QuoteBuiltin>]
let bi_negate (_v: Val) : Val = Val 0

[<QuoteBuiltin>]
let bi_not (_v: Val) : Val = Val 0

[<QuoteBuiltin>]
let bi_shift (_v: Val) (_count: int64) : Val = Val 0

[<QuoteBuiltin>]
let bi_shift_by (_v: Val) (_b: Val) (_direction: int64) : Val = Val 0

[<QuoteBuiltin>]
let bi_truncate (_v: Val) (_width: int64) (_signed: bool) : Val = Val 0

[<QuoteBuiltin>]
let bi_bitop (_a: Val) (_b: Val) (_op: int64) : Val = Val 0

[<QuoteBuiltin>]
let bi_addsub (_a: Val) (_b: Val) (_subtract: bool) : Val = Val 0

[<QuoteBuiltin>]
let bi_compare_float (_a: Val) (_bits: int64) : int64 = 0L

[<QuoteBuiltin>]
let bi_mul (_a: Val) (_b: Val) : Val = Val 0

[<QuoteBuiltin>]
let bi_divrem_raw (_a: Val) (_b: Val) (_remainder: bool) : Val = Val 0

[<QuoteBuiltin>]
let bi_pow_raw (_a: Val) (_b: Val) : Val = Val 0

[<QuoteBuiltin>]
let bi_float_bits (_v: Val) : int64 = 0L

[<QuoteBuiltin>]
let bi_string_raw (_v: Val) (_radix: int64) : Val = Val 0

[<QuoteBuiltin>]
let bi_from_string_raw (_text: Val) : Val = Val 0

/// Throws the runtime's RangeError (the heap allocators' answer to a request no block can
/// satisfy; the same builtin the checked allocation of LowCodeGen calls).
[<QuoteBuiltin>]
let js_throw_range_error () : int64 = 0L

/// 0 = extensible, 1 = not extensible, 2 = an array whose elements are sealed, 3 = an
/// array whose elements are frozen (builtin of js/Runtime/BuiltinRegistry.fs).
[<QuoteBuiltin>]
let obj_integrity_level (_obj: Val) : int64 = 0L

/// Throws the TypeError of a write the object's integrity forbids: reason 0 a new
/// property of a non-extensible object, 1 a removed element of a sealed array, 2 a
/// written element of a frozen array.
[<QuoteBuiltin>]
let js_throw_integrity_error (_reason: int64) : int64 = 0L

/// Read heap base (R14 register)
let heapBase () : int64 = 0L

/// `addr` (a JIT code address the builtin captured, e.g. another builtin's entry)
/// used as a VALUE: compiled to an address site (`CodeAddr`), relocated with the
/// code when a snapshot is loaded elsewhere. A captured int64 used directly would
/// be a plain immediate, stale after relocation. Not needed for a call target
/// (callIndirectN of a captured address is a site already).
let codeAddress (addr: int64) : int64 = addr

/// Read context base address (R14 - contextSize)
/// Context lives at negative offsets from heap base (R14)
let contextBase () : int64 = 0L

// ============================================================================
// Int64-address versions (for JS runtime where pointers are int64)
// ============================================================================

/// Load 8-bit value from int64 address
let load8i (addr: int64) : int64 = 0L

/// Load 16-bit value from int64 address
let load16i (addr: int64) : int64 = 0L

/// Load the 32-bit JS value at an int64 address (a tagged value slot)
let load32i (addr: int64) : Val = Val 0

/// Load the 32-bit integer at an int64 address (a length, a count, a header word: not a JS value)
let load32int (addr: int64) : int32 = 0

/// Load 64-bit value from int64 address
let load64i (addr: int64) : int64 = 0L

/// Store 8-bit value to int64 address, returns 0
let store8i (addr: int64) (value: int64) : int64 = 0L

/// Store 16-bit value to int64 address, returns 0
let store16i (addr: int64) (value: int64) : int64 = 0L

/// Store a 32-bit word to an int64 address (`int32 v` for a JS value), returns 0
let store32i (addr: int64) (value: int32) : int32 = 0

/// Store 64-bit value to int64 address, returns 0
let store64i (addr: int64) (value: int64) : int64 = 0L

/// Memory barrier (mfence) - ensures memory ordering for lock-free data structures
let memBarrier () : unit = ()

/// Count trailing zero bits in a 64-bit integer (64 when zero).
let ctz64 (value: int64) : int64 = 0L

// ============================================================================
// Struct/Array markers
// ============================================================================

/// Get pointer to struct field (resolved via reflection at compile time)
let fieldPtr<'T, 'F when 'T : struct> (structAddr: int64) (fieldGetter: 'T -> 'F) : int64 = 0L

/// Load struct field value (combines fieldPtr + load)
let fieldGet<'T, 'F when 'T : struct> (structAddr: int64) (fieldGetter: 'T -> 'F) : int64 = 0L

/// Sign-extend 32-bit value to 64-bit
let signExtend32 (value: int64) : int64 = 0L

/// Check if value is in range [lo, hi)
let inRange (value: int64) (lo: int64) (hi: int64) : int64 = 0L

// ============================================================================
// JsVal tagging helpers (compiled inline by QuoteLang)
// ============================================================================

/// Encode an integer as a Smi: (n << 3) | 1
let mkSmi (n: int32) : Val = Val ((n <<< 3) ||| 1)

/// Decode a Smi to integer: v >>> 3 (arithmetic shift)
let decodeSmi (v: Val) : int32 = int32 v >>> 3

/// Convert heap offset to absolute pointer: offset + heapBase
let toAbsolute (offset: Val) : int64 = 0L

/// Convert absolute pointer to heap offset: abs - heapBase
let toOffset (absPtr: int64) : Val = Val 0

/// The heap reference of the object at absolute address `absPtr` (absPtr - heapBase), held in a
/// 64-bit variable: the compiler states it a reference.
let heapRef (absPtr: int64) : int64 = 0L

// ============================================================================
// High-level Str module: JS string operations
// Layout: [tag:4=1][length:4][bytes...]
// All pointers are absolute (not heap offsets)
// ============================================================================

module Str =
    /// Open a JsVal string for access (converts heap offset → absolute pointer)
    let open_ (jsval: Val) : int64 = 0L
    /// Get byte length
    let length (s: int64) : int64 = 0L
    /// Get byte at index
    let get (s: int64) (i: int64) : int64 = 0L
    /// Set byte at index
    let set (s: int64) (i: int64) (ch: int64) : unit = ()
    /// Allocate a new string of given length (header pre-written, returns absolute ptr)
    let create (len: int64) : int64 = 0L
    /// Finalize: bump alloc pointer, return as JsVal (heap offset)
    let finish (s: int64) : Val = Val 0
    /// Copy len bytes: src[srcOff..] → dst[dstOff..]
    let copy (dst: int64) (dstOff: int64) (src: int64) (srcOff: int64) (len: int64) : unit = ()
    /// Create a string from a compile-time literal (compiler emits byte stores)
    let literal (s: string) : Val = Val 0
    /// Extract substring: create + copy + finish in one (returns JsVal offset)
    let sub (s: int64) (start: int64) (len: int64) : Val = Val 0
    /// Find first occurrence of search in s starting at fromIdx, return index or -1
    let find (s: int64) (search: int64) (fromIdx: int64) : int64 = 0L
    /// Create a 1-char string from a byte value (returns JsVal offset)
    let char (code: int64) : Val = Val 0

// ============================================================================
// High-level Arr module: JS small array operations
// Layout: [tag:4=4][length:4][elem0:4][elem1:4]...
// Elements are compressed 32-bit JsVals
// All pointers are absolute (not heap offsets)
// ============================================================================

module Arr =
    /// Open a JsVal array for access (converts heap offset → absolute pointer)
    let open_ (jsval: Val) : int64 = 0L
    /// Get element count
    let length (a: int64) : int64 = 0L
    /// Get element at index (returns Val)
    let get (a: int64) (i: int64) : Val = Val 0
    /// Set element at index (value is Val)
    let set (a: int64) (i: int64) (v: Val) : unit = ()
    /// Set element count (mutates header)
    let setLength (a: int64) (n: int64) : unit = ()
    /// Allocate a new array of given count (header pre-written, returns absolute ptr)
    let create (count: int64) : int64 = 0L
    /// Like `create`, for a payload of raw data (the backing store of an ArrayBuffer): the header
    /// carries the raw-payload magic, so the collector, its card scan and the verifier do not read
    /// the elements as references. Only Smis and zero may be stored in it.
    let createRaw (count: int64) : int64 = 0L
    /// Finalize: bump alloc pointer, return as JsVal (heap offset)
    let finish (a: int64) : Val = Val 0
    /// Copy len elements: src[srcIdx..] → dst[dstIdx..]
    let copy (dst: int64) (dstIdx: int64) (src: int64) (srcIdx: int64) (len: int64) : unit = ()

// ============================================================================
// High-level Num module: JS HeapNumber operations
// Layout: [tag:4=0][padding:4][float64:8] = 16 bytes
// ============================================================================

module Num =
    /// Allocate a HeapNumber with given float64 bits, return as JsVal (heap offset)
    let create (bits: int64) : Val = Val 0
    /// Read float64 bits from absolute pointer to HeapNumber
    let bits (absPtr: int64) : int64 = 0L

// ============================================================================
// High-level Utf8 module: code-point-level string access
// All pointers are absolute data base addresses (string header + 8)
// ============================================================================

module Utf8 =
    /// Decode one code point at byte position.
    /// Returns packed (codePoint << 3) | byteWidth
    /// byteWidth is 1-4, fits in 3 bits. Caller unpacks:
    ///   cp = result >>> 3;  width = result &&& 7
    let decode (dataBase: int64) (bytePos: int64) : int64 = 0L

    /// Encode code point to bytes at position.
    /// Returns number of bytes written (1-4).
    let encode (dataBase: int64) (bytePos: int64) (codePoint: int64) : int64 = 0L
