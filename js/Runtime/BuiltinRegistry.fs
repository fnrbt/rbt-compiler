/// BuiltinRegistry: Pre-compiled runtime functions with MethodInfo-based registration
/// Builtins are implemented in QuoteLang, compiled once, and called by MethodInfo
module Js.Runtime.BuiltinRegistry

open System
open System.Reflection
open System.Collections.Generic
open Microsoft.FSharp.Quotations
open Microsoft.FSharp.Quotations.Patterns
open Js.Asm.Jit
open Js.Asm.Backend
open Js.Asm.BackendInterface
open Js.QuoteLang.TypedPtr
open Js.QuoteLang.QuoteLang  // For allocPtr, allocPtrSet, load32i, load8i
open Js.Runtime.Promise
open Js.Runtime.Microtask

module HL = Js.IR.HighLang
module Low = Js.IR.LowIR
module ANF = Js.IR.ANF
module CpsConvert = Js.IR.CpsConvert
module Linearity = Js.IR.Linearity
module LowerToLowIR = Js.IR.LowerToLowIR
module QLang = Js.QuoteLang.Compile

// ============================================================================
// Registry State
// ============================================================================

/// Compiled builtin: name, address, parameter count
type CompiledBuiltin = {
    Name: string
    Address: int64
    ParamCount: int
    MethodInfo: MethodInfo option
}

/// Global registry state - now indexed by MethodInfo
/// Using Dictionary instead of Map because MethodInfo doesn't support comparison
let private builtinsByMethod = Dictionary<MethodInfo, CompiledBuiltin>()
let mutable private builtinsByName: Map<string, CompiledBuiltin> = Map.empty
let mutable private jit: JitCompiler option = None
let mutable private backend: IBackend option = None
let mutable private initialized = false

// ============================================================================
// MethodInfo Extraction
// ============================================================================

/// Extract MethodInfo from a quotation containing a method call
let getMethodInfo (expr: Expr) : MethodInfo =
    let rec extract e =
        match e with
        | Call(_, mi, _) -> mi
        | Lambda(_, body) -> extract body
        | Let(_, _, body) -> extract body
        | _ -> failwithf "Expected method call in quotation, got: %A" e
    extract expr

/// Extract MethodInfo from a typed quotation
let getMethodInfoTyped<'T> (expr: Expr<'T>) : MethodInfo =
    getMethodInfo expr.Raw

// ============================================================================
// Compilation Pipeline
// ============================================================================

/// Compile a QuoteLang body to machine code as a callable function
/// Uses internal calling convention (args on stack at [rbp+16], [rbp+24], ...)
let private compileBuiltin (jitCompiler: JitCompiler) (backend: IBackend) (name: string) (parameters: string list) (body: HL.Expr) : int64 =
    // Create function definition
    let funDef: HL.FunDef = {
        Name = name
        Params = parameters
        ResultCount = 1
        Body = body
    }

    // Wrap in module for pipeline - use dummy main since we only extract the function
    let hlModule: HL.Module = {
        Functions = [funDef]
        Main = HL.Return [HL.Const 0L]
    }

    // Compile through proper pipeline: HL → ANF → CPS → Linearity → LowIR
    let anfModule = ANF.anfModule hlModule
    let cpsModule = CpsConvert.convertModule anfModule
    let linearModule = Linearity.linearizeProgram cpsModule
    let lowModule = LowerToLowIR.lowerProgram linearModule

    // Find the function in the compiled module
    let lowFun = lowModule.Functions |> List.find (fun f -> f.Name = name)
    // Use current builtins registry so one builtin can call another
    let registry = Js.IR.Types.BuiltinRegistry.fromMap (builtinsByName |> Map.map (fun _ b -> b.Address))
    let code = Js.IR.LowCodeGen.compileFunctionToBytes backend registry lowFun

    // Write to executable memory and return address
    int64 (jitCompiler.WriteCode(code))

/// Extract parameters and body from a quotation
let private extractParams (expr: Expr) : string list * Expr =
    let rec go acc e =
        match e with
        | Lambda(v, body) -> go (v.Name :: acc) body
        | _ -> (List.rev acc, e)
    go [] expr

// ============================================================================
// Public API - MethodInfo-based Registration
// ============================================================================

/// Register a builtin by its marker function quotation and implementation quotation
/// The marker is the function signature, the impl is the actual code
let registerBuiltin (marker: Expr) (impl: Expr) =
    match jit, backend with
    | Some jitCompiler, Some be ->
        let mi = getMethodInfo marker
        let name = mi.Name
        let (parameters, body) = extractParams impl
        let hlBody = QLang.compileTypedQuotation body
        let addr = compileBuiltin jitCompiler be name parameters hlBody
        let builtin = { Name = name; Address = addr; ParamCount = parameters.Length; MethodInfo = Some mi }
        builtinsByMethod.[mi] <- builtin
        builtinsByName <- Map.add name builtin builtinsByName
        // Register with QuoteLang compiler for builtin call recognition
        QLang.registerBuiltinMethod mi
        printfn "  compiled %s(%d params) @ 0x%X" name parameters.Length addr
    | _ ->
        failwith "BuiltinRegistry not initialized - call initialize first"

/// Register a builtin with typed marker
let registerBuiltinTyped<'T> (marker: Expr<'T>) (impl: Expr) =
    registerBuiltin marker.Raw impl

/// Check if a MethodInfo is a registered builtin
let isBuiltinMethod (mi: MethodInfo) : bool =
    builtinsByMethod.ContainsKey(mi)

/// Get builtin by MethodInfo
let tryGetByMethod (mi: MethodInfo) : CompiledBuiltin option =
    match builtinsByMethod.TryGetValue(mi) with
    | true, b -> Some b
    | false, _ -> None

/// Get address of a builtin by MethodInfo
let getAddressByMethod (mi: MethodInfo) : int64 =
    match builtinsByMethod.TryGetValue(mi) with
    | true, b -> b.Address
    | false, _ -> failwithf "Unknown builtin method: %s.%s" mi.DeclaringType.Name mi.Name

// ============================================================================
// Legacy API - Name-based (for backward compatibility)
// ============================================================================

/// Define a builtin by name (legacy API)
let private define (name: string) (quotation: Expr<_>) =
    match jit, backend with
    | Some jitCompiler, Some be ->
        let (parameters, body) = extractParams quotation.Raw
        let hlBody = QLang.compileTypedQuotation body
        let addr = compileBuiltin jitCompiler be name parameters hlBody
        let builtin = { Name = name; Address = addr; ParamCount = parameters.Length; MethodInfo = None }
        builtinsByName <- Map.add name builtin builtinsByName
        printfn "  compiled %s(%d params) @ 0x%X" name parameters.Length addr
    | _ ->
        failwith "BuiltinRegistry not initialized"

/// Initialize the builtin registry
/// Must be called before any builtin lookup
let initialize (jitCompiler: JitCompiler) =
    if initialized then ()
    else
        jit <- Some jitCompiler
        backend <- Some (X64Backend() :> IBackend)

        printfn "Compiling builtins..."

        // =========================================================================
        // Promise builtins
        // =========================================================================

        define "__promise_create" <@ fun (unitVar0: int64) ->
            let baseAddr = allocPtr()
            allocPtrSet (baseAddr + PromiseSize) |> ignore
            let p: Ptr<PromiseHeader> = ptr baseAddr
            (p .*-> fun h -> h.State) *<- StatePending
            (p .*-> fun h -> h.Value) *<- 0
            (p .*-> fun h -> h.Continuation) *<- 0L
            baseAddr  // 3-bit tagging: heap pointers have tag 000 (no bits set)
        @>

        define "__promise_get_state" <@ fun (promise: int64) ->
            let p: Ptr<PromiseHeader> = ptr promise  // 3-bit tagging: heap pointer is raw address
            int64 ((p .*-> fun h -> h.State) |> deref)
        @>

        define "__promise_get_value" <@ fun (promise: int64) ->
            let p: Ptr<PromiseHeader> = ptr promise  // 3-bit tagging: heap pointer is raw address
            let compressed = int64 ((p .*-> fun h -> h.Value) |> deref)
            let signbit = (compressed >>> 31) &&& 1L
            compressed ||| (signbit * 0xFFFFFFFF00000000L)
        @>

        define "__promise_set_continuation" <@ fun (promise: int64) (cont: int64) ->
            let p: Ptr<PromiseHeader> = ptr promise  // 3-bit tagging: heap pointer is raw address
            (p .*-> fun h -> h.Continuation) *<- cont
            0L
        @>

        define "__promise_get_continuation" <@ fun (promise: int64) ->
            let p: Ptr<PromiseHeader> = ptr promise  // 3-bit tagging: heap pointer is raw address
            (p .*-> fun h -> h.Continuation) |> deref
        @>

        // =========================================================================
        // Strict equality builtin (reference equality only for now)
        // =========================================================================

        // Strict equality (===):
        // Currently just reference equality - string content comparison
        // is handled by the __str_eq intrinsic which uses typed pointers
        // TODO: Call __str_eq for heap string comparison once builtin-to-intrinsic
        // calls are supported
        define "__strict_eq" <@ fun (a: int64) (b: int64) ->
            if a = b then 1L else 0L
        @>

        // =========================================================================
        // Array builtins
        // =========================================================================

        // Allocate small array with given length
        // len is Smi-encoded (3-bit tag), convert to raw for storage
        define "__small_arr_alloc" <@ fun (len: int64) ->
            let rawLen = len >>> 3  // Smi to raw integer (3-bit tag)
            let addr = allocPtr()
            let rawSize = Sizes.ArrayHeader + rawLen * Sizes.ArrayElem
            let alignedSize = (rawSize + 7L) &&& ~~~7L
            allocPtrSet (addr + alignedSize) |> ignore
            let hdr = JsArray.header addr
            (hdr .*-> fun h -> h.Tag) *<- 4  // HeapTag.Array = 4
            JsArray.setLength hdr (int32 rawLen)
            addr
        @>

        // Get array shape: 0 = small (inline), 1 = large (trie)
        // HeapTag.Array = 4 for small, 5 for large
        define "__arr_shape" <@ fun (arr: int64) ->
            let tag = int64 (JsArray.tag (JsArray.header arr))
            tag - 4L  // Convert 4 -> 0 (small), 5 -> 1 (large)
        @>

        // Get array length
        define "__arr_len" <@ fun (arr: int64) ->
            int64 (JsArray.length (JsArray.header arr))
        @>

        // Allocate array (same as small for now)
        define "__arr_alloc" <@ fun (len: int64) ->
            let rawLen = len >>> 3
            let addr = allocPtr()
            let rawSize = Sizes.ArrayHeader + rawLen * Sizes.ArrayElem
            let alignedSize = (rawSize + 7L) &&& ~~~7L
            allocPtrSet (addr + alignedSize) |> ignore
            let hdr = JsArray.header addr
            (hdr .*-> fun h -> h.Tag) *<- 4  // HeapTag.Array = 4
            JsArray.setLength hdr (int32 rawLen)
            addr
        @>

        // Get element from array
        // idx is Smi-encoded (3-bit tag)
        define "__arr_get" <@ fun (arr: int64) (idx: int64) ->
            let rawIdx = idx >>> 3
            let hdr = JsArray.header arr
            let compressed = int64 ((JsArray.elemsN hdr (rawIdx + 1L) .@. rawIdx) |> deref).Value
            let signbit = (compressed >>> 31) &&& 1L
            compressed ||| (signbit * 0xFFFFFFFF00000000L)
        @>

        // Set element in array
        // idx is Smi-encoded (3-bit tag)
        define "__arr_set" <@ fun (arr: int64) (idx: int64) (value: int64) ->
            let rawIdx = idx >>> 3
            let hdr = JsArray.header arr
            let elemPtr = JsArray.elemsN hdr (rawIdx + 1L) .@. rawIdx
            (elemPtr .*-> fun e -> e.Value) *<- int32 value
            value
        @>

        // Set array length
        define "__small_arr_set_len" <@ fun (arr: int64) (len: int64) ->
            JsArray.setLength (JsArray.header arr) (int32 len)
            len
        @>

        // Push element to array
        define "__arr_push" <@ fun (arr: int64) (value: int64) ->
            let hdr = JsArray.header arr
            let oldLen = int64 (JsArray.length hdr)
            // Set element at oldLen position
            let elemPtr = JsArray.elemsN hdr (oldLen + 1L) .@. oldLen
            (elemPtr .*-> fun e -> e.Value) *<- int32 value
            // Increment length
            JsArray.setLength hdr (int32 (oldLen + 1L))
            value
        @>

        // Pop element from array
        define "__arr_pop" <@ fun (arr: int64) ->
            let hdr = JsArray.header arr
            let oldLen = int64 (JsArray.length hdr)
            if oldLen > 0L then
                let newLen = oldLen - 1L
                // Get element at newLen position
                let compressed = int64 ((JsArray.elemsN hdr oldLen .@. newLen) |> deref).Value
                let signbit = (compressed >>> 31) &&& 1L
                let value = compressed ||| (signbit * 0xFFFFFFFF00000000L)
                // Decrement length
                JsArray.setLength hdr (int32 newLen)
                value
            else
                3L  // undefined (tag 011 = 3)
        @>

        // Get array length as Smi-encoded value
        define "__arr_len_smi" <@ fun (arr: int64) ->
            let len = int64 (JsArray.length (JsArray.header arr))
            (len <<< 3) ||| 1L  // Return as Smi
        @>

        // =========================================================================
        // Array method builtins (for Level 14 tests)
        // =========================================================================

        // push: append element, return new length as Smi
        define "__method_arr_push" <@ fun (arr: int64) (value: int64) ->
            let hdr = JsArray.header arr
            let oldLen = int64 (JsArray.length hdr)
            let elemPtr = JsArray.elemsN hdr (oldLen + 1L) .@. oldLen
            (elemPtr .*-> fun e -> e.Value) *<- int32 value
            let newLen = oldLen + 1L
            JsArray.setLength hdr (int32 newLen)
            (newLen <<< 3) ||| 1L  // Return new length as Smi
        @>

        // pop: remove last element, return it
        define "__method_arr_pop" <@ fun (arr: int64) ->
            let hdr = JsArray.header arr
            let oldLen = int64 (JsArray.length hdr)
            if oldLen > 0L then
                let newLen = oldLen - 1L
                let compressed = int64 ((JsArray.elemsN hdr oldLen .@. newLen) |> deref).Value
                let signbit = (compressed >>> 31) &&& 1L
                let value = compressed ||| (signbit * 0xFFFFFFFF00000000L)
                JsArray.setLength hdr (int32 newLen)
                value
            else
                3L  // undefined
        @>

        // shift: remove first element, shift remaining left, return removed
        define "__method_arr_shift" <@ fun (arr: int64) ->
            let hdr = JsArray.header arr
            let oldLen = int64 (JsArray.length hdr)
            if oldLen > 0L then
                // Get first element
                let compressed = int64 ((JsArray.elemsN hdr 1L .@. 0L) |> deref).Value
                let signbit = (compressed >>> 31) &&& 1L
                let first = compressed ||| (signbit * 0xFFFFFFFF00000000L)
                // Shift elements left
                let mutable i = 0L
                while i < oldLen - 1L do
                    let srcCompressed = int64 ((JsArray.elemsN hdr (i + 2L) .@. (i + 1L)) |> deref).Value
                    let dstPtr = JsArray.elemsN hdr (i + 1L) .@. i
                    (dstPtr .*-> fun e -> e.Value) *<- int32 srcCompressed
                    i <- i + 1L
                JsArray.setLength hdr (int32 (oldLen - 1L))
                first
            else
                3L  // undefined
        @>

        // unshift: insert at position 0, return new length as Smi
        define "__method_arr_unshift" <@ fun (arr: int64) (value: int64) ->
            let hdr = JsArray.header arr
            let oldLen = int64 (JsArray.length hdr)
            // Shift elements right
            let mutable i = oldLen
            while i > 0L do
                let srcCompressed = int64 ((JsArray.elemsN hdr i .@. (i - 1L)) |> deref).Value
                let dstPtr = JsArray.elemsN hdr (i + 1L) .@. i
                (dstPtr .*-> fun e -> e.Value) *<- int32 srcCompressed
                i <- i - 1L
            // Set first element
            let firstPtr = JsArray.elemsN hdr 1L .@. 0L
            (firstPtr .*-> fun e -> e.Value) *<- int32 value
            let newLen = oldLen + 1L
            JsArray.setLength hdr (int32 newLen)
            (newLen <<< 3) ||| 1L  // Return new length as Smi
        @>

        // indexOf: find element, return Smi index or Smi(-1)
        define "__method_arr_indexOf" <@ fun (arr: int64) (elem: int64) ->
            let hdr = JsArray.header arr
            let len = int64 (JsArray.length hdr)
            let mutable found = -1L
            let mutable i = 0L
            while i < len do
                let compressed = int64 ((JsArray.elemsN hdr (i + 1L) .@. i) |> deref).Value
                let signbit = (compressed >>> 31) &&& 1L
                let value = compressed ||| (signbit * 0xFFFFFFFF00000000L)
                if value = elem then
                    if found = -1L then
                        found <- i
                i <- i + 1L
            (found <<< 3) ||| 1L  // Return as Smi
        @>

        // includes: check if element exists, return true(5)/false(4)
        define "__method_arr_includes" <@ fun (arr: int64) (elem: int64) ->
            let hdr = JsArray.header arr
            let len = int64 (JsArray.length hdr)
            let mutable found = 0L
            let mutable i = 0L
            while i < len do
                let compressed = int64 ((JsArray.elemsN hdr (i + 1L) .@. i) |> deref).Value
                let signbit = (compressed >>> 31) &&& 1L
                let value = compressed ||| (signbit * 0xFFFFFFFF00000000L)
                if value = elem then
                    found <- 1L
                i <- i + 1L
            if found = 1L then 5L else 4L  // true=5, false=4
        @>

        // reverse: in-place reverse, return arr
        define "__method_arr_reverse" <@ fun (arr: int64) ->
            let hdr = JsArray.header arr
            let len = int64 (JsArray.length hdr)
            let mutable lo = 0L
            let mutable hi = len - 1L
            while lo < hi do
                // Get elements at lo and hi
                let loCompressed = int64 ((JsArray.elemsN hdr (lo + 1L) .@. lo) |> deref).Value
                let hiCompressed = int64 ((JsArray.elemsN hdr (hi + 1L) .@. hi) |> deref).Value
                // Swap
                let loPtr = JsArray.elemsN hdr (lo + 1L) .@. lo
                let hiPtr = JsArray.elemsN hdr (hi + 1L) .@. hi
                (loPtr .*-> fun e -> e.Value) *<- int32 hiCompressed
                (hiPtr .*-> fun e -> e.Value) *<- int32 loCompressed
                lo <- lo + 1L
                hi <- hi - 1L
            arr
        @>

        // slice: create new array from range [start, end)
        // start and end are Smi-encoded
        define "__method_arr_slice" <@ fun (arr: int64) (startSmi: int64) (endSmi: int64) ->
            let hdr = JsArray.header arr
            let startIdx = startSmi >>> 3
            let endIdx = endSmi >>> 3
            let newLen = endIdx - startIdx
            // Allocate new array
            let newAddr = allocPtr()
            let rawSize = Sizes.ArrayHeader + newLen * Sizes.ArrayElem
            let alignedSize = (rawSize + 7L) &&& ~~~7L
            allocPtrSet (newAddr + alignedSize) |> ignore
            let newHdr = JsArray.header newAddr
            (newHdr .*-> fun h -> h.Tag) *<- 4  // HeapTag.Array = 4
            JsArray.setLength newHdr (int32 newLen)
            // Copy elements
            let mutable i = 0L
            while i < newLen do
                let srcCompressed = int64 ((JsArray.elemsN hdr (startIdx + i + 1L) .@. (startIdx + i)) |> deref).Value
                let dstPtr = JsArray.elemsN newHdr (i + 1L) .@. i
                (dstPtr .*-> fun e -> e.Value) *<- int32 srcCompressed
                i <- i + 1L
            newAddr
        @>

        // =========================================================================
        // Array.isArray builtin
        // =========================================================================

        // Check if a value is a JsArray (heap pointer with tag byte = 4)
        // Returns tagged true (5) or false (4)
        define "__arr_is_array" <@ fun (value: int64) ->
            let tag = value &&& 7L
            if tag = 0L then
                if value <> 0L then
                    // Heap pointer - read tag byte at offset 0
                    let heapTag = load8i value
                    if heapTag = 4L then 5L  // true (HeapObjTag.Array = 4)
                    else 4L  // false
                else 4L  // null is not array
            else 4L  // not heap pointer, so not array
        @>

        // =========================================================================
        // Array.join builtin
        // =========================================================================

        // Join array elements as a string with separator
        // arr: JsArray pointer, sep: JS value (undefined = ",", string = custom)
        define "__method_arr_join" <@ fun (arr: int64) (sep: int64) ->
            let hdr = JsArray.header arr
            let len = int64 (JsArray.length hdr)

            // Allocate output string buffer (generous estimate)
            let strAddr = allocPtr()
            let dataStart = strAddr + 8L

            // Determine separator
            let sepTag = sep &&& 7L
            let mutable sepLen = 1L
            let mutable sepIsDefault = 1L
            if sepTag = 0L then
                // Heap string - read its length
                sepLen <- int64 (JsString.length (JsString.header sep))
                sepIsDefault <- 0L

            let mutable writePos = 0L
            let mutable i = 0L
            while i < len do
                // Write separator between elements
                if i > 0L then
                    if sepIsDefault = 1L then
                        // Default comma separator
                        store8i (dataStart + writePos) 44L |> ignore
                        writePos <- writePos + 1L
                    else
                        // Custom separator - copy bytes
                        let mutable j = 0L
                        while j < sepLen do
                            let ch = load8i (sep + 8L + j)
                            store8i (dataStart + writePos) ch |> ignore
                            writePos <- writePos + 1L
                            j <- j + 1L

                // Get element
                let compressed = int64 ((JsArray.elemsN hdr (i + 1L) .@. i) |> deref).Value
                let signbit = (compressed >>> 31) &&& 1L
                let value = compressed ||| (signbit * 0xFFFFFFFF00000000L)
                let elemTag = value &&& 7L

                if elemTag = 1L then
                    // Smi - convert to decimal string
                    let raw = value >>> 3
                    if raw = 0L then
                        store8i (dataStart + writePos) 48L |> ignore
                        writePos <- writePos + 1L
                    else
                        let mutable n = raw
                        if n < 0L then
                            store8i (dataStart + writePos) 45L |> ignore
                            writePos <- writePos + 1L
                            n <- 0L - n
                        // Count digits
                        let mutable digitCount = 0L
                        let mutable temp = n
                        while temp > 0L do
                            digitCount <- digitCount + 1L
                            temp <- temp / 10L
                        // Write digits from end
                        let mutable pos = writePos + digitCount - 1L
                        temp <- n
                        while temp > 0L do
                            let d = temp - (temp / 10L) * 10L
                            store8i (dataStart + pos) (d + 48L) |> ignore
                            pos <- pos - 1L
                            temp <- temp / 10L
                        writePos <- writePos + digitCount
                // else: undefined/null - skip (empty string contribution)

                i <- i + 1L

            // Write string header: tag=1 at offset 0-3, length at offset 4-7
            store32i strAddr 1L |> ignore
            store32i (strAddr + 4L) writePos |> ignore

            // Update alloc pointer (8-byte aligned)
            let totalSize = 8L + writePos
            let alignedSize = (totalSize + 7L) &&& ~~~7L
            allocPtrSet (strAddr + alignedSize) |> ignore
            strAddr
        @>

        printfn "Compiled %d builtins" builtinsByName.Count
        initialized <- true

/// Get address of a builtin by name (legacy API)
let getAddress (name: string) : int64 =
    if not initialized then
        failwith "BuiltinRegistry not initialized - call initialize first"
    match Map.tryFind name builtinsByName with
    | Some b -> b.Address
    | None -> failwithf "Unknown builtin: %s" name

/// Try to get a builtin by name (legacy API)
let tryGet (name: string) : CompiledBuiltin option =
    Map.tryFind name builtinsByName

/// Check if a name is a builtin (legacy API)
let isBuiltin (name: string) : bool =
    Map.containsKey name builtinsByName

/// Get all builtin names
let getAllNames () : string list =
    builtinsByName |> Map.toList |> List.map fst

/// Get JIT compiler (for spec builtins registration)
let getJit () : JitCompiler option = jit

/// Get backend (for spec builtins registration)
let getBackend () : IBackend option = backend
