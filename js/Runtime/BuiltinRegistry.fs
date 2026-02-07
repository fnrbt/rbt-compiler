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
    // Run compilation on a thread with a large stack to avoid stack overflow
    // on deeply nested IR (e.g. complex string builtins)
    let mutable result = 0L
    let thread = System.Threading.Thread(
        (fun () ->
            let funDef: HL.FunDef = {
                Name = name
                Params = parameters
                ResultCount = 1
                Body = body
            }
            let hlModule: HL.Module = {
                Functions = [funDef]
                Main = HL.Return [HL.Const 0L]
            }
            let anfModule = ANF.anfModule hlModule
            let cpsModule = CpsConvert.convertModule anfModule
            let linearModule = Linearity.linearizeProgram cpsModule
            let lowModule = LowerToLowIR.lowerProgram linearModule
            let lowFun = lowModule.Functions |> List.find (fun f -> f.Name = name)
            let registry = Js.IR.Types.BuiltinRegistry.fromMap (builtinsByName |> Map.map (fun _ b -> b.Address))
            let code = Js.IR.LowCodeGen.compileFunctionToBytes backend registry lowFun
            result <- int64 (jitCompiler.WriteCode(code))
        ), 64 * 1024 * 1024)  // 64 MB stack
    thread.Start()
    thread.Join()
    result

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
            baseAddr - heapBase()  // return offset from heap base
        @>

        define "__promise_get_state" <@ fun (promise: int64) ->
            let absP = promise + heapBase()
            let p: Ptr<PromiseHeader> = ptr absP
            int64 ((p .*-> fun h -> h.State) |> deref)
        @>

        define "__promise_get_value" <@ fun (promise: int64) ->
            let absP = promise + heapBase()
            let p: Ptr<PromiseHeader> = ptr absP
            let value = int64 ((p .*-> fun h -> h.Value) |> deref)
            value
        @>

        define "__promise_set_continuation" <@ fun (promise: int64) (cont: int64) ->
            let absP = promise + heapBase()
            let p: Ptr<PromiseHeader> = ptr absP
            (p .*-> fun h -> h.Continuation) *<- cont
            0L
        @>

        define "__promise_get_continuation" <@ fun (promise: int64) ->
            let absP = promise + heapBase()
            let p: Ptr<PromiseHeader> = ptr absP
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
            addr - heapBase()  // return offset from heap base
        @>

        // Get array shape: 0 = small (inline), 1 = large (trie)
        // HeapTag.Array = 4 for small, 5 for large
        define "__arr_shape" <@ fun (arr: int64) ->
            let absArr = arr + heapBase()
            let tag = int64 (JsArray.tag (JsArray.header absArr))
            tag - 4L  // Convert 4 -> 0 (small), 5 -> 1 (large)
        @>

        // Get array length
        define "__arr_len" <@ fun (arr: int64) ->
            let absArr = arr + heapBase()
            int64 (JsArray.length (JsArray.header absArr))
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
            addr - heapBase()  // return offset from heap base
        @>

        // Get element from array
        // idx is Smi-encoded (3-bit tag)
        define "__arr_get" <@ fun (arr: int64) (idx: int64) ->
            let rawIdx = idx >>> 3
            let absArr = arr + heapBase()
            let hdr = JsArray.header absArr
            let value = int64 ((JsArray.elemsN hdr (rawIdx + 1L) .@. rawIdx) |> deref).Value
            value
        @>

        // Set element in array
        // idx is Smi-encoded (3-bit tag)
        define "__arr_set" <@ fun (arr: int64) (idx: int64) (value: int64) ->
            let rawIdx = idx >>> 3
            let absArr = arr + heapBase()
            let hdr = JsArray.header absArr
            let elemPtr = JsArray.elemsN hdr (rawIdx + 1L) .@. rawIdx
            (elemPtr .*-> fun e -> e.Value) *<- int32 value
            value
        @>

        // Set array length
        define "__small_arr_set_len" <@ fun (arr: int64) (len: int64) ->
            let absArr = arr + heapBase()
            JsArray.setLength (JsArray.header absArr) (int32 len)
            len
        @>

        // Push element to array
        define "__arr_push" <@ fun (arr: int64) (value: int64) ->
            let absArr = arr + heapBase()
            let hdr = JsArray.header absArr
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
            let absArr = arr + heapBase()
            let hdr = JsArray.header absArr
            let oldLen = int64 (JsArray.length hdr)
            if oldLen > 0L then
                let newLen = oldLen - 1L
                // Get element at newLen position
                let value = int64 ((JsArray.elemsN hdr oldLen .@. newLen) |> deref).Value
                // Decrement length
                JsArray.setLength hdr (int32 newLen)
                value
            else
                3L  // undefined (tag 011 = 3)
        @>

        // Get array length as Smi-encoded value
        define "__arr_len_smi" <@ fun (arr: int64) ->
            let absArr = arr + heapBase()
            let len = int64 (JsArray.length (JsArray.header absArr))
            (len <<< 3) ||| 1L  // Return as Smi
        @>

        // =========================================================================
        // Array method builtins (for Level 14 tests)
        // =========================================================================

        // push: append element, return new length as Smi
        define "__method_arr_push" <@ fun (arr: int64) (value: int64) ->
            let absArr = arr + heapBase()
            let hdr = JsArray.header absArr
            let oldLen = int64 (JsArray.length hdr)
            let elemPtr = JsArray.elemsN hdr (oldLen + 1L) .@. oldLen
            (elemPtr .*-> fun e -> e.Value) *<- int32 value
            let newLen = oldLen + 1L
            JsArray.setLength hdr (int32 newLen)
            (newLen <<< 3) ||| 1L  // Return new length as Smi
        @>

        // pop: remove last element, return it
        define "__method_arr_pop" <@ fun (arr: int64) ->
            let absArr = arr + heapBase()
            let hdr = JsArray.header absArr
            let oldLen = int64 (JsArray.length hdr)
            if oldLen > 0L then
                let newLen = oldLen - 1L
                let value = int64 ((JsArray.elemsN hdr oldLen .@. newLen) |> deref).Value
                JsArray.setLength hdr (int32 newLen)
                value
            else
                3L  // undefined
        @>

        // shift: remove first element, shift remaining left, return removed
        define "__method_arr_shift" <@ fun (arr: int64) ->
            let absArr = arr + heapBase()
            let hdr = JsArray.header absArr
            let oldLen = int64 (JsArray.length hdr)
            if oldLen > 0L then
                // Get first element
                let first = int64 ((JsArray.elemsN hdr 1L .@. 0L) |> deref).Value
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
            let absArr = arr + heapBase()
            let hdr = JsArray.header absArr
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
            let absArr = arr + heapBase()
            let hdr = JsArray.header absArr
            let len = int64 (JsArray.length hdr)
            let mutable found = -1L
            let mutable i = 0L
            while i < len do
                let value = int64 ((JsArray.elemsN hdr (i + 1L) .@. i) |> deref).Value
                if value = elem then
                    if found = -1L then
                        found <- i
                i <- i + 1L
            (found <<< 3) ||| 1L  // Return as Smi
        @>

        // includes: check if element exists, return true(5)/false(4)
        define "__method_arr_includes" <@ fun (arr: int64) (elem: int64) ->
            let absArr = arr + heapBase()
            let hdr = JsArray.header absArr
            let len = int64 (JsArray.length hdr)
            let mutable found = 0L
            let mutable i = 0L
            while i < len do
                let value = int64 ((JsArray.elemsN hdr (i + 1L) .@. i) |> deref).Value
                if value = elem then
                    found <- 1L
                i <- i + 1L
            if found = 1L then 5L else 4L  // true=5, false=4
        @>

        // reverse: in-place reverse, return arr
        define "__method_arr_reverse" <@ fun (arr: int64) ->
            let absArr = arr + heapBase()
            let hdr = JsArray.header absArr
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
            let absArr = arr + heapBase()
            let hdr = JsArray.header absArr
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
            newAddr - heapBase()  // return offset from heap base
        @>

        // Array.concat: concatenate two arrays
        define "__method_arr_concat" <@ fun (arr: int64) (other: int64) ->
            let absArr = arr + heapBase()
            let absOther = other + heapBase()
            let hdr1 = JsArray.header absArr
            let hdr2 = JsArray.header absOther
            let len1 = int64 (JsArray.length hdr1)
            let len2 = int64 (JsArray.length hdr2)
            let newLen = len1 + len2
            // Allocate new array
            let newAddr = allocPtr()
            let rawSize = Sizes.ArrayHeader + newLen * Sizes.ArrayElem
            let alignedSize = (rawSize + 7L) &&& ~~~7L
            allocPtrSet (newAddr + alignedSize) |> ignore
            let newHdr = JsArray.header newAddr
            (newHdr .*-> fun h -> h.Tag) *<- 4  // HeapTag.Array = 4
            JsArray.setLength newHdr (int32 newLen)
            // Copy elements from first array
            let mutable i = 0L
            while i < len1 do
                let srcCompressed = int64 ((JsArray.elemsN hdr1 (i + 1L) .@. i) |> deref).Value
                let dstPtr = JsArray.elemsN newHdr (i + 1L) .@. i
                (dstPtr .*-> fun e -> e.Value) *<- int32 srcCompressed
                i <- i + 1L
            // Copy elements from second array
            let mutable j = 0L
            while j < len2 do
                let srcCompressed = int64 ((JsArray.elemsN hdr2 (j + 1L) .@. j) |> deref).Value
                let dstPtr = JsArray.elemsN newHdr (len1 + j + 1L) .@. (len1 + j)
                (dstPtr .*-> fun e -> e.Value) *<- int32 srcCompressed
                j <- j + 1L
            newAddr - heapBase()
        @>

        // Array.fill: fill array elements with a value (mutates, returns array)
        define "__method_arr_fill" <@ fun (arr: int64) (value: int64) ->
            let absArr = arr + heapBase()
            let hdr = JsArray.header absArr
            let len = int64 (JsArray.length hdr)
            let mutable i = 0L
            while i < len do
                let dstPtr = JsArray.elemsN hdr (i + 1L) .@. i
                (dstPtr .*-> fun e -> e.Value) *<- int32 value
                i <- i + 1L
            arr  // return original array
        @>

        // Array.splice: remove deleteCount elements at start, return removed as new array
        // splice(start, deleteCount)
        define "__method_arr_splice" <@ fun (arr: int64) (startSmi: int64) (deleteCountSmi: int64) ->
            let absArr = arr + heapBase()
            let hdr = JsArray.header absArr
            let len = int64 (JsArray.length hdr)
            let start = startSmi >>> 3
            let deleteCount = deleteCountSmi >>> 3
            // Clamp
            let mutable s = start
            if s < 0L then s <- len + s
            if s < 0L then s <- 0L
            if s > len then s <- len
            let mutable dc = deleteCount
            if dc < 0L then dc <- 0L
            if dc > len - s then dc <- len - s
            // Allocate result array for removed elements
            let newAddr = allocPtr()
            let rawSize = Sizes.ArrayHeader + dc * Sizes.ArrayElem
            let alignedSize = (rawSize + 7L) &&& ~~~7L
            allocPtrSet (newAddr + alignedSize) |> ignore
            let newHdr = JsArray.header newAddr
            (newHdr .*-> fun h -> h.Tag) *<- 4
            JsArray.setLength newHdr (int32 dc)
            // Copy removed elements to result
            let mutable i = 0L
            while i < dc do
                let srcVal = int64 ((JsArray.elemsN hdr (s + i + 1L) .@. (s + i)) |> deref).Value
                let dstPtr = JsArray.elemsN newHdr (i + 1L) .@. i
                (dstPtr .*-> fun e -> e.Value) *<- int32 srcVal
                i <- i + 1L
            // Shift remaining elements left to fill the gap
            let mutable j = s
            while j < len - dc do
                let srcVal = int64 ((JsArray.elemsN hdr (j + dc + 1L) .@. (j + dc)) |> deref).Value
                let dstPtr = JsArray.elemsN hdr (j + 1L) .@. j
                (dstPtr .*-> fun e -> e.Value) *<- int32 srcVal
                j <- j + 1L
            JsArray.setLength hdr (int32 (len - dc))
            newAddr - heapBase()
        @>

        // Array.sort: in-place bubble sort using numeric comparison
        // If comparator is undefined (3), sorts by default numeric order
        // Returns original array
        define "__method_arr_sort_numeric" <@ fun (arr: int64) ->
            let absArr = arr + heapBase()
            let hdr = JsArray.header absArr
            let len = int64 (JsArray.length hdr)
            let mutable swapped = 1L
            while swapped = 1L do
                swapped <- 0L
                let mutable i = 0L
                while i < len - 1L do
                    let aVal = int64 ((JsArray.elemsN hdr (i + 1L) .@. i) |> deref).Value
                    let bVal = int64 ((JsArray.elemsN hdr (i + 2L) .@. (i + 1L)) |> deref).Value
                    // Compare as Smis: since tag is 1 bit, comparing tagged values works
                    // (a << 3 | 1) > (b << 3 | 1) iff a > b
                    if aVal > bVal then
                        let aPtr = JsArray.elemsN hdr (i + 1L) .@. i
                        let bPtr = JsArray.elemsN hdr (i + 2L) .@. (i + 1L)
                        (aPtr .*-> fun e -> e.Value) *<- int32 bVal
                        (bPtr .*-> fun e -> e.Value) *<- int32 aVal
                        swapped <- 1L
                    i <- i + 1L
            arr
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
                    // Heap pointer (offset) - add heapBase to get absolute address
                    let absVal = value + heapBase()
                    let heapTag = load8i absVal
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
            let absArr = arr + heapBase()
            let hdr = JsArray.header absArr
            let len = int64 (JsArray.length hdr)

            // Allocate output string buffer (generous estimate)
            let strAddr = allocPtr()
            let dataStart = strAddr + 8L

            // Determine separator
            let sepTag = sep &&& 7L
            let mutable sepLen = 1L
            let mutable sepIsDefault = 1L
            let absSep = sep + heapBase()
            if sepTag = 0L then
                // Heap string - read its length using absolute address
                sepLen <- int64 (JsString.length (JsString.header absSep))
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
                        // Custom separator - copy bytes using absolute address
                        let mutable j = 0L
                        while j < sepLen do
                            let ch = load8i (absSep + 8L + j)
                            store8i (dataStart + writePos) ch |> ignore
                            writePos <- writePos + 1L
                            j <- j + 1L

                // Get element - 32-bit value is already an offset, no sign extension needed
                let value = int64 ((JsArray.elemsN hdr (i + 1L) .@. i) |> deref).Value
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
            strAddr - heapBase()  // return offset from heap base
        @>

        // =========================================================================
        // String method builtins (for Level 16 tests)
        // String layout: [tag:4=1][length:4][utf8-bytes...]
        // =========================================================================

        // Helper: allocate a string from a byte range in another string
        // Returns heap pointer (tag=000)
        define "__method_str_charAt" <@ fun (str: int64) (idx: int64) ->
            let absStr = str + heapBase()
            let len = load32i (absStr + 4L)
            let i = idx >>> 3  // decode Smi
            if i >= 0L && i < len then
                let ch = load8i (absStr + 8L + i)
                let newStr = allocPtr()
                store32i newStr 1L |> ignore          // tag = String
                store32i (newStr + 4L) 1L |> ignore   // length = 1
                store8i (newStr + 8L) ch |> ignore     // the byte
                allocPtrSet (newStr + 16L) |> ignore   // bump alloc (aligned to 8)
                newStr - heapBase()  // return offset
            else
                // return empty string
                let newStr = allocPtr()
                store32i newStr 1L |> ignore
                store32i (newStr + 4L) 0L |> ignore
                allocPtrSet (newStr + 8L) |> ignore
                newStr - heapBase()  // return offset
        @>

        define "__method_str_charCodeAt" <@ fun (str: int64) (idx: int64) ->
            let absStr = str + heapBase()
            let len = load32i (absStr + 4L)
            let i = idx >>> 3  // decode Smi
            if i >= 0L && i < len then
                let ch = load8i (absStr + 8L + i)
                (ch <<< 3) ||| 1L  // return as Smi
            else
                // return NaN - allocate heap number
                let addr = allocPtr()
                store32i addr 0L |> ignore  // tag = Number
                store32i (addr + 4L) 0L |> ignore  // padding
                // NaN = 0x7FF8000000000000
                store32i (addr + 8L) 0L |> ignore
                store32i (addr + 12L) 0x7FF80000L |> ignore
                allocPtrSet (addr + 16L) |> ignore
                addr - heapBase()  // return offset
        @>

        define "__method_str_substring" <@ fun (str: int64) (startIdx: int64) (endIdx: int64) ->
            let absStr = str + heapBase()
            let len = load32i (absStr + 4L)
            let s = startIdx >>> 3
            let e = endIdx >>> 3
            // Clamp to [0, len]
            let mutable s' = s
            let mutable e' = e
            if s' < 0L then s' <- 0L
            if s' > len then s' <- len
            if e' < 0L then e' <- 0L
            if e' > len then e' <- len
            // Swap if start > end
            if s' > e' then
                let tmp = s'
                s' <- e'
                e' <- tmp
            let newLen = e' - s'
            let newStr = allocPtr()
            store32i newStr 1L |> ignore
            store32i (newStr + 4L) newLen |> ignore
            let mutable j = 0L
            while j < newLen do
                let ch = load8i (absStr + 8L + s' + j)
                store8i (newStr + 8L + j) ch |> ignore
                j <- j + 1L
            let alignedSize = ((8L + newLen) + 7L) &&& ~~~7L
            allocPtrSet (newStr + alignedSize) |> ignore
            newStr - heapBase()  // return offset
        @>

        define "__method_str_substr" <@ fun (str: int64) (startIdx: int64) (lengthArg: int64) ->
            let absStr = str + heapBase()
            let len = load32i (absStr + 4L)
            let mutable s = (startIdx - 1L) / 8L  // signed Smi decode
            let reqLen = lengthArg >>> 3
            if s < 0L then s <- len + s
            if s < 0L then s <- 0L
            if s >= len || reqLen <= 0L then
                let newStr = allocPtr()
                store32i newStr 1L |> ignore
                store32i (newStr + 4L) 0L |> ignore
                allocPtrSet (newStr + 8L) |> ignore
                newStr - heapBase()  // return offset
            else
                let mutable actualLen = reqLen
                if actualLen > len - s then actualLen <- len - s
                let newStr = allocPtr()
                store32i newStr 1L |> ignore
                store32i (newStr + 4L) actualLen |> ignore
                let mutable j = 0L
                while j < actualLen do
                    let ch = load8i (absStr + 8L + s + j)
                    store8i (newStr + 8L + j) ch |> ignore
                    j <- j + 1L
                let alignedSize = ((8L + actualLen) + 7L) &&& ~~~7L
                allocPtrSet (newStr + alignedSize) |> ignore
                newStr - heapBase()  // return offset
        @>

        define "__method_str_slice" <@ fun (str: int64) (startIdx: int64) (endIdx: int64) ->
            let absStr = str + heapBase()
            let len = load32i (absStr + 4L)
            let mutable s = (startIdx - 1L) / 8L  // signed Smi decode
            let mutable e = (endIdx - 1L) / 8L
            if s < 0L then s <- len + s
            if s < 0L then s <- 0L
            if s > len then s <- len
            if e < 0L then e <- len + e
            if e < 0L then e <- 0L
            if e > len then e <- len
            if s >= e then
                let newStr = allocPtr()
                store32i newStr 1L |> ignore
                store32i (newStr + 4L) 0L |> ignore
                allocPtrSet (newStr + 8L) |> ignore
                newStr - heapBase()  // return offset
            else
                let newLen = e - s
                let newStr = allocPtr()
                store32i newStr 1L |> ignore
                store32i (newStr + 4L) newLen |> ignore
                let mutable j = 0L
                while j < newLen do
                    let ch = load8i (absStr + 8L + s + j)
                    store8i (newStr + 8L + j) ch |> ignore
                    j <- j + 1L
                let alignedSize = ((8L + newLen) + 7L) &&& ~~~7L
                allocPtrSet (newStr + alignedSize) |> ignore
                newStr - heapBase()  // return offset
        @>

        define "__method_str_indexOf" <@ fun (str: int64) (search: int64) (fromIdx: int64) ->
            let absStr = str + heapBase()
            let absSearch = search + heapBase()
            let len = load32i (absStr + 4L)
            let searchLen = load32i (absSearch + 4L)
            let mutable from' = fromIdx >>> 3
            if from' < 0L then from' <- 0L
            if searchLen = 0L then
                (from' <<< 3) ||| 1L  // return fromIdx as Smi
            elif searchLen > len then
                ((-1L) <<< 3) ||| 1L  // Smi(-1)
            else
                let mutable found = -1L
                let mutable i = from'
                while i <= len - searchLen do
                    let mutable matches = 1L
                    let mutable k = 0L
                    while k < searchLen do
                        if load8i (absStr + 8L + i + k) <> load8i (absSearch + 8L + k) then
                            matches <- 0L
                            k <- searchLen  // break
                        k <- k + 1L
                    if matches = 1L then
                        if found = -1L then
                            found <- i
                        i <- len  // break after first find
                    i <- i + 1L
                (found <<< 3) ||| 1L
        @>

        define "__method_str_lastIndexOf" <@ fun (str: int64) (search: int64) ->
            let absStr = str + heapBase()
            let absSearch = search + heapBase()
            let len = load32i (absStr + 4L)
            let searchLen = load32i (absSearch + 4L)
            if searchLen > len then
                ((-1L) <<< 3) ||| 1L
            else
                let mutable found = -1L
                let mutable i = len - searchLen
                while i >= 0L do
                    let mutable matches = 1L
                    let mutable k = 0L
                    while k < searchLen do
                        if load8i (absStr + 8L + i + k) <> load8i (absSearch + 8L + k) then
                            matches <- 0L
                            k <- searchLen
                        k <- k + 1L
                    if matches = 1L then
                        if found = -1L then
                            found <- i
                        i <- -1L  // break
                    i <- i - 1L
                (found <<< 3) ||| 1L
        @>

        define "__method_str_toUpperCase" <@ fun (str: int64) ->
            let absStr = str + heapBase()
            let len = load32i (absStr + 4L)
            let newStr = allocPtr()
            store32i newStr 1L |> ignore
            store32i (newStr + 4L) len |> ignore
            let mutable i = 0L
            while i < len do
                let ch = load8i (absStr + 8L + i)
                let upper = if ch >= 97L && ch <= 122L then ch - 32L else ch
                store8i (newStr + 8L + i) upper |> ignore
                i <- i + 1L
            let alignedSize = ((8L + len) + 7L) &&& ~~~7L
            allocPtrSet (newStr + alignedSize) |> ignore
            newStr - heapBase()  // return offset
        @>

        define "__method_str_toLowerCase" <@ fun (str: int64) ->
            let absStr = str + heapBase()
            let len = load32i (absStr + 4L)
            let newStr = allocPtr()
            store32i newStr 1L |> ignore
            store32i (newStr + 4L) len |> ignore
            let mutable i = 0L
            while i < len do
                let ch = load8i (absStr + 8L + i)
                let lower = if ch >= 65L && ch <= 90L then ch + 32L else ch
                store8i (newStr + 8L + i) lower |> ignore
                i <- i + 1L
            let alignedSize = ((8L + len) + 7L) &&& ~~~7L
            allocPtrSet (newStr + alignedSize) |> ignore
            newStr - heapBase()  // return offset
        @>

        define "__method_str_trim" <@ fun (str: int64) ->
            let absStr = str + heapBase()
            let len = load32i (absStr + 4L)
            let mutable start = 0L
            while start < len && load8i (absStr + 8L + start) <= 32L do
                start <- start + 1L
            let mutable end' = len
            while end' > start && load8i (absStr + 8L + end' - 1L) <= 32L do
                end' <- end' - 1L
            let newLen = end' - start
            let newStr = allocPtr()
            store32i newStr 1L |> ignore
            store32i (newStr + 4L) newLen |> ignore
            let mutable i = 0L
            while i < newLen do
                store8i (newStr + 8L + i) (load8i (absStr + 8L + start + i)) |> ignore
                i <- i + 1L
            let alignedSize = ((8L + newLen) + 7L) &&& ~~~7L
            allocPtrSet (newStr + alignedSize) |> ignore
            newStr - heapBase()  // return offset
        @>

        define "__method_str_trimStart" <@ fun (str: int64) ->
            let absStr = str + heapBase()
            let len = load32i (absStr + 4L)
            let mutable start = 0L
            while start < len && load8i (absStr + 8L + start) <= 32L do
                start <- start + 1L
            let newLen = len - start
            let newStr = allocPtr()
            store32i newStr 1L |> ignore
            store32i (newStr + 4L) newLen |> ignore
            let mutable i = 0L
            while i < newLen do
                store8i (newStr + 8L + i) (load8i (absStr + 8L + start + i)) |> ignore
                i <- i + 1L
            let alignedSize = ((8L + newLen) + 7L) &&& ~~~7L
            allocPtrSet (newStr + alignedSize) |> ignore
            newStr - heapBase()  // return offset
        @>

        define "__method_str_trimEnd" <@ fun (str: int64) ->
            let absStr = str + heapBase()
            let len = load32i (absStr + 4L)
            let mutable end' = len
            while end' > 0L && load8i (absStr + 8L + end' - 1L) <= 32L do
                end' <- end' - 1L
            let newLen = end'
            let newStr = allocPtr()
            store32i newStr 1L |> ignore
            store32i (newStr + 4L) newLen |> ignore
            let mutable i = 0L
            while i < newLen do
                store8i (newStr + 8L + i) (load8i (absStr + 8L + i)) |> ignore
                i <- i + 1L
            let alignedSize = ((8L + newLen) + 7L) &&& ~~~7L
            allocPtrSet (newStr + alignedSize) |> ignore
            newStr - heapBase()  // return offset
        @>

        define "__method_str_startsWith" <@ fun (str: int64) (prefix: int64) ->
            let absStr = str + heapBase()
            let absPrefix = prefix + heapBase()
            let len = load32i (absStr + 4L)
            let prefixLen = load32i (absPrefix + 4L)
            if prefixLen > len then 4L  // false
            else
                let mutable matches = 1L
                let mutable i = 0L
                while i < prefixLen do
                    if load8i (absStr + 8L + i) <> load8i (absPrefix + 8L + i) then
                        matches <- 0L
                        i <- prefixLen
                    i <- i + 1L
                if matches = 1L then 5L else 4L  // true=5, false=4
        @>

        define "__method_str_endsWith" <@ fun (str: int64) (suffix: int64) ->
            let absStr = str + heapBase()
            let absSuffix = suffix + heapBase()
            let len = load32i (absStr + 4L)
            let suffixLen = load32i (absSuffix + 4L)
            if suffixLen > len then 4L  // false
            else
                let offset = len - suffixLen
                let mutable matches = 1L
                let mutable i = 0L
                while i < suffixLen do
                    if load8i (absStr + 8L + offset + i) <> load8i (absSuffix + 8L + i) then
                        matches <- 0L
                        i <- suffixLen
                    i <- i + 1L
                if matches = 1L then 5L else 4L
        @>

        define "__method_str_includes" <@ fun (str: int64) (search: int64) ->
            let absStr = str + heapBase()
            let absSearch = search + heapBase()
            let len = load32i (absStr + 4L)
            let searchLen = load32i (absSearch + 4L)
            if searchLen > len then 4L  // false
            elif searchLen = 0L then 5L  // empty string always found
            else
                let mutable found = 0L
                let mutable pos = 0L
                while pos <= len - searchLen do
                    let mutable matches = 1L
                    let mutable j = 0L
                    while j < searchLen do
                        if load8i (absStr + 8L + pos + j) <> load8i (absSearch + 8L + j) then
                            matches <- 0L
                            j <- searchLen
                        j <- j + 1L
                    if matches = 1L then
                        found <- 1L
                        pos <- len  // break
                    pos <- pos + 1L
                if found = 1L then 5L else 4L
        @>

        define "__method_str_repeat" <@ fun (str: int64) (count: int64) ->
            let absStr = str + heapBase()
            let len = load32i (absStr + 4L)
            let n = count >>> 3  // decode Smi
            let newLen = len * n
            let newStr = allocPtr()
            store32i newStr 1L |> ignore
            store32i (newStr + 4L) newLen |> ignore
            let mutable rep = 0L
            while rep < n do
                let mutable i = 0L
                while i < len do
                    store8i (newStr + 8L + rep * len + i) (load8i (absStr + 8L + i)) |> ignore
                    i <- i + 1L
                rep <- rep + 1L
            let alignedSize = ((8L + newLen) + 7L) &&& ~~~7L
            allocPtrSet (newStr + alignedSize) |> ignore
            newStr - heapBase()  // return offset
        @>

        define "__method_str_padStart" <@ fun (str: int64) (targetLen: int64) (fillStr: int64) ->
            let absStr = str + heapBase()
            let absFill = fillStr + heapBase()
            let len = load32i (absStr + 4L)
            let target = targetLen >>> 3
            if target <= len then str  // no padding needed, return original offset
            else
                let fillLen = load32i (absFill + 4L)
                let padLen = target - len
                let newStr = allocPtr()
                store32i newStr 1L |> ignore
                store32i (newStr + 4L) target |> ignore
                // Write padding (cycle through fill string)
                let mutable i = 0L
                let mutable fi = 0L
                while i < padLen do
                    let ch = load8i (absFill + 8L + fi)
                    store8i (newStr + 8L + i) ch |> ignore
                    fi <- fi + 1L
                    if fi >= fillLen then fi <- 0L
                    i <- i + 1L
                // Write original string
                let mutable j = 0L
                while j < len do
                    store8i (newStr + 8L + padLen + j) (load8i (absStr + 8L + j)) |> ignore
                    j <- j + 1L
                let alignedSize = ((8L + target) + 7L) &&& ~~~7L
                allocPtrSet (newStr + alignedSize) |> ignore
                newStr - heapBase()  // return offset
        @>

        define "__method_str_padEnd" <@ fun (str: int64) (targetLen: int64) (fillStr: int64) ->
            let absStr = str + heapBase()
            let absFill = fillStr + heapBase()
            let len = load32i (absStr + 4L)
            let target = targetLen >>> 3
            if target <= len then str  // no padding needed, return original offset
            else
                let fillLen = load32i (absFill + 4L)
                let padLen = target - len
                let newStr = allocPtr()
                store32i newStr 1L |> ignore
                store32i (newStr + 4L) target |> ignore
                // Write original string
                let mutable i = 0L
                while i < len do
                    store8i (newStr + 8L + i) (load8i (absStr + 8L + i)) |> ignore
                    i <- i + 1L
                // Write padding (cycle through fill string)
                let mutable j = 0L
                let mutable fi = 0L
                while j < padLen do
                    let ch = load8i (absFill + 8L + fi)
                    store8i (newStr + 8L + len + j) ch |> ignore
                    fi <- fi + 1L
                    if fi >= fillLen then fi <- 0L
                    j <- j + 1L
                let alignedSize = ((8L + target) + 7L) &&& ~~~7L
                allocPtrSet (newStr + alignedSize) |> ignore
                newStr - heapBase()  // return offset
        @>

        define "__method_str_replace" <@ fun (str: int64) (search: int64) (replacement: int64) ->
            let absStr = str + heapBase()
            let absSearch = search + heapBase()
            let absRepl = replacement + heapBase()
            let len = load32i (absStr + 4L)
            let searchLen = load32i (absSearch + 4L)
            let replLen = load32i (absRepl + 4L)
            // Find first occurrence
            let mutable foundAt = -1L
            let mutable i = 0L
            while i <= len - searchLen do
                let mutable matches = 1L
                let mutable k = 0L
                while k < searchLen do
                    if load8i (absStr + 8L + i + k) <> load8i (absSearch + 8L + k) then
                        matches <- 0L
                        k <- searchLen
                    k <- k + 1L
                if matches = 1L then
                    if foundAt = -1L then
                        foundAt <- i
                    i <- len  // break
                i <- i + 1L
            if foundAt = -1L then
                // Not found - copy original
                let newStr = allocPtr()
                store32i newStr 1L |> ignore
                store32i (newStr + 4L) len |> ignore
                let mutable j = 0L
                while j < len do
                    store8i (newStr + 8L + j) (load8i (absStr + 8L + j)) |> ignore
                    j <- j + 1L
                let alignedSize = ((8L + len) + 7L) &&& ~~~7L
                allocPtrSet (newStr + alignedSize) |> ignore
                newStr - heapBase()  // return offset
            else
                let newLen = len - searchLen + replLen
                let newStr = allocPtr()
                store32i newStr 1L |> ignore
                store32i (newStr + 4L) newLen |> ignore
                // Copy before match
                let mutable j = 0L
                while j < foundAt do
                    store8i (newStr + 8L + j) (load8i (absStr + 8L + j)) |> ignore
                    j <- j + 1L
                // Copy replacement
                let mutable k = 0L
                while k < replLen do
                    store8i (newStr + 8L + foundAt + k) (load8i (absRepl + 8L + k)) |> ignore
                    k <- k + 1L
                // Copy after match
                let mutable m = 0L
                let afterStart = foundAt + searchLen
                let remaining = len - afterStart
                while m < remaining do
                    store8i (newStr + 8L + foundAt + replLen + m) (load8i (absStr + 8L + afterStart + m)) |> ignore
                    m <- m + 1L
                let alignedSize = ((8L + newLen) + 7L) &&& ~~~7L
                allocPtrSet (newStr + alignedSize) |> ignore
                newStr - heapBase()  // return offset
        @>

        define "__method_str_split" <@ fun (str: int64) (sep: int64) ->
            let absStr = str + heapBase()
            let absSep = sep + heapBase()
            let len = load32i (absStr + 4L)
            let sepLen = load32i (absSep + 4L)
            if sepLen = 0L then
                // Split into individual characters
                let arrAddr = allocPtr()
                let rawSize = 8L + len * 4L  // ArrayHeader + len * 4 bytes per elem
                let alignedSize = (rawSize + 7L) &&& ~~~7L
                allocPtrSet (arrAddr + alignedSize) |> ignore
                store32i arrAddr 4L |> ignore  // tag = Array (4)
                store32i (arrAddr + 4L) (int64 (int32 len)) |> ignore  // length
                let mutable i = 0L
                while i < len do
                    // Allocate single-char string
                    let chStr = allocPtr()
                    store32i chStr 1L |> ignore
                    store32i (chStr + 4L) 1L |> ignore
                    store8i (chStr + 8L) (load8i (absStr + 8L + i)) |> ignore
                    allocPtrSet (chStr + 16L) |> ignore
                    // Store offset in array element (chStr is absolute, convert to offset)
                    store32i (arrAddr + 8L + i * 4L) (int64 (int32 (chStr - heapBase()))) |> ignore
                    i <- i + 1L
                arrAddr - heapBase()  // return offset
            else
                // Count occurrences first to know array size
                let mutable count = 1L
                let mutable i = 0L
                while i <= len - sepLen do
                    let mutable matches = 1L
                    let mutable k = 0L
                    while k < sepLen do
                        if load8i (absStr + 8L + i + k) <> load8i (absSep + 8L + k) then
                            matches <- 0L
                            k <- sepLen
                        k <- k + 1L
                    if matches = 1L then
                        count <- count + 1L
                        i <- i + sepLen
                    else
                        i <- i + 1L
                // Allocate array
                let arrAddr = allocPtr()
                let rawSize = 8L + count * 4L
                let alignedSize = (rawSize + 7L) &&& ~~~7L
                allocPtrSet (arrAddr + alignedSize) |> ignore
                store32i arrAddr 4L |> ignore
                store32i (arrAddr + 4L) (int64 (int32 count)) |> ignore
                // Split and populate
                let mutable segStart = 0L
                let mutable arrIdx = 0L
                let mutable j = 0L
                while j <= len - sepLen do
                    let mutable matches = 1L
                    let mutable k = 0L
                    while k < sepLen do
                        if load8i (absStr + 8L + j + k) <> load8i (absSep + 8L + k) then
                            matches <- 0L
                            k <- sepLen
                        k <- k + 1L
                    if matches = 1L then
                        // Allocate segment string
                        let segLen = j - segStart
                        let segStr = allocPtr()
                        store32i segStr 1L |> ignore
                        store32i (segStr + 4L) segLen |> ignore
                        let mutable m = 0L
                        while m < segLen do
                            store8i (segStr + 8L + m) (load8i (absStr + 8L + segStart + m)) |> ignore
                            m <- m + 1L
                        let segAligned = ((8L + segLen) + 7L) &&& ~~~7L
                        allocPtrSet (segStr + segAligned) |> ignore
                        // Store offset in array element (segStr is absolute, convert to offset)
                        store32i (arrAddr + 8L + arrIdx * 4L) (int64 (int32 (segStr - heapBase()))) |> ignore
                        arrIdx <- arrIdx + 1L
                        segStart <- j + sepLen
                        j <- j + sepLen
                    else
                        j <- j + 1L
                // Last segment
                let lastLen = len - segStart
                let lastStr = allocPtr()
                store32i lastStr 1L |> ignore
                store32i (lastStr + 4L) lastLen |> ignore
                let mutable m = 0L
                while m < lastLen do
                    store8i (lastStr + 8L + m) (load8i (absStr + 8L + segStart + m)) |> ignore
                    m <- m + 1L
                let lastAligned = ((8L + lastLen) + 7L) &&& ~~~7L
                allocPtrSet (lastStr + lastAligned) |> ignore
                // Store offset in array element (lastStr is absolute, convert to offset)
                store32i (arrAddr + 8L + arrIdx * 4L) (int64 (int32 (lastStr - heapBase()))) |> ignore
                arrAddr - heapBase()  // return offset
        @>

        // String equality: compare two strings byte-by-byte, return tagged bool
        define "__str_eq" <@ fun (a: int64) (b: int64) ->
            let absA = a + heapBase()
            let absB = b + heapBase()
            let lenA = load32i (absA + 4L)
            let lenB = load32i (absB + 4L)
            if lenA <> lenB then
                4L  // false (different lengths)
            else
                let mutable i = 0L
                let mutable equal = 1L
                while i < lenA do
                    if load8i (absA + 8L + i) <> load8i (absB + 8L + i) then
                        equal <- 0L
                    i <- i + 1L
                if equal = 1L then 5L else 4L  // true=5, false=4
        @>

        // String concatenation: concat two strings into a new one
        define "__str_concat" <@ fun (a: int64) (b: int64) ->
            let absA = a + heapBase()
            let absB = b + heapBase()
            let lenA = load32i (absA + 4L)
            let lenB = load32i (absB + 4L)
            let newLen = lenA + lenB
            let newStr = allocPtr()
            store32i newStr 1L |> ignore
            store32i (newStr + 4L) newLen |> ignore
            let mutable i = 0L
            while i < lenA do
                store8i (newStr + 8L + i) (load8i (absA + 8L + i)) |> ignore
                i <- i + 1L
            let mutable j = 0L
            while j < lenB do
                store8i (newStr + 8L + lenA + j) (load8i (absB + 8L + j)) |> ignore
                j <- j + 1L
            let aligned = ((8L + newLen) + 7L) &&& ~~~7L
            allocPtrSet (newStr + aligned) |> ignore
            newStr - heapBase()  // return offset
        @>

        // =========================================================================
        // toString: Smi integer to string conversion
        // =========================================================================

        define "__smi_to_string" <@ fun (value: int64) ->
            // value is a Smi: (n << 3) | 1. Extract n = value >> 3
            let num = value >>> 3
            let isNeg = num < 0L
            let mutable n = if isNeg then -num else num
            // Count digits
            let mutable digitCount = 0L
            let mutable tmp = n
            if tmp = 0L then
                digitCount <- 1L
            else
                while tmp > 0L do
                    digitCount <- digitCount + 1L
                    tmp <- tmp / 10L
            let strLen = if isNeg then digitCount + 1L else digitCount
            let strPtr = allocPtr()
            store32i strPtr 1L |> ignore  // HeapTag.String = 1
            store32i (strPtr + 4L) strLen |> ignore
            // Write digits right-to-left
            let mutable pos = strLen - 1L
            if n = 0L then
                store8i (strPtr + 8L) 48L |> ignore  // '0'
            else
                while n > 0L do
                    let digit = n % 10L
                    store8i (strPtr + 8L + pos) (digit + 48L) |> ignore
                    n <- n / 10L
                    pos <- pos - 1L
            if isNeg then
                store8i (strPtr + 8L) 45L |> ignore  // '-'
            let aligned = ((8L + strLen) + 7L) &&& ~~~7L
            allocPtrSet (strPtr + aligned) |> ignore
            strPtr - heapBase()
        @>

        // String.fromCharCode: create a 1-char string from char code (Smi)
        define "__str_fromCharCode" <@ fun (code: int64) ->
            let charVal = code >>> 3  // decode Smi
            let strPtr = allocPtr()
            store32i strPtr 1L |> ignore  // HeapTag.String = 1
            store32i (strPtr + 4L) 1L |> ignore  // length = 1
            store8i (strPtr + 8L) charVal |> ignore
            allocPtrSet (strPtr + 16L) |> ignore  // aligned
            strPtr - heapBase()
        @>

        // __to_string: convert non-Smi values to string representation
        // value is NOT a Smi. Could be: true(5), false(4), null(2), undefined(3), or heap string(tag=0)
        define "__to_string" <@ fun (value: int64) ->
            if value = 5L then
                // true -> "true"
                let strPtr = allocPtr()
                store32i strPtr 1L |> ignore  // HeapTag.String = 1
                store32i (strPtr + 4L) 4L |> ignore  // length = 4
                store8i (strPtr + 8L) 116L |> ignore   // 't'
                store8i (strPtr + 9L) 114L |> ignore   // 'r'
                store8i (strPtr + 10L) 117L |> ignore   // 'u'
                store8i (strPtr + 11L) 101L |> ignore   // 'e'
                allocPtrSet (strPtr + 16L) |> ignore
                strPtr - heapBase()
            elif value = 4L then
                // false -> "false"
                let strPtr = allocPtr()
                store32i strPtr 1L |> ignore
                store32i (strPtr + 4L) 5L |> ignore
                store8i (strPtr + 8L) 102L |> ignore   // 'f'
                store8i (strPtr + 9L) 97L |> ignore    // 'a'
                store8i (strPtr + 10L) 108L |> ignore   // 'l'
                store8i (strPtr + 11L) 115L |> ignore   // 's'
                store8i (strPtr + 12L) 101L |> ignore   // 'e'
                allocPtrSet (strPtr + 16L) |> ignore
                strPtr - heapBase()
            elif value = 2L then
                // null -> "null"
                let strPtr = allocPtr()
                store32i strPtr 1L |> ignore
                store32i (strPtr + 4L) 4L |> ignore
                store8i (strPtr + 8L) 110L |> ignore   // 'n'
                store8i (strPtr + 9L) 117L |> ignore   // 'u'
                store8i (strPtr + 10L) 108L |> ignore   // 'l'
                store8i (strPtr + 11L) 108L |> ignore   // 'l'
                allocPtrSet (strPtr + 16L) |> ignore
                strPtr - heapBase()
            elif value = 3L then
                // undefined -> "undefined"
                let strPtr = allocPtr()
                store32i strPtr 1L |> ignore
                store32i (strPtr + 4L) 9L |> ignore
                store8i (strPtr + 8L) 117L |> ignore   // 'u'
                store8i (strPtr + 9L) 110L |> ignore   // 'n'
                store8i (strPtr + 10L) 100L |> ignore   // 'd'
                store8i (strPtr + 11L) 101L |> ignore   // 'e'
                store8i (strPtr + 12L) 102L |> ignore   // 'f'
                store8i (strPtr + 13L) 105L |> ignore   // 'i'
                store8i (strPtr + 14L) 110L |> ignore   // 'n'
                store8i (strPtr + 15L) 101L |> ignore   // 'e'
                store8i (strPtr + 16L) 100L |> ignore   // 'd'
                allocPtrSet (strPtr + 24L) |> ignore
                strPtr - heapBase()
            else
                // Heap pointer (string) - pass through
                value
        @>

        // Array.flat: flatten one level of nested arrays
        define "__method_arr_flat" <@ fun (arr: int64) ->
            let absArr = arr + heapBase()
            let hdr = JsArray.header absArr
            let len = int64 (JsArray.length hdr)
            // First pass: count total elements
            let mutable totalLen = 0L
            let mutable i = 0L
            while i < len do
                let elem = int64 ((JsArray.elemsN hdr (i + 1L) .@. i) |> deref).Value
                let elemTag = elem &&& 7L
                if elemTag = 0L && elem <> 0L then
                    let absElem = elem + heapBase()
                    let heapTag = load8i absElem
                    if heapTag = 4L then
                        // Inner array: count its elements
                        let innerHdr = JsArray.header absElem
                        totalLen <- totalLen + int64 (JsArray.length innerHdr)
                    else
                        totalLen <- totalLen + 1L
                else
                    totalLen <- totalLen + 1L
                i <- i + 1L
            // Allocate result array
            let newAddr = allocPtr()
            let rawSize = Sizes.ArrayHeader + totalLen * Sizes.ArrayElem
            let alignedSize = (rawSize + 7L) &&& ~~~7L
            allocPtrSet (newAddr + alignedSize) |> ignore
            let newHdr = JsArray.header newAddr
            (newHdr .*-> fun h -> h.Tag) *<- 4
            JsArray.setLength newHdr (int32 totalLen)
            // Second pass: copy elements
            let mutable writeIdx = 0L
            let mutable j = 0L
            while j < len do
                let elem = int64 ((JsArray.elemsN hdr (j + 1L) .@. j) |> deref).Value
                let elemTag = elem &&& 7L
                if elemTag = 0L && elem <> 0L then
                    let absElem = elem + heapBase()
                    let heapTag = load8i absElem
                    if heapTag = 4L then
                        // Inner array: copy its elements
                        let innerHdr = JsArray.header absElem
                        let innerLen = int64 (JsArray.length innerHdr)
                        let mutable k = 0L
                        while k < innerLen do
                            let innerElem = int64 ((JsArray.elemsN innerHdr (k + 1L) .@. k) |> deref).Value
                            let dstPtr = JsArray.elemsN newHdr (writeIdx + 1L) .@. writeIdx
                            (dstPtr .*-> fun e -> e.Value) *<- int32 innerElem
                            writeIdx <- writeIdx + 1L
                            k <- k + 1L
                    else
                        let dstPtr = JsArray.elemsN newHdr (writeIdx + 1L) .@. writeIdx
                        (dstPtr .*-> fun e -> e.Value) *<- int32 elem
                        writeIdx <- writeIdx + 1L
                else
                    let dstPtr = JsArray.elemsN newHdr (writeIdx + 1L) .@. writeIdx
                    (dstPtr .*-> fun e -> e.Value) *<- int32 elem
                    writeIdx <- writeIdx + 1L
                j <- j + 1L
            newAddr - heapBase()
        @>

        // parseInt: parse string to integer, return as Smi
        define "__parseInt" <@ fun (str: int64) ->
            let tag = str &&& 7L
            if tag = 1L then
                // Already a Smi, return as-is
                str
            elif tag = 0L && str <> 0L then
                // Heap pointer - should be a string
                let absStr = str + heapBase()
                let hdr = JsString.header absStr
                let len = int64 (JsString.length hdr)
                let mutable result = 0L
                let mutable i = 0L
                let mutable neg = 0L
                // Check for leading minus
                if len > 0L then
                    let firstChar = load8i (absStr + 8L)
                    if firstChar = 45L then // '-'
                        neg <- 1L
                        i <- 1L
                // Parse digits
                let mutable valid = 0L
                while i < len do
                    let c = load8i (absStr + 8L + i)
                    if c >= 48L && c <= 57L then // '0'-'9'
                        result <- result * 10L + (c - 48L)
                        valid <- 1L
                    else
                        i <- len // stop at non-digit
                    i <- i + 1L
                if valid = 1L then
                    let n = if neg = 1L then -result else result
                    (n <<< 3) ||| 1L  // return as Smi
                else
                    3L  // NaN → undefined (approximate)
            else
                3L  // not a string, return undefined
        @>

        // Number: convert value to number (identity for Smi)
        define "__to_number" <@ fun (value: int64) ->
            let tag = value &&& 7L
            if tag = 1L then value  // Already Smi
            else 1L  // return 0 as Smi for non-numeric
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
