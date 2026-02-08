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

        // Allocate small array with Smi-encoded length
        define "__small_arr_alloc" <@ fun (len: int64) ->
            let rawLen = decodeSmi len
            let a = Arr.create rawLen
            Arr.finish a
        @>

        // Get array shape: 0 = small (inline), 1 = large (trie)
        define "__arr_shape" <@ fun (arr: int64) ->
            let a = Arr.open_ arr
            let tag = load8i a
            tag - 4L  // 4 -> 0 (small), 5 -> 1 (large)
        @>

        // Get array length
        define "__arr_len" <@ fun (arr: int64) ->
            Arr.length (Arr.open_ arr)
        @>

        // Allocate array (same as small for now)
        define "__arr_alloc" <@ fun (len: int64) ->
            let rawLen = decodeSmi len
            let a = Arr.create rawLen
            Arr.finish a
        @>

        // Get element from array (idx is Smi-encoded)
        define "__arr_get" <@ fun (arr: int64) (idx: int64) ->
            Arr.get (Arr.open_ arr) (decodeSmi idx)
        @>

        // Set element in array (idx is Smi-encoded)
        define "__arr_set" <@ fun (arr: int64) (idx: int64) (value: int64) ->
            Arr.set (Arr.open_ arr) (decodeSmi idx) value
            value
        @>

        // Set array length
        define "__small_arr_set_len" <@ fun (arr: int64) (len: int64) ->
            Arr.setLength (Arr.open_ arr) len
            len
        @>

        // Push element to array
        define "__arr_push" <@ fun (arr: int64) (value: int64) ->
            let a = Arr.open_ arr
            let oldLen = Arr.length a
            Arr.set a oldLen value
            Arr.setLength a (oldLen + 1L)
            value
        @>

        // Pop element from array
        define "__arr_pop" <@ fun (arr: int64) ->
            let a = Arr.open_ arr
            let oldLen = Arr.length a
            if oldLen > 0L then
                let newLen = oldLen - 1L
                let value = Arr.get a newLen
                Arr.setLength a newLen
                value
            else
                3L  // undefined
        @>

        // Get array length as Smi
        define "__arr_len_smi" <@ fun (arr: int64) ->
            mkSmi (Arr.length (Arr.open_ arr))
        @>

        // =========================================================================
        // Array method builtins (for Level 14 tests)
        // =========================================================================

        // push: append element, return new length as Smi
        define "__method_arr_push" <@ fun (arr: int64) (value: int64) ->
            let a = Arr.open_ arr
            let oldLen = Arr.length a
            Arr.set a oldLen value
            let newLen = oldLen + 1L
            Arr.setLength a newLen
            mkSmi newLen
        @>

        // pop: remove last element, return it
        define "__method_arr_pop" <@ fun (arr: int64) ->
            let a = Arr.open_ arr
            let oldLen = Arr.length a
            if oldLen > 0L then
                let newLen = oldLen - 1L
                let value = Arr.get a newLen
                Arr.setLength a newLen
                value
            else
                3L  // undefined
        @>

        // shift: remove first element, shift remaining left, return removed
        define "__method_arr_shift" <@ fun (arr: int64) ->
            let a = Arr.open_ arr
            let oldLen = Arr.length a
            if oldLen > 0L then
                let first = Arr.get a 0L
                for i = 0 to int oldLen - 2 do
                    Arr.set a (int64 i) (Arr.get a (int64 i + 1L))
                Arr.setLength a (oldLen - 1L)
                first
            else
                3L  // undefined
        @>

        // unshift: insert at position 0, return new length as Smi
        define "__method_arr_unshift" <@ fun (arr: int64) (value: int64) ->
            let a = Arr.open_ arr
            let oldLen = Arr.length a
            let mutable i = oldLen
            while i > 0L do
                Arr.set a i (Arr.get a (i - 1L))
                i <- i - 1L
            Arr.set a 0L value
            let newLen = oldLen + 1L
            Arr.setLength a newLen
            mkSmi newLen
        @>

        // indexOf: find element, return Smi index or Smi(-1)
        define "__method_arr_indexOf" <@ fun (arr: int64) (elem: int64) ->
            let a = Arr.open_ arr
            let len = Arr.length a
            let mutable found = -1L
            let mutable i = 0L
            while i < len do
                if Arr.get a i = elem then
                    if found = -1L then found <- i
                i <- i + 1L
            mkSmi found
        @>

        // includes: check if element exists, return true(5)/false(4)
        define "__method_arr_includes" <@ fun (arr: int64) (elem: int64) ->
            let a = Arr.open_ arr
            let len = Arr.length a
            let mutable found = 0L
            let mutable i = 0L
            while i < len do
                if Arr.get a i = elem then found <- 1L
                i <- i + 1L
            if found = 1L then 5L else 4L
        @>

        // reverse: in-place reverse, return arr
        define "__method_arr_reverse" <@ fun (arr: int64) ->
            let a = Arr.open_ arr
            let len = Arr.length a
            let mutable lo = 0L
            let mutable hi = len - 1L
            while lo < hi do
                let loVal = Arr.get a lo
                let hiVal = Arr.get a hi
                Arr.set a lo hiVal
                Arr.set a hi loVal
                lo <- lo + 1L
                hi <- hi - 1L
            arr
        @>

        // slice: create new array from range [start, end), Smi-encoded
        define "__method_arr_slice" <@ fun (arr: int64) (startSmi: int64) (endSmi: int64) ->
            let a = Arr.open_ arr
            let startIdx = decodeSmi startSmi
            let newLen = decodeSmi endSmi - startIdx
            let newArr = Arr.create newLen
            Arr.copy newArr 0L a startIdx newLen
            Arr.finish newArr
        @>

        // Array.concat: concatenate two arrays
        define "__method_arr_concat" <@ fun (arr: int64) (other: int64) ->
            let a1 = Arr.open_ arr
            let a2 = Arr.open_ other
            let len1 = Arr.length a1
            let len2 = Arr.length a2
            let newArr = Arr.create (len1 + len2)
            Arr.copy newArr 0L a1 0L len1
            Arr.copy newArr len1 a2 0L len2
            Arr.finish newArr
        @>

        // Array.fill: fill array elements with a value (mutates, returns array)
        define "__method_arr_fill" <@ fun (arr: int64) (value: int64) ->
            let a = Arr.open_ arr
            let len = Arr.length a
            for i = 0 to int len - 1 do
                Arr.set a (int64 i) value
            arr
        @>

        // Array.splice: remove deleteCount elements at start, return removed as new array
        define "__method_arr_splice" <@ fun (arr: int64) (startSmi: int64) (deleteCountSmi: int64) ->
            let a = Arr.open_ arr
            let len = Arr.length a
            let start = decodeSmi startSmi
            let deleteCount = decodeSmi deleteCountSmi
            let mutable s = start
            if s < 0L then s <- len + s
            if s < 0L then s <- 0L
            if s > len then s <- len
            let mutable dc = deleteCount
            if dc < 0L then dc <- 0L
            if dc > len - s then dc <- len - s
            // Copy removed elements to result
            let newArr = Arr.create dc
            Arr.copy newArr 0L a s dc
            // Shift remaining elements left
            let mutable j = s
            while j < len - dc do
                Arr.set a j (Arr.get a (j + dc))
                j <- j + 1L
            Arr.setLength a (len - dc)
            Arr.finish newArr
        @>

        // Array.sort: in-place bubble sort, returns original array
        define "__method_arr_sort_numeric" <@ fun (arr: int64) ->
            let a = Arr.open_ arr
            let len = Arr.length a
            let mutable swapped = 1L
            while swapped = 1L do
                swapped <- 0L
                let mutable i = 0L
                while i < len - 1L do
                    let aVal = Arr.get a i
                    let bVal = Arr.get a (i + 1L)
                    if aVal > bVal then
                        Arr.set a i bVal
                        Arr.set a (i + 1L) aVal
                        swapped <- 1L
                    i <- i + 1L
            arr
        @>

        // =========================================================================
        // Array.isArray builtin
        // =========================================================================

        // Check if a value is a JsArray (heap pointer with tag byte = 4)
        define "__arr_is_array" <@ fun (value: int64) ->
            let tag = value &&& 7L
            if tag = 0L then
                if value <> 0L then
                    let heapTag = load8i (toAbsolute value)
                    if heapTag = 4L then 5L else 4L  // true/false
                else 4L
            else 4L
        @>

        // =========================================================================
        // Array.join builtin
        // =========================================================================

        // Join array elements as a string with separator
        define "__method_arr_join" <@ fun (arr: int64) (sep: int64) ->
            let a = Arr.open_ arr
            let len = Arr.length a
            // Allocate output string buffer (generous estimate)
            let strAddr = allocPtr()
            let dataStart = strAddr + 8L
            // Determine separator
            let sepTag = sep &&& 7L
            let mutable sepLen = 1L
            let mutable sepIsDefault = 1L
            let absSep = toAbsolute sep
            if sepTag = 0L then
                sepLen <- Str.length absSep
                sepIsDefault <- 0L
            let mutable writePos = 0L
            let mutable i = 0L
            while i < len do
                if i > 0L then
                    if sepIsDefault = 1L then
                        store8i (dataStart + writePos) 44L |> ignore  // ','
                        writePos <- writePos + 1L
                    else
                        for j = 0 to int sepLen - 1 do
                            store8i (dataStart + writePos) (Str.get absSep (int64 j)) |> ignore
                            writePos <- writePos + 1L
                let value = Arr.get a i
                let elemTag = value &&& 7L
                if elemTag = 1L then
                    let raw = decodeSmi value
                    if raw = 0L then
                        store8i (dataStart + writePos) 48L |> ignore  // '0'
                        writePos <- writePos + 1L
                    else
                        let mutable n = raw
                        if n < 0L then
                            store8i (dataStart + writePos) 45L |> ignore  // '-'
                            writePos <- writePos + 1L
                            n <- 0L - n
                        let mutable digitCount = 0L
                        let mutable temp = n
                        while temp > 0L do
                            digitCount <- digitCount + 1L
                            temp <- temp / 10L
                        let mutable pos = writePos + digitCount - 1L
                        temp <- n
                        while temp > 0L do
                            store8i (dataStart + pos) (temp % 10L + 48L) |> ignore
                            pos <- pos - 1L
                            temp <- temp / 10L
                        writePos <- writePos + digitCount
                i <- i + 1L
            store32i strAddr 1L |> ignore
            store32i (strAddr + 4L) writePos |> ignore
            let alignedSize = (8L + writePos + 7L) &&& ~~~7L
            allocPtrSet (strAddr + alignedSize) |> ignore
            strAddr - heapBase()
        @>

        // =========================================================================
        // String method builtins (for Level 16 tests)
        // String layout: [tag:4=1][length:4][utf8-bytes...]
        // =========================================================================

        // charAt: return single-char string at index
        define "__method_str_charAt" <@ fun (str: int64) (idx: int64) ->
            let s = Str.open_ str
            let len = Str.length s
            let i = decodeSmi idx
            if i >= 0L && i < len then
                Str.char (Str.get s i)
            else
                Str.sub s 0L 0L
        @>

        // charCodeAt: return char code as Smi, or NaN
        define "__method_str_charCodeAt" <@ fun (str: int64) (idx: int64) ->
            let s = Str.open_ str
            let len = Str.length s
            let i = decodeSmi idx
            if i >= 0L && i < len then
                mkSmi (Str.get s i)
            else
                Num.create 0x7FF8000000000000L  // NaN
        @>

        // substring(start, end): extract substring with clamping and swap
        define "__method_str_substring" <@ fun (str: int64) (startIdx: int64) (endIdx: int64) ->
            let s = Str.open_ str
            let len = Str.length s
            let mutable s' = decodeSmi startIdx
            let mutable e' = decodeSmi endIdx
            if s' < 0L then s' <- 0L
            if s' > len then s' <- len
            if e' < 0L then e' <- 0L
            if e' > len then e' <- len
            if s' > e' then
                let tmp = s'
                s' <- e'
                e' <- tmp
            Str.sub s s' (e' - s')
        @>

        // substr(start, length): extract substring by start + length
        define "__method_str_substr" <@ fun (str: int64) (startIdx: int64) (lengthArg: int64) ->
            let s = Str.open_ str
            let len = Str.length s
            let mutable start = (startIdx - 1L) / 8L  // signed Smi decode
            let reqLen = decodeSmi lengthArg
            if start < 0L then start <- len + start
            if start < 0L then start <- 0L
            if start >= len || reqLen <= 0L then
                Str.sub s 0L 0L
            else
                let mutable actualLen = reqLen
                if actualLen > len - start then actualLen <- len - start
                Str.sub s start actualLen
        @>

        // slice(start, end): extract with negative index support
        define "__method_str_slice" <@ fun (str: int64) (startIdx: int64) (endIdx: int64) ->
            let s = Str.open_ str
            let len = Str.length s
            let mutable start = (startIdx - 1L) / 8L
            let mutable end_ = (endIdx - 1L) / 8L
            if start < 0L then start <- len + start
            if start < 0L then start <- 0L
            if start > len then start <- len
            if end_ < 0L then end_ <- len + end_
            if end_ < 0L then end_ <- 0L
            if end_ > len then end_ <- len
            if start >= end_ then
                Str.sub s 0L 0L
            else
                Str.sub s start (end_ - start)
        @>

        define "__method_str_indexOf" <@ fun (str: int64) (search: int64) (fromIdx: int64) ->
            let s = Str.open_ str
            let sr = Str.open_ search
            let mutable from' = decodeSmi fromIdx
            if from' < 0L then from' <- 0L
            let searchLen = Str.length sr
            if searchLen = 0L then mkSmi from'
            else mkSmi (Str.find s sr from')
        @>

        define "__method_str_lastIndexOf" <@ fun (str: int64) (search: int64) ->
            let s = Str.open_ str
            let sr = Str.open_ search
            // Find all occurrences forward, keep the last one
            let mutable found = -1L
            let mutable pos = 0L
            let mutable searching = 1L
            while searching = 1L do
                let idx = Str.find s sr pos
                if idx = -1L then searching <- 0L
                else
                    found <- idx
                    pos <- idx + 1L
            mkSmi found
        @>

        define "__method_str_toUpperCase" <@ fun (str: int64) ->
            let s = Str.open_ str
            let len = Str.length s
            let newStr = Str.create len
            for i = 0 to int len - 1 do
                let ch = Str.get s (int64 i)
                Str.set newStr (int64 i) (if ch >= 97L && ch <= 122L then ch - 32L else ch)
            Str.finish newStr
        @>

        define "__method_str_toLowerCase" <@ fun (str: int64) ->
            let s = Str.open_ str
            let len = Str.length s
            let newStr = Str.create len
            for i = 0 to int len - 1 do
                let ch = Str.get s (int64 i)
                Str.set newStr (int64 i) (if ch >= 65L && ch <= 90L then ch + 32L else ch)
            Str.finish newStr
        @>

        define "__method_str_trim" <@ fun (str: int64) ->
            let s = Str.open_ str
            let len = Str.length s
            let mutable start = 0L
            while start < len && Str.get s start <= 32L do
                start <- start + 1L
            let mutable end' = len
            while end' > start && Str.get s (end' - 1L) <= 32L do
                end' <- end' - 1L
            Str.sub s start (end' - start)
        @>

        define "__method_str_trimStart" <@ fun (str: int64) ->
            let s = Str.open_ str
            let len = Str.length s
            let mutable start = 0L
            while start < len && Str.get s start <= 32L do
                start <- start + 1L
            Str.sub s start (len - start)
        @>

        define "__method_str_trimEnd" <@ fun (str: int64) ->
            let s = Str.open_ str
            let len = Str.length s
            let mutable end' = len
            while end' > 0L && Str.get s (end' - 1L) <= 32L do
                end' <- end' - 1L
            Str.sub s 0L end'
        @>

        define "__method_str_startsWith" <@ fun (str: int64) (prefix: int64) ->
            let s = Str.open_ str
            let p = Str.open_ prefix
            if Str.find s p 0L = 0L then 5L else 4L
        @>

        define "__method_str_endsWith" <@ fun (str: int64) (suffix: int64) ->
            let s = Str.open_ str
            let sf = Str.open_ suffix
            let len = Str.length s
            let suffixLen = Str.length sf
            let offset = len - suffixLen
            if Str.find s sf offset = offset then 5L else 4L
        @>

        define "__method_str_includes" <@ fun (str: int64) (search: int64) ->
            let s = Str.open_ str
            let sr = Str.open_ search
            if Str.find s sr 0L >= 0L then 5L else 4L
        @>

        define "__method_str_repeat" <@ fun (str: int64) (count: int64) ->
            let s = Str.open_ str
            let len = Str.length s
            let n = decodeSmi count
            let newLen = len * n
            let newStr = Str.create newLen
            for rep = 0 to int n - 1 do
                Str.copy newStr (int64 rep * len) s 0L len
            Str.finish newStr
        @>

        define "__method_str_padStart" <@ fun (str: int64) (targetLen: int64) (fillStr: int64) ->
            let s = Str.open_ str
            let f = Str.open_ fillStr
            let len = Str.length s
            let target = decodeSmi targetLen
            if target <= len then str
            else
                let fillLen = Str.length f
                let padLen = target - len
                let newStr = Str.create target
                let mutable i = 0L
                let mutable fi = 0L
                while i < padLen do
                    Str.set newStr i (Str.get f fi)
                    fi <- fi + 1L
                    if fi >= fillLen then fi <- 0L
                    i <- i + 1L
                Str.copy newStr padLen s 0L len
                Str.finish newStr
        @>

        define "__method_str_padEnd" <@ fun (str: int64) (targetLen: int64) (fillStr: int64) ->
            let s = Str.open_ str
            let f = Str.open_ fillStr
            let len = Str.length s
            let target = decodeSmi targetLen
            if target <= len then str
            else
                let fillLen = Str.length f
                let padLen = target - len
                let newStr = Str.create target
                Str.copy newStr 0L s 0L len
                let mutable j = 0L
                let mutable fi = 0L
                while j < padLen do
                    Str.set newStr (len + j) (Str.get f fi)
                    fi <- fi + 1L
                    if fi >= fillLen then fi <- 0L
                    j <- j + 1L
                Str.finish newStr
        @>

        define "__method_str_replace" <@ fun (str: int64) (search: int64) (replacement: int64) ->
            let s = Str.open_ str
            let sr = Str.open_ search
            let r = Str.open_ replacement
            let len = Str.length s
            let searchLen = Str.length sr
            let replLen = Str.length r
            let foundAt = Str.find s sr 0L
            if foundAt = -1L then
                Str.sub s 0L len
            else
                let newLen = len - searchLen + replLen
                let newStr = Str.create newLen
                Str.copy newStr 0L s 0L foundAt
                Str.copy newStr foundAt r 0L replLen
                let afterStart = foundAt + searchLen
                Str.copy newStr (foundAt + replLen) s afterStart (len - afterStart)
                Str.finish newStr
        @>

        define "__method_str_split" <@ fun (str: int64) (sep: int64) ->
            let s = Str.open_ str
            let sp = Str.open_ sep
            let len = Str.length s
            let sepLen = Str.length sp
            if sepLen = 0L then
                // Split into individual characters
                // Reserve array space first (8 header + len*4 elements, aligned to 8)
                let newArr = Arr.create len
                let totalBytes = 8L + len * 4L
                let aligned = (totalBytes + 7L) &&& -8L
                allocPtrSet (newArr + aligned) |> ignore
                for i = 0 to int len - 1 do
                    Arr.set newArr (int64 i) (Str.char (Str.get s (int64 i)))
                // Return array offset (already space-reserved)
                newArr - heapBase()
            else
                // Count occurrences first
                let mutable count = 1L
                let mutable pos = 0L
                let mutable counting = 1L
                while counting = 1L do
                    let idx = Str.find s sp pos
                    if idx = -1L then counting <- 0L
                    else
                        count <- count + 1L
                        pos <- idx + sepLen
                // Allocate array and reserve space for elements
                let newArr = Arr.create count
                let totalBytes = 8L + count * 4L
                let aligned = (totalBytes + 7L) &&& -8L
                allocPtrSet (newArr + aligned) |> ignore
                // Now split and store substrings (alloc ptr is past the array)
                let mutable segStart = 0L
                let mutable arrIdx = 0L
                let mutable splitting = 1L
                while splitting = 1L do
                    let idx = Str.find s sp segStart
                    if idx = -1L then splitting <- 0L
                    else
                        Arr.set newArr arrIdx (Str.sub s segStart (idx - segStart))
                        arrIdx <- arrIdx + 1L
                        segStart <- idx + sepLen
                // Last segment
                Arr.set newArr arrIdx (Str.sub s segStart (len - segStart))
                // Return array offset (space already reserved)
                newArr - heapBase()
        @>

        // String equality: compare byte-by-byte, return tagged bool
        define "__str_eq" <@ fun (a: int64) (b: int64) ->
            let sa = Str.open_ a
            let sb = Str.open_ b
            let lenA = Str.length sa
            let lenB = Str.length sb
            if lenA <> lenB then 4L
            else
                let mutable equal = 1L
                let mutable i = 0L
                while i < lenA do
                    if Str.get sa i <> Str.get sb i then equal <- 0L
                    i <- i + 1L
                if equal = 1L then 5L else 4L
        @>

        // String concatenation
        define "__str_concat" <@ fun (a: int64) (b: int64) ->
            let sa = Str.open_ a
            let sb = Str.open_ b
            let lenA = Str.length sa
            let lenB = Str.length sb
            let newStr = Str.create (lenA + lenB)
            Str.copy newStr 0L sa 0L lenA
            Str.copy newStr lenA sb 0L lenB
            Str.finish newStr
        @>

        // =========================================================================
        // toString: Smi integer to string conversion
        // =========================================================================

        define "__smi_to_string" <@ fun (value: int64) ->
            let num = decodeSmi value
            let isNeg = num < 0L
            let mutable n = if isNeg then -num else num
            let mutable digitCount = 0L
            let mutable tmp = n
            if tmp = 0L then digitCount <- 1L
            else
                while tmp > 0L do
                    digitCount <- digitCount + 1L
                    tmp <- tmp / 10L
            let strLen = if isNeg then digitCount + 1L else digitCount
            let newStr = Str.create strLen
            let mutable pos = strLen - 1L
            if n = 0L then
                Str.set newStr 0L 48L  // '0'
            else
                while n > 0L do
                    Str.set newStr pos (n % 10L + 48L)
                    n <- n / 10L
                    pos <- pos - 1L
            if isNeg then Str.set newStr 0L 45L  // '-'
            Str.finish newStr
        @>

        // String.fromCharCode: create 1-char string from Smi char code
        define "__str_fromCharCode" <@ fun (code: int64) ->
            Str.char (decodeSmi code)
        @>

        // Convert non-Smi values to string representation
        define "__to_string" <@ fun (value: int64) ->
            if value = 5L then Str.literal "true"
            elif value = 4L then Str.literal "false"
            elif value = 2L then Str.literal "null"
            elif value = 3L then Str.literal "undefined"
            else value  // heap string pass-through
        @>

        // Array.flat: flatten one level of nested arrays
        define "__method_arr_flat" <@ fun (arr: int64) ->
            let a = Arr.open_ arr
            let len = Arr.length a
            // First pass: count total elements
            let mutable totalLen = 0L
            let mutable i = 0L
            while i < len do
                let elem = Arr.get a i
                let elemTag = elem &&& 7L
                if elemTag = 0L && elem <> 0L then
                    let heapTag = load8i (toAbsolute elem)
                    if heapTag = 4L then
                        totalLen <- totalLen + Arr.length (Arr.open_ elem)
                    else
                        totalLen <- totalLen + 1L
                else
                    totalLen <- totalLen + 1L
                i <- i + 1L
            // Allocate result and copy
            let newArr = Arr.create totalLen
            let mutable writeIdx = 0L
            let mutable j = 0L
            while j < len do
                let elem = Arr.get a j
                let elemTag = elem &&& 7L
                if elemTag = 0L && elem <> 0L then
                    let heapTag = load8i (toAbsolute elem)
                    if heapTag = 4L then
                        let inner = Arr.open_ elem
                        let innerLen = Arr.length inner
                        let mutable k = 0L
                        while k < innerLen do
                            Arr.set newArr writeIdx (Arr.get inner k)
                            writeIdx <- writeIdx + 1L
                            k <- k + 1L
                    else
                        Arr.set newArr writeIdx elem
                        writeIdx <- writeIdx + 1L
                else
                    Arr.set newArr writeIdx elem
                    writeIdx <- writeIdx + 1L
                j <- j + 1L
            Arr.finish newArr
        @>

        // =========================================================================
        // Number check builtins (Round 4)
        // =========================================================================

        define "__number_isNaN" <@ fun (x: int64) ->
            let tag = x &&& 7L
            if tag = 1L then 4L  // Smi is never NaN -> false
            elif tag = 0L && x <> 0L then
                let absX = toAbsolute x
                let heapTag = load8i absX
                if heapTag = 0L then  // HeapNumber
                    let bits = Num.bits absX
                    let exp = (bits >>> 52) &&& 0x7FFL
                    let man = bits &&& 0x000FFFFFFFFFFFFFL
                    if exp = 0x7FFL && man <> 0L then 5L else 4L  // true/false
                else 4L
            else 4L
        @>

        define "__number_isFinite" <@ fun (x: int64) ->
            let tag = x &&& 7L
            if tag = 1L then 5L  // Smi is always finite -> true
            elif tag = 0L && x <> 0L then
                let absX = toAbsolute x
                let heapTag = load8i absX
                if heapTag = 0L then  // HeapNumber
                    let bits = Num.bits absX
                    let exp = (bits >>> 52) &&& 0x7FFL
                    if exp = 0x7FFL then 4L else 5L  // infinity/NaN -> false, else true
                else 4L
            else 4L
        @>

        define "__number_isInteger" <@ fun (x: int64) ->
            let tag = x &&& 7L
            if tag = 1L then 5L  // Smi is always integer -> true
            elif tag = 0L && x <> 0L then
                let absX = toAbsolute x
                let heapTag = load8i absX
                if heapTag = 0L then  // HeapNumber
                    let bits = Num.bits absX
                    let exp = (bits >>> 52) &&& 0x7FFL
                    let man = bits &&& 0x000FFFFFFFFFFFFFL
                    if exp = 0x7FFL then 4L  // NaN/Infinity -> false
                    else
                        // Check if float has no fractional bits using pure integer ops
                        // Biased exponent: exp - 1023. If >= 52, all mantissa bits are integer part
                        // If < 0, the number is < 1 (except 0) -> not integer (but ±0 handled by exponent check)
                        let unbiased = exp - 1023L
                        if unbiased >= 52L then 5L  // large enough that no fractional bits exist
                        elif unbiased < 0L then
                            // |value| < 1, only integer if ±0 (which has exp=0, man=0)
                            if exp = 0L && man = 0L then 5L else 4L
                        else
                            // Check if fractional mantissa bits are zero
                            let fracBits = 52L - unbiased
                            let fracMask = (1L <<< int fracBits) - 1L
                            if (man &&& fracMask) = 0L then 5L else 4L
                else 4L
            else 4L
        @>

        // parseInt: parse string to integer, return as Smi
        define "__parseInt" <@ fun (str: int64) ->
            let tag = str &&& 7L
            if tag = 1L then str  // already Smi
            elif tag = 0L && str <> 0L then
                let s = Str.open_ str
                let len = Str.length s
                let mutable result = 0L
                let mutable i = 0L
                let mutable neg = 0L
                if len > 0L then
                    if Str.get s 0L = 45L then  // '-'
                        neg <- 1L
                        i <- 1L
                let mutable valid = 0L
                while i < len do
                    let c = Str.get s i
                    if c >= 48L && c <= 57L then
                        result <- result * 10L + (c - 48L)
                        valid <- 1L
                    else
                        i <- len
                    i <- i + 1L
                if valid = 1L then
                    mkSmi (if neg = 1L then -result else result)
                else 3L  // undefined (NaN approx)
            else 3L
        @>

        // Number: convert value to number (identity for Smi)
        define "__to_number" <@ fun (value: int64) ->
            let tag = value &&& 7L
            if tag = 1L then value  // Already Smi
            else 1L  // return 0 as Smi for non-numeric
        @>

        printfn "Compiled %d builtins" builtinsByName.Count
        initialized <- true

/// Register a pre-compiled builtin by address (for builtins compiled outside the registry)
let registerByAddress (name: string) (address: int64) (paramCount: int) =
    let builtin = { Name = name; Address = address; ParamCount = paramCount; MethodInfo = None }
    builtinsByName <- Map.add name builtin builtinsByName
    printfn "  registered %s(%d params) @ 0x%X" name paramCount address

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
