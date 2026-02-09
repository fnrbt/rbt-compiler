/// Built-in functions for JavaScript runtime
/// Includes both F# functions and quotation-compiled intrinsics
module Js.Runtime.Builtins

open System
open System.Collections.Generic
open System.Runtime.InteropServices
open Microsoft.FSharp.Quotations
open Microsoft.FSharp.Quotations.Patterns
open Microsoft.FSharp.Quotations.DerivedPatterns
open Microsoft.FSharp.Reflection
open Js.IR.Types
open Js.Value.Tagged
module JsTypes = Js.Value.JsTypes
open Js.Object.JsObject
open Js.Runtime.Context
open Js.Runtime.Heap
open Js.Runtime.Promise
open Js.Runtime.Microtask
open Js.QuoteLang.TypedPtr

/// Alias for HighLang to avoid conflicts with Quotations.Expr
module HL = Js.IR.HighLang

/// Use consolidated quotation compiler
module QLang = Js.QuoteLang.Compile

/// Markers module
module QMarkers = Js.QuoteLang.QuoteLang

// ============================================================================
// Global Object (globalThis)
// ============================================================================

/// Address of the global object (globalThis)
/// This is set once during prelude loading and holds Array, Math, Promise, etc.
let mutable private globalThisAddress: int64 = 0L

/// Initialize the global object (must be called after heap is initialized)
let initGlobalThis () : int64 =
    if globalThisAddress = 0L then
        let objPtr = allocObject()
        // With 3-bit tagging, heap pointers have tag=000 (no tagging needed)
        globalThisAddress <- int64 objPtr
        printfn "  globalThis allocated at 0x%X" globalThisAddress
    globalThisAddress

/// Get the global object address
let getGlobalThis () : int64 = globalThisAddress

/// Set a property on globalThis (called from F# during prelude setup)
let setGlobalProperty (name: string) (value: int64) : unit =
    if globalThisAddress <> 0L then
        let objPtr = nativeint globalThisAddress
        setProperty objPtr name (JsValue.FromBits(value)) |> ignore

/// Get a property from globalThis (called from F# for global lookup)
let getGlobalProperty (name: string) : int64 =
    if globalThisAddress <> 0L then
        let objPtr = nativeint globalThisAddress
        (getProperty objPtr name).Bits
    else
        Tag.Undefined

// ============================================================================
// Global Store (for compiler access to prelude globals)
// ============================================================================

/// Fast map-based global store for compiler
/// Maps global name -> 64-bit tagged value
let mutable private globalStore : Map<string, int64> = Map.empty

/// Store a global value (called during prelude loading)
let setGlobal (name: string) (value: int64) : unit =
    globalStore <- Map.add name value globalStore

/// Get a global value (returns None if not found)
let tryGetGlobal (name: string) : int64 option =
    Map.tryFind name globalStore

/// Check if a global exists
let hasGlobal (name: string) : bool =
    Map.containsKey name globalStore

/// Get all global names
let getGlobalNames () : string list =
    globalStore |> Map.toList |> List.map fst

// Shadow int64 versions with JsValue versions for convenience
let inline toNumber (v: JsValue) : float = Js.Value.Tagged.toNumber v.Bits
let inline toBool (v: JsValue) : bool = Js.Value.Tagged.toBool v.Bits
let inline toInt32 (v: JsValue) : int32 = Js.Value.Tagged.toInt32 v.Bits

/// Convert JsValue to display string
let rec valueToString (v: JsValue) : string =
    if v.IsDouble then
        let d = v.AsDouble
        if d = Math.Floor(d) && Math.Abs(d) < 1e15 then
            sprintf "%.0f" d
        else
            sprintf "%g" d
    elif v.IsInt32 then
        sprintf "%d" (v.ToInt32())
    elif v.IsArray then
        // JsArray format: [tag:4][length:4][elem0:4]...
        let ptr = nativeint v.Bits
        let length = Marshal.ReadInt32(ptr + 4n)
        let elems = [|
            for i in 0 .. length - 1 do
                let compressed = Marshal.ReadInt32(ptr + 8n + nativeint (i * 4))
                // Sign-extend compressed 32-bit value to 64-bit
                let extended = int64 compressed
                let elemValue = JsValue.FromBits(extended)
                valueToString elemValue
        |]
        String.concat "," elems
    elif v.IsFunction then
        "function"
    elif v.IsObject then
        let objRef = JsObjectRef(v.ToPointer())
        objRef.ToString()
    elif v.IsString then
        readString (v.ToPointer())
    elif v.IsNull then
        "null"
    elif v.IsUndefined then
        "undefined"
    elif v.IsBool then
        if v.ToBool() then "true" else "false"
    else
        sprintf "[unknown %016X]" v.Bits

/// console.log implementation
let consoleLog (args: JsValue[]) : JsValue =
    let output =
        args
        |> Array.map valueToString
        |> String.concat " "
    printfn "%s" output
    Undefined()

/// typeof implementation
let typeOf (v: JsValue) : JsValue =
    let typeName =
        if v.IsDouble || v.IsInt32 then "number"
        elif v.IsString then "string"
        elif v.IsBool then "boolean"
        elif v.IsNull then "object"  // Historical quirk
        elif v.IsUndefined then "undefined"
        elif v.IsObject then "object"
        else "unknown"
    allocStringValue typeName

/// Create a new object with optional properties
let createObject (props: (string * JsValue)[]) : JsValue =
    let objPtr = allocObject()
    for (name, value) in props do
        setProperty objPtr name value |> ignore
    ofObject objPtr

/// Get property from value (works on objects)
let getPropertyValue (obj: JsValue) (prop: string) : JsValue =
    if obj.IsObject then
        getProperty (obj.ToPointer()) prop
    else
        Undefined()

/// Set property on value (works on objects)
let setPropertyValue (obj: JsValue) (prop: string) (value: JsValue) : JsValue =
    if obj.IsObject then
        setProperty (obj.ToPointer()) prop value |> ignore
        value
    else
        Undefined()

/// Math.floor
let mathFloor (v: JsValue) : JsValue =
    ofDouble (Math.Floor(toNumber v))

/// Math.ceil
let mathCeil (v: JsValue) : JsValue =
    ofDouble (Math.Ceiling(toNumber v))

/// Math.round
let mathRound (v: JsValue) : JsValue =
    ofDouble (Math.Round(toNumber v))

/// Math.abs
let mathAbs (v: JsValue) : JsValue =
    ofDouble (Math.Abs(toNumber v))

/// Math.sqrt
let mathSqrt (v: JsValue) : JsValue =
    ofDouble (Math.Sqrt(toNumber v))

/// Math.random
let random = Random()
let mathRandom () : JsValue =
    ofDouble (random.NextDouble())

/// parseInt
let parseInt (v: JsValue) : JsValue =
    let s = valueToString v
    match Int32.TryParse(s) with
    | true, n -> ofInt32 n
    | false, _ -> ofDouble Double.NaN

/// parseFloat
let parseFloat (v: JsValue) : JsValue =
    let s = valueToString v
    match Double.TryParse(s) with
    | true, n -> ofDouble n
    | false, _ -> ofDouble Double.NaN

/// isNaN
let isNaN (v: JsValue) : JsValue =
    ofBool (Double.IsNaN(toNumber v))

/// isFinite
let isFinite (v: JsValue) : JsValue =
    let n = toNumber v
    ofBool (not (Double.IsNaN(n) || Double.IsInfinity(n)))

/// JavaScript operators
module Ops =
    /// Addition
    let add (a: JsValue) (b: JsValue) : JsValue =
        // Type coercion: if either operand is string, concatenate
        if a.IsString || b.IsString then
            allocStringValue (valueToString a + valueToString b)
        else
            ofDouble (toNumber a + toNumber b)

    /// Subtraction
    let sub (a: JsValue) (b: JsValue) : JsValue =
        ofDouble (toNumber a - toNumber b)

    /// Multiplication
    let mul (a: JsValue) (b: JsValue) : JsValue =
        ofDouble (toNumber a * toNumber b)

    /// Division
    let div (a: JsValue) (b: JsValue) : JsValue =
        ofDouble (toNumber a / toNumber b)

    /// Modulo
    let modulo (a: JsValue) (b: JsValue) : JsValue =
        ofDouble (toNumber a % toNumber b)

    /// Less than
    let lessThan (a: JsValue) (b: JsValue) : JsValue =
        ofBool (toNumber a < toNumber b)

    /// Less than or equal
    let lessEqual (a: JsValue) (b: JsValue) : JsValue =
        ofBool (toNumber a <= toNumber b)

    /// Greater than
    let greaterThan (a: JsValue) (b: JsValue) : JsValue =
        ofBool (toNumber a > toNumber b)

    /// Greater than or equal
    let greaterEqual (a: JsValue) (b: JsValue) : JsValue =
        ofBool (toNumber a >= toNumber b)

    /// Loose equality (==)
    let equal (a: JsValue) (b: JsValue) : JsValue =
        // Simplified: just compare bits for now
        ofBool (a.Bits = b.Bits)

    /// Strict equality (===)
    let strictEqual (a: JsValue) (b: JsValue) : JsValue =
        ofBool (a.Bits = b.Bits)

    /// Negation
    let negate (a: JsValue) : JsValue =
        ofDouble (-(toNumber a))

    /// Logical NOT
    let notOp (a: JsValue) : JsValue =
        ofBool (not a.IsTruthy)

/// Built-in function IDs (plain integers for JIT compatibility)
type BuiltinId =
    // Global functions
    | ConsoleLog = 0
    | TypeOf = 1
    | MathFloor = 2
    | MathCeil = 3
    | MathRound = 4
    | MathAbs = 5
    | MathSqrt = 6
    | MathRandom = 7
    | ParseInt = 8
    | ParseFloat = 9
    | IsNaN = 10
    | IsFinite = 11

    // Array methods
    | ArrayPush = 12
    | ArrayPop = 13
    | ArrayShift = 14
    | ArrayUnshift = 15
    | ArrayIndexOf = 16
    | ArrayIncludes = 17
    | ArrayJoin = 18
    | ArraySlice = 19
    | ArrayReverse = 20
    | ArrayIsArray = 21

    // Array higher-order methods
    | ArrayForEach = 22
    | ArrayMap = 23
    | ArrayFilter = 24
    | ArrayReduce = 25
    | ArrayFind = 26
    | ArrayFindIndex = 27
    | ArraySome = 28
    | ArrayEvery = 29

    // String methods
    | StringCharAt = 30
    | StringCharCodeAt = 31
    | StringSubstring = 32
    | StringSubstr = 33
    | StringSlice = 34
    | StringIndexOf = 35
    | StringLastIndexOf = 36
    | StringSplit = 37
    | StringReplace = 38
    | StringToUpperCase = 39
    | StringToLowerCase = 40
    | StringTrim = 41
    | StringTrimStart = 42
    | StringTrimEnd = 43
    | StringStartsWith = 44
    | StringEndsWith = 45
    | StringRepeat = 46
    | StringPadStart = 47
    | StringPadEnd = 48

    // Global Object constructor methods
    | ObjectKeys = 50
    | ObjectValues = 51
    | ObjectEntries = 52
    | ObjectAssign = 53
    | ObjectCreate = 54

    // Object.prototype methods (instance methods)
    | ObjectHasOwnProperty = 60
    | ObjectToString = 61

// ===== Array Methods =====

/// Check if an object is array-like (has numeric length property)
let isArrayLike (objPtr: nativeint) : bool =
    let lengthProp = getProperty objPtr "length"
    lengthProp.IsInt32 || lengthProp.IsDouble

/// Get array length
let getArrayLength (objPtr: nativeint) : int =
    let lengthProp = getProperty objPtr "length"
    if lengthProp.IsInt32 then lengthProp.ToInt32()
    elif lengthProp.IsDouble then int (lengthProp.AsDouble)
    else 0

/// Set array length
let setArrayLength (objPtr: nativeint) (length: int) : unit =
    setProperty objPtr "length" (ofInt32 length) |> ignore

/// Array.prototype.push - add elements to end
let arrayPush (thisObj: JsValue) (args: JsValue[]) : JsValue =
    if not thisObj.IsObject then Undefined()
    else
        let objPtr = thisObj.ToPointer()
        let len = getArrayLength objPtr
        let mutable newLen = len
        for arg in args do
            setProperty objPtr (string newLen) arg |> ignore
            newLen <- newLen + 1
        setArrayLength objPtr newLen
        ofInt32 newLen

/// Array.prototype.pop - remove and return last element
let arrayPop (thisObj: JsValue) (args: JsValue[]) : JsValue =
    if not thisObj.IsObject then Undefined()
    else
        let objPtr = thisObj.ToPointer()
        let len = getArrayLength objPtr
        if len = 0 then
            Undefined()
        else
            let lastIdx = len - 1
            let lastVal = getProperty objPtr (string lastIdx)
            setProperty objPtr (string lastIdx) (Undefined()) |> ignore
            setArrayLength objPtr lastIdx
            lastVal

/// Array.prototype.shift - remove and return first element
let arrayShift (thisObj: JsValue) (args: JsValue[]) : JsValue =
    if not thisObj.IsObject then Undefined()
    else
        let objPtr = thisObj.ToPointer()
        let len = getArrayLength objPtr
        if len = 0 then
            Undefined()
        else
            let firstVal = getProperty objPtr "0"
            // Shift all elements down
            for i in 1 .. len - 1 do
                let val' = getProperty objPtr (string i)
                setProperty objPtr (string (i - 1)) val' |> ignore
            setProperty objPtr (string (len - 1)) (Undefined()) |> ignore
            setArrayLength objPtr (len - 1)
            firstVal

/// Array.prototype.unshift - add elements to beginning
let arrayUnshift (thisObj: JsValue) (args: JsValue[]) : JsValue =
    if not thisObj.IsObject then Undefined()
    else
        let objPtr = thisObj.ToPointer()
        let len = getArrayLength objPtr
        let argsLen = args.Length
        if argsLen = 0 then
            ofInt32 len
        else
            // Shift existing elements up
            for i in len - 1 .. -1 .. 0 do
                let val' = getProperty objPtr (string i)
                setProperty objPtr (string (i + argsLen)) val' |> ignore
            // Insert new elements at beginning
            for i in 0 .. argsLen - 1 do
                setProperty objPtr (string i) args.[i] |> ignore
            let newLen = len + argsLen
            setArrayLength objPtr newLen
            ofInt32 newLen

/// Array.prototype.indexOf - find first index of element
let arrayIndexOf (thisObj: JsValue) (args: JsValue[]) : JsValue =
    if not thisObj.IsObject then
        ofInt32 -1
    else
        let objPtr = thisObj.ToPointer()
        let len = getArrayLength objPtr
        if args.Length = 0 then
            ofInt32 -1
        else
            let searchElement = args.[0]
            let mutable fromIndex = if args.Length > 1 then int (toNumber args.[1]) else 0
            if fromIndex < 0 then fromIndex <- max 0 (len + fromIndex)
            let mutable found = false
            let mutable result = -1
            for i in fromIndex .. len - 1 do
                if not found then
                    let elem = getProperty objPtr (string i)
                    let isEqual = Ops.strictEqual elem searchElement |> fun v -> v.ToBool()
                    if isEqual then
                        found <- true
                        result <- i
            ofInt32 result

/// Array.prototype.includes - check if array contains element
let arrayIncludes (thisObj: JsValue) (args: JsValue[]) : JsValue =
    if not thisObj.IsObject then ofBool false
    else
        let objPtr = thisObj.ToPointer()
        let len = getArrayLength objPtr
        if args.Length = 0 then
            ofBool false
        else
            let searchElement = args.[0]
            let mutable fromIndex = if args.Length > 1 then int (toNumber args.[1]) else 0
            if fromIndex < 0 then fromIndex <- max 0 (len + fromIndex)
            let mutable found = false
            for i in fromIndex .. len - 1 do
                if not found then
                    let elem = getProperty objPtr (string i)
                    // includes uses SameValueZero (treats NaN as equal to NaN)
                    let isEqual = Ops.strictEqual elem searchElement |> fun v -> v.ToBool()
                    let isBothNaN = searchElement.IsDouble && elem.IsDouble &&
                                    Double.IsNaN(searchElement.AsDouble) && Double.IsNaN(elem.AsDouble)
                    if isEqual || isBothNaN then
                        found <- true
            ofBool found

/// Array.prototype.join - join elements into string
let arrayJoin (thisObj: JsValue) (args: JsValue[]) : JsValue =
    if not thisObj.IsObject then allocStringValue ""
    else
        let objPtr = thisObj.ToPointer()
        let len = getArrayLength objPtr
        let separator = if args.Length > 0 then valueToString args.[0] else ","
        let mutable parts = []
        for i in 0 .. len - 1 do
            let elem = getProperty objPtr (string i)
            let str =
                if elem.IsNull || elem.IsUndefined then ""
                else valueToString elem
            parts <- str :: parts
        let result = parts |> List.rev |> String.concat separator
        allocStringValue result

/// Array.prototype.slice - extract portion of array
let arraySlice (thisObj: JsValue) (args: JsValue[]) : JsValue =
    if not thisObj.IsObject then allocObject() |> ofObject
    else
        let objPtr = thisObj.ToPointer()
        let len = getArrayLength objPtr
        let start = if args.Length > 0 then int (toNumber args.[0]) else 0
        let end' = if args.Length > 1 then int (toNumber args.[1]) else len

        let mutable actualStart = if start < 0 then max 0 (len + start) else min start len
        let mutable actualEnd = if end' < 0 then max 0 (len + end') else min end' len

        let newArrPtr = allocObject()
        let mutable newIdx = 0
        for i in actualStart .. actualEnd - 1 do
            let elem = getProperty objPtr (string i)
            setProperty newArrPtr (string newIdx) elem |> ignore
            newIdx <- newIdx + 1
        setArrayLength newArrPtr newIdx
        ofObject newArrPtr

/// Array.prototype.reverse - reverse array in place
let arrayReverse (thisObj: JsValue) (args: JsValue[]) : JsValue =
    if not thisObj.IsObject then thisObj
    else
        let objPtr = thisObj.ToPointer()
        let len = getArrayLength objPtr
        let mutable lower = 0
        let upper = len - 1
        while lower < upper - lower do
            let lowerVal = getProperty objPtr (string lower)
            let upperIdx = upper - lower
            let upperVal = getProperty objPtr (string upperIdx)
            setProperty objPtr (string lower) upperVal |> ignore
            setProperty objPtr (string upperIdx) lowerVal |> ignore
            lower <- lower + 1
        thisObj

/// Array.isArray - check if value is an array
let arrayIsArray (args: JsValue[]) : JsValue =
    if args.Length = 0 then ofBool false
    else
        let val' = args.[0]
        if not val'.IsObject then ofBool false
        else
            let objPtr = val'.ToPointer()
            ofBool (isArrayLike objPtr)

// ===== String Methods =====

/// String.prototype.charAt - get character at index
let stringCharAt (thisObj: JsValue) (args: JsValue[]) : JsValue =
    let str = valueToString thisObj
    let index = if args.Length > 0 then int (toNumber args.[0]) else 0
    if index < 0 || index >= str.Length then
        allocStringValue ""
    else
        allocStringValue (string str.[index])

/// String.prototype.charCodeAt - get character code at index
let stringCharCodeAt (thisObj: JsValue) (args: JsValue[]) : JsValue =
    let str = valueToString thisObj
    let index = if args.Length > 0 then int (toNumber args.[0]) else 0
    if index < 0 || index >= str.Length then
        ofDouble Double.NaN
    else
        ofDouble (float (int str.[index]))

/// String.prototype.substring - extract substring
let stringSubstring (thisObj: JsValue) (args: JsValue[]) : JsValue =
    let str = valueToString thisObj
    let len = str.Length
    let start = if args.Length > 0 then int (toNumber args.[0]) else 0
    let end' = if args.Length > 1 then int (toNumber args.[1]) else len

    let start' = max 0 (min start len)
    let end'' = max 0 (min end' len)
    let finalStart = min start' end''
    let finalEnd = max start' end''

    allocStringValue (str.Substring(finalStart, finalEnd - finalStart))

/// String.prototype.substr - extract substring (legacy)
let stringSubstr (thisObj: JsValue) (args: JsValue[]) : JsValue =
    let str = valueToString thisObj
    let len = str.Length
    let start = if args.Length > 0 then int (toNumber args.[0]) else 0
    let length = if args.Length > 1 then int (toNumber args.[1]) else len

    let start' = if start < 0 then max 0 (len + start) else start
    if start' >= len || length <= 0 then
        allocStringValue ""
    else
        let actualLen = min length (len - start')
        allocStringValue (str.Substring(start', actualLen))

/// String.prototype.slice - extract slice
let stringSlice (thisObj: JsValue) (args: JsValue[]) : JsValue =
    let str = valueToString thisObj
    let len = str.Length
    let start = if args.Length > 0 then int (toNumber args.[0]) else 0
    let end' = if args.Length > 1 then int (toNumber args.[1]) else len

    let start' = if start < 0 then max 0 (len + start) else min start len
    let end'' = if end' < 0 then max 0 (len + end') else min end' len

    if start' >= end'' then
        allocStringValue ""
    else
        allocStringValue (str.Substring(start', end'' - start'))

/// String.prototype.indexOf - find substring
let stringIndexOf (thisObj: JsValue) (args: JsValue[]) : JsValue =
    let str = valueToString thisObj
    let searchStr = if args.Length > 0 then valueToString args.[0] else ""
    let fromIndex = if args.Length > 1 then int (toNumber args.[1]) else 0
    let fromIndex' = max 0 fromIndex

    try
        let idx = str.IndexOf(searchStr, fromIndex')
        ofInt32 idx
    with _ ->
        ofInt32 -1

/// String.prototype.lastIndexOf - find last occurrence
let stringLastIndexOf (thisObj: JsValue) (args: JsValue[]) : JsValue =
    let str = valueToString thisObj
    let searchStr = if args.Length > 0 then valueToString args.[0] else ""
    let fromIndex = if args.Length > 1 then int (toNumber args.[1]) else str.Length
    let fromIndex' = min fromIndex str.Length

    try
        let idx = str.LastIndexOf(searchStr, fromIndex')
        ofInt32 idx
    with _ ->
        ofInt32 -1

/// String.prototype.split - split into array
let stringSplit (thisObj: JsValue) (args: JsValue[]) : JsValue =
    let str = valueToString thisObj
    let separator = if args.Length > 0 then valueToString args.[0] else ""
    let limit = if args.Length > 1 then Some (int (toNumber args.[1])) else None

    let parts =
        if separator = "" then
            // Split into individual characters
            str.ToCharArray() |> Array.map string
        else
            str.Split([| separator |], StringSplitOptions.None)

    let finalParts =
        match limit with
        | Some n when n >= 0 -> Array.take (min n parts.Length) parts
        | _ -> parts

    let arrPtr = allocObject()
    for i, part in Array.indexed finalParts do
        setProperty arrPtr (string i) (allocStringValue part) |> ignore
    setArrayLength arrPtr finalParts.Length
    ofObject arrPtr

/// String.prototype.replace - replace first occurrence
let stringReplace (thisObj: JsValue) (args: JsValue[]) : JsValue =
    let str = valueToString thisObj
    let searchStr = if args.Length > 0 then valueToString args.[0] else ""
    let replaceStr = if args.Length > 1 then valueToString args.[1] else ""

    // Simple string replacement (first occurrence only)
    let idx = str.IndexOf(searchStr)
    let result =
        if idx >= 0 then
            str.Substring(0, idx) + replaceStr + str.Substring(idx + searchStr.Length)
        else
            str
    allocStringValue result

/// String.prototype.toUpperCase
let stringToUpperCase (thisObj: JsValue) (args: JsValue[]) : JsValue =
    let str = valueToString thisObj
    allocStringValue (str.ToUpperInvariant())

/// String.prototype.toLowerCase
let stringToLowerCase (thisObj: JsValue) (args: JsValue[]) : JsValue =
    let str = valueToString thisObj
    allocStringValue (str.ToLowerInvariant())

/// String.prototype.trim - remove whitespace from both ends
let stringTrim (thisObj: JsValue) (args: JsValue[]) : JsValue =
    let str = valueToString thisObj
    allocStringValue (str.Trim())

/// String.prototype.trimStart - remove whitespace from start
let stringTrimStart (thisObj: JsValue) (args: JsValue[]) : JsValue =
    let str = valueToString thisObj
    allocStringValue (str.TrimStart())

/// String.prototype.trimEnd - remove whitespace from end
let stringTrimEnd (thisObj: JsValue) (args: JsValue[]) : JsValue =
    let str = valueToString thisObj
    allocStringValue (str.TrimEnd())

/// String.prototype.startsWith
let stringStartsWith (thisObj: JsValue) (args: JsValue[]) : JsValue =
    let str = valueToString thisObj
    let searchStr = if args.Length > 0 then valueToString args.[0] else ""
    let position = if args.Length > 1 then int (toNumber args.[1]) else 0

    if position < 0 || position >= str.Length then
        ofBool false
    else
        ofBool (str.Substring(position).StartsWith(searchStr))

/// String.prototype.endsWith
let stringEndsWith (thisObj: JsValue) (args: JsValue[]) : JsValue =
    let str = valueToString thisObj
    let searchStr = if args.Length > 0 then valueToString args.[0] else ""
    let endPos = if args.Length > 1 then int (toNumber args.[1]) else str.Length
    let endPos' = min endPos str.Length

    if endPos' < searchStr.Length then
        ofBool false
    else
        ofBool (str.Substring(0, endPos').EndsWith(searchStr))

/// String.prototype.repeat
let stringRepeat (thisObj: JsValue) (args: JsValue[]) : JsValue =
    let str = valueToString thisObj
    let count = if args.Length > 0 then int (toNumber args.[0]) else 0

    if count < 0 || count = Int32.MaxValue then
        ofDouble Double.NaN  // RangeError in real JS
    elif count = 0 then
        allocStringValue ""
    else
        let sb = System.Text.StringBuilder(str.Length * count)
        for _ in 1..count do
            sb.Append(str) |> ignore
        allocStringValue (sb.ToString())

/// String.prototype.padStart
let stringPadStart (thisObj: JsValue) (args: JsValue[]) : JsValue =
    let str = valueToString thisObj
    let targetLen = if args.Length > 0 then int (toNumber args.[0]) else 0
    let padStr = if args.Length > 1 then valueToString args.[1] else " "

    if targetLen <= str.Length || padStr = "" then
        allocStringValue str
    else
        let padLen = targetLen - str.Length
        let mutable padding = ""
        while padding.Length < padLen do
            padding <- padding + padStr
        padding <- padding.Substring(0, padLen)
        allocStringValue (padding + str)

/// String.prototype.padEnd
let stringPadEnd (thisObj: JsValue) (args: JsValue[]) : JsValue =
    let str = valueToString thisObj
    let targetLen = if args.Length > 0 then int (toNumber args.[0]) else 0
    let padStr = if args.Length > 1 then valueToString args.[1] else " "

    if targetLen <= str.Length || padStr = "" then
        allocStringValue str
    else
        let padLen = targetLen - str.Length
        let mutable padding = ""
        while padding.Length < padLen do
            padding <- padding + padStr
        padding <- padding.Substring(0, padLen)
        allocStringValue (str + padding)

// ===== Global Object Methods =====

/// Object.keys - return array of object's own enumerable property names
let objectKeys (args: JsValue[]) : JsValue =
    if args.Length = 0 then
        let arrPtr = allocObject()
        setArrayLength arrPtr 0
        ofObject arrPtr
    else
        let obj = args.[0]
        if not obj.IsObject then
            let arrPtr = allocObject()
            setArrayLength arrPtr 0
            ofObject arrPtr
        else
            let objPtr = obj.ToPointer()
            let shape = getShape objPtr
            match shape with
            | None ->
                let arrPtr = allocObject()
                setArrayLength arrPtr 0
                ofObject arrPtr
            | Some shp ->
                // Get all property names from the shape
                let keys = shp.PropertyMap.Keys |> Seq.toArray
                let arrPtr = allocObject()
                for i, key in Array.indexed keys do
                    setProperty arrPtr (string i) (allocStringValue key) |> ignore
                setArrayLength arrPtr keys.Length
                ofObject arrPtr

/// Object.values - return array of object's own enumerable property values
let objectValues (args: JsValue[]) : JsValue =
    if args.Length = 0 then
        let arrPtr = allocObject()
        setArrayLength arrPtr 0
        ofObject arrPtr
    else
        let obj = args.[0]
        if not obj.IsObject then
            let arrPtr = allocObject()
            setArrayLength arrPtr 0
            ofObject arrPtr
        else
            let objPtr = obj.ToPointer()
            let shape = getShape objPtr
            match shape with
            | None ->
                let arrPtr = allocObject()
                setArrayLength arrPtr 0
                ofObject arrPtr
            | Some shp ->
                let keys = shp.PropertyMap.Keys |> Seq.toArray
                let arrPtr = allocObject()
                for i, key in Array.indexed keys do
                    let value = getProperty objPtr key
                    setProperty arrPtr (string i) value |> ignore
                setArrayLength arrPtr keys.Length
                ofObject arrPtr

/// Object.entries - return array of object's own enumerable [key, value] pairs
let objectEntries (args: JsValue[]) : JsValue =
    if args.Length = 0 then
        let arrPtr = allocObject()
        setArrayLength arrPtr 0
        ofObject arrPtr
    else
        let obj = args.[0]
        if not obj.IsObject then
            let arrPtr = allocObject()
            setArrayLength arrPtr 0
            ofObject arrPtr
        else
            let objPtr = obj.ToPointer()
            let shape = getShape objPtr
            match shape with
            | None ->
                let arrPtr = allocObject()
                setArrayLength arrPtr 0
                ofObject arrPtr
            | Some shp ->
                let keys = shp.PropertyMap.Keys |> Seq.toArray
                let arrPtr = allocObject()
                for i, key in Array.indexed keys do
                    // Create [key, value] pair
                    let pairPtr = allocObject()
                    setProperty pairPtr "0" (allocStringValue key) |> ignore
                    setProperty pairPtr "1" (getProperty objPtr key) |> ignore
                    setArrayLength pairPtr 2
                    setProperty arrPtr (string i) (ofObject pairPtr) |> ignore
                setArrayLength arrPtr keys.Length
                ofObject arrPtr

/// Object.assign - copy properties from source objects to target
let objectAssign (args: JsValue[]) : JsValue =
    if args.Length = 0 then Undefined()
    else
        let target = args.[0]
        if not target.IsObject then target
        else
            let targetPtr = target.ToPointer()
            // Copy properties from each source
            for i in 1 .. args.Length - 1 do
                let source = args.[i]
                if source.IsObject then
                    let sourcePtr = source.ToPointer()
                    let shape = getShape sourcePtr
                    match shape with
                    | Some shp ->
                        let keys = shp.PropertyMap.Keys |> Seq.toList
                        for key in keys do
                            let value = getProperty sourcePtr key
                            setProperty targetPtr key value |> ignore
                    | None -> ()
            target

/// Object.create - create new object with specified prototype (simplified - no prototype support yet)
let objectCreate (args: JsValue[]) : JsValue =
    // For now, just create empty object (no prototype chain support)
    let objPtr = allocObject()
    ofObject objPtr

/// Object.prototype.hasOwnProperty - check if object has own property (not inherited)
/// thisObj: the object to check
/// args[0]: property name to check
let objectHasOwnProperty (thisObj: JsValue) (args: JsValue[]) : JsValue =
    if not thisObj.IsObject || args.Length < 1 then
        False()
    else
        let objPtr = thisObj.ToPointer()
        let propName =
            if args.[0].IsString then readString (args.[0].ToPointer())
            else args.[0].ToString()  // Coerce to string

        // Check if the property exists directly on this object (not prototype chain)
        // For now, use the existing getProperty which doesn't walk prototype chain
        // TODO: Implement true hasOwnProperty check with shape lookup
        let value = getProperty objPtr propName
        ofBool (not value.IsUndefined)

/// Object.prototype.toString - return string representation
/// Returns "[object Object]" for plain objects
let objectToString (thisObj: JsValue) (_args: JsValue[]) : JsValue =
    if thisObj.IsNull then
        allocStringValue "[object Null]"
    elif thisObj.IsUndefined then
        allocStringValue "[object Undefined]"
    elif thisObj.IsInt32 || thisObj.IsDouble then
        allocStringValue "[object Number]"
    elif thisObj.IsString then
        allocStringValue "[object String]"
    elif thisObj.IsBool then
        allocStringValue "[object Boolean]"
    elif thisObj.IsObject then
        // TODO: Check for Array, Function, etc.
        allocStringValue "[object Object]"
    else
        allocStringValue "[object Unknown]"

/// Call a built-in function by ID (for functions that don't need 'this')
let callBuiltinById (funcId: BuiltinId) (args: JsValue[]) : JsValue =
    match funcId with
    | BuiltinId.ConsoleLog -> consoleLog args
    | BuiltinId.TypeOf -> if args.Length > 0 then typeOf args.[0] else Undefined()
    | BuiltinId.MathFloor -> if args.Length > 0 then mathFloor args.[0] else ofDouble Double.NaN
    | BuiltinId.MathCeil -> if args.Length > 0 then mathCeil args.[0] else ofDouble Double.NaN
    | BuiltinId.MathRound -> if args.Length > 0 then mathRound args.[0] else ofDouble Double.NaN
    | BuiltinId.MathAbs -> if args.Length > 0 then mathAbs args.[0] else ofDouble Double.NaN
    | BuiltinId.MathSqrt -> if args.Length > 0 then mathSqrt args.[0] else ofDouble Double.NaN
    | BuiltinId.MathRandom -> mathRandom()
    | BuiltinId.ParseInt -> if args.Length > 0 then parseInt args.[0] else ofDouble Double.NaN
    | BuiltinId.ParseFloat -> if args.Length > 0 then parseFloat args.[0] else ofDouble Double.NaN
    | BuiltinId.IsNaN -> if args.Length > 0 then isNaN args.[0] else ofBool true
    | BuiltinId.IsFinite -> if args.Length > 0 then isFinite args.[0] else ofBool false
    | BuiltinId.ArrayIsArray -> arrayIsArray args
    | BuiltinId.ObjectKeys -> objectKeys args
    | BuiltinId.ObjectValues -> objectValues args
    | BuiltinId.ObjectEntries -> objectEntries args
    | BuiltinId.ObjectAssign -> objectAssign args
    | BuiltinId.ObjectCreate -> objectCreate args
    | _ -> Undefined()

/// Call a built-in method with 'this' context (for array/string methods)
let callBuiltinMethod (funcId: BuiltinId) (thisObj: JsValue) (args: JsValue[]) : JsValue =
    match funcId with
    // Array methods
    | BuiltinId.ArrayPush -> arrayPush thisObj args
    | BuiltinId.ArrayPop -> arrayPop thisObj args
    | BuiltinId.ArrayShift -> arrayShift thisObj args
    | BuiltinId.ArrayUnshift -> arrayUnshift thisObj args
    | BuiltinId.ArrayIndexOf -> arrayIndexOf thisObj args
    | BuiltinId.ArrayIncludes -> arrayIncludes thisObj args
    | BuiltinId.ArrayJoin -> arrayJoin thisObj args
    | BuiltinId.ArraySlice -> arraySlice thisObj args
    | BuiltinId.ArrayReverse -> arrayReverse thisObj args

    // String methods
    | BuiltinId.StringCharAt -> stringCharAt thisObj args
    | BuiltinId.StringCharCodeAt -> stringCharCodeAt thisObj args
    | BuiltinId.StringSubstring -> stringSubstring thisObj args
    | BuiltinId.StringSubstr -> stringSubstr thisObj args
    | BuiltinId.StringSlice -> stringSlice thisObj args
    | BuiltinId.StringIndexOf -> stringIndexOf thisObj args
    | BuiltinId.StringLastIndexOf -> stringLastIndexOf thisObj args
    | BuiltinId.StringSplit -> stringSplit thisObj args
    | BuiltinId.StringReplace -> stringReplace thisObj args
    | BuiltinId.StringToUpperCase -> stringToUpperCase thisObj args
    | BuiltinId.StringToLowerCase -> stringToLowerCase thisObj args
    | BuiltinId.StringTrim -> stringTrim thisObj args
    | BuiltinId.StringTrimStart -> stringTrimStart thisObj args
    | BuiltinId.StringTrimEnd -> stringTrimEnd thisObj args
    | BuiltinId.StringStartsWith -> stringStartsWith thisObj args
    | BuiltinId.StringEndsWith -> stringEndsWith thisObj args
    | BuiltinId.StringRepeat -> stringRepeat thisObj args
    | BuiltinId.StringPadStart -> stringPadStart thisObj args
    | BuiltinId.StringPadEnd -> stringPadEnd thisObj args

    // Object.prototype methods
    | BuiltinId.ObjectHasOwnProperty -> objectHasOwnProperty thisObj args
    | BuiltinId.ObjectToString -> objectToString thisObj args

    | _ -> Undefined()

/// Get built-in ID for an array method by name
let tryGetArrayMethodId (methodName: string) : BuiltinId option =
    match methodName with
    | "push" -> Some BuiltinId.ArrayPush
    | "pop" -> Some BuiltinId.ArrayPop
    | "shift" -> Some BuiltinId.ArrayShift
    | "unshift" -> Some BuiltinId.ArrayUnshift
    | "indexOf" -> Some BuiltinId.ArrayIndexOf
    | "includes" -> Some BuiltinId.ArrayIncludes
    | "join" -> Some BuiltinId.ArrayJoin
    | "slice" -> Some BuiltinId.ArraySlice
    | "reverse" -> Some BuiltinId.ArrayReverse
    | "forEach" -> Some BuiltinId.ArrayForEach
    | "map" -> Some BuiltinId.ArrayMap
    | "filter" -> Some BuiltinId.ArrayFilter
    | "reduce" -> Some BuiltinId.ArrayReduce
    | "find" -> Some BuiltinId.ArrayFind
    | "findIndex" -> Some BuiltinId.ArrayFindIndex
    | "some" -> Some BuiltinId.ArraySome
    | "every" -> Some BuiltinId.ArrayEvery
    | _ -> None

/// Get built-in ID for a string method by name
let tryGetStringMethodId (methodName: string) : BuiltinId option =
    match methodName with
    | "charAt" -> Some BuiltinId.StringCharAt
    | "charCodeAt" -> Some BuiltinId.StringCharCodeAt
    | "substring" -> Some BuiltinId.StringSubstring
    | "substr" -> Some BuiltinId.StringSubstr
    | "slice" -> Some BuiltinId.StringSlice
    | "indexOf" -> Some BuiltinId.StringIndexOf
    | "lastIndexOf" -> Some BuiltinId.StringLastIndexOf
    | "split" -> Some BuiltinId.StringSplit
    | "replace" -> Some BuiltinId.StringReplace
    | "toUpperCase" -> Some BuiltinId.StringToUpperCase
    | "toLowerCase" -> Some BuiltinId.StringToLowerCase
    | "trim" -> Some BuiltinId.StringTrim
    | "trimStart" -> Some BuiltinId.StringTrimStart
    | "trimEnd" -> Some BuiltinId.StringTrimEnd
    | "startsWith" -> Some BuiltinId.StringStartsWith
    | "endsWith" -> Some BuiltinId.StringEndsWith
    | "repeat" -> Some BuiltinId.StringRepeat
    | "padStart" -> Some BuiltinId.StringPadStart
    | "padEnd" -> Some BuiltinId.StringPadEnd
    | _ -> None
// ============================================================================
// Memory operation markers (for quotations)
// These are marker functions recognized by quotationToExpr
// ============================================================================

/// Load 32-bit value from address (marker - compiled to Load)
let load32 (addr: int64) : int64 = failwith "marker"

/// Load 64-bit value from address (marker - compiled to Load)
let load64 (addr: int64) : int64 = failwith "marker"

/// Store 32-bit value to address (marker - compiled to Store)
let store32 (addr: int64) (value: int64) : int64 = failwith "marker"

/// Store 64-bit value to address (marker - compiled to Store)
let store64 (addr: int64) (value: int64) : int64 = failwith "marker"

/// Read allocation pointer (marker - compiled to AllocPtr)
let allocPtr () : int64 = failwith "marker"

/// Set allocation pointer (marker - compiled to AllocPtrSet)
let allocPtrSet (value: int64) : int64 = failwith "marker"

/// Load 8-bit value from address (marker - compiled to Load)
let load8 (addr: int64) : int64 = failwith "marker"

/// Store 8-bit value to address (marker - compiled to Store)
let store8 (addr: int64) (value: int64) : int64 = failwith "marker"

// ============================================================================
// Struct/Array markers (for quotations)
// IMPORTANT: These must NOT be inline - we need them to remain as Call nodes
// in quotations so quotationToExpr can pattern match on them.
// ============================================================================

/// Get size of struct type (for use outside quotations)
let inline sizeOfInline<'T when 'T : struct> () : int64 = int64 (Marshal.SizeOf<'T>())

/// Get size of struct type (marker - for use in quotations)
/// Usage: structSize<MyStruct>()
let structSize<'T when 'T : struct> () : int64 = failwith "marker"

/// Get pointer to array element (marker - for use in quotations)
/// Usage: arrayElem<MyStruct> baseAddr index
let arrayElem<'T when 'T : struct> (baseAddr: int64) (index: int64) : int64 = failwith "marker"

/// Get pointer to struct field (marker - resolved via reflection at compile time)
/// Usage: fieldPtr<MyStruct, _> structAddr (fun s -> s.MyField)
let fieldPtr<'T, 'F when 'T : struct> (structAddr: int64) (fieldGetter: 'T -> 'F) : int64 =
    failwith "marker"

/// Load struct field value (marker - combines fieldPtr + load)
/// Usage: fieldGet<MyStruct, _> structAddr (fun s -> s.MyField)
let fieldGet<'T, 'F when 'T : struct> (structAddr: int64) (fieldGetter: 'T -> 'F) : int64 =
    failwith "marker"

/// Store to struct field (marker - combines fieldPtr + store)
/// Usage: fieldSet<MyStruct, _> structAddr (fun s -> s.MyField) value
let fieldSet<'T, 'F when 'T : struct> (structAddr: int64) (fieldGetter: 'T -> 'F) (value: int64) : int64 =
    failwith "marker"

/// Sign-extend 32-bit value to 64-bit (marker - common operation for compressed pointers)
/// Usage: signExtend32 value
let signExtend32 (value: int64) : int64 = failwith "marker"

/// Check if value is in range [lo, hi) (marker - common bounds check)
/// Usage: inRange value lo hi
let inRange (value: int64) (lo: int64) (hi: int64) : int64 = failwith "marker"

/// Helper to extract field name from a lambda expression
let private extractFieldName (expr: Expr) : string * System.Type =
    match expr with
    | Patterns.Lambda(_, Patterns.FieldGet(_, fi)) -> fi.Name, fi.FieldType
    | Patterns.Lambda(_, Patterns.PropertyGet(_, pi, _)) -> pi.Name, pi.PropertyType
    | _ -> failwithf "Expected field access lambda, got: %A" expr

/// Helper to get field offset for a struct type
let private getFieldOffset (structType: System.Type) (fieldName: string) : int64 =
    int64 (Marshal.OffsetOf(structType, fieldName))

/// Helper to get field size as Width
let private getFieldWidth (fieldType: System.Type) : Width =
    if fieldType = typeof<int64> || fieldType = typeof<uint64> || fieldType = typeof<nativeint> then W64
    elif fieldType = typeof<int32> || fieldType = typeof<uint32> then W32
    elif fieldType = typeof<int16> || fieldType = typeof<uint16> then W32  // Use W32 for 16-bit
    elif fieldType = typeof<byte> || fieldType = typeof<sbyte> then W8
    else W64  // Default to 64-bit for pointers etc

// ============================================================================
// Intrinsic Definition
// ============================================================================

/// An intrinsic is an IR template with named parameters
type Intrinsic = {
    Name: string
    Parameters: string list
    Body: HL.Expr  // IR fragment (will be inlined and then CPS-transformed with context)
}

/// Registry of all intrinsics
type IntrinsicRegistry = {
    Intrinsics: Dictionary<string, Intrinsic>
}

// ============================================================================
// Quotation to Expr (for intrinsic definitions)
// ============================================================================

/// Convert F# quotation expression to HL.Expr
let rec quotationToExpr (expr: Expr) : HL.Expr =
    match expr with
    | Patterns.Var v -> HL.Var v.Name
    | Patterns.Value (obj, ty) ->
        match obj with
        | null when ty = typeof<unit> -> HL.Lit(HL.LInt 0L)  // unit becomes 0
        | null -> HL.Lit(HL.LInt 0L)  // null/None becomes 0
        | :? int64 as n -> HL.Lit(HL.LInt n)
        | :? int as n -> HL.Lit(HL.LInt (int64 n))
        | :? bool as b -> HL.Lit(HL.LInt (if b then 1L else 0L))  // bool to int64
        | _ -> failwithf "Unsupported value: %A (type: %s)" obj (ty.Name)
    | DerivedPatterns.Int32 n -> HL.Lit(HL.LInt (int64 n))
    | DerivedPatterns.Int64 n -> HL.Lit(HL.LInt n)
    | DerivedPatterns.Bool b -> HL.Lit(HL.LInt (if b then 1L else 0L))

    // Conditional expression (if-then-else as expression)
    | Patterns.IfThenElse(cond, thenExpr, elseExpr) ->
        HL.If(quotationToExpr cond, quotationToExpr thenExpr, quotationToExpr elseExpr)

    // Let binding in expression context
    | Patterns.Let(v, value, body) ->
        HL.Let([v.Name], quotationToExpr value, quotationToExpr body)

    // Sequential (e1; e2)
    | Patterns.Sequential(e1, e2) ->
        HL.Seq(quotationToExpr e1, quotationToExpr e2)

    // Pipe operator: x |> f becomes f(x)
    | DerivedPatterns.SpecificCall <@ (|>) @> (_, _, [x; f]) ->
        match f with
        | Patterns.Lambda(v, body) ->
            // x |> (fun v -> body) becomes let v = x in body
            HL.Let([v.Name], quotationToExpr x, quotationToExpr body)
        | _ ->
            // x |> f where f is a function reference - just apply
            // For ignore, this evaluates x and discards
            quotationToExpr x

    // ignore: evaluate and return unit
    | Patterns.Call(None, mi, [arg]) when mi.Name = "Ignore" ->
        // Evaluate arg for side effects, return 0 (unit)
        HL.Seq(quotationToExpr arg, HL.Lit(HL.LInt 0L))

    // Arithmetic
    | DerivedPatterns.SpecificCall <@ (+) @> (_, _, [l; r]) ->
        HL.Op(IAdd W64, [quotationToExpr l; quotationToExpr r])
    | DerivedPatterns.SpecificCall <@ (-) @> (_, _, [l; r]) ->
        HL.Op(ISub W64, [quotationToExpr l; quotationToExpr r])
    | DerivedPatterns.SpecificCall <@ (*) @> (_, _, [l; r]) ->
        HL.Op(IMul W64, [quotationToExpr l; quotationToExpr r])
    | DerivedPatterns.SpecificCall <@ (/) @> (_, _, [l; r]) ->
        HL.Op(IDiv W64, [quotationToExpr l; quotationToExpr r])

    // Comparisons
    | DerivedPatterns.SpecificCall <@ (<) @> (_, _, [l; r]) ->
        HL.Op(ICmp(W64, Lt), [quotationToExpr l; quotationToExpr r])
    | DerivedPatterns.SpecificCall <@ (<=) @> (_, _, [l; r]) ->
        HL.Op(ICmp(W64, Le), [quotationToExpr l; quotationToExpr r])
    | DerivedPatterns.SpecificCall <@ (>) @> (_, _, [l; r]) ->
        HL.Op(ICmp(W64, Gt), [quotationToExpr l; quotationToExpr r])
    | DerivedPatterns.SpecificCall <@ (>=) @> (_, _, [l; r]) ->
        HL.Op(ICmp(W64, Ge), [quotationToExpr l; quotationToExpr r])
    | DerivedPatterns.SpecificCall <@ (=) @> (_, _, [l; r]) ->
        HL.Op(ICmp(W64, Eq), [quotationToExpr l; quotationToExpr r])

    // Bitwise
    | DerivedPatterns.SpecificCall <@ (&&&) @> (_, _, [l; r]) ->
        HL.Op(IAnd W64, [quotationToExpr l; quotationToExpr r])
    | DerivedPatterns.SpecificCall <@ (|||) @> (_, _, [l; r]) ->
        HL.Op(IOr W64, [quotationToExpr l; quotationToExpr r])
    | DerivedPatterns.SpecificCall <@ (^^^) @> (_, _, [l; r]) ->
        HL.Op(IXor W64, [quotationToExpr l; quotationToExpr r])
    | DerivedPatterns.SpecificCall <@ (<<<) @> (_, _, [l; r]) ->
        HL.Op(IShl W64, [quotationToExpr l; quotationToExpr r])
    | DerivedPatterns.SpecificCall <@ (>>>) @> (_, _, [l; r]) ->
        HL.Op(IShr W64, [quotationToExpr l; quotationToExpr r])
    | DerivedPatterns.SpecificCall <@ (~~~) @> (_, _, [x]) ->
        HL.Op(IXor W64, [quotationToExpr x; HL.Lit(HL.LInt -1L)])

    // Memory operations (int64 address versions for intrinsics)
    | DerivedPatterns.SpecificCall <@ load32 @> (_, _, [addr]) ->
        HL.Load(W32, quotationToExpr addr)
    | DerivedPatterns.SpecificCall <@ load64 @> (_, _, [addr]) ->
        HL.Load(W64, quotationToExpr addr)
    | DerivedPatterns.SpecificCall <@ store32 @> (_, _, [addr; value]) ->
        HL.Store(W32, quotationToExpr addr, quotationToExpr value)
    | DerivedPatterns.SpecificCall <@ store64 @> (_, _, [addr; value]) ->
        HL.Store(W64, quotationToExpr addr, quotationToExpr value)
    | DerivedPatterns.SpecificCall <@ load8 @> (_, _, [addr]) ->
        HL.Load(W8, quotationToExpr addr)
    | DerivedPatterns.SpecificCall <@ store8 @> (_, _, [addr; value]) ->
        HL.Store(W8, quotationToExpr addr, quotationToExpr value)

    // Allocation pointer operations (converted to builtins)
    | DerivedPatterns.SpecificCall <@ allocPtr @> (_, _, []) ->
        HL.Builtin("AllocPtr", [])
    | DerivedPatterns.SpecificCall <@ allocPtrSet @> (_, _, [value]) ->
        HL.Builtin("AllocPtrSet", [quotationToExpr value])

    // Struct/Array operations - resolved at quotation compile time
    | Patterns.Call(None, mi, _) when mi.Name = "structSize" ->
        // structSize<T>() - get type argument and compute size
        let structType = mi.GetGenericArguments().[0]
        HL.Lit(HL.LInt(int64 (Marshal.SizeOf(structType))))

    | Patterns.Call(None, mi, [baseAddr; index]) when mi.Name = "arrayElem" ->
        // arrayElem<T> base idx -> base + idx * sizeof(T)
        let structType = mi.GetGenericArguments().[0]
        let elemSize = int64 (Marshal.SizeOf(structType))
        HL.Op(IAdd W64, [quotationToExpr baseAddr; HL.Op(IMul W64, [quotationToExpr index; HL.Lit(HL.LInt elemSize)])])

    | Patterns.Call(None, mi, [structAddr; fieldLambda]) when mi.Name = "fieldPtr" ->
        // fieldPtr<T,F> addr (fun s -> s.Field) -> addr + offsetof(Field)
        let structType = mi.GetGenericArguments().[0]
        let (fieldName, _) = extractFieldName fieldLambda
        let offset = getFieldOffset structType fieldName
        HL.Op(IAdd W64, [quotationToExpr structAddr; HL.Lit(HL.LInt offset)])

    | Patterns.Call(None, mi, [structAddr; fieldLambda]) when mi.Name = "fieldGet" ->
        // fieldGet<T,F> addr (fun s -> s.Field) -> load(addr + offsetof(Field))
        let structType = mi.GetGenericArguments().[0]
        let (fieldName, fieldType) = extractFieldName fieldLambda
        let offset = getFieldOffset structType fieldName
        let width = getFieldWidth fieldType
        let addrExpr = HL.Op(IAdd W64, [quotationToExpr structAddr; HL.Lit(HL.LInt offset)])
        HL.Load(width, addrExpr)

    | Patterns.Call(None, mi, [structAddr; fieldLambda; value]) when mi.Name = "fieldSet" ->
        // fieldSet<T,F> addr (fun s -> s.Field) value -> store(addr + offsetof(Field), value)
        let structType = mi.GetGenericArguments().[0]
        let (fieldName, fieldType) = extractFieldName fieldLambda
        let offset = getFieldOffset structType fieldName
        let width = getFieldWidth fieldType
        let addrExpr = HL.Op(IAdd W64, [quotationToExpr structAddr; HL.Lit(HL.LInt offset)])
        HL.Store(width, addrExpr, quotationToExpr value)

    | Patterns.Call(None, mi, [value]) when mi.Name = "signExtend32" ->
        // signExtend32 value -> if (value & 0x80000000) then value | 0xFFFFFFFF00000000 else value
        // We generate this as a conditional, but since Expr doesn't have ternary,
        // we'll use a trick: (value | (-((value >> 31) & 1) << 32))
        // Simpler: just emit the bit operations directly
        let v = quotationToExpr value
        let signBit = HL.Op(IAnd W64, [HL.Op(IShr W64, [v; HL.Lit(HL.LInt 31L)]); HL.Lit(HL.LInt 1L)])
        let mask = HL.Op(IShl W64, [HL.Op(ISub W64, [HL.Lit(HL.LInt 0L); signBit]); HL.Lit(HL.LInt 32L)])
        HL.Op(IOr W64, [v; mask])

    | Patterns.Call(None, mi, [value; lo; hi]) when mi.Name = "inRange" ->
        // inRange value lo hi -> (value >= lo) & (value < hi) as 0/1
        let v = quotationToExpr value
        let loExpr = quotationToExpr lo
        let hiExpr = quotationToExpr hi
        // (value >= lo) gives 1 or 0, (value < hi) gives 1 or 0, & them
        HL.Op(IAnd W64, [HL.Op(ICmp(W64, Ge), [v; loExpr]); HL.Op(ICmp(W64, Lt), [v; hiExpr])])

    // int to int64 conversion (common in struct math)
    | DerivedPatterns.SpecificCall <@ int64 @> (_, _, [x]) ->
        quotationToExpr x  // Just pass through, we work in int64

    // =========================================================================
    // JsVal pattern matching support
    // JsVal = Smi of int32 | Heap of HeapPtr
    // Representation: LSB=0 for Smi (value<<1), LSB=1 for HeapPtr
    // =========================================================================

    // UnionCaseTest for JsVal.Smi -> test LSB = 0
    | UnionCaseTest(valueExpr, uci) when uci.DeclaringType = typeof<JsTypes.JsVal> && uci.Name = "Smi" ->
        let v = quotationToExpr valueExpr
        // (v & 1) == 0 -> returns 1 if Smi, 0 if Heap
        HL.Op(ICmp(W64, Eq), [HL.Op(IAnd W64, [v; HL.Lit(HL.LInt 1L)]); HL.Lit(HL.LInt 0L)])

    // UnionCaseTest for JsVal.Heap -> test LSB = 1
    | UnionCaseTest(valueExpr, uci) when uci.DeclaringType = typeof<JsTypes.JsVal> && uci.Name = "Heap" ->
        let v = quotationToExpr valueExpr
        // (v & 1) == 1 -> returns 1 if Heap, 0 if Smi
        HL.Op(ICmp(W64, Eq), [HL.Op(IAnd W64, [v; HL.Lit(HL.LInt 1L)]); HL.Lit(HL.LInt 1L)])

    // PropertyGet Item on JsVal - extract the payload
    // For Smi: value >> 1 (arithmetic shift to preserve sign)
    // For Heap: value & ~1 (clear LSB to get pointer)
    | PropertyGet(Some valueExpr, propInfo, []) when propInfo.Name = "Item" ->
        let exprType = valueExpr.Type
        if exprType = typeof<JsTypes.JsVal> then
            // We need context to know which case we're in
            // In a match, we're always extracting after the case test
            // For now, we'll detect based on what the result is used for
            // This is handled by Let bindings in the match - see quotationToExpr
            quotationToExpr valueExpr  // Pass through, let context handle it
        else
            failwithf "Unsupported PropertyGet Item on type: %s" exprType.Name

    // =========================================================================
    // JsVal intrinsic functions
    // =========================================================================

    // arrayLen: JsArray -> int32
    // Layout: [tag:4][len:4][elem0:4]...
    | Patterns.Call(None, mi, [arrExpr]) when mi.Name = "arrayLen" ->
        let arr = quotationToExpr arrExpr
        // Load 32-bit length from offset 4
        HL.Load(W32, HL.Op(IAdd W64, [arr; HL.Lit(HL.LInt 4L)]))

    // arrayGet: JsArray -> int32 -> JsVal
    | Patterns.Call(None, mi, [arrExpr; idxExpr]) when mi.Name = "arrayGet" ->
        let arr = quotationToExpr arrExpr
        let idx = quotationToExpr idxExpr
        // Element at offset 8 + idx * 4, load 32-bit and sign-extend
        let offset = HL.Op(IAdd W64, [HL.Lit(HL.LInt 8L); HL.Op(IMul W64, [idx; HL.Lit(HL.LInt 4L)])])
        let addr = HL.Op(IAdd W64, [arr; offset])
        let compressed = HL.Load(W32, addr)
        // Sign-extend: signbit = (compressed >> 31) & 1, mask = signbit * 0xFFFFFFFF00000000
        let signbit = HL.Op(IAnd W64, [HL.Op(IShr W64, [compressed; HL.Lit(HL.LInt 31L)]); HL.Lit(HL.LInt 1L)])
        let mask = HL.Op(IMul W64, [signbit; HL.Lit(HL.LInt 0xFFFFFFFF00000000L)])
        HL.Op(IOr W64, [compressed; mask])

    // objectSlot: JsObject -> int32 -> JsVal
    // Layout: [shape:4][slot0:4][slot1:4]...
    | Patterns.Call(None, mi, [objExpr; slotExpr]) when mi.Name = "objectSlot" ->
        let obj = quotationToExpr objExpr
        let slot = quotationToExpr slotExpr
        // Slot at offset 4 + slot * 4, load 32-bit and sign-extend
        let offset = HL.Op(IAdd W64, [HL.Lit(HL.LInt 4L); HL.Op(IMul W64, [slot; HL.Lit(HL.LInt 4L)])])
        let addr = HL.Op(IAdd W64, [obj; offset])
        let compressed = HL.Load(W32, addr)
        let signbit = HL.Op(IAnd W64, [HL.Op(IShr W64, [compressed; HL.Lit(HL.LInt 31L)]); HL.Lit(HL.LInt 1L)])
        let mask = HL.Op(IMul W64, [signbit; HL.Lit(HL.LInt 0xFFFFFFFF00000000L)])
        HL.Op(IOr W64, [compressed; mask])

    // objectShape: JsObject -> int32
    | Patterns.Call(None, mi, [objExpr]) when mi.Name = "objectShape" ->
        let obj = quotationToExpr objExpr
        HL.Load(W32, HL.Op(IAdd W64, [obj; HL.Lit(HL.LInt 4L)]))  // ShapeId at offset 4

    // stringLen: JsString -> int32
    | Patterns.Call(None, mi, [strExpr]) when mi.Name = "stringLen" ->
        let str = quotationToExpr strExpr
        HL.Op(IShrU W64, [HL.Load(W32, str); HL.Lit(HL.LInt 16L)])  // Length from header upper 16 bits

    | _ -> failwithf "Unsupported expression in intrinsic: %A" expr

/// Counter for generating unique discard variable names
let mutable private discardCounter = 0
let private freshDiscard () =
    discardCounter <- discardCounter + 1
    sprintf "_discard%d" discardCounter

/// Convert quotation to HL.Expr (statement form)
/// Handles short-circuit && and || by transforming to nested ifs
let rec quotationToStmt (expr: Expr) : HL.Expr =
    match expr with
    | Patterns.Let(v, value, body) ->
        // Check if value is a conditional expression (for complex initializers)
        match value with
        | Patterns.IfThenElse(cond, thenVal, elseVal) ->
            // let x = if c then a else b  → if c then let x=a in body else let x=b in body
            HL.If(quotationToExpr cond,
                  HL.Let([v.Name], quotationToExpr thenVal, quotationToStmt body),
                  HL.Let([v.Name], quotationToExpr elseVal, quotationToStmt body))
        | _ ->
            HL.Let([v.Name], quotationToExpr value, quotationToStmt body)

    // Handle && in if condition: if a && b then T else E → if a then (if b then T else E) else E
    | Patterns.IfThenElse(Patterns.IfThenElse(a, b, Patterns.Value((:? bool as false'), _)), thenBr, elseBr)
        when false' = false ->
        // This is: if (a && b) then T else E
        let innerIf = HL.If(quotationToExpr b, quotationToStmt thenBr, quotationToStmt elseBr)
        HL.If(quotationToExpr a, innerIf, quotationToStmt elseBr)

    // Handle || in if condition: if a || b then T else E → if a then T else (if b then T else E)
    | Patterns.IfThenElse(Patterns.IfThenElse(a, Patterns.Value((:? bool as true'), _), b), thenBr, elseBr)
        when true' = true ->
        // This is: if (a || b) then T else E
        let innerIf = HL.If(quotationToExpr b, quotationToStmt thenBr, quotationToStmt elseBr)
        HL.If(quotationToExpr a, quotationToStmt thenBr, innerIf)

    // =========================================================================
    // JsVal match expression:
    // match x with Smi i -> A | Heap p -> B
    // becomes: IfThenElse(UnionCaseTest(x, Heap), Let(p, ..., B), Let(i, ..., A))
    // =========================================================================
    | Patterns.IfThenElse(
        UnionCaseTest(matchedExpr, uci),
        Let(heapVar, PropertyGet(Some _, propInfo1, []), heapBody),
        Let(smiVar, PropertyGet(Some _, propInfo2, []), smiBody))
        when uci.DeclaringType = typeof<JsTypes.JsVal> && uci.Name = "Heap"
             && propInfo1.Name = "Item" && propInfo2.Name = "Item" ->
        // Test: (x & 1) = 1 for Heap
        let x = quotationToExpr matchedExpr
        let cond = HL.Op(ICmp(W64, Eq), [HL.Op(IAnd W64, [x; HL.Lit(HL.LInt 1L)]); HL.Lit(HL.LInt 1L)])
        // Heap branch: p = x & ~1 (clear LSB to get pointer)
        let heapExtract = HL.Op(IAnd W64, [x; HL.Lit(HL.LInt -2L)])
        let heapStmt = HL.Let([heapVar.Name], heapExtract, quotationToStmt heapBody)
        // Smi branch: i = x >> 1 (arithmetic shift to get value)
        let smiExtract = HL.Op(IShr W64, [x; HL.Lit(HL.LInt 1L)])
        let smiStmt = HL.Let([smiVar.Name], smiExtract, quotationToStmt smiBody)
        HL.If(cond, heapStmt, smiStmt)

    // JsVal match with Smi first (reversed order)
    | Patterns.IfThenElse(
        UnionCaseTest(matchedExpr, uci),
        Let(smiVar, PropertyGet(Some _, propInfo1, []), smiBody),
        Let(heapVar, PropertyGet(Some _, propInfo2, []), heapBody))
        when uci.DeclaringType = typeof<JsTypes.JsVal> && uci.Name = "Smi"
             && propInfo1.Name = "Item" && propInfo2.Name = "Item" ->
        // Test: (x & 1) = 0 for Smi
        let x = quotationToExpr matchedExpr
        let cond = HL.Op(ICmp(W64, Eq), [HL.Op(IAnd W64, [x; HL.Lit(HL.LInt 1L)]); HL.Lit(HL.LInt 0L)])
        // Smi branch: i = x >> 1
        let smiExtract = HL.Op(IShr W64, [x; HL.Lit(HL.LInt 1L)])
        let smiStmt = HL.Let([smiVar.Name], smiExtract, quotationToStmt smiBody)
        // Heap branch: p = x & ~1
        let heapExtract = HL.Op(IAnd W64, [x; HL.Lit(HL.LInt -2L)])
        let heapStmt = HL.Let([heapVar.Name], heapExtract, quotationToStmt heapBody)
        HL.If(cond, smiStmt, heapStmt)

    // JsVal match with Heap wildcard: match x with Smi i -> ... | Heap _ -> value
    | Patterns.IfThenElse(
        UnionCaseTest(matchedExpr, uci),
        heapBody,  // Heap case with wildcard (no Let binding)
        Let(smiVar, PropertyGet(Some _, propInfo, []), smiBody))
        when uci.DeclaringType = typeof<JsTypes.JsVal> && uci.Name = "Heap"
             && propInfo.Name = "Item" ->
        // Test: (x & 1) = 1 for Heap
        let x = quotationToExpr matchedExpr
        let cond = HL.Op(ICmp(W64, Eq), [HL.Op(IAnd W64, [x; HL.Lit(HL.LInt 1L)]); HL.Lit(HL.LInt 1L)])
        // Heap branch: no extraction needed (wildcard)
        let heapStmt = quotationToStmt heapBody
        // Smi branch: i = x >> 1
        let smiExtract = HL.Op(IShr W64, [x; HL.Lit(HL.LInt 1L)])
        let smiStmt = HL.Let([smiVar.Name], smiExtract, quotationToStmt smiBody)
        HL.If(cond, heapStmt, smiStmt)

    // JsVal match with Smi wildcard: match x with Smi _ -> value | Heap p -> ...
    | Patterns.IfThenElse(
        UnionCaseTest(matchedExpr, uci),
        Let(heapVar, PropertyGet(Some _, propInfo, []), heapBody),
        smiBody)  // Smi case with wildcard (no Let binding)
        when uci.DeclaringType = typeof<JsTypes.JsVal> && uci.Name = "Heap"
             && propInfo.Name = "Item" ->
        // Test: (x & 1) = 1 for Heap
        let x = quotationToExpr matchedExpr
        let cond = HL.Op(ICmp(W64, Eq), [HL.Op(IAnd W64, [x; HL.Lit(HL.LInt 1L)]); HL.Lit(HL.LInt 1L)])
        // Heap branch: p = x & ~1
        let heapExtract = HL.Op(IAnd W64, [x; HL.Lit(HL.LInt -2L)])
        let heapStmt = HL.Let([heapVar.Name], heapExtract, quotationToStmt heapBody)
        // Smi branch: no extraction needed (wildcard)
        let smiStmt = quotationToStmt smiBody
        HL.If(cond, heapStmt, smiStmt)

    // JsVal match with both wildcards: match x with Smi _ -> a | Heap _ -> b
    | Patterns.IfThenElse(
        UnionCaseTest(matchedExpr, uci),
        heapBody,
        smiBody)
        when uci.DeclaringType = typeof<JsTypes.JsVal> && uci.Name = "Heap" ->
        // Test: (x & 1) = 1 for Heap
        let x = quotationToExpr matchedExpr
        let cond = HL.Op(ICmp(W64, Eq), [HL.Op(IAnd W64, [x; HL.Lit(HL.LInt 1L)]); HL.Lit(HL.LInt 1L)])
        HL.If(cond, quotationToStmt heapBody, quotationToStmt smiBody)

    | Patterns.IfThenElse(cond, thenBr, elseBr) ->
        HL.If(quotationToExpr cond, quotationToStmt thenBr, quotationToStmt elseBr)
    | Patterns.Sequential(a, b) ->
        HL.Seq(quotationToStmt a, quotationToStmt b)

    // Handle ignore(expr) - execute expr for side effects only
    | DerivedPatterns.SpecificCall <@ ignore @> (_, _, [innerExpr]) ->
        HL.Let([freshDiscard()], quotationToExpr innerExpr, HL.Lit(HL.LInt 0L))

    // Handle && in while condition: while a && b do body
    // Transform to: loop { if (a & b) then { body; continue } else break 0 }
    | Patterns.WhileLoop(Patterns.IfThenElse(a, b, Patterns.Value((:? bool as false'), _)), body)
        when false' = false ->
        // while (a && b) do body → loop with combined condition
        let combinedCond = HL.Op(IAnd W64, [quotationToExpr a; quotationToExpr b])
        HL.Loop(HL.If(combinedCond, HL.Seq(quotationToStmt body, HL.Continue 0), HL.Break(0, [])))

    | Patterns.WhileLoop(cond, body) ->
        // while cond do body → loop { if cond then { body; continue } else break 0 }
        HL.Loop(HL.If(quotationToExpr cond, HL.Seq(quotationToStmt body, HL.Continue 0), HL.Break(0, [])))

    // Handle x <- if c then a else b (conditional assignment)
    | Patterns.VarSet(v, Patterns.IfThenElse(cond, thenVal, elseVal)) ->
        // x <- if c then a else b  →  if c then set x=a else set x=b
        HL.If(quotationToExpr cond,
              HL.Set(v.Name, quotationToExpr thenVal),
              HL.Set(v.Name, quotationToExpr elseVal))

    | Patterns.VarSet(v, value) ->
        // Mutation: v <- value
        HL.Set(v.Name, quotationToExpr value)

    // Unit expression - no-op
    | Patterns.Value(null, ty) when ty = typeof<unit> ->
        HL.Lit(HL.LInt 0L)

    // Unit value (can also appear as Value(null, unit))
    | Patterns.Value((:? unit), _) ->
        HL.Lit(HL.LInt 0L)

    | _ ->
        // Try to convert as expression - if it's a side-effect expression, bind to discard
        let impExpr = quotationToExpr expr
        match impExpr with
        | HL.Store _ | HL.Builtin("AllocPtrSet", _) ->
            // Side-effect expressions - just execute them
            HL.Let(["_"], impExpr, HL.Lit(HL.LInt 0L))
        | _ ->
            // Expression becomes return
            HL.Return [impExpr]

/// Helper for conditional expressions assigned to a variable (not needed with HL.Set pattern)
and quotationToStmtWithCondExpr (varName: string) (expr: Expr) : HL.Expr =
    match expr with
    | Patterns.IfThenElse(cond, thenVal, elseVal) ->
        // if c then v=a else v=b
        HL.If(quotationToExpr cond,
              quotationToStmtWithCondExpr varName thenVal,
              quotationToStmtWithCondExpr varName elseVal)
    | _ ->
        HL.Set(varName, quotationToExpr expr)

/// Extract parameters from nested lambdas
let rec extractParams (expr: Expr) : string list * Expr =
    match expr with
    | Patterns.Lambda(p, body) ->
        let (more, inner) = extractParams body
        (p.Name :: more, inner)
    | _ -> ([], expr)

/// Define an intrinsic from a quotation using consolidated compiler
let defineIntrinsic (name: string) (quotation: Expr) : Intrinsic =
    let (parameters, body) = extractParams quotation
    // Use consolidated QuoteLang compiler with TypedPtr support
    let impBody = QLang.compileTypedQuotation body
    { Name = name; Parameters = parameters; Body = impBody }

// ============================================================================
// Standard Intrinsics (all defined via System F# quotations)
// ============================================================================

/// Create registry with standard intrinsics
let createRegistry () : IntrinsicRegistry =
    let registry = { Intrinsics = Dictionary() }

    let def name (quot: Expr<_>) =
        let intr = defineIntrinsic name quot.Raw
        registry.Intrinsics.[name] <- intr
        printfn "  defined %s(%s)" name (String.concat ", " intr.Parameters)

    printfn "Defining intrinsics via System F#..."

    // =========================================================================
    // Type checking (Value -> bool as 1/0)
    // 3-bit tagging: Smi=001, Heap=000, Null=010, Undefined=011, etc.
    // =========================================================================
    def "__is_smi"    <@ fun (x: Value) -> if (x &&& 7L) = 1L then 1L else 0L @>
    def "__is_heap"   <@ fun (x: Value) -> if (x &&& 7L) = 0L && x <> 0L then 1L else 0L @>

    // =========================================================================
    // Smi operations (29-bit signed integers with 3-bit tag)
    // Smi layout: [value:61][001]
    // =========================================================================
    def "__smi_val"   <@ fun (x: Value) -> x >>> 3 @>           // extract integer (arithmetic shift)
    def "__mk_smi"    <@ fun (n: Value) -> (n <<< 3) ||| 1L @>  // create Smi (tag=001)
    // Smi arithmetic operates on full tagged values:
    // (a<<3|1) + (b<<3|1) - 1 = ((a+b)<<3|1)
    def "__smi_add"   <@ fun (a: Value) (b: Value) -> a + b - 1L @>
    def "__smi_sub"   <@ fun (a: Value) (b: Value) -> a - b + 1L @>
    def "__smi_neg"   <@ fun (x: Value) -> 2L - x @>  // 0 - (x-1) + 1 = 2 - x
    def "__smi_abs"   <@ fun (x: Value) -> if x < 1L then 2L - x else x @>  // if negative (value < tag), negate
    def "__smi_min"   <@ fun (a: Value) (b: Value) -> if a < b then a else b @>
    def "__smi_max"   <@ fun (a: Value) (b: Value) -> if a > b then a else b @>
    def "__smi_floor" <@ fun (x: Value) -> x @>  // for Smi, floor is identity
    def "__smi_lt"    <@ fun (a: Value) (b: Value) -> if a < b then 1L else 0L @>
    def "__smi_le"    <@ fun (a: Value) (b: Value) -> if a <= b then 1L else 0L @>
    def "__smi_eq"    <@ fun (a: Value) (b: Value) -> if a = b then 1L else 0L @>

    // =========================================================================
    // Pointer operations (Value <-> Ptr)
    // With 3-bit tagging, heap pointers have tag=000, so no masking needed
    // =========================================================================
    def "__untag"     <@ fun (x: Value) -> x @>  // Value -> Ptr (heap already has tag=000)
    def "__tag"       <@ fun (p: Ptr) -> p @>    // Ptr -> Value (already tagged)

    // =========================================================================
    // Pointer Compression (64-bit values ↔ 32-bit heap slots)
    // For now: heap_base = 0, so compress = truncate, decompress = sign-extend
    // =========================================================================
    def "__compress"  <@ fun (x: int64) -> x &&& 0xFFFFFFFFL @>

    // Sign-extend 32-bit to 64-bit (no control flow)
    def "__decompress" <@ fun (slot: int64) ->
        let signbit = (slot >>> 31) &&& 1L
        slot ||| (signbit * 0xFFFFFFFF00000000L)
    @>

    // =========================================================================
    // Memory (object field access) - 32-bit compressed slots
    // Object layout: [shape:4][slot0:4][slot1:4]...
    // =========================================================================

    // Load 32-bit compressed shape, decompress to 64-bit (no control flow)
    // With 3-bit tagging, heap ptr has tag=000, so ptr = obj directly
    def "__get_shape" <@ fun (obj: int64) ->
        let ptr = obj  // No untagging needed (tag=000)
        let compressed = load32 ptr
        let signbit = (compressed >>> 31) &&& 1L
        compressed ||| (signbit * 0xFFFFFFFF00000000L)
    @>

    // Load 32-bit compressed slot value, decompress to 64-bit (no control flow)
    def "__get_slot" <@ fun (obj: int64) (slot: int64) ->
        let hdr = JsObject.header obj
        let compressed = int64 ((JsObject.slots hdr (slot + 1L) .@. slot) |> deref).Value
        let signbit = (compressed >>> 31) &&& 1L
        compressed ||| (signbit * 0xFFFFFFFF00000000L)
    @>

    // Compress 64-bit value to 32-bit, store to slot, return original
    def "__set_slot" <@ fun (obj: int64) (slot: int64) (value: int64) ->
        let hdr = JsObject.header obj
        let slotPtr = JsObject.slots hdr (slot + 1L) .@. slot
        (slotPtr .*-> fun s -> s.Value) *<- int32 value
        value
    @>

    // =========================================================================
    // String operations (TypedPtr accessor modules)
    // String layout: [tag:4][length:4][bytes...]
    // tag=1 (HeapTag.String), length is byte count, bytes are UTF-8
    // =========================================================================

    // Get string length (untagged number)
    def "__str_len" <@ fun (str: int64) ->
        int64 (JsString.length (JsString.header str))
    @>

    // Get byte at index
    def "__str_byte" <@ fun (str: int64) (idx: int64) ->
        let hdr = JsString.header str
        int64 ((JsString.charsN hdr (idx + 1L) .@. idx) |> deref).Char
    @>

    // Compare two strings for equality (returns 1 if equal, 0 otherwise)
    def "__str_eq" <@ fun (a: int64) (b: int64) ->
        // Quick pointer equality check
        if a = b then 1L
        else
            let hdrA = JsString.header a
            let hdrB = JsString.header b
            let lenA = int64 (JsString.length hdrA)
            let lenB = int64 (JsString.length hdrB)
            // If lengths differ, not equal
            if lenA <> lenB then 0L
            else
                // Compare bytes using typed arrays
                let charsA = JsString.charsN hdrA lenA
                let charsB = JsString.charsN hdrB lenB
                let mutable i = 0L
                let mutable equal = 1L
                while i < lenA && equal = 1L do
                    let byteA = int64 ((charsA .@. i) |> deref).Char
                    let byteB = int64 ((charsB .@. i) |> deref).Char
                    if byteA <> byteB then equal <- 0L
                    i <- i + 1L
                equal
    @>

    // Strict equality (===) - arithmetic version (no branches)
    // Returns 1 if equal, 0 otherwise
    def "__strict_eq" <@ fun (a: int64) (b: int64) ->
        // Reference equality: 1 if a=b, else 0
        let refEq = 1L - (a ^^^ b ||| ((a ^^^ b) >>> 63))  // 1 if a=b, 0 otherwise (assumes 64-bit)
        // Actually simpler: if a=b then 1L else check strings
        // But we need no branches... use: refEq OR strMatch
        // refEq = (a == b) as 0/1
        // For now, just do reference equality - the arithmetic is getting complex
        // Real fix: compile __strict_eq as a callable function, not inline
        if a = b then 1L else 0L
    @>

    // =========================================================================
    // Object operations (inline allocation via bump pointer)
    // Object layout: [shape:4][slot0:4][slot1:4]...
    // All slots are 32-bit compressed pointers/Smis
    // =========================================================================

    // Allocate object with N slots at given address
    // alloc_ptr: Ptr - current bump pointer (untagged)
    // num_slots: SlotIndex - number of slots to allocate
    // Returns: Value - tagged heap pointer
    // Size = 4 (shape) + num_slots * 4, rounded up to 8-byte alignment
    def "__obj_alloc" <@ fun (alloc_ptr: Ptr) (num_slots: SlotIndex) ->
        // Initialize shape to 0 (empty) - 32-bit
        store32 alloc_ptr 0L |> ignore
        // Return tagged pointer (set LSB)
        alloc_ptr ||| 1L
    @>

    // Get slot value by index (32-bit compressed, decompress to 64-bit)
    // obj: Value - tagged object pointer
    // slot_idx: SlotIndex - which slot to read
    // Returns: Value - the slot contents (decompressed, no control flow)
    def "__obj_get" <@ fun (obj: Value) (slot_idx: SlotIndex) ->
        let hdr = JsObject.header (obj &&& ~~~1L)  // untag
        let compressed = int64 ((JsObject.slots hdr (slot_idx + 1L) .@. slot_idx) |> deref).Value
        // Sign-extend 32-bit to 64-bit
        let signbit = (compressed >>> 31) &&& 1L
        compressed ||| (signbit * 0xFFFFFFFF00000000L)
    @>

    // Set slot value by index (compress 64-bit to 32-bit)
    // obj: Value - tagged object pointer
    // slot_idx: SlotIndex - which slot to write
    // value: Value - value to store (will be compressed)
    // Returns: Value - the original value (for chaining)
    def "__obj_set" <@ fun (obj: Value) (slot_idx: SlotIndex) (value: Value) ->
        let hdr = JsObject.header (obj &&& ~~~1L)  // untag
        let slotPtr = JsObject.slots hdr (slot_idx + 1L) .@. slot_idx
        (slotPtr .*-> fun s -> s.Value) *<- int32 value
        value
    @>

    // =========================================================================
    // Array operations (TypedPtr accessor modules)
    // Small array (≤32): [Tag:4][Length:4][elem0:4]...[elemN:4]
    // Tag: 0 = small array, 1 = large array
    // =========================================================================

    // Get array tag (to distinguish small vs large)
    // Returns 0 for small, 1 for large (tag byte is 4 for small, 5 for large)
    def "__arr_shape" <@ fun (arr: int64) ->
        int64 (JsArray.tag (JsArray.header arr)) - 4L
    @>

    // Get array length (works for both small and large)
    // Returns raw length (not Smi-encoded)
    def "__arr_len" <@ fun (arr: int64) ->
        int64 (JsArray.length (JsArray.header arr))
    @>

    // -------------------------------------------------------------------------
    // Small array operations (≤32 elements inline)
    // Layout: [Tag:4][Length:4][elem0:4]...[elemN:4]
    // -------------------------------------------------------------------------

    // Allocate small array with given length (0-32)
    // len is Smi-encoded (3-bit tag), convert to raw for storage
    // Returns heap pointer (tag=000, 8-byte aligned)
    def "__small_arr_alloc" <@ fun (len: int64) ->
        let rawLen = len >>> 3  // Smi to raw integer (3-bit tag)
        let addr = allocPtr()
        // Size = header + rawLen * element size, aligned to 8
        let rawSize = Sizes.ArrayHeader + rawLen * Sizes.ArrayElem
        let alignedSize = (rawSize + 7L) &&& ~~~7L
        allocPtrSet (addr + alignedSize) |> ignore
        // Initialize header via accessor module
        let hdr = JsArray.header addr
        (hdr .*-> fun h -> h.Tag) *<- 4  // HeapTag.Array = 4
        JsArray.setLength hdr (int32 rawLen)
        addr
    @>

    // Get element from small array (no bounds check)
    // idx is Smi-encoded (3-bit tag), convert to raw
    def "__small_arr_get" <@ fun (arr: int64) (idx: int64) ->
        let rawIdx = idx >>> 3  // Smi to raw (3-bit tag)
        let hdr = JsArray.header arr
        let compressed = int64 ((JsArray.elemsN hdr (rawIdx + 1L) .@. rawIdx) |> deref).Value
        // Sign-extend: signbit * mask gives 0 or 0xFFFFFFFF00000000L
        let signbit = (compressed >>> 31) &&& 1L
        compressed ||| (signbit * 0xFFFFFFFF00000000L)
    @>

    // Set element in small array (no bounds check)
    // idx is Smi-encoded (3-bit tag), convert to raw
    def "__small_arr_set" <@ fun (arr: int64) (idx: int64) (value: int64) ->
        let rawIdx = idx >>> 3  // Smi to raw (3-bit tag)
        let hdr = JsArray.header arr
        let elemPtr = JsArray.elemsN hdr (rawIdx + 1L) .@. rawIdx
        (elemPtr .*-> fun e -> e.Value) *<- int32 value
        value
    @>

    // Set length of small array (for push)
    def "__small_arr_set_len" <@ fun (arr: int64) (len: int64) ->
        JsArray.setLength (JsArray.header arr) (int32 len)
        len
    @>

    // -------------------------------------------------------------------------
    // High-level array operations (accessor module style)
    // For now, only small arrays are supported (≤32 elements)
    // With 3-bit tagging: heap pointers have tag=000, Smis use >>> 3
    // -------------------------------------------------------------------------

    // Allocate array - currently only small arrays
    // len is Smi-encoded (3-bit tag), convert to raw for storage
    def "__arr_alloc" <@ fun (len: int64) ->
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

    // Get element from array (accessor module style with sign extension)
    // idx is Smi-encoded (3-bit tag), convert to raw
    def "__arr_get" <@ fun (arr: int64) (idx: int64) ->
        let rawIdx = idx >>> 3  // Smi to raw (3-bit tag)
        let hdr = JsArray.header arr
        let compressed = int64 ((JsArray.elemsN hdr (rawIdx + 1L) .@. rawIdx) |> deref).Value
        // Sign extend using arithmetic
        let signbit = (compressed >>> 31) &&& 1L
        compressed ||| (signbit * 0xFFFFFFFF00000000L)
    @>

    // Set element in array (accessor module style)
    // idx is Smi-encoded (3-bit tag), convert to raw
    def "__arr_set" <@ fun (arr: int64) (idx: int64) (value: int64) ->
        let rawIdx = idx >>> 3  // Smi to raw (3-bit tag)
        let hdr = JsArray.header arr
        let elemPtr = JsArray.elemsN hdr (rawIdx + 1L) .@. rawIdx
        (elemPtr .*-> fun e -> e.Value) *<- int32 value
        value
    @>

    // Push element to array (accessor module style, mutating)
    // Returns the value pushed
    def "__arr_push" <@ fun (arr: int64) (value: int64) ->
        let hdr = JsArray.header arr
        let len = int64 (JsArray.length hdr)
        // Set element at current length position
        let elemPtr = JsArray.elemsN hdr (len + 1L) .@. len
        (elemPtr .*-> fun e -> e.Value) *<- int32 value
        // Increment length
        JsArray.setLength hdr (int32 (len + 1L))
        value
    @>

    // Pop element from array (accessor module style, mutating)
    def "__arr_pop" <@ fun (arr: int64) ->
        let hdr = JsArray.header arr
        let len = int64 (JsArray.length hdr)
        let newLen = len - 1L
        // Decrement length
        JsArray.setLength hdr (int32 newLen)
        // Get element at new length position
        let compressed = int64 ((JsArray.elemsN hdr len .@. newLen) |> deref).Value
        // Sign-extend
        let signbit = (compressed >>> 31) &&& 1L
        compressed ||| (signbit * 0xFFFFFFFF00000000L)
    @>

    // -------------------------------------------------------------------------
    // Large array operations (≥32 elements, trie-based)
    // Layout: [Tag:4][Length:4][Depth:4][TailLen:4][Root:8][Tail:8] = 32 bytes
    // - Tag = 1 (large array)
    // - Depth = trie depth (0 = leaf only, 1 = node→leaf, etc.)
    // - TailLen = elements in tail buffer (0-32)
    // - Root = pointer to trie root node/leaf (0 if empty)
    // - Tail = pointer to tail buffer (always allocated)
    // -------------------------------------------------------------------------

    // Allocate trie leaf (32 x 4-byte compressed values = 128 bytes)
    def "__trie_leaf_alloc" <@ fun () ->
        let baseAddr = allocPtr()
        let newPtr = baseAddr + Sizes.TrieLeaf
        allocPtrSet newPtr |> ignore
        baseAddr
    @>

    // Allocate trie internal node (32 x 8-byte child pointers = 256 bytes)
    // NOTE: Does NOT zero-initialize - caller must set children before use
    def "__trie_node_alloc" <@ fun () ->
        let baseAddr = allocPtr()
        let newPtr = baseAddr + Sizes.TrieNode
        allocPtrSet newPtr |> ignore
        baseAddr
    @>

    // Allocate large array header + tail buffer
    // Returns heap pointer (tag=000, 8-byte aligned)
    def "__large_arr_alloc" <@ fun (length: int64) (tailLen: int64) ->
        let headerAddr = allocPtr()
        let tailAddr = headerAddr + Sizes.LargeArrayHeader  // Header is 32 bytes
        let newPtr = tailAddr + Sizes.TailBuffer            // Tail buffer is 128 bytes
        allocPtrSet newPtr |> ignore
        // Initialize header using TypedPtr
        let hdr: Ptr<LargeArrayHeader> = ptr headerAddr
        (hdr .*-> fun h -> h.Tag) *<- 5  // HeapTag.Array(4) + LargeArrayTag(1) = 5
        (hdr .*-> fun h -> h.Length) *<- int32 length
        (hdr .*-> fun h -> h.Depth) *<- 0
        (hdr .*-> fun h -> h.TailLen) *<- int32 tailLen
        (hdr .*-> fun h -> h.Root) *<- 0L
        (hdr .*-> fun h -> h.Tail) *<- tailAddr
        headerAddr  // Return heap pointer (tag=000, 8-byte aligned)
    @>

    // Get element from trie leaf by local index (0-31)
    // Uses pointer arithmetic since index is variable
    def "__trie_leaf_get" <@ fun (leafAddr: int64) (localIdx: int64) ->
        let elemPtr: Ptr<JsArrayElem> = ptr (leafAddr + localIdx * 4L)
        let compressed = int64 ((elemPtr .*-> fun e -> e.Value) |> deref)
        let signbit = (compressed >>> 31) &&& 1L
        compressed ||| (signbit * 0xFFFFFFFF00000000L)
    @>

    // Set element in trie leaf by local index (0-31)
    def "__trie_leaf_set" <@ fun (leafAddr: int64) (localIdx: int64) (value: int64) ->
        let elemPtr: Ptr<JsArrayElem> = ptr (leafAddr + localIdx * 4L)
        (elemPtr .*-> fun e -> e.Value) *<- int32 (value &&& 0xFFFFFFFFL)
        value
    @>

    // Get child pointer from trie node by index (0-31)
    // TrieNode children are 64-bit pointers accessed by variable index
    def "__trie_node_get" <@ fun (nodeAddr: int64) (childIdx: int64) ->
        let childPtr: Ptr<ArgumentsElem> = ptr (nodeAddr + childIdx * 8L)
        (childPtr .*-> fun c -> c.Value) |> deref
    @>

    // Set child pointer in trie node by index (0-31)
    def "__trie_node_set" <@ fun (nodeAddr: int64) (childIdx: int64) (childVal: int64) ->
        let childPtr: Ptr<ArgumentsElem> = ptr (nodeAddr + childIdx * 8L)
        (childPtr .*-> fun c -> c.Value) *<- childVal
        childVal
    @>

    // Get element from large array by index (handles trie traversal)
    // For now, only supports depth 0 and 1 (up to 1024 elements in trie + tail)
    // With 3-bit tagging: idx is Smi (>>> 3), arr is heap pointer (tag=000)
    def "__large_arr_get" <@ fun (arr: int64) (idx: int64) ->
        let rawIdx = idx >>> 3  // Smi to raw (3-bit tag)
        let hdr: Ptr<LargeArrayHeader> = ptr arr  // arr is raw address with tag=000
        let len = int64 ((hdr .*-> fun h -> h.Length) |> deref)
        let depth = int64 ((hdr .*-> fun h -> h.Depth) |> deref)
        let tailLen = int64 ((hdr .*-> fun h -> h.TailLen) |> deref)
        let rootAddr = (hdr .*-> fun h -> h.Root) |> deref
        let tailAddr = (hdr .*-> fun h -> h.Tail) |> deref

        // Number of elements in trie (not in tail)
        let trieLen = len - tailLen

        // Check if index is in tail
        if rawIdx >= trieLen then
            // Access tail buffer
            let tailIdx = rawIdx - trieLen
            let elemPtr: Ptr<JsArrayElem> = ptr (tailAddr + tailIdx * 4L)
            let compressed = int64 ((elemPtr .*-> fun e -> e.Value) |> deref)
            let signbit = (compressed >>> 31) &&& 1L
            compressed ||| (signbit * 0xFFFFFFFF00000000L)
        else
            // Access trie
            if depth = 0L then
                // Depth 0: root is a leaf
                let elemPtr: Ptr<JsArrayElem> = ptr (rootAddr + rawIdx * 4L)
                let compressed = int64 ((elemPtr .*-> fun e -> e.Value) |> deref)
                let signbit = (compressed >>> 31) &&& 1L
                compressed ||| (signbit * 0xFFFFFFFF00000000L)
            else
                // Depth 1+: traverse trie
                // For depth 1: child = (idx >> 5) & 31, leafIdx = idx & 31
                let childIdx = (rawIdx >>> 5) &&& 31L
                let leafIdx = rawIdx &&& 31L
                let nodeChildPtr: Ptr<ArgumentsElem> = ptr (rootAddr + childIdx * 8L)
                let leafAddr = (nodeChildPtr .*-> fun c -> c.Value) |> deref
                let elemPtr: Ptr<JsArrayElem> = ptr (leafAddr + leafIdx * 4L)
                let compressed = int64 ((elemPtr .*-> fun e -> e.Value) |> deref)
                let signbit = (compressed >>> 31) &&& 1L
                compressed ||| (signbit * 0xFFFFFFFF00000000L)
    @>

    // Set element in large array by index
    // With 3-bit tagging: idx is Smi (>>> 3), arr is heap pointer (tag=000)
    def "__large_arr_set" <@ fun (arr: int64) (idx: int64) (value: int64) ->
        let rawIdx = idx >>> 3  // Smi to raw (3-bit tag)
        let hdr: Ptr<LargeArrayHeader> = ptr arr  // arr is raw address with tag=000
        let len = int64 ((hdr .*-> fun h -> h.Length) |> deref)
        let depth = int64 ((hdr .*-> fun h -> h.Depth) |> deref)
        let tailLen = int64 ((hdr .*-> fun h -> h.TailLen) |> deref)
        let rootAddr = (hdr .*-> fun h -> h.Root) |> deref
        let tailAddr = (hdr .*-> fun h -> h.Tail) |> deref

        let trieLen = len - tailLen

        if rawIdx >= trieLen then
            // Set in tail buffer
            let tailIdx = rawIdx - trieLen
            let elemPtr: Ptr<JsArrayElem> = ptr (tailAddr + tailIdx * 4L)
            (elemPtr .*-> fun e -> e.Value) *<- int32 (value &&& 0xFFFFFFFFL)
            value
        else
            // Set in trie
            if depth = 0L then
                let elemPtr: Ptr<JsArrayElem> = ptr (rootAddr + rawIdx * 4L)
                (elemPtr .*-> fun e -> e.Value) *<- int32 (value &&& 0xFFFFFFFFL)
                value
            else
                let childIdx = (rawIdx >>> 5) &&& 31L
                let leafIdx = rawIdx &&& 31L
                let nodeChildPtr: Ptr<ArgumentsElem> = ptr (rootAddr + childIdx * 8L)
                let leafAddr = (nodeChildPtr .*-> fun c -> c.Value) |> deref
                let elemPtr: Ptr<JsArrayElem> = ptr (leafAddr + leafIdx * 4L)
                (elemPtr .*-> fun e -> e.Value) *<- int32 (value &&& 0xFFFFFFFFL)
                value
    @>

    // Push to large array (append to tail, flush if full)
    // Returns the new length as Smi (3-bit tag)
    def "__large_arr_push" <@ fun (arr: int64) (value: int64) ->
        let hdr: Ptr<LargeArrayHeader> = ptr arr  // arr is raw address with tag=000
        let len = int64 ((hdr .*-> fun h -> h.Length) |> deref)
        let tailLen = int64 ((hdr .*-> fun h -> h.TailLen) |> deref)
        let tailAddr = (hdr .*-> fun h -> h.Tail) |> deref

        // Store value in tail at tailLen position
        let elemPtr: Ptr<JsArrayElem> = ptr (tailAddr + tailLen * 4L)
        (elemPtr .*-> fun e -> e.Value) *<- int32 (value &&& 0xFFFFFFFFL)

        // Increment tailLen and len
        let newTailLen = tailLen + 1L
        let newLen = len + 1L
        (hdr .*-> fun h -> h.Length) *<- int32 newLen
        (hdr .*-> fun h -> h.TailLen) *<- int32 newTailLen

        // TODO: Handle tail overflow (flush to trie when tailLen = 32)
        // For now, just leave it - will need to implement flush later

        (newLen <<< 3) ||| 1L  // Return as Smi (3-bit tag: (val << 3) | 001)
    @>

    // =========================================================================
    // Promise operations
    // With 3-bit tagging: heap pointers have tag=000 (no untagging needed)
    // =========================================================================

    // Promise layout (uniform header):
    // [header:4][shapeId:4][state:4][value:4][continuation:4] = 24 bytes
    def "__promise_create" <@ fun () ->
        let baseAddr = allocPtr()
        allocPtrSet (baseAddr + PromiseSize) |> ignore
        store32 baseAddr PromiseHeaderVal |> ignore            // header: tag=2(Object), slotCount=4
        store32 (baseAddr + 4L) 0L |> ignore                  // shapeId = 0
        store32 (baseAddr + PromiseStateOffset) (int64 StatePending) |> ignore
        store32 (baseAddr + PromiseValueOffset) 0L |> ignore
        store32 (baseAddr + PromiseContinuationOffset) 0L |> ignore
        baseAddr  // Return heap pointer (tag=000, 8-byte aligned)
    @>

    def "__promise_get_state" <@ fun (promise: int64) ->
        load32 (promise + PromiseStateOffset)
    @>

    def "__promise_get_value" <@ fun (promise: int64) ->
        let compressed = load32 (promise + PromiseValueOffset)
        let signbit = (compressed >>> 31) &&& 1L
        compressed ||| (signbit * 0xFFFFFFFF00000000L)
    @>

    def "__promise_set_continuation" <@ fun (promise: int64) (cont: int64) ->
        store32 (promise + PromiseContinuationOffset) cont |> ignore
        0L
    @>

    def "__promise_get_continuation" <@ fun (promise: int64) ->
        load32 (promise + PromiseContinuationOffset)
    @>

    def "__promise_reject" <@ fun (promise: int64) (error: int64) ->
        let state = load32 (promise + PromiseStateOffset)
        if state = (int64 StatePending) then
            store32 (promise + PromiseStateOffset) (int64 StateRejected) |> ignore
            store32 (promise + PromiseValueOffset) (error &&& 0xFFFFFFFFL) |> ignore
            1L
        else
            0L
    @>

    // Resolve promise - enqueues continuation to microtask queue
    def "__promise_resolve" <@ fun (ctxPtr: int64) (promise: int64) (value: int64) ->
        let state = load32 (promise + PromiseStateOffset)
        if state = (int64 StatePending) then
            store32 (promise + PromiseStateOffset) (int64 StateResolved) |> ignore
            store32 (promise + PromiseValueOffset) (value &&& 0xFFFFFFFFL) |> ignore
            let cont = load32 (promise + PromiseContinuationOffset)
            if cont <> 0L then
                let headPtr = ctxPtr + QueueOffsets.Head
                let tailPtr = ctxPtr + QueueOffsets.Tail
                let nodeAddr = allocPtr()
                allocPtrSet (nodeAddr + MicrotaskNodeSize) |> ignore
                let node: Ptr<MicrotaskNode> = ptr nodeAddr
                (node .*-> fun n -> n.Callback) *<- cont
                (node .*-> fun n -> n.Arg) *<- value
                (node .*-> fun n -> n.Next) *<- 0L
                let tail = load64 tailPtr
                if tail = 0L then
                    store64 headPtr nodeAddr |> ignore
                    store64 tailPtr nodeAddr |> ignore
                else
                    let tailNode: Ptr<MicrotaskNode> = ptr tail
                    (tailNode .*-> fun n -> n.Next) *<- nodeAddr
                    store64 tailPtr nodeAddr |> ignore
            1L
        else
            0L
    @>

    // =========================================================================
    // Microtask operations
    // =========================================================================

    def "__microtask_enqueue" <@ fun (headPtr: int64) (tailPtr: int64) (callback: int64) (arg: int64) ->
        let nodeAddr = allocPtr()
        allocPtrSet (nodeAddr + MicrotaskNodeSize) |> ignore
        let node: Ptr<MicrotaskNode> = ptr nodeAddr
        (node .*-> fun n -> n.Callback) *<- callback
        (node .*-> fun n -> n.Arg) *<- arg
        (node .*-> fun n -> n.Next) *<- 0L
        let tail = load64 tailPtr
        if tail = 0L then
            store64 headPtr nodeAddr |> ignore
            store64 tailPtr nodeAddr |> ignore
        else
            let tailNode: Ptr<MicrotaskNode> = ptr tail
            (tailNode .*-> fun n -> n.Next) *<- nodeAddr
            store64 tailPtr nodeAddr |> ignore
        0L
    @>

    def "__microtask_process_all" <@ fun (headPtr: int64) (tailPtr: int64) ->
        let mutable current = load64 headPtr
        store64 headPtr 0L |> ignore
        store64 tailPtr 0L |> ignore
        while current <> 0L do
            let node: Ptr<MicrotaskNode> = ptr current
            let callback = (node .*-> fun n -> n.Callback) |> deref
            let arg = (node .*-> fun n -> n.Arg) |> deref
            let next = (node .*-> fun n -> n.Next) |> deref
            QMarkers.callIndirect1 callback arg |> ignore
            current <- next
        0L
    @>

    printfn "Defined %d intrinsics" registry.Intrinsics.Count
    registry

/// Lookup intrinsic
let tryFind (registry: IntrinsicRegistry) (name: string) : Intrinsic option =
    match registry.Intrinsics.TryGetValue(name) with
    | true, intr -> Some intr
    | _ -> None

// ============================================================================
// Compile-time helpers (F# code that runs during compilation, not runtime)
// These are acceptable because they run at compile time to set up IC data
// ============================================================================

/// Write a shape descriptor directly (compile-time only)
/// Used during JS compilation to pre-register shapes for IC initialization
/// ObjectSize uses 32-bit layout: 4 + propCount * 4 (rounded up to 8)
/// Shape ID format: (counter << 8) | HeapTag, so table index is (shapeId >> 8)
let writeShapeDescriptor (shapeTableBase: int64) (shapeId: int64) (props: (int64 * int) list) =
    let tableIndex = shapeId >>> 8  // Extract counter from packed ID
    let descAddr = nativeint (shapeTableBase + tableIndex * int64 ShapeDescriptorSize)
    let propCount = List.length props

    // Write header
    Marshal.WriteInt32(descAddr, propCount)
    // Object size: 8-byte header + propCount * 4-byte slots, rounded up to 8
    let rawSize = 8 + propCount * 4
    let objSize = (rawSize + 7) &&& ~~~7
    Marshal.WriteInt32(descAddr + 4n, objSize)
    Marshal.WriteInt64(descAddr + 8n, 0L)  // padding

    // Write property descriptors
    props |> List.iteri (fun i (nameHash, slotIndex) ->
        let propDescAddr = descAddr + 16n + nativeint (i * 16)
        Marshal.WriteInt64(propDescAddr, nameHash)
        Marshal.WriteInt32(propDescAddr + 8n, slotIndex)
        Marshal.WriteInt32(propDescAddr + 12n, 0)
    )

/// Write IC data directly (compile-time only)
/// Used during JS compilation to initialize IC slots
/// ByteOffset: 8-byte header + slotIndex * 4 (32-bit slots)
let writeICData (icAddr: int64) (shapeId: int64) (slotIndex: int) =
    let addrPtr = nativeint icAddr
    Marshal.WriteInt64(addrPtr, shapeId)
    Marshal.WriteInt32(addrPtr + 8n, 8 + slotIndex * 4)  // 8-byte header, 32-bit slots

// ============================================================================
// IC Slow Path Intrinsic
// Defined as System F# quotation, compiled to native code
// ============================================================================

/// Property name hash function (FNV-1a style)
let hashPropertyName (name: string) : int64 =
    let mutable hash = 0xcbf29ce484222325UL  // FNV offset basis
    for c in name do
        hash <- hash ^^^ uint64 c
        hash <- hash * 0x100000001b3UL  // FNV prime
    int64 hash

/// Create the IC slow path intrinsic using struct/array accessors
/// This scans shape descriptors to find property, updates IC, returns value
/// Parameters: obj, propHash, icDataAddr
/// ctxAddr is baked in as a constant
/// Object layout: [shape:4][slot0:4][slot1:4]... (32-bit compressed slots)
let createICSlowPathIntrinsic (ctxAddr: int64) : Intrinsic =
    // Pre-compute field offsets for use in quotation
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    // ICDataAllocator uses PolyICData layout even for monomorphic IC
    // Entry0.ShapeId is at offset 8, Entry0.ByteOffset is at offset 16
    let icShapeIdOffset = 8L  // PolyICData.Entry0.ShapeId
    let icByteOffsetOffset = 16L  // PolyICData.Entry0.ByteOffset
    let shapeDescSize = int64 ShapeDescriptorSize
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())

    let quot = <@
        fun (obj: int64) (propHash: int64) (icDataAddr: int64) ->
            // Convert offset to absolute address for heap access
            let ptr = obj + QMarkers.heapBase()
            let shapeIdRaw = load32 (ptr + 4L)  // shapeId at offset 4 (after uniform header)

            // Shape table lookup
            let shapeTableBase = load64 (ctxAddr + shapeTableOffset)
            let tableIndex = shapeIdRaw >>> 8
            let shapeDescAddr = shapeTableBase + tableIndex * shapeDescSize

            // Check descriptor 0
            let desc0Addr = shapeDescAddr + shapeHeaderSize
            let desc0Hash = load64 (desc0Addr + descNameHashOffset)
            if desc0Hash = propHash then
                let slot0 = load32 (desc0Addr + descSlotIndexOffset)
                let byteOff = 8L + slot0 * 4L
                let _ = store64 (icDataAddr + icShapeIdOffset) shapeIdRaw
                let _ = store32 (icDataAddr + icByteOffsetOffset) byteOff
                // Read 32-bit slot value (already an offset, zero-extended)
                load32 (ptr + byteOff)
            else
                // Check descriptor 1
                let desc1Addr = desc0Addr + propDescSize
                let desc1Hash = load64 (desc1Addr + descNameHashOffset)
                if desc1Hash = propHash then
                    let slot1 = load32 (desc1Addr + descSlotIndexOffset)
                    let byteOff = 8L + slot1 * 4L
                    let _ = store64 (icDataAddr + icShapeIdOffset) shapeIdRaw
                    let _ = store32 (icDataAddr + icByteOffsetOffset) byteOff
                    load32 (ptr + byteOff)
                else
                    // Check descriptor 2
                    let desc2Addr = desc1Addr + propDescSize
                    let desc2Hash = load64 (desc2Addr + descNameHashOffset)
                    if desc2Hash = propHash then
                        let slot2 = load32 (desc2Addr + descSlotIndexOffset)
                        let byteOff = 8L + slot2 * 4L
                        let _ = store64 (icDataAddr + icShapeIdOffset) shapeIdRaw
                        let _ = store32 (icDataAddr + icByteOffsetOffset) byteOff
                        load32 (ptr + byteOff)
                    else
                        // Check descriptor 3
                        let desc3Addr = desc2Addr + propDescSize
                        let desc3Hash = load64 (desc3Addr + descNameHashOffset)
                        if desc3Hash = propHash then
                            let slot3 = load32 (desc3Addr + descSlotIndexOffset)
                            let byteOff = 8L + slot3 * 4L
                            let _ = store64 (icDataAddr + icShapeIdOffset) shapeIdRaw
                            let _ = store32 (icDataAddr + icByteOffsetOffset) byteOff
                            load32 (ptr + byteOff)
                        else
                            // Not found
                            3L
    @>
    defineIntrinsic "__ic_slow_get" quot.Raw

/// Create the polymorphic IC slow path intrinsic
/// Supports multiple shape entries with FIFO eviction when full
/// Parameters: obj, propHash, icDataAddr
/// ctxAddr is baked in as a constant
let createPolyICSlowPathIntrinsic (ctxAddr: int64) : Intrinsic =
    // Pre-compute field offsets
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())

    // PolyICData offsets
    let entryCountOffset = int64 (Marshal.OffsetOf<PolyICData>("EntryCount"))
    let stateOffset = int64 (Marshal.OffsetOf<PolyICData>("State"))
    let entry0Offset = int64 (Marshal.OffsetOf<PolyICData>("Entry0"))
    let entrySize = int64 (Marshal.SizeOf<PolyICEntry>())  // 16 bytes

    // PolyICEntry offsets
    let entryShapeIdOffset = int64 (Marshal.OffsetOf<PolyICEntry>("ShapeId"))
    let entryByteOffsetOffset = int64 (Marshal.OffsetOf<PolyICEntry>("ByteOffset"))

    let quot = <@
        fun (obj: int64) (propHash: int64) (icDataAddr: int64) ->
            // Convert offset to absolute address for heap access
            let ptr = obj + QMarkers.heapBase()
            let shapeIdRaw = load32 (ptr + 4L)  // shapeId at offset 4 (after uniform header)

            // Get shape table base from context
            let shapeTableBase = load64 (ctxAddr + shapeTableOffset)

            // Shape ID format: (counter << 8) | HeapTag, so table index is (shapeId >> 8)
            let tableIndex = shapeIdRaw >>> 8

            // Calculate shape descriptor address
            let shapeDescAddr = shapeTableBase + tableIndex * shapeDescSize

            // Read property count
            let propCount = load32 (shapeDescAddr + propCountOffset)

            // Scan descriptors to find property
            let mutable i = 0L
            let mutable found = 0L
            let mutable foundSlot = 0L

            while i < propCount && found = 0L do
                let descAddr = shapeDescAddr + shapeHeaderSize + i * propDescSize
                let descHash = load64 (descAddr + descNameHashOffset)
                if descHash = propHash then
                    found <- 1L
                    foundSlot <- load32 (descAddr + descSlotIndexOffset)
                i <- i + 1L

            if found = 1L then
                let byteOffset = 8L + foundSlot * 4L

                // Read current entry count
                let entryCount = load32 (icDataAddr + entryCountOffset)

                if entryCount < 4L then
                    // Add new entry at entryCount position
                    let newEntryAddr = icDataAddr + entry0Offset + entryCount * entrySize
                    let _ = store64 (newEntryAddr + entryShapeIdOffset) shapeIdRaw
                    let _ = store32 (newEntryAddr + entryByteOffsetOffset) byteOffset

                    // Increment entry count
                    let _ = store32 (icDataAddr + entryCountOffset) (entryCount + 1L)

                    // Update state: 0->1 (mono), 1->2 (poly), 2->2, 3->3
                    let state = load32 (icDataAddr + stateOffset)
                    if state < 2L then
                        let _ = store32 (icDataAddr + stateOffset) (state + 1L)
                        ()
                else
                    // IC is full (megamorphic) - FIFO eviction
                    // Shift entries 1,2,3 → 0,1,2, add new at position 3
                    let entry1Addr = icDataAddr + entry0Offset + entrySize
                    let entry2Addr = icDataAddr + entry0Offset + 2L * entrySize
                    let entry3Addr = icDataAddr + entry0Offset + 3L * entrySize
                    let entry0Addr = icDataAddr + entry0Offset

                    // Copy entry1 -> entry0
                    let e1Shape = load64 (entry1Addr + entryShapeIdOffset)
                    let e1Offset = load32 (entry1Addr + entryByteOffsetOffset)
                    let _ = store64 (entry0Addr + entryShapeIdOffset) e1Shape
                    let _ = store32 (entry0Addr + entryByteOffsetOffset) e1Offset

                    // Copy entry2 -> entry1
                    let e2Shape = load64 (entry2Addr + entryShapeIdOffset)
                    let e2Offset = load32 (entry2Addr + entryByteOffsetOffset)
                    let _ = store64 (entry1Addr + entryShapeIdOffset) e2Shape
                    let _ = store32 (entry1Addr + entryByteOffsetOffset) e2Offset

                    // Copy entry3 -> entry2
                    let e3Shape = load64 (entry3Addr + entryShapeIdOffset)
                    let e3Offset = load32 (entry3Addr + entryByteOffsetOffset)
                    let _ = store64 (entry2Addr + entryShapeIdOffset) e3Shape
                    let _ = store32 (entry2Addr + entryByteOffsetOffset) e3Offset

                    // Write new entry at position 3
                    let _ = store64 (entry3Addr + entryShapeIdOffset) shapeIdRaw
                    let _ = store32 (entry3Addr + entryByteOffsetOffset) byteOffset

                    // Mark as megamorphic
                    let _ = store32 (icDataAddr + stateOffset) 3L
                    ()

                // Load and return property value (already an offset, no sign-extension)
                load32 (ptr + byteOffset)
            else
                3L  // Property not found - return undefined (tag 011 = 3)
    @>
    defineIntrinsic "__poly_ic_slow_get" quot.Raw

// ============================================================================
// System F# Intrinsics for Runtime Context Management
// These replace F# runtime code with compiled native code
// ============================================================================

/// Allocate a shape in the shape table (System F# - compiles to native)
/// Parameters: ctxAddr, propCount
/// Returns: shapeId
/// ObjectSize uses 32-bit layout: 4 + propCount * 4 (rounded up to 8)
let createAllocateShapeIntrinsic (ctxAddr: int64) : Intrinsic =
    let shapeCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeCount"))
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let objectSizeFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("ObjectSize"))
    let shapeDescSize = int64 ShapeDescriptorSize

    let quot = <@
        fun (propCount: int64) ->
            // Read current shape count (this becomes the new shape ID)
            let shapeId = load64 (ctxAddr + shapeCountOffset)

            // Increment shape count
            let _ = store64 (ctxAddr + shapeCountOffset) (shapeId + 1L)

            // Get shape table base
            let shapeTableBase = load64 (ctxAddr + shapeTableOffset)

            // Calculate shape descriptor address
            let shapeDescAddr = shapeTableBase + shapeId * shapeDescSize

            // Initialize header: PropCount
            let _ = store32 (shapeDescAddr + propCountFieldOffset) propCount

            // Initialize header: ObjectSize = 4 + propCount * 4 (32-bit slots)
            // Round up to 8-byte alignment: (rawSize + 7) & ~7
            let rawSize = 4L + propCount * 4L
            let objSize = (rawSize + 7L) &&& ~~~7L
            let _ = store32 (shapeDescAddr + objectSizeFieldOffset) objSize

            shapeId
    @>
    defineIntrinsic "__allocate_shape" quot.Raw

/// Add a property descriptor to a shape (System F# - compiles to native)
/// Parameters: shapeDescAddr, propIndex, nameHash, slotIndex
let createAddPropDescIntrinsic () : Intrinsic =
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let nameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let slotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))

    let quot = <@
        fun (shapeDescAddr: int64) (propIndex: int64) (nameHash: int64) (slotIndex: int64) ->
            // Calculate descriptor address
            let descAddr = shapeDescAddr + shapeHeaderSize + propIndex * propDescSize

            // Write NameHash
            let _ = store64 (descAddr + nameHashOffset) nameHash

            // Write SlotIndex
            let _ = store32 (descAddr + slotIndexOffset) slotIndex

            0L  // Return unit
    @>
    defineIntrinsic "__add_prop_desc" quot.Raw

/// Set a property on an object by string name at runtime
/// Hashes the string, creates a new shape with the property, writes value
/// Parameters: obj (heap offset), nameStr (tagged string ptr), value, slotIdx (which slot to use)
/// ctxAddr is baked in as a constant
/// Returns: the value
let createObjSetPropIntrinsic (ctxAddr: int64) : Intrinsic =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let shapeCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeCount"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let objectSizeFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("ObjectSize"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let heapTagObject = 2L

    let quot = <@
        fun (obj: int64) (nameStr: int64) (value: int64) ->
            // 1. Hash the string property name (FNV-1a)
            // String layout: [header:4][bytes...] where header upper 16 bits = length
            // nameStr is tagged heap ptr, untag by masking off low 3 bits
            let strPtr = (nameStr &&& ~~~7L) + QMarkers.heapBase()
            let strLen = load32 strPtr >>> 16  // length from header upper 16 bits
            let mutable hash = (~~~0x340d631b7bdddcdaL)  // 0xcbf29ce484222325 as int64
            let mutable i = 0L
            while i < strLen do
                let ch = load8 (strPtr + 4L + i)  // bytes start at offset 4
                hash <- hash ^^^ ch
                hash <- hash * 0x100000001b3L
                i <- i + 1L

            // 2. Get shape table and allocate a new shape
            let shapeTableBase = load64 (ctxAddr + shapeTableOffset)
            let newShapeCounter = load64 (ctxAddr + shapeCountOffset)
            let _ = store64 (ctxAddr + shapeCountOffset) (newShapeCounter + 1L)

            // New shape ID: (counter << 8) | HeapTag.Object
            let newShapeId = (newShapeCounter <<< 8) ||| heapTagObject

            // 3. Read current shape to copy its descriptors
            let absPtr = obj + QMarkers.heapBase()
            let curShapeId = load32 (absPtr + 4L)  // shapeId at offset 4 (after uniform header)
            let curTableIdx = curShapeId >>> 8
            let curDescAddr = shapeTableBase + curTableIdx * shapeDescSize
            let curPropCount = load32 (curDescAddr + propCountFieldOffset)

            // 4. Initialize new shape descriptor
            // Slot index for new property = curPropCount (next available slot)
            let newDescAddr = shapeTableBase + newShapeCounter * shapeDescSize
            let newPropCount = curPropCount + 1L
            let _ = store32 (newDescAddr + propCountFieldOffset) newPropCount
            let rawSize = 4L + newPropCount * 4L
            let objSize = (rawSize + 7L) &&& ~~~7L
            let _ = store32 (newDescAddr + objectSizeFieldOffset) objSize

            // 5. Copy existing property descriptors from old shape
            let mutable j = 0L
            while j < curPropCount do
                let srcDesc = curDescAddr + shapeHeaderSize + j * propDescSize
                let dstDesc = newDescAddr + shapeHeaderSize + j * propDescSize
                let _ = store64 (dstDesc + descNameHashOffset) (load64 (srcDesc + descNameHashOffset))
                let _ = store32 (dstDesc + descSlotIndexOffset) (load32 (srcDesc + descSlotIndexOffset))
                j <- j + 1L

            // 6. Add new property descriptor (slot = curPropCount)
            let newPropDesc = newDescAddr + shapeHeaderSize + curPropCount * propDescSize
            let _ = store64 (newPropDesc + descNameHashOffset) hash
            let _ = store32 (newPropDesc + descSlotIndexOffset) curPropCount

            // 7. Update object's shape to new shape (32-bit at offset 4)
            let _ = store32 (absPtr + 4L) newShapeId

            // 8. Write value to slot (slot offset = 8 + curPropCount * 4)
            let slotAddr = absPtr + 8L + curPropCount * 4L
            let _ = store32 slotAddr value

            value
    @>
    defineIntrinsic "__obj_set_prop" quot.Raw

/// Allocate IC data slot (System F# - compiles to native) - monomorphic version
/// Parameters: ctxAddr, shapeId, slotIndex
/// Returns: IC data address
/// ByteOffset uses 32-bit slot layout: 4 + slotIndex * 4
let createAllocateICIntrinsic (ctxAddr: int64) : Intrinsic =
    let icDataBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ICDataBase"))
    let icSlotCounterOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ICSlotCount"))
    let icDataSize = int64 (Marshal.SizeOf<ICData>())

    let quot = <@
        fun (shapeId: int64) (slotIndex: int64) ->
            // Read current IC slot counter
            let icSlot = load64 (ctxAddr + icSlotCounterOffset)

            // Increment counter
            let _ = store64 (ctxAddr + icSlotCounterOffset) (icSlot + 1L)

            // Get IC data base
            let icDataBase = load64 (ctxAddr + icDataBaseOffset)

            // Calculate IC data address
            let icAddr = icDataBase + icSlot * icDataSize

            // Initialize: CachedShapeId (64-bit for fast path comparison)
            let _ = store64 icAddr shapeId

            // Initialize: ByteOffset (at offset 8 after 64-bit shapeId) = object header + slotIndex * slot size
            let byteOffset = Offsets.ObjectSlots + slotIndex * Sizes.ObjectSlot
            let _ = store32 (icAddr + 8L) byteOffset  // 8L = sizeof(CachedShapeId)

            icAddr
    @>
    defineIntrinsic "__allocate_ic" quot.Raw

/// Allocate polymorphic IC data slot (System F# - compiles to native)
/// Parameters: shapeId, slotIndex
/// Returns: IC data address
/// Initializes with one entry (monomorphic state)
let createAllocatePolyICIntrinsic (ctxAddr: int64) : Intrinsic =
    let icDataBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ICDataBase"))
    let icSlotCounterOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ICSlotCount"))
    let icDataSize = int64 PolyICDataSize  // 72 bytes

    // PolyICData offsets
    let entryCountOffset = int64 (Marshal.OffsetOf<PolyICData>("EntryCount"))
    let stateOffset = int64 (Marshal.OffsetOf<PolyICData>("State"))
    let entry0Offset = int64 (Marshal.OffsetOf<PolyICData>("Entry0"))
    let entryShapeIdOffset = int64 (Marshal.OffsetOf<PolyICEntry>("ShapeId"))
    let entryByteOffsetOffset = int64 (Marshal.OffsetOf<PolyICEntry>("ByteOffset"))

    let quot = <@
        fun (shapeId: int64) (slotIndex: int64) ->
            // Read current IC slot counter
            let icSlot = load64 (ctxAddr + icSlotCounterOffset)

            // Increment counter
            let _ = store64 (ctxAddr + icSlotCounterOffset) (icSlot + 1L)

            // Get IC data base
            let icDataBase = load64 (ctxAddr + icDataBaseOffset)

            // Calculate IC data address
            let icAddr = icDataBase + icSlot * icDataSize

            // Initialize header: entryCount = 1, state = 1 (monomorphic)
            let _ = store32 (icAddr + entryCountOffset) 1L
            let _ = store32 (icAddr + stateOffset) 1L

            // Initialize first entry
            let entry0Addr = icAddr + entry0Offset
            let _ = store64 (entry0Addr + entryShapeIdOffset) shapeId
            let byteOffset = Offsets.ObjectSlots + slotIndex * Sizes.ObjectSlot
            let _ = store32 (entry0Addr + entryByteOffsetOffset) byteOffset

            icAddr
    @>
    defineIntrinsic "__allocate_poly_ic" quot.Raw

// ============================================================================
// Write Barrier for Generational GC (Old → New only)
// ============================================================================

/// Create write barrier intrinsic (System F# - compiles to native)
/// Called after writing a pointer to an object slot
/// Only marks card if: object is in OLD gen AND value points to YOUNG gen
/// Parameters: objPtr (untagged pointer), valuePtr (untagged pointer being written)
/// ctxAddr is baked in as a constant
let createWriteBarrierIntrinsic (ctxAddr: int64) : Intrinsic =
    let quot = <@
        fun (objPtr: int64) (valuePtr: int64) ->
            // Load ALL values upfront (CPS transform requires this for if branches)
            let youngFromBase = fieldGet<RuntimeContext, _> ctxAddr (fun c -> c.YoungFromBase)
            let youngSize = fieldGet<RuntimeContext, _> ctxAddr (fun c -> c.YoungSize)
            let youngEnd = youngFromBase + youngSize
            let oldGenBase = fieldGet<RuntimeContext, _> ctxAddr (fun c -> c.OldGenBase)
            let oldGenEnd = fieldGet<RuntimeContext, _> ctxAddr (fun c -> c.OldGenEnd)
            let heapBase = fieldGet<RuntimeContext, _> ctxAddr (fun c -> c.HeapBase)
            let cardTableBase = fieldGet<RuntimeContext, _> ctxAddr (fun c -> c.CardTableBase)
            let cardIndex = (objPtr - heapBase) >>> 9
            let cardAddr = cardTableBase + cardIndex

            // Only mark card if old→new write
            if objPtr >= oldGenBase && objPtr < oldGenEnd then
                if valuePtr >= youngFromBase && valuePtr < youngEnd then
                    let _ = store32 cardAddr 1L
                    ()

            0L
    @>
    defineIntrinsic "__write_barrier" quot.Raw

/// Create object set with write barrier (System F# - compiles to native)
/// Combines slot write with old→new write barrier check
/// Parameters: obj (tagged), slot_idx, value (tagged)
/// Returns: value (for chaining)
let createObjSetWithBarrierIntrinsic (ctxAddr: int64) : Intrinsic =
    let quot = <@
        fun (obj: int64) (slot_idx: int64) (value: int64) ->
            // Untag object and write slot
            let objPtr = obj
            let slotAddr = objPtr + Offsets.ObjectSlots + slot_idx * Sizes.ObjectSlot
            let compressed = value &&& 0xFFFFFFFFL
            let _ = store32 slotAddr compressed

            // Pre-load all values needed for write barrier (CPS scoping requirement)
            let youngFromBase = fieldGet<RuntimeContext, _> ctxAddr (fun c -> c.YoungFromBase)
            let youngSize = fieldGet<RuntimeContext, _> ctxAddr (fun c -> c.YoungSize)
            let youngEnd = youngFromBase + youngSize
            let oldGenBase = fieldGet<RuntimeContext, _> ctxAddr (fun c -> c.OldGenBase)
            let oldGenEnd = fieldGet<RuntimeContext, _> ctxAddr (fun c -> c.OldGenEnd)
            let heapBase = fieldGet<RuntimeContext, _> ctxAddr (fun c -> c.HeapBase)
            let cardTableBase = fieldGet<RuntimeContext, _> ctxAddr (fun c -> c.CardTableBase)
            let cardIndex = (objPtr - heapBase) >>> 9
            let cardAddr = cardTableBase + cardIndex

            // Write barrier: only if value is heap pointer AND old→new
            let isHeapPtr = value &&& 1L
            if isHeapPtr = 1L then
                let valuePtr = value                // Check old→new condition
                if objPtr >= oldGenBase && objPtr < oldGenEnd then
                    if valuePtr >= youngFromBase && valuePtr < youngEnd then
                        let _ = store32 cardAddr 1L
                        ()

            value
    @>
    defineIntrinsic "__obj_set_barrier" quot.Raw

/// Write polymorphic IC data directly (compile-time only)
/// Used during JS compilation to initialize IC slots
let writePolyICData (icAddr: int64) (shapeId: int64) (slotIndex: int) =
    let addrPtr = nativeint icAddr
    // EntryCount = 1
    Marshal.WriteInt32(addrPtr, 1)
    // State = 1 (monomorphic)
    Marshal.WriteInt32(addrPtr + 4n, 1)
    // Entry0.ShapeId
    Marshal.WriteInt64(addrPtr + 8n, shapeId)
    // Entry0.ByteOffset = ObjectSlots + slotIndex * ObjectSlot
    Marshal.WriteInt32(addrPtr + 16n, int Offsets.ObjectSlots + slotIndex * int Sizes.ObjectSlot)

// ============================================================================
// Generational Cheney Garbage Collector (System F#)
// ============================================================================

/// Forwarding pointer marker - stored in shape slot after object is copied
/// Uses a special value that can't be a valid shape ID
let ForwardingMarker = 0x7FFFFFFFL  // Max positive 32-bit value

/// Create the copy-object intrinsic (System F# - compiles to native)
/// Copies a single object from young from-space to to-space
/// Parameters: taggedPtr, youngFromBase, youngSize, shapeTableBase, freePtr
/// Returns: (newTaggedPtr, newFreePtr) packed as: newFreePtr << 32 | (newTaggedPtr & 0xFFFFFFFF)
/// (We pack two values since quotations can only return one value)
let createCopyObjectIntrinsic (shapeDescSize: int64) (objectSizeFieldOffset: int64) : Intrinsic =
    let quot = <@
        fun (taggedPtr: int64) (youngFromBase: int64) (youngSize: int64)
            (shapeTableBase: int64) (freePtr: int64) ->
            // Check if it's a heap pointer (LSB = 1)
            if (taggedPtr &&& 1L) = 0L then
                // Smi - return unchanged, freePtr unchanged
                // Pack: freePtr << 32 | taggedPtr (but taggedPtr is small smi, fits in 32 bits)
                (freePtr <<< 32) ||| (taggedPtr &&& 0xFFFFFFFFL)
            else
                let ptr = taggedPtr
                let youngFromEnd = youngFromBase + youngSize

                // Check if in young from-space
                if ptr < youngFromBase || ptr >= youngFromEnd then
                    // Not in from-space - return unchanged
                    (freePtr <<< 32) ||| (taggedPtr &&& 0xFFFFFFFFL)
                else
                    // Read shape header (32-bit)
                    let shapeRaw = load32 ptr
                    let shapeSignBit = shapeRaw &&& 0x80000000L
                    let shapeId = if shapeSignBit > 0L then shapeRaw ||| 0xFFFFFFFF00000000L else shapeRaw

                    // Check for forwarding pointer (shape = 0x7FFFFFFF)
                    if shapeId = 0x7FFFFFFFL then
                        // Already copied - forwarding pointer is in slot 0
                        let fwdRaw = load32 (ptr + Offsets.ObjectSlots)
                        let fwdSignBit = fwdRaw &&& 0x80000000L
                        let fwdPtr = if fwdSignBit > 0L then fwdRaw ||| 0xFFFFFFFF00000000L else fwdRaw
                        // Return tagged forwarding pointer, freePtr unchanged
                        let newTagged = fwdPtr ||| 1L
                        (freePtr <<< 32) ||| (newTagged &&& 0xFFFFFFFFL)
                    else
                        // Get object size from shape descriptor
                        let shapeDescAddr = shapeTableBase + shapeId * shapeDescSize
                        let objSize = load32 (shapeDescAddr + objectSizeFieldOffset)

                        // Copy object to freePtr (word by word, 4 bytes at a time)
                        // NOTE: Variables used in while loops must be declared mutable BEFORE the loop
                        let newPtr = freePtr
                        let mutable offset = 0L
                        let mutable w = 0L  // temp for word copy
                        while offset < objSize do
                            w <- load32 (ptr + offset)
                            let _ = store32 (newPtr + offset) w
                            offset <- offset + Sizes.ObjectSlot

                        // New free pointer
                        let newFreePtr = freePtr + objSize

                        // Install forwarding pointer in old location
                        let _ = store32 ptr 0x7FFFFFFFL  // ForwardingMarker
                        let _ = store32 (ptr + Offsets.ObjectSlots) (newPtr &&& 0xFFFFFFFFL)

                        // Return new tagged pointer and new freePtr
                        let newTagged = newPtr ||| 1L
                        (newFreePtr <<< 32) ||| (newTagged &&& 0xFFFFFFFFL)
    @>
    defineIntrinsic "__copy_object" quot.Raw

/// Create the Cheney GC intrinsic (System F# - compiles to native)
/// Implements generational copying collection for young generation
/// Parameters: rootStackBase, rootCount (roots are tagged pointers on stack)
/// ctxAddr is baked in as a constant
///
/// Algorithm:
/// 1. Swap from-space and to-space
/// 2. Copy roots to to-space (or follow forwarding pointers)
/// 3. Cheney scan: while scan < free, copy referenced objects
/// 4. Scan card table for old→young pointers, copy those too
/// 5. Update context: AllocPtr = free, swap semispace bases
///
/// IMPORTANT: All variables used in while loops must be declared MUTABLE before the loop.
/// The CPS transform's modifiedVars function includes all assigned variables, so new
/// bindings inside loops cause "not in scope" errors.
let createCheneyGCIntrinsic (ctxAddr: int64) : Intrinsic =
    // Context offsets
    let allocPtrOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AllocPtr"))
    let allocEndOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AllocEnd"))
    let youngFromBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("YoungFromBase"))
    let youngToBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("YoungToBase"))
    let youngSizeOffset = int64 (Marshal.OffsetOf<RuntimeContext>("YoungSize"))
    let oldGenBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("OldGenBase"))
    let oldAllocPtrOffset = int64 (Marshal.OffsetOf<RuntimeContext>("OldAllocPtr"))
    let oldGenEndOffset = int64 (Marshal.OffsetOf<RuntimeContext>("OldGenEnd"))
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let cardTableBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("CardTableBase"))
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))

    // Shape header offsets
    let objectSizeFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("ObjectSize"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let shapeDescSize = int64 ShapeDescriptorSize

    // Forwarding marker constant
    let fwdMarker = 0x7FFFFFFFL

    let quot = <@
        fun (rootStackBase: int64) (rootCount: int64) ->
            // Load current semispace pointers from context
            let youngFromBase = load64 (ctxAddr + youngFromBaseOffset)
            let youngToBase = load64 (ctxAddr + youngToBaseOffset)
            let youngSize = load64 (ctxAddr + youngSizeOffset)
            let youngFromEnd = youngFromBase + youngSize
            let oldGenBase = load64 (ctxAddr + oldGenBaseOffset)
            let oldGenEnd = load64 (ctxAddr + oldGenEndOffset)
            let shapeTableBase = load64 (ctxAddr + shapeTableOffset)
            let cardTableBase = load64 (ctxAddr + cardTableBaseOffset)
            let heapBase = load64 (ctxAddr + heapBaseOffset)

            // Initialize scan and free pointers at to-space base
            let mutable scanPtr = youngToBase
            let mutable freePtr = youngToBase

            // Pre-declare ALL loop variables to avoid "not in scope" errors
            // These are used across various copy loops
            let mutable copyOff = 0L      // offset for copy loops
            let mutable copyWord = 0L     // temp word for copying
            let mutable copyObjSize = 0L  // object size for copying
            let mutable copyNewPtr = 0L   // destination pointer for copying

            // ================================================================
            // Phase 1: Copy root objects
            // ================================================================
            let mutable rootIdx = 0L
            let mutable rootAddr = 0L
            let mutable taggedPtr = 0L
            let mutable newTagged = 0L
            let mutable ptr = 0L
            let mutable shapeRaw = 0L
            let mutable shapeSignBit = 0L
            let mutable shapeId = 0L
            let mutable fwdRaw = 0L
            let mutable fwdSignBit = 0L
            let mutable fwdPtrVal = 0L
            let mutable shapeDescAddr = 0L
            let mutable objSize = 0L
            let mutable newPtr = 0L

            while rootIdx < rootCount do
                rootAddr <- rootStackBase + rootIdx * 8L
                taggedPtr <- load64 rootAddr
                newTagged <- taggedPtr

                if (taggedPtr &&& 1L) = 1L then
                    ptr <- taggedPtr
                    if ptr >= youngFromBase && ptr < youngFromEnd then
                        shapeRaw <- load32 ptr
                        shapeSignBit <- shapeRaw &&& 0x80000000L
                        shapeId <- if shapeSignBit > 0L then shapeRaw ||| 0xFFFFFFFF00000000L else shapeRaw

                        if shapeId = fwdMarker then
                            // Forwarding pointer is stored in slot 0 (after header)
                            fwdRaw <- load32 (ptr + Sizes.ObjectHeader)
                            fwdSignBit <- fwdRaw &&& 0x80000000L
                            fwdPtrVal <- if fwdSignBit > 0L then fwdRaw ||| 0xFFFFFFFF00000000L else fwdRaw
                            newTagged <- fwdPtrVal ||| 1L
                        else
                            shapeDescAddr <- shapeTableBase + shapeId * shapeDescSize
                            objSize <- load32 (shapeDescAddr + objectSizeFieldOffset)
                            newPtr <- freePtr
                            copyOff <- 0L
                            while copyOff < objSize do
                                copyWord <- load32 (ptr + copyOff)
                                let _ = store32 (newPtr + copyOff) copyWord
                                copyOff <- copyOff + Sizes.ObjectSlot  // Copy 4 bytes at a time
                            freePtr <- freePtr + objSize
                            // Install forwarding pointer: marker in header, new address in slot 0
                            let _ = store32 ptr fwdMarker
                            let _ = store32 (ptr + Sizes.ObjectHeader) (newPtr &&& 0xFFFFFFFFL)
                            newTagged <- newPtr ||| 1L

                let _ = store64 rootAddr newTagged
                rootIdx <- rootIdx + 1L

            // ================================================================
            // Phase 2: Cheney scan - process copied objects
            // ================================================================
            let mutable scanShapeRaw = 0L
            let mutable scanShapeSignBit = 0L
            let mutable scanShapeId = 0L
            let mutable scanShapeDescAddr = 0L
            let mutable scanObjSize = 0L
            let mutable scanPropCount = 0L
            let mutable slotIdx = 0L
            let mutable slotAddr = 0L
            let mutable slotRaw = 0L
            let mutable slotSignBit = 0L
            let mutable slotVal = 0L
            let mutable newSlotVal = 0L
            let mutable slotPtr = 0L
            let mutable slotShapeRaw = 0L
            let mutable slotShapeSignBit = 0L
            let mutable slotShapeId = 0L
            let mutable slotShapeDescAddr = 0L
            let mutable slotObjSize = 0L

            while scanPtr < freePtr do
                scanShapeRaw <- load32 scanPtr
                scanShapeSignBit <- scanShapeRaw &&& 0x80000000L
                scanShapeId <- if scanShapeSignBit > 0L then scanShapeRaw ||| 0xFFFFFFFF00000000L else scanShapeRaw
                scanShapeDescAddr <- shapeTableBase + scanShapeId * shapeDescSize
                scanObjSize <- load32 (scanShapeDescAddr + objectSizeFieldOffset)
                scanPropCount <- load32 (scanShapeDescAddr + propCountFieldOffset)

                slotIdx <- 0L
                while slotIdx < scanPropCount do
                    // Slot address = object base + header + slot index * slot size
                    slotAddr <- scanPtr + Sizes.ObjectHeader + slotIdx * Sizes.ObjectSlot
                    slotRaw <- load32 slotAddr
                    slotSignBit <- slotRaw &&& 0x80000000L
                    slotVal <- if slotSignBit > 0L then slotRaw ||| 0xFFFFFFFF00000000L else slotRaw
                    newSlotVal <- slotVal

                    if (slotVal &&& 1L) = 1L then
                        slotPtr <- slotVal
                        if slotPtr >= youngFromBase && slotPtr < youngFromEnd then
                            slotShapeRaw <- load32 slotPtr
                            slotShapeSignBit <- slotShapeRaw &&& 0x80000000L
                            slotShapeId <- if slotShapeSignBit > 0L then slotShapeRaw ||| 0xFFFFFFFF00000000L else slotShapeRaw

                            if slotShapeId = fwdMarker then
                                // Follow forwarding pointer in slot 0
                                fwdRaw <- load32 (slotPtr + Sizes.ObjectHeader)
                                fwdSignBit <- fwdRaw &&& 0x80000000L
                                fwdPtrVal <- if fwdSignBit > 0L then fwdRaw ||| 0xFFFFFFFF00000000L else fwdRaw
                                newSlotVal <- fwdPtrVal ||| 1L
                            else
                                slotShapeDescAddr <- shapeTableBase + slotShapeId * shapeDescSize
                                slotObjSize <- load32 (slotShapeDescAddr + objectSizeFieldOffset)
                                newPtr <- freePtr
                                copyOff <- 0L
                                while copyOff < slotObjSize do
                                    copyWord <- load32 (slotPtr + copyOff)
                                    let _ = store32 (newPtr + copyOff) copyWord
                                    copyOff <- copyOff + Sizes.ObjectSlot
                                freePtr <- freePtr + slotObjSize
                                let _ = store32 slotPtr fwdMarker
                                let _ = store32 (slotPtr + Sizes.ObjectHeader) (newPtr &&& 0xFFFFFFFFL)
                                newSlotVal <- newPtr ||| 1L

                    let _ = store32 slotAddr (newSlotVal &&& 0xFFFFFFFFL)
                    slotIdx <- slotIdx + 1L

                scanPtr <- scanPtr + scanObjSize

            // ================================================================
            // Phase 3: Scan card table for old→young pointers
            // ================================================================
            let oldCardStart = (oldGenBase - heapBase) >>> 9
            let oldCardEnd = (oldGenEnd - heapBase) >>> 9
            let mutable cardIdx = oldCardStart
            let mutable cardAddr = 0L
            let mutable dirty = 0L
            let mutable regionStart = 0L
            let mutable regionEnd = 0L
            let mutable objPtr = 0L
            let mutable objShapeRaw = 0L
            let mutable objShapeSignBit = 0L
            let mutable objShapeId = 0L
            let mutable objShapeDescAddr = 0L
            let mutable cardObjSize = 0L
            let mutable cardPropCount = 0L
            let mutable cardSlotIdx = 0L
            let mutable cardSlotAddr = 0L
            let mutable cardSlotRaw = 0L
            let mutable cardSlotSignBit = 0L
            let mutable cardSlotVal = 0L
            let mutable newCardSlotVal = 0L
            let mutable cardSlotPtr = 0L
            let mutable csShapeRaw = 0L
            let mutable csShapeSignBit = 0L
            let mutable csShapeId = 0L
            let mutable csShapeDescAddr = 0L
            let mutable csObjSize = 0L
            let mutable advance = 0L

            while cardIdx < oldCardEnd do
                cardAddr <- cardTableBase + cardIdx
                dirty <- load32 cardAddr

                if dirty > 0L then
                    let _ = store32 cardAddr 0L  // Clear card
                    regionStart <- heapBase + cardIdx * 512L
                    regionEnd <- regionStart + 512L
                    objPtr <- regionStart

                    while objPtr < regionEnd && objPtr < oldGenEnd do
                        objShapeRaw <- load32 objPtr
                        objShapeSignBit <- objShapeRaw &&& 0x80000000L
                        objShapeId <- if objShapeSignBit > 0L then objShapeRaw ||| 0xFFFFFFFF00000000L else objShapeRaw

                        if objShapeId >= 0L && objShapeId < 1024L then
                            objShapeDescAddr <- shapeTableBase + objShapeId * shapeDescSize
                            cardObjSize <- load32 (objShapeDescAddr + objectSizeFieldOffset)
                            cardPropCount <- load32 (objShapeDescAddr + propCountFieldOffset)
                            cardSlotIdx <- 0L

                            while cardSlotIdx < cardPropCount do
                                // Slot address = object base + header + slot index * slot size
                                cardSlotAddr <- objPtr + Sizes.ObjectHeader + cardSlotIdx * Sizes.ObjectSlot
                                cardSlotRaw <- load32 cardSlotAddr
                                cardSlotSignBit <- cardSlotRaw &&& 0x80000000L
                                cardSlotVal <- if cardSlotSignBit > 0L then cardSlotRaw ||| 0xFFFFFFFF00000000L else cardSlotRaw
                                newCardSlotVal <- cardSlotVal

                                if (cardSlotVal &&& 1L) = 1L then
                                    cardSlotPtr <- cardSlotVal
                                    if cardSlotPtr >= youngFromBase && cardSlotPtr < youngFromEnd then
                                        csShapeRaw <- load32 cardSlotPtr
                                        csShapeSignBit <- csShapeRaw &&& 0x80000000L
                                        csShapeId <- if csShapeSignBit > 0L then csShapeRaw ||| 0xFFFFFFFF00000000L else csShapeRaw

                                        if csShapeId = fwdMarker then
                                            // Follow forwarding pointer in slot 0
                                            fwdRaw <- load32 (cardSlotPtr + Sizes.ObjectHeader)
                                            fwdSignBit <- fwdRaw &&& 0x80000000L
                                            fwdPtrVal <- if fwdSignBit > 0L then fwdRaw ||| 0xFFFFFFFF00000000L else fwdRaw
                                            newCardSlotVal <- fwdPtrVal ||| 1L
                                        else
                                            csShapeDescAddr <- shapeTableBase + csShapeId * shapeDescSize
                                            csObjSize <- load32 (csShapeDescAddr + objectSizeFieldOffset)
                                            newPtr <- freePtr
                                            copyOff <- 0L
                                            while copyOff < csObjSize do
                                                copyWord <- load32 (cardSlotPtr + copyOff)
                                                let _ = store32 (newPtr + copyOff) copyWord
                                                copyOff <- copyOff + Sizes.ObjectSlot
                                            freePtr <- freePtr + csObjSize
                                            let _ = store32 cardSlotPtr fwdMarker
                                            let _ = store32 (cardSlotPtr + Sizes.ObjectHeader) (newPtr &&& 0xFFFFFFFFL)
                                            newCardSlotVal <- newPtr ||| 1L

                                let _ = store32 cardSlotAddr (newCardSlotVal &&& 0xFFFFFFFFL)
                                cardSlotIdx <- cardSlotIdx + 1L

                            advance <- if cardObjSize < Sizes.ArrayHeader then Sizes.ArrayHeader else cardObjSize
                            objPtr <- objPtr + advance
                        else
                            // Skip 8 bytes (minimum object alignment) when shape is invalid
                            objPtr <- objPtr + Sizes.ArrayHeader

                cardIdx <- cardIdx + 1L

            // ================================================================
            // Phase 4: Swap semispaces and update context
            // ================================================================
            let _ = store64 (ctxAddr + youngFromBaseOffset) youngToBase
            let _ = store64 (ctxAddr + youngToBaseOffset) youngFromBase
            let _ = store64 (ctxAddr + allocPtrOffset) freePtr
            let _ = store64 (ctxAddr + allocEndOffset) (youngToBase + youngSize)

            // Return bytes copied
            freePtr - youngToBase
    @>
    defineIntrinsic "__cheney_gc" quot.Raw

// ============================================================================
// Prototype Chain Support - Direct Property Lookup
// ============================================================================

/// Create direct property lookup intrinsic (System F# - compiles to native)
/// Used by getPropertyWithProto for prototype chain walking
/// Does NOT update IC (we're already in slow path)
/// Parameters: obj (tagged), propHash
/// Returns: property value if found, undefined (0) otherwise
/// ctxAddr is baked in as a constant
let createLookupPropertyDirectIntrinsic (ctxAddr: int64) : Intrinsic =
    // Pre-compute field offsets
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())

    let quot = <@
        fun (obj: int64) (propHash: int64) ->
            // Get shape ID from object header (32-bit, sign-extend)
            let ptr = obj
            let shapeIdRaw = load32 ptr
            let shapeSignBit = shapeIdRaw &&& 0x80000000L
            let shapeId = if shapeSignBit > 0L then shapeIdRaw ||| 0xFFFFFFFF00000000L else shapeIdRaw

            // Get shape table base from context
            let shapeTableBase = load64 (ctxAddr + shapeTableOffset)

            // Calculate shape descriptor address
            let shapeDescAddr = shapeTableBase + shapeId * shapeDescSize

            // Read property count
            let propCount = load32 (shapeDescAddr + propCountOffset)

            // Scan descriptors to find property
            let mutable i = 0L
            let mutable found = 0L
            let mutable foundSlot = 0L

            while i < propCount && found = 0L do
                let descAddr = shapeDescAddr + shapeHeaderSize + i * propDescSize
                let descHash = load64 (descAddr + descNameHashOffset)
                if descHash = propHash then
                    found <- 1L
                    foundSlot <- load32 (descAddr + descSlotIndexOffset)
                i <- i + 1L

            if found = 1L then
                // Load 32-bit compressed property value and sign-extend
                let byteOffset = 8L + foundSlot * 4L
                let valueAddr = ptr + byteOffset
                let compressed = load32 valueAddr
                let signbit = compressed &&& 0x80000000L
                if signbit > 0L then compressed ||| 0xFFFFFFFF00000000L
                else compressed
            else
                // Property not found - return undefined (tag 011 = 3)
                3L
    @>
    defineIntrinsic "__lookup_property_direct" quot.Raw

/// Create hasOwnProperty lookup intrinsic (System F# - compiles to native)
/// Used by hasOwnProperty intrinsic
/// Parameters: obj (tagged), propHash
/// Returns: slot index if found (>= 0), -1 otherwise
/// ctxAddr is baked in as a constant
let createHasOwnPropertyLookupIntrinsic (ctxAddr: int64) : Intrinsic =
    // Pre-compute field offsets
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())

    let quot = <@
        fun (obj: int64) (propHash: int64) ->
            // Get shape ID from object header
            let ptr = obj
            let shapeIdRaw = load32 ptr
            let shapeSignBit = shapeIdRaw &&& 0x80000000L
            let shapeId = if shapeSignBit > 0L then shapeIdRaw ||| 0xFFFFFFFF00000000L else shapeIdRaw

            // Get shape table base
            let shapeTableBase = load64 (ctxAddr + shapeTableOffset)
            let shapeDescAddr = shapeTableBase + shapeId * shapeDescSize
            let propCount = load32 (shapeDescAddr + propCountOffset)

            // Scan for property
            let mutable i = 0L
            let mutable result = -1L

            while i < propCount && result = -1L do
                let descAddr = shapeDescAddr + shapeHeaderSize + i * propDescSize
                let descHash = load64 (descAddr + descNameHashOffset)
                if descHash = propHash then
                    result <- load32 (descAddr + descSlotIndexOffset)
                i <- i + 1L

            result
    @>
    defineIntrinsic "__has_own_property_lookup" quot.Raw

/// Create allocation with GC trigger intrinsic (System F# - compiles to native)
/// Allocates object, triggers GC if needed
/// Parameters: numSlots
/// Returns: tagged pointer to new object
let createAllocWithGCIntrinsic (ctxAddr: int64) (gcFunctionAddr: int64) : Intrinsic =
    let allocPtrOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AllocPtr"))
    let allocEndOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AllocEnd"))

    let quot = <@
        fun (numSlots: int64) ->
            // Calculate object size: 4 (shape) + numSlots * 4, rounded to 8
            let rawSize = 4L + numSlots * 4L
            let objSize = (rawSize + 7L) &&& ~~~7L

            // Read current allocation pointer
            let allocPtr = load64 (ctxAddr + allocPtrOffset)
            let allocEnd = load64 (ctxAddr + allocEndOffset)

            let newAllocPtr = allocPtr + objSize

            // Check if we need GC
            // Note: In real code, we'd call the GC function here
            // For now, we just fail if out of space (GC call requires CallAddr support)
            if newAllocPtr > allocEnd then
                // TODO: Call GC via CallAddr, then retry allocation
                // For now: return 0 (null) to signal OOM
                0L
            else
                // Bump allocate
                let _ = store64 (ctxAddr + allocPtrOffset) newAllocPtr

                // Initialize shape to 0
                let _ = store32 allocPtr 0L

                // Return tagged pointer
                allocPtr ||| 1L
    @>
    defineIntrinsic "__alloc_gc" quot.Raw
