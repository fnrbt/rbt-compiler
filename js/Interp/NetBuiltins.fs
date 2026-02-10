/// .NET F# runtime implementations for JavaScript builtins
/// globalThis management, value conversion, array/string/object methods, BuiltinId dispatch
module Js.Interp.NetBuiltins

open System
open System.Runtime.InteropServices
open Js.Value.Tagged
open Js.Object.JsObject
open Js.Runtime.Heap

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
