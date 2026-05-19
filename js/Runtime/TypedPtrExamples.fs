/// Examples of typed pointer usage - both functional and operator styles
module Js.Runtime.TypedPtrExamples

open Js.QuoteLang.TypedPtr

// ============================================================================
// Functional Style (pipe-friendly)
// ============================================================================

module Functional =
    /// Get array element - functional style
    let arrayGet (arrPtr: Ptr<JsArrayHeader>) (i: int64) : int32 =
        let elem = elemPtr (JsArray.elemsN arrPtr (i + 1L)) i
        elem |> fieldPtr (fun e -> e.Value) |> deref

    /// Set array element - functional style
    let arraySet (arrPtr: Ptr<JsArrayHeader>) (i: int64) (v: int32) : unit =
        let valuePtr = (JsArray.elemsN arrPtr (i + 1L) .@. i) |> fieldPtr (fun e -> e.Value)
        store valuePtr v

    /// Inline cache property get - functional style
    let icGet (objPtr: Ptr<JsObjectHeader>) (expectedShape: int32) (slot: int64) : int32 =
        let shape = objPtr |> fieldPtr (fun h -> h.ShapeId) |> deref
        if shape = expectedShape then
            (JsObject.slots objPtr (slot + 1L) .@. slot) |> fieldPtr (fun s -> s.Value) |> deref
        else
            0

// ============================================================================
// Operator Style (more concise)
// ============================================================================

module Operators =
    /// Get array element - operator style
    let arrayGet (arrPtr: Ptr<JsArrayHeader>) (i: int64) : int32 =
        (JsArray.elemsN arrPtr (i + 1L) .@. i) .*-> (fun e -> e.Value) |> deref

    /// Set array element - operator style
    let arraySet (arrPtr: Ptr<JsArrayHeader>) (i: int64) (v: int32) : unit =
        (JsArray.elemsN arrPtr (i + 1L) .@. i) .*-> (fun e -> e.Value) *<- v

    /// Array push - operator style
    let arrayPush (arrPtr: Ptr<JsArrayHeader>) (value: int32) : int32 =
        let len = JsArray.length arrPtr
        let newLen = len + 1
        // Store element
        (JsArray.elemsN arrPtr (int64 newLen) .@. int64 len) .*-> (fun e -> e.Value) *<- value
        // Update length
        JsArray.setLength arrPtr newLen
        newLen

    /// Copy array range - operator style
    let arrayCopy (src: Ptr<JsArrayHeader>) (dst: Ptr<JsArrayHeader>) (start: int64) (count: int64) =
        let srcElems = JsArray.elemsN src (start + count)
        let dstElems = JsArray.elemsN dst (start + count)
        let mutable i = 0L
        while i < count do
            let v = (srcElems .@. (start + i)) .*-> (fun e -> e.Value) |> deref
            (dstElems .@. (start + i)) .*-> (fun e -> e.Value) *<- v
            i <- i + 1L

// ============================================================================
// Mixed Style (pragmatic)
// ============================================================================

module Mixed =
    /// String comparison - mixed style for readability
    let stringEquals (s1: Ptr<JsStringHeader>) (s2: Ptr<JsStringHeader>) : bool =
        let len1 = JsString.length s1
        let len2 = JsString.length s2
        if len1 <> len2 then false
        else
            let chars1 = JsString.charsN s1 (int64 len1)
            let chars2 = JsString.charsN s2 (int64 len2)
            let mutable i = 0
            let mutable equal = true
            while equal && i < int len1 do
                let c1 = (chars1 .@. int64 i) .*-> (fun c -> c.Char) |> deref
                let c2 = (chars2 .@. int64 i) .*-> (fun c -> c.Char) |> deref
                equal <- c1 = c2
                i <- i + 1
            equal

    /// Object transition (change shape, copy slots)
    let objectTransition
        (objPtr: Ptr<JsObjectHeader>)
        (newShapeId: int32)
        (slotCount: int64) : unit =
        // Update shape
        objPtr .*-> (fun h -> h.ShapeId) *<- newShapeId
        // Slots stay in place - shape just tracks which props map to which slots

// ============================================================================
// Operator Reference
// ============================================================================
//
//   p .*-> f     field pointer:  Ptr<T> -> (T -> F) -> Ptr<F>
//   a .@. i      element ptr:    Arr<T> -> int64 -> Ptr<T>
//   p *<- v      store:          Ptr<T> -> T -> unit
//   p.i          deref:          Ptr<T> -> T (extension member)
//   deref p      deref:          Ptr<T> -> T (function)
//
// The operators chain without byte arithmetic:
//   (arr .@. i) .*-> (fun e -> e.Value) *<- 42
