/// JavaScript-specific BigInt wrappers over the language-neutral
/// `Js.Runtime.BigIntCore` limb service.
module Js.Runtime.BigInt

open Js.QuoteLang.QuoteLang

[<Literal>]
let Header = Js.Runtime.BigIntCore.Header

let prototypeOffset =
    Js.IR.RuntimeContextLayout.RuntimeContextHeapSlotsBase + Js.QuoteLang.JsHeap.RuntimeContextSlot.bigIntPrototype * 8L

let operations = <@
    let bi_alloc (n: int64) =
        let v = heap_bytes_alloc (n + 1L) 4L
        store32i (toAbsolute v) Header |> ignore
        v
    let bi_size (v: Val) = signExtend32 (int64 (load32int (toAbsolute v + 8L)))
    let bi_count (size: int64) = if size < 0L then ~~~size else size
    let bi_get (v: Val) (i: int64) = int64 (load32int (toAbsolute v + 12L + i * 4L)) &&& 0xffffffffL
    let bi_set (v: Val) (i: int64) (word: int64) = store32i (toAbsolute v + 12L + i * 4L) (int32 word) |> ignore
    let bi_word (v: Val) (size: int64) (i: int64) =
        if i < 0L then 0L
        elif i < bi_count size then bi_get v i
        elif size < 0L then 0xffffffffL else 0L
    let bi_finish (v: Val) (n: int64) (neg: bool) =
        let fill = if neg then 0xffffffffL else 0L
        let mutable k = n
        while k > 0L && bi_get v (k - 1L) = fill do k <- k - 1L
        store32i (toAbsolute v + 8L) (int32 (if neg then ~~~k else k)) |> ignore
        v
    let bi_lane16 (v: Val) = int64 (decodeSmi v) &&& 65535L
    let js_bigint_i64_from_lanes (a: Val) (b: Val) (c: Val) (d: Val) =
        bi_from_i64 (bi_lane16 a ||| (bi_lane16 b <<< 16) ||| (bi_lane16 c <<< 32) ||| (bi_lane16 d <<< 48))
    let js_bigint_lane (v: Val) (index: Val) =
        if int32 v = 0 || (int32 v &&& 7) <> 0 || load32int (toAbsolute v) <> Header then Val 3
        else
            let i = int64 (decodeSmi index) &&& 3L
            let w = bi_word v (bi_size v) (i >>> 1)
            mkSmi (int32 ((w >>> int ((i &&& 1L) * 16L)) &&& 65535L))
    let bi_space (c: int64) =
        (c >= 9L && c <= 13L) || c = 32L || c = 160L || c = 5760L || (c >= 8192L && c <= 8202L) || c = 8232L || c = 8233L || c = 8239L || c = 8287L || c = 12288L || c = 65279L
    let js_bigint_from_string (text: Val) =
        if int32 text = 0 || (int32 text &&& 7) <> 0 || load8i (toAbsolute text) <> 1L then Val 3
        else
            let mutable p = 0L
            let mutable e = Str.length (toAbsolute text)
            while p < e && bi_space (Str.get (toAbsolute text) p) do p <- p + 1L
            while e > p && bi_space (Str.get (toAbsolute text) (e - 1L)) do e <- e - 1L
            if p = e then bi_from_i64 0L
            else
                let first = Str.get (toAbsolute text) p
                let neg = first = 45L
                let mutable radix = 10L
                if neg || first = 43L then p <- p + 1L
                elif first = 48L && p + 1L < e then
                    let prefix = Str.get (toAbsolute text) (p + 1L) ||| 32L
                    if prefix = 120L then radix <- 16L
                    elif prefix = 98L then radix <- 2L
                    elif prefix = 111L then radix <- 8L
                    if radix <> 10L then p <- p + 2L
                let bitsPerDigit = if radix = 2L then 1L elif radix = 8L then 3L else 4L
                let r = bi_alloc (((e - p) * bitsPerDigit + 31L) >>> 5)
                let mutable n = 0L
                let mutable valid = p < e
                while p < e && valid do
                    let c = Str.get (toAbsolute text) p
                    let d = if c >= 48L && c <= 57L then c - 48L elif (c ||| 32L) >= 97L && (c ||| 32L) <= 102L then (c ||| 32L) - 87L else 16L
                    if d >= radix then valid <- false
                    else
                        let mutable carry = d
                        let mutable i = 0L
                        while i < n do
                            let w = bi_get r i * radix + carry
                            bi_set r i w
                            carry <- w >>> 32
                            i <- i + 1L
                        if carry <> 0L then
                            bi_set r n carry
                            n <- n + 1L
                    p <- p + 1L
                if not valid then Val 3
                else
                    let positive = bi_finish r n false
                    if neg then bi_negate positive else positive
    let bi_divrem (a: Val) (b: Val) (remainder: bool) =
        let r = bi_divrem_raw a b remainder
        if int32 r = 3 then
            js_throw_range_error() |> ignore
            r
        else r
    let bi_pow (a: Val) (b: Val) =
        let r = bi_pow_raw a b
        if int32 r = 3 then
            js_throw_range_error() |> ignore
            r
        else r
    let bi_compare_primitive (a: Val) (p: Val) =
        if (int32 p &&& 7) = 1 then bi_compare_float a (Js.QuoteLang.Float.fromInt (int64 (decodeSmi p)))
        elif int32 p = 4 || int32 p = 2 then bi_compare a (bi_from_i64 0L)
        elif int32 p = 5 then bi_compare a (bi_from_i64 1L)
        elif int32 p = 0 || (int32 p &&& 7) <> 0 then 2L
        else
            let tag = load8i (toAbsolute p)
            if tag = 0L then bi_compare_float a (Num.bits (toAbsolute p))
            elif tag = 1L then
                let b = js_bigint_from_string p
                if int32 b = 3 then 2L else bi_compare a b
            elif load32int (toAbsolute p) = Header then bi_compare a p
            else 2L
    let bi_binary (a: Val) (b: Val) (op: int64) =
        if op < 3L then bi_bitop a b op
        elif op = 3L then bi_shift_by a b 1L
        elif op = 4L then bi_shift_by a b -1L
        elif op = 5L || op = 6L then bi_addsub a b (op = 6L)
        elif op = 7L then bi_mul a b
        elif op = 8L || op = 9L then bi_divrem a b (op = 9L)
        else bi_pow a b
    let bi_string (v: Val) (radix: int64) =
        let r = bi_string_raw v radix
        if int32 r = 3 then
            js_throw_range_error() |> ignore
            r
        else r
    bi_string
@>
