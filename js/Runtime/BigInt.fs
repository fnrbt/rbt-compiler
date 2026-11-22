/// JS BigInts are immutable bytes blocks, not JS numbers or objects. The block width
/// is 4; the upper header field distinguishes the primitive from language-neutral
/// byte storage. The first payload word is the canonical limb count, complemented
/// for negative values. Remaining words are little-endian two's complement with
/// infinite sign extension. GC sizes the block by capacity, never scans the words.
module Js.Runtime.BigInt

open Js.QuoteLang.QuoteLang

[<Literal>]
let Header = 0x1040D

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
    let bi_from_i64 (bits: int64) =
        let hi = bits >>> 32
        let extension = bits >>> 63
        let n = if bits = extension then 0L elif hi = extension then 1L else 2L
        let v = bi_alloc n
        if n > 0L then bi_set v 0L bits
        if n > 1L then bi_set v 1L hi
        store32i (toAbsolute v + 8L) (int32 (if bits < 0L then ~~~n else n)) |> ignore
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
    let bi_negate (v: Val) =
        let s = bi_size v
        if s = 0L then v
        else
            let n = bi_count s + 1L
            let r = bi_alloc n
            let mutable carry = 1L
            let mutable i = 0L
            while i < n do
                let w = (0xffffffffL ^^^ bi_word v s i) + carry
                bi_set r i w
                carry <- w >>> 32
                i <- i + 1L
            bi_finish r n (s >= 0L)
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
    let bi_shift (v: Val) (count: int64) =
        let s = bi_size v
        if s = 0L || count = 0L then v
        else
            // Arithmetic right shift is a signed displacement into the source words.
            let whole = count >>> 5
            let part = int (count &&& 31L)
            let n0 = bi_count s + whole + (if part = 0 then 0L else 1L)
            let n = if n0 < 0L then 0L else n0
            let r = bi_alloc n
            let mutable i = 0L
            while i < n do
                let k = i - whole
                let a = bi_word v s k
                let w = if part = 0 then a else (a <<< part) ||| (bi_word v s (k - 1L) >>> (32 - part))
                bi_set r i w
                i <- i + 1L
            bi_finish r n (s < 0L)
    let bi_shift_by (v: Val) (b: Val) (direction: int64) =
        let s = bi_size b
        // Saturate beyond the largest representable block. Right shift then gives
        // the sign; left shift throws through the checked bytes-block allocator.
        let hi = bi_word b s 1L
        let c =
            if bi_count s <= 2L && ((s >= 0L && hi < 8L) || (s < 0L && hi >= 0xfffffff8L)) then
                bi_word b s 0L ||| (hi <<< 32)
            elif s < 0L then -34359738368L else 34359738368L
        bi_shift v (direction * c)
    let bi_from_float (bits: int64) =
        let exp = (bits >>> 52) &&& 2047L
        let frac = bits &&& 0xfffffffffffffL
        if exp = 0L && frac = 0L then bi_from_i64 0L
        elif exp = 2047L || exp < 1023L then Val 3
        else
            let sigBits = frac ||| (1L <<< 52)
            let shift = exp - 1075L
            if shift < 0L && (sigBits &&& ((1L <<< int (-shift)) - 1L)) <> 0L then Val 3
            elif exp < 1086L then bi_from_i64 (Js.QuoteLang.Float.toInt bits)
            else
                let mantissa = if bits < 0L then -sigBits else sigBits
                bi_shift (bi_from_i64 mantissa) shift
    let bi_truncate (v: Val) (width: int64) (signed: bool) =
        let s = bi_size v
        let n = (width + 31L) >>> 5
        if s = 0L then v
        elif width = 0L then bi_from_i64 0L
        elif (width > bi_count s * 32L && (signed || s >= 0L))
             || (not signed && s >= 0L && width = s * 32L) then v
        else
            let r = bi_alloc n
            let mutable i = 0L
            while i < n do
                bi_set r i (bi_word v s i)
                i <- i + 1L
            let bit = int ((width - 1L) &&& 31L)
            let w = bi_get r (n - 1L)
            let mask = (2L <<< bit) - 1L
            let neg = signed && (w &&& (1L <<< bit)) <> 0L
            bi_set r (n - 1L) (if neg then w ||| (~~~mask) else w &&& mask)
            bi_finish r n neg
    let bi_bitop (a: Val) (b: Val) (op: int64) =
        let sa = bi_size a
        let sb = bi_size b
        let countA = bi_count sa
        let countB = bi_count sb
        let n = if countA > countB then countA else countB
        let r = bi_alloc n
        let mutable i = 0L
        while i < n do
            let x = bi_word a sa i
            let y = bi_word b sb i
            bi_set r i (if op = 0L then x &&& y elif op = 1L then x ||| y else x ^^^ y)
            i <- i + 1L
        let neg = if op = 0L then sa < 0L && sb < 0L elif op = 1L then sa < 0L || sb < 0L else (sa < 0L) <> (sb < 0L)
        bi_finish r n neg
    let bi_addsub (a: Val) (b: Val) (subtract: bool) =
        let sa = bi_size a
        let sb = bi_size b
        let na = bi_count sa
        let nb = bi_count sb
        let n = (if na > nb then na else nb) + 1L
        let r = bi_alloc n
        let mutable carry = if subtract then 1L else 0L
        let mutable i = 0L
        while i < n do
            let y = bi_word b sb i
            let w = bi_word a sa i + (if subtract then y ^^^ 0xffffffffL else y) + carry
            bi_set r i w
            carry <- w >>> 32
            i <- i + 1L
        bi_finish r n (bi_get r (n - 1L) >= 0x80000000L)
    let bi_compare (a: Val) (b: Val) =
        let x = bi_size a
        let y = bi_size b
        if x < y then -1L
        elif x > y then 1L
        else
            let mutable i = bi_count x
            let mutable c = 0L
            while i > 0L && c = 0L do
                i <- i - 1L
                let u = bi_get a i
                let v = bi_get b i
                if u < v then c <- -1L elif u > v then c <- 1L
            c
    let bi_compare_float (a: Val) (bits: int64) =
        let exp = ((bits >>> 52) &&& 2047L) - 1023L
        if exp = 1024L then
            if (bits &&& 0xfffffffffffffL) <> 0L then 2L // unordered
            elif bits < 0L then 1L else -1L
        else
            let trunc = if exp < 0L then 0L elif exp < 52L then bits &&& ~~~((1L <<< int (52L - exp)) - 1L) else bits
            let c = bi_compare a (bi_from_float trunc)
            if c <> 0L || (trunc &&& 0x7fffffffffffffffL) = (bits &&& 0x7fffffffffffffffL) then c
            elif bits < 0L then 1L else -1L
    let bi_mul (a: Val) (b: Val) =
        let sa = bi_size a
        let sb = bi_size b
        if sa = 0L then a
        elif sb = 0L then b
        else
            let x = if sa < 0L then bi_negate a else a
            let y = if sb < 0L then bi_negate b else b
            let n = bi_size x
            let m = bi_size y
            let r = bi_alloc (n + m)
            let mutable i = 0L
            while i < n do
                let u = bi_get x i
                let mutable carry = 0L
                let mutable j = 0L
                while j < m do
                    let w = u * bi_get y j + bi_get r (i + j) + carry
                    bi_set r (i + j) w
                    carry <- (w >>> 32) &&& 0xffffffffL
                    j <- j + 1L
                bi_set r (i + m) carry
                i <- i + 1L
            let mag = bi_finish r (n + m) false
            if (sa < 0L) <> (sb < 0L) then bi_negate mag else mag
    let bi_divrem (a: Val) (b: Val) (remainder: bool) =
        let sa = bi_size a
        let sb = bi_size b
        if sb = 0L then js_throw_range_error() |> ignore
        let x = if sa < 0L then bi_negate a else a
        let y = if sb < 0L then bi_negate b else b
        let n = bi_size x
        let m = bi_size y
        let rem = bi_alloc (m + 1L)
        let q = if remainder then rem else bi_alloc n
        let mutable bit = n * 32L
        while bit > 0L do
            bit <- bit - 1L
            let mutable carry = (bi_get x (bit >>> 5) >>> int (bit &&& 31L)) &&& 1L
            let mutable i = 0L
            while i < m do
                let w = (bi_get rem i <<< 1) ||| carry
                bi_set rem i w
                carry <- w >>> 32
                i <- i + 1L
            let mutable cmp = carry
            let mutable j = m
            while cmp = 0L && j > 0L do
                j <- j - 1L
                cmp <- bi_get rem j - bi_get y j
            if cmp >= 0L then
                let mutable borrow = 0L
                let mutable k = 0L
                while k < m do
                    let w = bi_get rem k - bi_get y k - borrow
                    bi_set rem k w
                    borrow <- if w < 0L then 1L else 0L
                    k <- k + 1L
                if not remainder then
                    let k = bit >>> 5
                    bi_set q k (bi_get q k ||| (1L <<< int (bit &&& 31L)))
        let mag = if remainder then bi_finish rem m false else bi_finish q n false
        if (if remainder then sa < 0L else (sa < 0L) <> (sb < 0L)) then bi_negate mag else mag
    let bi_pow (a: Val) (b: Val) =
        let sb = bi_size b
        if sb < 0L then js_throw_range_error() |> ignore
        if sb = 0L then bi_from_i64 1L
        elif bi_size a = 0L || (bi_size a = 1L && bi_get a 0L = 1L) then a
        elif bi_size a = -1L then
            if (bi_get b 0L &&& 1L) = 0L then bi_from_i64 1L else a
        else
            // Every other integer has magnitude >= 2. More than the capacity
            // of a bytes block in bits cannot be materialized in this heap.
            if sb > 2L || (sb = 2L && bi_get b 1L >= 4L) then js_throw_range_error() |> ignore
            let mutable e = bi_word b sb 0L ||| (bi_word b sb 1L <<< 32)
            let mutable baseValue = a
            let mutable result = bi_from_i64 1L
            while e <> 0L do
                if (e &&& 1L) <> 0L then result <- bi_mul result baseValue
                e <- e >>> 1
                if e <> 0L then baseValue <- bi_mul baseValue baseValue
            result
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
    let bi_not (a: Val) = bi_bitop a (bi_from_i64 -1L) 2L
    let bi_float_bits (v: Val) =
        let neg = bi_size v < 0L
        let a = if neg then bi_negate v else v
        let n = bi_size a
        if n = 0L then 0L
        else
            let mutable top = bi_get a (n - 1L)
            let mutable exp = (n - 1L) * 32L
            while top > 1L do
                top <- top >>> 1
                exp <- exp + 1L
            let mutable sigBits = 0L
            let mutable i = exp
            while i >= 0L && i > exp - 53L do
                sigBits <- (sigBits <<< 1) ||| ((bi_get a (i >>> 5) >>> int (i &&& 31L)) &&& 1L)
                i <- i - 1L
            if exp < 52L then sigBits <- sigBits <<< int (52L - exp)
            elif i >= 0L && ((bi_get a (i >>> 5) >>> int (i &&& 31L)) &&& 1L) <> 0L then
                let w = i >>> 5
                let mutable sticky = (bi_get a w &&& ((1L <<< int (i &&& 31L)) - 1L)) <> 0L
                let mutable j = 0L
                while j < w && not sticky do
                    sticky <- bi_get a j <> 0L
                    j <- j + 1L
                if sticky || (sigBits &&& 1L) <> 0L then
                    sigBits <- sigBits + 1L
                    if sigBits = (1L <<< 53) then exp <- exp + 1L
            let mag = if exp > 1023L then 0x7ff0000000000000L else ((exp + 1023L) <<< 52) ||| (sigBits &&& 0xfffffffffffffL)
            if neg then mag ||| 0x8000000000000000L else mag
    let bi_string (v: Val) (radix: int64) =
        let s = bi_size v
        if s = 0L then Str.literal "0"
        else
            // Division destroys its dividend, so the positive magnitude is private.
            let a =
                if s < 0L then bi_negate v
                else
                    let copy = bi_alloc s
                    let mutable j = 0L
                    while j < s do
                        bi_set copy j (bi_get v j)
                        j <- j + 1L
                    bi_finish copy s false
            let mutable n = bi_size a
            let digits = heap_bytes_alloc (32L * n) 1L
            let mutable k = 0L
            while n > 0L do
                let mutable i = n
                let mutable rem = 0L
                while i > 0L do
                    i <- i - 1L
                    let w = (rem <<< 32) ||| bi_get a i
                    bi_set a i (w / radix)
                    rem <- w % radix
                store8i (toAbsolute digits + 8L + k) (if rem < 10L then rem + 48L else rem + 87L) |> ignore
                k <- k + 1L
                while n > 0L && bi_get a (n - 1L) = 0L do n <- n - 1L
            let len = k + (if s < 0L then 1L else 0L)
            if len > 0xffffffL then js_throw_range_error() |> ignore
            let str = Str.create len
            if s < 0L then Str.set str 0L 45L
            let mutable i = 0L
            while i < k do
                Str.set str (len - 1L - i) (load8i (toAbsolute digits + 8L + i))
                i <- i + 1L
            Str.finish str
    bi_string
@>
