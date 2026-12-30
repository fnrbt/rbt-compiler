/// The F# pack's runtime builtins for hosts without the JS engine (native JIT and AOT): the subset
/// of js/FSharpRuntime/FSharpRuntimeBuiltins.fs that does not need the JS runtime, as
/// NativeBuiltins packs. The bodies are the same QuoteLang over the heap primitives in compiler/;
/// where the JS one throws a JS error, this one calls the heap-exhausted handler.
///
/// `register ()` installs the F# language pack's runtime packs (and the generic heap pack they
/// build on) with NativeBuiltins; a host then compiles them with NativeBuiltins.compileJit (JIT)
/// or NativeBuiltins.compileAot (AOT module).
module Js.FSharpBackend.NativeRuntime

open Js.QuoteLang.QuoteLang
open Js.Runtime
module Float = Js.QuoteLang.Float

type private NativeRuntimeMarker = class end

/// F# arrays are the backend's storage blocks (docs/HEAP-LAYOUTS.md, TypedPtr.Offsets): an array
/// of references is a slots block, an array of raw 32-bit scalars a bytes block of 4-byte
/// elements, a byte[] a bytes block of bytes. The front end passes the length Smi-encoded
/// (arr_alloc's ABI) after checking it against the largest length it allows.
let arrayPack : NativeBuiltins.Pack =
    { Name = "fsharp-arrays"
      Define = fun batch ->
        NativeBuiltins.define batch "fsharp_array_alloc_root" <@ fun (len: Val) ->
            heap_slots_alloc (int64 (decodeSmi len))
        @>
        NativeBuiltins.define batch "fsharp_array_alloc_raw" <@ fun (len: Val) ->
            heap_bytes_alloc (int64 (decodeSmi len)) 4L
        @>
        NativeBuiltins.define batch "fsharp_byte_array_alloc" <@ fun (len: Val) ->
            heap_bytes_alloc (int64 (decodeSmi len)) 1L
        @>
        let countOffset = int64 NativeHostLayout.NativeHost.GcCount
        NativeBuiltins.defineNoGc batch "fsharp_gc_count" <@ fun (_: int64) ->
            // A spawn copy also relocates references, even when both heaps have
            // completed the same number of collections.
            let ctx = contextBase ()
            ctx + load64i (ctx + countOffset)
        @>
        NativeBuiltins.define batch "fsharp_float_box_raw" <@ fun (bits: int64) ->
            Num.create bits
        @>
        NativeBuiltins.defineNoGc batch "fsharp_float_from_value_raw" <@ fun (value: Val) ->
            if int32 value &&& 7 = 1 then Float.fromInt (int64 (decodeSmi value))
            elif int32 value &&& 7 = 0 && int32 value <> 0 then Num.bits (toAbsolute value)
            else 0x7FF8000000000000L
        @>

        NativeBuiltins.define batch "fsharp_float_arith" <@ fun (op: int64) (a: Val) (b: Val) ->
            let x = if int32 a &&& 7 = 1 then Float.fromInt (int64 (decodeSmi a)) else Num.bits (toAbsolute a)
            let y = if int32 b &&& 7 = 1 then Float.fromInt (int64 (decodeSmi b)) else Num.bits (toAbsolute b)
            let bits =
                if op = 0L then Float.add x y
                elif op = 1L then Float.sub x y
                elif op = 2L then Float.mul x y
                elif op = 3L then Float.div x y
                else
                    // Truncating remainder. Scale |y| by powers of two then subtract
                    // downwards; no overflowing/rounded integral quotient. Positive
                    // IEEE bit patterns order like the finite numbers they encode.
                    let mutable r = x &&& 0x7FFFFFFFFFFFFFFFL
                    let divisor = y &&& 0x7FFFFFFFFFFFFFFFL
                    if divisor = 0L || divisor > 0x7FF0000000000000L || r >= 0x7FF0000000000000L then
                        0x7FF8000000000000L
                    else
                        let mutable step = divisor
                        while Float.add step step <= r do
                            step <- Float.add step step
                        while step >= divisor && r >= divisor do
                            if r >= step then r <- Float.sub r step
                            step <- Float.mul step 0x3FE0000000000000L
                        r ||| (x &&& 0x8000000000000000L)
            Num.create bits
        @>

        // LowerToLowIR allocates ResizeArray as a small inline array. Its companion
        // word is initially a Smi capacity (LowCodeGen's inline append). On growth
        // replace it with a traced slots block [Smi length; elements...] and empty
        // the inline payload. The original object remains the handle for all aliases.
        let data = Js.QuoteLang.TypedPtr.Offsets.ArrayData
        let payload = Js.QuoteLang.TypedPtr.Offsets.BlockData
        let maxLength = 0x0FFFFFFFL
        let invalidSize = NativeBuiltins.InvalidBlockSizeReason
        NativeBuiltins.defineNoGc batch "fsharp_resize_array_len_smi" <@ fun (arr: Val) ->
            let a = toAbsolute arr
            let c = load32i (a + 4L)
            if int32 c &&& 7 = 1 then mkSmi (int32 (load16i (a + 2L)))
            else load32i (toAbsolute c + payload)
        @>
        NativeBuiltins.defineNoGc batch "fsharp_resize_array_get_index" <@ fun (arr: Val) (i: int64) ->
            let a = toAbsolute arr
            let c = load32i (a + 4L)
            let small = int32 c &&& 7 = 1
            let len = if small then load16i (a + 2L) else int64 (decodeSmi (load32i (toAbsolute c + payload)))
            if i < 0L || i >= len then
                heapExhausted invalidSize i |> ignore
                Val 0
            else
                let start = if small then a + data else toAbsolute c + payload + 4L
                load32i (start + i * 4L)
        @>
        NativeBuiltins.defineNoGc batch "fsharp_resize_array_set" <@ fun (arr: Val) (index: Val) (value: Val) ->
            let a = toAbsolute arr
            let c = load32i (a + 4L)
            let small = int32 c &&& 7 = 1
            let len = if small then load16i (a + 2L) else int64 (decodeSmi (load32i (toAbsolute c + payload)))
            let i = int64 (decodeSmi index)
            if i < 0L || i >= len then heapExhausted invalidSize i |> ignore
            else
                let start = if small then a + data else toAbsolute c + payload + 4L
                store32i (start + i * 4L) (int32 value) |> ignore
            value
        @>
        NativeBuiltins.define batch "method_arr_push" <@ fun (arr: Val) (value: Val) ->
            let a = toAbsolute arr
            let c = load32i (a + 4L)
            let small = int32 c &&& 7 = 1
            let len = if small then load16i (a + 2L) else int64 (decodeSmi (load32i (toAbsolute c + payload)))
            let cap = if small then int64 (decodeSmi c) else int64 (load32int (toAbsolute c + 4L)) - 1L
            let next = mkSmi (int32 (len + 1L))
            if len < cap then
                if small then
                    store32i (a + data + len * 4L) (int32 value) |> ignore
                    store16i (a + 2L) (len + 1L) |> ignore
                else
                    let block = toAbsolute c + payload
                    store32i (block + 4L + len * 4L) (int32 value) |> ignore
                    store32i block (int32 next) |> ignore
            elif len >= maxLength then heapExhausted invalidSize len |> ignore
            else
                let capacity = if cap > maxLength / 2L then maxLength else cap * 2L
                let fresh = heap_slots_alloc (capacity + 1L)
                // The allocation can move both the handle and its old backing block.
                let handle = toAbsolute arr
                let src = if small then handle + data else toAbsolute (load32i (handle + 4L)) + payload + 4L
                let dest = toAbsolute fresh + payload
                let mutable i = 0L
                while i < len do
                    store32i (dest + 4L + i * 4L) (load32int (src + i * 4L)) |> ignore
                    i <- i + 1L
                store32i (dest + 4L + len * 4L) (int32 value) |> ignore
                store32i dest (int32 next) |> ignore
                store32i (handle + 4L) (int32 fresh) |> ignore
                store16i (handle + 2L) 0L |> ignore
            next
        @>
        NativeBuiltins.defineNoGc batch "fsharp_resize_array_splice" <@ fun (arr: Val) (index: Val) (count: Val) ->
            let a = toAbsolute arr
            let c = load32i (a + 4L)
            let small = int32 c &&& 7 = 1
            let len = if small then load16i (a + 2L) else int64 (decodeSmi (load32i (toAbsolute c + payload)))
            let first = int64 (decodeSmi index)
            let n = int64 (decodeSmi count)
            if first < 0L || n < 0L || first + n > len then heapExhausted invalidSize first |> ignore
            elif n > 0L then
                let start = if small then a + data else toAbsolute c + payload + 4L
                let mutable i = first
                while i < len - n do
                    store32i (start + i * 4L) (load32int (start + (i + n) * 4L)) |> ignore
                    i <- i + 1L
                while i < len do
                    store32i (start + i * 4L) 0 |> ignore
                    i <- i + 1L
                if small then store16i (a + 2L) (len - n) |> ignore
                else store32i (start - 4L) (int32 (mkSmi (int32 (len - n)))) |> ignore
            0L
        @>
        NativeBuiltins.defineNoGc batch "fsharp_array_backed_pop" <@ fun (arr: Val) ->
            let a = toAbsolute arr
            let c = load32i (a + 4L)
            let small = int32 c &&& 7 = 1
            let len = if small then load16i (a + 2L) else int64 (decodeSmi (load32i (toAbsolute c + payload)))
            if len = 0L then
                heapExhausted invalidSize len |> ignore
                Val 0
            else
                let start = if small then a + data else toAbsolute c + payload + 4L
                let slot = start + (len - 1L) * 4L
                let result = load32i slot
                store32i slot 0 |> ignore
                if small then store16i (a + 2L) (len - 1L) |> ignore
                else store32i (start - 4L) (int32 (mkSmi (int32 (len - 1L)))) |> ignore
                result
        @> }

/// Marker of the group builtin below, for calls from other quotations.
[<QuoteBuiltin>]
let fsharp_utf8_decode_at (src: int64) (i: int64) (e: int64) : int64 = 0L

[<QuoteBuiltin>]
let fsharp_string_builder_length (parts: Val) : int64 = 0L

[<QuoteBuiltin>]
let fsharp_native_unicode_lookup (table: Val) (code: int64) : int64 = 0L

/// Strings and raw memory (UTF-8), for code that hands text to devices, files or other heaps: a
/// heap string is UTF-16 (TypedPtr.StringObject), so text leaves and enters the heap through these.
///   fsharp_string_utf8_length str            bytes of its UTF-8 encoding
///   fsharp_string_utf8_encode str dst cap    writes the whole code points that fit in `cap` bytes
///                                            at raw address `dst`; returns the bytes written
///   fsharp_string_from_utf8 src len          a new string of the `len` bytes at raw address `src`
/// A lone surrogate encodes as U+FFFD, and an invalid or truncated UTF-8 sequence decodes as one
/// U+FFFD per byte, as .NET's Encoding.UTF8 does for both (except that .NET merges some invalid
/// runs into one U+FFFD). A null string is empty.
let stringPack : NativeBuiltins.Pack =
    { Name = "fsharp-strings"
      Define = fun batch ->
        Js.QuoteLang.Compile.registerBuiltinAssembly typeof<NativeRuntimeMarker>.Assembly
        let stringData = Js.QuoteLang.TypedPtr.Offsets.StringData
        NativeBuiltins.define batch "str_fromCharCode" <@ fun (code: Val) ->
            Str.char (int64 (decodeSmi code))
        @>
        NativeBuiltins.defineNoGc batch "fsharp_native_unicode_lookup" <@ fun (table: Val) (code: int64) ->
            let baseAddr = toAbsolute table
            let mutable low = 0L
            let mutable high = Str.length baseAddr >>> 2
            while low + 1L < high do
                let mid = (low + high) >>> 1
                if int64 (load32int (baseAddr + stringData + mid * 8L)) <= code then low <- mid
                else high <- mid
            int64 (load32int (baseAddr + stringData + low * 8L + 4L))
        @>
        // Simple invariant casing is length preserving. Handle surrogate pairs
        // as one scalar and leave lone surrogates unchanged.
        NativeBuiltins.define batch "fsharp_native_string_case" <@ fun (text: Val) (table: Val) ->
            let len = Str.length (toAbsolute text)
            let mutable i = 0L
            let mutable result = text
            let mutable changed = 0L
            while i < len do
                let mutable code = Str.get (toAbsolute text) i
                if code >= 0xD800L && code <= 0xDBFFL && i + 1L < len then
                    let next = Str.get (toAbsolute text) (i + 1L)
                    if next >= 0xDC00L && next <= 0xDFFFL then
                        code <- 0x10000L + ((code - 0xD800L) <<< 10) + next - 0xDC00L
                let mapped = code + fsharp_native_unicode_lookup table code - 0x110000L
                if changed = 0L && code <> mapped then
                    let out = Str.create len
                    Str.copy out 0L (toAbsolute text) 0L i
                    result <- Str.finish out
                    changed <- 1L
                if changed <> 0L then
                    if mapped < 0x10000L then Str.set (toAbsolute result) i mapped
                    else
                        Str.set (toAbsolute result) i (0xD800L + ((mapped - 0x10000L) >>> 10))
                        Str.set (toAbsolute result) (i + 1L) (0xDC00L + (mapped &&& 0x3FFL))
                i <- i + (if code < 0x10000L then 1L else 2L)
            result
        @>
        NativeBuiltins.defineGroupNoGc batch <@
            let fsharp_string_utf8_encode (str: Val) (dst: int64) (cap: int64) =
                if int32 str = 0 then 0L
                else
                    let mutable a = toAbsolute str
                    while load8i a = 7L do
                        a <- toAbsolute (load32i (a + 4L))
                    let len = (int64 (load32int a) &&& 0xFFFFFFFFL) >>> 8
                    let mutable i = 0L
                    let mutable n = 0L
                    let mutable full = 0L
                    while i < len && full = 0L do
                        let mutable c = load16i (a + stringData + i * 2L)
                        let mutable step = 1L
                        if c >= 0xD800L && c <= 0xDBFFL && i + 1L < len then
                            let d = load16i (a + stringData + i * 2L + 2L)
                            if d >= 0xDC00L && d <= 0xDFFFL then
                                c <- 0x10000L + ((c - 0xD800L) <<< 10) + (d - 0xDC00L)
                                step <- 2L
                        if c >= 0xD800L && c <= 0xDFFFL then
                            c <- 0xFFFDL
                        let w =
                            if c < 0x80L then 1L
                            elif c < 0x800L then 2L
                            elif c < 0x10000L then 3L
                            else 4L
                        if n + w > cap then
                            full <- 1L
                        else
                            if dst <> 0L then
                                if w = 1L then
                                    store8i (dst + n) c |> ignore
                                elif w = 2L then
                                    store8i (dst + n) (0xC0L ||| (c >>> 6)) |> ignore
                                    store8i (dst + n + 1L) (0x80L ||| (c &&& 0x3FL)) |> ignore
                                elif w = 3L then
                                    store8i (dst + n) (0xE0L ||| (c >>> 12)) |> ignore
                                    store8i (dst + n + 1L) (0x80L ||| ((c >>> 6) &&& 0x3FL)) |> ignore
                                    store8i (dst + n + 2L) (0x80L ||| (c &&& 0x3FL)) |> ignore
                                else
                                    store8i (dst + n) (0xF0L ||| (c >>> 18)) |> ignore
                                    store8i (dst + n + 1L) (0x80L ||| ((c >>> 12) &&& 0x3FL)) |> ignore
                                    store8i (dst + n + 2L) (0x80L ||| ((c >>> 6) &&& 0x3FL)) |> ignore
                                    store8i (dst + n + 3L) (0x80L ||| (c &&& 0x3FL)) |> ignore
                            n <- n + w
                            i <- i + step
                    n
            let fsharp_string_utf8_length (str: Val) =
                fsharp_string_utf8_encode str 0L 0x7FFFFFFFFFFFFFFFL
            // One code point of the UTF-8 at src[i..end): (codePoint <<< 3) ||| byteCount, U+FFFD
            // of one byte for an invalid, overlong, surrogate or truncated sequence.
            let fsharp_utf8_decode_at (src: int64) (i: int64) (e: int64) =
                let b0 = load8i (src + i)
                if b0 < 0x80L then (b0 <<< 3) ||| 1L
                else
                    let mutable w = 0L
                    let mutable c = 0L
                    let mutable lo = 0L
                    if b0 >= 0xC2L && b0 <= 0xDFL then
                        w <- 2L
                        c <- b0 &&& 0x1FL
                        lo <- 0x80L
                    elif b0 >= 0xE0L && b0 <= 0xEFL then
                        w <- 3L
                        c <- b0 &&& 0x0FL
                        lo <- 0x800L
                    elif b0 >= 0xF0L && b0 <= 0xF4L then
                        w <- 4L
                        c <- b0 &&& 0x07L
                        lo <- 0x10000L
                    if w = 0L || i + w > e then (0xFFFDL <<< 3) ||| 1L
                    else
                        let mutable ok = 1L
                        let mutable k = 1L
                        while k < w do
                            let b = load8i (src + i + k)
                            if (b &&& 0xC0L) <> 0x80L then ok <- 0L
                            c <- (c <<< 6) ||| (b &&& 0x3FL)
                            k <- k + 1L
                        if ok = 0L || c < lo || c > 0x10FFFFL || (c >= 0xD800L && c <= 0xDFFFL) then
                            (0xFFFDL <<< 3) ||| 1L
                        else
                            (c <<< 3) ||| w
            fsharp_string_utf8_encode
        @>
        // String.Contains / IndexOf, and the type test of an exception (its chain of type names
        // `|A|B|` searched for `|Full.Name|`): the bodies of js/Runtime/BuiltinRegistry's
        // method_str_includes / method_str_indexOf, which the JS runtime aliases these names to.
        // Contains returns a JS bool (5 true, 4 false); IndexOf a Smi.
        NativeBuiltins.defineLowLevel batch "fsharp_string_contains" <@ fun (str: Val) (search: Val) ->
            let s = Str.open_ str
            let sr = Str.open_ search
            if Str.find s sr 0L >= 0L then 5 else 4
        @>
        NativeBuiltins.defineLowLevel batch "fsharp_string_index_of" <@ fun (str: Val) (search: Val) (fromIdx: Val) ->
            let s = Str.open_ str
            let sr = Str.open_ search
            let mutable from' =
                if (int32 fromIdx &&& 7) = 1 then
                    int64 (decodeSmi fromIdx)
                else
                    0L
            if from' < 0L then from' <- 0L
            let searchLen = Str.length sr
            if searchLen = 0L then
                let len = Str.length s
                mkSmi (int32 (if from' > len then len else from'))
            else mkSmi (int32 (Str.find s sr from'))
        @>
        // The shared-ABI string builtins the F# front end emits for `+` and `=` on strings (the JS
        // runtime defines them in js/Runtime/BuiltinRegistry). A null string (reference 0) is
        // empty, as in .NET. The concatenation is allocated with its size (a checked allocBytes),
        // and the operands are opened after it: the allocation can collect.
        NativeBuiltins.defineNoGc batch "str_eq" <@ fun (a: Val) (b: Val) ->
            let lenA = if int32 a = 0 then 0L else (int64 (load32int (toAbsolute a)) &&& 0xFFFFFFFFL) >>> 8
            let lenB = if int32 b = 0 then 0L else (int64 (load32int (toAbsolute b)) &&& 0xFFFFFFFFL) >>> 8
            if lenA <> lenB then 4
            else
                let mutable equal = 1L
                let mutable i = 0L
                while i < lenA && equal = 1L do
                    if load16i (toAbsolute a + stringData + i * 2L) <> load16i (toAbsolute b + stringData + i * 2L) then
                        equal <- 0L
                    i <- i + 1L
                if equal = 1L then 5 else 4
        @>
        NativeBuiltins.define batch "fsharp_char_to_string" <@ fun (code: int64) ->
            let s = Str.create 1L
            Str.set s 0L code
            Str.finish s
        @>
        // Keep the quotient signed: negating the whole of Int64.MinValue
        // would overflow. Only the individual remainders need a sign change.
        NativeBuiltins.define batch "fsharp_int64_to_string" <@ fun (num: int64) ->
            let mutable len = if num < 0L then 2L else 1L
            let mutable q = num / 10L
            while q <> 0L do
                len <- len + 1L
                q <- q / 10L
            let s = Str.create len
            let mutable pos = len
            let mutable n = num
            let first = if num < 0L then 1L else 0L
            while pos > first do
                pos <- pos - 1L
                let d = n % 10L
                Str.set s pos (if d < 0L then 48L - d else 48L + d)
                n <- n / 10L
            if num < 0L then Str.set s 0L 45L
            Str.finish s
        @>
        let maxConcatLength = Js.QuoteLang.TypedPtr.PrebuiltRangeError.MaxStringLength
        let invalidConcat = NativeBuiltins.InvalidBlockSizeReason
        // Count non-overlapping ordinal matches, then copy the result in one
        // allocation. Reload source references after the allocation can move them.
        NativeBuiltins.define batch "fsharp_string_replace" <@ fun (text: Val) (search: Val) (replacement: Val) ->
            let len = Str.length (toAbsolute text)
            let size = Str.length (toAbsolute search)
            let repl = Str.length (toAbsolute replacement)
            let mutable matches = 0L
            let mutable i = 0L
            while i + size <= len do
                let mutable k = 0L
                while k < size && Str.get (toAbsolute text) (i + k) = Str.get (toAbsolute search) k do
                    k <- k + 1L
                if k = size then
                    matches <- matches + 1L
                    i <- i + size
                else i <- i + 1L
            let count = len + matches * (repl - size)
            if matches = 0L then text
            elif count > maxConcatLength then
                heapExhausted invalidConcat count |> ignore
                Val 0
            else
                let result = Str.create count
                let src = toAbsolute text
                let needle = toAbsolute search
                let mutable pos = 0L
                let mutable j = 0L
                while j < len do
                    let mutable k = 0L
                    if j + size <= len then
                        while k < size && Str.get src (j + k) = Str.get needle k do
                            k <- k + 1L
                    if k = size then
                        if repl <> 0L then Str.copy result pos (toAbsolute replacement) 0L repl
                        pos <- pos + repl
                        j <- j + size
                    else
                        Str.set result pos (Str.get src j)
                        pos <- pos + 1L
                        j <- j + 1L
                Str.finish result
        @>
        // StringBuilder and String.concat accumulate tagged UTF-16 units and
        // string chunks in a ResizeArray. Length and indexing never flatten it.
        let data = Js.QuoteLang.TypedPtr.Offsets.ArrayData
        let payload = Js.QuoteLang.TypedPtr.Offsets.BlockData
        NativeBuiltins.defineNoGc batch "fsharp_string_builder_length" <@ fun (parts: Val) ->
            let a = toAbsolute parts
            let c = load32i (a + 4L)
            let small = int32 c &&& 7 = 1
            let count = if small then load16i (a + 2L) else int64 (decodeSmi (load32i (toAbsolute c + payload)))
            let start = if small then a + data else toAbsolute c + payload + 4L
            let mutable len = 0L
            let mutable i = 0L
            while i < count do
                let part = load32i (start + i * 4L)
                if int32 part &&& 7 = 1 then len <- len + 1L
                elif int32 part <> 0 then len <- len + Str.length (toAbsolute part)
                i <- i + 1L
            len
        @>
        NativeBuiltins.defineNoGc batch "fsharp_string_builder_char_at" <@ fun (parts: Val) (index: int64) ->
            let a = toAbsolute parts
            let c = load32i (a + 4L)
            let small = int32 c &&& 7 = 1
            let count = if small then load16i (a + 2L) else int64 (decodeSmi (load32i (toAbsolute c + payload)))
            let start = if small then a + data else toAbsolute c + payload + 4L
            let mutable result = 0L
            let mutable offset = index
            let mutable i = 0L
            while i < count && offset >= 0L do
                let part = load32i (start + i * 4L)
                if int32 part &&& 7 = 1 then
                    if offset = 0L then result <- int64 (decodeSmi part)
                    offset <- offset - 1L
                elif int32 part <> 0 then
                    let chunk = toAbsolute part
                    let len = Str.length chunk
                    if offset < len then result <- Str.get chunk offset
                    offset <- offset - len
                i <- i + 1L
            result
        @>
        NativeBuiltins.define batch "fsharp_string_builder_to_string" <@ fun (parts: Val) ->
            let len = fsharp_string_builder_length parts
            if len > maxConcatLength then
                heapExhausted invalidConcat len |> ignore
                Val 0
            else
                let result = Str.create len
                // Open only after Str.create, which may move the builder and parts.
                let a = toAbsolute parts
                let c = load32i (a + 4L)
                let small = int32 c &&& 7 = 1
                let count = if small then load16i (a + 2L) else int64 (decodeSmi (load32i (toAbsolute c + payload)))
                let start = if small then a + data else toAbsolute c + payload + 4L
                let mutable pos = 0L
                let mutable i = 0L
                while i < count do
                    let part = load32i (start + i * 4L)
                    if int32 part &&& 7 = 1 then
                        Str.set result pos (int64 (decodeSmi part))
                        pos <- pos + 1L
                    elif int32 part <> 0 then
                        let chunk = toAbsolute part
                        let size = Str.length chunk
                        Str.copy result pos chunk 0L size
                        pos <- pos + size
                    i <- i + 1L
                Str.finish result
        @>
        NativeBuiltins.define batch "str_concat" <@ fun (a: Val) (b: Val) ->
            let lenA = if int32 a = 0 then 0L else (int64 (load32int (toAbsolute a)) &&& 0xFFFFFFFFL) >>> 8
            let lenB = if int32 b = 0 then 0L else (int64 (load32int (toAbsolute b)) &&& 0xFFFFFFFFL) >>> 8
            let len = lenA + lenB
            if len > maxConcatLength then
                heapExhausted invalidConcat len |> ignore
                0
            else
                let r = allocBytes ((4L + len * 2L + 7L) &&& ~~~7L)
                store32i r (int32 (1L ||| (len <<< 8))) |> ignore
                let mutable i = 0L
                while i < lenA do
                    store16i (r + stringData + i * 2L) (load16i (toAbsolute a + stringData + i * 2L)) |> ignore
                    i <- i + 1L
                let mutable j = 0L
                while j < lenB do
                    store16i (r + stringData + (lenA + j) * 2L) (load16i (toAbsolute b + stringData + j * 2L)) |> ignore
                    j <- j + 1L
                int32 (heapRef r)
        @>
        // s.Substring / slicing: the code units [start, end) (Smis, clamped to the string and
        // swapped when reversed), as js/Runtime's method_str_substring, which the JS host aliases.
        NativeBuiltins.define batch "fsharp_string_substring" <@ fun (str: Val) (startIdx: Val) (endIdx: Val) ->
            let s = Str.open_ str
            let len = Str.length s
            let mutable s' = if (int32 startIdx &&& 7) = 1 then int64 (decodeSmi startIdx) else 0L
            let mutable e' = if (int32 endIdx &&& 7) = 1 then int64 (decodeSmi endIdx) else len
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
        // String(char[]): a string of the code units of an F# char[] (a bytes block of 4-byte
        // elements), as js/FSharpRuntime's. Str.create can collect, so the array is opened after it.
        let blockLengthOff = Js.QuoteLang.TypedPtr.Offsets.BlockLength
        let blockDataOff = Js.QuoteLang.TypedPtr.Offsets.BlockData
        NativeBuiltins.define batch "fsharp_string_from_char_array" <@ fun (arr: Val) ->
            let len = (int64 (load32int (toAbsolute arr + blockLengthOff))) &&& 0xFFFFFFFFL
            if len <= 0L then
                Str.literal ""
            else
                let result = Str.create len
                let src = toAbsolute arr
                let mutable i = 0L
                while i < len do
                    Str.set result i (int64 (load32int (src + blockDataOff + i * 4L)) &&& 0xFFFFL)
                    i <- i + 1L
                Str.finish result
        @>
        NativeBuiltins.define batch "fsharp_string_alloc" <@ fun (len: Val) ->
            let n = int64 (decodeSmi len)
            if n <= 0L then Str.literal ""
            else
                let r = Str.create n
                Str.finish r
        @>
        let maxStringLength = Js.QuoteLang.TypedPtr.PrebuiltRangeError.MaxStringLength
        let invalidSize = NativeBuiltins.InvalidBlockSizeReason
        NativeBuiltins.define batch "fsharp_string_from_utf8" <@ fun (src: int64) (len: int64) ->
            let mutable units = 0L
            let mutable i = 0L
            while i < len do
                let r = fsharp_utf8_decode_at src i len
                units <- units + (if (r >>> 3) >= 0x10000L then 2L else 1L)
                i <- i + (r &&& 7L)
            if len < 0L || units > maxStringLength then
                heapExhausted invalidSize len |> ignore
                0
            else
                // Allocated with its size (checked against the nursery): written at the
                // allocation pointer unchecked, a long text could run past the semispace.
                let a = allocBytes ((4L + units * 2L + 7L) &&& ~~~7L)
                store32i a (int32 (1L ||| (units <<< 8))) |> ignore
                let mutable j = 0L
                let mutable p = 0L
                while p < len do
                    let r = fsharp_utf8_decode_at src p len
                    let c = r >>> 3
                    if c >= 0x10000L then
                        let v = c - 0x10000L
                        store16i (a + stringData + j * 2L) (0xD800L ||| (v >>> 10)) |> ignore
                        store16i (a + stringData + j * 2L + 2L) (0xDC00L ||| (v &&& 0x3FFL)) |> ignore
                        j <- j + 2L
                    else
                        store16i (a + stringData + j * 2L) c |> ignore
                        j <- j + 1L
                    p <- p + (r &&& 7L)
                int32 (heapRef a)
        @> }

/// Every pack of the F# runtime, the generic ones they use first.
let packs : NativeBuiltins.Pack list = [ NativeBuiltins.heapPack; arrayPack; stringPack ]

/// Install the F# runtime packs with NativeBuiltins (idempotent). Hosts that compile F# programs
/// natively (test-native, rbtc) call this once, next to installing the F# language pack.
let register () =
    for p in packs do
        NativeBuiltins.install p
