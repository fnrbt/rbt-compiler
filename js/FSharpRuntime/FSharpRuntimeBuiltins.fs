/// Runtime builtins for the F# front-end (experiments/fcs-renderer).
///
/// F#-compiled code runs on the JS heap and calls runtime builtins like JS code
/// does, but it needs some of its own: compact F# arrays, int64/float parsing
/// with .NET semantics, the Unicode-data lookups used by the text engine, and
/// F# names for a few JS builtins. They are defined here, not in the JS engine's
/// builtin registry, and are only compiled into the runtime when a front-end
/// calls `install` - the JS engine never does.
module Js.Runtime.FSharpRuntimeBuiltins

open System
open Microsoft.FSharp.Quotations
open Js.Object.JsObject
open Js.QuoteLang.TypedPtr
open Js.QuoteLang.QuoteLang
open Js.Runtime.Context
open Js.Runtime.Promise
open Js.Runtime.Microtask
open Js.Runtime.BuiltinRegistry

module FloatI = Js.QuoteLang.Float

let private defineAll () =
    // Values the quotations below splice in (the JS registry binds the same
    // ones for its own object-allocation builtins).
    let allocEndOffset = Js.Runtime.Context.ContextOffsets.AllocEnd
    let protoBaseShapeId = int32 (Js.Object.Shape.registry.ProtoBaseShape.Id)
    let objectProtoOffset = Js.Runtime.Context.ContextOffsets.ObjectProtoAddr

    // Allocate a compact F# array as an F# aggregate: [packed][root-mask][items...].
    // Length is Smi-encoded to match arr_alloc's ABI. Root arrays use the
    // all-root bitmap sentinel so arrays longer than 32 fields remain precise
    // enough for refs; raw arrays use a zero bitmap.
    define "fsharp_array_alloc_root" <@ fun (len: int32) ->
        let rawLen = int64 (decodeSmi len)
        let slotCount = rawLen + 1L
        if rawLen < 0L || slotCount >= 0xFFFFL then
            0
        else
            let a = allocPtr()
            let header = int32 (10L ||| (0x42L <<< 8) ||| (slotCount <<< 16))
            store32i a header |> ignore
            store32i (a + 4L) -1 |> ignore
            let mutable i = 0L
            while i < rawLen do
                store32i (a + 8L + i * 4L) 0 |> ignore
                i <- i + 1L
            let total = 8L + rawLen * 4L
            let aligned = (total + 7L) &&& ~~~7L
            allocPtrSet (a + aligned) |> ignore
            int32 (a - heapBase())
    @>

    define "fsharp_array_alloc_raw" <@ fun (len: int32) ->
        let rawLen = int64 (decodeSmi len)
        let slotCount = rawLen + 1L
        if rawLen < 0L || slotCount >= 0xFFFFL then
            0
        else
            let a = allocPtr()
            let header = int32 (10L ||| (0x42L <<< 8) ||| (slotCount <<< 16))
            store32i a header |> ignore
            store32i (a + 4L) 0 |> ignore
            let mutable i = 0L
            while i < rawLen do
                store32i (a + 8L + i * 4L) 0 |> ignore
                i <- i + 1L
            let total = 8L + rawLen * 4L
            let aligned = (total + 7L) &&& ~~~7L
            allocPtrSet (a + aligned) |> ignore
            int32 (a - heapBase())
    @>

    define "fsharp_byte_array_alloc" <@ fun (len: int32) ->
        let rawLen = int64 (decodeSmi len)
        if rawLen < 0L || rawLen >= 0xFFFFL then
            0
        else
            let a = allocPtr()
            let header = int32 (11L ||| (0x42L <<< 8) ||| (rawLen <<< 16))
            store32i a header |> ignore
            store32i (a + 4L) 0 |> ignore
            let total = 8L + rawLen
            let aligned = (total + 7L) &&& ~~~7L
            let mutable i = 0L
            while i < aligned - 8L do
                store8i (a + 8L + i) 0L |> ignore
                i <- i + 1L
            allocPtrSet (a + aligned) |> ignore
            int32 (a - heapBase())
    @>

    define "fsharp_array_set" <@ fun (arr: Val) (idx: int32) (value: Val) ->
        if arr <> 0 then
            let mutable a = toAbsolute arr
            while load8i a = 7L do
                a <- toAbsolute (load32i (a + 4L))
            let tag = load8i a
            if tag = 10L && (idx &&& 7) = 1 then
                let i = int64 (decodeSmi idx)
                let slotCount = ((int64 (load32i a) >>> 16) &&& 0xFFFFL) - 1L
                if i >= 0L && i < slotCount then
                    store32i (a + 8L + i * 4L) value |> ignore
        0
    @>

    // F# StringBuilder lowering stores string chunks and tagged char codes in
    // a private array-backed buffer. Join without allocating a one-char string
    // for every appended char.
    define "fsharp_string_builder_to_string" <@ fun (arr: Val) ->
        let resolveAbs (value: Val) =
            let mutable abs = toAbsolute value
            let mutable heapTag = int64 (JsString.tag (JsString.header abs))
            while heapTag = 7L do
                let fwd = JsForwarding.forwarded (JsForwarding.header abs)
                abs <- toAbsolute fwd
                heapTag <- int64 (JsString.tag (JsString.header abs))
            abs

        let writeString (dst: int64) (pos0: int64) (src: int64) =
            let len = Str.length src
            Str.copy dst pos0 src 0L len
            pos0 + len

        let elemStringAbs (elem: Val) =
            if elem = 2 || elem = 3 then
                Str.open_ (Str.literal "")
            elif elem = 4 then
                Str.open_ (Str.literal "false")
            elif elem = 5 then
                Str.open_ (Str.literal "true")
            elif (elem &&& 7) = 0 && elem <> 0 then
                let absElem = resolveAbs elem
                let elemHeapTag = int64 (JsString.tag (JsString.header absElem))
                if elemHeapTag = 1L then absElem
                else Str.open_ (Str.literal "")
            else
                Str.open_ (Str.literal "")

        let arrAbs0 = resolveAbs arr
        let arrHeapTag = int64 (JsString.tag (JsString.header arrAbs0))
        if arrHeapTag <> 4L then
            Str.literal ""
        else
            let len = Arr.length arrAbs0
            if len = 0L then
                Str.literal ""
            else
                let mutable totalLen = 0L
                let mutable i = 0L
                while i < len do
                    let arrNow = resolveAbs arr
                    let elem = Arr.get arrNow i
                    if (elem &&& 7) = 1 then
                        totalLen <- totalLen + 1L
                    else
                        let elemText = elemStringAbs elem
                        totalLen <- totalLen + Str.length elemText
                    i <- i + 1L
                let result = Str.create totalLen
                let mutable pos = 0L
                let mutable j = 0L
                while j < len do
                    let arrNow = resolveAbs arr
                    let elem = Arr.get arrNow j
                    if (elem &&& 7) = 1 then
                        Str.set result pos (int64 (decodeSmi elem))
                        pos <- pos + 1L
                    else
                        let elemText = elemStringAbs elem
                        pos <- writeString result pos elemText
                    j <- j + 1L
                Str.finish result
    @>

    // String(char[]): one string from the code units of a compact F# array
    // ([header: slot count << 16][mask][one raw 32-bit slot per element]).
    // The lowering used to make one str_fromCharCode and one str_concat call per
    // character. Str.create can collect, so the array's address is taken again
    // after it; nothing allocates between that and the last read.
    define "fsharp_string_from_char_array" <@ fun (arr: Val) ->
        let len = ((int64 (load32i (toAbsolute arr)) >>> 16) &&& 0xFFFFL) - 1L
        if len <= 0L then
            Str.literal ""
        else
            let result = Str.create len
            let src = toAbsolute arr
            let mutable i = 0L
            while i < len do
                Str.set result i (int64 (load32i (src + 8L + i * 4L)) &&& 0xFFFFL)
                i <- i + 1L
            Str.finish result
    @>

    // ToLowerInvariant / ToUpperInvariant, ASCII range (what the JS builtin these names used
    // to alias does). A string with nothing to convert is returned as it is - no allocation, as
    // in .NET - which is the common case for tag and attribute names; the HTML tokenizer also
    // lowers its whole input per raw-text element, so the loops take four code units per step:
    // for 16-bit lanes below 0x80, bit 7 of (x + 63) says x >= 'A' and bit 7 of (x + 37) says
    // x > 'Z' (31 and 5 for 'a'..'z'); the case bit is bit 5. Str.create can collect, so the
    // source is reopened after it.
    define "fsharp_string_to_lower" <@ fun (str: Val) ->
        let s0 = Str.open_ str
        let len = Str.length s0
        // Is there anything to convert? Four code units per step where all four are ASCII.
        let mutable first = 0L
        let mutable found = 0L
        while found = 0L && first + 4L <= len do
            let w = load64i (s0 + 4L + first * 2L)
            if (w &&& 0xFF80FF80FF80FF80L) = 0L then
                if ((w + 0x003F003F003F003FL) &&& ~~~(w + 0x0025002500250025L) &&& 0x0080008000800080L) <> 0L then found <- 1L
                else first <- first + 4L
            else
                let mutable k = 0L
                while found = 0L && k < 4L do
                    let ch = Str.get s0 (first + k)
                    if ch >= 65L && ch <= 90L then found <- 1L
                    k <- k + 1L
                if found = 0L then first <- first + 4L
        while found = 0L && first < len do
            let ch = Str.get s0 first
            if ch >= 65L && ch <= 90L then found <- 1L
            else first <- first + 1L
        if found = 0L then
            str
        else
            let newStr = Str.create len
            let s = Str.open_ str
            let mutable i = 0L
            while i + 4L <= len do
                let w = load64i (s + 4L + i * 2L)
                if (w &&& 0xFF80FF80FF80FF80L) = 0L then
                    let m = (w + 0x003F003F003F003FL) &&& ~~~(w + 0x0025002500250025L) &&& 0x0080008000800080L
                    store64i (newStr + 4L + i * 2L) (w ||| (m >>> 2)) |> ignore
                else
                    let mutable k = 0L
                    while k < 4L do
                        let ch = Str.get s (i + k)
                        Str.set newStr (i + k) (if ch >= 65L && ch <= 90L then ch + 32L else ch)
                        k <- k + 1L
                i <- i + 4L
            while i < len do
                let ch = Str.get s i
                Str.set newStr i (if ch >= 65L && ch <= 90L then ch + 32L else ch)
                i <- i + 1L
            Str.finish newStr
    @>

    define "fsharp_string_to_upper" <@ fun (str: Val) ->
        let s0 = Str.open_ str
        let len = Str.length s0
        // Is there anything to convert? Four code units per step where all four are ASCII.
        let mutable first = 0L
        let mutable found = 0L
        while found = 0L && first + 4L <= len do
            let w = load64i (s0 + 4L + first * 2L)
            if (w &&& 0xFF80FF80FF80FF80L) = 0L then
                if ((w + 0x001F001F001F001FL) &&& ~~~(w + 0x0005000500050005L) &&& 0x0080008000800080L) <> 0L then found <- 1L
                else first <- first + 4L
            else
                let mutable k = 0L
                while found = 0L && k < 4L do
                    let ch = Str.get s0 (first + k)
                    if ch >= 97L && ch <= 122L then found <- 1L
                    k <- k + 1L
                if found = 0L then first <- first + 4L
        while found = 0L && first < len do
            let ch = Str.get s0 first
            if ch >= 97L && ch <= 122L then found <- 1L
            else first <- first + 1L
        if found = 0L then
            str
        else
            let newStr = Str.create len
            let s = Str.open_ str
            let mutable i = 0L
            while i + 4L <= len do
                let w = load64i (s + 4L + i * 2L)
                if (w &&& 0xFF80FF80FF80FF80L) = 0L then
                    let m = (w + 0x001F001F001F001FL) &&& ~~~(w + 0x0005000500050005L) &&& 0x0080008000800080L
                    store64i (newStr + 4L + i * 2L) (w &&& ~~~(m >>> 2)) |> ignore
                else
                    let mutable k = 0L
                    while k < 4L do
                        let ch = Str.get s (i + k)
                        Str.set newStr (i + k) (if ch >= 97L && ch <= 122L then ch - 32L else ch)
                        k <- k + 1L
                i <- i + 4L
            while i < len do
                let ch = Str.get s i
                Str.set newStr i (if ch >= 97L && ch <= 122L then ch - 32L else ch)
                i <- i + 1L
            Str.finish newStr
    @>

    // String.Replace(old, new): EVERY non-overlapping occurrence, left to right (the JS
    // `replace` this name used to alias replaces the first only). An empty `old` would throw in
    // .NET; the front-end passes strings only, and an empty one returns the string unchanged.
    // Str.create can collect, so all three strings are reopened after it.
    define "fsharp_string_replace" <@ fun (str: Val) (search: Val) (replacement: Val) ->
        let s0 = Str.open_ str
        let sr0 = Str.open_ search
        let len = Str.length s0
        let searchLen = Str.length sr0
        let replLen = Str.length (Str.open_ replacement)
        // Pass 1 counts the occurrences, pass 2 copies; both scan left to right and skip past a
        // match, so they see the same occurrences. (Explicit loops: Str.find's temporaries are
        // not fresh per use.)
        let mutable count = 0L
        let mutable pos = 0L
        if searchLen > 0L then
            while pos + searchLen <= len do
                let mutable k = 0L
                while k < searchLen && Str.get s0 (pos + k) = Str.get sr0 k do
                    k <- k + 1L
                if k = searchLen then
                    count <- count + 1L
                    pos <- pos + searchLen
                else
                    pos <- pos + 1L
        if count = 0L then
            str
        else
            let newStr = Str.create (len + count * (replLen - searchLen))
            let s = Str.open_ str
            let sr = Str.open_ search
            let r = Str.open_ replacement
            let mutable src = 0L
            let mutable out = 0L
            while src < len do
                let mutable k = 0L
                if src + searchLen <= len then
                    while k < searchLen && Str.get s (src + k) = Str.get sr k do
                        k <- k + 1L
                if src + searchLen <= len && k = searchLen then
                    let mutable m = 0L
                    while m < replLen do
                        Str.set newStr (out + m) (Str.get r m)
                        m <- m + 1L
                    out <- out + replLen
                    src <- src + searchLen
                else
                    Str.set newStr out (Str.get s src)
                    out <- out + 1L
                    src <- src + 1L
            Str.finish newStr
    @>

    define "fsharp_int64_to_string" <@ fun (num: int64) ->
        let isNeg = num < 0L
        let mutable digitCount = 0L
        let mutable tmp = num
        if tmp = 0L then digitCount <- 1L
        else
            while tmp <> 0L do
                digitCount <- digitCount + 1L
                tmp <- tmp / 10L
        let strLen = if isNeg then digitCount + 1L else digitCount
        let newStr = Str.create strLen
        let mutable pos = strLen - 1L
        let mutable n = num
        if n = 0L then
            Str.set newStr 0L 48L
        else
            while n <> 0L do
                let digit = if isNeg then -(n % 10L) else n % 10L
                Str.set newStr pos (digit + 48L)
                n <- n / 10L
                pos <- pos - 1L
        if isNeg then Str.set newStr 0L 45L
        Str.finish newStr
    @>

    define "fsharp_int64_parse_raw" <@ fun (value: Val) ->
        let tag = value &&& 7
        if tag = 1 then
            int64 (decodeSmi value)
        elif tag = 0 && value <> 0 then
            let s = Str.open_ value
            let len = Str.length s
            let mutable i = 0L
            let mutable neg = 0L
            let mutable result = 0L
            let mutable valid = 0L
            let mutable ok = 1L
            while i < len do
                let c = Str.get s i
                if c = 32L || c = 9L || c = 10L || c = 13L || c = 12L || c = 11L then
                    i <- i + 1L
                else
                    i <- i + len + 1L
            if i > len then i <- i - len - 1L
            if i < len then
                if Str.get s i = 45L then
                    neg <- 1L
                    i <- i + 1L
                elif Str.get s i = 43L then
                    i <- i + 1L
            let mutable scanning = 1L
            while i < len && scanning = 1L do
                let c = Str.get s i
                if c >= 48L && c <= 57L then
                    result <- result * 10L + (c - 48L)
                    valid <- 1L
                    i <- i + 1L
                elif c = 32L || c = 9L || c = 10L || c = 13L || c = 12L || c = 11L then
                    scanning <- 0L
                else
                    ok <- 0L
                    scanning <- 0L
            while i < len && ok = 1L do
                let c = Str.get s i
                if c = 32L || c = 9L || c = 10L || c = 13L || c = 12L || c = 11L then
                    i <- i + 1L
                else
                    ok <- 0L
            if valid = 1L && ok = 1L then
                if neg = 1L then -result else result
            else
                0L
        else
            0L
    @>

    define "fsharp_int64_parse_ok_raw" <@ fun (value: Val) ->
        let tag = value &&& 7
        if tag = 1 then
            1L
        elif tag = 0 && value <> 0 then
            let s = Str.open_ value
            let len = Str.length s
            let mutable i = 0L
            let mutable neg = 0L
            let mutable result = 0L
            let mutable valid = 0L
            let mutable ok = 1L
            while i < len do
                let c = Str.get s i
                if c = 32L || c = 9L || c = 10L || c = 13L || c = 12L || c = 11L then
                    i <- i + 1L
                else
                    i <- i + len + 1L
            if i > len then i <- i - len - 1L
            if i < len then
                if Str.get s i = 45L then
                    neg <- 1L
                    i <- i + 1L
                elif Str.get s i = 43L then
                    i <- i + 1L
            let mutable scanning = 1L
            while i < len && scanning = 1L do
                let c = Str.get s i
                if c >= 48L && c <= 57L then
                    let digit = c - 48L
                    let maxQuot = 922337203685477580L
                    let maxRem = if neg = 1L then 8L else 7L
                    if result < 0L || result > maxQuot || (result = maxQuot && digit > maxRem) then
                        ok <- 0L
                        scanning <- 0L
                    else
                        result <- result * 10L + digit
                        valid <- 1L
                        i <- i + 1L
                elif c = 32L || c = 9L || c = 10L || c = 13L || c = 12L || c = 11L then
                    scanning <- 0L
                else
                    ok <- 0L
                    scanning <- 0L
            while i < len && ok = 1L do
                let c = Str.get s i
                if c = 32L || c = 9L || c = 10L || c = 13L || c = 12L || c = 11L then
                    i <- i + 1L
                else
                    ok <- 0L
            if valid = 1L && ok = 1L then 1L else 0L
        else
            0L
    @>

    define "fsharp_int64_parse_radix_raw" <@ fun (value: Val) (radix: int64) ->
        let tag = value &&& 7
        if tag = 1 then
            int64 (decodeSmi value)
        elif tag = 0 && value <> 0 && radix >= 2L && radix <= 36L then
            let s = Str.open_ value
            let len = Str.length s
            let mutable i = 0L
            let mutable neg = 0L
            let mutable result = 0L
            let mutable valid = 0L
            let mutable ok = 1L
            while i < len do
                let c = Str.get s i
                if c = 32L || c = 9L || c = 10L || c = 13L || c = 12L || c = 11L then
                    i <- i + 1L
                else
                    i <- i + len + 1L
            if i > len then i <- i - len - 1L
            if i < len then
                if Str.get s i = 45L then
                    neg <- 1L
                    i <- i + 1L
                elif Str.get s i = 43L then
                    i <- i + 1L
            if radix = 16L && i + 1L < len && Str.get s i = 48L then
                let nx = Str.get s (i + 1L)
                if nx = 120L || nx = 88L then
                    i <- i + 2L
            let mutable scanning = 1L
            while i < len && scanning = 1L do
                let c = Str.get s i
                let mutable digit = -1L
                if c >= 48L && c <= 57L then digit <- c - 48L
                elif c >= 97L && c <= 122L then digit <- c - 87L
                elif c >= 65L && c <= 90L then digit <- c - 55L
                if digit >= 0L && digit < radix then
                    result <- result * radix + digit
                    valid <- 1L
                    i <- i + 1L
                elif c = 32L || c = 9L || c = 10L || c = 13L || c = 12L || c = 11L then
                    scanning <- 0L
                else
                    ok <- 0L
                    scanning <- 0L
            while i < len && ok = 1L do
                let c = Str.get s i
                if c = 32L || c = 9L || c = 10L || c = 13L || c = 12L || c = 11L then
                    i <- i + 1L
                else
                    ok <- 0L
            if valid = 1L && ok = 1L then
                if neg = 1L then -result else result
            else
                0L
        else
            0L
    @>

    define "fsharp_int64_parse_radix_ok_raw" <@ fun (value: Val) (radix: int64) ->
        let tag = value &&& 7
        if tag = 1 then
            1L
        elif tag = 0 && value <> 0 && radix >= 2L && radix <= 36L then
            let s = Str.open_ value
            let len = Str.length s
            let mutable i = 0L
            let mutable neg = 0L
            let mutable result = 0L
            let mutable valid = 0L
            let mutable ok = 1L
            while i < len do
                let c = Str.get s i
                if c = 32L || c = 9L || c = 10L || c = 13L || c = 12L || c = 11L then
                    i <- i + 1L
                else
                    i <- i + len + 1L
            if i > len then i <- i - len - 1L
            if i < len then
                if Str.get s i = 45L then
                    neg <- 1L
                    i <- i + 1L
                elif Str.get s i = 43L then
                    i <- i + 1L
            if radix = 16L && i + 1L < len && Str.get s i = 48L then
                let nx = Str.get s (i + 1L)
                if nx = 120L || nx = 88L then
                    i <- i + 2L
            let mutable scanning = 1L
            while i < len && scanning = 1L do
                let c = Str.get s i
                let mutable digit = -1L
                if c >= 48L && c <= 57L then digit <- c - 48L
                elif c >= 97L && c <= 122L then digit <- c - 87L
                elif c >= 65L && c <= 90L then digit <- c - 55L
                if digit >= 0L && digit < radix then
                    let posQuot = 9223372036854775807L / radix
                    let posRem = 9223372036854775807L - (posQuot * radix)
                    let negExtra = if posRem + 1L >= radix then 1L else 0L
                    let maxQuot = if neg = 1L then posQuot + negExtra else posQuot
                    let maxRem = if neg = 1L then posRem + 1L - (negExtra * radix) else posRem
                    if result < 0L || result > maxQuot || (result = maxQuot && digit > maxRem) then
                        ok <- 0L
                        scanning <- 0L
                    else
                        result <- result * radix + digit
                        valid <- 1L
                        i <- i + 1L
                elif c = 32L || c = 9L || c = 10L || c = 13L || c = 12L || c = 11L then
                    scanning <- 0L
                else
                    ok <- 0L
                    scanning <- 0L
            while i < len && ok = 1L do
                let c = Str.get s i
                if c = 32L || c = 9L || c = 10L || c = 13L || c = 12L || c = 11L then
                    i <- i + 1L
                else
                    ok <- 0L
            if valid = 1L && ok = 1L then 1L else 0L
        else
            0L
    @>

    define "fsharp_uint64_parse_ok_raw" <@ fun (value: Val) ->
        let tag = value &&& 7
        if tag = 1 then
            1L
        elif tag = 0 && value <> 0 then
            let s = Str.open_ value
            let len = Str.length s
            let mutable i = 0L
            let mutable result = 0L
            let mutable valid = 0L
            let mutable ok = 1L
            while i < len do
                let c = Str.get s i
                if c = 32L || c = 9L || c = 10L || c = 13L || c = 12L || c = 11L then
                    i <- i + 1L
                else
                    i <- i + len + 1L
            if i > len then i <- i - len - 1L
            if i < len then
                if Str.get s i = 45L then
                    ok <- 0L
                elif Str.get s i = 43L then
                    i <- i + 1L
            let mutable scanning = 1L
            while i < len && scanning = 1L && ok = 1L do
                let c = Str.get s i
                if c >= 48L && c <= 57L then
                    let digit = c - 48L
                    let maxQuot = 1844674407370955161L
                    let maxRem = 5L
                    if result < 0L || result > maxQuot || (result = maxQuot && digit > maxRem) then
                        ok <- 0L
                        scanning <- 0L
                    else
                        result <- result * 10L + digit
                        valid <- 1L
                        i <- i + 1L
                elif c = 32L || c = 9L || c = 10L || c = 13L || c = 12L || c = 11L then
                    scanning <- 0L
                else
                    ok <- 0L
                    scanning <- 0L
            while i < len && ok = 1L do
                let c = Str.get s i
                if c = 32L || c = 9L || c = 10L || c = 13L || c = 12L || c = 11L then
                    i <- i + 1L
                else
                    ok <- 0L
            if valid = 1L && ok = 1L then 1L else 0L
        else
            0L
    @>

    define "fsharp_uint64_parse_radix_ok_raw" <@ fun (value: Val) (radix: int64) ->
        let tag = value &&& 7
        if tag = 1 then
            1L
        elif tag = 0 && value <> 0 && radix >= 2L && radix <= 36L then
            let s = Str.open_ value
            let len = Str.length s
            let mutable i = 0L
            let mutable result = 0L
            let mutable valid = 0L
            let mutable ok = 1L
            while i < len do
                let c = Str.get s i
                if c = 32L || c = 9L || c = 10L || c = 13L || c = 12L || c = 11L then
                    i <- i + 1L
                else
                    i <- i + len + 1L
            if i > len then i <- i - len - 1L
            if i < len then
                if Str.get s i = 45L then
                    ok <- 0L
                elif Str.get s i = 43L then
                    i <- i + 1L
            if radix = 16L && i + 1L < len && Str.get s i = 48L then
                let nx = Str.get s (i + 1L)
                if nx = 120L || nx = 88L then
                    i <- i + 2L
            let mutable scanning = 1L
            while i < len && scanning = 1L && ok = 1L do
                let c = Str.get s i
                let mutable digit = -1L
                if c >= 48L && c <= 57L then digit <- c - 48L
                elif c >= 97L && c <= 122L then digit <- c - 87L
                elif c >= 65L && c <= 90L then digit <- c - 55L
                if digit >= 0L && digit < radix then
                    let halfMax = 9223372036854775807L
                    let halfQuot = halfMax / radix
                    let halfRem = halfMax - (halfQuot * radix)
                    let doubledRem = halfRem * 2L + 1L
                    let maxQuot = halfQuot * 2L + (doubledRem / radix)
                    let maxRem = doubledRem - ((doubledRem / radix) * radix)
                    if result < 0L || result > maxQuot || (result = maxQuot && digit > maxRem) then
                        ok <- 0L
                        scanning <- 0L
                    else
                        result <- result * radix + digit
                        valid <- 1L
                        i <- i + 1L
                elif c = 32L || c = 9L || c = 10L || c = 13L || c = 12L || c = 11L then
                    scanning <- 0L
                else
                    ok <- 0L
                    scanning <- 0L
            while i < len && ok = 1L do
                let c = Str.get s i
                if c = 32L || c = 9L || c = 10L || c = 13L || c = 12L || c = 11L then
                    i <- i + 1L
                else
                    ok <- 0L
            if valid = 1L && ok = 1L then 1L else 0L
        else
            0L
    @>

    define "fsharp_char_to_string" <@ fun (code: int64) ->
        Str.char code
    @>

    define "fsharp_float_unbox_raw" <@ fun (x: Val) ->
        let tag = x &&& 7
        if tag = 1 then
            FloatI.fromInt (int64 (decodeSmi x))
        elif tag = 0 && x <> 0 then
            let absX = toAbsolute x
            let heapTag = load8i absX
            if heapTag = 0L then Num.bits absX
            else 0x7FF8000000000000L
        else
            0x7FF8000000000000L
    @>

    define "fsharp_float_from_value_raw" <@ fun (value: Val) ->
        let nan = 0x7FF8000000000000L
        let tag = value &&& 7
        if tag = 1 then
            FloatI.fromInt (int64 (decodeSmi value))
        elif tag = 0 && value <> 0 then
            let absValue = toAbsolute value
            let heapTag = load8i absValue
            if heapTag = 0L then
                Num.bits absValue
            elif heapTag = 1L then
                let s = absValue
                let len = Str.length s
                let mutable i = 0L
                let mutable neg = 0L
                while i < len do
                    let ws = Str.get s i
                    if ws = 32L || ws = 9L || ws = 10L || ws = 13L then
                        i <- i + 1L
                    else
                        i <- i + len + 1L
                if i > len then i <- i - len - 1L
                if i >= len then
                    nan
                else
                    if Str.get s i = 45L then
                        neg <- 1L
                        i <- i + 1L
                    elif Str.get s i = 43L then
                        i <- i + 1L
                    let mutable isNaNText = 0L
                    if i + 2L < len
                       && Str.get s i = 78L
                       && Str.get s (i + 1L) = 97L
                       && Str.get s (i + 2L) = 78L then
                        let mutable textOk = 1L
                        let mutable ti = i + 3L
                        while ti < len do
                            let tc = Str.get s ti
                            if tc = 32L || tc = 9L || tc = 10L || tc = 13L then ti <- ti + 1L
                            else textOk <- 0L; ti <- len
                        if textOk = 1L then isNaNText <- 1L
                    let mutable isInf = 0L
                    if isNaNText = 0L
                       && i + 7L < len
                       && Str.get s i = 73L
                       && Str.get s (i + 1L) = 110L
                       && Str.get s (i + 2L) = 102L
                       && Str.get s (i + 3L) = 105L
                       && Str.get s (i + 4L) = 110L
                       && Str.get s (i + 5L) = 105L
                       && Str.get s (i + 6L) = 116L
                       && Str.get s (i + 7L) = 121L then
                        let mutable infOk = 1L
                        let mutable ti = i + 8L
                        while ti < len do
                            let tc = Str.get s ti
                            if tc = 32L || tc = 9L || tc = 10L || tc = 13L then ti <- ti + 1L
                            else infOk <- 0L; ti <- len
                        if infOk = 1L then isInf <- 1L
                    if isNaNText = 1L then
                        nan
                    elif isInf = 1L then
                        if neg = 1L then 0xFFF0000000000000L else 0x7FF0000000000000L
                    else
                        let mutable whole = 0L
                        let mutable fracPart = 0L
                        let mutable fracDiv = 1L
                        let mutable hasDigit = 0L
                        let mutable hasDot = 0L
                        let mutable hasE = 0L
                        let mutable eSign = 1L
                        let mutable eVal = 0L
                        let mutable eDigits = 0L
                        let mutable eSignSeen = 0L
                        while i < len do
                            let c = Str.get s i
                            if hasE = 1L then
                                if c >= 48L && c <= 57L then
                                    eVal <- eVal * 10L + (c - 48L)
                                    eDigits <- eDigits + 1L
                                elif c = 43L && eDigits = 0L && eSignSeen = 0L then
                                    eSign <- 1L
                                    eSignSeen <- 1L
                                elif c = 45L && eDigits = 0L && eSignSeen = 0L then
                                    eSign <- -1L
                                    eSignSeen <- 1L
                                else
                                    i <- i + len + 1L
                            elif c >= 48L && c <= 57L then
                                if hasDot = 1L then
                                    fracPart <- fracPart * 10L + (c - 48L)
                                    fracDiv <- fracDiv * 10L
                                else
                                    whole <- whole * 10L + (c - 48L)
                                hasDigit <- 1L
                            elif c = 46L && hasDot = 0L then
                                hasDot <- 1L
                            elif (c = 101L || c = 69L) && hasDigit = 1L && hasE = 0L then
                                hasE <- 1L
                            else
                                i <- i + len + 1L
                            i <- i + 1L
                        let mutable trailOk = 1L
                        if i > len then
                            let actualEnd = i - len - 1L
                            let mutable ti = actualEnd
                            while ti < len do
                                let tc = Str.get s ti
                                if tc = 32L || tc = 9L || tc = 10L || tc = 13L then ti <- ti + 1L
                                else trailOk <- 0L; ti <- len
                        if hasDigit = 1L && trailOk = 1L && (hasE = 0L || eDigits > 0L) then
                            let mutable bits = FloatI.fromInt whole
                            if hasDot = 1L then
                                let frac = FloatI.div (FloatI.fromInt fracPart) (FloatI.fromInt fracDiv)
                                bits <- FloatI.add bits frac
                            if neg = 1L then
                                bits <- FloatI.sub 0L bits
                            if hasE = 1L then
                                let mutable ep = eVal * eSign
                                let mutable mul = FloatI.fromInt 1L
                                let ten = FloatI.fromInt 10L
                                if ep > 0L then
                                    while ep > 0L do
                                        mul <- FloatI.mul mul ten
                                        ep <- ep - 1L
                                    bits <- FloatI.mul bits mul
                                elif ep < 0L then
                                    while ep < 0L do
                                        mul <- FloatI.mul mul ten
                                        ep <- ep + 1L
                                    bits <- FloatI.div bits mul
                            bits
                        else
                            nan
            else
                nan
        else
            nan
    @>

    define "fsharp_float_parse_ok_raw" <@ fun (value: Val) ->
        let tag = value &&& 7
        if tag = 1 then
            1L
        elif tag = 0 && value <> 0 then
            let absValue = toAbsolute value
            let heapTag = load8i absValue
            if heapTag = 0L then
                1L
            elif heapTag = 1L then
                let s = absValue
                let len = Str.length s
                let mutable i = 0L
                let mutable ok = 1L
                while i < len do
                    let ws = Str.get s i
                    if ws = 32L || ws = 9L || ws = 10L || ws = 13L then
                        i <- i + 1L
                    else
                        i <- i + len + 1L
                if i > len then i <- i - len - 1L
                if i >= len then
                    0L
                else
                    if Str.get s i = 45L || Str.get s i = 43L then
                        i <- i + 1L
                    let mutable isNaNText = 0L
                    if i + 2L < len
                       && Str.get s i = 78L
                       && Str.get s (i + 1L) = 97L
                       && Str.get s (i + 2L) = 78L then
                        let mutable textOk = 1L
                        let mutable ti = i + 3L
                        while ti < len do
                            let tc = Str.get s ti
                            if tc = 32L || tc = 9L || tc = 10L || tc = 13L then ti <- ti + 1L
                            else textOk <- 0L; ti <- len
                        if textOk = 1L then isNaNText <- 1L
                    let mutable isInf = 0L
                    if isNaNText = 0L
                       && i + 7L < len
                       && Str.get s i = 73L
                       && Str.get s (i + 1L) = 110L
                       && Str.get s (i + 2L) = 102L
                       && Str.get s (i + 3L) = 105L
                       && Str.get s (i + 4L) = 110L
                       && Str.get s (i + 5L) = 105L
                       && Str.get s (i + 6L) = 116L
                       && Str.get s (i + 7L) = 121L then
                        let mutable infOk = 1L
                        let mutable ti = i + 8L
                        while ti < len do
                            let tc = Str.get s ti
                            if tc = 32L || tc = 9L || tc = 10L || tc = 13L then ti <- ti + 1L
                            else infOk <- 0L; ti <- len
                        if infOk = 1L then isInf <- 1L
                    if isNaNText = 1L || isInf = 1L then
                        1L
                    else
                        let mutable hasDigit = 0L
                        let mutable hasDot = 0L
                        let mutable hasE = 0L
                        let mutable eDigits = 0L
                        let mutable eSignSeen = 0L
                        while i < len do
                            let c = Str.get s i
                            if hasE = 1L then
                                if c >= 48L && c <= 57L then
                                    eDigits <- eDigits + 1L
                                elif c = 43L && eDigits = 0L && eSignSeen = 0L then
                                    eSignSeen <- 1L
                                elif c = 45L && eDigits = 0L && eSignSeen = 0L then
                                    eSignSeen <- 1L
                                else
                                    i <- i + len + 1L
                            elif c >= 48L && c <= 57L then
                                hasDigit <- 1L
                            elif c = 46L && hasDot = 0L then
                                hasDot <- 1L
                            elif (c = 101L || c = 69L) && hasDigit = 1L && hasE = 0L then
                                hasE <- 1L
                            else
                                i <- i + len + 1L
                            i <- i + 1L
                        let mutable trailOk = 1L
                        if i > len then
                            let actualEnd = i - len - 1L
                            let mutable ti = actualEnd
                            while ti < len do
                                let tc = Str.get s ti
                                if tc = 32L || tc = 9L || tc = 10L || tc = 13L then ti <- ti + 1L
                                else trailOk <- 0L; ti <- len
                        if hasDigit = 1L && trailOk = 1L && (hasE = 0L || eDigits > 0L) then 1L else 0L
            else
                0L
        else
            0L
    @>

    define "fsharp_float_arith" <@ fun (op: int64) (a: Val) (b: Val) ->
        let mutable fa = 0x7FF8000000000000L
        let mutable fb = 0x7FF8000000000000L
        let tagA = a &&& 7
        let tagB = b &&& 7
        if tagA = 1 then
            fa <- FloatI.fromInt (int64 (decodeSmi a))
        elif tagA = 0 && a <> 0 then
            let absA = toAbsolute a
            if load8i absA = 0L then fa <- Num.bits absA
        elif a = 5 then
            fa <- FloatI.fromInt 1L
        elif a = 0 || a = 4 || a = 2 then
            fa <- FloatI.fromInt 0L
        if tagB = 1 then
            fb <- FloatI.fromInt (int64 (decodeSmi b))
        elif tagB = 0 && b <> 0 then
            let absB = toAbsolute b
            if load8i absB = 0L then fb <- Num.bits absB
        elif b = 5 then
            fb <- FloatI.fromInt 1L
        elif b = 0 || b = 4 || b = 2 then
            fb <- FloatI.fromInt 0L
        let resultBits =
            if op = 0L then FloatI.add fa fb
            elif op = 1L then FloatI.sub fa fb
            elif op = 2L then FloatI.mul fa fb
            elif op = 3L then FloatI.div fa fb
            else
                let quotient = FloatI.div fa fb
                let truncQ = FloatI.fromInt (FloatI.toInt quotient)
                FloatI.sub fa (FloatI.mul truncQ fb)
        let ri = FloatI.toInt resultBits
        if FloatI.fromInt ri = resultBits && ri >= -268435456L && ri <= 268435455L then
            mkSmi (int32 ri)
        else
            Num.create resultBits
    @>

    define "fsharp_float_compare_raw" <@ fun (op: int64) (a: Val) (b: Val) ->
        let mutable fa = 0x7FF8000000000000L
        let mutable fb = 0x7FF8000000000000L
        let tagA = a &&& 7
        let tagB = b &&& 7
        if tagA = 1 then
            fa <- FloatI.fromInt (int64 (decodeSmi a))
        elif tagA = 0 && a <> 0 then
            let absA = toAbsolute a
            if load8i absA = 0L then fa <- Num.bits absA
        elif a = 5 then
            fa <- FloatI.fromInt 1L
        elif a = 0 || a = 4 || a = 2 then
            fa <- FloatI.fromInt 0L
        if tagB = 1 then
            fb <- FloatI.fromInt (int64 (decodeSmi b))
        elif tagB = 0 && b <> 0 then
            let absB = toAbsolute b
            if load8i absB = 0L then fb <- Num.bits absB
        elif b = 5 then
            fb <- FloatI.fromInt 1L
        elif b = 0 || b = 4 || b = 2 then
            fb <- FloatI.fromInt 0L
        let expA = (fa >>> 52) &&& 0x7FFL
        let manA = fa &&& 0x000FFFFFFFFFFFFFL
        let expB = (fb >>> 52) &&& 0x7FFL
        let manB = fb &&& 0x000FFFFFFFFFFFFFL
        if (expA = 0x7FFL && manA <> 0L) || (expB = 0x7FFL && manB <> 0L) then
            if op = 5L then 1L else 0L
        else
            let cmp = FloatI.cmp fa fb
            if op = 0L then
                if cmp < 0L then 1L else 0L
            elif op = 1L then
                if cmp <= 0L then 1L else 0L
            elif op = 2L then
                if cmp > 0L then 1L else 0L
            elif op = 3L then
                if cmp >= 0L then 1L else 0L
            elif op = 4L then
                if cmp = 0L then 1L else 0L
            elif op = 5L then
                if cmp <> 0L then 1L else 0L
            else
                if cmp >= 0L then 1L else 0L
    @>

    // __fsharp_regex_empty_match: create the runtime representation used for a failed
    // F# Regex.Match value. It is an empty capture array: Success=false,
    // Value="", Groups.Count=0 under the F# Regex lowering rules.
    define "fsharp_regex_empty_match" <@ fun () ->
        let result = Arr.create 0L
        Arr.finish result
    @>

    // fsharp_object_new: F# obj() value construction. This intentionally
    // shares the object heap representation with JavaScript objects while
    // keeping the F# frontend out of raw JsNewObject syntax.
    define "fsharp_object_new" <@ fun () ->
        let cap = 16L
        let propsBytes = (4L + cap * 4L + 7L) &&& ~~~7L
        let totalBytes = 24L + propsBytes
        let objAddr0 = allocPtr()
        let objEnd0 = objAddr0 + totalBytes
        let allocEnd0 = load64i(contextBase() + allocEndOffset)
        let objAddr =
            if objEnd0 > allocEnd0 then
                allocPtrSet objEnd0 |> ignore
                allocPtr()
            else
                objAddr0
        let objEnd = objAddr + totalBytes
        let propsAddr = objAddr + 24L
        store32i objAddr (int32 (2L ||| (0x42L <<< 8) ||| (4L <<< 16))) |> ignore
        store32i (objAddr + 4L) protoBaseShapeId |> ignore
        store32i (objAddr + 8L) (int32 (toOffset propsAddr)) |> ignore
        store32i (objAddr + 12L) 0 |> ignore
        store32i (objAddr + 16L) 0 |> ignore
        store32i propsAddr (int32 (8L ||| (0x42L <<< 8) ||| (cap <<< 16))) |> ignore
        let mutable zi2 = 4L
        while zi2 < 4L + cap * 4L do
            store32i (propsAddr + zi2) 0 |> ignore
            zi2 <- zi2 + 4L
        let objProto = load64i(contextBase() + objectProtoOffset)
        if objProto <> 0L then
            store32i (propsAddr + 4L) (int32 objProto) |> ignore
        else
            store32i (propsAddr + 4L) 2 |> ignore
        allocPtrSet objEnd |> ignore
        toOffset objAddr
    @>

    defineBuiltins <@
        let fsharp_ucd_data_length (_dummy: int64) =
            let ucdBase = load64i (contextBase() + ContextOffsets.UcdBaseAddr)
            let tableCount = load8i (ucdBase + 7L)
            let mutable i = 0L
            let mutable length = 8L + tableCount * 12L
            while i < tableCount do
                let dirOff = 8L + i * 12L
                let tableEnd = int64 (load32i (ucdBase + dirOff + 4L)) + int64 (load32i (ucdBase + dirOff + 8L))
                if tableEnd > length then
                    length <- tableEnd
                i <- i + 1L
            length

        let fsharp_ucd_copy_to_byte_array (target: Val) (targetOff: int64) (sourceOff: int64) (count: int64) =
            let ucdBase = load64i (contextBase() + ContextOffsets.UcdBaseAddr)
            let dataLength = fsharp_ucd_data_length 0L
            if target <> 0 then
                let targetBase = toAbsolute target
                let targetLength = ((int64 (load32i targetBase) >>> 16) &&& 0xFFFFL)
                let mutable i = 0L
                while i < count && sourceOff + i < dataLength && targetOff + i < targetLength do
                    store8i (targetBase + 8L + targetOff + i) (load8i (ucdBase + sourceOff + i)) |> ignore
                    i <- i + 1L
                i
            else
                0L

        let fsharp_ucd_find_table (tagValue: int64) =
            let ucdBase = load64i (contextBase() + ContextOffsets.UcdBaseAddr)
            let tableCount = load8i (ucdBase + 7L)
            let mutable i = 0L
            let mutable found = 0L
            while i < tableCount do
                let dirOff = 8L + i * 12L
                if int64 (load32i (ucdBase + dirOff)) = tagValue then
                    found <- int64 (load32i (ucdBase + dirOff + 4L))
                    i <- tableCount
                i <- i + 1L
            found

        let fsharp_ucd_lookup2_table (tagValue: int64) (codePoint: int64) =
            let ucdBase = load64i (contextBase() + ContextOffsets.UcdBaseAddr)
            let tableOff = fsharp_ucd_find_table tagValue
            let blockShift = load8i (ucdBase + tableOff)
            let stage1Len = load16i (ucdBase + tableOff + 1L)
            let defaultBlk = load16i (ucdBase + tableOff + 8L)
            let stage1Off = tableOff + 10L
            let stage2Off = stage1Off + stage1Len * 2L
            let s1idx = codePoint >>> (int32 blockShift)
            let blockIdx =
                if s1idx < stage1Len then load16i (ucdBase + stage1Off + s1idx * 2L)
                else defaultBlk
            let idx = blockIdx + (codePoint &&& ((1L <<< (int32 blockShift)) - 1L))
            load16i (ucdBase + stage2Off + idx * 2L)

        let fsharp_ucd_lookup4_table (tagValue: int64) (codePoint: int64) =
            let ucdBase = load64i (contextBase() + ContextOffsets.UcdBaseAddr)
            let tableOff = fsharp_ucd_find_table tagValue
            let blockShift = load8i (ucdBase + tableOff)
            let stage1Len = load16i (ucdBase + tableOff + 1L)
            let defaultBlk = load16i (ucdBase + tableOff + 8L)
            let stage1Off = tableOff + 10L
            let stage2Off = stage1Off + stage1Len * 2L
            let s1idx = codePoint >>> (int32 blockShift)
            let blockIdx =
                if s1idx < stage1Len then load16i (ucdBase + stage1Off + s1idx * 2L)
                else defaultBlk
            let idx = blockIdx + (codePoint &&& ((1L <<< (int32 blockShift)) - 1L))
            signExtend32 (int64 (load32i (ucdBase + stage2Off + idx * 4L)))

        let fsharp_ucd_binary_search (tagValue: int64) (codePoint: int64) =
            let ucdBase = load64i (contextBase() + ContextOffsets.UcdBaseAddr)
            let tableOff = fsharp_ucd_find_table tagValue
            let count = int64 (load32i (ucdBase + tableOff))
            let entriesOff = tableOff + 4L
            let mutable lo = 0L
            let mutable hi = count - 1L
            let mutable result = codePoint
            while lo <= hi do
                let mid = lo + (hi - lo) / 2L
                let entryOff = entriesOff + mid * 8L
                let midCp = signExtend32 (int64 (load32i (ucdBase + entryOff)))
                if midCp = codePoint then
                    result <- signExtend32 (int64 (load32i (ucdBase + entryOff + 4L)))
                    lo <- hi + 1L
                elif midCp < codePoint then
                    lo <- mid + 1L
                else
                    hi <- mid - 1L
            result

        let fsharp_ucd_empty_int_array (_dummy: int64) =
            let a = allocPtr()
            store32i a (int32 (10L ||| (0x42L <<< 8) ||| (1L <<< 16))) |> ignore
            store32i (a + 4L) 0 |> ignore
            allocPtrSet (a + 8L) |> ignore
            int32 (a - heapBase())

        let fsharp_ucd_alloc_decomposition_array (ucdBase: int64) (poolOff: int64) (pOff: int64) (pLen: int64) =
            let a = allocPtr()
            let header = int32 (10L ||| (0x42L <<< 8) ||| ((pLen + 1L) <<< 16))
            store32i a header |> ignore
            store32i (a + 4L) 0 |> ignore
            let mutable i = 0L
            while i < pLen do
                store32i (a + 8L + i * 4L) (load32i (ucdBase + poolOff + (pOff + i) * 4L)) |> ignore
                i <- i + 1L
            let total = 8L + pLen * 4L
            let aligned = (total + 7L) &&& ~~~7L
            allocPtrSet (a + aligned) |> ignore
            int32 (a - heapBase())

        let fsharp_ucd_lookup_decomposition (tagValue: int64) (codePoint: int64) =
            let ucdBase = load64i (contextBase() + ContextOffsets.UcdBaseAddr)
            let tableOff = fsharp_ucd_find_table tagValue
            let count = int64 (load32i (ucdBase + tableOff))
            let entriesOff = tableOff + 4L
            let poolOff = entriesOff + count * 8L
            let mutable lo = 0L
            let mutable hi = count - 1L
            let mutable result = 0
            while lo <= hi do
                let mid = lo + (hi - lo) / 2L
                let entryOff = entriesOff + mid * 8L
                let midCp = signExtend32 (int64 (load32i (ucdBase + entryOff)))
                if midCp = codePoint then
                    let pOff = load16i (ucdBase + entryOff + 4L)
                    let pLen = load16i (ucdBase + entryOff + 6L)
                    result <- fsharp_ucd_alloc_decomposition_array ucdBase poolOff pOff pLen
                    lo <- hi + 1L
                elif midCp < codePoint then
                    lo <- mid + 1L
                else
                    hi <- mid - 1L
            if result = 0 then fsharp_ucd_empty_int_array 0L else result

        let fsharp_ucd_lookup_composition (tagValue: int64) (starter: int64) (combining: int64) =
            let ucdBase = load64i (contextBase() + ContextOffsets.UcdBaseAddr)
            let tableOff = fsharp_ucd_find_table tagValue
            let count = int64 (load32i (ucdBase + tableOff))
            let entriesOff = tableOff + 4L
            let key1 =
                ((starter >>> 16) &&& 0xFFFFL)
                ||| (((combining >>> 16) &&& 0xFFFFL) <<< 16)
            let key2 =
                (starter &&& 0xFFFFL)
                ||| ((combining &&& 0xFFFFL) <<< 16)
            let mutable lo = 0L
            let mutable hi = count - 1L
            let mutable result = -1L
            while lo <= hi do
                let mid = lo + (hi - lo) / 2L
                let entryOff = entriesOff + mid * 12L
                let mk1 = int64 (load32i (ucdBase + entryOff))
                let mk2 = int64 (load32i (ucdBase + entryOff + 4L))
                if mk1 = key1 && mk2 = key2 then
                    result <- signExtend32 (int64 (load32i (ucdBase + entryOff + 8L)))
                    lo <- hi + 1L
                elif mk1 < key1 || (mk1 = key1 && mk2 < key2) then
                    lo <- mid + 1L
                else
                    hi <- mid - 1L
            result

        let fsharp_ucd_lookup2_has_bit (tagValue: int64) (mask: int64) (codePoint: int64) =
            if (fsharp_ucd_lookup2_table tagValue codePoint &&& mask) <> 0L then 1L else 0L

        let fsharp_ucd_general_category (codePoint: int64) =
            fsharp_ucd_lookup4_table 1163022147L codePoint &&& 0x1FL

        let fsharp_ucd_bidi_class (codePoint: int64) =
            (fsharp_ucd_lookup4_table 1163022147L codePoint >>> 5) &&& 0x1FL

        let fsharp_ucd_canonical_combining_class (codePoint: int64) =
            (fsharp_ucd_lookup4_table 1163022147L codePoint >>> 10) &&& 0xFFL

        let fsharp_ucd_bidi_paired_bracket_type (codePoint: int64) =
            (fsharp_ucd_lookup4_table 1163022147L codePoint >>> 18) &&& 0x3L

        let fsharp_ucd_script (codePoint: int64) =
            fsharp_ucd_lookup2_table 1414546259L codePoint

        let fsharp_ucd_joining_type (codePoint: int64) =
            fsharp_ucd_lookup4_table 1346455635L codePoint &&& 0x7L

        let fsharp_ucd_joining_group (codePoint: int64) =
            (fsharp_ucd_lookup4_table 1346455635L codePoint >>> 3) &&& 0x3FL

        let fsharp_ucd_indic_syllabic_category (codePoint: int64) =
            (fsharp_ucd_lookup4_table 1346455635L codePoint >>> 9) &&& 0x3FL

        let fsharp_ucd_indic_positional_category (codePoint: int64) =
            (fsharp_ucd_lookup4_table 1346455635L codePoint >>> 15) &&& 0xFL

        let fsharp_ucd_grapheme_cluster_break (codePoint: int64) =
            fsharp_ucd_lookup2_table 1262834242L codePoint &&& 0xFL

        let fsharp_ucd_word_break (codePoint: int64) =
            (fsharp_ucd_lookup2_table 1262834242L codePoint >>> 4) &&& 0x1FL

        let fsharp_ucd_sentence_break (codePoint: int64) =
            (fsharp_ucd_lookup2_table 1262834242L codePoint >>> 9) &&& 0xFL

        let fsharp_ucd_line_break (codePoint: int64) =
            fsharp_ucd_lookup2_table 1162758476L codePoint &&& 0x3FL

        let fsharp_ucd_east_asian_width (codePoint: int64) =
            (fsharp_ucd_lookup2_table 1162758476L codePoint >>> 6) &&& 0x7L

        let fsharp_ucd_vertical_orientation (codePoint: int64) =
            (fsharp_ucd_lookup2_table 1162758476L codePoint >>> 9) &&& 0x3L

        let fsharp_ucd_is_emoji (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit 1195461702L 0x1L codePoint

        let fsharp_ucd_is_emoji_presentation (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit 1195461702L 0x2L codePoint

        let fsharp_ucd_is_emoji_modifier (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit 1195461702L 0x4L codePoint

        let fsharp_ucd_is_emoji_modifier_base (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit 1195461702L 0x8L codePoint

        let fsharp_ucd_is_emoji_component (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit 1195461702L 0x10L codePoint

        let fsharp_ucd_is_extended_pictographic (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit 1195461702L 0x20L codePoint

        let fsharp_ucd_nfc_quick_check (codePoint: int64) =
            (fsharp_ucd_lookup2_table 1195461702L codePoint >>> 6) &&& 0x3L

        let fsharp_ucd_nfd_quick_check (codePoint: int64) =
            (fsharp_ucd_lookup2_table 1195461702L codePoint >>> 8) &&& 0x3L

        let fsharp_ucd_nfkc_quick_check (codePoint: int64) =
            (fsharp_ucd_lookup2_table 1195461702L codePoint >>> 10) &&& 0x3L

        let fsharp_ucd_nfkd_quick_check (codePoint: int64) =
            (fsharp_ucd_lookup2_table 1195461702L codePoint >>> 12) &&& 0x3L

        let fsharp_ucd_is_alphabetic (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit 1347571778L 0x0001L codePoint

        let fsharp_ucd_is_white_space (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit 1347571778L 0x0002L codePoint

        let fsharp_ucd_is_default_ignorable (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit 1347571778L 0x0004L codePoint

        let fsharp_ucd_is_grapheme_base (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit 1347571778L 0x0008L codePoint

        let fsharp_ucd_is_grapheme_extend (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit 1347571778L 0x0010L codePoint

        let fsharp_ucd_is_bidi_control (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit 1347571778L 0x0020L codePoint

        let fsharp_ucd_is_join_control (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit 1347571778L 0x0040L codePoint

        let fsharp_ucd_is_id_start (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit 1347571778L 0x0080L codePoint

        let fsharp_ucd_is_id_continue (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit 1347571778L 0x0100L codePoint

        let fsharp_ucd_is_xid_start (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit 1347571778L 0x0200L codePoint

        let fsharp_ucd_is_xid_continue (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit 1347571778L 0x0400L codePoint

        let fsharp_ucd_is_math (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit 1347571778L 0x0800L codePoint

        let fsharp_ucd_is_uppercase (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit 1347571778L 0x1000L codePoint

        let fsharp_ucd_is_lowercase (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit 1347571778L 0x2000L codePoint

        let fsharp_ucd_is_noncharacter (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit 1347571778L 0x4000L codePoint

        let fsharp_ucd_is_variation_selector (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit 1347571778L 0x8000L codePoint

        let fsharp_ucd_bidi_paired_bracket (codePoint: int64) =
            fsharp_ucd_binary_search 1414222402L codePoint

        let fsharp_ucd_bidi_mirroring_glyph (codePoint: int64) =
            fsharp_ucd_binary_search 1381124429L codePoint

        let fsharp_ucd_canonical_decomposition (codePoint: int64) =
            fsharp_ucd_lookup_decomposition 1347240772L codePoint

        let fsharp_ucd_compatibility_decomposition (codePoint: int64) =
            fsharp_ucd_lookup_decomposition 1296254019L codePoint

        let fsharp_ucd_canonical_compose (starter: int64) (combining: int64) =
            fsharp_ucd_lookup_composition 1347243843L starter combining

        let fsharp_ucd_simple_uppercase (codePoint: int64) =
            fsharp_ucd_binary_search 1380996419L codePoint

        let fsharp_ucd_simple_lowercase (codePoint: int64) =
            fsharp_ucd_binary_search 1381452867L codePoint

        let fsharp_ucd_simple_titlecase (codePoint: int64) =
            fsharp_ucd_binary_search 1280595011L codePoint

        fsharp_ucd_simple_titlecase
    @>

let private registerAliases () =
    registerAlias "fsharp_string_substring" "method_str_substring"
    registerAlias "fsharp_string_index_of" "method_str_indexOf"
    registerAlias "fsharp_string_contains" "method_str_includes"
    registerAlias "fsharp_string_trim" "method_str_trim"
    registerAlias "fsharp_string_trim_start" "method_str_trimStart"
    registerAlias "fsharp_string_trim_end" "method_str_trimEnd"
    registerAlias "fsharp_string_split_parts" "method_str_split"
    registerAlias "fsharp_string_split_parts_remove_empty" "method_str_split_remove_empty"
    registerAlias "fsharp_resize_array_len_smi" "arr_len_smi"
    registerAlias "fsharp_resize_array_get_index" "arr_get_index"
    registerAlias "fsharp_resize_array_index_of" "method_arr_indexOf"
    registerAlias "fsharp_resize_array_index_of_from" "method_arr_indexOf_from"
    registerAlias "fsharp_resize_array_set" "arr_set"
    registerAlias "fsharp_resize_array_push" "method_arr_push"
    registerAlias "fsharp_array_backed_pop" "method_arr_pop"
    registerAlias "fsharp_resize_array_pop" "method_arr_pop"
    registerAlias "fsharp_resize_array_splice" "method_arr_splice"
    registerAlias "fsharp_float_box_raw" "num_from_f64_bits"
    registerAlias "fsharp_float_to_int_raw" "number_to_int_raw"
    registerAlias "fsharp_float_to_string" "to_string"
    registerAlias "fsharp_float_abs" "math_abs"
    registerAlias "fsharp_float_floor" "math_floor"
    registerAlias "fsharp_float_ceil" "math_ceil"
    registerAlias "fsharp_float_round" "math_round"
    registerAlias "fsharp_float_sqrt" "math_sqrt"
    registerAlias "fsharp_float_sin" "math_sin"
    registerAlias "fsharp_float_cos" "math_cos"
    registerAlias "fsharp_float_tan" "math_tan"
    registerAlias "fsharp_float_asin" "math_asin"
    registerAlias "fsharp_float_acos" "math_acos"
    registerAlias "fsharp_float_atan" "math_atan"
    registerAlias "fsharp_float_log" "math_log"
    registerAlias "fsharp_float_log2" "math_log2"
    registerAlias "fsharp_float_log10" "math_log10"
    registerAlias "fsharp_float_exp" "math_exp"
    registerAlias "fsharp_float_cbrt" "math_cbrt"
    registerAlias "fsharp_float_pow" "math_pow"
    registerAlias "fsharp_float_atan2" "math_atan2"

/// Install everything the F# front-end needs from the backend and the runtime:
/// the F# language pack (compiler/FSharp/) and these runtime builtins. Call once,
/// before the JS runtime is initialised and before the first compilation.
let install () =
    Js.IR.Backend.install Js.FSharpBackend.Pack.pack
    installRuntimeBuiltinPack
        { Name = "fsharp"
          Define = defineAll
          RegisterAliases = registerAliases }
