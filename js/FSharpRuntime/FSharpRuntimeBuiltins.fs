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
    // Pack builtins are quoted before the JS builtin group registers its calls.
    Js.QuoteLang.Compile.registerBuiltinMethod (getMethodInfo <@ Js.Runtime.Builtins.js_throw_range_error @>)
    // Values the quotations below splice in (the JS registry binds the same
    // ones for its own object-allocation builtins).
    let allocEndOffset = Js.Runtime.Context.ContextOffsets.AllocEnd
    let protoBaseShapeId = int32 (Js.Object.Shape.registry.ProtoBaseShape.Id)
    let objectProtoOffset = Js.Runtime.Context.ContextOffsets.ObjectProtoAddr

    // The source int is a raw int32, not a Smi. Allocate the JS array directly:
    // looking up the Array constructor in the global object is observable after
    // page code replaces it. Slots begin as holes, as for Array(length).
    define "fsharp_js_new_array" <@ fun (length: int64) ->
        if length < 0L then
            Js.Runtime.Builtins.js_throw_range_error () |> ignore
        let array = Arr.create length
        let mutable i = 0L
        while i < length do
            Arr.set array i (Val 7)
            i <- i + 1L
        Arr.finish array
    @>

    // `xs.[i]` of a ResizeArray: what the JS runtime's arr_get_index does (a hole reads as
    // undefined, a forwarded element is followed), in a group that allocates nothing, so a read is
    // a plain call without a safepoint. An F# program reads its resize arrays in loops.
    defineBuiltinsNoGc <@
        let fsharp_resize_array_get_index (arr: int64) (index: int64) =
            if index < 0L then 3L
            else
                let a = Arr.open_ (Val (int32 arr))
                let len = Arr.length a
                if index < len then
                    let mutable value = Arr.get a index
                    if int32 value = 7 then
                        value <- Val 3
                    elif int32 value &&& 7 = 0 && int32 value <> 0 then
                        let mutable absValue = toAbsolute value
                        let mutable heapTag = load8i absValue
                        while heapTag = 7L do
                            value <- JsForwarding.forwarded (JsForwarding.header absValue)
                            absValue <- toAbsolute value
                            heapTag <- load8i absValue
                    int64 value
                else
                    3L
        fsharp_resize_array_get_index
    @>

    // The number of collections so far: an address-keyed table goes stale when it changes.
    let gcCountAddr = Js.Runtime.Builtins.gcMinorCountAddr
    defineBuiltinsNoGc <@
        let fsharp_gc_count (_unused: int64) = load64i gcCountAddr
        fsharp_gc_count
    @>

    // F# arrays are the backend's storage blocks (docs/HEAP-LAYOUTS.md, TypedPtr.Offsets): an
    // array of references a slots block, an array of raw 32-bit scalars a bytes block of 4-byte
    // elements, a byte[] a bytes block of bytes - each with its 32-bit length at +4 and the
    // elements at +8. The length comes Smi-encoded (arr_alloc's ABI). The checked allocators
    // collect, zero-fill, use old space for a block the nursery cannot take and throw the
    // RangeError for a negative length.
    define "fsharp_array_alloc_root" <@ fun (len: Val) ->
        heap_slots_alloc (int64 (decodeSmi len))
    @>

    define "fsharp_array_alloc_raw" <@ fun (len: Val) ->
        heap_bytes_alloc (int64 (decodeSmi len)) 4L
    @>

    define "fsharp_byte_array_alloc" <@ fun (len: Val) ->
        heap_bytes_alloc (int64 (decodeSmi len)) 1L
    @>

    define "fsharp_string_alloc" <@ fun (len: Val) ->
        let n = int64 (decodeSmi len)
        if n <= 0L then Str.literal ""
        else
            let r = Str.create n
            Str.finish r
    @>

    let slotsBlockTag = Js.QuoteLang.TypedPtr.Offsets.SlotsBlockTag
    let bytesBlockTag = Js.QuoteLang.TypedPtr.Offsets.BytesBlockTag
    let blockLengthOff = Js.QuoteLang.TypedPtr.Offsets.BlockLength
    let blockDataOff = Js.QuoteLang.TypedPtr.Offsets.BlockData

    define "fsharp_array_set" <@ fun (arr: Val) (idx: Val) (value: Val) ->
        if int32 arr <> 0 then
            let mutable a = toAbsolute arr
            while load8i a = 7L do
                a <- toAbsolute (load32i (a + 4L))
            let tag = load8i a
            if (tag = slotsBlockTag || tag = bytesBlockTag) && (int32 idx &&& 7) = 1 then
                let i = int64 (decodeSmi idx)
                let length = (int64 (load32int (a + blockLengthOff))) &&& 0xFFFFFFFFL
                if i >= 0L && i < length then
                    store32i (a + blockDataOff + i * 4L) (int32 value) |> ignore
        0
    @>

    // F# StringBuilder lowering stores string chunks and tagged char codes in
    // a private array-backed buffer. Join without allocating a one-char string
    // for every appended char.
    define "fsharp_string_builder_to_string" <@ fun (arr: Val) ->
        // Everything is inline (no local function): a call to one is a safepoint, and an
        // address live across it is re-derived - for the unfinished result in old space (a
        // text larger than the nursery) that gave a wrong address and the text was lost.
        // Nothing between Str.create and Str.finish allocates either: an allocation (a
        // Str.literal for an empty part) would be placed over an unfinished result in the
        // nursery. A null part (a null string) is empty, as in .NET; false / true (never
        // pushed by the lowering) are their text; any other element is empty.
        let mutable arrAbs = toAbsolute arr
        while int64 (JsString.tag (JsString.header arrAbs)) = 7L do
            arrAbs <- toAbsolute (JsForwarding.forwarded (JsForwarding.header arrAbs))
        if int64 (JsString.tag (JsString.header arrAbs)) <> 4L then
            Str.literal ""
        else
            let len = Arr.length arrAbs
            if len = 0L then
                Str.literal ""
            else
                let mutable totalLen = 0L
                let mutable i = 0L
                while i < len do
                    let elem = Arr.get arrAbs i
                    if (int32 elem &&& 7) = 1 then
                        totalLen <- totalLen + 1L
                    elif int32 elem = 4 then
                        totalLen <- totalLen + 5L
                    elif int32 elem = 5 then
                        totalLen <- totalLen + 4L
                    elif (int32 elem &&& 7) = 0 && elem <> (Val 0) then
                        let mutable e = toAbsolute elem
                        while int64 (JsString.tag (JsString.header e)) = 7L do
                            e <- toAbsolute (JsForwarding.forwarded (JsForwarding.header e))
                        if int64 (JsString.tag (JsString.header e)) = 1L then
                            totalLen <- totalLen + Str.length e
                    i <- i + 1L
                // Str.create can collect, so the array is opened again after it (the
                // parameter is a root: the collector updates it).
                let result = Str.create totalLen
                let mutable a = toAbsolute arr
                while int64 (JsString.tag (JsString.header a)) = 7L do
                    a <- toAbsolute (JsForwarding.forwarded (JsForwarding.header a))
                let mutable pos = 0L
                let mutable j = 0L
                while j < len do
                    let elem = Arr.get a j
                    if (int32 elem &&& 7) = 1 then
                        Str.set result pos (int64 (decodeSmi elem))
                        pos <- pos + 1L
                    elif int32 elem = 4 then
                        Str.set result pos 102L
                        Str.set result (pos + 1L) 97L
                        Str.set result (pos + 2L) 108L
                        Str.set result (pos + 3L) 115L
                        Str.set result (pos + 4L) 101L
                        pos <- pos + 5L
                    elif int32 elem = 5 then
                        Str.set result pos 116L
                        Str.set result (pos + 1L) 114L
                        Str.set result (pos + 2L) 117L
                        Str.set result (pos + 3L) 101L
                        pos <- pos + 4L
                    elif (int32 elem &&& 7) = 0 && elem <> (Val 0) then
                        let mutable e = toAbsolute elem
                        while int64 (JsString.tag (JsString.header e)) = 7L do
                            e <- toAbsolute (JsForwarding.forwarded (JsForwarding.header e))
                        if int64 (JsString.tag (JsString.header e)) = 1L then
                            let partLen = Str.length e
                            Str.copy result pos e 0L partLen
                            pos <- pos + partLen
                    j <- j + 1L
                Str.finish result
    @>

    // `sb.Length` and `sb.[i]` of the builder above without joining it (they used to call
    // fsharp_string_builder_to_string, a copy of the whole text per call: quadratic for the
    // `if sb.Length > 0 then sb.Append sep` loops). A walk over the parts that allocates
    // nothing. The lowering pushes only strings (null for a null string) and tagged char codes;
    // anything else counts as empty here. `char_at` takes an index inside the text.
    defineBuiltinsNoGc <@
        let fsharp_string_builder_length (arr: int64) =
            let mutable a = toAbsolute (Val (int32 arr))
            while int64 (JsString.tag (JsString.header a)) = 7L do
                a <- toAbsolute (JsForwarding.forwarded (JsForwarding.header a))
            if int64 (JsString.tag (JsString.header a)) <> 4L then 0L
            else
                let len = Arr.length a
                let mutable total = 0L
                let mutable i = 0L
                while i < len do
                    let elem = Arr.get a i
                    if (int32 elem &&& 7) = 1 then
                        total <- total + 1L
                    elif (int32 elem &&& 7) = 0 && elem <> (Val 0) then
                        let mutable e = toAbsolute elem
                        while int64 (JsString.tag (JsString.header e)) = 7L do
                            e <- toAbsolute (JsForwarding.forwarded (JsForwarding.header e))
                        if int64 (JsString.tag (JsString.header e)) = 1L then
                            total <- total + Str.length e
                    i <- i + 1L
                total
        fsharp_string_builder_length
    @>

    defineBuiltinsNoGc <@
        let fsharp_string_builder_char_at (arr: int64) (index: int64) =
            let mutable a = toAbsolute (Val (int32 arr))
            while int64 (JsString.tag (JsString.header a)) = 7L do
                a <- toAbsolute (JsForwarding.forwarded (JsForwarding.header a))
            let mutable result = 0L
            if int64 (JsString.tag (JsString.header a)) = 4L then
                let len = Arr.length a
                let mutable rest = index
                let mutable i = 0L
                while i < len do
                    let elem = Arr.get a i
                    if (int32 elem &&& 7) = 1 then
                        if rest = 0L then
                            result <- int64 (decodeSmi elem)
                            i <- len
                        else
                            rest <- rest - 1L
                    elif (int32 elem &&& 7) = 0 && elem <> (Val 0) then
                        let mutable e = toAbsolute elem
                        while int64 (JsString.tag (JsString.header e)) = 7L do
                            e <- toAbsolute (JsForwarding.forwarded (JsForwarding.header e))
                        if int64 (JsString.tag (JsString.header e)) = 1L then
                            let partLen = Str.length e
                            if rest < partLen then
                                result <- Str.get e rest
                                i <- len
                            else
                                rest <- rest - partLen
                    i <- i + 1L
            result
        fsharp_string_builder_char_at
    @>

    // String(char[]): one string from the code units of an F# char[] (a bytes block of
    // 4-byte elements: [header][length:32][one raw 32-bit element per char]).
    // The lowering used to make one str_fromCharCode and one str_concat call per
    // character. Str.create can collect, so the array's address is taken again
    // after it; nothing allocates between that and the last read.
    define "fsharp_string_from_char_array" <@ fun (arr: Val) ->
        let len = (int64 (load32i (toAbsolute arr + blockLengthOff))) &&& 0xFFFFFFFFL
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

    // System.Net.WebUtility.HtmlDecode as .NET does it. A '&' up to the next ';' (no '&' between)
    // is a reference: "#" digits (decimal: uint.TryParse with NumberStyles.Integer, so white space
    // around and a sign; "#x" / "#X" hexadecimal: digits only; both allow trailing '\0's) giving a
    // code point below U+D800 or in U+E000..U+10FFFF, or a name of .NET's table (HTML 4's 253
    // entities, looked up by .NET's key: up to 8 characters below U+0100, 8 bits each). A failed
    // number leaves the '&' and goes on after it; an unknown name stays as it is. The text never
    // grows, and is unchanged exactly when its length is: one pass counts, the second writes.
    // Str.create can collect, so the source is reopened after it.
    let htmlEntityLookup : Expr<int64 -> int64> =
        let entities = [|
            "AElig", 198; "Aacute", 193; "Acirc", 194; "Agrave", 192; "Alpha", 913; "Aring", 197; "Atilde", 195;
            "Auml", 196; "Beta", 914; "Ccedil", 199; "Chi", 935; "Dagger", 8225; "Delta", 916; "ETH", 208; "Eacute", 201;
            "Ecirc", 202; "Egrave", 200; "Epsilon", 917; "Eta", 919; "Euml", 203; "Gamma", 915; "Iacute", 205;
            "Icirc", 206; "Igrave", 204; "Iota", 921; "Iuml", 207; "Kappa", 922; "Lambda", 923; "Mu", 924; "Ntilde", 209;
            "Nu", 925; "OElig", 338; "Oacute", 211; "Ocirc", 212; "Ograve", 210; "Omega", 937; "Omicron", 927;
            "Oslash", 216; "Otilde", 213; "Ouml", 214; "Phi", 934; "Pi", 928; "Prime", 8243; "Psi", 936; "Rho", 929;
            "Scaron", 352; "Sigma", 931; "THORN", 222; "Tau", 932; "Theta", 920; "Uacute", 218; "Ucirc", 219;
            "Ugrave", 217; "Upsilon", 933; "Uuml", 220; "Xi", 926; "Yacute", 221; "Yuml", 376; "Zeta", 918; "aacute", 225;
            "acirc", 226; "acute", 180; "aelig", 230; "agrave", 224; "alefsym", 8501; "alpha", 945; "amp", 38;
            "and", 8743; "ang", 8736; "apos", 39; "aring", 229; "asymp", 8776; "atilde", 227; "auml", 228; "bdquo", 8222;
            "beta", 946; "brvbar", 166; "bull", 8226; "cap", 8745; "ccedil", 231; "cedil", 184; "cent", 162; "chi", 967;
            "circ", 710; "clubs", 9827; "cong", 8773; "copy", 169; "crarr", 8629; "cup", 8746; "curren", 164;
            "dArr", 8659; "dagger", 8224; "darr", 8595; "deg", 176; "delta", 948; "diams", 9830; "divide", 247;
            "eacute", 233; "ecirc", 234; "egrave", 232; "empty", 8709; "emsp", 8195; "ensp", 8194; "epsilon", 949;
            "equiv", 8801; "eta", 951; "eth", 240; "euml", 235; "euro", 8364; "exist", 8707; "fnof", 402; "forall", 8704;
            "frac12", 189; "frac14", 188; "frac34", 190; "frasl", 8260; "gamma", 947; "ge", 8805; "gt", 62; "hArr", 8660;
            "harr", 8596; "hearts", 9829; "hellip", 8230; "iacute", 237; "icirc", 238; "iexcl", 161; "igrave", 236;
            "image", 8465; "infin", 8734; "int", 8747; "iota", 953; "iquest", 191; "isin", 8712; "iuml", 239;
            "kappa", 954; "lArr", 8656; "lambda", 955; "lang", 9001; "laquo", 171; "larr", 8592; "lceil", 8968;
            "ldquo", 8220; "le", 8804; "lfloor", 8970; "lowast", 8727; "loz", 9674; "lrm", 8206; "lsaquo", 8249;
            "lsquo", 8216; "lt", 60; "macr", 175; "mdash", 8212; "micro", 181; "middot", 183; "minus", 8722; "mu", 956;
            "nabla", 8711; "nbsp", 160; "ndash", 8211; "ne", 8800; "ni", 8715; "not", 172; "notin", 8713; "nsub", 8836;
            "ntilde", 241; "nu", 957; "oacute", 243; "ocirc", 244; "oelig", 339; "ograve", 242; "oline", 8254;
            "omega", 969; "omicron", 959; "oplus", 8853; "or", 8744; "ordf", 170; "ordm", 186; "oslash", 248;
            "otilde", 245; "otimes", 8855; "ouml", 246; "para", 182; "part", 8706; "permil", 8240; "perp", 8869;
            "phi", 966; "pi", 960; "piv", 982; "plusmn", 177; "pound", 163; "prime", 8242; "prod", 8719; "prop", 8733;
            "psi", 968; "quot", 34; "rArr", 8658; "radic", 8730; "rang", 9002; "raquo", 187; "rarr", 8594; "rceil", 8969;
            "rdquo", 8221; "real", 8476; "reg", 174; "rfloor", 8971; "rho", 961; "rlm", 8207; "rsaquo", 8250;
            "rsquo", 8217; "sbquo", 8218; "scaron", 353; "sdot", 8901; "sect", 167; "shy", 173; "sigma", 963;
            "sigmaf", 962; "sim", 8764; "spades", 9824; "sub", 8834; "sube", 8838; "sum", 8721; "sup", 8835; "sup1", 185;
            "sup2", 178; "sup3", 179; "supe", 8839; "szlig", 223; "tau", 964; "there4", 8756; "theta", 952;
            "thetasym", 977; "thinsp", 8201; "thorn", 254; "tilde", 732; "times", 215; "trade", 8482; "uArr", 8657;
            "uacute", 250; "uarr", 8593; "ucirc", 251; "ugrave", 249; "uml", 168; "upsih", 978; "upsilon", 965;
            "uuml", 252; "weierp", 8472; "xi", 958; "yacute", 253; "yen", 165; "yuml", 255; "zeta", 950; "zwj", 8205;
            "zwnj", 8204;
        |]
        let keyOf (name: string) = name |> Seq.fold (fun key c -> (key <<< 8) ||| int64 c) 0L
        let sorted = entities |> Array.map (fun (name, code) -> keyOf name, int64 code) |> Array.sortBy fst
        let key = Var("key", typeof<int64>)
        // A binary decision tree over the sorted keys: the code unit, or 0 for no entity.
        let rec tree lo hi =
            if hi - lo = 1 then
                let k, code = sorted.[lo]
                Expr.IfThenElse(<@@ (%%(Expr.Var key): int64) = k @@>, Expr.Value code, Expr.Value 0L)
            else
                let mid = (lo + hi) / 2
                let k = fst sorted.[mid]
                Expr.IfThenElse(<@@ (%%(Expr.Var key): int64) < k @@>, tree lo mid, tree mid hi)
        Expr.Cast<int64 -> int64>(Expr.Lambda(key, tree 0 sorted.Length))

    define "fsharp_html_decode" <@ fun (text: Val) ->
        let lookup = %htmlEntityLookup
        let decode (src: Val) (dst: int64) (write: int64) =
            let s = Str.open_ src
            let len = Str.length s
            let mutable i = 0L
            let mutable out = 0L
            while i < len do
                let ch = Str.get s i
                let mutable consumed = 0L
                if ch = 38L then
                    let mutable j = i + 1L
                    while j < len && Str.get s j <> 59L && Str.get s j <> 38L do
                        j <- j + 1L
                    if j < len && Str.get s j = 59L then
                        if j - i > 1L && Str.get s (i + 1L) = 35L then
                            let mutable value = 0L
                            let mutable ok = 1L
                            let mutable digits = 0L
                            let second = Str.get s (i + 2L)
                            let mutable p = i + 2L
                            if second = 120L || second = 88L then
                                p <- i + 3L
                                let mutable go = 1L
                                while go = 1L && p < j do
                                    let c = Str.get s p
                                    let d =
                                        if c >= 48L && c <= 57L then c - 48L
                                        elif c >= 97L && c <= 102L then c - 87L
                                        elif c >= 65L && c <= 70L then c - 55L
                                        else -1L
                                    if d < 0L then go <- 0L
                                    else
                                        value <- value * 16L + d
                                        if value > 0xFFFFFFFFL then
                                            ok <- 0L
                                            value <- 0x100000000L
                                        digits <- digits + 1L
                                        p <- p + 1L
                            else
                                while p < j && (Str.get s p = 32L || (Str.get s p >= 9L && Str.get s p <= 13L)) do
                                    p <- p + 1L
                                let mutable negative = 0L
                                if p < j && Str.get s p = 43L then p <- p + 1L
                                elif p < j && Str.get s p = 45L then
                                    negative <- 1L
                                    p <- p + 1L
                                while p < j && Str.get s p >= 48L && Str.get s p <= 57L do
                                    value <- value * 10L + (Str.get s p - 48L)
                                    if value > 0xFFFFFFFFL then
                                        ok <- 0L
                                        value <- 0x100000000L
                                    digits <- digits + 1L
                                    p <- p + 1L
                                if negative = 1L && value <> 0L then ok <- 0L
                                if digits > 0L then
                                    while p < j && (Str.get s p = 32L || (Str.get s p >= 9L && Str.get s p <= 13L)) do
                                        p <- p + 1L
                            if digits = 0L then ok <- 0L
                            while p < j do
                                if Str.get s p <> 0L then ok <- 0L
                                p <- p + 1L
                            if ok = 1L && (value < 0xD800L || (value > 0xDFFFL && value <= 0x10FFFFL)) then
                                if value <= 0xFFFFL then
                                    if write = 1L then Str.set dst out value
                                    out <- out + 1L
                                else
                                    let v = value - 0x10000L
                                    if write = 1L then
                                        Str.set dst out (0xD800L + (v >>> 10))
                                        Str.set dst (out + 1L) (0xDC00L + (v &&& 0x3FFL))
                                    out <- out + 2L
                                i <- j + 1L
                                consumed <- 1L
                        else
                            let mutable key = 0L
                            let mutable ok = if j - i - 1L <= 8L then 1L else 0L
                            let mutable k = i + 1L
                            while k < j do
                                let c = Str.get s k
                                if c > 0xFFL then ok <- 0L
                                key <- (key <<< 8) ||| c
                                k <- k + 1L
                            let found = if ok = 1L then lookup key else 0L
                            if found <> 0L then
                                if write = 1L then Str.set dst out found
                                out <- out + 1L
                            else
                                let mutable m = i
                                while m <= j do
                                    if write = 1L then Str.set dst out (Str.get s m)
                                    out <- out + 1L
                                    m <- m + 1L
                            i <- j + 1L
                            consumed <- 1L
                if consumed = 0L then
                    if write = 1L then Str.set dst out ch
                    out <- out + 1L
                    i <- i + 1L
            out
        let decodedLength = decode text 0L 0L
        if decodedLength = Str.length (Str.open_ text) then
            text
        else
            let result = Str.create decodedLength
            decode text result 1L |> ignore
            Str.finish result
    @>

    // .NET's text for a double (F#'s `string x`, x.ToString(), x.ToString(InvariantCulture)),
    // made from the JavaScript text of the same number (`text`): the digits are the same
    // shortest round-trip ones, but .NET writes -0 as "-0" and uses the exponent form
    // "d.dddE+XX" (sign always, at least two exponent digits) when the decimal exponent is
    // below -4 or above 16 (0.0001 and 1e16 are fixed, 1E-05 and 1E+17 are not), where
    // JavaScript writes "1e-7" below -6 and from 21. In between
    // both write the same fixed-point text, which is returned as it is. Str.create can collect,
    // so `text` is reopened after it; `value` is read before it.
    define "fsharp_float_text_dotnet" <@ fun (text: Val) (value: Val) ->
        let s0 = Str.open_ text
        let len = Str.length s0
        let neg = if len > 0L && Str.get s0 0L = 45L then 1L else 0L
        let first = if len > neg then Str.get s0 neg else 0L
        if first < 48L || first > 57L then
            text
        else
            // Mantissa digits (the '.' skipped), the digits before the '.', the exponent after 'e'.
            let mutable intDigits = 0L
            let mutable seenDot = 0L
            let mutable expStart = len
            let mutable i = neg
            while i < len do
                let c = Str.get s0 i
                if c = 46L then
                    seenDot <- 1L
                    i <- i + 1L
                elif c = 101L then
                    expStart <- i
                    i <- len
                else
                    if seenDot = 0L then intDigits <- intDigits + 1L
                    i <- i + 1L
            let mutable expPart = 0L
            if expStart < len then
                let mutable j = expStart + 1L
                let mutable expNeg = 0L
                if Str.get s0 j = 45L then
                    expNeg <- 1L
                    j <- j + 1L
                elif Str.get s0 j = 43L then
                    j <- j + 1L
                while j < len do
                    expPart <- expPart * 10L + (Str.get s0 j - 48L)
                    j <- j + 1L
                if expNeg = 1L then expPart <- -expPart
            // Leading zeros of the mantissa, and how many significant digits there are (trailing
            // zeros dropped).
            let mutable leading = 0L
            let mutable sigDigits = 0L
            let mutable lastNonZero = -1L
            let mutable count = 0L
            let mutable k = neg
            while k < expStart do
                let c = Str.get s0 k
                if c <> 46L then
                    if c = 48L && lastNonZero < 0L then leading <- leading + 1L
                    else
                        if c <> 48L then lastNonZero <- count
                    count <- count + 1L
                k <- k + 1L
            if lastNonZero < 0L then
                // Zero: .NET keeps the sign.
                if neg = 0L && (int32 value &&& 7) = 0 && value <> (Val 0) && ((Num.bits (toAbsolute value) >>> 63) &&& 1L) = 1L then
                    Str.literal "-0"
                else
                    text
            else
                sigDigits <- lastNonZero - leading + 1L
                let e = intDigits - 1L - leading + expPart
                if e >= -4L && e < 17L then
                    text
                else
                    let absE = if e < 0L then -e else e
                    let mutable expDigits = 0L
                    let mutable t = absE
                    while t > 0L do
                        expDigits <- expDigits + 1L
                        t <- t / 10L
                    if expDigits < 2L then expDigits <- 2L
                    let outLen = neg + 1L + (if sigDigits > 1L then sigDigits else 0L) + 2L + expDigits
                    let out = Str.create outLen
                    let s = Str.open_ text
                    let mutable o = 0L
                    if neg = 1L then
                        Str.set out 0L 45L
                        o <- 1L
                    // The significant digits, a '.' after the first.
                    let mutable written = 0L
                    let mutable idx = 0L
                    let mutable q = neg
                    while q < expStart && written < sigDigits do
                        let c = Str.get s q
                        if c <> 46L then
                            if idx >= leading then
                                Str.set out o c
                                o <- o + 1L
                                written <- written + 1L
                                if written = 1L && sigDigits > 1L then
                                    Str.set out o 46L
                                    o <- o + 1L
                            idx <- idx + 1L
                        q <- q + 1L
                    Str.set out o 69L
                    Str.set out (o + 1L) (if e < 0L then 45L else 43L)
                    let mutable p = o + 1L + expDigits
                    let mutable n = absE
                    while p > o + 1L do
                        Str.set out p (n % 10L + 48L)
                        n <- n / 10L
                        p <- p - 1L
                    Str.finish out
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
        let tag = int32 value &&& 7
        if int32 tag = 1 then
            int64 (decodeSmi value)
        elif int32 tag = 0 && int32 value <> 0 then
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
        let tag = int32 value &&& 7
        if int32 tag = 1 then
            1L
        elif int32 tag = 0 && int32 value <> 0 then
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
        let tag = int32 value &&& 7
        if int32 tag = 1 then
            int64 (decodeSmi value)
        elif int32 tag = 0 && int32 value <> 0 && radix >= 2L && radix <= 36L then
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
        let tag = int32 value &&& 7
        if int32 tag = 1 then
            1L
        elif int32 tag = 0 && int32 value <> 0 && radix >= 2L && radix <= 36L then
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
        let tag = int32 value &&& 7
        if int32 tag = 1 then
            1L
        elif int32 tag = 0 && int32 value <> 0 then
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
        let tag = int32 value &&& 7
        if int32 tag = 1 then
            1L
        elif int32 tag = 0 && int32 value <> 0 && radix >= 2L && radix <= 36L then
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
        let tag = int32 x &&& 7
        if int32 tag = 1 then
            FloatI.fromInt (int64 (decodeSmi x))
        elif int32 tag = 0 && int32 x <> 0 then
            let absX = toAbsolute x
            let heapTag = load8i absX
            if heapTag = 0L then Num.bits absX
            else 0x7FF8000000000000L
        else
            0x7FF8000000000000L
    @>

    define "fsharp_float_from_value_raw" <@ fun (value: Val) ->
        let nan = 0x7FF8000000000000L
        let tag = int32 value &&& 7
        if int32 tag = 1 then
            FloatI.fromInt (int64 (decodeSmi value))
        elif int32 tag = 0 && int32 value <> 0 then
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
                    if ws = 32L || (ws >= 9L && ws <= 13L) then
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
                            if tc = 32L || (tc >= 9L && tc <= 13L) then ti <- ti + 1L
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
                            if tc = 32L || (tc >= 9L && tc <= 13L) then ti <- ti + 1L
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
                            let actualEnd = i - len - 2L
                            let mutable ti = actualEnd
                            while ti < len do
                                let tc = Str.get s ti
                                if tc = 32L || (tc >= 9L && tc <= 13L) then ti <- ti + 1L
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
        let tag = int32 value &&& 7
        if int32 tag = 1 then
            1L
        elif int32 tag = 0 && int32 value <> 0 then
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
                    if ws = 32L || (ws >= 9L && ws <= 13L) then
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
                            if tc = 32L || (tc >= 9L && tc <= 13L) then ti <- ti + 1L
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
                            if tc = 32L || (tc >= 9L && tc <= 13L) then ti <- ti + 1L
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
                            let actualEnd = i - len - 2L
                            let mutable ti = actualEnd
                            while ti < len do
                                let tc = Str.get s ti
                                if tc = 32L || (tc >= 9L && tc <= 13L) then ti <- ti + 1L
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
        let tagA = int32 a &&& 7
        let tagB = int32 b &&& 7
        if int32 tagA = 1 then
            fa <- FloatI.fromInt (int64 (decodeSmi a))
        elif int32 tagA = 0 && int32 a <> 0 then
            let absA = toAbsolute a
            if load8i absA = 0L then fa <- Num.bits absA
        elif int32 a = 5 then
            fa <- FloatI.fromInt 1L
        elif int32 a = 0 || int32 a = 4 || int32 a = 2 then
            fa <- FloatI.fromInt 0L
        if int32 tagB = 1 then
            fb <- FloatI.fromInt (int64 (decodeSmi b))
        elif int32 tagB = 0 && int32 b <> 0 then
            let absB = toAbsolute b
            if load8i absB = 0L then fb <- Num.bits absB
        elif int32 b = 5 then
            fb <- FloatI.fromInt 1L
        elif int32 b = 0 || int32 b = 4 || int32 b = 2 then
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
        let tagA = int32 a &&& 7
        let tagB = int32 b &&& 7
        if int32 tagA = 1 then
            fa <- FloatI.fromInt (int64 (decodeSmi a))
        elif int32 tagA = 0 && int32 a <> 0 then
            let absA = toAbsolute a
            if load8i absA = 0L then fa <- Num.bits absA
        elif int32 a = 5 then
            fa <- FloatI.fromInt 1L
        elif int32 a = 0 || int32 a = 4 || int32 a = 2 then
            fa <- FloatI.fromInt 0L
        if int32 tagB = 1 then
            fb <- FloatI.fromInt (int64 (decodeSmi b))
        elif int32 tagB = 0 && int32 b <> 0 then
            let absB = toAbsolute b
            if load8i absB = 0L then fb <- Num.bits absB
        elif int32 b = 5 then
            fb <- FloatI.fromInt 1L
        elif int32 b = 0 || int32 b = 4 || int32 b = 2 then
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

    // The Unicode lookups read pinned tables and allocate nothing, so they are no-safepoint
    // builtins: a call needs no root frame, and text code makes one per character.
    let ucdDirectoryHint (tag: int64) =
        let dir = Rbt.Unicode.UcdJit.baseAddr
        let count = int (System.Runtime.InteropServices.Marshal.ReadByte(dir, 7))
        let rec go i =
            if i >= count then 0L
            elif int64 (System.Runtime.InteropServices.Marshal.ReadInt32(dir, 8 + i * 12)) = tag then int64 i
            else go (i + 1)
        go 0
    let hint1162758476 = ucdDirectoryHint 1162758476L
    let hint1163022147 = ucdDirectoryHint 1163022147L
    let hint1195461702 = ucdDirectoryHint 1195461702L
    let hint1262834242 = ucdDirectoryHint 1262834242L
    let hint1280595011 = ucdDirectoryHint 1280595011L
    let hint1346455635 = ucdDirectoryHint 1346455635L
    let hint1347243843 = ucdDirectoryHint 1347243843L
    let hint1347571778 = ucdDirectoryHint 1347571778L
    let hint1380996419 = ucdDirectoryHint 1380996419L
    let hint1381124429 = ucdDirectoryHint 1381124429L
    let hint1381452867 = ucdDirectoryHint 1381452867L
    let hint1414222402 = ucdDirectoryHint 1414222402L
    let hint1414546259 = ucdDirectoryHint 1414546259L

    defineBuiltinsNoGc <@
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
            if int32 target <> 0 then
                let targetBase = toAbsolute target
                let targetLength = (int64 (load32i (targetBase + blockLengthOff))) &&& 0xFFFFFFFFL
                let mutable i = 0L
                while i < count && sourceOff + i < dataLength && targetOff + i < targetLength do
                    store8i (targetBase + blockDataOff + targetOff + i) (load8i (ucdBase + sourceOff + i)) |> ignore
                    i <- i + 1L
                i
            else
                0L

        // A property's table is found from its tag. `hint` is the tag's position in the directory
        // of the ucd.dat this runtime was built with, checked against the directory, so a lookup
        // does not scan it (it used to, on every call); a different file only makes it slower.
        let fsharp_ucd_find_table (tagValue: int64) (hint: int64) =
            let ucdBase = load64i (contextBase() + ContextOffsets.UcdBaseAddr)
            if int64 (load32i (ucdBase + 8L + hint * 12L)) = tagValue then
                int64 (load32i (ucdBase + 12L + hint * 12L))
            else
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

        let fsharp_ucd_lookup2_table (tableOff: int64) (codePoint: int64) =
            let ucdBase = load64i (contextBase() + ContextOffsets.UcdBaseAddr)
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

        let fsharp_ucd_lookup4_table (tableOff: int64) (codePoint: int64) =
            let ucdBase = load64i (contextBase() + ContextOffsets.UcdBaseAddr)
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

        let fsharp_ucd_binary_search (tableOff: int64) (codePoint: int64) =
            let ucdBase = load64i (contextBase() + ContextOffsets.UcdBaseAddr)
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

        let fsharp_ucd_lookup_composition (tableOff: int64) (starter: int64) (combining: int64) =
            let ucdBase = load64i (contextBase() + ContextOffsets.UcdBaseAddr)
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

        let fsharp_ucd_lookup2_has_bit (tableOff: int64) (mask: int64) (codePoint: int64) =
            if (fsharp_ucd_lookup2_table tableOff codePoint &&& mask) <> 0L then 1L else 0L

        let fsharp_ucd_general_category (codePoint: int64) =
            fsharp_ucd_lookup4_table (fsharp_ucd_find_table 1163022147L hint1163022147) codePoint &&& 0x1FL

        let fsharp_ucd_bidi_class (codePoint: int64) =
            (fsharp_ucd_lookup4_table (fsharp_ucd_find_table 1163022147L hint1163022147) codePoint >>> 5) &&& 0x1FL

        let fsharp_ucd_canonical_combining_class (codePoint: int64) =
            (fsharp_ucd_lookup4_table (fsharp_ucd_find_table 1163022147L hint1163022147) codePoint >>> 10) &&& 0xFFL

        let fsharp_ucd_bidi_paired_bracket_type (codePoint: int64) =
            (fsharp_ucd_lookup4_table (fsharp_ucd_find_table 1163022147L hint1163022147) codePoint >>> 18) &&& 0x3L

        let fsharp_ucd_script (codePoint: int64) =
            fsharp_ucd_lookup2_table (fsharp_ucd_find_table 1414546259L hint1414546259) codePoint

        let fsharp_ucd_joining_type (codePoint: int64) =
            fsharp_ucd_lookup4_table (fsharp_ucd_find_table 1346455635L hint1346455635) codePoint &&& 0x7L

        let fsharp_ucd_joining_group (codePoint: int64) =
            (fsharp_ucd_lookup4_table (fsharp_ucd_find_table 1346455635L hint1346455635) codePoint >>> 3) &&& 0x3FL

        let fsharp_ucd_indic_syllabic_category (codePoint: int64) =
            (fsharp_ucd_lookup4_table (fsharp_ucd_find_table 1346455635L hint1346455635) codePoint >>> 9) &&& 0x3FL

        let fsharp_ucd_indic_positional_category (codePoint: int64) =
            (fsharp_ucd_lookup4_table (fsharp_ucd_find_table 1346455635L hint1346455635) codePoint >>> 15) &&& 0xFL

        let fsharp_ucd_grapheme_cluster_break (codePoint: int64) =
            fsharp_ucd_lookup2_table (fsharp_ucd_find_table 1262834242L hint1262834242) codePoint &&& 0xFL

        let fsharp_ucd_word_break (codePoint: int64) =
            (fsharp_ucd_lookup2_table (fsharp_ucd_find_table 1262834242L hint1262834242) codePoint >>> 4) &&& 0x1FL

        let fsharp_ucd_sentence_break (codePoint: int64) =
            (fsharp_ucd_lookup2_table (fsharp_ucd_find_table 1262834242L hint1262834242) codePoint >>> 9) &&& 0xFL

        let fsharp_ucd_line_break (codePoint: int64) =
            fsharp_ucd_lookup2_table (fsharp_ucd_find_table 1162758476L hint1162758476) codePoint &&& 0x3FL

        let fsharp_ucd_east_asian_width (codePoint: int64) =
            (fsharp_ucd_lookup2_table (fsharp_ucd_find_table 1162758476L hint1162758476) codePoint >>> 6) &&& 0x7L

        let fsharp_ucd_vertical_orientation (codePoint: int64) =
            (fsharp_ucd_lookup2_table (fsharp_ucd_find_table 1162758476L hint1162758476) codePoint >>> 9) &&& 0x3L

        let fsharp_ucd_is_emoji (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit (fsharp_ucd_find_table 1195461702L hint1195461702) 0x1L codePoint

        let fsharp_ucd_is_emoji_presentation (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit (fsharp_ucd_find_table 1195461702L hint1195461702) 0x2L codePoint

        let fsharp_ucd_is_emoji_modifier (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit (fsharp_ucd_find_table 1195461702L hint1195461702) 0x4L codePoint

        let fsharp_ucd_is_emoji_modifier_base (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit (fsharp_ucd_find_table 1195461702L hint1195461702) 0x8L codePoint

        let fsharp_ucd_is_emoji_component (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit (fsharp_ucd_find_table 1195461702L hint1195461702) 0x10L codePoint

        let fsharp_ucd_is_extended_pictographic (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit (fsharp_ucd_find_table 1195461702L hint1195461702) 0x20L codePoint

        let fsharp_ucd_nfc_quick_check (codePoint: int64) =
            (fsharp_ucd_lookup2_table (fsharp_ucd_find_table 1195461702L hint1195461702) codePoint >>> 6) &&& 0x3L

        let fsharp_ucd_nfd_quick_check (codePoint: int64) =
            (fsharp_ucd_lookup2_table (fsharp_ucd_find_table 1195461702L hint1195461702) codePoint >>> 8) &&& 0x3L

        let fsharp_ucd_nfkc_quick_check (codePoint: int64) =
            (fsharp_ucd_lookup2_table (fsharp_ucd_find_table 1195461702L hint1195461702) codePoint >>> 10) &&& 0x3L

        let fsharp_ucd_nfkd_quick_check (codePoint: int64) =
            (fsharp_ucd_lookup2_table (fsharp_ucd_find_table 1195461702L hint1195461702) codePoint >>> 12) &&& 0x3L

        let fsharp_ucd_is_alphabetic (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit (fsharp_ucd_find_table 1347571778L hint1347571778) 0x0001L codePoint

        let fsharp_ucd_is_white_space (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit (fsharp_ucd_find_table 1347571778L hint1347571778) 0x0002L codePoint

        let fsharp_ucd_is_default_ignorable (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit (fsharp_ucd_find_table 1347571778L hint1347571778) 0x0004L codePoint

        let fsharp_ucd_is_grapheme_base (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit (fsharp_ucd_find_table 1347571778L hint1347571778) 0x0008L codePoint

        let fsharp_ucd_is_grapheme_extend (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit (fsharp_ucd_find_table 1347571778L hint1347571778) 0x0010L codePoint

        let fsharp_ucd_is_bidi_control (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit (fsharp_ucd_find_table 1347571778L hint1347571778) 0x0020L codePoint

        let fsharp_ucd_is_join_control (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit (fsharp_ucd_find_table 1347571778L hint1347571778) 0x0040L codePoint

        let fsharp_ucd_is_id_start (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit (fsharp_ucd_find_table 1347571778L hint1347571778) 0x0080L codePoint

        let fsharp_ucd_is_id_continue (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit (fsharp_ucd_find_table 1347571778L hint1347571778) 0x0100L codePoint

        let fsharp_ucd_is_xid_start (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit (fsharp_ucd_find_table 1347571778L hint1347571778) 0x0200L codePoint

        let fsharp_ucd_is_xid_continue (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit (fsharp_ucd_find_table 1347571778L hint1347571778) 0x0400L codePoint

        let fsharp_ucd_is_math (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit (fsharp_ucd_find_table 1347571778L hint1347571778) 0x0800L codePoint

        let fsharp_ucd_is_uppercase (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit (fsharp_ucd_find_table 1347571778L hint1347571778) 0x1000L codePoint

        let fsharp_ucd_is_lowercase (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit (fsharp_ucd_find_table 1347571778L hint1347571778) 0x2000L codePoint

        let fsharp_ucd_is_noncharacter (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit (fsharp_ucd_find_table 1347571778L hint1347571778) 0x4000L codePoint

        let fsharp_ucd_is_variation_selector (codePoint: int64) =
            fsharp_ucd_lookup2_has_bit (fsharp_ucd_find_table 1347571778L hint1347571778) 0x8000L codePoint

        let fsharp_ucd_bidi_paired_bracket (codePoint: int64) =
            fsharp_ucd_binary_search (fsharp_ucd_find_table 1414222402L hint1414222402) codePoint

        let fsharp_ucd_bidi_mirroring_glyph (codePoint: int64) =
            fsharp_ucd_binary_search (fsharp_ucd_find_table 1381124429L hint1381124429) codePoint

        let fsharp_ucd_canonical_compose (starter: int64) (combining: int64) =
            fsharp_ucd_lookup_composition (fsharp_ucd_find_table 1347243843L hint1347243843) starter combining

        let fsharp_ucd_simple_uppercase (codePoint: int64) =
            fsharp_ucd_binary_search (fsharp_ucd_find_table 1380996419L hint1380996419) codePoint

        let fsharp_ucd_simple_lowercase (codePoint: int64) =
            fsharp_ucd_binary_search (fsharp_ucd_find_table 1381452867L hint1381452867) codePoint

        let fsharp_ucd_simple_titlecase (codePoint: int64) =
            fsharp_ucd_binary_search (fsharp_ucd_find_table 1280595011L hint1280595011) codePoint

        // Char.ToUpperInvariant / ToLowerInvariant / IsWhiteSpace for one char, as the string
        // functions of the .NET text group below compute them (see there for the exceptions).
        // Here so that a call per character needs no root frame.
        let fsharp_char_to_upper_dotnet (codePoint: int64) =
            if codePoint < 0x80L then
                if codePoint >= 97L && codePoint <= 122L then codePoint - 32L else codePoint
            elif codePoint = 0x130L || codePoint = 0x131L then codePoint
            elif codePoint = 0xA7CFL || codePoint = 0xA7D3L || codePoint = 0xA7D5L then codePoint - 1L
            elif codePoint >= 0x16EBBL && codePoint <= 0x16ED3L then codePoint - 0x1BL
            else fsharp_ucd_simple_uppercase codePoint

        let fsharp_char_to_lower_dotnet (codePoint: int64) =
            if codePoint < 0x80L then
                if codePoint >= 65L && codePoint <= 90L then codePoint + 32L else codePoint
            elif codePoint = 0x130L || codePoint = 0x131L then codePoint
            elif codePoint = 0xA7CEL || codePoint = 0xA7D2L || codePoint = 0xA7D4L then codePoint + 1L
            elif codePoint >= 0x16EA0L && codePoint <= 0x16EB8L then codePoint + 0x1BL
            else fsharp_ucd_simple_lowercase codePoint

        fsharp_char_to_lower_dotnet
    @>

    // These allocate the result array.
    defineBuiltins <@
        let fsharp_ucd_find_table_scan (tagValue: int64) =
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

        // An int[] of code points: a bytes block of 4-byte elements, like any F# array of raw
        // 32-bit scalars. (ucdBase is the pinned table outside the JS heap: it does not move.)
        let fsharp_ucd_empty_int_array (_dummy: int64) =
            heap_bytes_alloc 0L 4L

        let fsharp_ucd_alloc_decomposition_array (ucdBase: int64) (poolOff: int64) (pOff: int64) (pLen: int64) =
            let result = heap_bytes_alloc pLen 4L
            let a = toAbsolute result
            let mutable i = 0L
            while i < pLen do
                store32i (a + blockDataOff + i * 4L) (int32 (load32i (ucdBase + poolOff + (pOff + i) * 4L))) |> ignore
                i <- i + 1L
            result

        let fsharp_ucd_lookup_decomposition (tagValue: int64) (codePoint: int64) =
            let ucdBase = load64i (contextBase() + ContextOffsets.UcdBaseAddr)
            let tableOff = fsharp_ucd_find_table_scan tagValue
            let count = int64 (load32i (ucdBase + tableOff))
            let entriesOff = tableOff + 4L
            let poolOff = entriesOff + count * 8L
            let mutable lo = 0L
            let mutable hi = count - 1L
            let mutable result = Val 0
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
            if int32 result = 0 then fsharp_ucd_empty_int_array 0L else result

        let fsharp_ucd_canonical_decomposition (codePoint: int64) =
            fsharp_ucd_lookup_decomposition 1347240772L codePoint

        let fsharp_ucd_compatibility_decomposition (codePoint: int64) =
            fsharp_ucd_lookup_decomposition 1296254019L codePoint

        fsharp_ucd_compatibility_decomposition
    @>

    // .NET's character and string functions over all of Unicode (Char.IsUpper / IsWhiteSpace /
    // ToUpperInvariant ..., String.ToUpper / ToLower / Trim), from the UCD tables. Checked
    // against .NET over every code point: the general category agrees everywhere in the BMP, and
    // so the Char predicates follow from it. The case mappings differ in two ways, handled here:
    // .NET's invariant casing leaves U+0130 and U+0131 alone, and the UCD file this runtime reads
    // has no case mapping for letters .NET 10 maps (Unicode 16: U+A7CE/A7CF, A7D2/A7D3,
    // A7D4/A7D5; Unicode 17: U+16EA0..16EB8 / U+16EBB..16ED3). The `unicode` sweep rows compare
    // every BMP code point (and the astral letters) with .NET again.
    //
    // The char functions allocate nothing; they are in this allocating group with the string
    // functions so that those can call them (a group's functions call each other directly).
    defineBuiltins <@
        let fsharp_dotnet_ucd_table (tagValue: int64) (hint: int64) =
            let ucdBase = load64i (contextBase() + ContextOffsets.UcdBaseAddr)
            if int64 (load32i (ucdBase + 8L + hint * 12L)) = tagValue then
                int64 (load32i (ucdBase + 12L + hint * 12L))
            else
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

        // The UCD general category (Lu = 0, Ll = 1, ... Zs = 22, Zl = 23, Zp = 24, Cc = 25 ...).
        let fsharp_dotnet_category (codePoint: int64) =
            let ucdBase = load64i (contextBase() + ContextOffsets.UcdBaseAddr)
            let tableOff = fsharp_dotnet_ucd_table 1163022147L hint1163022147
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
            signExtend32 (int64 (load32i (ucdBase + stage2Off + idx * 4L))) &&& 0x1FL

        let fsharp_dotnet_ucd_mapping (tableOff: int64) (codePoint: int64) =
            let ucdBase = load64i (contextBase() + ContextOffsets.UcdBaseAddr)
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

        // Char.ToUpperInvariant of a code point (a BMP char, or the scalar of a surrogate pair).
        let fsharp_dotnet_to_upper (codePoint: int64) =
            if codePoint < 0x80L then
                if codePoint >= 97L && codePoint <= 122L then codePoint - 32L else codePoint
            elif codePoint = 0x130L || codePoint = 0x131L then codePoint
            elif codePoint = 0xA7CFL || codePoint = 0xA7D3L || codePoint = 0xA7D5L then codePoint - 1L
            elif codePoint >= 0x16EBBL && codePoint <= 0x16ED3L then codePoint - 0x1BL
            else fsharp_dotnet_ucd_mapping (fsharp_dotnet_ucd_table 1380996419L hint1380996419) codePoint

        // Char.ToLowerInvariant of a code point.
        let fsharp_dotnet_to_lower (codePoint: int64) =
            if codePoint < 0x80L then
                if codePoint >= 65L && codePoint <= 90L then codePoint + 32L else codePoint
            elif codePoint = 0x130L || codePoint = 0x131L then codePoint
            elif codePoint = 0xA7CEL || codePoint = 0xA7D2L || codePoint = 0xA7D4L then codePoint + 1L
            elif codePoint >= 0x16EA0L && codePoint <= 0x16EB8L then codePoint + 0x1BL
            else fsharp_dotnet_ucd_mapping (fsharp_dotnet_ucd_table 1381452867L hint1381452867) codePoint

        // Char.IsWhiteSpace: the separators (Zs, Zl, Zp), U+0009..U+000D and U+0085.
        let fsharp_dotnet_is_white_space (codePoint: int64) =
            if codePoint < 0x80L then
                if codePoint = 32L || (codePoint >= 9L && codePoint <= 13L) then 1L else 0L
            elif codePoint = 0x85L then 1L
            else
                let category = fsharp_dotnet_category codePoint
                if category >= 22L && category <= 24L then 1L else 0L

        // The mapping of one code point for fsharp_dotnet_string_case: 0 lower, 1 upper, 2 the
        // fold of .NET's ordinal ignore-case comparison, which is the upper mapping except where
        // .NET's ordinal casing table has none: U+017F (long s; String.Equals("\u017F", "S",
        // OrdinalIgnoreCase) is false) and the Unicode 17 letters U+16EBB..16ED3.
        let fsharp_dotnet_case_of (mode: int64) (codePoint: int64) =
            if mode = 0L then fsharp_dotnet_to_lower codePoint
            elif mode = 2L && (codePoint = 0x17FL || (codePoint >= 0x16EBBL && codePoint <= 0x16ED3L)) then codePoint
            else fsharp_dotnet_to_upper codePoint

        // String.ToLowerInvariant (mode 0) / ToUpperInvariant (1) / the ordinal ignore-case fold
        // (2): every code unit mapped, a surrogate pair as its scalar; the length does not change
        // (no simple mapping leaves its plane). A string with nothing to change is returned as it
        // is - no allocation, as in .NET - which is the common case for tag and attribute names.
        // The HTML tokenizer lowers its whole input per raw-text element, so where four code
        // units in a row are ASCII they are handled in one step: for 16-bit lanes below 0x80, bit
        // 7 of (x + 63) says x >= 'A' and bit 7 of (x + 37) says x > 'Z' (31 and 5 for 'a'..'z');
        // the case bit is bit 5. Everything else goes through fsharp_dotnet_case_of. Str.create
        // can collect, so the source is reopened after it.
        let fsharp_dotnet_string_case (str: Val) (mode: int64) =
            let s0 = Str.open_ str
            let len = Str.length s0
            // Is there anything to change? Runs of four ASCII units in a tight loop (the constants
            // are literals, so each mode has its own loop), anything else one unit or pair at a time.
            let mutable found = 0L
            let mutable i = 0L
            while found = 0L && i < len do
                let mutable run = 1L
                if mode = 0L then
                    while run = 1L && i + 4L <= len do
                        let w = load64i (s0 + 4L + i * 2L)
                        if (w &&& 0xFF80FF80FF80FF80L) <> 0L then run <- 0L
                        elif ((w + 0x003F003F003F003FL) &&& ~~~(w + 0x0025002500250025L) &&& 0x0080008000800080L) <> 0L then
                            found <- 1L
                            run <- 0L
                        else i <- i + 4L
                else
                    while run = 1L && i + 4L <= len do
                        let w = load64i (s0 + 4L + i * 2L)
                        if (w &&& 0xFF80FF80FF80FF80L) <> 0L then run <- 0L
                        elif ((w + 0x001F001F001F001FL) &&& ~~~(w + 0x0005000500050005L) &&& 0x0080008000800080L) <> 0L then
                            found <- 1L
                            run <- 0L
                        else i <- i + 4L
                if found = 0L && i < len then
                    let ch = Str.get s0 i
                    if ch < 0x80L then
                        if mode = 0L then
                            if ch >= 65L && ch <= 90L then found <- 1L
                        elif ch >= 97L && ch <= 122L then found <- 1L
                        i <- i + 1L
                    elif ch >= 0xD800L && ch <= 0xDBFFL && i + 1L < len && Str.get s0 (i + 1L) >= 0xDC00L && Str.get s0 (i + 1L) <= 0xDFFFL then
                        let scalar = 0x10000L + ((ch - 0xD800L) <<< 10) + (Str.get s0 (i + 1L) - 0xDC00L)
                        if fsharp_dotnet_case_of mode scalar <> scalar then found <- 1L
                        i <- i + 2L
                    else
                        if fsharp_dotnet_case_of mode ch <> ch then found <- 1L
                        i <- i + 1L
            if found = 0L then
                str
            else
                let out = Str.create len
                let s = Str.open_ str
                let mutable j = 0L
                while j < len do
                    let mutable run = 1L
                    if mode = 0L then
                        while run = 1L && j + 4L <= len do
                            let w = load64i (s + 4L + j * 2L)
                            if (w &&& 0xFF80FF80FF80FF80L) <> 0L then run <- 0L
                            else
                                let m = (w + 0x003F003F003F003FL) &&& ~~~(w + 0x0025002500250025L) &&& 0x0080008000800080L
                                store64i (out + 4L + j * 2L) (w ||| (m >>> 2)) |> ignore
                                j <- j + 4L
                    else
                        while run = 1L && j + 4L <= len do
                            let w = load64i (s + 4L + j * 2L)
                            if (w &&& 0xFF80FF80FF80FF80L) <> 0L then run <- 0L
                            else
                                let m = (w + 0x001F001F001F001FL) &&& ~~~(w + 0x0005000500050005L) &&& 0x0080008000800080L
                                store64i (out + 4L + j * 2L) (w &&& ~~~(m >>> 2)) |> ignore
                                j <- j + 4L
                    if j < len then
                        let ch = Str.get s j
                        if ch < 0x80L then
                            if mode = 0L then Str.set out j (if ch >= 65L && ch <= 90L then ch + 32L else ch)
                            else Str.set out j (if ch >= 97L && ch <= 122L then ch - 32L else ch)
                            j <- j + 1L
                        elif ch >= 0xD800L && ch <= 0xDBFFL && j + 1L < len && Str.get s (j + 1L) >= 0xDC00L && Str.get s (j + 1L) <= 0xDFFFL then
                            let scalar = 0x10000L + ((ch - 0xD800L) <<< 10) + (Str.get s (j + 1L) - 0xDC00L)
                            let m = fsharp_dotnet_case_of mode scalar
                            if m >= 0x10000L then
                                Str.set out j (0xD800L + ((m - 0x10000L) >>> 10))
                                Str.set out (j + 1L) (0xDC00L + ((m - 0x10000L) &&& 0x3FFL))
                            else
                                Str.set out j ch
                                Str.set out (j + 1L) (Str.get s (j + 1L))
                            j <- j + 2L
                        else
                            let m = fsharp_dotnet_case_of mode ch
                            Str.set out j (if m <= 0xFFFFL then m else ch)
                            j <- j + 1L
                Str.finish out

        // ASCII fast path of fsharp_string_to_lower: one branch-free scan over the whole string (four code units per step)
        // collects whether any unit is >= U+0080 and whether any needs changing; only a string with a
        // non-ASCII unit goes to fsharp_dotnet_string_case. Then it is returned as it is (nothing to
        // change, no allocation) or rewritten four units per step.
        let fsharp_string_to_lower (str: Val) =
            let s0 = Str.open_ str
            let len = Str.length s0
            let mutable wide = 0L
            let mutable change = 0L
            let mutable i = 0L
            while i + 4L <= len do
                let w = load64i (s0 + 4L + i * 2L)
                wide <- wide ||| (w &&& 0xFF80FF80FF80FF80L)
                change <- change ||| ((w + 0x003F003F003F003FL) &&& ~~~(w + 0x0025002500250025L) &&& 0x0080008000800080L)
                i <- i + 4L
            while i < len do
                let ch = Str.get s0 i
                if ch >= 0x80L then wide <- 1L
                elif ch >= 65L && ch <= 90L then change <- 1L
                i <- i + 1L
            if wide <> 0L then fsharp_dotnet_string_case str 0L
            elif change = 0L then str
            else
                let out = Str.create len
                let s = Str.open_ str
                let mutable j = 0L
                while j + 4L <= len do
                    let w = load64i (s + 4L + j * 2L)
                    let m = (w + 0x003F003F003F003FL) &&& ~~~(w + 0x0025002500250025L) &&& 0x0080008000800080L
                    store64i (out + 4L + j * 2L) (w ||| (m >>> 2)) |> ignore
                    j <- j + 4L
                while j < len do
                    let ch = Str.get s j
                    Str.set out j (if ch >= 65L && ch <= 90L then ch + 32L else ch)
                    j <- j + 1L
                Str.finish out

        // ASCII fast path of fsharp_string_to_upper: one branch-free scan over the whole string (four code units per step)
        // collects whether any unit is >= U+0080 and whether any needs changing; only a string with a
        // non-ASCII unit goes to fsharp_dotnet_string_case. Then it is returned as it is (nothing to
        // change, no allocation) or rewritten four units per step.
        let fsharp_string_to_upper (str: Val) =
            let s0 = Str.open_ str
            let len = Str.length s0
            let mutable wide = 0L
            let mutable change = 0L
            let mutable i = 0L
            while i + 4L <= len do
                let w = load64i (s0 + 4L + i * 2L)
                wide <- wide ||| (w &&& 0xFF80FF80FF80FF80L)
                change <- change ||| ((w + 0x001F001F001F001FL) &&& ~~~(w + 0x0005000500050005L) &&& 0x0080008000800080L)
                i <- i + 4L
            while i < len do
                let ch = Str.get s0 i
                if ch >= 0x80L then wide <- 1L
                elif ch >= 97L && ch <= 122L then change <- 1L
                i <- i + 1L
            if wide <> 0L then fsharp_dotnet_string_case str 1L
            elif change = 0L then str
            else
                let out = Str.create len
                let s = Str.open_ str
                let mutable j = 0L
                while j + 4L <= len do
                    let w = load64i (s + 4L + j * 2L)
                    let m = (w + 0x001F001F001F001FL) &&& ~~~(w + 0x0005000500050005L) &&& 0x0080008000800080L
                    store64i (out + 4L + j * 2L) (w &&& ~~~(m >>> 2)) |> ignore
                    j <- j + 4L
                while j < len do
                    let ch = Str.get s j
                    Str.set out j (if ch >= 97L && ch <= 122L then ch - 32L else ch)
                    j <- j + 1L
                Str.finish out

        // ASCII fast path of fsharp_string_ordinal_ignore_case_fold: identical to ToUpperInvariant on
        // ASCII (< 0x80), returning `str` unchanged without allocation when no ASCII lowercase letter
        // is present; non-ASCII strings fall back to fsharp_dotnet_string_case mode 2.
        let fsharp_string_ordinal_ignore_case_fold (str: Val) =
            let s0 = Str.open_ str
            let len = Str.length s0
            let mutable wide = 0L
            let mutable change = 0L
            let mutable i = 0L
            while i + 4L <= len do
                let w = load64i (s0 + 4L + i * 2L)
                wide <- wide ||| (w &&& 0xFF80FF80FF80FF80L)
                change <- change ||| ((w + 0x001F001F001F001FL) &&& ~~~(w + 0x0005000500050005L) &&& 0x0080008000800080L)
                i <- i + 4L
            while i < len do
                let ch = Str.get s0 i
                if ch >= 0x80L then wide <- 1L
                elif ch >= 97L && ch <= 122L then change <- 1L
                i <- i + 1L
            if wide <> 0L then fsharp_dotnet_string_case str 2L
            elif change = 0L then str
            else
                let out = Str.create len
                let s = Str.open_ str
                let mutable j = 0L
                while j + 4L <= len do
                    let w = load64i (s + 4L + j * 2L)
                    let m = (w + 0x001F001F001F001FL) &&& ~~~(w + 0x0005000500050005L) &&& 0x0080008000800080L
                    store64i (out + 4L + j * 2L) (w &&& ~~~(m >>> 2)) |> ignore
                    j <- j + 4L
                while j < len do
                    let ch = Str.get s j
                    Str.set out j (if ch >= 97L && ch <= 122L then ch - 32L else ch)
                    j <- j + 1L
                Str.finish out

        // String.Trim (mode 3) / TrimStart (1) / TrimEnd (2): Char.IsWhiteSpace at the ends.
        let fsharp_dotnet_string_trim (str: Val) (mode: int64) =
            let s0 = Str.open_ str
            let len = Str.length s0
            // ASCII inline (U+0020, U+0009..U+000D), the rest through fsharp_dotnet_is_white_space.
            let mutable start = 0L
            if (mode &&& 1L) = 1L then
                let mutable go = 1L
                while go = 1L && start < len do
                    let c = Str.get s0 start
                    if c = 32L || (c >= 9L && c <= 13L) then start <- start + 1L
                    elif c >= 0x80L && fsharp_dotnet_is_white_space c = 1L then start <- start + 1L
                    else go <- 0L
            let mutable stop = len
            if (mode &&& 2L) = 2L then
                let mutable go = 1L
                while go = 1L && stop > start do
                    let c = Str.get s0 (stop - 1L)
                    if c = 32L || (c >= 9L && c <= 13L) then stop <- stop - 1L
                    elif c >= 0x80L && fsharp_dotnet_is_white_space c = 1L then stop <- stop - 1L
                    else go <- 0L
            if start = 0L && stop = len then str
            else Str.sub (Str.open_ str) start (stop - start)

        let fsharp_string_trim (str: Val) = fsharp_dotnet_string_trim str 3L

        let fsharp_string_trim_start (str: Val) = fsharp_dotnet_string_trim str 1L

        let fsharp_string_trim_end (str: Val) = fsharp_dotnet_string_trim str 2L

        // Char.IsWhiteSpace trimming of [a, b): the new start (fromEnd 0) or the new end (fromEnd 1). String.Split and the
        // NaN / Infinity symbols of Double.Parse use it.
        let fsharp_dotnet_trim_bound (str: Val) (a: int64) (b: int64) (fromEnd: int64) =
            let s = Str.open_ str
            let mutable lo = a
            let mutable hi = b
            if fromEnd = 0L then
                let mutable go = 1L
                while go = 1L && lo < hi do
                    let c = Str.get s lo
                    if c = 32L || (c >= 9L && c <= 13L) then lo <- lo + 1L
                    elif c >= 0x80L && fsharp_dotnet_is_white_space c = 1L then lo <- lo + 1L
                    else go <- 0L
                lo
            else
                let mutable go = 1L
                while go = 1L && hi > lo do
                    let c = Str.get s (hi - 1L)
                    if c = 32L || (c >= 9L && c <= 13L) then hi <- hi - 1L
                    elif c >= 0x80L && fsharp_dotnet_is_white_space c = 1L then hi <- hi - 1L
                    else go <- 0L
                hi

        // ---- String.Split, as .NET's SplitInternal / SplitWithPostProcessing / ------------------
        // SplitWithoutPostProcessing do it. `mode` says what `seps` is: 0 one string separator
        // (null or "" splits nothing), 1 a compact F# string[] (null or empty: whitespace; a null or
        // "" element is skipped; at each position the FIRST element that matches wins), 2 a string
        // whose code units are the separator chars (a char[]; "" means whitespace), 3 whitespace
        // (Char.IsWhiteSpace). `options` is StringSplitOptions: 1 RemoveEmptyEntries, 2
        // TrimEntries (Char.IsWhiteSpace at both ends of each entry).

        // The length of the separator that starts at `i`, 0 when none does.
        let fsharp_dotnet_split_sep_at (str: Val) (seps: Val) (mode: int64) (i: int64) =
            let s = Str.open_ str
            let len = Str.length s
            let c = Str.get s i
            if mode = 3L then
                if c = 32L || (c >= 9L && c <= 13L) then 1L
                elif c >= 0x80L then fsharp_dotnet_is_white_space c
                else 0L
            elif mode = 2L then
                let sp = Str.open_ seps
                let n = Str.length sp
                let mutable k = 0L
                let mutable found = 0L
                while found = 0L && k < n do
                    if Str.get sp k = c then found <- 1L
                    k <- k + 1L
                found
            elif mode = 0L then
                let sp = Str.open_ seps
                let n = Str.length sp
                if n = 0L || n > len - i then 0L
                else
                    let mutable k = 0L
                    while k < n && Str.get s (i + k) = Str.get sp k do
                        k <- k + 1L
                    if k = n then n else 0L
            else
                let mutable arr = seps
                let mutable a = toAbsolute arr
                while load8i a = 7L do
                    arr <- JsForwarding.forwarded (JsForwarding.header a)
                    a <- toAbsolute arr
                let count = (int64 (load32i (a + blockLengthOff))) &&& 0xFFFFFFFFL
                let mutable k = 0L
                let mutable found = 0L
                while found = 0L && k < count do
                    let mutable e = load32i (a + blockDataOff + k * 4L)
                    if (int32 e &&& 7) = 0 && e <> (Val 0) then
                        let mutable ea = toAbsolute e
                        while load8i ea = 7L do
                            e <- JsForwarding.forwarded (JsForwarding.header ea)
                            ea <- toAbsolute e
                        if load8i ea = 1L then
                            let n = Str.length ea
                            if n > 0L && n <= len - i then
                                let mutable m = 0L
                                while m < n && Str.get s (i + m) = Str.get ea m do
                                    m <- m + 1L
                                if m = n then found <- n
                    k <- k + 1L
                found

        // The first position at or after `from` where a separator starts, -1 when there is none.
        let fsharp_dotnet_split_next (str: Val) (seps: Val) (mode: int64) (from: int64) =
            let s = Str.open_ str
            let len = Str.length s
            let mutable i = from
            let mutable found = -1L
            if mode < 0L then
                while found < 0L && i < len do
                    let c = Str.get s i
                    if c < 63L && (mode &&& (1L <<< int32 c)) <> 0L then found <- i
                    i <- i + 1L
            elif mode = 0L && Str.length (Str.open_ seps) = 1L then
                let sep = Str.get (Str.open_ seps) 0L
                while found < 0L && i < len do
                    if Str.get s i = sep then found <- i
                    i <- i + 1L
            else
                while found < 0L && i < len do
                    if fsharp_dotnet_split_sep_at str seps mode i > 0L then found <- i
                    i <- i + 1L
            found

        // One pass over the separators with `count` >= 2 and at least one separator present.
        // With `out` = 0 it only counts the entries; otherwise it stores them into the JS array
        // `out` (whose length that count is). Returns the number of entries.
        let fsharp_dotnet_split_pass (str: Val) (seps: Val) (mode: int64) (count: int64) (options: int64) (out: Val) =
            let len = Str.length (Str.open_ str)
            let mutable entries = 0L
            let mutable curr = 0L
            if options = 0L then
                // SplitWithoutPostProcessing: the first count - 1 separators, then the rest.
                let mutable go = 1L
                while go = 1L && entries < count - 1L do
                    let q = fsharp_dotnet_split_next str seps mode curr
                    if q < 0L then go <- 0L
                    else
                        if int32 out <> 0 then
                            let piece = Str.sub (Str.open_ str) curr (q - curr)
                            Arr.set (Arr.open_ out) entries piece
                        entries <- entries + 1L
                        curr <- q + (if mode = 0L || mode = 1L then fsharp_dotnet_split_sep_at str seps mode q else 1L)
                if int32 out <> 0 then
                    let piece = Str.sub (Str.open_ str) curr (len - curr)
                    Arr.set (Arr.open_ out) entries piece
                entries <- entries + 1L
            else
                let removeEmpty = options &&& 1L
                let trim = options &&& 2L
                let mutable go = 1L
                while go = 1L do
                    let q = fsharp_dotnet_split_next str seps mode curr
                    if q < 0L then go <- 0L
                    else
                        let mutable a = curr
                        let mutable b = q
                        if trim <> 0L then
                            a <- fsharp_dotnet_trim_bound str a b 0L
                            b <- fsharp_dotnet_trim_bound str a b 1L
                        if b > a || removeEmpty = 0L then
                            if int32 out <> 0 then
                                let piece = Str.sub (Str.open_ str) a (b - a)
                                Arr.set (Arr.open_ out) entries piece
                            entries <- entries + 1L
                        curr <- q + (if mode = 0L || mode = 1L then fsharp_dotnet_split_sep_at str seps mode q else 1L)
                        if entries = count - 1L then
                            // The next entry is the last: skip the empty ones before it.
                            if removeEmpty <> 0L then
                                let mutable skipping = 1L
                                while skipping = 1L do
                                    let q2 = fsharp_dotnet_split_next str seps mode curr
                                    if q2 < 0L then skipping <- 0L
                                    else
                                        let mutable a2 = curr
                                        let mutable b2 = q2
                                        if trim <> 0L then
                                            a2 <- fsharp_dotnet_trim_bound str a2 b2 0L
                                            b2 <- fsharp_dotnet_trim_bound str a2 b2 1L
                                        if b2 > a2 then skipping <- 0L
                                        else curr <- q2 + (if mode = 0L || mode = 1L then fsharp_dotnet_split_sep_at str seps mode q2 else 1L)
                            go <- 0L
                let mutable a = curr
                let mutable b = len
                if trim <> 0L then
                    a <- fsharp_dotnet_trim_bound str a b 0L
                    b <- fsharp_dotnet_trim_bound str a b 1L
                if b > a || removeEmpty = 0L then
                    if int32 out <> 0 then
                        let piece = Str.sub (Str.open_ str) a (b - a)
                        Arr.set (Arr.open_ out) entries piece
                    entries <- entries + 1L
            entries

        // String.Split: a JS array of the entries. `modeAndOptions` is mode <<< 4 ||| options.
        // A negative count or an options value .NET rejects is checked by the caller.
        let fsharp_string_split_dotnet (str: Val) (seps: Val) (modeAndOptions: int64) (count: int64) =
            let len = Str.length (Str.open_ str)
            let options = modeAndOptions &&& 3L
            let mutable mode = modeAndOptions >>> 4
            let mutable cnt = count
            let mutable single = 0L
            if mode = 1L then
                if int32 seps = 0 then mode <- 3L
                else
                    let mutable arr = seps
                    let mutable a = toAbsolute arr
                    while load8i a = 7L do
                        arr <- JsForwarding.forwarded (JsForwarding.header a)
                        a <- toAbsolute arr
                    if ((int64 (load32i (a + blockLengthOff))) &&& 0xFFFFFFFFL) <= 0L then mode <- 3L
            elif mode = 2L then
                if int32 seps = 0 then mode <- 3L
                else
                    let sp = Str.open_ seps
                    let n = Str.length sp
                    if n = 0L then mode <- 3L
                    elif count > 1L && len > 0L then
                        // Encode small code-unit sets once for both passes. The sign bit
                        // distinguishes the mask from a mode, so '?' (63) must fall back.
                        let mutable mask = -9223372036854775807L - 1L
                        let mutable i = 0L
                        while i < n && mask <> 0L do
                            let c = Str.get sp i
                            if c < 63L then mask <- mask ||| (1L <<< int32 c)
                            else mask <- 0L
                            i <- i + 1L
                        if mask <> 0L then mode <- mask
            if cnt <= 1L || len = 0L then single <- 1L
            elif mode = 0L && int32 seps = 0 then
                cnt <- 1L
                single <- 1L
            elif mode = 0L && Str.length (Str.open_ seps) = 0L then
                cnt <- 1L
                single <- 1L
            elif fsharp_dotnet_split_next str seps mode 0L < 0L then
                cnt <- 1L
                single <- 1L
            if single = 1L then
                let mutable a = 0L
                let mutable b = len
                if (options &&& 2L) <> 0L && cnt > 0L then
                    a <- fsharp_dotnet_trim_bound str a b 0L
                    b <- fsharp_dotnet_trim_bound str a b 1L
                if (options &&& 1L) <> 0L && b = a then cnt <- 0L
                if cnt = 0L then
                    Arr.finish (Arr.create 0L)
                else
                    let piece = if a = 0L && b = len then str else Str.sub (Str.open_ str) a (b - a)
                    let arr = toOffset (Arr.create 1L)
                    Arr.set (Arr.open_ arr) 0L piece
                    Arr.finish (Arr.open_ arr)
            else
                let n = fsharp_dotnet_split_pass str seps mode cnt options (Val 0)
                let arr = toOffset (Arr.create n)
                fsharp_dotnet_split_pass str seps mode cnt options arr |> ignore
                Arr.finish (Arr.open_ arr)

        // ---- Double.Parse / Double.TryParse, as .NET's Number.TryParseFloat does it -------------
        // `styles` is the NumberStyles: 1 AllowLeadingWhite, 2 AllowTrailingWhite, 4
        // AllowLeadingSign, 8 AllowTrailingSign, 16 AllowParentheses, 32 AllowDecimalPoint, 64
        // AllowThousands, 128 AllowExponent (Float = 167, Float ||| AllowThousands = 231), with the
        // invariant culture's symbols ('.', ',', '+', '-', "Infinity", "NaN"). The whole string
        // must be the number (trailing NULs aside); otherwise, after Char.IsWhiteSpace trimming, an
        // optional sign and "Infinity" or "NaN" in any case. Returns the double's bits, or
        // 0x7FF0000000000BAD (a NaN no parse produces) when the text is not a number.
        //
        // The value is correctly rounded when the significant digits form an integer below 2^53
        // (or one a double holds exactly) and the decimal exponent is within -22..37 - the
        // numbers style sheets and markup hold. Otherwise (more than 18 significant digits, or
        // a larger exponent) it is scaled in steps and can be one unit in the last place off.
        let fsharp_dotnet_pow10 (k: int64) =
            let ten = FloatI.fromInt 10L
            let mutable r = FloatI.fromInt 1L
            let mutable j = 0L
            while j < k do
                r <- FloatI.mul r ten
                j <- j + 1L
            r

        let fsharp_float_parse_dotnet_raw (value: Val) (styles: int64) =
            let bad = 0x7FF0000000000BADL
            if (int32 value &&& 7) <> 0 || value = Val 0 then bad
            elif load8i (toAbsolute value) <> 1L then bad
            else
            let s = Str.open_ value
            let len = Str.length s
            let mutable i = 0L
            let mutable neg = 0L
            let mutable signSeen = 0L
            let mutable parens = 0L
            let mutable go = 1L
            while go = 1L && i < len do
                let c = Str.get s i
                if (c = 32L || (c >= 9L && c <= 13L)) && (styles &&& 1L) <> 0L && signSeen = 0L then
                    i <- i + 1L
                elif (c = 43L || c = 45L) && (styles &&& 4L) <> 0L && signSeen = 0L then
                    signSeen <- 1L
                    if c = 45L then neg <- 1L
                    i <- i + 1L
                elif c = 40L && (styles &&& 16L) <> 0L && signSeen = 0L then
                    signSeen <- 1L
                    parens <- 1L
                    neg <- 1L
                    i <- i + 1L
                else go <- 0L
            // value = mant * 10^scale; at most 18 significant digits are kept, `sticky` says a
            // dropped one was not 0.
            let mutable mant = 0L
            let mutable kept = 0L
            let mutable scale = 0L
            let mutable digits = 0L
            let mutable dot = 0L
            let mutable sticky = 0L
            go <- 1L
            while go = 1L && i < len do
                let c = Str.get s i
                if c >= 48L && c <= 57L then
                    digits <- 1L
                    if kept < 18L then
                        if mant <> 0L || c <> 48L then
                            mant <- mant * 10L + (c - 48L)
                            kept <- kept + 1L
                        if dot = 1L then scale <- scale - 1L
                    else
                        if c <> 48L then sticky <- 1L
                        if dot = 0L then scale <- scale + 1L
                    i <- i + 1L
                elif c = 46L && (styles &&& 32L) <> 0L && dot = 0L then
                    dot <- 1L
                    i <- i + 1L
                elif c = 44L && (styles &&& 64L) <> 0L && digits = 1L && dot = 0L then
                    i <- i + 1L
                else go <- 0L
            let mutable ok = digits
            if ok = 1L then
                if i < len && (styles &&& 128L) <> 0L && (Str.get s i = 101L || Str.get s i = 69L) then
                    let mutable j = i + 1L
                    let mutable eneg = 0L
                    if j < len && Str.get s j = 43L then j <- j + 1L
                    elif j < len && Str.get s j = 45L then
                        eneg <- 1L
                        j <- j + 1L
                    if j < len && Str.get s j >= 48L && Str.get s j <= 57L then
                        let mutable e = 0L
                        while j < len && Str.get s j >= 48L && Str.get s j <= 57L do
                            if e < 100000L then e <- e * 10L + (Str.get s j - 48L)
                            j <- j + 1L
                        if eneg = 1L then scale <- scale - e else scale <- scale + e
                        i <- j
                go <- 1L
                while go = 1L && i < len do
                    let c = Str.get s i
                    if (c = 32L || (c >= 9L && c <= 13L)) && (styles &&& 2L) <> 0L then
                        i <- i + 1L
                    elif (c = 43L || c = 45L) && (styles &&& 8L) <> 0L && signSeen = 0L then
                        signSeen <- 1L
                        if c = 45L then neg <- 1L
                        i <- i + 1L
                    elif c = 41L && parens = 1L then
                        parens <- 0L
                        i <- i + 1L
                    else go <- 0L
                if parens = 1L then ok <- 0L
                while ok = 1L && i < len do
                    if Str.get s i = 0L then i <- i + 1L else ok <- 0L
            if ok = 1L then
                let mutable bits = 0L
                if mant = 0L then bits <- 0L
                elif scale > 330L then bits <- 0x7FF0000000000000L
                elif scale < -360L then bits <- 0L
                else
                    let m = FloatI.fromInt mant
                    let exact = if sticky = 0L && FloatI.toInt m = mant then 1L else 0L
                    if exact = 1L && scale >= 0L && scale <= 22L then
                        bits <- FloatI.mul m (fsharp_dotnet_pow10 scale)
                    elif exact = 1L && scale < 0L && scale >= -22L then
                        bits <- FloatI.div m (fsharp_dotnet_pow10 (0L - scale))
                    elif exact = 1L && scale > 22L && scale <= 37L
                         && mant <= 9007199254740992L / (FloatI.toInt (fsharp_dotnet_pow10 (scale - 22L))) then
                        let wide = mant * FloatI.toInt (fsharp_dotnet_pow10 (scale - 22L))
                        bits <- FloatI.mul (FloatI.fromInt wide) (fsharp_dotnet_pow10 22L)
                    else
                        let big = fsharp_dotnet_pow10 22L
                        let mutable r = m
                        let mutable e = scale
                        while e > 22L do
                            r <- FloatI.mul r big
                            e <- e - 22L
                        while e < -22L do
                            r <- FloatI.div r big
                            e <- e + 22L
                        if e >= 0L then bits <- FloatI.mul r (fsharp_dotnet_pow10 e)
                        else bits <- FloatI.div r (fsharp_dotnet_pow10 (0L - e))
                if neg = 1L then bits ||| 0x8000000000000000L else bits
            else
                // "Infinity" / "NaN" with an optional sign, Char.IsWhiteSpace around them.
                let a0 = fsharp_dotnet_trim_bound value 0L len 0L
                let b = fsharp_dotnet_trim_bound value a0 len 1L
                let mutable a = a0
                let mutable sign = 0L
                if a < b && Str.get s a = 43L then
                    sign <- 1L
                    a <- a + 1L
                elif a < b && Str.get s a = 45L then
                    sign <- -1L
                    a <- a + 1L
                // ASCII letters only: (c ||| 32) is a lower-case letter L only for L and its capital.
                if b - a = 8L
                   && (Str.get s a ||| 32L) = 105L && (Str.get s (a + 1L) ||| 32L) = 110L
                   && (Str.get s (a + 2L) ||| 32L) = 102L && (Str.get s (a + 3L) ||| 32L) = 105L
                   && (Str.get s (a + 4L) ||| 32L) = 110L && (Str.get s (a + 5L) ||| 32L) = 105L
                   && (Str.get s (a + 6L) ||| 32L) = 116L && (Str.get s (a + 7L) ||| 32L) = 121L then
                    if sign < 0L then 0xFFF0000000000000L else 0x7FF0000000000000L
                elif b - a = 3L
                     && (Str.get s a ||| 32L) = 110L && (Str.get s (a + 1L) ||| 32L) = 97L
                     && (Str.get s (a + 2L) ||| 32L) = 110L then
                    0x7FF8000000000000L
                else bad

        fsharp_string_trim_end
    @>

let private registerAliases () =
    // The store of a raw scalar into an array of raw elements (the facts differ, not the code).
    registerAlias "fsharp_array_set_raw" "fsharp_array_set"
    registerAlias "fsharp_string_substring" "method_str_substring"
    registerAlias "fsharp_string_index_of" "method_str_indexOf"
    registerAlias "fsharp_string_contains" "method_str_includes"
    registerAlias "fsharp_string_split_parts" "method_str_split"
    registerAlias "fsharp_string_split_parts_remove_empty" "method_str_split_remove_empty"
    registerAlias "fsharp_resize_array_len_smi" "arr_len_smi"
    registerAlias "fsharp_resize_array_set" "arr_set"
    registerAlias "fsharp_resize_array_push" "method_arr_push"
    registerAlias "fsharp_array_backed_pop" "method_arr_pop"
    registerAlias "fsharp_resize_array_splice" "method_arr_splice"
    registerAlias "fsharp_float_box_raw" "num_from_f64_bits"
    registerAlias "fsharp_float_to_string" "to_string"

/// Install everything the F# front-end needs from the backend and the runtime:
/// the F# language pack (compiler/FSharp/) and these runtime builtins. Call once,
/// before the JS runtime is initialised and before the first compilation.
let install () =
    Js.IR.Backend.installLazy "fsharp" (fun () -> Js.FSharpBackend.Pack.pack)
    installRuntimeBuiltinPack
        { Name = "fsharp"
          Define = defineAll
          RegisterAliases = registerAliases }
