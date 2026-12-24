/// Standalone Dinah runtime builtins compiled via QuoteLang + `BigIntCore`
/// directly onto `SemispaceRuntime` / `.rbo` (zero JS runtime dependency).
///
/// Includes:
///   * Checked `heap_slots_alloc` / `heap_bytes_alloc` for `SemispaceRuntime`.
///   * `Js.Runtime.BigIntCore.operations` (canonical 29-bit Smi + arbitrary-precision BigInt).
///   * Multi-entry Dinah object allocation & right-to-left layer flattening (`extend`).
///   * Mutable capture boxes (`d/box`), exact integers (`+`, `-`, `*`, `/`, `%`, bitwise, cmp, toString).
///   * Strings (UTF-16 `HeapTag.String`), Lists (`ShapeList`), Tuples (`ShapeTuple`),
///     insertion-ordered Maps (`ShapeMap`), Symbols (`ShapeSymbol`), Exit packets (`ShapeExitToken`),
///     and `types(v)` direct classifier.
module Dinah.Runtime

open System
open Microsoft.FSharp.Quotations
open Microsoft.FSharp.Quotations.Patterns
open Js.IR
open Js.IR.Ident
module HL = Js.IR.HighLang
module QLang = Js.QuoteLang.Compile
open Dinah.Layout
open Js.QuoteLang.QuoteLang

// Extra QuoteBuiltin markers declared inside Compiler.Dinah (registered via registerBuiltinAssembly).
[<QuoteBuiltin>]
let dinah_alloc_box (_v: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_unbox (_b: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_set_box (_b: Val) (_v: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_make_object (_shapeIdSmi: Val) (_envVec: Val) (_proxy: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_list_new (_cap: int64) : Val = Val 0

[<QuoteBuiltin>]
let dinah_list_push (_list: Val) (_item: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_list_size (_list: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_list_get (_list: Val) (_idx: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_list_set (_list: Val) (_idx: Val) (_val: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_int_add (_a: Val) (_b: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_int_sub (_a: Val) (_b: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_int_mul (_a: Val) (_b: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_int_div (_a: Val) (_b: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_int_rem (_a: Val) (_b: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_int_neg (_a: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_int_not (_a: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_int_and (_a: Val) (_b: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_int_or (_a: Val) (_b: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_int_xor (_a: Val) (_b: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_int_shl (_a: Val) (_b: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_int_shr (_a: Val) (_b: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_int_eq (_a: Val) (_b: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_int_lt (_a: Val) (_b: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_int_le (_a: Val) (_b: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_int_gt (_a: Val) (_b: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_int_ge (_a: Val) (_b: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_int_to_string (_a: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_string_concat (_a: Val) (_b: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_string_eq (_a: Val) (_b: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_string_size (_a: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_string_at (_a: Val) (_idx: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_string_slice (_a: Val) (_startIdx: Val) (_endIdx: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_string_from_utf16 (_ptr: int64) (_len: int64) : Val = Val 0

[<QuoteBuiltin>]
let dinah_bigint_from_limbs (_ptr: int64) (_count: int64) (_neg: int64) : Val = Val 0

[<QuoteBuiltin>]
let dinah_symbol_eq (_a: Val) (_b: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_eq (_a: Val) (_b: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_neq (_a: Val) (_b: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_not (_a: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_map_new (_cap: int64) : Val = Val 0

[<QuoteBuiltin>]
let dinah_map_size (_m: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_map_get (_m: Val) (_k: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_map_set (_m: Val) (_k: Val) (_v: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_map_has (_m: Val) (_k: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_tuple_new (_cap: int64) : Val = Val 0

[<QuoteBuiltin>]
let dinah_tuple_size (_t: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_tuple_get (_t: Val) (_i: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_make_exit_packet (_tokenId: int64) (_payload: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_is_exit_packet (_v: Val) : int64 = 0L

[<QuoteBuiltin>]
let dinah_exit_token_id (_v: Val) : int64 = 0L

[<QuoteBuiltin>]
let dinah_exit_payload (_v: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_type_of (_v: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_alloc_env (_cap: int64) : Val = Val 0

[<QuoteBuiltin>]
let dinah_env_get (_env: Val) (_slot: int64) : Val = Val 0

[<QuoteBuiltin>]
let dinah_env_set (_env: Val) (_slot: int64) (_v: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_extend_object (_shapeIdSmi: Val) (_envVec: Val) (_proxy: Val) (_parents: Val) (_totalSlots: int64) : Val = Val 0

[<QuoteBuiltin>]
let dinah_int_unsigned (_a: Val) (_bits: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_int_signed (_a: Val) (_bits: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_string_lt (_a: Val) (_b: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_string_le (_a: Val) (_b: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_string_gt (_a: Val) (_b: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_string_ge (_a: Val) (_b: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_string_code_point_at (_s: Val) (_idx: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_string_hash (_s: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_string_utf8 (_s: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_symbol_hash (_s: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_bytes_new (_len: int64) : Val = Val 0

[<QuoteBuiltin>]
let dinah_bytes_size (_b: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_bytes_get (_b: Val) (_idx: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_bytes_set (_b: Val) (_idx: Val) (_v: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_bytes_utf8 (_b: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_symbol_new (_nameStr: Val) (_symId: int64) : Val = Val 0

[<QuoteBuiltin>]
let dinah_dynamic_new (_initVal: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_message_new (_nameStr: Val) (_isSetter: Val) (_argsList: Val) (_selId: int64) : Val = Val 0

[<QuoteBuiltin>]
let dinah_bytes_backing (_b: Val) : Val = Val 0

[<QuoteBuiltin>]
let dinah_get_root (_slot: int64) : Val = Val 0

[<QuoteBuiltin>]
let dinah_set_root (_slot: int64) (_v: Val) : Val = Val 0

// ============================================================================
// Standalone QuoteLang runtime operations for Dinah
// ============================================================================

let private slotsBlockHeader = 0x420C
let private maxBlockPayload = 0x7FFFFFF0L

let allocators = <@
    let heap_slots_alloc (count: int64) =
        if count < 0L || count > maxBlockPayload / 4L then Val 0
        else
            let a = allocBytes ((8L + count * 4L + 7L) &&& ~~~7L)
            store32i a slotsBlockHeader |> ignore
            store32i (a + 4L) (int32 count) |> ignore
            Val (int32 (heapRef a))
    let heap_bytes_alloc (count: int64) (width: int64) =
        if (width <> 1L && width <> 2L && width <> 4L && width <> 8L)
           || count < 0L || count > maxBlockPayload / width then Val 0
        else
            let a = allocBytes ((8L + count * width + 7L) &&& ~~~7L)
            store32i a (int32 (13L ||| (width <<< 8))) |> ignore
            store32i (a + 4L) (int32 count) |> ignore
            Val (int32 (heapRef a))
    heap_bytes_alloc
@>

let coreOperations = <@
    let d_is_smi (v: Val) = (int32 v &&& 7) = 1
    let d_is_heap (v: Val) = int32 v <> 0 && (int32 v &&& 7) = 0
    let d_is_bigint (v: Val) = d_is_heap v && load32int (toAbsolute v) = BigIntHeader
    let d_is_str (v: Val) = d_is_heap v && load8i (toAbsolute v) = StringTag
    let d_is_obj (v: Val) = d_is_heap v && load8i (toAbsolute v) = SlotsBlockTag
    let d_shape_id (v: Val) =
        if d_is_obj v then int64 (decodeSmi (load32i (toAbsolute v + 8L))) else 0L
    let d_to_bi (v: Val) =
        if d_is_smi v then bi_from_smi v else v

    // ---- Boxes & Environments ----
    let dinah_alloc_box (v: Val) =
        let a = allocBytes 8L
        store32i a BoxHeader |> ignore
        store32i (a + 4L) (int32 v) |> ignore
        Val (int32 (heapRef a))
    let dinah_unbox (b: Val) =
        load32i (toAbsolute b + 4L)
    let dinah_set_box (b: Val) (v: Val) =
        store32i (toAbsolute b + 4L) (int32 v) |> ignore
        v
    let dinah_alloc_env (cap: int64) =
        heap_slots_alloc cap
    let dinah_env_get (env: Val) (slot: int64) =
        load32i (toAbsolute env + 8L + slot * 4L)
    let dinah_env_set (env: Val) (slot: int64) (v: Val) =
        store32i (toAbsolute env + 8L + slot * 4L) (int32 v) |> ignore
        v

    // ---- Objects & Right-to-Left Extension ----
    let dinah_make_object (shapeIdSmi: Val) (envVec: Val) (proxy: Val) =
        let obj = heap_slots_alloc 3L
        let abs = toAbsolute obj
        store32i (abs + 8L) (int32 shapeIdSmi) |> ignore
        store32i (abs + 12L) (int32 envVec) |> ignore
        store32i (abs + 16L) (int32 proxy) |> ignore
        obj

    let dinah_extend_object (shapeIdSmi: Val) (envVec: Val) (proxy: Val) (parents: Val) (totalSlots: int64) =
        let pCount = int64 (load32int (toAbsolute parents + 4L))
        let obj = heap_slots_alloc totalSlots
        let abs = toAbsolute obj
        store32i (abs + 8L) (int32 shapeIdSmi) |> ignore
        store32i (abs + 12L) (int32 envVec) |> ignore
        store32i (abs + 16L) (int32 proxy) |> ignore
        let mutable dstSlot = 3L
        let mutable pi = pCount
        while pi > 0L && dstSlot < totalSlots do
            pi <- pi - 1L
            let p = load32i (toAbsolute parents + 8L + pi * 4L)
            let pAbs = toAbsolute p
            let pSlots = int64 (load32int (pAbs + 4L))
            let mutable s = 1L
            while s < pSlots && dstSlot < totalSlots do
                store32i (abs + 8L + dstSlot * 4L) (int32 (load32i (pAbs + 8L + s * 4L))) |> ignore
                dstSlot <- dstSlot + 1L
                s <- s + 1L
        obj

    // ---- Strings & BigInt literal construction (checked allocBytes, zero JS dep) ----
    let d_str_alloc (len: int64) =
        let a = allocBytes ((4L + len * 2L + 7L) &&& ~~~7L)
        store32i a (int32 (1L ||| (len <<< 8))) |> ignore
        Val (int32 (heapRef a))

    let dinah_string_from_utf16 (ptr: int64) (len: int64) =
        let s = d_str_alloc len
        let mutable i = 0L
        while i < len do
            store16i (toAbsolute s + 4L + i * 2L) (load16i (ptr + i * 2L)) |> ignore
            i <- i + 1L
        s

    let dinah_bigint_from_limbs (ptr: int64) (count: int64) (neg: int64) =
        let v = heap_bytes_alloc (count + 1L) 4L
        let abs = toAbsolute v
        store32i abs BigIntHeader |> ignore
        store32i (abs + 8L) (int32 (if neg <> 0L then ~~~count else count)) |> ignore
        let mutable i = 0L
        while i < count do
            store32i (abs + 12L + i * 4L) (load32int (ptr + i * 4L)) |> ignore
            i <- i + 1L
        bi_to_smi_or_self v

    // ---- Unicode code-point helpers & value-to-string coercion ----
    let d_is_high_surr (u: int64) = u >= 0xD800L && u <= 0xDBFFL
    let d_is_low_surr (u: int64) = u >= 0xDC00L && u <= 0xDFFFL

    let d_cp_to_utf16_off (s: Val) (cpIdx: int64) =
        let ulen = Str.length (toAbsolute s)
        let mutable u = 0L
        let mutable cp = 0L
        while u < ulen && cp < cpIdx do
            let c0 = Str.get (toAbsolute s) u
            if d_is_high_surr c0 && u + 1L < ulen && d_is_low_surr (Str.get (toAbsolute s) (u + 1L)) then
                u <- u + 2L
            else
                u <- u + 1L
            cp <- cp + 1L
        if cp = cpIdx then u else -1L

    let d_cp_at_utf16 (s: Val) (u: int64) =
        let ulen = Str.length (toAbsolute s)
        let c0 = Str.get (toAbsolute s) u
        if d_is_high_surr c0 && u + 1L < ulen then
            let c1 = Str.get (toAbsolute s) (u + 1L)
            if d_is_low_surr c1 then
                0x10000L + ((c0 - 0xD800L) <<< 10) + (c1 - 0xDC00L)
            else c0
        else c0

    let d_to_str (v: Val) =
        if d_is_str v then v
        elif d_is_smi v || d_is_bigint v then bi_string_raw (d_to_bi v) 10L
        elif int32 v = 5 then Val (int32 (Str.literal "true"))
        elif int32 v = 4 then Val (int32 (Str.literal "false"))
        elif int32 v = 2 || int32 v = 3 then Val (int32 (Str.literal "null"))
        elif d_shape_id v = int64 ShapeSymbol then
            let e = load32i (toAbsolute v + 12L)
            load32i (toAbsolute e + 8L)
        else Val (int32 (Str.literal "<object>"))

    let dinah_string_size (s: Val) =
        let ulen = Str.length (toAbsolute s)
        let mutable u = 0L
        let mutable cp = 0L
        while u < ulen do
            let c0 = Str.get (toAbsolute s) u
            if d_is_high_surr c0 && u + 1L < ulen && d_is_low_surr (Str.get (toAbsolute s) (u + 1L)) then
                u <- u + 2L
            else
                u <- u + 1L
            cp <- cp + 1L
        mkSmi (int32 cp)

    let dinah_string_eq (a: Val) (b: Val) =
        if int32 a = int32 b then Val 5
        elif d_is_str a && d_is_str b then
            let la = Str.length (toAbsolute a)
            let lb = Str.length (toAbsolute b)
            if la <> lb then Val 4
            else
                let mutable eq = true
                let mutable i = 0L
                while i < la && eq do
                    if Str.get (toAbsolute a) i <> Str.get (toAbsolute b) i then eq <- false
                    i <- i + 1L
                if eq then Val 5 else Val 4
        else Val 4

    let dinah_string_cmp (a: Val) (b: Val) =
        let la = Str.length (toAbsolute a)
        let lb = Str.length (toAbsolute b)
        let mutable ua = 0L
        let mutable ub = 0L
        let mutable res = 0L
        while res = 0L && ua < la && ub < lb do
            let ca = d_cp_at_utf16 a ua
            let cb = d_cp_at_utf16 b ub
            if ca < cb then res <- -1L
            elif ca > cb then res <- 1L
            else
                ua <- ua + (if ca > 0xFFFFL then 2L else 1L)
                ub <- ub + (if cb > 0xFFFFL then 2L else 1L)
        if res <> 0L then res
        elif ua < la then 1L
        elif ub < lb then -1L
        else 0L

    let dinah_string_lt (a: Val) (b: Val) = if dinah_string_cmp a b < 0L then Val 5 else Val 4
    let dinah_string_le (a: Val) (b: Val) = if dinah_string_cmp a b <= 0L then Val 5 else Val 4
    let dinah_string_gt (a: Val) (b: Val) = if dinah_string_cmp a b > 0L then Val 5 else Val 4
    let dinah_string_ge (a: Val) (b: Val) = if dinah_string_cmp a b >= 0L then Val 5 else Val 4

    let dinah_string_concat (a: Val) (b: Val) =
        let bs = d_to_str b
        let la = Str.length (toAbsolute a)
        let lb = Str.length (toAbsolute bs)
        let dst = d_str_alloc (la + lb)
        let mutable i = 0L
        while i < la do
            store16i (toAbsolute dst + 4L + i * 2L) (Str.get (toAbsolute a) i) |> ignore
            i <- i + 1L
        let mutable j = 0L
        while j < lb do
            store16i (toAbsolute dst + 4L + (la + j) * 2L) (Str.get (toAbsolute bs) j) |> ignore
            j <- j + 1L
        dst

    let dinah_string_code_point_at (s: Val) (idx: Val) =
        let i = int64 (decodeSmi idx)
        if i < 0L then Val 2
        else
            let u = d_cp_to_utf16_off s i
            if u < 0L || u >= Str.length (toAbsolute s) then Val 2
            else mkSmi (int32 (d_cp_at_utf16 s u))

    let dinah_string_at (s: Val) (idx: Val) =
        let i = int64 (decodeSmi idx)
        if i < 0L then Val 2
        else
            let u = d_cp_to_utf16_off s i
            let ulen = Str.length (toAbsolute s)
            if u < 0L || u >= ulen then Val 2
            else
                let c0 = Str.get (toAbsolute s) u
                if d_is_high_surr c0 && u + 1L < ulen && d_is_low_surr (Str.get (toAbsolute s) (u + 1L)) then
                    let c1 = Str.get (toAbsolute s) (u + 1L)
                    let dst = d_str_alloc 2L
                    store16i (toAbsolute dst + 4L) c0 |> ignore
                    store16i (toAbsolute dst + 6L) c1 |> ignore
                    dst
                else
                    let dst = d_str_alloc 1L
                    store16i (toAbsolute dst + 4L) c0 |> ignore
                    dst

    let dinah_string_slice (s: Val) (startIdx: Val) (endIdx: Val) =
        let cpLen = int64 (decodeSmi (dinah_string_size s))
        let mutable lo = int64 (decodeSmi startIdx)
        let mutable hi = int64 (decodeSmi endIdx)
        if lo < 0L then lo <- 0L
        if hi > cpLen then hi <- cpLen
        if hi <= lo then d_str_alloc 0L
        else
            let uLo = d_cp_to_utf16_off s lo
            let uHi = d_cp_to_utf16_off s hi
            let dstLen = uHi - uLo
            let dst = d_str_alloc dstLen
            let mutable i = 0L
            while i < dstLen do
                store16i (toAbsolute dst + 4L + i * 2L) (Str.get (toAbsolute s) (uLo + i)) |> ignore
                i <- i + 1L
            dst

    let d_hash_str_with_seed (s: Val) (seed: int64) =
        let ulen = Str.length (toAbsolute s)
        let mutable h = seed
        let mutable i = 0L
        while i < ulen do
            h <- ((h ^^^ Str.get (toAbsolute s) i) * 16777619L) &&& 0xFFFFFFFFL
            i <- i + 1L
        mkSmi (int32 (h &&& 0x0FFFFFFFL))

    let dinah_string_hash (s: Val) =
        d_hash_str_with_seed s 2166136261L

    // ---- Bytes (`ShapeBytes`, env: [mkSmi len; backingBytesBlock]) ----
    let dinah_bytes_new (len: int64) =
        let actualCap = if len < 0L then 0L else len
        let backing = heap_bytes_alloc actualCap 1L
        let env = heap_slots_alloc 2L
        let eAbs = toAbsolute env
        store32i (eAbs + 8L) (int32 (mkSmi (int32 actualCap))) |> ignore
        store32i (eAbs + 12L) (int32 backing) |> ignore
        dinah_make_object (mkSmi ShapeBytes) env (Val 2)

    let dinah_bytes_size (b: Val) =
        let env = load32i (toAbsolute b + 12L)
        load32i (toAbsolute env + 8L)

    let dinah_bytes_get (b: Val) (idx: Val) =
        let env = load32i (toAbsolute b + 12L)
        let len = int64 (decodeSmi (load32i (toAbsolute env + 8L)))
        let i = int64 (decodeSmi idx)
        if i < 0L || i >= len then Val 2
        else
            let backing = load32i (toAbsolute env + 12L)
            mkSmi (int32 (load8i (toAbsolute backing + 8L + i) &&& 0xFFL))

    let dinah_bytes_set (b: Val) (idx: Val) (v: Val) =
        let env = load32i (toAbsolute b + 12L)
        let len = int64 (decodeSmi (load32i (toAbsolute env + 8L)))
        let i = int64 (decodeSmi idx)
        if i >= 0L && i < len then
            let backing = load32i (toAbsolute env + 12L)
            store8i (toAbsolute backing + 8L + i) (int64 (decodeSmi v) &&& 0xFFL) |> ignore
        v

    let dinah_string_utf8 (s: Val) =
        let ulen = Str.length (toAbsolute s)
        let mutable totalBytes = 0L
        let mutable u = 0L
        while u < ulen do
            let cp = d_cp_at_utf16 s u
            if cp <= 0x7FL then totalBytes <- totalBytes + 1L
            elif cp <= 0x7FFL then totalBytes <- totalBytes + 2L
            elif cp <= 0xFFFFL then totalBytes <- totalBytes + 3L
            else totalBytes <- totalBytes + 4L
            u <- u + (if cp > 0xFFFFL then 2L else 1L)
        let obj = dinah_bytes_new totalBytes
        let env = load32i (toAbsolute obj + 12L)
        let backing = load32i (toAbsolute env + 12L)
        let bAbs = toAbsolute backing
        let mutable outPos = 0L
        u <- 0L
        while u < ulen do
            let cp = d_cp_at_utf16 s u
            if cp <= 0x7FL then
                store8i (bAbs + 8L + outPos) cp |> ignore
                outPos <- outPos + 1L
            elif cp <= 0x7FFL then
                store8i (bAbs + 8L + outPos) (0xC0L ||| (cp >>> 6)) |> ignore
                store8i (bAbs + 8L + outPos + 1L) (0x80L ||| (cp &&& 0x3FL)) |> ignore
                outPos <- outPos + 2L
            elif cp <= 0xFFFFL then
                store8i (bAbs + 8L + outPos) (0xE0L ||| (cp >>> 12)) |> ignore
                store8i (bAbs + 8L + outPos + 1L) (0x80L ||| ((cp >>> 6) &&& 0x3FL)) |> ignore
                store8i (bAbs + 8L + outPos + 2L) (0x80L ||| (cp &&& 0x3FL)) |> ignore
                outPos <- outPos + 3L
            else
                store8i (bAbs + 8L + outPos) (0xF0L ||| (cp >>> 18)) |> ignore
                store8i (bAbs + 8L + outPos + 1L) (0x80L ||| ((cp >>> 12) &&& 0x3FL)) |> ignore
                store8i (bAbs + 8L + outPos + 2L) (0x80L ||| ((cp >>> 6) &&& 0x3FL)) |> ignore
                store8i (bAbs + 8L + outPos + 3L) (0x80L ||| (cp &&& 0x3FL)) |> ignore
                outPos <- outPos + 4L
            u <- u + (if cp > 0xFFFFL then 2L else 1L)
        obj

    let dinah_bytes_utf8 (b: Val) =
        let env = load32i (toAbsolute b + 12L)
        let len = int64 (decodeSmi (load32i (toAbsolute env + 8L)))
        let backing = load32i (toAbsolute env + 12L)
        let bAbs = toAbsolute backing
        let mutable totalUnits = 0L
        let mutable i = 0L
        while i < len do
            let c0 = load8i (bAbs + 8L + i) &&& 0xFFL
            if c0 < 0x80L then
                totalUnits <- totalUnits + 1L
                i <- i + 1L
            elif c0 < 0xE0L then
                totalUnits <- totalUnits + 1L
                i <- i + 2L
            elif c0 < 0xF0L then
                totalUnits <- totalUnits + 1L
                i <- i + 3L
            else
                totalUnits <- totalUnits + 2L
                i <- i + 4L
        let dst = d_str_alloc totalUnits
        let mutable outU = 0L
        i <- 0L
        while i < len do
            let c0 = load8i (bAbs + 8L + i) &&& 0xFFL
            if c0 < 0x80L then
                store16i (toAbsolute dst + 4L + outU * 2L) c0 |> ignore
                outU <- outU + 1L
                i <- i + 1L
            elif c0 < 0xE0L && i + 1L < len then
                let c1 = load8i (bAbs + 8L + i + 1L) &&& 0x3FL
                let cp = ((c0 &&& 0x1FL) <<< 6) ||| c1
                store16i (toAbsolute dst + 4L + outU * 2L) cp |> ignore
                outU <- outU + 1L
                i <- i + 2L
            elif c0 < 0xF0L && i + 2L < len then
                let c1 = load8i (bAbs + 8L + i + 1L) &&& 0x3FL
                let c2 = load8i (bAbs + 8L + i + 2L) &&& 0x3FL
                let cp = ((c0 &&& 0x0FL) <<< 12) ||| (c1 <<< 6) ||| c2
                store16i (toAbsolute dst + 4L + outU * 2L) cp |> ignore
                outU <- outU + 1L
                i <- i + 3L
            elif i + 3L < len then
                let c1 = load8i (bAbs + 8L + i + 1L) &&& 0x3FL
                let c2 = load8i (bAbs + 8L + i + 2L) &&& 0x3FL
                let c3 = load8i (bAbs + 8L + i + 3L) &&& 0x3FL
                let cp = ((c0 &&& 0x07L) <<< 18) ||| (c1 <<< 12) ||| (c2 <<< 6) ||| c3
                let adj = cp - 0x10000L
                store16i (toAbsolute dst + 4L + outU * 2L) (0xD800L + (adj >>> 10)) |> ignore
                store16i (toAbsolute dst + 4L + (outU + 1L) * 2L) (0xDC00L + (adj &&& 0x3FFL)) |> ignore
                outU <- outU + 2L
                i <- i + 4L
            else
                i <- len
        dst

    // ---- Symbols ----
    let dinah_symbol_new (nameStr: Val) (symId: int64) =
        let env = heap_slots_alloc 2L
        let eAbs = toAbsolute env
        store32i (eAbs + 8L) (int32 nameStr) |> ignore
        store32i (eAbs + 12L) (int32 (mkSmi (int32 symId))) |> ignore
        dinah_make_object (mkSmi ShapeSymbol) env (Val 2)

    let dinah_symbol_eq (a: Val) (b: Val) =
        if d_shape_id a = int64 ShapeSymbol && d_shape_id b = int64 ShapeSymbol then
            let ea = load32i (toAbsolute a + 12L)
            let eb = load32i (toAbsolute b + 12L)
            if int32 (load32i (toAbsolute ea + 12L)) = int32 (load32i (toAbsolute eb + 12L)) then Val 5 else Val 4
        else Val 4

    let dinah_symbol_hash (s: Val) =
        let e = load32i (toAbsolute s + 12L)
        let nameStr = load32i (toAbsolute e + 8L)
        d_hash_str_with_seed nameStr 1469598103L

    // ---- Exact Integers (29-bit Smi fast path + BigIntCore canonical demotion) ----
    let dinah_int_add (a: Val) (b: Val) =
        if d_is_smi a && d_is_smi b then
            let sum = int64 (decodeSmi a) + int64 (decodeSmi b)
            if sum >= -268435456L && sum <= 268435455L then mkSmi (int32 sum)
            else bi_from_i64 sum
        else
            bi_to_smi_or_self (bi_addsub (d_to_bi a) (d_to_bi b) false)

    let dinah_int_sub (a: Val) (b: Val) =
        if d_is_smi a && d_is_smi b then
            let diff = int64 (decodeSmi a) - int64 (decodeSmi b)
            if diff >= -268435456L && diff <= 268435455L then mkSmi (int32 diff)
            else bi_from_i64 diff
        else
            bi_to_smi_or_self (bi_addsub (d_to_bi a) (d_to_bi b) true)

    let dinah_int_mul (a: Val) (b: Val) =
        if d_is_smi a && d_is_smi b then
            let prod = int64 (decodeSmi a) * int64 (decodeSmi b)
            if prod >= -268435456L && prod <= 268435455L then mkSmi (int32 prod)
            else bi_from_i64 prod
        else
            bi_to_smi_or_self (bi_mul (d_to_bi a) (d_to_bi b))

    let dinah_int_div (a: Val) (b: Val) =
        if d_is_smi a && d_is_smi b then
            let bv = int64 (decodeSmi b)
            if bv = 0L then Val 3
            else
                let q = int64 (decodeSmi a) / bv
                if q >= -268435456L && q <= 268435455L then mkSmi (int32 q)
                else bi_from_i64 q
        else
            let r = bi_divrem_raw (d_to_bi a) (d_to_bi b) false
            if int32 r = 3 then Val 3 else bi_to_smi_or_self r

    let dinah_int_rem (a: Val) (b: Val) =
        if d_is_smi a && d_is_smi b then
            let bv = int64 (decodeSmi b)
            if bv = 0L then Val 3
            else mkSmi (int32 (int64 (decodeSmi a) % bv))
        else
            let r = bi_divrem_raw (d_to_bi a) (d_to_bi b) true
            if int32 r = 3 then Val 3 else bi_to_smi_or_self r

    let dinah_int_neg (a: Val) =
        if d_is_smi a then
            let n = -(int64 (decodeSmi a))
            if n >= -268435456L && n <= 268435455L then mkSmi (int32 n)
            else bi_from_i64 n
        else
            bi_to_smi_or_self (bi_negate a)

    let dinah_int_not (a: Val) =
        if d_is_smi a then mkSmi (~~~(decodeSmi a))
        else bi_to_smi_or_self (bi_not a)

    let dinah_int_and (a: Val) (b: Val) =
        if d_is_smi a && d_is_smi b then mkSmi (decodeSmi a &&& decodeSmi b)
        else bi_to_smi_or_self (bi_bitop (d_to_bi a) (d_to_bi b) 0L)

    let dinah_int_or (a: Val) (b: Val) =
        if d_is_smi a && d_is_smi b then mkSmi (decodeSmi a ||| decodeSmi b)
        else bi_to_smi_or_self (bi_bitop (d_to_bi a) (d_to_bi b) 1L)

    let dinah_int_xor (a: Val) (b: Val) =
        if d_is_smi a && d_is_smi b then mkSmi (decodeSmi a ^^^ decodeSmi b)
        else bi_to_smi_or_self (bi_bitop (d_to_bi a) (d_to_bi b) 2L)

    let dinah_int_shl (a: Val) (b: Val) =
        if d_is_smi a && d_is_smi b then
            let sh = int64 (decodeSmi b)
            let av = int64 (decodeSmi a)
            if sh >= 0L && sh < 34L then
                let res = av <<< int sh
                if (res >>> int sh) = av && res >= -268435456L && res <= 268435455L then mkSmi (int32 res)
                else bi_to_smi_or_self (bi_shift_by (d_to_bi a) (d_to_bi b) 1L)
            else bi_to_smi_or_self (bi_shift_by (d_to_bi a) (d_to_bi b) 1L)
        else bi_to_smi_or_self (bi_shift_by (d_to_bi a) (d_to_bi b) 1L)

    let dinah_int_shr (a: Val) (b: Val) =
        if d_is_smi a && d_is_smi b then
            let sh = int64 (decodeSmi b)
            if sh >= 0L && sh < 32L then mkSmi (decodeSmi a >>> int sh)
            elif sh >= 32L then (if decodeSmi a < 0 then mkSmi -1 else mkSmi 0)
            else bi_to_smi_or_self (bi_shift_by (d_to_bi a) (d_to_bi b) -1L)
        else bi_to_smi_or_self (bi_shift_by (d_to_bi a) (d_to_bi b) -1L)

    let dinah_int_cmp (a: Val) (b: Val) =
        if d_is_smi a && d_is_smi b then
            let x = int64 (decodeSmi a)
            let y = int64 (decodeSmi b)
            if x < y then -1L elif x > y then 1L else 0L
        else
            bi_compare (d_to_bi a) (d_to_bi b)

    let dinah_int_eq (a: Val) (b: Val) =
        if d_is_smi b || d_is_bigint b then
            if dinah_int_cmp a b = 0L then Val 5 else Val 4
        else Val 4

    let dinah_int_lt (a: Val) (b: Val) = if dinah_int_cmp a b < 0L then Val 5 else Val 4
    let dinah_int_le (a: Val) (b: Val) = if dinah_int_cmp a b <= 0L then Val 5 else Val 4
    let dinah_int_gt (a: Val) (b: Val) = if dinah_int_cmp a b > 0L then Val 5 else Val 4
    let dinah_int_ge (a: Val) (b: Val) = if dinah_int_cmp a b >= 0L then Val 5 else Val 4

    let dinah_int_to_string (a: Val) = bi_string_raw (d_to_bi a) 10L

    let dinah_int_unsigned (a: Val) (bits: Val) =
        bi_to_smi_or_self (bi_truncate (d_to_bi a) (int64 (decodeSmi bits)) false)

    let dinah_int_signed (a: Val) (bits: Val) =
        bi_to_smi_or_self (bi_truncate (d_to_bi a) (int64 (decodeSmi bits)) true)

    // ---- Equality & Scheme Truthiness ----
    let dinah_eq (a: Val) (b: Val) =
        if int32 a = int32 b then Val 5
        elif d_is_bigint a && d_is_bigint b then
            if bi_compare a b = 0L then Val 5 else Val 4
        elif d_shape_id a = int64 ShapeSymbol && d_shape_id b = int64 ShapeSymbol then
            dinah_symbol_eq a b
        else Val 4

    let dinah_neq (a: Val) (b: Val) =
        if int32 (dinah_eq a b) = 5 then Val 4 else Val 5

    let dinah_not (a: Val) =
        if int32 a = 4 then Val 5 else Val 4

    // ---- Lists (`ShapeList`, env: [mkSmi len; backingSlotsBlock]) ----
    let dinah_list_new (cap: int64) =
        let actualCap = if cap < 4L then 4L else cap
        let backing = heap_slots_alloc actualCap
        let env = heap_slots_alloc 2L
        let eAbs = toAbsolute env
        store32i (eAbs + 8L) (int32 (mkSmi 0)) |> ignore
        store32i (eAbs + 12L) (int32 backing) |> ignore
        dinah_make_object (mkSmi ShapeList) env (Val 2)

    let dinah_list_size (listObj: Val) =
        let env = load32i (toAbsolute listObj + 12L)
        load32i (toAbsolute env + 8L)

    let dinah_list_get (listObj: Val) (idx: Val) =
        let env = load32i (toAbsolute listObj + 12L)
        let len = int64 (decodeSmi (load32i (toAbsolute env + 8L)))
        let i = int64 (decodeSmi idx)
        if i < 0L || i >= len then Val 2
        else
            let backing = load32i (toAbsolute env + 12L)
            load32i (toAbsolute backing + 8L + i * 4L)

    let dinah_list_set (listObj: Val) (idx: Val) (value: Val) =
        let env = load32i (toAbsolute listObj + 12L)
        let len = int64 (decodeSmi (load32i (toAbsolute env + 8L)))
        let i = int64 (decodeSmi idx)
        if i >= 0L && i < len then
            let backing = load32i (toAbsolute env + 12L)
            store32i (toAbsolute backing + 8L + i * 4L) (int32 value) |> ignore
        value

    let dinah_list_push (listObj: Val) (item: Val) =
        let env = load32i (toAbsolute listObj + 12L)
        let len = int64 (decodeSmi (load32i (toAbsolute env + 8L)))
        let mutable backing = load32i (toAbsolute env + 12L)
        let cap = int64 (load32int (toAbsolute backing + 4L))
        if len >= cap then
            let newCap = if cap < 4L then 4L else cap * 2L
            let nb = heap_slots_alloc newCap
            let oldAbs = toAbsolute backing
            let newAbs = toAbsolute nb
            let mutable i = 0L
            while i < len do
                store32i (newAbs + 8L + i * 4L) (int32 (load32i (oldAbs + 8L + i * 4L))) |> ignore
                i <- i + 1L
            let eAbs = toAbsolute env
            store32i (eAbs + 12L) (int32 nb) |> ignore
            backing <- nb
        store32i (toAbsolute backing + 8L + len * 4L) (int32 item) |> ignore
        store32i (toAbsolute env + 8L) (int32 (mkSmi (int32 (len + 1L)))) |> ignore
        listObj

    // ---- Tuples (`ShapeTuple`, env: fixed SlotsBlock of elements) ----
    let dinah_tuple_new (len: int64) =
        let env = heap_slots_alloc len
        dinah_make_object (mkSmi ShapeTuple) env (Val 2)

    let dinah_tuple_size (t: Val) =
        let env = load32i (toAbsolute t + 12L)
        mkSmi (load32int (toAbsolute env + 4L))

    let dinah_tuple_get (t: Val) (idx: Val) =
        let env = load32i (toAbsolute t + 12L)
        let len = int64 (load32int (toAbsolute env + 4L))
        let i = int64 (decodeSmi idx)
        if i < 0L || i >= len then Val 2
        else load32i (toAbsolute env + 8L + i * 4L)

    // ---- Insertion-ordered Maps (`ShapeMap`, env: [mkSmi count; keysSlots; valsSlots]) ----
    let dinah_map_key_eq (a: Val) (b: Val) =
        if int32 a = int32 b then true
        elif d_is_str a && d_is_str b then int32 (dinah_string_eq a b) = 5
        elif d_shape_id a = int64 ShapeSymbol && d_shape_id b = int64 ShapeSymbol then
            int32 (dinah_symbol_eq a b) = 5
        else false

    let dinah_map_new (cap: int64) =
        let actualCap = if cap < 4L then 4L else cap
        let keys = heap_slots_alloc actualCap
        let vals = heap_slots_alloc actualCap
        let env = heap_slots_alloc 3L
        let eAbs = toAbsolute env
        store32i (eAbs + 8L) (int32 (mkSmi 0)) |> ignore
        store32i (eAbs + 12L) (int32 keys) |> ignore
        store32i (eAbs + 16L) (int32 vals) |> ignore
        dinah_make_object (mkSmi ShapeMap) env (Val 2)

    let dinah_map_size (m: Val) =
        let env = load32i (toAbsolute m + 12L)
        load32i (toAbsolute env + 8L)

    let dinah_map_has (m: Val) (k: Val) =
        let env = load32i (toAbsolute m + 12L)
        let n = int64 (decodeSmi (load32i (toAbsolute env + 8L)))
        let keys = load32i (toAbsolute env + 12L)
        let mutable i = 0L
        let mutable found = false
        while i < n && not found do
            if dinah_map_key_eq (load32i (toAbsolute keys + 8L + i * 4L)) k then found <- true
            i <- i + 1L
        if found then Val 5 else Val 4

    let dinah_map_get (m: Val) (k: Val) =
        let env = load32i (toAbsolute m + 12L)
        let n = int64 (decodeSmi (load32i (toAbsolute env + 8L)))
        let keys = load32i (toAbsolute env + 12L)
        let vals = load32i (toAbsolute env + 16L)
        let mutable i = 0L
        let mutable res = Val 2
        let mutable found = false
        while i < n && not found do
            if dinah_map_key_eq (load32i (toAbsolute keys + 8L + i * 4L)) k then
                res <- load32i (toAbsolute vals + 8L + i * 4L)
                found <- true
            i <- i + 1L
        res

    let dinah_map_set (m: Val) (k: Val) (v: Val) =
        let env = load32i (toAbsolute m + 12L)
        let n = int64 (decodeSmi (load32i (toAbsolute env + 8L)))
        let mutable keys = load32i (toAbsolute env + 12L)
        let mutable vals = load32i (toAbsolute env + 16L)
        let mutable i = 0L
        let mutable found = false
        while i < n && not found do
            if dinah_map_key_eq (load32i (toAbsolute keys + 8L + i * 4L)) k then
                store32i (toAbsolute vals + 8L + i * 4L) (int32 v) |> ignore
                found <- true
            i <- i + 1L
        if not found then
            let cap = int64 (load32int (toAbsolute keys + 4L))
            if n >= cap then
                let newCap = if cap < 4L then 4L else cap * 2L
                let nk = heap_slots_alloc newCap
                let nv = heap_slots_alloc newCap
                let mutable j = 0L
                while j < n do
                    store32i (toAbsolute nk + 8L + j * 4L) (int32 (load32i (toAbsolute keys + 8L + j * 4L))) |> ignore
                    store32i (toAbsolute nv + 8L + j * 4L) (int32 (load32i (toAbsolute vals + 8L + j * 4L))) |> ignore
                    j <- j + 1L
                let eAbs = toAbsolute env
                store32i (eAbs + 12L) (int32 nk) |> ignore
                store32i (eAbs + 16L) (int32 nv) |> ignore
                keys <- nk
                vals <- nv
            store32i (toAbsolute keys + 8L + n * 4L) (int32 k) |> ignore
            store32i (toAbsolute vals + 8L + n * 4L) (int32 v) |> ignore
            store32i (toAbsolute env + 8L) (int32 (mkSmi (int32 (n + 1L)))) |> ignore
        v

    // ---- Dynamic slots & Messages ----
    let dinah_dynamic_new (initVal: Val) =
        let box = dinah_alloc_box initVal
        let env = heap_slots_alloc 1L
        store32i (toAbsolute env + 8L) (int32 box) |> ignore
        dinah_make_object (mkSmi ShapeDynamicSlot) env (Val 2)

    let dinah_message_new (nameStr: Val) (isSetter: Val) (argsList: Val) (selId: int64) =
        let env = heap_slots_alloc 4L
        let eAbs = toAbsolute env
        store32i (eAbs + 8L) (int32 nameStr) |> ignore
        store32i (eAbs + 12L) (int32 isSetter) |> ignore
        store32i (eAbs + 16L) (int32 argsList) |> ignore
        store32i (eAbs + 20L) (int32 (mkSmi (int32 selId))) |> ignore
        dinah_make_object (mkSmi ShapeMessage) env (Val 2)

    // ---- Non-local exit packets (`ShapeExitToken`, env: [mkSmi tokenId; payload]) ----
    let dinah_make_exit_packet (tokenId: int64) (payload: Val) =
        let env = heap_slots_alloc 2L
        let eAbs = toAbsolute env
        store32i (eAbs + 8L) (int32 (mkSmi (int32 tokenId))) |> ignore
        store32i (eAbs + 12L) (int32 payload) |> ignore
        dinah_make_object (mkSmi ShapeExitToken) env (Val 2)

    let dinah_is_exit_packet (v: Val) =
        if d_shape_id v = int64 ShapeExitToken then 1L else 0L

    let dinah_exit_token_id (v: Val) =
        let env = load32i (toAbsolute v + 12L)
        int64 (decodeSmi (load32i (toAbsolute env + 8L)))

    let dinah_exit_payload (v: Val) =
        let env = load32i (toAbsolute v + 12L)
        load32i (toAbsolute env + 12L)

    // ---- Heap root-slot helpers (for AOT unit provider/result passing) ----
    let dinah_bytes_backing (b: Val) =
        let env = load32i (toAbsolute b + 12L)
        load32i (toAbsolute env + 12L)

    let dinah_get_root (slot: int64) =
        let ctx = contextBase ()
        let rootBase = load64i (ctx - 80L)
        Val (int32 (load64i (rootBase + slot * 8L)))

    let dinah_set_root (slot: int64) (v: Val) =
        let ctx = contextBase ()
        let rootBase = load64i (ctx - 80L)
        store64i (rootBase + slot * 8L) (int64 (uint32 (int32 v))) |> ignore
        v

    // ---- Direct representation classifier (`types(v)`) ----
    let dinah_type_of (v: Val) =
        if d_is_smi v || d_is_bigint v then Val (int32 (Str.literal "int"))
        elif int32 v = 4 || int32 v = 5 then Val (int32 (Str.literal "bool"))
        elif int32 v = 2 || int32 v = 3 then Val (int32 (Str.literal "null"))
        elif d_is_str v then Val (int32 (Str.literal "text"))
        else
            let sid = d_shape_id v
            if sid = int64 ShapeList then Val (int32 (Str.literal "list"))
            elif sid = int64 ShapeTuple then Val (int32 (Str.literal "tuple"))
            elif sid = int64 ShapeMap then Val (int32 (Str.literal "map"))
            elif sid = int64 ShapeSymbol then Val (int32 (Str.literal "symbol"))
            elif sid = int64 ShapeBytes then Val (int32 (Str.literal "bytes"))
            else Val (int32 (Str.literal "object"))

    dinah_type_of
@>

// ============================================================================
// QuoteLang group extraction & compilation
// ============================================================================

let private extractParams (expr: Expr) : Ident list * Expr =
    let rec go acc e =
        match e with
        | Lambda(v, body) -> go (QLang.parameterIdent v :: acc) body
        | _ -> List.rev acc, e
    go [] expr

let private extractGroupDefs (expr: Expr) : (string * Expr) list =
    let rec go acc e =
        match e with
        | Let(v, (Lambda(_, _) as lam), body) -> go ((v.Name, lam) :: acc) body
        | _ -> List.rev acc
    go [] expr

let private compileQuotationGroups (quotations: Expr list) : (string * Ident * Ident list * HL.Expr) list =
    let allRawDefs = quotations |> List.collect extractGroupDefs
    let localNames = allRawDefs |> List.map fst |> Set.ofList
    let freeVars = allRawDefs |> List.map (fun (n, _) -> n, []) |> Map.ofList
    allRawDefs
    |> List.map (fun (name, lam) ->
        let pars, body = extractParams lam
        let paramEnv : QLang.TypeEnv =
            { Types = pars |> List.map (fun p -> Ident.name p, QLang.TInt64) |> Map.ofList
              VarIds = Map.empty
              NameIds = pars |> List.map (fun p -> Ident.name p, p) |> Map.ofList
              Functions = Set.empty }
        let ctx : QLang.CompileCtx =
            { TypeEnv = paramEnv
              LocalFuncs = localNames
              FuncFreeVars = freeVars }
        let stmt, _ = QLang.compileStmtWithCtxOnCompilerStack name ctx body
        let fnId = QLang.builtinNameIdent name body.Type
        name, fnId, pars, stmt)

let mutable private runtimeAssemblyRegistered = false
let ensureRegistered () =
    if not runtimeAssemblyRegistered then
        runtimeAssemblyRegistered <- true
        Js.IR.Backend.install Dinah.Pack.pack
        QLang.registerBuiltinAssembly (typeof<Js.QuoteLang.QuoteLang.QuoteBuiltinAttribute>.Assembly)
        QLang.registerBuiltinAssembly (System.Reflection.Assembly.GetExecutingAssembly())

/// Compile a HighLang expression into a LowIR.FunDef with uniform DirectCallAbi.
let compileHlToLowFunction (name: string) (pars: Ident list) (body: HL.Expr) : LowIR.FunDef =
    let fnId = Ident.genStated name Types.ValueKind.Value
    let wrapperMod : HL.Module = { Main = HL.LetRec([ (fnId, HL.Params.plain pars, None, body) ], HL.Lit(HL.LInt 0L)) }
    let cps = Pipeline.compile wrapperMod
    let lin = Linearity.linearizeProgram cps
    let low = LowerToLowIR.lowerProgram lin false true
    let contract : Types.ProgramOptimizationContract =
        { WholeProgram = false
          IsPinnedRuntimeContract = fun _ -> false
          IsPinnedFunction = fun _ -> true }
    let opt, _ = LowIROptimize.optimizeProgramWithContractAndStats contract low
    match opt.Functions with
    | [ f ] -> { f with Name = name; ThisParam = false; EnvParam = false; DirectCallAbi = false }
    | fs ->
        fs
        |> List.tryFind (fun f -> f.Name.StartsWith name)
        |> Option.defaultWith (fun () -> List.head fs)
        |> fun f -> { f with ThisParam = false; EnvParam = false; DirectCallAbi = false }

/// Compile a single quotation stage (one `LetRec` group) into `LowIR.FunDef`s.
let compileQuotationStage (quotations: Expr list) : (string * LowIR.FunDef) list * LowIR.FunDef list =
    ensureRegistered ()
    let allDefs = compileQuotationGroups quotations
    let letRecDefs =
        allDefs |> List.map (fun (_, fnId, pars, body) -> fnId, HL.Params.plain pars, None, body)
    let hlMod : HL.Module = { Main = HL.LetRec(letRecDefs, HL.Lit(HL.LInt 0L)) }
    let cps = Pipeline.compile hlMod
    let contract : Types.ProgramOptimizationContract =
        { WholeProgram = false
          IsPinnedRuntimeContract = fun _ -> false
          IsPinnedFunction = fun _ -> true }
    let lin = Linearity.linearizeProgramWithOptimizationContract contract cps
    let low = LowerToLowIR.lowerProgramWithOptimizationContract contract lin false true
    let opt, _ = LowIROptimize.optimizeProgramWithContractAndStats contract low
    let labelToName =
        allDefs |> List.map (fun (name, fnId, _, _) -> Ident.toLabel fnId, name) |> Map.ofList
    let namedFuns = ResizeArray<string * LowIR.FunDef>()
    let extraFuns = ResizeArray<LowIR.FunDef>()
    for f in opt.Functions do
        let norm = { f with ThisParam = false; EnvParam = false; DirectCallAbi = false }
        match Map.tryFind f.Name labelToName with
        | Some name ->
            namedFuns.Add(name, norm)
        | None ->
            extraFuns.Add norm
    Seq.toList namedFuns, Seq.toList extraFuns

/// Compile all standalone Dinah runtime builtins (allocators + BigIntCore + coreOperations)
/// together in one `LetRec` so all sibling calls resolve directly (zero closures).
let compileRuntimeBuiltinFunctions () : (string * LowIR.FunDef) list * LowIR.FunDef list =
    compileQuotationStage
        [ allocators
          Js.Runtime.BigIntCore.operations.Raw
          coreOperations.Raw ]

/// Compile a HighLang method body taking `(recv, env, args...)` to a direct-call `LowIR.FunDef`.
let private builtinMethod (world: Dinah.Shapes.DinahWorld) (shapeId: int) (selName: string) (isSetter: bool) (argCount: int) (liftedName: string) (makeBody: Ident -> Ident -> Ident list -> HL.Expr) =
    let recv = Ident.genStated "recv" Types.ValueKind.Value
    let env = Ident.genStated "env" Types.ValueKind.Value
    let args = List.init argCount (fun i -> Ident.genStated (sprintf "a%d" i) Types.ValueKind.Value)
    let body = makeBody recv env args
    let mDef : Dinah.Shapes.TemplateMethod =
        { SelectorId = world.InternSelector selName
          ArityFlags = encodeArity argCount false isSetter
          LiftedName = liftedName
          EntryAddr = 0L }
    let f = compileHlToLowFunction liftedName (recv :: env :: args) body
    mDef, f

let private rtCall name (args: HL.Expr list) =
    HL.SemanticBuiltin(SemanticDomains.semanticBuiltinRef SemanticDomains.DinahSemantics name, args)

/// Register & build all built-in Dinah shape method tables (int, string, bool, null,
/// list, tuple, map, symbol, dynamic slot, dyn restore, message).
let registerBuiltinShapes (world: Dinah.Shapes.DinahWorld) (makeStrLit: string -> HL.Expr) : LowIR.FunDef list =
    ensureRegistered ()
    let funs = ResizeArray<LowIR.FunDef>()
    let addShape (shapeId: int) (specs: (Dinah.Shapes.TemplateMethod * LowIR.FunDef) list) =
        let methods = specs |> List.map fst |> List.toArray
        for _, fn in specs do funs.Add fn
        ignore (world.RegisterBuiltinShape(shapeId, methods))

    // ShapeInt (with div/rem-by-zero throw)
    let binInt op builtin =
        builtinMethod world ShapeInt op false 1 (sprintf "dinah_m_int_%s" builtin) (fun r _ xs -> rtCall builtin [ HL.Var r; xs.[0] |> HL.Var ])
    let binIntDivCheck op builtin =
        builtinMethod world ShapeInt op false 1 (sprintf "dinah_m_int_%s" (if op = "//" then "idiv" else builtin)) (fun r _ xs ->
            let resId = Ident.genStated (Dinah.Util.gensym "qres") Types.ValueKind.Value
            HL.Let([ resId ], rtCall builtin [ HL.Var r; HL.Var xs.[0] ],
                HL.IfRawBool(
                    HL.Op(Types.ICmp(Types.W64, Types.Eq), [ HL.Var resId; HL.Lit(HL.LInt ValVoid) ]),
                    HL.Throw(0, [ makeStrLit "division by zero" ]),
                    HL.Var resId)))
    let unInt op builtin =
        builtinMethod world ShapeInt op false 0 (sprintf "dinah_m_int_%s" builtin) (fun r _ _ -> rtCall builtin [ HL.Var r ])
    addShape ShapeInt [
        binInt "+" "dinah_int_add"
        binInt "-" "dinah_int_sub"
        binInt "*" "dinah_int_mul"
        binIntDivCheck "/" "dinah_int_div"
        binIntDivCheck "//" "dinah_int_div"
        binIntDivCheck "%" "dinah_int_rem"
        binInt "&" "dinah_int_and"
        binInt "|" "dinah_int_or"
        binInt "^" "dinah_int_xor"
        binInt "<<" "dinah_int_shl"
        binInt ">>" "dinah_int_shr"
        binInt "==" "dinah_int_eq"
        binInt "<" "dinah_int_lt"
        binInt "<=" "dinah_int_le"
        binInt ">" "dinah_int_gt"
        binInt ">=" "dinah_int_ge"
        unInt "-" "dinah_int_neg"
        unInt "~" "dinah_int_not"
        unInt "toString" "dinah_int_to_string"
        binInt "unsigned" "dinah_int_unsigned"
        binInt "signed" "dinah_int_signed"
    ]

    // ShapeString
    addShape ShapeString [
        builtinMethod world ShapeString "+" false 1 "dinah_m_str_add" (fun r _ xs -> rtCall "dinah_string_concat" [ HL.Var r; HL.Var xs.[0] ])
        builtinMethod world ShapeString "==" false 1 "dinah_m_str_eq" (fun r _ xs -> rtCall "dinah_string_eq" [ HL.Var r; HL.Var xs.[0] ])
        builtinMethod world ShapeString "<" false 1 "dinah_m_str_lt" (fun r _ xs -> rtCall "dinah_string_lt" [ HL.Var r; HL.Var xs.[0] ])
        builtinMethod world ShapeString "<=" false 1 "dinah_m_str_le" (fun r _ xs -> rtCall "dinah_string_le" [ HL.Var r; HL.Var xs.[0] ])
        builtinMethod world ShapeString ">" false 1 "dinah_m_str_gt" (fun r _ xs -> rtCall "dinah_string_gt" [ HL.Var r; HL.Var xs.[0] ])
        builtinMethod world ShapeString ">=" false 1 "dinah_m_str_ge" (fun r _ xs -> rtCall "dinah_string_ge" [ HL.Var r; HL.Var xs.[0] ])
        builtinMethod world ShapeString "size" false 0 "dinah_m_str_size" (fun r _ _ -> rtCall "dinah_string_size" [ HL.Var r ])
        builtinMethod world ShapeString "[]" false 1 "dinah_m_str_at" (fun r _ xs -> rtCall "dinah_string_at" [ HL.Var r; HL.Var xs.[0] ])
        builtinMethod world ShapeString "codePointAt" false 1 "dinah_m_str_cp" (fun r _ xs -> rtCall "dinah_string_code_point_at" [ HL.Var r; HL.Var xs.[0] ])
        builtinMethod world ShapeString "slice" false 2 "dinah_m_str_slice" (fun r _ xs -> rtCall "dinah_string_slice" [ HL.Var r; HL.Var xs.[0]; HL.Var xs.[1] ])
        builtinMethod world ShapeString "hash" false 0 "dinah_m_str_hash" (fun r _ _ -> rtCall "dinah_string_hash" [ HL.Var r ])
        builtinMethod world ShapeString "utf8" false 0 "dinah_m_str_utf8" (fun r _ _ -> rtCall "dinah_string_utf8" [ HL.Var r ])
        builtinMethod world ShapeString "toString" false 0 "dinah_m_str_tostr" (fun r _ _ -> HL.Var r)
    ]

    // ShapeBytes
    addShape ShapeBytes [
        builtinMethod world ShapeBytes "size" false 0 "dinah_m_bytes_size" (fun r _ _ -> rtCall "dinah_bytes_size" [ HL.Var r ])
        builtinMethod world ShapeBytes "[]" false 1 "dinah_m_bytes_get" (fun r _ xs -> rtCall "dinah_bytes_get" [ HL.Var r; HL.Var xs.[0] ])
        builtinMethod world ShapeBytes "[]=" false 2 "dinah_m_bytes_set" (fun r _ xs -> rtCall "dinah_bytes_set" [ HL.Var r; HL.Var xs.[0]; HL.Var xs.[1] ])
        builtinMethod world ShapeBytes "utf8" false 0 "dinah_m_bytes_utf8" (fun r _ _ -> rtCall "dinah_bytes_utf8" [ HL.Var r ])
        builtinMethod world ShapeBytes "backing" false 0 "dinah_m_bytes_backing" (fun r _ _ -> rtCall "dinah_bytes_backing" [ HL.Var r ])
        builtinMethod world ShapeBytes "==" false 1 "dinah_m_bytes_eq" (fun r _ xs -> rtCall "dinah_eq" [ HL.Var r; HL.Var xs.[0] ])
    ]

    // ShapeBool
    addShape ShapeBool [
        builtinMethod world ShapeBool "==" false 1 "dinah_m_bool_eq" (fun r _ xs -> rtCall "dinah_eq" [ HL.Var r; HL.Var xs.[0] ])
    ]

    // ShapeNull
    addShape ShapeNull [
        builtinMethod world ShapeNull "==" false 1 "dinah_m_null_eq" (fun r _ xs -> rtCall "dinah_eq" [ HL.Var r; HL.Var xs.[0] ])
    ]

    // ShapeList
    addShape ShapeList [
        builtinMethod world ShapeList "size" false 0 "dinah_m_list_size" (fun r _ _ -> rtCall "dinah_list_size" [ HL.Var r ])
        builtinMethod world ShapeList "[]" false 1 "dinah_m_list_get" (fun r _ xs -> rtCall "dinah_list_get" [ HL.Var r; HL.Var xs.[0] ])
        builtinMethod world ShapeList "[]=" false 2 "dinah_m_list_set" (fun r _ xs -> rtCall "dinah_list_set" [ HL.Var r; HL.Var xs.[0]; HL.Var xs.[1] ])
        builtinMethod world ShapeList "push" false 1 "dinah_m_list_push" (fun r _ xs -> rtCall "dinah_list_push" [ HL.Var r; HL.Var xs.[0] ])
        builtinMethod world ShapeList "==" false 1 "dinah_m_list_eq" (fun r _ xs -> rtCall "dinah_eq" [ HL.Var r; HL.Var xs.[0] ])
    ]

    // ShapeTuple
    addShape ShapeTuple [
        builtinMethod world ShapeTuple "size" false 0 "dinah_m_tuple_size" (fun r _ _ -> rtCall "dinah_tuple_size" [ HL.Var r ])
        builtinMethod world ShapeTuple "[]" false 1 "dinah_m_tuple_get" (fun r _ xs -> rtCall "dinah_tuple_get" [ HL.Var r; HL.Var xs.[0] ])
        builtinMethod world ShapeTuple "==" false 1 "dinah_m_tuple_eq" (fun r _ xs -> rtCall "dinah_eq" [ HL.Var r; HL.Var xs.[0] ])
    ]

    // ShapeMap
    addShape ShapeMap [
        builtinMethod world ShapeMap "size" false 0 "dinah_m_map_size" (fun r _ _ -> rtCall "dinah_map_size" [ HL.Var r ])
        builtinMethod world ShapeMap "[]" false 1 "dinah_m_map_get" (fun r _ xs -> rtCall "dinah_map_get" [ HL.Var r; HL.Var xs.[0] ])
        builtinMethod world ShapeMap "[]=" false 2 "dinah_m_map_set" (fun r _ xs -> rtCall "dinah_map_set" [ HL.Var r; HL.Var xs.[0]; HL.Var xs.[1] ])
        builtinMethod world ShapeMap "has" false 1 "dinah_m_map_has" (fun r _ xs -> rtCall "dinah_map_has" [ HL.Var r; HL.Var xs.[0] ])
        builtinMethod world ShapeMap "==" false 1 "dinah_m_map_eq" (fun r _ xs -> rtCall "dinah_eq" [ HL.Var r; HL.Var xs.[0] ])
    ]

    // ShapeSymbol
    addShape ShapeSymbol [
        builtinMethod world ShapeSymbol "==" false 1 "dinah_m_sym_eq" (fun r _ xs -> rtCall "dinah_symbol_eq" [ HL.Var r; HL.Var xs.[0] ])
        builtinMethod world ShapeSymbol "hash" false 0 "dinah_m_sym_hash" (fun r _ _ -> rtCall "dinah_symbol_hash" [ HL.Var r ])
    ]

    // ShapeDynamicSlot
    addShape ShapeDynamicSlot [
        builtinMethod world ShapeDynamicSlot "get" false 0 "dinah_m_dyn_get" (fun _ env _ ->
            rtCall "dinah_unbox" [ rtCall "dinah_env_get" [ HL.Var env; HL.Lit(HL.LInt 0L) ] ])
        builtinMethod world ShapeDynamicSlot "bind" false 1 "dinah_m_dyn_bind" (fun _ env xs ->
            let boxId = Ident.genStated (Dinah.Util.gensym "dbox") Types.ValueKind.Value
            let oldId = Ident.genStated (Dinah.Util.gensym "dold") Types.ValueKind.Value
            let renvId = Ident.genStated (Dinah.Util.gensym "renv") Types.ValueKind.Value
            HL.Let([ boxId ], rtCall "dinah_env_get" [ HL.Var env; HL.Lit(HL.LInt 0L) ],
                HL.Let([ oldId ], rtCall "dinah_unbox" [ HL.Var boxId ],
                    HL.Seq(
                        rtCall "dinah_set_box" [ HL.Var boxId; HL.Var xs.[0] ],
                        HL.Let([ renvId ], rtCall "dinah_alloc_env" [ HL.Lit(HL.LInt 2L) ],
                            HL.Seq(
                                rtCall "dinah_env_set" [ HL.Var renvId; HL.Lit(HL.LInt 0L); HL.Var boxId ],
                                HL.Seq(
                                    rtCall "dinah_env_set" [ HL.Var renvId; HL.Lit(HL.LInt 1L); HL.Var oldId ],
                                    rtCall "dinah_make_object" [ HL.Lit(HL.LInt (Dinah.Layout.mkSmi32 ShapeDynRestore)); HL.Var renvId; HL.Lit(HL.LInt ValNull) ])))))))
    ]

    // ShapeDynRestore (0-arg callable restoring a saved dynamic var box)
    addShape ShapeDynRestore [
        builtinMethod world ShapeDynRestore "call" false 0 "dinah_m_dyn_restore" (fun _ env _ ->
            rtCall "dinah_set_box" [
                rtCall "dinah_env_get" [ HL.Var env; HL.Lit(HL.LInt 0L) ]
                rtCall "dinah_env_get" [ HL.Var env; HL.Lit(HL.LInt 1L) ] ])
    ]

    // ShapeMessage
    addShape ShapeMessage [
        builtinMethod world ShapeMessage "name" false 0 "dinah_m_msg_name" (fun _ env _ ->
            rtCall "dinah_env_get" [ HL.Var env; HL.Lit(HL.LInt 0L) ])
        builtinMethod world ShapeMessage "setter" false 0 "dinah_m_msg_setter" (fun _ env _ ->
            rtCall "dinah_env_get" [ HL.Var env; HL.Lit(HL.LInt 1L) ])
        builtinMethod world ShapeMessage "args" false 0 "dinah_m_msg_args" (fun _ env _ ->
            rtCall "dinah_env_get" [ HL.Var env; HL.Lit(HL.LInt 2L) ])
    ]

    Seq.toList funs
