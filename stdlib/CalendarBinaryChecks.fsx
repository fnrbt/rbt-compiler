#load "Calendar.fs"
#load "BitConverter.fs"

open System
open System.Buffers.Binary
open System.Globalization

module Cal = Rbt.Stdlib.Calendar
module Bin = Rbt.Stdlib.BitConverter

let equal label expected actual =
    if expected <> actual then failwithf "%s: expected %A, got %A" label expected actual

let inv = CultureInfo.InvariantCulture

// --- Calendar.toUnixMs & round-trip ---

let checkToUnixMs (dto: DateTimeOffset) =
    let utc = dto.ToUniversalTime()
    let expected = Some (utc.ToUnixTimeMilliseconds())
    let actual = Cal.toUnixMs utc.Year utc.Month utc.Day utc.Hour utc.Minute utc.Second utc.Millisecond
    equal (sprintf "toUnixMs %O" utc) expected actual
    match actual with
    | Some ms ->
        let d = Cal.ofUnixMs ms
        equal "round-trip year" utc.Year d.Year
        equal "round-trip month" utc.Month d.Month
        equal "round-trip day" utc.Day d.Day
        equal "round-trip dow" (int utc.DayOfWeek) d.DayOfWeek
        equal "round-trip hour" utc.Hour d.Hour
        equal "round-trip minute" utc.Minute d.Minute
        equal "round-trip second" utc.Second d.Second
    | None -> ()

// Full 400-year Gregorian cycle
let cycleStart = DateTimeOffset(1800, 1, 1, 13, 45, 59, 987, TimeSpan.Zero)
for days = 0 to 146096 do
    checkToUnixMs (cycleStart.AddDays(float days))

for dto in [
    DateTimeOffset.MinValue
    DateTimeOffset.MaxValue
    DateTimeOffset.UnixEpoch
    DateTimeOffset(1969, 12, 31, 23, 59, 59, 999, TimeSpan.Zero)
    DateTimeOffset(1969, 12, 31, 23, 59, 59, 0, TimeSpan.Zero)
    DateTimeOffset(1970, 1, 1, 0, 0, 0, 1, TimeSpan.Zero)
    DateTimeOffset(1600, 2, 29, 0, 0, 0, 0, TimeSpan.Zero)
    DateTimeOffset(2000, 2, 29, 23, 59, 59, 500, TimeSpan.Zero)
    DateTimeOffset(2400, 2, 29, 12, 0, 0, 123, TimeSpan.Zero)
    DateTimeOffset(1994, 11, 6, 8, 49, 37, 0, TimeSpan.Zero)
] do
    checkToUnixMs dto

for (label, args) in [
    "year 0", (0, 1, 1, 0, 0, 0, 0)
    "year -1", (-1, 1, 1, 0, 0, 0, 0)
    "year 10000", (10000, 1, 1, 0, 0, 0, 0)
    "month 0", (2024, 0, 1, 0, 0, 0, 0)
    "month 13", (2024, 13, 1, 0, 0, 0, 0)
    "day 0", (2024, 1, 0, 0, 0, 0, 0)
    "day 32", (2024, 1, 32, 0, 0, 0, 0)
    "Apr 31", (2024, 4, 31, 0, 0, 0, 0)
    "Feb 29 2023", (2023, 2, 29, 0, 0, 0, 0)
    "Feb 29 1900", (1900, 2, 29, 0, 0, 0, 0)
    "Feb 29 2100", (2100, 2, 29, 0, 0, 0, 0)
    "Feb 30 2024", (2024, 2, 30, 0, 0, 0, 0)
    "hour -1", (2024, 1, 1, -1, 0, 0, 0)
    "hour 24", (2024, 1, 1, 24, 0, 0, 0)
    "minute -1", (2024, 1, 1, 0, -1, 0, 0)
    "minute 60", (2024, 1, 1, 0, 60, 0, 0)
    "second -1", (2024, 1, 1, 0, 0, -1, 0)
    "second 60", (2024, 1, 1, 0, 0, 60, 0)
    "ms -1", (2024, 1, 1, 0, 0, 0, -1)
    "ms 1000", (2024, 1, 1, 0, 0, 0, 1000)
] do
    let y, mo, d, h, mi, s, ms = args
    equal ("invalid toUnixMs " + label) None (Cal.toUnixMs y mo d h mi s ms)

// --- HTTP-date formatting & parsing (RFC 9110 §5.6.7) ---

let netParseHttp (s: string) =
    if isNull s then None
    else
        let formats = [| "ddd, dd MMM yyyy HH:mm:ss 'GMT'"; "dddd, dd-MMM-yy HH:mm:ss 'GMT'"; "ddd MMM  d HH:mm:ss yyyy"; "ddd MMM dd HH:mm:ss yyyy" |]
        let mutable dto = DateTimeOffset.MinValue
        if DateTimeOffset.TryParseExact(s, formats, inv, DateTimeStyles.AssumeUniversal ||| DateTimeStyles.AdjustToUniversal, &dto) then
            Some (dto.ToUnixTimeMilliseconds())
        else None

let httpSamples = [
    DateTimeOffset(1994, 11, 6, 8, 49, 37, TimeSpan.Zero)
    DateTimeOffset.UnixEpoch
    DateTimeOffset.MinValue
    DateTimeOffset(9999, 12, 31, 23, 59, 59, TimeSpan.Zero)
    DateTimeOffset(1950, 1, 1, 0, 0, 0, TimeSpan.Zero)
    DateTimeOffset(1999, 12, 31, 23, 59, 59, TimeSpan.Zero)
    DateTimeOffset(2000, 1, 1, 0, 0, 0, TimeSpan.Zero)
    DateTimeOffset(2000, 2, 29, 12, 30, 45, TimeSpan.Zero)
    DateTimeOffset(2024, 2, 29, 23, 59, 59, TimeSpan.Zero)
    DateTimeOffset(2049, 12, 31, 23, 59, 59, TimeSpan.Zero)
    DateTimeOffset(1969, 12, 31, 23, 59, 59, TimeSpan.Zero)
    DateTimeOffset(2026, 3, 9, 5, 7, 9, TimeSpan.Zero)
    DateTimeOffset(2026, 10, 15, 18, 22, 33, TimeSpan.Zero)
]

// Cover all 12 months and all 7 weekdays
let monthSamples = [ for m in 1 .. 12 -> DateTimeOffset(2025, m, m, m, m * 2, m * 4, TimeSpan.Zero) ]
let weekSamples = [ for d in 0 .. 6 -> DateTimeOffset(2024, 1, 7 + d, 10, 20, 30, TimeSpan.Zero) ]

for dto in httpSamples @ monthSamples @ weekSamples do
    let unixMs = dto.ToUnixTimeMilliseconds()
    let formatted = Cal.formatHttpDate unixMs
    let netFormatted = dto.ToString("r", inv)
    equal (sprintf "formatHttpDate %O" dto) netFormatted formatted
    equal (sprintf "parse imf %s" formatted) (Some unixMs) (Cal.tryParseHttpDate formatted)
    equal (sprintf "parse imf vs .NET %s" formatted) (netParseHttp formatted) (Cal.tryParseHttpDate formatted)

    if dto.Year >= 1950 && dto.Year <= 2049 then
        let rfc850 = dto.ToString("dddd, dd-MMM-yy HH:mm:ss 'GMT'", inv)
        equal (sprintf "parse rfc850 %s" rfc850) (netParseHttp rfc850) (Cal.tryParseHttpDate rfc850)

    let asctime =
        if dto.Day < 10 then
            dto.ToString("ddd MMM  d HH:mm:ss yyyy", inv)
        else
            dto.ToString("ddd MMM dd HH:mm:ss yyyy", inv)
    equal (sprintf "parse asctime %s" asctime) (netParseHttp asctime) (Cal.tryParseHttpDate asctime)
    if dto.Day < 10 then
        let asctimeZero = dto.ToString("ddd MMM dd HH:mm:ss yyyy", inv)
        equal (sprintf "parse asctime 0-padded %s" asctimeZero) (netParseHttp asctimeZero) (Cal.tryParseHttpDate asctimeZero)

// Explicit RFC 9110 §5.6.7 canonical examples
let exMs = DateTimeOffset(1994, 11, 6, 8, 49, 37, TimeSpan.Zero).ToUnixTimeMilliseconds()
equal "RFC9110 format" "Sun, 06 Nov 1994 08:49:37 GMT" (Cal.formatHttpDate exMs)
equal "RFC9110 IMF" (Some exMs) (Cal.tryParseHttpDate "Sun, 06 Nov 1994 08:49:37 GMT")
equal "RFC9110 RFC850" (Some exMs) (Cal.tryParseHttpDate "Sunday, 06-Nov-94 08:49:37 GMT")
equal "RFC9110 asctime" (Some exMs) (Cal.tryParseHttpDate "Sun Nov  6 08:49:37 1994")

// Invalid HTTP dates
for bad in [
    null
    ""
    "Mon, 06 Nov 1994 08:49:37 GMT"         // wrong weekday
    "Monday, 06-Nov-94 08:49:37 GMT"        // wrong long weekday
    "Mon Nov  6 08:49:37 1994"              // wrong weekday in asctime
    "Sun, 06 Nov 1994 08:49:37 UTC"         // not GMT
    "sun, 06 Nov 1994 08:49:37 GMT"         // lowercase weekday
    "Sun, 06 nov 1994 08:49:37 GMT"         // lowercase month
    "Sun, 06 Nov 1994 08:49:37 gmt"         // lowercase GMT
    "Sun, 6 Nov 1994 08:49:37 GMT"          // single-digit day in IMF
    "Sun, 06 Nov 1994 08:49:37 GMT "        // trailing space
    " Sun, 06 Nov 1994 08:49:37 GMT"        // leading space
    "Sun, 06 Nov 1994 08:49:60 GMT"         // leap second
    "Sun, 06 Nov 1994 24:00:00 GMT"         // hour 24
    "Tue, 29 Feb 2023 00:00:00 GMT"         // non-leap Feb 29
    "Wed, 29 Feb 2023 00:00:00 GMT"         // non-leap Feb 29
    "Thu, 29 Feb 1900 00:00:00 GMT"         // century non-leap Feb 29
    "Tue, 31 Apr 2024 00:00:00 GMT"         // Apr 31
    "Sun Nov   6 08:49:37 1994"             // triple space in asctime
    "Sun Nov  0 08:49:37 1994"              // day 0 in asctime
    "Sun, 06 Nov 0000 08:49:37 GMT"         // year 0
    "Sunday, 06-Nov-94 08:49:37 UTC"        // RFC 850 not GMT
    "Sunda, 06-Nov-94 08:49:37 GMT"         // truncated long day
    "Sun, 06 Nov 1994 08:49:3"              // truncated
    "garbage"
] do
    equal (sprintf "reject http %A" bad) None (Cal.tryParseHttpDate bad)

// --- ISO 8601 formatting & parsing ---

for (ms, expected) in [
    (0L, "1970-01-01T00:00:00Z")
    (1L, "1970-01-01T00:00:00.001Z")
    (500L, "1970-01-01T00:00:00.500Z")
    (999L, "1970-01-01T00:00:00.999Z")
    (-1L, "1969-12-31T23:59:59.999Z")
    (-1000L, "1969-12-31T23:59:59Z")
    (-1001L, "1969-12-31T23:59:58.999Z")
    (DateTimeOffset.MinValue.ToUnixTimeMilliseconds(), "0001-01-01T00:00:00Z")
    (DateTimeOffset.MaxValue.ToUnixTimeMilliseconds(), "9999-12-31T23:59:59.999Z")
] do
    let actual = Cal.formatIso8601 ms
    equal (sprintf "formatIso8601 %d" ms) expected actual
    equal (sprintf "round-trip iso %s" actual) (Some ms) (Cal.tryParseIso8601 actual)

let isoValid = [
    "2024-02-29"
    "1970-01-01"
    "0001-01-01"
    "9999-12-31"
    "2024-05-01T12:34Z"
    "2024-05-01t12:34z"
    "2024-05-01 12:34+02:30"
    "2024-05-01T12:34:56"
    "2024-05-01T12:34:56Z"
    "2024-05-01t12:34:56z"
    "2024-05-01 12:34:56Z"
    "2024-05-01T12:34:56.1Z"
    "2024-05-01T12:34:56.12Z"
    "2024-05-01T12:34:56.123Z"
    "2024-05-01T12:34:56.1234Z"
    "2024-05-01T12:34:56.12345Z"
    "2024-05-01T12:34:56.123456Z"
    "2024-05-01T12:34:56.1234567Z"
    "2024-05-01T12:34:56.9876543+05:30"
    "2024-05-01T12:34:56.987-05:00"
    "2024-05-01T12:34:56+00:00"
    "2024-05-01T12:34:56-00:00"
    "2024-05-01T12:34:56+14:00"
    "2024-05-01T12:34:56-14:00"
    "2024-05-01T12:34:56+0530"
    "2024-05-01T12:34:56-0500"
    "2024-05-01T12:34:56+0000"
    "2024-05-01T12:34:56+1400"
    "2024-05-01T12:34:56-1400"
    "0001-01-01T14:00:00+14:00"
    "9999-12-31T09:59:59.999-14:00"
    "1969-12-31T23:59:59.999Z"
    "1969-12-31T18:59:59.5-05:00"
]

for s in isoValid do
    let dto = DateTimeOffset.Parse(s, inv, DateTimeStyles.AssumeUniversal ||| DateTimeStyles.AdjustToUniversal)
    equal (sprintf "tryParseIso8601 %s" s) (Some (dto.ToUnixTimeMilliseconds())) (Cal.tryParseIso8601 s)

// Pre-epoch sub-ms fractional truncation: field is truncated to 999ms before conversion, giving -1L.
equal "pre-epoch sub-ms truncation" (Some -1L) (Cal.tryParseIso8601 "1969-12-31T23:59:59.9999Z")

for bad in [
    null
    ""
    "2023-02-29"
    "1900-02-29"
    "2100-02-29"
    "2024-04-31"
    "2024-13-01"
    "2024-00-01"
    "2024-01-00"
    "0000-01-01"
    "2024/01/01"
    "2024-01-01Z"
    "2024-01-01+00:00"
    "2024-01-01T"
    "2024-01-01T1"
    "2024-01-01T24:00:00Z"
    "2024-01-01T23:60:00Z"
    "2024-01-01T23:59:60Z"
    "2024-01-01T12:34.5Z"
    "2024-01-01T12:34:56.Z"
    "2024-01-01T12:34:56."
    "2024-01-01T12:34:56.12345678Z"
    "2024-01-01T12:34:56.12345678"
    "2024-01-01T12:34:56+14:01"
    "2024-01-01T12:34:56-14:01"
    "2024-01-01T12:34:56+15:00"
    "2024-01-01T12:34:56+01:60"
    "2024-01-01T12:34:56+01"
    "2024-01-01T12:34:56ZZ"
    "2024-01-01T12:34:56Z "
    " 2024-01-01T12:34:56Z"
    "0001-01-01T00:00:00+01:00"
    "9999-12-31T23:59:59.999-01:00"
    "2024-01-01X12:34:56Z"
    "not-a-date"
] do
    equal (sprintf "reject iso %A" bad) None (Cal.tryParseIso8601 bad)

// --- BitConverter BinaryPrimitives helpers ---

let inline checkRW (label: string) size (values: 'T list) (binWrite: byte[] -> int -> int -> 'T -> unit) (binRead: byte[] -> int -> int -> 'T)
                   (myWrite: byte[] * int * 'T -> unit) (myRead: byte[] * int -> 'T) =
    for v in values do
        for offset in [0; 1; 3] do
            let len = offset + size + 3
            let expected = Array.create len 0xA5uy
            let actual = Array.create len 0xA5uy
            binWrite expected offset size v
            myWrite(actual, offset, v)
            equal (sprintf "%s write off=%d val=%A" label offset v) expected actual
            equal (sprintf "%s read off=%d val=%A" label offset v) (binRead expected offset size) (myRead(actual, offset))
    // Null and out-of-range checks
    let exType f =
        try f (); None
        with :? ArgumentException as ex -> Some (ex.GetType())
    equal (label + " read null") (Some typeof<ArgumentNullException>) (exType (fun () -> myRead(null, 0) |> ignore))
    equal (label + " write null") (Some typeof<ArgumentNullException>) (exType (fun () -> myWrite(null, 0, values.Head)))
    let buf = Array.create (size + 1) 0uy
    equal (label + " read neg") (Some typeof<ArgumentOutOfRangeException>) (exType (fun () -> myRead(buf, -1) |> ignore))
    equal (label + " read past end") (Some typeof<ArgumentOutOfRangeException>) (exType (fun () -> myRead(buf, buf.Length) |> ignore))
    equal (label + " read short") (Some typeof<ArgumentException>) (exType (fun () -> myRead(buf, 2) |> ignore))
    equal (label + " write neg") (Some typeof<ArgumentOutOfRangeException>) (exType (fun () -> myWrite(buf, -1, values.Head)))
    equal (label + " write past end") (Some typeof<ArgumentOutOfRangeException>) (exType (fun () -> myWrite(buf, buf.Length, values.Head)))
    equal (label + " write short") (Some typeof<ArgumentException>) (exType (fun () -> myWrite(buf, 2, values.Head)))

let i16s = [ 0s; 1s; -1s; 0x0102s; -0x0102s; Int16.MinValue; Int16.MaxValue ]
let u16s = [ 0us; 1us; 0x0102us; 0x8000us; 0xFFFEus; UInt16.MaxValue ]
let i32s = [ 0; 1; -1; 0x01020304; -0x01020304; 0x12345678; Int32.MinValue; Int32.MaxValue ]
let u32s = [ 0u; 1u; 0x01020304u; 0x80000000u; 0xDEADBEEFu; UInt32.MaxValue ]
let i64s = [ 0L; 1L; -1L; 0x0102030405060708L; -0x0102030405060708L; 0x00000000FFFFFFFFL; 0xFFFFFFFF00000000L; Int64.MinValue; Int64.MaxValue ]
let u64s = [ 0UL; 1UL; 0x0102030405060708UL; 0x8000000000000000UL; 0xDEADBEEFCAFEBABEUL; UInt64.MaxValue ]

checkRW "Int16LE" 2 i16s (fun b o s v -> BinaryPrimitives.WriteInt16LittleEndian(Span<byte>(b, o, s), v)) (fun b o s -> BinaryPrimitives.ReadInt16LittleEndian(ReadOnlySpan<byte>(b, o, s))) Bin.WriteInt16LittleEndian Bin.ReadInt16LittleEndian
checkRW "Int16BE" 2 i16s (fun b o s v -> BinaryPrimitives.WriteInt16BigEndian(Span<byte>(b, o, s), v)) (fun b o s -> BinaryPrimitives.ReadInt16BigEndian(ReadOnlySpan<byte>(b, o, s))) Bin.WriteInt16BigEndian Bin.ReadInt16BigEndian
checkRW "UInt16LE" 2 u16s (fun b o s v -> BinaryPrimitives.WriteUInt16LittleEndian(Span<byte>(b, o, s), v)) (fun b o s -> BinaryPrimitives.ReadUInt16LittleEndian(ReadOnlySpan<byte>(b, o, s))) Bin.WriteUInt16LittleEndian Bin.ReadUInt16LittleEndian
checkRW "UInt16BE" 2 u16s (fun b o s v -> BinaryPrimitives.WriteUInt16BigEndian(Span<byte>(b, o, s), v)) (fun b o s -> BinaryPrimitives.ReadUInt16BigEndian(ReadOnlySpan<byte>(b, o, s))) Bin.WriteUInt16BigEndian Bin.ReadUInt16BigEndian

checkRW "Int32LE" 4 i32s (fun b o s v -> BinaryPrimitives.WriteInt32LittleEndian(Span<byte>(b, o, s), v)) (fun b o s -> BinaryPrimitives.ReadInt32LittleEndian(ReadOnlySpan<byte>(b, o, s))) Bin.WriteInt32LittleEndian Bin.ReadInt32LittleEndian
checkRW "Int32BE" 4 i32s (fun b o s v -> BinaryPrimitives.WriteInt32BigEndian(Span<byte>(b, o, s), v)) (fun b o s -> BinaryPrimitives.ReadInt32BigEndian(ReadOnlySpan<byte>(b, o, s))) Bin.WriteInt32BigEndian Bin.ReadInt32BigEndian
checkRW "UInt32LE" 4 u32s (fun b o s v -> BinaryPrimitives.WriteUInt32LittleEndian(Span<byte>(b, o, s), v)) (fun b o s -> BinaryPrimitives.ReadUInt32LittleEndian(ReadOnlySpan<byte>(b, o, s))) Bin.WriteUInt32LittleEndian Bin.ReadUInt32LittleEndian
checkRW "UInt32BE" 4 u32s (fun b o s v -> BinaryPrimitives.WriteUInt32BigEndian(Span<byte>(b, o, s), v)) (fun b o s -> BinaryPrimitives.ReadUInt32BigEndian(ReadOnlySpan<byte>(b, o, s))) Bin.WriteUInt32BigEndian Bin.ReadUInt32BigEndian

checkRW "Int64LE" 8 i64s (fun b o s v -> BinaryPrimitives.WriteInt64LittleEndian(Span<byte>(b, o, s), v)) (fun b o s -> BinaryPrimitives.ReadInt64LittleEndian(ReadOnlySpan<byte>(b, o, s))) Bin.WriteInt64LittleEndian Bin.ReadInt64LittleEndian
checkRW "Int64BE" 8 i64s (fun b o s v -> BinaryPrimitives.WriteInt64BigEndian(Span<byte>(b, o, s), v)) (fun b o s -> BinaryPrimitives.ReadInt64BigEndian(ReadOnlySpan<byte>(b, o, s))) Bin.WriteInt64BigEndian Bin.ReadInt64BigEndian
checkRW "UInt64LE" 8 u64s (fun b o s v -> BinaryPrimitives.WriteUInt64LittleEndian(Span<byte>(b, o, s), v)) (fun b o s -> BinaryPrimitives.ReadUInt64LittleEndian(ReadOnlySpan<byte>(b, o, s))) Bin.WriteUInt64LittleEndian Bin.ReadUInt64LittleEndian
checkRW "UInt64BE" 8 u64s (fun b o s v -> BinaryPrimitives.WriteUInt64BigEndian(Span<byte>(b, o, s), v)) (fun b o s -> BinaryPrimitives.ReadUInt64BigEndian(ReadOnlySpan<byte>(b, o, s))) Bin.WriteUInt64BigEndian Bin.ReadUInt64BigEndian

printfn "PASS: Calendar (toUnixMs, HTTP-date, ISO 8601) and BitConverter (BinaryPrimitives) against .NET"
