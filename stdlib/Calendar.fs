/// Proleptic Gregorian calendar, without time zone or daylight saving rules.
module Rbt.Stdlib.Calendar

type Date =
    { Year: int
      Month: int
      Day: int
      DayOfWeek: int // Sunday = 0
      Hour: int
      Minute: int
      Second: int
      Week: int // ISO 8601 week number
      DaysInMonth: int }

let private isLeap year = year % 4 = 0 && (year % 100 <> 0 || year % 400 = 0)

let private monthLength year month =
    match month with
    | 2 -> if isLeap year then 29 else 28
    | 4 | 6 | 9 | 11 -> 30
    | _ -> 31

// A week belongs to the year containing its Thursday. A year has 53
// Thursdays if it starts on Thursday, or on Wednesday in a leap year.
let private weeks year jan1 =
    if jan1 = 4 || (jan1 = 3 && isLeap year) then 53 else 52

/// Split Unix milliseconds into calendar fields. Apply any desired local
/// offset before calling. Floor division keeps pre-epoch times in [0, 24h).
let ofUnixMs (milliseconds: int64) =
    let rem = milliseconds % 86400000L
    let seconds = int ((if rem < 0L then rem + 86400000L else rem) / 1000L)
    // Day zero is Monday, 0001-01-01. Each 400-year cycle has whole weeks.
    let days = milliseconds / 86400000L + (if rem < 0L then 719161L else 719162L)
    let cycleDay = int ((days % 146097L + 146097L) % 146097L)
    let cycles = int ((days - int64 cycleDay) / 146097L)
    // The final day of a cycle or four-year interval is an extra leap day.
    let centuries = min 3 (cycleDay / 36524)
    let centuryDay = cycleDay - centuries * 36524
    let quads = centuryDay / 1461
    let quadDay = centuryDay % 1461
    let years = min 3 (quadDay / 365)
    let year = 400 * cycles + 100 * centuries + 4 * quads + years + 1
    let doy = quadDay - years * 365 + 1
    let weekday = cycleDay % 7 + 1
    let jan1 = (cycleDay - doy + 1) % 7 + 1
    let week = (doy + 10 - weekday) / 7
    let isoWeek =
        if week = 0 then
            let shift = if isLeap (year - 1) then 2 else 1
            weeks (year - 1) ((jan1 + 6 - shift) % 7 + 1)
        elif week = 53 && weeks year jan1 = 52 then 1
        else week
    let mutable month = 1
    let mutable day = doy
    let mutable length = monthLength year month
    while day > length do
        day <- day - length
        month <- month + 1
        length <- monthLength year month
    { Year = year; Month = month; Day = day; DayOfWeek = weekday % 7
      Hour = seconds / 3600; Minute = seconds / 60 % 60; Second = seconds % 60
      Week = isoWeek; DaysInMonth = length }

let private minUnixMs = -62135596800000L // 0001-01-01T00:00:00.000Z
let private maxUnixMs = 253402300799999L // 9999-12-31T23:59:59.999Z

let private shortDays = [| "Sun"; "Mon"; "Tue"; "Wed"; "Thu"; "Fri"; "Sat" |]
let private longDays = [| "Sunday"; "Monday"; "Tuesday"; "Wednesday"; "Thursday"; "Friday"; "Saturday" |]
let private shortMonths = [| "Jan"; "Feb"; "Mar"; "Apr"; "May"; "Jun"; "Jul"; "Aug"; "Sep"; "Oct"; "Nov"; "Dec" |]

/// Convert proleptic Gregorian UTC calendar fields (year 1..9999) to Unix
/// milliseconds, returning None if any field is out of range.
let toUnixMs year month day hour minute second ms =
    if year < 1 || year > 9999 || month < 1 || month > 12 then None
    elif day < 1 || day > monthLength year month then None
    elif hour < 0 || hour > 23 || minute < 0 || minute > 59 || second < 0 || second > 59 || ms < 0 || ms > 999 then None
    else
        let y = int64 (year - 1)
        let mutable doy = day
        for m = 1 to month - 1 do
            doy <- doy + monthLength year m
        let days = y * 365L + y / 4L - y / 100L + y / 400L + int64 (doy - 1) - 719162L
        let tod = (int64 hour * 3600L + int64 minute * 60L + int64 second) * 1000L + int64 ms
        Some (days * 86400000L + tod)

let private parseDigits (s: string) start count =
    if start < 0 || count <= 0 || start > s.Length - count then -1
    else
        let mutable acc = 0
        let mutable i = 0
        let mutable ok = true
        while ok && i < count do
            let d = int s.[start + i] - 48
            if d < 0 || d > 9 then ok <- false
            else acc <- acc * 10 + d
            i <- i + 1
        if ok then acc else -1

let private matchesAt (s: string) start (lit: string) =
    if start < 0 || start > s.Length - lit.Length then false
    else
        let mutable i = 0
        let mutable ok = true
        while ok && i < lit.Length do
            if s.[start + i] <> lit.[i] then ok <- false
            i <- i + 1
        ok

let private findTableIndex (table: string[]) (s: string) start =
    let mutable found = -1
    let mutable i = 0
    while found < 0 && i < table.Length do
        if matchesAt s start table.[i] then found <- i
        i <- i + 1
    found

let private findLongDay (s: string) len =
    let mutable found = -1
    let mutable i = 0
    while found < 0 && i < longDays.Length do
        let name = longDays.[i]
        if name.Length = len && matchesAt s 0 name then found <- i
        i <- i + 1
    found

let private write2 (buf: char[]) pos value =
    buf.[pos] <- char (48 + value / 10 % 10)
    buf.[pos + 1] <- char (48 + value % 10)

let private write3 (buf: char[]) pos value =
    buf.[pos] <- char (48 + value / 100 % 10)
    buf.[pos + 1] <- char (48 + value / 10 % 10)
    buf.[pos + 2] <- char (48 + value % 10)

let private write4 (buf: char[]) pos value =
    buf.[pos] <- char (48 + value / 1000 % 10)
    buf.[pos + 1] <- char (48 + value / 100 % 10)
    buf.[pos + 2] <- char (48 + value / 10 % 10)
    buf.[pos + 3] <- char (48 + value % 10)

let private writeAscii (buf: char[]) pos (lit: string) =
    for i = 0 to lit.Length - 1 do
        buf.[pos + i] <- lit.[i]

let private finalizeHttpDate dow year month day hour minute second =
    if dow < 0 || year < 0 || month < 1 || day < 0 || hour < 0 || minute < 0 || second < 0 then None
    else
        match toUnixMs year month day hour minute second 0 with
        | Some ms when (ofUnixMs ms).DayOfWeek = dow -> Some ms
        | _ -> None

/// Parse an HTTP-date per RFC 9110 §5.6.7 (IMF-fixdate, obsolete RFC 850,
/// or ANSI C asctime) into Unix milliseconds. RFC 850 two-digit years use
/// the fixed pivot 00..49 -> 2000..2049, 50..99 -> 1950..1999 (matching
/// InvariantCulture TwoDigitYearMax = 2049) with no ambient clock access.
let tryParseHttpDate (s: string) =
    if isNull s then None
    else
        let len = s.Length
        if len = 29 && s.[3] = ',' && s.[4] = ' ' then
            // IMF-fixdate: Sun, 06 Nov 1994 08:49:37 GMT
            if s.[7] <> ' ' || s.[11] <> ' ' || s.[16] <> ' ' ||
               s.[19] <> ':' || s.[22] <> ':' || s.[25] <> ' ' ||
               not (matchesAt s 26 "GMT") then None
            else
                let dow = findTableIndex shortDays s 0
                let day = parseDigits s 5 2
                let month = findTableIndex shortMonths s 8 + 1
                let year = parseDigits s 12 4
                let hour = parseDigits s 17 2
                let minute = parseDigits s 20 2
                let second = parseDigits s 23 2
                finalizeHttpDate dow year month day hour minute second
        elif len = 24 && s.[3] = ' ' then
            // ANSI C asctime: Sun Nov  6 08:49:37 1994
            if s.[7] <> ' ' || s.[10] <> ' ' || s.[13] <> ':' ||
               s.[16] <> ':' || s.[19] <> ' ' then None
            else
                let dow = findTableIndex shortDays s 0
                let month = findTableIndex shortMonths s 4 + 1
                let day = if s.[8] = ' ' then parseDigits s 9 1 else parseDigits s 8 2
                let hour = parseDigits s 11 2
                let minute = parseDigits s 14 2
                let second = parseDigits s 17 2
                let year = parseDigits s 20 4
                finalizeHttpDate dow year month day hour minute second
        else
            // Obsolete RFC 850: Sunday, 06-Nov-94 08:49:37 GMT
            let mutable comma = -1
            let mutable i = 0
            while comma < 0 && i < len && i <= 9 do
                if s.[i] = ',' then comma <- i
                i <- i + 1
            if comma < 6 || len <> comma + 24 || s.[comma + 1] <> ' ' then None
            else
                let p = comma + 2
                if s.[p + 2] <> '-' || s.[p + 6] <> '-' || s.[p + 9] <> ' ' ||
                   s.[p + 12] <> ':' || s.[p + 15] <> ':' || s.[p + 18] <> ' ' ||
                   not (matchesAt s (p + 19) "GMT") then None
                else
                    let dow = findLongDay s comma
                    let day = parseDigits s p 2
                    let month = findTableIndex shortMonths s (p + 3) + 1
                    let yy = parseDigits s (p + 7) 2
                    let year = if yy < 0 then -1 elif yy >= 50 then 1900 + yy else 2000 + yy
                    let hour = parseDigits s (p + 10) 2
                    let minute = parseDigits s (p + 13) 2
                    let second = parseDigits s (p + 16) 2
                    finalizeHttpDate dow year month day hour minute second

/// Format Unix milliseconds as an RFC 9110 IMF-fixdate string.
let formatHttpDate (milliseconds: int64) =
    let d = ofUnixMs milliseconds
    let buf = Array.zeroCreate<char> 29
    writeAscii buf 0 shortDays.[d.DayOfWeek]
    buf.[3] <- ','
    buf.[4] <- ' '
    write2 buf 5 d.Day
    buf.[7] <- ' '
    writeAscii buf 8 shortMonths.[d.Month - 1]
    buf.[11] <- ' '
    write4 buf 12 d.Year
    buf.[16] <- ' '
    write2 buf 17 d.Hour
    buf.[19] <- ':'
    write2 buf 20 d.Minute
    buf.[22] <- ':'
    write2 buf 23 d.Second
    buf.[25] <- ' '
    writeAscii buf 26 "GMT"
    System.String(buf)

/// Parse an ISO 8601 date or date-time string into Unix milliseconds.
/// Accepts YYYY-MM-DD, or date + ('T'|'t'|' ') + HH:MM[:SS[.f..fffffff]]
/// with optional 'Z'/'z' or ±HH:MM/±HHMM offset. Fractional seconds are
/// truncated to milliseconds.
let tryParseIso8601 (s: string) =
    if isNull s || s.Length < 10 then None
    elif s.[4] <> '-' || s.[7] <> '-' then None
    else
        let year = parseDigits s 0 4
        let month = parseDigits s 5 2
        let day = parseDigits s 8 2
        if year < 1 || month < 1 || day < 1 then None
        elif s.Length = 10 then toUnixMs year month day 0 0 0 0
        else
            let sep = s.[10]
            if (sep <> 'T' && sep <> 't' && sep <> ' ') || s.Length < 16 || s.[13] <> ':' then None
            else
                let hour = parseDigits s 11 2
                let minute = parseDigits s 14 2
                let mutable i = 16
                let mutable second = 0
                let mutable ms = 0
                let mutable ok = hour >= 0 && minute >= 0
                if ok && i < s.Length && s.[i] = ':' then
                    second <- parseDigits s (i + 1) 2
                    i <- i + 3
                    ok <- second >= 0
                    if ok && i < s.Length && s.[i] = '.' then
                        i <- i + 1
                        let mutable digits = 0
                        while ok && i < s.Length do
                            let d = int s.[i] - 48
                            if d >= 0 && d <= 9 then
                                if digits = 0 then ms <- d * 100
                                elif digits = 1 then ms <- ms + d * 10
                                elif digits = 2 then ms <- ms + d
                                digits <- digits + 1
                                if digits > 7 then ok <- false
                                i <- i + 1
                            else
                                ok <- false
                        // Loop exits on non-digit by setting ok <- false; restore if digits in 1..7.
                        ok <- digits >= 1 && digits <= 7
                if not ok then None
                else
                    let mutable offsetMs = 0L
                    if i < s.Length then
                        let tz = s.[i]
                        if tz = 'Z' || tz = 'z' then
                            ok <- i + 1 = s.Length
                        elif tz = '+' || tz = '-' then
                            let sign = if tz = '+' then 1L else -1L
                            let rem = s.Length - (i + 1)
                            let oh, om =
                                if rem = 5 && s.[i + 3] = ':' then
                                    parseDigits s (i + 1) 2, parseDigits s (i + 4) 2
                                elif rem = 4 then
                                    parseDigits s (i + 1) 2, parseDigits s (i + 3) 2
                                else -1, -1
                            if oh >= 0 && om >= 0 && om <= 59 && (oh < 14 || (oh = 14 && om = 0)) then
                                offsetMs <- sign * (int64 oh * 60L + int64 om) * 60000L
                            else
                                ok <- false
                        else
                            ok <- false
                    if not ok then None
                    else
                        match toUnixMs year month day hour minute second ms with
                        | Some localMs ->
                            let utcMs = localMs - offsetMs
                            if utcMs >= minUnixMs && utcMs <= maxUnixMs then Some utcMs else None
                        | None -> None

/// Format Unix milliseconds as an ISO 8601 UTC string: YYYY-MM-DDTHH:MM:SSZ
/// when milliseconds are zero, or YYYY-MM-DDTHH:MM:SS.fffZ otherwise.
let formatIso8601 (milliseconds: int64) =
    let d = ofUnixMs milliseconds
    let rem = milliseconds % 86400000L
    let dayMs = if rem < 0L then rem + 86400000L else rem
    let ms = int (dayMs % 1000L)
    let len = if ms = 0 then 20 else 24
    let buf = Array.zeroCreate<char> len
    write4 buf 0 d.Year
    buf.[4] <- '-'
    write2 buf 5 d.Month
    buf.[7] <- '-'
    write2 buf 8 d.Day
    buf.[10] <- 'T'
    write2 buf 11 d.Hour
    buf.[13] <- ':'
    write2 buf 14 d.Minute
    buf.[16] <- ':'
    write2 buf 17 d.Second
    if ms <> 0 then
        buf.[19] <- '.'
        write3 buf 20 ms
        buf.[23] <- 'Z'
    else
        buf.[19] <- 'Z'
    System.String(buf)
