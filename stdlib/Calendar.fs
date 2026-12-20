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
