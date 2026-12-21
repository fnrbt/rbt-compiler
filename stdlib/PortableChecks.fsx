#load "Calendar.fs"
#load "Collections.fs"
#load "Trig.fs"

open System
module Portable = Rbt.Stdlib.Trig

let checkDate (time: DateTimeOffset) =
    let actual = Rbt.Stdlib.Calendar.ofUnixMs (time.ToUnixTimeMilliseconds())
    let expected : Rbt.Stdlib.Calendar.Date =
        { Year = time.Year; Month = time.Month; Day = time.Day; DayOfWeek = int time.DayOfWeek
          Hour = time.Hour; Minute = time.Minute; Second = time.Second
          Week = Globalization.ISOWeek.GetWeekOfYear time.UtcDateTime
          DaysInMonth = DateTime.DaysInMonth(time.Year, time.Month) }
    if actual <> expected then failwithf "calendar %O: %A vs %A" time actual expected

// All year boundaries, century exceptions and weekdays in a Gregorian cycle.
let start = DateTimeOffset(1800, 1, 1, 23, 59, 59, 999, TimeSpan.Zero)
for days = 0 to 146096 do checkDate (start.AddDays(float days))
for date in [DateTimeOffset.MinValue; DateTimeOffset.MaxValue; DateTimeOffset.UnixEpoch] do checkDate date

let near x expected actual =
    if not (expected = actual || (Double.IsNaN expected && Double.IsNaN actual) ||
            abs (expected - actual) <= 2e-15) then
        failwithf "at %.17g: expected %.17g, got %.17g" x expected actual

let checkAngle x =
    near x (sin x) (Portable.sin x)
    near x (cos x) (Portable.cos x)
    near x (acos x) (Portable.acos x)

let axes = [-infinity; -1.0; -0.0; 0.0; 1.0; infinity; nan]
for x in axes do
    checkAngle x
    for y in axes do
        let angle = Portable.atan2 y x
        near x (atan2 y x) angle
        if angle = 0.0 && Double.IsNegative angle <> Double.IsNegative (atan2 y x) then
            failwithf "atan2 %g %g lost signed zero" y x
for i = -2048 to 2048 do
    let t = float i / 2048.0
    checkAngle t
    checkAngle (float i * Math.PI / 2.0)
    near t (atan2 t -0.3) (Portable.atan2 t -0.3)
    near t (atan2 -0.3 t) (Portable.atan2 -0.3 t)
for exponent = 18 to 1023 do checkAngle (Math.ScaleB(1.431, exponent))
checkAngle Double.MaxValue
for i = 0 to 4096 do
    let x = float i / 4096.0
    for y in [0.0; 0.5; 1.0 / 2.4; 2.4; 30.0] do
        near x (Math.Pow(x, y)) (Portable.pow x y)

for items in [[]; [1]; [3; 1; 1; 2]] do
    if Rbt.Stdlib.List.pairwise items <> List.pairwise items then failwith "non-adjacent pair"
    let first find =
        try Some (find ((=) 1) items)
        with :? System.Collections.Generic.KeyNotFoundException -> None
    if first Rbt.Stdlib.List.findIndex <> first List.findIndex then failwith "incorrect first hit"
let longList = List.init 100000 id
if Rbt.Stdlib.List.last longList <> List.last longList then failwith "incorrect final element"

for n in [0; 1; 2; 15; 16; 17; 241] do
    let buffer = ResizeArray<float * int>()
    for i = 0 to n - 1 do
        let x = if i % 13 = 0 then nan else float ((19 * i) % 31)
        buffer.Add (x, i)
    let original = buffer.ToArray()
    Rbt.Stdlib.ResizeArray.sortInPlaceBy fst buffer
    let expected = original |> Array.map fst |> Array.sort
    for i = 0 to n - 1 do
        let x, index = buffer.[i]
        near x expected.[i] x
        near x (fst original.[index]) x
    if (buffer |> Seq.map snd |> Seq.sort |> Seq.toArray) <> Array.init n id then
        failwith "sort discarded a payload"
    let pixels = Array.create (n + 2) 255u
    Rbt.Stdlib.Array.fill pixels 1 n 0u
    if pixels <> Array.init (n + 2) (fun i -> if i = 0 || i = n + 1 then 255u else 0u) then
        failwith "fill crossed a scanline boundary"

printfn "PASS: calendar, trig, power and collections against .NET"
