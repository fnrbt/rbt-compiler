#load "Text.fs"

open Rbt.Stdlib
open System

let check expected actual =
    if expected <> actual then failwithf "expected %A, got %A" expected actual

for text in [""; "0"; "0012"; "2147483647"; "2147483648"; "3000000000"; "9000000000000"; "-1"; " 7"; "+2"; "7."; "2\n"] do
    let ok, n = Int32.TryParse(text, Globalization.NumberStyles.None, Globalization.CultureInfo.InvariantCulture)
    check (if ok then Some n else None) (Text.tryDecimal text)

for source in [""; "aaaaabaaa"; "ababa"; "\nabcABC\na"; "abcababcababcabd"] do
    for value in [""; "a"; "aaa"; "ab"; "aba"; "A"; "\na"; "abcababcabd"] do
        let pattern = Text.literal value
        for first = 0 to source.Length do
            for limit = first to source.Length do
                let slice = source.Substring(first, limit - first)
                let absolute n = if n < 0 then -1 else first + n
                let read i =
                    if i < first || i >= limit then failwithf "read outside [%d,%d)" first limit
                    source.[i]
                check (absolute (slice.IndexOf(value, StringComparison.Ordinal))) (Text.indexOf pattern read first limit)
                check (absolute (slice.LastIndexOf(value, StringComparison.Ordinal))) (Text.lastIndexOf pattern read first limit)

printfn "PASS: portable indexed search and decimal parsing against .NET"
