/// Portable ordinal operations on strings and indexed text (including ropes).
module Rbt.Stdlib.Text

/// Non-negative Int32, with ASCII digits only. No signs or whitespace.
let tryDecimal (text: string) =
    let mutable value = 0
    let mutable valid = text.Length > 0
    let mutable i = 0
    while valid && i < text.Length do
        let d = int text.[i] - 48
        valid <- d >= 0 && d <= 9 && value <= (2147483647 - d) / 10
        if valid then value <- value * 10 + d
        i <- i + 1
    if valid then Some value else None

// Prefix lengths for Knuth-Morris-Pratt. The table depends only on the
// literal; callers can reuse it across searches and edits of the source.
type Literal = private { Value: string; Prefix: int[] }

let private advance pattern matched c =
    let mutable n = matched
    while n > 0 && pattern.Value.[n] <> c do n <- pattern.Prefix.[n - 1]
    if pattern.Value.[n] = c then n + 1 else n

let literal (value: string) =
    let pattern = { Value = value; Prefix = Array.zeroCreate<int> value.Length }
    for i = 1 to value.Length - 1 do
        pattern.Prefix.[i] <- advance pattern pattern.Prefix.[i - 1] value.[i]
    pattern

/// Search [first, limit), reading each source character at most once.
/// Return the absolute match index or -1. An empty literal matches at
/// the corresponding boundary. Reverse search includes overlapping hits.
let private search last pattern (read: int -> char) first limit =
    let size = pattern.Value.Length
    if first < 0 || limit < first || size > limit - first then -1
    elif size = 0 then (if last then limit else first)
    else
        let mutable found = -1
        let mutable matched = 0
        let mutable i = first
        while i < limit && (last || found < 0) do
            matched <- advance pattern matched (read i)
            i <- i + 1
            if matched = size then
                found <- i - size
                matched <- pattern.Prefix.[matched - 1]
        found

let indexOf pattern read first limit = search false pattern read first limit
let lastIndexOf pattern read first limit = search true pattern read first limit
