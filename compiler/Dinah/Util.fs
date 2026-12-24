module Dinah.Util

open System.Collections.Generic

let private gate = obj()
let private symCtrs = Dictionary<string, int>()

let gensym (name: string) =
    lock gate (fun () ->
        let n = symCtrs.GetValueOrDefault(name, 0)
        symCtrs.[name] <- n + 1
        sprintf "%s-%d" name n)
