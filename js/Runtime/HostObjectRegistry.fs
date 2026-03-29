module Js.Runtime.HostObjectRegistry

open System.Collections.Generic
open Js.Runtime.HostInterop

type HostObjectRegistry<'Wrapper>() =
    let wrappers = Dictionary<HostRef, 'Wrapper>()
    let cleanups = Dictionary<HostRef, unit -> unit>()

    member _.TryFind(hostRef: HostRef) =
        match wrappers.TryGetValue hostRef with
        | true, value -> Some value
        | _ -> None

    member _.GetOrAdd(hostRef: HostRef, create: unit -> 'Wrapper, ?cleanup: unit -> unit) =
        match wrappers.TryGetValue hostRef with
        | true, value -> value
        | _ ->
            let value = create ()
            wrappers.[hostRef] <- value
            match cleanup with
            | Some f -> cleanups.[hostRef] <- f
            | None -> ()
            value

    member _.Register(hostRef: HostRef, value: 'Wrapper, ?cleanup: unit -> unit) =
        wrappers.[hostRef] <- value
        match cleanup with
        | Some f -> cleanups.[hostRef] <- f
        | None -> ()

    member _.Remove(hostRef: HostRef) =
        match cleanups.TryGetValue hostRef with
        | true, cleanup ->
            cleanups.Remove hostRef |> ignore
            cleanup ()
        | _ -> ()
        wrappers.Remove hostRef |> ignore

    member _.Clear() =
        for cleanup in cleanups.Values do
            cleanup ()
        cleanups.Clear()
        wrappers.Clear()

    member _.Count = wrappers.Count

