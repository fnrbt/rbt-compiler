module Js.Runtime.HostObjectRegistry

open System
open System.Collections.Generic
open System.Runtime.CompilerServices
open Js.Runtime.HostInterop

type private CleanupSentinel(hostRef: HostRef, onFinalize: HostRef -> unit) =
    override _.Finalize() =
        onFinalize hostRef

type HostObjectRegistry<'Wrapper when 'Wrapper : not struct>() =
    let gate = obj()
    let wrappers: Dictionary<HostRef, WeakReference<'Wrapper>> = Dictionary()
    let cleanups = Dictionary<HostRef, unit -> unit>()
    let sentinels = ConditionalWeakTable<obj, CleanupSentinel>()

    let tryGetLive (hostRef: HostRef) : 'Wrapper option =
        match wrappers.TryGetValue hostRef with
        | true, weak ->
            let mutable value = Unchecked.defaultof<'Wrapper>
            if weak.TryGetTarget(&value) then
                Some value
            else
                wrappers.Remove hostRef |> ignore
                None
        | _ -> None

    let removeFinalizerFor (hostRef: HostRef) =
        match tryGetLive hostRef with
        | Some value -> sentinels.Remove(box value) |> ignore
        | None -> ()

    let registerValue (hostRef: HostRef) (value: 'Wrapper) (cleanup: (unit -> unit) option) : 'Wrapper =
        wrappers.[hostRef] <- new WeakReference<'Wrapper>(value)
        sentinels.Remove(box value) |> ignore
        sentinels.Add(box value, CleanupSentinel(hostRef, fun finalizedRef ->
            lock gate (fun () ->
                match wrappers.TryGetValue finalizedRef with
                | true, weak ->
                    let mutable live = Unchecked.defaultof<'Wrapper>
                    if not (weak.TryGetTarget(&live)) then
                        wrappers.Remove finalizedRef |> ignore
                | _ -> ()
                match cleanups.TryGetValue finalizedRef with
                | true, cleanupFn ->
                    cleanups.Remove finalizedRef |> ignore
                    cleanupFn ()
                | _ -> ())))
        match cleanup with
        | Some f -> cleanups.[hostRef] <- f
        | None -> cleanups.Remove hostRef |> ignore
        value

    member _.TryFind(hostRef: HostRef) : 'Wrapper option =
        lock gate (fun () -> tryGetLive hostRef)

    member _.GetOrAdd(hostRef: HostRef, create: unit -> 'Wrapper, ?cleanup: unit -> unit) : 'Wrapper =
        lock gate (fun () ->
            match tryGetLive hostRef with
            | Some value -> value
            | None ->
                let value = create ()
                registerValue hostRef value cleanup)

    member _.Register(hostRef: HostRef, value: 'Wrapper, ?cleanup: unit -> unit) =
        lock gate (fun () ->
            removeFinalizerFor hostRef
            registerValue hostRef value cleanup |> ignore)

    member _.Remove(hostRef: HostRef) =
        lock gate (fun () ->
            removeFinalizerFor hostRef
            wrappers.Remove hostRef |> ignore
            match cleanups.TryGetValue hostRef with
            | true, cleanup ->
                cleanups.Remove hostRef |> ignore
                cleanup ()
            | _ -> ())

    member _.Clear() =
        lock gate (fun () ->
            let refs = wrappers.Keys |> Seq.toArray
            for hostRef in refs do
                removeFinalizerFor hostRef
            wrappers.Clear()
            for cleanup in cleanups.Values do
                cleanup ()
            cleanups.Clear())

    member _.Count =
        lock gate (fun () ->
            let dead =
                wrappers
                |> Seq.choose (fun kv ->
                    let mutable value = Unchecked.defaultof<'Wrapper>
                    if kv.Value.TryGetTarget(&value) then None else Some kv.Key)
                |> Seq.toArray
            for hostRef in dead do
                wrappers.Remove hostRef |> ignore
            wrappers.Count)
