/// Managed/JIT boundary primitives.
///
/// This module is the only supported shape for new managed/JIT interaction:
/// values crossing the boundary are primitives, opaque handles, or references
/// to refcounted shared buffers. JS tagged values and JIT heap pointers do not
/// belong in this API.
module Js.Runtime.ManagedBoundary

open System
open System.Collections.Concurrent
open System.Collections.Generic
open System.Threading

[<Struct>]
type ObjectHandle =
    val Raw: int
    new(raw: int) = { Raw = raw }
    member x.IsNull = x.Raw = 0

[<Struct>]
type SharedBufferHandle =
    val Raw: int
    new(raw: int) = { Raw = raw }
    member x.IsNull = x.Raw = 0

type BoundaryPrimitive =
    | PUnit
    | PBool of bool
    | PInt32 of int
    | PInt64 of int64
    | PFloat64 of double
    | PObject of ObjectHandle
    | PBuffer of SharedBufferHandle

module HandleEncoding =
    [<Literal>]
    let SlotBits = 18

    [<Literal>]
    let SlotMask = (1 <<< SlotBits) - 1

    [<Literal>]
    let MaxGeneration = 1023

    let encode (slot: int) (generation: int) =
        if slot <= 0 || slot > SlotMask then invalidArg (nameof slot) "Handle slot out of range"
        if generation <= 0 || generation > MaxGeneration then invalidArg (nameof generation) "Handle generation out of range"
        (generation <<< SlotBits) ||| slot

    let decode (raw: int) =
        if raw <= 0 then struct (0, 0)
        else struct (raw &&& SlotMask, raw >>> SlotBits)

    let nextGeneration generation =
        if generation >= MaxGeneration then 1 else generation + 1

type private HandleEntry<'T> = {
    mutable Value: 'T option
    mutable Generation: int
    mutable RefCount: int
}

/// Generation-checked refcounted handle table.
///
/// The raw handle is intentionally an int so it can travel through existing
/// ring payloads and managed callbacks as a primitive. The slot/generation
/// split prevents stale handles from resolving after release/reuse.
type HandleTable<'T>() =
    let syncRoot = obj()
    let entries = Dictionary<int, HandleEntry<'T>>()
    let freeSlots = Stack<int>()
    let mutable nextSlot = 1

    let allocateSlot () =
        if freeSlots.Count > 0 then
            freeSlots.Pop()
        else
            if nextSlot > HandleEncoding.SlotMask then
                failwith "Boundary handle table exhausted"
            let slot = nextSlot
            nextSlot <- nextSlot + 1
            entries.[slot] <- { Value = None; Generation = 1; RefCount = 0 }
            slot

    member _.Allocate(value: 'T) : ObjectHandle =
        lock syncRoot (fun () ->
            let slot = allocateSlot ()
            let entry = entries.[slot]
            entry.Value <- Some value
            entry.RefCount <- 1
            ObjectHandle(HandleEncoding.encode slot entry.Generation))

    member _.TryGet(handle: ObjectHandle) : 'T option =
        lock syncRoot (fun () ->
            let struct (slot, generation) = HandleEncoding.decode handle.Raw
            match entries.TryGetValue(slot) with
            | true, entry when entry.Generation = generation && entry.RefCount > 0 -> entry.Value
            | _ -> None)

    member _.TryAddRef(handle: ObjectHandle) : bool =
        lock syncRoot (fun () ->
            let struct (slot, generation) = HandleEncoding.decode handle.Raw
            match entries.TryGetValue(slot) with
            | true, entry when entry.Generation = generation && entry.RefCount > 0 && entry.Value.IsSome ->
                entry.RefCount <- entry.RefCount + 1
                true
            | _ -> false)

    member _.Release(handle: ObjectHandle) : bool =
        lock syncRoot (fun () ->
            let struct (slot, generation) = HandleEncoding.decode handle.Raw
            match entries.TryGetValue(slot) with
            | true, entry when entry.Generation = generation && entry.RefCount > 0 ->
                entry.RefCount <- entry.RefCount - 1
                if entry.RefCount <= 0 then
                    entry.Value <- None
                    entry.Generation <- HandleEncoding.nextGeneration entry.Generation
                    freeSlots.Push(slot)
                true
            | _ -> false)

type private SharedBufferEntry = {
    Bytes: byte[]
    mutable RefCount: int
}

let private sharedBuffers = ConcurrentDictionary<int, SharedBufferEntry>()
let mutable private nextSharedBufferId = 0

let createSharedBuffer (bytes: byte[]) : SharedBufferHandle =
    let id = Interlocked.Increment(&nextSharedBufferId)
    sharedBuffers.[id] <- { Bytes = Array.copy bytes; RefCount = 1 }
    SharedBufferHandle(id)

let createOwnedSharedBuffer (bytes: byte[]) : SharedBufferHandle =
    let id = Interlocked.Increment(&nextSharedBufferId)
    sharedBuffers.[id] <- { Bytes = bytes; RefCount = 1 }
    SharedBufferHandle(id)

let addSharedBufferRef (handle: SharedBufferHandle) : bool =
    match sharedBuffers.TryGetValue(handle.Raw) with
    | true, entry ->
        Interlocked.Increment(&entry.RefCount) |> ignore
        true
    | false, _ -> false

let releaseSharedBuffer (handle: SharedBufferHandle) : bool =
    match sharedBuffers.TryGetValue(handle.Raw) with
    | true, entry ->
        if Interlocked.Decrement(&entry.RefCount) <= 0 then
            let mutable removed = Unchecked.defaultof<SharedBufferEntry>
            sharedBuffers.TryRemove(handle.Raw, &removed) |> ignore
        true
    | false, _ -> false

let readSharedBuffer (handle: SharedBufferHandle) : byte[] option =
    match sharedBuffers.TryGetValue(handle.Raw) with
    | true, entry -> Some(Array.copy entry.Bytes)
    | false, _ -> None

type ManagedCallbackKind =
    | RingBufferMessage
    | PrimitiveCallback
    | LegacyRawJsValueCompatibility
    | LegacyManagedToJitCompatibility

type ManagedCallbackRegistration = {
    Id: int
    Name: string
    Kind: ManagedCallbackKind
    Arity: int
}

let private callbackRegistrations = ConcurrentDictionary<int, ManagedCallbackRegistration>()
let mutable private nextCallbackId = 0

let private envEnabled name =
    match Environment.GetEnvironmentVariable(name) with
    | null | "" | "0" | "false" | "False" | "FALSE" -> false
    | _ -> true

let strictBoundaryEnabled () =
    envEnabled "JS_MANAGED_BOUNDARY_STRICT" || envEnabled "JS_BOUNDARY_STRICT"

let traceBoundaryEnabled () =
    envEnabled "JS_MANAGED_BOUNDARY_TRACE" || envEnabled "JS_BOUNDARY_TRACE"

let private isLegacy = function
    | LegacyRawJsValueCompatibility
    | LegacyManagedToJitCompatibility -> true
    | _ -> false

let registerManagedCallbackSurface (name: string) (kind: ManagedCallbackKind) (arity: int) =
    if isLegacy kind && strictBoundaryEnabled() then
        failwithf "Unsafe managed/JIT boundary callback registered: %s (%A)" name kind
    if traceBoundaryEnabled() then
        eprintfn "[managed-boundary] register %s kind=%A arity=%d" name kind arity
    let id = Interlocked.Increment(&nextCallbackId)
    let registration = { Id = id; Name = name; Kind = kind; Arity = arity }
    callbackRegistrations.[id] <- registration
    registration

let recordLegacyRawJsValueUse (site: string) =
    if strictBoundaryEnabled() then
        failwithf "Unsafe raw JS value crossed managed boundary at %s" site
    if traceBoundaryEnabled() then
        eprintfn "[managed-boundary] legacy raw JS value at %s" site

let recordLegacyManagedToJitUse (site: string) =
    if strictBoundaryEnabled() then
        failwithf "Unsafe managed-to-JIT re-entry at %s" site
    if traceBoundaryEnabled() then
        eprintfn "[managed-boundary] legacy managed-to-JIT at %s" site

let registrationsSnapshot () =
    callbackRegistrations.Values |> Seq.toArray
