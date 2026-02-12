/// .NET F# runtime: globalThis management, global store, value display
module Js.Runtime.NetRuntime

open System
open System.Runtime.InteropServices
open Js.Value.Tagged
open Js.Object.JsObject
open Js.Runtime.Heap

// ============================================================================
// Global Object (globalThis)
// ============================================================================

/// Initialize the global object (must be called after heap is initialized)
/// Allocates a large object (256 slots) since globalThis accumulates many properties:
/// prelude globals + user top-level var declarations written via __obj_set_prop
let initGlobalThis () : int64 =
    if Js.Runtime.Context.readCtx32 (int Js.Runtime.Context.ContextOffsets.GlobalThis) = 0 then
        let heap = Js.Runtime.Heap.get()
        let numSlots = 256
        let size = objectSize numSlots  // 8 + 256*4 = 1032 bytes
        let objPtr = heap.AllocRaw(size)
        // Write uniform header: tag=2 (Object), slotCount in upper bits
        let header = 2 ||| (numSlots <<< 16)
        Marshal.WriteInt32(objPtr, header)
        initObject objPtr
        initSlots objPtr numSlots
        // Convert absolute pointer to heap offset (Val)
        let offset = int32 (int64 objPtr - int64 Js.Value.Tagged.heapBase)
        Js.Runtime.Context.writeCtx32 (int Js.Runtime.Context.ContextOffsets.GlobalThis) offset
        printfn "  globalThis allocated at offset 0x%X (%d slots)" offset numSlots
    int64 (Js.Runtime.Context.readCtx32 (int Js.Runtime.Context.ContextOffsets.GlobalThis))

/// Get the global object as heap offset (Val, ready for use in IR constants)
let getGlobalThis () : int64 =
    int64 (Js.Runtime.Context.readCtx32 (int Js.Runtime.Context.ContextOffsets.GlobalThis))

/// Set a property on globalThis (called from F# during prelude setup)
let setGlobalProperty (name: string) (value: int64) : unit =
    let globalThisOffset = Js.Runtime.Context.readCtx32 (int Js.Runtime.Context.ContextOffsets.GlobalThis)
    if globalThisOffset <> 0 then
        let objPtr = nativeint (Js.Value.Tagged.heapAbsolute globalThisOffset)
        setProperty objPtr name (JsValue.FromBits(int32 value)) |> ignore

/// Get a property from globalThis (called from F# for global lookup)
let getGlobalProperty (name: string) : int64 =
    let globalThisOffset = Js.Runtime.Context.readCtx32 (int Js.Runtime.Context.ContextOffsets.GlobalThis)
    if globalThisOffset <> 0 then
        let objPtr = nativeint (Js.Value.Tagged.heapAbsolute globalThisOffset)
        int64 (getProperty objPtr name).Bits
    else
        Tag.Undefined

// ============================================================================
// Global Store (for compiler access to prelude globals)
// ============================================================================

/// Fast map-based global store for compiler
/// Maps global name -> 64-bit tagged value
let mutable private globalStore : Map<string, int64> = Map.empty

/// Store a global value (called during prelude loading)
let setGlobal (name: string) (value: int64) : unit =
    globalStore <- Map.add name value globalStore

/// Get a global value (returns None if not found)
let tryGetGlobal (name: string) : int64 option =
    Map.tryFind name globalStore

/// Check if a global exists
let hasGlobal (name: string) : bool =
    Map.containsKey name globalStore

/// Get all global names
let getGlobalNames () : string list =
    globalStore |> Map.toList |> List.map fst

/// Register globalStore as GC managed roots.
/// Called once during init. The GC will read/update these entries during collection.
let registerGlobalStoreAsGcRoots () =
    let getter () =
        globalStore |> Map.toArray
    let setter (updated: (string * int64) array) =
        let mutable newStore = Map.empty
        for (name, value) in updated do
            newStore <- Map.add name value newStore
        globalStore <- newStore
    Js.Runtime.Gc.registerManagedRoots getter setter

// ============================================================================
// Value Display (used by Program.fs for test output)
// ============================================================================

/// Convert JsValue to display string
let rec valueToString (v: JsValue) : string =
    if v.IsDouble then
        let d = v.AsDouble
        if d = Math.Floor(d) && Math.Abs(d) < 1e15 then
            sprintf "%.0f" d
        else
            sprintf "%g" d
    elif v.IsInt32 then
        sprintf "%d" (v.ToInt32())
    elif v.IsArray then
        // JsArray format: [tag:4][length:4][elem0:4]...
        let ptr = v.ToPointer()
        let length = Marshal.ReadInt32(ptr + 4n)
        let elems = [|
            for i in 0 .. length - 1 do
                let bits = Marshal.ReadInt32(ptr + 8n + nativeint (i * 4))
                let elemValue = JsValue.FromBits(bits)
                valueToString elemValue
        |]
        String.concat "," elems
    elif v.IsFunction then
        "function"
    elif v.IsObject then
        let objRef = JsObjectRef(v.ToPointer())
        objRef.ToString()
    elif v.IsString then
        readString (v.ToPointer())
    elif v.IsNull then
        "null"
    elif v.IsUndefined then
        "undefined"
    elif v.IsBool then
        if v.ToBool() then "true" else "false"
    else
        sprintf "[unknown %08X]" v.Bits

/// console.log implementation
let consoleLog (args: JsValue[]) : JsValue =
    let output =
        args
        |> Array.map valueToString
        |> String.concat " "
    printfn "%s" output
    Undefined()
