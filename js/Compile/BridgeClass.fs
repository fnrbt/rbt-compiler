/// Helpers for process-local native function closures.
/// The class/prototype wrapper surface that used to live here has been removed;
/// runtime object/class construction should go through QuoteLang/JIT-owned
/// definitions instead.
module Js.Compile.BridgeClass

open System
open System.Runtime.InteropServices
open Js.Value.Tagged
open Js.Runtime

/// Sync the host Heap object's FreePtr from the context's AllocPtr.
/// The JIT bumps R12 (AllocPtr) directly without updating the host Heap object.
/// Must be called BEFORE any F# heap allocation inside a JIT builtin handler.
let syncHeapFromContext () : unit =
    let jitAllocPtr = Marshal.ReadInt64(Context.contextPtr)
    if jitAllocPtr > 0L then
        let heap = Heap.get()
        heap.SyncWithJitAllocPtr(nativeint jitAllocPtr)

/// Sync the context's AllocPtr with the Heap's current free pointer.
/// Must be called after F# heap allocations (createObject, createFunctionFromIndex, etc.)
/// that occur inside a JIT builtin, BEFORE returning to JIT code that might allocate.
let syncAllocPtr () : unit =
    let heap = Heap.get()
    let freePtr = heap.FreePtr()
    Marshal.WriteInt64(Context.contextPtr, int64 freePtr)

/// Create a function value from a FuncTable index.
/// Allocates a closure on heap: [tag=3][magic=0x43][gcSlotCount=4][funcIdx:SMI][companion=undefined][name=undefined][callMeta]
/// Returns compressed heap offset.
let createFunctionFromIndex (funcTableIdx: int) : int32 =
    syncHeapFromContext()
    let heap = Heap.get()
    // Native bridge functions do not take a closure/env argument. Store the
    // same call metadata used by lowered QuoteLang closures so fn_apply builds
    // a normal JsCall frame: [this, argc, arg0...].
    let ptr = heap.AllocRaw(24)
    let gcSlotCount = 4
    let header = 3 ||| (0x43 <<< 8) ||| (gcSlotCount <<< 16)
    Marshal.WriteInt32(ptr, header)
    // FuncIdx as SMI at offset 4: (idx << 3) | 1
    let smi = (funcTableIdx <<< 3) ||| 1
    Marshal.WriteInt32(ptr + 4n, smi)
    // Companion = undefined (0x03) at offset 8
    Marshal.WriteInt32(ptr + 8n, int32 jsUndefined)
    // Name = undefined; call metadata = negative Smi payload(length=0, hasEnv=false).
    Marshal.WriteInt32(ptr + 12n, int32 jsUndefined)
    Marshal.WriteInt32(ptr + 16n, -7)
    Marshal.WriteInt32(ptr + 20n, 0)
    // Return compressed pointer
    let offset = int32 (int64 ptr - int64 heapBase)
    syncAllocPtr()
    offset

/// Create a function value by registering a code address in FuncTable.
/// Returns compressed heap offset.
let createFunction (codeAddr: int64) : int32 =
    let idx = FuncTable.register codeAddr
    createFunctionFromIndex idx
