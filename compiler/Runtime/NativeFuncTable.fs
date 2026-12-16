/// A function table for hosts other than the JS engine.
///
/// Closure calls load their target from a table of code addresses: a closure stores a Smi slot
/// index, and the call reads `[funcTableBaseAddr + index * 8]` (LowerToLowIR, `LInternalClosureCall`
/// and `LJsClosureCall`). The JS engine supplies its own process-wide table (js/Runtime/FuncTable.fs)
/// through the `LowerToLowIR.funcTable*` hooks. A host without the JS runtime (an in-process native
/// runner such as `SemispaceRuntime`, or a test) uses this one instead: install its hooks around
/// lowering, then patch the slots with the code addresses once the code is placed.
///
/// The table has a fixed capacity and lives in unmanaged memory, so its address can be embedded in
/// the generated code. Unlike the JS table it is not a 4 GiB reservation, so a garbage index read is
/// not guaranteed to land in zeroed memory: only call through it from code this table was patched for.
module Js.Runtime.NativeFuncTable

#nowarn "9"

open System
open System.Runtime.InteropServices
open Microsoft.FSharp.NativeInterop
open Js.IR

type NativeFuncTable(capacity: int) =
    do if capacity <= 0 then invalidArg (nameof capacity) "capacity must be positive"
    let bytes = unativeint capacity * 8un
    let mem = NativeMemory.AllocZeroed(bytes)
    let mutable count = 0
    let mutable disposed = false

    /// Address of slot 0, as embedded in lowered closure calls.
    member _.BaseAddress : int64 = int64 (NativePtr.toNativeInt (NativePtr.ofVoidPtr<byte> mem))

    /// Slots handed out so far.
    member _.Count = count

    member _.Capacity = capacity

    /// Reserve the next slot, holding `codeAddr` (0 for a slot patched later); returns its index.
    member this.Register(codeAddr: int64) : int =
        if count >= capacity then
            failwithf "NativeFuncTable exhausted: %d slots" capacity
        let idx = count
        count <- count + 1
        this.Patch(idx, codeAddr)
        idx

    /// Set slot `idx` to `codeAddr`.
    member this.Patch(idx: int, codeAddr: int64) =
        if idx < 0 || idx >= count then
            failwithf "NativeFuncTable: slot %d out of range (%d used)" idx count
        Marshal.WriteInt64(nativeint this.BaseAddress + nativeint (idx * 8), codeAddr)

    /// Code address in slot `idx`.
    member this.Read(idx: int) : int64 =
        Marshal.ReadInt64(nativeint this.BaseAddress + nativeint (idx * 8))

    interface IDisposable with
        member _.Dispose() =
            if not disposed then
                disposed <- true
                NativeMemory.Free(mem)

/// Run `lower` with `table` installed as LowerToLowIR's function table; the previous hooks are
/// restored afterwards, also on failure.
let withLoweringHooks (table: NativeFuncTable) (lower: unit -> 'T) : 'T =
    let savedBase = LowerToLowIR.funcTableBaseAddr
    let savedRegister = LowerToLowIR.funcTableRegister
    let savedPatch = LowerToLowIR.funcTablePatch
    LowerToLowIR.funcTableBaseAddr <- table.BaseAddress
    LowerToLowIR.funcTableRegister <- fun addr -> table.Register addr
    LowerToLowIR.funcTablePatch <- fun idx addr -> table.Patch(idx, addr)
    try lower ()
    finally
        LowerToLowIR.funcTableBaseAddr <- savedBase
        LowerToLowIR.funcTableRegister <- savedRegister
        LowerToLowIR.funcTablePatch <- savedPatch

/// After the code of the most recent lowering is placed at `codeBase`, write each function's
/// address (from the code's `labels`) into the slot that lowering reserved for it. Returns the
/// number of slots patched; fails on a reserved slot whose function has no label.
let patchFromLabels (table: NativeFuncTable) (codeBase: int64) (labels: Map<string, int>) : int =
    let mutable patched = 0
    for KeyValue(funcName, idx) in LowerToLowIR.getLinearityFuncTableIndices () do
        match Map.tryFind funcName labels with
        | Some offset ->
            table.Patch(idx, codeBase + int64 offset)
            patched <- patched + 1
        | None -> failwithf "NativeFuncTable: function '%s' (slot %d) has no code label" funcName idx
    patched
