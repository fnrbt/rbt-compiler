/// An in-process host for native heaps (Js.Runtime.NativeHostLayout): allocates heap windows,
/// initialises their RuntimeContext and native host block the way the native runtime does,
/// compiles a program together with the native-host stubs into one JIT, and runs its `<main>`
/// on one of the heaps. Used by tests, and by any .NET embedder that wants several small heaps
/// with the native collector instead of SemispaceRuntime's managed one.
module Js.NativeHostBackend.NativeHeapHost

#nowarn "9"

open System
open System.Runtime.InteropServices
open Microsoft.FSharp.NativeInterop
open Js.IR
open Js.IR.Types
open Js.IR.CompileTarget
open Js.IR.JitConvention
open Js.Runtime.NativeHostLayout

let inline private rd (addr: int64) = Marshal.ReadInt64(nativeint addr)
let inline private wr (addr: int64) (v: int64) = Marshal.WriteInt64(nativeint addr, v)

/// Write the RuntimeContext and native host block of a freshly laid-out window. Tables live
/// outside the window (`cleanerBase` with room for `cleanerCap` entries, `firedBase` for
/// `cleanerCap` words, `rootBase` for `rootCount` words); all memory must be zeroed.
let initWindow (w: NativeHeapWindow) (cleanerBase: int64) (firedBase: int64) (cleanerCap: int) (rootBase: int64) (rootCount: int) =
    let ctx f v = wr (w.Context + int64 f) v
    ctx Context.AllocPtr w.SpaceA
    ctx Context.AllocEnd (w.SpaceA + w.SemispaceBytes)
    ctx Context.HeapBase w.HeapBase
    ctx Context.YoungFromBase w.SpaceA
    ctx Context.YoungToBase w.SpaceB
    ctx Context.YoungSize w.SemispaceBytes
    ctx Context.YoungLimit (w.End - w.HeapBase)
    let host f v = wr (w.Context + int64 f) v
    host NativeHost.Magic NativeHost.MagicValue
    host NativeHost.CleanerBase cleanerBase
    host NativeHost.CleanerCap (int64 cleanerCap)
    host NativeHost.FiredBase firedBase
    host NativeHost.RootBase rootBase
    host NativeHost.RootCount (int64 rootCount)
    host NativeHost.PermStart w.PermStart
    host NativeHost.PermEnd w.PermEnd

/// One heap window in unmanaged memory, with its tables.
type NativeHeap(semispaceBytes: int, ?permBytes: int, ?cleanerCap: int, ?rootCount: int) =
    let perm = defaultArg permBytes 0
    let cap = defaultArg cleanerCap 64
    let roots = defaultArg rootCount 16
    let total = NativeHeapWindow.totalBytes 4096L (int64 perm) (int64 semispaceBytes)
    let tablesBytes = cap * NativeHost.CleanerEntrySize + cap * 8 + roots * 8
    let mem = NativeMemory.AlignedAlloc(unativeint (total + int64 tablesBytes), 4096un)
    let start = int64 (NativePtr.toNativeInt (NativePtr.ofVoidPtr<byte> mem))
    do NativeMemory.Clear(mem, unativeint (total + int64 tablesBytes))
    let window = NativeHeapWindow.layout start 4096L (int64 perm) (int64 semispaceBytes)
    let cleanerBase = start + total
    let firedBase = cleanerBase + int64 (cap * NativeHost.CleanerEntrySize)
    let rootBase = firedBase + int64 (cap * 8)
    do initWindow window cleanerBase firedBase cap rootBase roots
    let mutable disposed = false

    member _.Window = window
    member _.Context = window.Context
    member _.HeapBase = window.HeapBase
    member _.Read(field: int) = rd (window.Context + int64 field)
    member _.Write(field: int, v: int64) = wr (window.Context + int64 field) v
    member this.GcCount = this.Read NativeHost.GcCount
    member this.CleanerCount = int (this.Read NativeHost.CleanerCount)
    /// The cookies of cleaner entries whose object died, oldest first (not drained).
    member this.Fired =
        [ for i in 0 .. int (this.Read NativeHost.FiredCount) - 1 -> rd (firedBase + int64 (i * 8)) ]
    member this.Root(i: int) = rd (rootBase + int64 (i * 8))
    /// Bytes allocated in the current semispace.
    member this.Used = this.Read Context.AllocPtr - this.Read Context.YoungFromBase

    interface IDisposable with
        member _.Dispose() =
            if not disposed then
                disposed <- true
                NativeMemory.AlignedFree mem

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private EntryDelegate = delegate of nativeint -> int64

/// Compile `prog` (lowered with `table` installed, NativeFuncTable.withLoweringHooks) with the
/// direct native ABI and GcPolicy.semispaceCheney, put it, the native-host stubs and (when
/// `collect`) the native-host runtime and every installed NativeBuiltins pack (rt_gc_collect behind rt_gc, gc_collect, rt_copy_graph,
/// rt_heap_window_init) in one JIT, and run `<main>` on `heap`. Without `collect`, rt_gc traps.
let run (heap: NativeHeap) (table: Js.Runtime.NativeFuncTable.NativeFuncTable) (collect: bool) (prog: LowIR.Program) : int64 =
    let target = { Arch = Js.Asm.Target.current; Gc = GcPolicy.semispaceCheney; Link = JitAbsolute }
    use jit = new Js.Asm.Jit.JitCompiler(4 * 1024 * 1024)
    let savedGc = LowCodeGen.getGcTrampoline ()
    let savedExhausted = LowCodeGen.getHeapExhaustedHandler ()
    CompileTarget.withTarget target (fun () ->
        try
            let backend = Js.Asm.Backend.current ()
            let funcTable = Stubs.Absolute table.BaseAddress
            let early =
                [ "rt_proc_entry", Stubs.procEntry funcTable
                  "rt_closure_entry", Stubs.closureEntry funcTable
                  "rt_oom", Stubs.oomStub () ]
                |> Stubs.compileJit jit
            LowCodeGen.setHeapExhaustedHandler (Map.find "rt_oom" early)
            LowCodeGen.setGcTrampoline 0L
            let baseRegistry = BuiltinRegistry.fromMap early
            let registry, gc =
                if collect then
                    let reg = Js.Runtime.NativeBuiltins.compileJitPacks [ Runtime.pack ] backend jit baseRegistry
                    let collector =
                        match reg.TryGetAddress "rt_gc_collect" with
                        | Some a -> a
                        | None -> failwith "NativeHeapHost: rt_gc_collect missing"
                    let glue = Stubs.compileJit jit [ "rt_gc", Stubs.gcGlue (Stubs.Absolute collector) ]
                    reg, Map.find "rt_gc" glue
                else
                    let glue = Stubs.compileJit jit [ "rt_gc", Js.Asm.StructuredAsm.Instr(Js.Asm.Masm.trap Stubs.HeapExhaustedTrap) ]
                    baseRegistry, Map.find "rt_gc" glue
            LowCodeGen.setGcTrampoline gc
            // The other installed runtime packs (the F# runtime's allocators, ...), compiled now
            // that the GC trampoline exists.
            let registry =
                match Js.Runtime.NativeBuiltins.installedPacks () |> List.filter (fun p -> p.Name <> Runtime.pack.Name) with
                | [] -> registry
                | packs -> Js.Runtime.NativeBuiltins.compileJitPacks packs backend jit registry
            let code, sites, labels = LowCodeGen.compileProgramToBytesWithSites backend registry prog false
            let baseAddr = jit.WriteCodeWithSites(code, sites)
            Js.Runtime.NativeFuncTable.patchFromLabels table (int64 baseAddr) labels |> ignore
            let main = baseAddr + nativeint (Map.find "<main>" labels)
            heap.Write(Context.GcRootSpillBase, 0L)
            heap.Write(Context.EntryRBP, 0L)
            let del = Marshal.GetDelegateForFunctionPointer<EntryDelegate>(main)
            del.Invoke(nativeint heap.Context)
        finally
            LowCodeGen.setGcTrampoline savedGc
            LowCodeGen.setHeapExhaustedHandler savedExhausted)
