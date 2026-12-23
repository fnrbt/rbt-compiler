/// The native-host pack (compiler/NativeHost): context access, closure and raw calls, and
/// process_switch between stacks, from F# source through the front end, run natively.
module TestNative.NativeHostTests

#nowarn "9"

open System
open System.IO
open System.Runtime.InteropServices
open Microsoft.FSharp.NativeInterop
open Js.IR
open Js.IR.Types
open Js.IR.CompileTarget
open Js.Runtime

module HL = Js.IR.HighLang
module TL = Rbt.Compiler.FSharpFrontend.TypedLower
module Stubs = Js.NativeHostBackend.Stubs
module Host = Js.NativeHostBackend.NativeHeapHost
module NH = Js.Runtime.NativeHostLayout.NativeHost

/// The stubs of the F# test sources: the native-host builtins under their names.
let intrinsicDecls =
    String.concat "\n"
        [ "type CompilerIntrinsicAttribute(name: string) ="
          "    inherit System.Attribute()"
          "module Native ="
          "    [<CompilerIntrinsic(\"process_switch\")>]"
          "    let processSwitch (save: int64) (load: int64) (ctx: int64) : unit = ()"
          "    [<CompilerIntrinsic(\"ctx_self_addr\")>]"
          "    let ctxSelfAddr () : int64 = 0L"
          "    [<CompilerIntrinsic(\"ctx_read64\")>]"
          "    let ctxRead64 (off: int64) : int64 = 0L"
          "    [<CompilerIntrinsic(\"ctx_write64\")>]"
          "    let ctxWrite64 (off: int64) (v: int64) : unit = ()"
          "    [<CompilerIntrinsic(\"gc_slot_bytes\")>]"
          "    let gcSlotBytes () : int = 0"
          "    [<CompilerIntrinsic(\"obj_addr\")>]"
          "    let closureAddr (f: unit -> unit) : int64 = 0L"
          "    [<CompilerIntrinsic(\"obj_addr\")>]"
          "    let closure1Addr (f: int64 -> int64) : int64 = 0L"
          "    [<CompilerIntrinsic(\"call_closure0\")>]"
          "    let callClosure0 (c: int64) : unit = ()"
          "    [<CompilerIntrinsic(\"call_closure1\")>]"
          "    let callClosure1 (c: int64) (a: int64) : int64 = 0L"
          "    [<CompilerIntrinsic(\"call_raw2\")>]"
          "    let callRaw2 (code: int64) (a: int64) (b: int64) : int64 = 0L"
          "    [<CompilerIntrinsic(\"call_raw3\")>]"
          "    let callRaw3 (code: int64) (a: int64) (b: int64) (c: int64) : int64 = 0L"
          "    [<CompilerIntrinsic(\"closure_thunk_write\")>]"
          "    let closureThunkWrite (dst: int64) (record: int64) : unit = ()"
          "    [<CompilerIntrinsic(\"closure_entry_addr\")>]"
          "    let closureEntryAddr () : int64 = 0L"
          "    [<CompilerIntrinsic(\"root_set\")>]"
          "    let rootSet (idx: int64) (f: int64 -> int64) : unit = ()"
          "    [<CompilerIntrinsic(\"root_set\")>]"
          "    let rootSet2 (idx: int64) (f: int64 -> int64 -> int64) : unit = ()"
          "    [<CompilerIntrinsic(\"root_set\")>]"
          "    let rootClear (idx: int64) (zero: int64) : unit = ()"
          "    [<CompilerIntrinsic(\"cleaner_add\")>]"
          "    let cleanerAdd (o: int list) (cookie: int64) : int64 = 0L"
          "    [<CompilerIntrinsic(\"cleaner_add\")>]"
          "    let cleanerAddL (o: int64 list) (cookie: int64) : int64 = 0L"
          "    [<CompilerIntrinsic(\"rt_copy_graph\")>]"
          "    let rtCopyGraph (f: unit -> unit) (dstCtx: int64) (moduleRec: int64) (slotSet: int64) : int64 = 0L"
          "    [<CompilerIntrinsic(\"obj_addr\")>]"
          "    let arrayAddr (a: int64[]) : int64 = 0L"
          "    [<CompilerIntrinsic(\"rt_heap_window_init\")>]"
          "    let rtHeapWindowInit (start: int64) (total: int64) (permSrc: int64) (permBytes: int64) (cap: int64) (roots: int64) : int64 = 0L"
          "    [<CompilerIntrinsic(\"gc_collect\")>]"
          "    let gcCollect () : int64 = 0L"
          "    [<CompilerIntrinsic(\"proc_entry_addr\")>]"
          "    let procEntryAddr () : int64 = 0L"
          "    // Raw memory through the context word access (the machine pack has ptr_* proper)."
          "    let write64 (addr: int64) (v: int64) = ctxWrite64 (addr - ctxSelfAddr ()) v"
          "    let read64 (addr: int64) = ctxRead64 (addr - ctxSelfAddr ())" ]

/// Lower `source` through the front end with `table` installed.
let rec lowerSource (label: string) (source: string) (arg: int64) (table: NativeFuncTable.NativeFuncTable) : LowIR.Program =
    lowerSourceWith false label source arg table

/// `lowerSource`; `persistent`: the module record lives in ctx EmbedderModuleRoot (TypedLower PERSISTENT MODULE STATE).
and lowerSourceWith (persistent: bool) (label: string) (source: string) (arg: int64) (table: NativeFuncTable.NativeFuncTable) : LowIR.Program =
    let dir = Path.Combine(AppContext.BaseDirectory, sprintf "nativehost-%s-%d" label Environment.ProcessId)
    Directory.CreateDirectory dir |> ignore
    try
        let path = Path.Combine(dir, "case.fs")
        File.WriteAllText(path, source)
        TL.setSourcePaths [ path ]
        let main = TL.buildEntryMainWith persistent "main" [ HL.Lit(HL.LInt arg) ]
        NativeFuncTable.withLoweringHooks table (fun () ->
            let m : HL.Module = HighLangOptimize.optimizeModule { Main = main }
            let cps = Pipeline.compile m
            LowerToLowIR.lowerProgram (Linearity.linearizeProgram cps) false false)
    finally
        try Directory.Delete(dir, true) with _ -> ()

/// Compile `source` and run its `main` with `arg` on `heap` (NativeHeapHost: native-host stubs in
/// the same JIT; no collector).
let runOn (heap: Host.NativeHeap) (label: string) (source: string) (arg: int64) : int64 =
    use table = new NativeFuncTable.NativeFuncTable(1024)
    let low = lowerSource label source arg table
    Host.run heap table false low

/// `runOn` with the native-host runtime (collector) in the JIT.
let runOnWithGc (heap: Host.NativeHeap) (label: string) (source: string) (arg: int64) : int64 =
    use table = new NativeFuncTable.NativeFuncTable(1024)
    let low = lowerSource label source arg table
    Host.run heap table true low

let runWithStubs (label: string) (source: string) (arg: int64) : int64 =
    use heap = new Host.NativeHeap(1 <<< 20)
    runOn heap label source arg

let private contextCase =
    String.concat "\n"
        [ "namespace NH1"
          intrinsicDecls
          "module M ="
          "    open Native"
          "    let main (x: int64) : int64 ="
          "        // AllocPtr (0) and HeapBase (48) of the RuntimeContext; the heap base is the context + 1568."
          "        let ctx = ctxSelfAddr ()"
          "        let heapOk = if ctxRead64 48L = ctx + 1568L then 1L else 0L"
          "        let before = ctxRead64 0L"
          "        let xs = [ x; x + 1L ]"
          "        let after = ctxRead64 0L"
          "        let allocOk = if after > before then 10L else 0L"
          "        let f (a: int64) = a * 3L + List.sum xs"
          "        let viaClosure = callClosure1 (closure1Addr f) 5L"
          "        // A unit closure through call_closure0 (its result is ignored)."
          "        let mutable hit = 0L"
          "        let g () = hit <- hit + 2L"
          "        callClosure0 (closureAddr g)"
          "        callClosure0 (closureAddr g)"
          "        heapOk + allocOk + int64 (gcSlotBytes ()) * 100L + viaClosure * 1000L + hit * 100000L"
          "" ]

let private switchCase =
    String.concat "\n"
        [ "namespace NH2"
          intrinsicDecls
          "module M ="
          "    open Native"
          "    // x = a 64 KiB block of native memory: two save areas, then a stack for the coroutine."
          "    let main (x: int64) : int64 ="
          "        let ctx = ctxSelfAddr ()"
          "        let saveMain = x"
          "        let saveCo = x + 32L"
          "        let mutable acc = 0L"
          "        let co () ="
          "            let mutable i = 0L"
          "            while i < 5L do"
          "                acc <- acc + 10L"
          "                processSwitch saveCo saveMain ctx"
          "                i <- i + 1L"
          "            acc <- acc + 1000L"
          "            processSwitch saveCo saveMain ctx"
          "        let top = x + 65536L - 64L"
          "        write64 top (procEntryAddr ())"
          "        write64 (top + 8L) 0L"
          "        write64 saveCo top"
          "        write64 (saveCo + 8L) 0L"
          "        write64 (saveCo + 16L) (closureAddr co)"
          "        let mutable n = 0L"
          "        while n < 6L do"
          "            processSwitch saveMain saveCo ctx"
          "            acc <- acc + 1L"
          "            n <- n + 1L"
          "        acc"
          "" ]

let private entryCase =
    String.concat "\n"
        [ "namespace NH3"
          intrinsicDecls
          "module M ="
          "    open Native"
          "    // x = 64 bytes of native memory for a closure entry record."
          "    let main (x: int64) : int64 ="
          "        let k = x * 0L + 7L"
          "        let f (a: int64) = a * 100L + k"
          "        rootSet 3L f"
          "        write64 x (ctxSelfAddr ())"
          "        write64 (x + 8L) 3L"
          "        // Raw code (rt_closure_entry) entering the closure, called by call_raw2."
          "        let r = callRaw3 (closureEntryAddr ()) x 5L 0L"
          "        let ok1 = cleanerAdd [ 1; 2 ] 0x51L"
          "        let ok2 = cleanerAdd [ 3 ] 0x52L"
          "        // A curried two-argument closure: slots (closure, a, b)."
          "        let g (a: int64) (b: int64) = a * 10L + b + k"
          "        rootSet2 4L g"
          "        write64 (x + 16L) (ctxSelfAddr ())"
          "        write64 (x + 24L) 4L"
          "        let r2 = callRaw3 (closureEntryAddr ()) (x + 16L) 3L 4L"
          "        // An uncaught exception ends at the entry: result 0, host EntryThrew = 1."
          "        let h (a: int64) : int64 = if a > 0L then failwith \"boom\" else a + 1L"
          "        rootSet 5L h"
          "        write64 (x + 32L) (ctxSelfAddr ())"
          "        write64 (x + 40L) 5L"
          "        let r3 = callRaw3 (closureEntryAddr ()) (x + 32L) 1L 0L"
          "        let threw = ctxRead64 -168L"
          "        // And the entry still works afterwards."
          "        let r4 = callRaw3 (closureEntryAddr ()) x 6L 0L"
          "        let threw2 = ctxRead64 -168L"
          "        // Thunks (host-provided executable memory at [x+48]): plain SysV callers, arg1 in RDI."
          "        let t = read64 (x + 48L)"
          "        closureThunkWrite t x"
          "        closureThunkWrite (t + 32L) (x + 16L)"
          "        let r5 = callRaw2 t 8L 0L"
          "        let r6 = callRaw2 (t + 32L) 5L 6L"
          "        write64 (x + 64L) r"
          "        write64 (x + 72L) ok1"
          "        write64 (x + 80L) ok2"
          "        write64 (x + 88L) r2"
          "        write64 (x + 96L) r3"
          "        write64 (x + 104L) threw"
          "        write64 (x + 112L) r4"
          "        write64 (x + 120L) threw2"
          "        write64 (x + 128L) r5"
          "        write64 (x + 136L) r6"
          "        0L"
          "" ]

/// Gate S2: two native procs, each with its own heap (window, collector, cleaners), switching
/// between each other. The worker closure is built in heap A and copied into heap B.
let private twoHeapsCase =
    String.concat "\n"
        [ "namespace NH4"
          intrinsicDecls
          "module M ="
          "    open Native"
          "    type Key() = class end"
          "    let rec build (n: int64) (acc: int64 list) = if n = 0L then acc else build (n - 1L) (n :: acc)"
          "    let rec sum (l: int64 list) (acc: int64) = match l with [] -> acc | h :: t -> sum t (acc + h)"
          "    // x = native memory: [x] <- heap B's context, [x+8] = top of B's stack, [x+16] = B's window (192 KiB used), save areas, results."
          "    let main (x: int64) : int64 ="
          "        let ctxA = ctxSelfAddr ()"
          "        // Heap B: a window laid out by the runtime in raw memory ([x+16], 1 MiB)."
          "        let ctxB = rtHeapWindowInit (read64 (x + 16L)) 196608L 0L 0L 64L 16L"
          "        write64 x ctxB"
          "        let areaA = x + 64L"
          "        let areaB = x + 96L"
          "        let out = x + 128L"
          "        // Adoption: owned has a cleaner in A and is reached by the worker, so the copy"
          "        // of owned in B gets an entry with the same cookie."
          "        let owned = build 3L []"
          "        cleanerAddL owned 0x7777L |> ignore"
          "        // The weak identity table must follow both copy and collection."
          "        let keep = Key()"
          "        let keys = System.Collections.Generic.HashSet<Key>()"
          "        keys.Add keep |> ignore"
          "        let worker () ="
          "            let rec loop (round: int64) ="
          "                let l = build (2000L + round) []"
          "                cleanerAddL [ round; 2L ] (1000L + round) |> ignore"
          "                let answer = if keys.Contains keep then sum l 0L + sum owned 0L - 6L else -1L"
          "                write64 (out + round * 8L) answer"
          "                processSwitch areaB areaA ctxA"
          "                loop (round + 1L)"
          "            loop 0L"
          "        let wref = rtCopyGraph worker ctxB 0L 0L"
          "        write64 (x + 32L) (read64 (ctxB - 48L))"
          "        write64 (x + 40L) (read64 (read64 (ctxB - 40L) + 8L))"
          "        let top = read64 (x + 8L)"
          "        write64 top (procEntryAddr ())"
          "        write64 (top + 8L) 0L"
          "        write64 areaB top"
          "        write64 (areaB + 8L) 0L"
          "        write64 (areaB + 16L) (ctxB + 1568L + wref)"
          "        let mutable total = 0L"
          "        let mutable r = 0L"
          "        while r < 12L do"
          "            let l = build 2000L []"
          "            cleanerAddL [ r; 3L ] (2000L + r) |> ignore"
          "            total <- total + sum l 0L"
          "            processSwitch areaA areaB ctxB"
          "            r <- r + 1L"
          "        let live = gcCollect ()"
          "        total + (if wref = 0L then -1000000L else 0L) + (if live >= 0L then 0L else -2000000L)"
          "" ]

/// RC.md 9.3 gate cases (a) a proc's closure in its per-proc global survives its collections,
/// (d) two procs' per-proc globals stay independent, (f) a spawned heap holds only its slot set.
/// The module record is the persistent one (ctx EmbedderModuleRoot); the slot set, normally
/// emitted by the front end, is built here: every slot but the one of `big`.
let private slotSetCase =
    String.concat "\n"
        [ "namespace NH5"
          intrinsicDecls
          "module M ="
          "    open Native"
          "    let rec build (n: int64) (acc: int64 list) = if n = 0L then acc else build (n - 1L) (n :: acc)"
          "    let rec sum (l: int64 list) (acc: int64) = match l with [] -> acc | h :: t -> sum t (acc + h)"
          "    // Module state: a big array no spawned proc needs, and a per-proc closure."
          "    let big : int64[] = Array.zeroCreate 4000"
          "    let mutable mine : int64 -> int64 = fun v -> v"
          "    // x: [x] <- ctx B, [x+8] = B's stack top, [x+16] = B's window, [x+24] <- B's bytes after spawn,"
          "    // [x+32] <- big's slot, [x+64..] save areas, [x+128..] B's results, [x+512..] the slot set."
          "    let main (x: int64) : int64 ="
          "        big.[0] <- 1L"
          "        let ctxA = ctxSelfAddr ()"
          "        let hbA = ctxA + 1568L"
          "        let ctxB = rtHeapWindowInit (read64 (x + 16L)) 196608L 0L 0L 64L 16L"
          "        write64 x ctxB"
          "        let areaA = x + 64L"
          "        let areaB = x + 96L"
          "        let out = x + 128L"
          "        let modRef = ctxRead64 1480L &&& 0xFFFFFFFFL"
          "        let recAddr = hbA + modRef"
          "        let fields = ((read64 recAddr &&& 0xFFFFFFFFL) >>> 16) - 1L"
          "        let bigRef = arrayAddr big - hbA"
          "        let mutable bigSlot = -1L"
          "        let mutable i = 0L"
          "        while i < fields do"
          "            if (read64 (recAddr + 8L + i * 4L) &&& 0xFFFFFFFFL) = bigRef then bigSlot <- i"
          "            i <- i + 1L"
          "        write64 (x + 32L) bigSlot"
          "        let set = x + 512L"
          "        write64 set 4L"
          "        write64 (set + 8L) -1L"
          "        write64 (set + 16L) -1L"
          "        write64 (set + 24L) -1L"
          "        write64 (set + 32L) -1L"
          "        if bigSlot >= 0L then"
          "            let w = set + 8L + (bigSlot / 64L) * 8L"
          "            write64 w (read64 w - (1L <<< int (bigSlot % 64L)))"
          "        let worker () ="
          "            let rec loop (round: int64) ="
          "                mine <- (fun v -> v * 3L + round)"
          "                let l = build 2000L []"
          "                let s = sum l 0L"
          "                gcCollect () |> ignore"
          "                write64 (out + round * 8L) (mine 5L + s)"
          "                processSwitch areaB areaA ctxA"
          "                loop (round + 1L)"
          "            loop 0L"
          "        let wref = rtCopyGraph worker ctxB modRef set"
          "        write64 (x + 24L) (read64 ctxB - read64 (ctxB + 64L))"
          "        let top = read64 (x + 8L)"
          "        write64 top (procEntryAddr ())"
          "        write64 (top + 8L) 0L"
          "        write64 areaB top"
          "        write64 (areaB + 8L) 0L"
          "        write64 (areaB + 16L) (ctxB + 1568L + wref)"
          "        mine <- (fun v -> v + 1000L)"
          "        let mutable total = 0L"
          "        let mutable r = 0L"
          "        while r < 6L do"
          "            processSwitch areaA areaB ctxB"
          "            let l = build 2000L []"
          "            gcCollect () |> ignore"
          "            total <- total + mine 5L + sum l 0L - 2001000L"
          "            r <- r + 1L"
          "        total + big.[0]"
          "" ]

/// [<NoAlloc>] through the AOT front door: a kernel-style function using native-host builtins
/// compiles; one that allocates (directly or through a callee) fails with the call chain.
let private noAllocAot () : int64 =
    let dir = Path.Combine(AppContext.BaseDirectory, sprintf "nativehost-noalloc-%d" Environment.ProcessId)
    Directory.CreateDirectory dir |> ignore
    try
        let write name (body: string list) =
            let path = Path.Combine(dir, name)
            File.WriteAllText(path, String.concat "\n" ([ "namespace NA"; intrinsicDecls; "type NoAllocAttribute() ="; "    inherit System.Attribute()"; "module M =" ; "    open Native" ] @ body @ [ "" ]))
            path
        let good =
            write "good.fs"
                [ "    [<NoAlloc>]"
                  "    let rec tick (n: int64) : int64 ="
                  "        if n <= 0L then ctxRead64 -24L"
                  "        else"
                  "            ctxWrite64 -24L (ctxRead64 -24L + 1L)"
                  "            tick (n - 1L)"
                  "    // Reading a list (inline head/tail) does not allocate."
                  "    [<NoAlloc>]"
                  "    let rec total (l: int64 list) (acc: int64) : int64 = match l with [] -> acc | h :: t -> total t (acc + h)"
                  "    let main (x: int64) : int64 = tick x + total [ x; 2L ] 0L" ]
        let bad =
            write "bad.fs"
                [ "    let rec helper (n: int64) : int64 = if n > 100L then helper (n - 1L) else List.sum [ n; n ]"
                  "    [<NoAlloc>]"
                  "    let rec isr (n: int64) : int64 = if n > 100L then isr (n - 1L) else helper n + ctxRead64 -24L"
                  "    let main (x: int64) : int64 = isr x" ]
        let compiles path =
            try
                Js.Native.AotFrontDoor.compile { Js.Native.AotFrontDoor.defaultOptions [ path ] "main" with EntryArgs = [ 3L ] } |> ignore
                "ok"
            with ex -> ex.Message
        let g = compiles good
        let b = compiles bad
        printfn "    good: %s; bad: %s" (g.Split('\n').[0]) (b.Replace("\n", " | "))
        if g = "ok" && b.StartsWith "[<NoAlloc>] violated" && b.Contains "helper" then 1L else -1L
    finally
        try Directory.Delete(dir, true) with _ -> ()

let private check name expected (run: unit -> int64) =
    try
        let got = run ()
        if got = expected then
            printfn "  PASS: %s (= %d)" name got
            0
        else
            printfn "  FAIL: %s: got %d, expected %d" name got expected
            1
    with ex ->
        printfn "  FAIL: %s: %s" name (ex.Message.Split('\n').[0])
        1

let runAll () : int =
    printfn "\n  Native-host pack (context, calls, process_switch)"
    let scratch = Marshal.AllocHGlobal(65536)
    try
        // heapOk 1 + allocOk 10 + 4 * 100 + (5 * 3 + 7 + 8) * 1000
        check "context access, obj_addr, call_closure0/1" 430411L (fun () -> runWithStubs "ctx" contextCase 7L)
        + check "rt_closure_entry via call_raw3 (1- and 2-arg closures, uncaught throw) and via arg-shifting thunks, root_set, cleaner_add" 1L
            (fun () ->
                use heap = new Host.NativeHeap(1 <<< 20)
                let code = Js.Asm.Memory.allocateExecutable 4096
                Marshal.WriteInt64(scratch + 48n, int64 code)
                let r =
                    try runOn heap "entry" entryCase (int64 scratch)
                    finally Js.Asm.Memory.freeExecutable code 4096
                // r, cleaner adds, 2-arg result, throw result, EntryThrew, after-throw result, EntryThrew,
                // thunk 1-arg result, thunk 2-arg result
                let got = [ for i in 0 .. 9 -> Marshal.ReadInt64(scratch + nativeint (64 + 8 * i)) ]
                let expected = [ 507L; 1L; 1L; 41L; 0L; 1L; 607L; 0L; 807L; 63L ]
                if got <> expected then printfn "    entry values %A (expected %A)" got expected
                if r <> 0L || got <> expected || heap.CleanerCount <> 2 || heap.Root 3 = 0L then -1L else 1L)
        + check "runtimeModule: AOT stubs export rt_kernel_start/rt_proc_entry/rt_closure_entry/rt_gc/rt_oom" 5L
            (fun () ->
                let m = Stubs.runtimeModule Stubs.KernelWindow.standard None
                let wanted = set [ "rt_kernel_start"; "rt_proc_entry"; "rt_closure_entry"; "rt_gc"; "rt_oom" ]
                let exported = m.Symbols |> Array.filter (fun s -> s.IsExported) |> Array.map (fun s -> s.Name) |> Set.ofArray
                let refs = m.Relocations |> Array.map (fun r -> r.Symbol) |> Set.ofArray
                let allowed = set [ "__rbt_functable"; "__rbt_heap_literals"; "__rbt_heap_literals_size" ]
                // osimg's rule: every symbol's offset is a multiple of its alignment.
                let aligned = m.Symbols |> Array.forall (fun s -> s.Align <= 1 || s.Offset % s.Align = 0)
                if aligned && Set.isSubset refs allowed && m.Text.Length > 0 then int64 (Set.intersect exported wanted).Count else -1L)
        + check "S2: two procs, two heaps (B by rt_heap_window_init), collections and cleaners in both, cleaner adoption on copy (rt_copy_graph, gc_collect)" 1L
            (fun () ->
                use heapA = new Host.NativeHeap(64 * 1024)
                let stackB = Marshal.AllocHGlobal(4 <<< 20)
                let windowB = NativeMemory.AlignedAlloc(unativeint (1 <<< 20), 4096un)
                Marshal.WriteInt64(scratch + 16n, int64 (NativePtr.toNativeInt (NativePtr.ofVoidPtr<byte> windowB)))
                Marshal.WriteInt64(scratch + 8n, (int64 stackB + (4L <<< 20) - 64L) &&& ~~~15L)
                let r = runOnWithGc heapA "s2" twoHeapsCase (int64 scratch)
                Marshal.FreeHGlobal stackB
                let ctxB = Marshal.ReadInt64 scratch
                let hostB (f: int) = Marshal.ReadInt64(nativeint (ctxB + int64 f))
                let firedB = [ for i in 0L .. hostB NH.FiredCount - 1L -> Marshal.ReadInt64(nativeint (hostB NH.FiredBase + i * 8L)) ]
                let gcB = hostB NH.GcCount
                let cleanersB = int (hostB NH.CleanerCount)
                let magicB = hostB NH.Magic
                NativeMemory.AlignedFree windowB
                let outB = [ for i in 0L .. 11L -> Marshal.ReadInt64(scratch + nativeint (128L + i * 8L)) ]
                let expectedB = [ for i in 0L .. 11L -> (2000L + i) * (2001L + i) / 2L ]
                let adoptedCount = Marshal.ReadInt64(scratch + 32n)
                let adoptedCookie = Marshal.ReadInt64(scratch + 40n)
                printfn "    B after the copy: %d cleaner entries, first cookie 0x%x" adoptedCount adoptedCookie
                let firedA = heapA.Fired |> List.filter (fun c -> c <> 0x7777L)
                printfn "    A: result %d, %d collections, live %d, fired %A" r heapA.GcCount (heapA.Read Js.Runtime.NativeHostLayout.NativeHost.LiveBytes) firedA
                printfn "    B: %d collections, fired %A" gcB firedB
                let ok =
                    r = 12L * 2001000L && outB = expectedB
                    && heapA.GcCount > 2L && gcB > 1L && magicB = NH.MagicValue
                    && not firedA.IsEmpty && firedA |> List.forall (fun c -> c >= 2000L && c < 2012L)
                    && not firedB.IsEmpty && firedB |> List.forall (fun c -> c >= 1000L && c < 1012L)
                    && heapA.CleanerCount + heapA.Fired.Length = 13 && cleanersB + firedB.Length = 13
                    && adoptedCount = 1L && adoptedCookie = 0x7777L
                if not ok then printfn "    B results %A (expected %A)" outB expectedB
                if ok then 1L else -1L)
        + check "native-host runtime AOT module exports the collector and its builtins" 4L
            (fun () ->
                let opts : LowCodeGen.AotCompileOptions =
                    { Target = { Arch = Js.Asm.Target.current; Gc = GcPolicy.semispaceCheney; Link = AotSymbolic }
                      ExportedSymbols = Set.empty
                      ExternalBuiltinSymbols = Map.empty
                      GcTrampolineSymbol = Some "rt_gc"
                      HeapExhaustedSymbol = Some "rt_oom"
                      OldAllocSymbol = None
                      DropUnreachableFunctions = false
                      NoAllocSysVExports = [] }
                let m = Js.NativeHostBackend.Runtime.aotModule opts
                let exported = m.Symbols |> Array.filter (fun s -> s.IsExported) |> Array.map (fun s -> s.Name) |> Set.ofArray
                let wanted = set [ "rt_gc_collect"; "gc_collect"; "rt_heap_window_init"; "rt_copy_graph" ]
                int64 (Set.intersect exported wanted).Count)
        + check "S2 9.3 (a)(d)(f): per-proc closure global survives GC, per-proc globals independent, spawned heap holds only its slot set" 1L
            (fun () ->
                use heapA = new Host.NativeHeap(256 * 1024)
                let stackB = Marshal.AllocHGlobal(4 <<< 20)
                let windowB = NativeMemory.AlignedAlloc(unativeint (1 <<< 20), 4096un)
                Marshal.WriteInt64(scratch + 16n, int64 (NativePtr.toNativeInt (NativePtr.ofVoidPtr<byte> windowB)))
                Marshal.WriteInt64(scratch + 8n, (int64 stackB + (4L <<< 20) - 64L) &&& ~~~15L)
                use table = new NativeFuncTable.NativeFuncTable(1024)
                let low = lowerSourceWith true "slots" slotSetCase (int64 scratch) table
                let r = Host.run heapA table true low
                Marshal.FreeHGlobal stackB
                NativeMemory.AlignedFree windowB
                let bytesB = Marshal.ReadInt64(scratch + 24n)
                let bigSlot = Marshal.ReadInt64(scratch + 32n)
                let outB = [ for i in 0L .. 5L -> Marshal.ReadInt64(scratch + nativeint (128L + i * 8L)) ]
                let expectedB = [ for i in 0L .. 5L -> 15L + i + 2001000L ]
                printfn "    A: %d; big's slot %d; B after spawn %d bytes; B results %A" r bigSlot bytesB outB
                // A: mine 5 = 1005 every round (B's assignments do not reach it), big.[0] = 1.
                if r = 6L * 1005L + 1L && outB = expectedB && bigSlot >= 0L && bytesB < 8000L then 1L else -1L)
        + check "[<NoAlloc>] checked by the AOT front door (clean kernel function compiles, allocating callee fails)" 1L noAllocAot
        + check "process_switch between two stacks of one heap (rt_proc_entry)" 1056L
            (fun () -> runWithStubs "switch" switchCase (int64 scratch))
    finally
        Marshal.FreeHGlobal scratch
