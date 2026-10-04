/// Per-tab JavaScript context — bundles all mutable state that differs between tabs.
/// JIT compiled code is stateless and shared; each tab gets its own Heap, shapes, globals.
module Js.JsTabContext

open System
open System.Collections.Generic
open System.Runtime.InteropServices

[<DllImport("libc", EntryPoint = "mmap", SetLastError = true)>]
extern nativeint private tabShapeTableMmap(nativeint addr, unativeint length, int prot, int flags, int fd, int64 offset)

/// Per-tab JS context. Owns a Heap and all associated runtime state.
/// Call Activate() before running JS in this tab, Deactivate() when switching away.
type JsTabContext(heapSize: int) =
    let heap = new Js.Runtime.Heap.Heap(heapSize)
    let mutable shapeRegistry = Js.Object.Shape.ShapeRegistry()
    let mutable shapeTableBase =
        let cap = Js.Compile.Compile.getShapeCapacity()
        let size = int64 cap * int64 Js.Runtime.Context.ShapeDescriptorSize
        let p = tabShapeTableMmap(nativeint 0, unativeint size, 1 ||| 2, 0x02 ||| 0x20, -1, 0L)
        if p = nativeint -1 then
            failwithf "tab shape table mmap failed: %d" (Marshal.GetLastWin32Error())
        int64 p
    let mutable shapeCapacity = Js.Compile.Compile.getShapeCapacity()
    let propNameStringCache = Dictionary<string, int32>()
    let mutable validityCellCapacity = 16384
    let mutable validityCellSize = validityCellCapacity * 4
    let mutable validityCellPtr =
        let p = Marshal.AllocHGlobal(validityCellSize)
        for i in 0..validityCellSize-1 do Marshal.WriteByte(p + nativeint i, 0uy)
        p
    let mutable cardTableBase = 0n
    let mutable cardTableSize = 0
    let mutable gcGeneration = 0

    // Checkpoint (saved after prelude init, restored on navigation)
    let mutable checkpointAllocPtr : nativeint = 0n
    let mutable checkpointShapeCount : int64 = 0L
    let mutable checkpointValidityCell : int64 = 0L
    let mutable checkpointSaved = false
    let mutable initialized = false

    member _.Heap = heap
    member _.IsInitialized = initialized
    member _.CheckpointSaved = checkpointSaved

    /// Set all per-tab globals from this context's saved state.
    /// Call before running any JS in this tab.
    member _.Activate() =
        Js.Runtime.Heap.globalHeap <- Some heap
        Js.Runtime.Context.contextPtr <- heap.ContextBase
        Js.Value.Tagged.initHeapBase heap.HeapBase
        Js.Object.Shape.registry <- shapeRegistry
        Js.Compile.Compile.setShapeTable shapeTableBase shapeCapacity
        Js.Compile.Compile.setPropNameStringCache propNameStringCache
        Js.Runtime.Context.setValidityCellState validityCellPtr validityCellCapacity validityCellSize
        Js.Runtime.Context.initNativeShapeTransitionTable()
        // Each tab has its own shape table: the array-iteration pristine check's
        // (shapeId, slot) inline cache must not carry over from another tab.
        Js.Runtime.BuiltinRegistry.resetArrayIterPristineCache()
        Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.ICDataBase) (Js.Compile.IcSlots.getICDataBase())
        Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.ICSlotCount) (Js.Compile.IcSlots.getICSlotCount())
        Js.Runtime.Gc.cardTableBase <- cardTableBase
        Js.Runtime.Gc.cardTableSize <- cardTableSize
        Js.Runtime.Gc.gcGeneration <- gcGeneration

    /// Save all per-tab globals back into this context.
    /// Call when switching away from this tab.
    member _.Deactivate() =
        shapeRegistry <- Js.Object.Shape.registry
        shapeTableBase <- Js.Compile.Compile.getShapeTableBase()
        shapeCapacity <- Js.Compile.Compile.getShapeCapacity()
        // propNameStringCache is a mutable dictionary, reference is stable
        validityCellPtr <- Js.Runtime.Context.validityCellPtr
        validityCellCapacity <- Js.Runtime.Context.getValidityCellCapacity()
        validityCellSize <- Js.Runtime.Context.getValidityCellSize()
        cardTableBase <- Js.Runtime.Gc.cardTableBase
        cardTableSize <- Js.Runtime.Gc.cardTableSize
        gcGeneration <- Js.Runtime.Gc.gcGeneration

    /// Initialize this context: set up heap, bootstrap runtime globals + register GC roots.
    /// The JIT compiler and builtins must already be initialized.
    member this.Initialize(jit: Js.Asm.Jit.JitCompiler) =
        this.Activate()
        Js.Compile.Compile.initHeapStateForTab heap shapeTableBase
        Js.Runtime.Gc.initGcFields heap.HeapBase heap.SpaceSize (heap.OldGenBase()) (heap.OldGenEnd())
        Js.Runtime.Context.initConsoleOutput()
        Js.Runtime.RuntimeWorld.initGlobalThis() |> ignore
        Js.Runtime.ObjectDef.bootstrapCoreRuntime jit
        Js.Runtime.ObjectDef.registerCorePrototypeOverrides()
        Js.Runtime.ObjectDef.installRegisteredPrototypes jit
        // Callback-bearing Array methods must execute on the JIT side.
        Js.Runtime.ObjectDef.installArrayPushOverride jit
        Js.Runtime.ObjectDef.installQuoteLangPrototypeRuntime jit
        Js.Runtime.Roots.publishNativeRootTableToContext()
        Js.Compile.Compile.dumpShapeTableSnapshot "post-bootstrap"
        // Save checkpoint
        let heapObj = Js.Runtime.Heap.get()
        heapObj.SyncWithJitAllocPtr(Js.Runtime.Context.readCtx(int Js.Runtime.Context.ContextOffsets.AllocPtr))
        checkpointAllocPtr <- Js.Runtime.Context.readCtx(int Js.Runtime.Context.ContextOffsets.AllocPtr)
        checkpointShapeCount <- Js.Runtime.Context.readCtx64(int Js.Runtime.Context.ContextOffsets.ShapeCount)
        checkpointValidityCell <- Js.Runtime.Context.readCtx64(int Js.Runtime.Context.ContextOffsets.NextValidityCell)
        checkpointSaved <- true
        initialized <- true
        this.Deactivate()

    /// Reset to post-prelude state (for navigation within tab).
    /// Must call Activate() before this.
    member _.ResetForNavigation() =
        if not checkpointSaved then ()
        else
            let oldShapeCount = Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.ShapeCount)
            Js.Compile.Compile.clearShapeTableRange checkpointShapeCount oldShapeCount
            Js.Runtime.Context.writeCtx (int Js.Runtime.Context.ContextOffsets.AllocPtr) checkpointAllocPtr
            Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.ShapeCount) checkpointShapeCount
            shapeRegistry.ResetCounter(checkpointShapeCount)
            // Shape ids and validity-cell indices above the checkpoint are reused
            // after this reset, so the global read stub cache must be emptied.
            Js.Runtime.Builtins.clearGlobalReadStubCache()
            Js.Runtime.BuiltinRegistry.resetArrayIterPristineCache()
            Js.Runtime.Context.writeCtx64 (int Js.Runtime.Context.ContextOffsets.NextValidityCell) checkpointValidityCell
            Js.Runtime.Context.initNativeHiddenShapeTable()
            Js.Runtime.Context.initNativeShapeTransitionTable()
            let heapObj = Js.Runtime.Heap.get()
            heapObj.SyncWithJitAllocPtr(checkpointAllocPtr)
            Js.Compile.Compile.dumpShapeTableSnapshot "reset-for-navigation"
