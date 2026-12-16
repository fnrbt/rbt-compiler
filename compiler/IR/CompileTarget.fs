/// Compile-time target and collector policy configuration.
///
/// Decouples code generation from a single fixed garbage-collector contract or
/// linking strategy. The default remains the generational card-table JIT target,
/// while callers can select a pure semispace collector (zero write barriers,
/// no old-generation overflow), static stack-map tables, stress collection, or
/// symbolic AOT emission via `CompileTarget.withTarget` / `GcPolicy.withPolicy`.
module Js.IR.CompileTarget

open System
open System.Threading

/// Write-barrier strategy emitted on pointer-capable stores.
type WriteBarrierPolicy =
    /// Generational card-table + card-summary write barrier.
    | CardTable
    /// No write barrier emitted (e.g. non-generational semispace Cheney GC).
    | NoBarrier

/// Strategy for allocations that exceed the nursery / active semispace.
type LargeAllocPolicy =
    /// Spill large objects into old generation via `gc_old_alloc`.
    | OldGenOverflow
    /// Never spill to an old generation; trap via heap-exhausted if an
    /// allocation does not fit after collection.
    | SemispaceOnly

/// How safepoint root metadata is published.
type SafepointEmitMode =
    /// Push a linked bitmap root frame on the stack at every safepoint call.
    | InlineBitmapFrame
    /// Record static PC -> frame-layout stack maps at codegen time (no runtime
    /// root-frame push/pop overhead; live register roots still spill to homes).
    | StaticStackMapTable

/// Output linking model for emitted machine code.
type LinkMode =
    /// Process-local JIT execution with resolved absolute call targets.
    | JitAbsolute
    /// Relocatable AOT code/data module with symbolic relocations.
    | AotSymbolic

/// Collector code-generation policy.
type GcPolicy = {
    WriteBarrier: WriteBarrierPolicy
    LargeAlloc: LargeAllocPolicy
    SafepointMode: SafepointEmitMode
    /// When true, allocation checks bypass the bump-limit fast path and collect
    /// on every allocation check (useful for collector stress verification).
    StressCollect: bool
    /// When true, initialize stack frame slots to a non-pointer sentinel at
    /// function entry and keep root and scalar stack-slot reuse pools disjoint.
    ZeroDeadRefSlots: bool
}

[<CompilationRepresentation(CompilationRepresentationFlags.ModuleSuffix)>]
module GcPolicy =
    /// Default generational copying collector with card-table write barriers.
    let generational : GcPolicy = {
        WriteBarrier = CardTable
        LargeAlloc = OldGenOverflow
        SafepointMode = InlineBitmapFrame
        StressCollect = false
        ZeroDeadRefSlots = false
    }

    /// Pure Cheney two-semispace collector: no write barriers, no old-gen spill,
    /// and proactive frame-slot hygiene for compact heaps.
    let semispaceCheney : GcPolicy = {
        WriteBarrier = NoBarrier
        LargeAlloc = SemispaceOnly
        SafepointMode = InlineBitmapFrame
        StressCollect = false
        ZeroDeadRefSlots = true
    }

    [<AbstractClass; Sealed>]
    type private State =
        [<ThreadStatic; DefaultValue>]
        static val mutable private scoped: GcPolicy voption
        static member Scoped
            with get () = State.scoped
            and set v = State.scoped <- v

    let mutable private defaultPolicy : GcPolicy = generational

    let current () : GcPolicy =
        match State.Scoped with
        | ValueSome p -> p
        | ValueNone -> Volatile.Read(&defaultPolicy)

    let setDefault (policy: GcPolicy) =
        Volatile.Write(&defaultPolicy, policy)

    let withPolicy (policy: GcPolicy) (f: unit -> 'T) : 'T =
        let saved = State.Scoped
        State.Scoped <- ValueSome policy
        try f ()
        finally State.Scoped <- saved

/// Full target configuration (architecture, GC policy, and link mode).
type CompileTarget = {
    Arch: Js.Asm.Target.Arch
    Gc: GcPolicy
    Link: LinkMode
}

[<CompilationRepresentation(CompilationRepresentationFlags.ModuleSuffix)>]
module CompileTarget =
    let defaultFor (arch: Js.Asm.Target.Arch) : CompileTarget = {
        Arch = arch
        Gc = GcPolicy.generational
        Link = JitAbsolute
    }

    [<AbstractClass; Sealed>]
    type private State =
        [<ThreadStatic; DefaultValue>]
        static val mutable private scoped: CompileTarget voption
        static member Scoped
            with get () = State.scoped
            and set v = State.scoped <- v

    let mutable private defaultLinkMode : LinkMode = JitAbsolute

    let current () : CompileTarget =
        match State.Scoped with
        | ValueSome t -> t
        | ValueNone ->
            { Arch = Js.Asm.Target.current
              Gc = GcPolicy.current ()
              Link = Volatile.Read(&defaultLinkMode) }

    let setDefault (target: CompileTarget) =
        Js.Asm.Target.current <- target.Arch
        GcPolicy.setDefault target.Gc
        Volatile.Write(&defaultLinkMode, target.Link)

    let withTarget (target: CompileTarget) (f: unit -> 'T) : 'T =
        let saved = State.Scoped
        State.Scoped <- ValueSome target
        try
            Js.Asm.Target.withTarget target.Arch (fun () ->
                GcPolicy.withPolicy target.Gc f)
        finally
            State.Scoped <- saved
