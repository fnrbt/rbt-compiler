/// The native-host language pack: builtins for programs that run on a native heap
/// (Js.Runtime.NativeHostLayout) with no JS runtime - an AOT image, a freestanding kernel and
/// its processes, a test host. Installed next to a front end's pack (Backend.install).
///
/// Context access (R14 = heap base; the RuntimeContext is at R14 - ContextSize, the native host
/// block below it, so a negative offset reaches a host field):
///   ctx_self_addr ()        the RuntimeContext address
///   ctx_read64 off          the 64-bit context word at `off`
///   ctx_write64 off v       store it (off = AllocPtr also moves the allocation pointer)
///   reload_alloc_ptr ()     reload the allocation pointer from the context
///   gc_slot_bytes ()        bytes per heap slot (4: references are 32-bit offsets)
///   obj_addr x              the absolute address of heap object `x` (moves at a collection)
/// Calls:
///   call_raw0 code / call_raw1 code a / call_raw2 code a b / call_raw3 code a b c
///                           native-ABI call of machine code at `code` with the arguments in
///                           the native argument registers (x64 SysV: RDI, RSI, RDX); the
///                           result is the native return register. The callee keeps the native
///                           callee-saved registers (so R12/R14/R15/R3/FP survive) and does not
///                           touch the heap; the allocation pointer is synced before and
///                           reloaded after.
///   call_closure0 c / call_closure1 c a
///                           call the closure at absolute address `c` (obj_addr of a closure of
///                           this heap) with unit / with `a`, as F# code would.
///   proc_entry_addr ()      the address of the runtime's fresh-stack entry stub (rt_proc_entry)
/// Switching:
///   process_switch save load ctx
///                           save this stack's resume state into `save` ([0] SP, [8] FP, [16] R3),
///                           load the state at `load`, make `ctx` (a RuntimeContext address) the
///                           current heap (R14 := ctx + ContextSize, R12 := [ctx + AllocPtr])
///                           and resume there. Returns 0 when something switches back to `save`.
///                           A fresh stack is entered with [SP] = the code to run and
///                           [SP + 8] = the R15 value; see `freshStackWords`.
module Js.NativeHostBackend.Pack

open Js.IR
open Js.IR.LowCodeGen
open Js.IR.LowIR
open Js.IR.BuiltinMetadata
open Js.IR.JitConvention
open Js.Asm
open Js.Asm.Machine
open Js.Asm.StructuredAsm
open Js.Asm.BackendInterface
module Mc = Js.IR.HeapCodegen.Mc

let private contextSize = Js.IR.RuntimeContextLayout.ContextSize

let private labelCounter = ref 0
let private freshLabel (prefix: string) =
    sprintf "nh_%s_%d" prefix (System.Threading.Interlocked.Increment labelCounter)

let private inl name (emit: InlineEmitArgs -> S) : InlineBuiltin =
    { Name = name; IsPrefix = false
      Emit = (fun a -> Some (emit a)); EmitEffectOnly = (fun a -> Some (emit a))
      EmitBranch = (fun _ _ -> None); IsInlineOnly = (fun _ -> true)
      ReturnsScalarBool = false; AsciiPredicate = None; StringLitPredicate = None
      NeverSafepoints = true; Allocates = false; CallSafepoint = (fun _ _ -> Some false) }

/// Like `inl`, but marks the enclosing function as MaySafepoint so callers spill and link
/// all live GC root frames before calling it (used by rbt_heap_leave / rbt_heap_reenter).
let private inlSafepoint name (emit: InlineEmitArgs -> S) : InlineBuiltin =
    { inl name emit with NeverSafepoints = false; Allocates = true }

let private zeroResult () = Instr(Mc.zero inlineResult)

/// The registers the code around a primop needs kept (all allocatable ones when unknown).
let private savedRegs (a: InlineEmitArgs) =
    defaultArg a.CallerSavedRegs callerSavedAllocatableRegs

/// R0 := address of context word `off` + `disp` (literal offsets fold into the displacement).
let private ctxWordMem (a: InlineEmitArgs) (offAtom: Atom) : S * Mem =
    match offAtom with
    | Lit off -> Nil, Mem.at heapBase (int off - contextSize)
    | _ ->
        seqList [ loadAtomTo a.Ctx offAtom inlineScratch2
                  Instr(Mc.add inlineScratch2 heapBase) ],
        Mem.at inlineScratch2 (-contextSize)

let private ctxRead64 (a: InlineEmitArgs) =
    match a.Args with
    | [ off ] ->
        let addr, mem = ctxWordMem a off
        seqList [ addr; Instr(Masm.load W64 false inlineResult mem) ]
    | _ -> failwith "ctx_read64 takes one argument"

let private ctxWrite64 (a: InlineEmitArgs) =
    match a.Args with
    | [ off; value ] ->
        let addr, mem = ctxWordMem a off
        let movesAllocPtr =
            match off with
            | Lit o -> int o = Context.AllocPtr
            | _ -> false
        seqList [
            loadAtomTo a.Ctx value inlineScratch1
            addr
            Instr(Masm.store W64 mem inlineScratch1)
            if movesAllocPtr then Instr(Mc.mov allocPtr inlineScratch1)
            zeroResult () ]
    | _ -> failwith "ctx_write64 takes two arguments"

let private objAddr (a: InlineEmitArgs) =
    match a.Args with
    | [ x ] ->
        seqList [
            loadAtomTo a.Ctx x inlineScratch1
            // A reference is the low 32 bits, zero-extended.
            Instr(Masm.mov W32 inlineResult inlineScratch1)
            Instr(Mc.add inlineResult heapBase) ]
    | _ -> failwith "obj_addr takes one argument"

/// Copy from a packed F# byte/32-bit scalar array. Never expose a heap
/// address to the caller or carry one across a poll. The typed wrapper
/// validates the slice and bounds the byte count before entering here.
let private copyPacked (a: InlineEmitArgs) =
    match a.Args with
    | [ source; offset; destination; count ] ->
        seqList [
            loadAtomTo a.Ctx source inlineScratch2
            Instr(Masm.mov W32 inlineScratch2 inlineScratch2)
            Instr(Mc.add inlineScratch2 heapBase)
            loadAtomTo a.Ctx offset inlineResult
            Instr(Mc.add inlineScratch2 inlineResult)
            Instr(Mc.addImm inlineScratch2 (int Js.QuoteLang.TypedPtr.Offsets.BlockData))
            loadAtomTo a.Ctx destination inlineResult
            loadAtomTo a.Ctx count inlineScratch1
            Instr(Masm.copyBytes inlineResult inlineScratch2 inlineScratch1)
            zeroResult () ]
    | _ -> failwith "copy_packed takes source, byte offset, destination and byte count"

/// call_rawN code a0 .. a(N-1): a native-ABI call of machine code at `code` with up to six
/// integer arguments; the result is the native return register.
let private callRaw (a: InlineEmitArgs) =
    let code, args =
        match a.Args with
        | code :: args when args.Length <= 6 -> code, args
        | _ -> failwith "call_raw takes a code address and at most six arguments"
    let regCount = (Abi.current ()).Args.Length
    let regArgCount = min args.Length regCount
    if [ 0 .. regArgCount - 1 ] |> List.map Abi.arg |> List.contains inlineResult then
        failwith "call_raw: the target's argument registers overlap the inline result register"
    let saves = Reg.R3 :: savedRegs a
    let stageBytes = 64 // 6 arg slots (0..40) + code slot (48) + pad (56), 16-byte aligned
    let shadow = Abi.shadowSpace ()
    let stackArgCount = max 0 (args.Length - regCount)
    let outBytes = Abi.roundStack (shadow + stackArgCount * 8)
    seqList [
        yield Context.syncAllocPtr ()
        yield Instr(Mc.push saves)
        yield Instr(Masm.adjustSp -stageBytes)
        // Stage everything on the stack first BEFORE clobbering Reg.R3 with SP:
        // Reg.R3 is allocatable (Wave 19B), so an argument or code atom may live in Reg.R3.
        yield! args |> List.mapi (fun i x -> seqList [ loadAtomTo a.Ctx x inlineScratch1; Instr(Mc.st64 Reg.SP (8 * i) inlineScratch1) ])
        yield loadAtomTo a.Ctx code inlineScratch1
        yield Instr(Mc.st64 Reg.SP 48 inlineScratch1)
        yield Instr(Mc.mov Reg.R3 Reg.SP)
        yield Instr(Masm.alignSp ())
        if outBytes > 0 then
            yield Instr(Masm.adjustSp -outBytes)
            for i = regCount to args.Length - 1 do
                yield Instr(Mc.ld64 inlineScratch1 Reg.R3 (8 * i))
                yield Instr(Mc.st64 Reg.SP (shadow + 8 * (i - regCount)) inlineScratch1)
        for i = 0 to regArgCount - 1 do
            yield Instr(Mc.ld64 (Abi.arg i) Reg.R3 (8 * i))
        yield Instr(Mc.ld64 inlineResult Reg.R3 48)
        yield Instr(Masm.callReg inlineResult)
        yield Instr(Mc.mov Reg.SP Reg.R3)
        yield Instr(Masm.adjustSp stageBytes)
        yield Instr(Mc.mov inlineResult (Abi.ret ()))
        yield Instr(Mc.pop saves)
        yield Context.reloadAllocPtr () ]

/// Offsets in a process_switch save area.
module SaveArea =
    let Sp = 0
    let Fp = 8
    let R3 = 16
    let Size = 24

/// The words at the top of a fresh stack for process_switch to enter it: the address of the
/// first code to run, then the R15 value (popped by the resume path, and by an entry stub).
let freshStackWords (entry: int64) (r15: int64) = [ entry; r15 ]

let private processSwitch (a: InlineEmitArgs) =
    match a.Args with
    | [ save; load; ctx ] ->
        // A context switch yields to another stack that may overwrite callee-saved allocatable
        // registers (R13, R3, plus target extended callee-saved regs) before switching back;
        // save them alongside live caller-saved regs. R15 is saved in the 16-byte stack header.
        let saves =
            (savedRegs a @ calleeSavedAllocatableRegs @ Abi.extraAllocCalleeSaved ())
            |> List.filter (fun r -> r <> Reg.R15)
            |> List.distinct
        let switchLabel = freshLabel "pswitch"
        let resumeLabel = freshLabel "presume"
        // Enter the stack just loaded, through its two header words ([SP]=entry, [SP+8]=R15).
        let enterStack, popHeaderRest =
            if Js.Asm.Target.current = Js.Asm.Target.X64 then
                Ret, Instr(Mc.pop [ Reg.R15 ])
            else
                // On AArch64 `Ret` branches to LR instead of popping [SP]; pop both header words
                // (16-byte aligned) and jump to the loaded entry/resume address in R2.
                seqList [
                    Instr(Mc.pop [ Reg.R15; Reg.R2 ])
                    Instr(Mc.jumpReg Reg.R2)
                    Ret ],
                Nil
        // Scratch registers: R0 = new context, R1 = save area, R2 = load area; R3 once saved.
        LabelBlock [
            (switchLabel, seqList [
                loadAtomTo a.Ctx ctx Reg.R0
                loadAtomTo a.Ctx save Reg.R1
                loadAtomTo a.Ctx load Reg.R2
                Context.syncAllocPtr ()
                Instr(Mc.st64 Reg.R1 SaveArea.R3 Reg.R3)
                Instr(Mc.st64 Reg.R1 SaveArea.Fp Reg.FP)
                Instr(Mc.push saves)
                // One push: [SP] = resume address, [SP + 8] = R15 on every target.
                LeaLabel(Reg.R3, resumeLabel)
                Instr(Mc.push [ Reg.R15; Reg.R3 ])
                // SP is not a load/store operand on AArch64, so it goes through R3.
                Instr(Mc.mov Reg.R3 Reg.SP)
                Instr(Mc.st64 Reg.R1 SaveArea.Sp Reg.R3)
                Instr(Mc.ld64 Reg.R3 Reg.R2 SaveArea.Sp)
                Instr(Mc.mov Reg.SP Reg.R3)
                Instr(Mc.ld64 Reg.FP Reg.R2 SaveArea.Fp)
                Instr(Mc.ld64 Reg.R3 Reg.R2 SaveArea.R3)
                Instr(Masm.lea heapBase (Mem.at Reg.R0 contextSize))
                Instr(Mc.ld64 allocPtr Reg.R0 Context.AllocPtr)
                enterStack ])
            // The switch back here set FP, R3, R14 and R12 (from the context, so it is current).
            (resumeLabel, seqList [
                popHeaderRest
                Instr(Mc.pop saves)
                zeroResult () ]) ]
    | _ -> failwith "process_switch takes three arguments"

let private hostMem (field: int) = Mem.at heapBase (Js.Runtime.NativeHostLayout.NativeHost.fromHeapBase field)

module Host = Js.Runtime.NativeHostLayout.NativeHost

/// root_set idx v: strong root table slot `idx` := v (a tagged value word). The table is the
/// host's; it must have more than `idx` slots (RootCount).
let private rootSet (a: InlineEmitArgs) =
    match a.Args with
    | [ idx; v ] ->
        seqList [
            loadAtomTo a.Ctx idx inlineScratch1
            loadAtomTo a.Ctx v inlineScratch2
            Instr(Masm.load W64 false inlineResult (hostMem Host.RootBase))
            Instr(Mc.st64x inlineResult inlineScratch1 8 0 inlineScratch2)
            zeroResult () ]
    | _ -> failwith "root_set takes two arguments"

/// root_get idx: the value in strong root table slot `idx`.
let private rootGet (a: InlineEmitArgs) =
    match a.Args with
    | [ idx ] ->
        seqList [
            loadAtomTo a.Ctx idx inlineScratch1
            Instr(Masm.load W64 false inlineResult (hostMem Host.RootBase))
            Instr(Mc.ld64x inlineResult inlineResult inlineScratch1 8 0) ]
    | _ -> failwith "root_get takes one argument"

/// cleaner_add obj cookie: append (obj, cookie) to the cleaner table; 1, or 0 when the table
/// (with the fired list sharing its capacity) is full.
let private cleanerAdd (a: InlineEmitArgs) =
    match a.Args with
    | [ obj; cookie ] ->
        let full = freshLabel "cl_full"
        let add = freshLabel "cl_add"
        let fin = freshLabel "cl_done"
        LabelBlock [
            (freshLabel "cl_check", seqList [
                Instr(Masm.load W64 false inlineResult (hostMem Host.CleanerCount))
                Instr(Masm.load W64 false inlineScratch1 (hostMem Host.FiredCount))
                Instr(Mc.add inlineScratch1 inlineResult)
                Instr(Masm.load W64 false inlineScratch2 (hostMem Host.CleanerCap))
                Br(Cond.CLess(inlineScratch1, inlineScratch2), add, full) ])
            (add, seqList [
                // inlineScratch1 := entry address (base + count * 16)
                Instr(Masm.load W64 false inlineScratch1 (hostMem Host.CleanerBase))
                Instr(Mc.shlImm inlineResult 4)
                Instr(Mc.add inlineScratch1 inlineResult)
                loadAtomTo a.Ctx obj inlineResult
                Instr(Masm.mov W32 inlineResult inlineResult)
                Instr(Mc.st64 inlineScratch1 0 inlineResult)
                loadAtomTo a.Ctx cookie inlineResult
                Instr(Mc.st64 inlineScratch1 8 inlineResult)
                Instr(Masm.load W64 false inlineResult (hostMem Host.CleanerCount))
                Instr(Mc.addImm inlineResult 1)
                Instr(Masm.store W64 (hostMem Host.CleanerCount) inlineResult)
                Instr(Masm.movImm W64 inlineResult 1L)
                Goto fin ])
            (full, seqList [ zeroResult (); Goto fin ])
            (fin, Nil) ]
    | _ -> failwith "cleaner_add takes two arguments"

/// cleaner_pop_fired (): atomically pop one fired cleaner cookie (LIFO) from FiredBase
/// and zero its slot, or return 0 when FiredCount is 0. Uses a lock-free CAS loop on
/// FiredCount (atomically verifying count > 0 before decrementing so FiredCount can
/// NEVER underflow to -1) and an atomic XCHG on FiredBase[idx] so two concurrent callers
/// can NEVER double-pop the same cookie.
let private cleanerPopFired (a: InlineEmitArgs) =
    match a.Args with
    | [] ->
        let retry = freshLabel "cl_pop_retry"
        let empty = freshLabel "cl_pop_empty"
        let tryCas = freshLabel "cl_pop_cas"
        let take = freshLabel "cl_pop_take"
        let fin = freshLabel "cl_pop_done"
        LabelBlock [
            (retry, seqList [
                Instr(Masm.atomicLoad W64 inlineScratch1 (hostMem Host.FiredCount))
                Instr(Mc.zero inlineScratch2)
                Br(Cond.CGreater(inlineScratch1, inlineScratch2), tryCas, empty) ])
            (tryCas, seqList [
                Instr(Mc.mov inlineScratch2 inlineScratch1)
                Instr(Mc.subImm inlineScratch2 1)
                Instr(Masm.compareExchange W64 inlineResult (hostMem Host.FiredCount) inlineScratch1 inlineScratch2)
                Br(Cond.CCmp(Eq, W64, inlineResult, Rg inlineScratch1), take, retry) ])
            (take, seqList [
                Instr(Masm.load W64 false inlineScratch1 (hostMem Host.FiredBase))
                Instr(Mc.shlImm inlineScratch2 3)
                Instr(Mc.add inlineScratch1 inlineScratch2)
                Instr(Mc.zero inlineScratch2)
                Instr(Masm.atomicRmw AXchg W64 inlineResult (Mem.at inlineScratch1 0) inlineScratch2)
                Goto fin ])
            (empty, seqList [ zeroResult (); Goto fin ])
            (fin, Nil) ]
    | _ -> failwith "cleaner_pop_fired takes no arguments"

/// rbt_heap_leave (): release the shared-heap lock while a scalar helper blocks
/// (returns an opaque token; 0 if the heap was not active). Caller frames keep all
/// live heap roots linked in GcRootSpillBase across the blocking section.
let private rbtHeapLeave (a: InlineEmitArgs) =
    match a.Args with
    | [] ->
        let saves = Reg.R3 :: savedRegs a
        seqList [
            Instr(Mc.push saves)
            Instr(Mc.mov Reg.R3 Reg.SP)
            Instr(Masm.alignSp ())
            CallExternalSym "__rbt_heap_leave"
            Instr(Mc.mov Reg.SP Reg.R3)
            Instr(Mc.mov inlineResult (Abi.ret ()))
            Instr(Mc.pop saves) ]
    | _ -> failwith "rbt_heap_leave takes no arguments"

/// rbt_heap_reenter token: re-acquire the shared-heap lock after rbt_heap_leave and
/// restore R14 (heapBase), root segment, exception state, and R12 (AllocPtr).
let private rbtHeapReenter (a: InlineEmitArgs) =
    match a.Args with
    | [ tok ] ->
        let saves = Reg.R3 :: savedRegs a
        seqList [
            loadAtomTo a.Ctx tok inlineScratch1
            Instr(Mc.push saves)
            Instr(Mc.mov Reg.R3 Reg.SP)
            Instr(Masm.alignSp ())
            Instr(Mc.mov inlineResult inlineScratch1)
            CallExternalSym "__rbt_heap_reenter"
            Instr(Mc.mov Reg.SP Reg.R3)
            Instr(Mc.pop saves)
            zeroResult () ]
    | _ -> failwith "rbt_heap_reenter takes one argument"

/// The address of a runtime stub: an absolute address registered in the JIT build, a symbol in
/// an AOT one.
let private stubAddr (name: string) (a: InlineEmitArgs) =
    match a.Builtins.TryGetAddress name with
    | Some addr -> MovAddrSlot(inlineResult, addr)
    | None -> MovSymAddr(inlineResult, name)

/// Bytes of a closure thunk (x64): mov rdx, rsi; mov rsi, rdi; mov rdi, record;
/// mov rax, rt_closure_entry; jmp rax.
let closureThunkSize = 28

/// closure_thunk_write dst record: write a raw-callable thunk at `dst` (closureThunkSize bytes
/// of executable memory) that enters rt_closure_entry with `record`. The thunk shifts the
/// raw caller's arguments up one register, so a plain SysV caller passes arg1 in RDI and
/// arg2 in RSI (rt_closure_entry takes the record in RDI and the arguments in RSI/RDX).
let private closureThunkWrite (a: InlineEmitArgs) =
    if Target.current <> Target.X64 then failwith "closure_thunk_write: x64 only"
    match a.Args with
    | [ dst; record ] ->
        seqList [
            loadAtomTo a.Ctx dst inlineScratch1
            loadAtomTo a.Ctx record inlineScratch2
            // 48 89 F2: mov rdx, rsi | 48 89 FE: mov rsi, rdi | 48 BF: mov rdi, imm64
            Instr(Masm.movImm W64 inlineResult 0xBF48FE8948F28948L)
            Instr(Mc.st64 inlineScratch1 0 inlineResult)
            Instr(Mc.st64 inlineScratch1 8 inlineScratch2)
            Instr(Masm.movImm W64 inlineResult 0xB848L)          // 48 B8: mov rax, imm64
            Instr(Masm.store W16 (Mem.at inlineScratch1 16) inlineResult)
            stubAddr "rt_closure_entry" a
            Instr(Mc.st64 inlineScratch1 18 inlineResult)
            Instr(Masm.movImm W64 inlineResult 0xE0FFL)          // FF E0: jmp rax
            Instr(Masm.store W16 (Mem.at inlineScratch1 26) inlineResult)
            zeroResult () ]
    | _ -> failwith "closure_thunk_write takes two arguments"

let private builtins : InlineBuiltin list =
    [ inl "ctx_self_addr" (fun _ -> Instr(Masm.lea inlineResult (Mem.at heapBase (-contextSize))))
      inl "ctx_read64" ctxRead64
      inl "ctx_write64" ctxWrite64
      inl "reload_alloc_ptr" (fun _ -> seqList [ Context.reloadAllocPtr (); zeroResult () ])
      inl "gc_slot_bytes" (fun _ -> Instr(Masm.movImm W64 inlineResult 4L))
      inl "obj_addr" objAddr
      inl "copy_packed" copyPacked
      inl "call_raw0" callRaw
      inl "call_raw1" callRaw
      inl "call_raw2" callRaw
      inl "call_raw3" callRaw
      inl "call_raw4" callRaw
      inl "call_raw5" callRaw
      inl "call_raw6" callRaw
      inl "process_switch" processSwitch
      inl "proc_entry_addr" (stubAddr "rt_proc_entry")
      inl "closure_entry_addr" (stubAddr "rt_closure_entry")
      inl "closure_thunk_write" closureThunkWrite
      inl "root_set" rootSet
      inl "root_get" rootGet
      inl "cleaner_add" cleanerAdd
      inl "cleaner_pop_fired" cleanerPopFired
      inl "cleaner_fired_count" (fun _ -> Instr(Masm.load W64 false inlineResult (hostMem Host.FiredCount)))
      inl "cleaner_count" (fun _ -> Instr(Masm.load W64 false inlineResult (hostMem Host.CleanerCount)))
      inl "gc_count" (fun _ -> Instr(Masm.load W64 false inlineResult (hostMem Host.GcCount)))
      inlSafepoint "rbt_heap_leave" rbtHeapLeave
      inlSafepoint "rbt_heap_reenter" rbtHeapReenter ]

/// call_closure0 c / call_closure1 c a: a closure call through the reference at `c`.
let private coreLowering (builtin: SemanticDomains.SemanticBuiltinRef) (args: Core.Expr list) : Core.Expr option =
    let closureAt c = Core.ESemanticBuiltin(HighLang.semanticBuiltinRef Js.IR.SemanticDomains.RuntimeSemantics "heap_ref_from_abs_ptr", [ c ])
    match builtin.Name, args with
    | "call_closure0", [ c ] -> Some(Core.EPlainClosureCall(closureAt c, [ Core.ELit 0L ], ValueSome Js.IR.Types.ValueKind.Int))
    | "call_closure1", [ c; x ] -> Some(Core.EPlainClosureCall(closureAt c, [ x ], ValueSome Js.IR.Types.ValueKind.Int))
    | _ -> None

let private facts name =
    let rootArgs =
        match name with
        | "obj_addr" | "copy_packed" | "cleaner_add" | "rt_copy_graph" -> RootArgsAt [ 0 ]
        | "root_set" -> RootArgsAt [ 1 ]
        | _ -> RootArgsAt []
    let result = if name = "root_get" then ResultIsRoot else ResultIsNonRoot
    name, { packBuiltinFactsOf SemanticDomains.RuntimeSemantics with Result = result; RootArgs = rootArgs }

let pack : Backend.LanguagePack =
    { Backend.generic with
        Name = "native-host"
        SourceInputs = [ "compiler/NativeHost"; "compiler/Runtime/NativeHostLayout.fs" ]
        BuiltinFacts =
            [ for b in builtins -> facts b.Name ]
            @ [ facts "call_closure0"; facts "call_closure1"
                // Runtime builtins (NativeHostRuntime), called, not inline.
                facts "rt_copy_graph"; facts "rt_heap_window_init"; facts "gc_collect"; facts "rt_gc_collect" ]
        CoreLowering = coreLowering
        InlineBuiltins = builtins }
