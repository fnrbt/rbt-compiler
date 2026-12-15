module TestCps.NativeStackChecks

open Js.IR
open Js.IR.Types
open Js.IR.LowIR
open Js.Asm.Backend
open Js.Asm.BackendInterface
open TestRegs

let private registry () =
    Js.Program.ensureJitInitialized() |> ignore
    Js.Compile.Compile.getBuiltinRegistry()

// Each occurrence of the *same* leaf needs its own saved offset and traced
// reference. Fresh IDs are allocated on entry in source order, not in the
// order in which the first-arm spine finishes. Check both the restored use
// and the independent allocation-site liveness table on the rewritten tree.
let private rematRoots depth =
    let builtins = registry ()
    let leaf = LetAllocPtr(ra 3, LetLoad(r 4, W32, Vreg (ra 2), Return(Vreg (r 4))))
    let mutable tree = leaf
    for level = 1 to depth do tree <- CaseRawBool(Lit(int64 level), tree, leaf)
    let input = LetJsNewArray(r 0, [Lit 89L],
                    LetPrim(ra 1, LowBuiltin "heap_abs_from_ref", [Vreg (r 0)],
                        LetPrim(ra 2, LowOp(IAdd W64), [Vreg (ra 1); Lit 8L], tree)))
    let output = (LowCodeGen.rematerializeAddressesForTesting builtins { Functions = []; Main = input }).Main
    printfn "  completed raw address rematerialization"
    let checkLeaf index expr =
        let bad () = failwithf "incorrect rematerialization at allocation %d" index
        match expr with
        | LetPrim(off, LowOp(ISub W64), [Vreg d; Vreg a],
            LetPrim(root, LowBuiltin "gc_addr_to_ref", [Vreg baseReg], LetAllocPtr(alloc, after)))
            when off.Id = 5 + 2 * index && off.Kind = ValueKind.Int && root.Id = off.Id + 1 && root.Kind = ValueKind.Ref &&
                 d = ra 2 && a = ra 1 && baseReg = a && alloc = ra 3 ->
            match after with
            | LetPrim(baseAfter, LowBuiltin "gc_ref_to_addr", [Vreg saved; Vreg old],
                LetPrim(interior, LowOp(IAdd W64), [Vreg restored; Vreg delta],
                    LetLoad(v, W32, Vreg ptr, Return(Vreg ret))))
                when baseAfter = a && old = a && saved = root && restored = baseAfter &&
                     delta = off && interior = d && ptr = interior && v = r 4 && ret = v -> ()
            | _ -> bad ()
        | _ -> bad ()
    let mutable arm =
        match output with
        | LetJsNewArray(_, _, LetPrim(_, LowBuiltin "heap_abs_from_ref", _, LetPrim(_, LowOp(IAdd W64), _, nested))) -> nested
        | _ -> failwith "lost base/interior definitions"
    for level = depth downto 1 do
        match arm with
        | CaseRawBool(Lit n, first, sibling) when n = int64 level -> checkLeaf level sibling; arm <- first
        | _ -> failwithf "lost control arm at depth %d" level
    checkLeaf 0 arm
    let sites = LowCodeGen.computeAllocSafepointRootsForTesting output
    if sites.Length <> depth + 2 || sites.[0].Length <> 0 then failwith "wrong allocation-site count or array entry roots"
    for i = 0 to depth do
        // The old address is an integer argument to gc_ref_to_addr, not a root.
        // Only the compressed reference (neither the address nor its offset)
        // is traced. Check the ordered candidates as well as that distinction.
        match sites.[i + 1] with
        | [| a; off; root |] when a = ra 1 && a.Kind = ValueKind.RawAddr && off.Id = 5 + 2 * i &&
                                  off.Kind = ValueKind.Int && root.Id = off.Id + 1 && root.Kind = ValueKind.Ref -> ()
        | _ -> failwithf "wrong live registers/kinds at allocation %d" i

// Real empty cache slots, a real receiver and two different lookup results.
// Each continuation must return to its own ic_done and then take its first
// branch. The rolling checksum makes dropping or reordering reads observable.
let private structuredReads depth =
    let builtins = registry ()
    let length = Js.Runtime.Builtins.hashPropertyName "length"
    let absent = Js.Runtime.Builtins.hashPropertyName "absentInNativeDepthTest"
    let expectedValue i = if i % 2 = 1 then 17L else Tag.Undefined // length = Smi 2
    let mutable body = Return(Vreg (ri 3))
    for i = depth downto 1 do
        let sum = LetPrim(ri 3, LowOp(IMul W64), [Vreg (ri 3); Lit 31L],
                    LetPrim(ri 3, LowOp(IAdd W64), [Vreg (ri 3); Vreg (r 1)], body))
        let branch = LetPrim(ri 2, LowOp(ICmp(W64, Eq)), [Vreg (r 1); Lit(expectedValue i)],
                         CaseRawBool(Vreg (ri 2), sum, Return(Lit(-int64 i))))
        let hash = if i % 2 = 1 then length else absent
        body <- LetICGet(r 1, Vreg (r 0), hash, int64 (Js.Compile.IcSlots.allocICSlot()), branch)
    let input = LetJsNewArray(r 0, [Lit 89L; Lit 73L], LetAtom(ri 3, Lit 1L, body))
    LowCodeGen.resetGcStackMapDiagnostics()
    let bytes = LowCodeGen.compileProgramToBytes (X64Backend() :> IBackend) builtins { Functions = []; Main = input } true
    let _, frames, _, _, _, _ = LowCodeGen.getGcStackMapDiagnostics()
    if frames < depth then failwithf "only %d root frames for %d cache reads" frames depth
    printfn "  completed structured IC/branch emission (%d reads)" depth
    use region = new Js.Asm.Memory.ExecutableRegion(bytes.Length)
    let fn = region.Write bytes |> Js.Asm.Memory.createDelegate<Js.Compile.Compile.CompiledFuncWithHeap>
    let actual = Js.Compile.Compile.runWithHeapNamedWithoutCheckpoint "structured-ic-branch-depth" fn
    let mutable expected = 1L
    for i = 1 to depth do expected <- expected * 31L + expectedValue i
    if actual <> expected then failwithf "IC/branch checksum: expected 0x%X, got 0x%X" expected actual

let cases : (string * (int -> unit)) list =
    [ "native-remat-root-order", rematRoots
      "native-structured-ic-branches", structuredReads ]
