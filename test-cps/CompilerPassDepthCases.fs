/// Standalone pass inputs: the isolated runner supplies the depth. Never compare,
/// print, or construct an input-sized IR subtree using structural recursion here.
module TestCps.CompilerPassDepthCases

open System
open System.Collections.Generic
open Js.IR
open Js.IR.Types
open Js.IR.Ident
open Js.Asm.Backend
open Js.Asm.BackendInterface
open TestRegs

module C = Core
module G = CfgIR
module P = CpsConvert
module L = Linearity
module Low = LowIR
module A = Js.Asm.StructuredAsm

let private expect message condition = if not condition then failwith message
let private boundary name = printfn "  completed %s" name
let private backend () = X64Backend() :> IBackend
let private withEnv name value action =
    let old = Environment.GetEnvironmentVariable name
    try
        Environment.SetEnvironmentVariable(name, value)
        action ()
    finally Environment.SetEnvironmentVariable(name, old)

// One mutable free variable escapes in the worker. Its env slot must point at
// the very box updated after the closure is made, not a copy of its old value.
let private coreBox depth =
    let cell = withKind ValueKind.Value (src "cell")
    let reader = withKind ValueKind.Int (src "reader")
    let mutable value = C.EVar cell
    for i = 1 to depth do value <- C.EPrim(ISub W64, [value; C.ELit(int64 i)])
    let fn : C.FunDef = { Name = reader; Params = []; Conv = FunConv.plain; Rest = None; Body = C.THalt value }
    let input = C.TSeq([C.SLet(cell, C.ELit 9L)], C.TLetRec([fn], C.TSeq([C.SSet(cell, C.ELit 25L)], C.THalt(C.EFuncAddr reader))))
    let named = CoreUniquify.convert { C.Main = input }
    let converted = ClosureConvert.convert named
    boundary "CoreUniquify / ClosureConvert"
    let cfg = CoreToCFG.convert converted
    boundary "CoreToCFG"
    let worker = List.exactlyOne cfg.Functions
    expect "escaping worker lost its closure env or return kind" (worker.Conv.HasEnv && worker.Name.Kind = ValueSome ValueKind.Int)
    let aliases = Dictionary<Ident, G.Atom>()
    let source = function
        | G.AVar v as atom -> match aliases.TryGetValue v with true, a -> a | _ -> atom
        | a -> a
    let mutable box, closure = None, None
    let mutable stored = false
    let main = cfg.MainBlocks |> List.find (fun b -> b.Id = cfg.MainEntry)
    for stmt in main.Stmts do
        match stmt with
        | G.SLet([v], G.EAtom a) | G.SSet(v, a) -> aliases.[v] <- source a
        | G.SLet([v], G.EAllocBox _) -> box <- Some(G.AVar v)
        | G.SLet([v], G.EMakeClosure(target, [capture])) ->
            expect "closure captured a value, not its unique box" (target = worker.Name && Some(source capture) = box)
            closure <- Some(G.AVar v)
        | G.SStoreBox(ptr, G.AInt 25L) ->
            expect "write to captured box did not follow closure creation" (closure.IsSome && Some(source ptr) = box)
            stored <- true
        | _ -> ()
    match main.Term with
    | G.THalt a -> expect "main did not return the updated cell's closure" (stored && Some(source a) = closure)
    | _ -> failwith "unexpected closure-creating CFG exit"
    aliases.Clear()
    let entry = worker.Blocks |> List.find (fun b -> b.Id = worker.Entry)
    let mutable slot, prev = None, None
    let mutable next = 1
    for stmt in entry.Stmts do
        match stmt with
        | G.SLet([v], G.EAtom a) -> aliases.[v] <- source a
        | G.SLet([v], G.EEnvGet 0) -> slot <- Some(G.AVar v)
        | G.SLet([v], G.ELoadBox a) when Some(source a) = slot -> prev <- Some(G.AVar v)
        | G.SLet([v], G.EOp(ISub W64, [a; G.AInt n])) when Some(source a) = prev && n = int64 next ->
            next <- next + 1
            prev <- Some(G.AVar v)
        | _ -> failwithf "wrong worker operand/slot at subtraction %d" next
    match entry.Term with
    | G.THalt a -> expect "worker result not derived from env slot zero" (next = depth + 1 && Some(source a) = prev)
    | _ -> failwith "unexpected worker CFG exit"

// Unlike an escaping function, a closed local called directly at the unit's
// tail needs neither an env nor a rewrite. Ensure the proof accepts a deep
// function, not just that the general path eventually produces the same code.
let private closedUnit depth =
    let acc, sum = genStated "state" ValueKind.Int, genStated "closed" ValueKind.Int
    let mutable body = C.TReturn [C.EVar acc]
    for i = depth downto 1 do
        body <- C.TSeq([C.SSet(acc, C.EPrim(ISub W64, [C.EVar acc; C.ELit(int64 i)]))], body)
    let fn : C.FunDef = { Name = sum; Params = [acc]; Conv = FunConv.plain; Rest = None; Body = body }
    let unit : C.Module = { Main = C.TLetRec([fn], C.TReturn [C.ECall(C.EFuncAddr sum, [C.ELit 31L])]) }
    expect "closed singleton failed the direct-unit proof" (obj.ReferenceEquals(unit, ClosureConvert.convert unit))

// Mutual direct calls pass the callee's canonical closure. A sibling must
// neither copy the callee's captures nor use its own closure for the call.
let private siblingClosures depth =
    let x, y = genStated "alpha" ValueKind.Value, genStated "beta" ValueKind.Value
    let a, b = genStated "a" ValueKind.Value, genStated "b" ValueKind.Value
    let stop, ptr = genStated "stop" ValueKind.Int, genStated "dst" ValueKind.RawAddr
    let fn name sibling capture : C.FunDef =
        let mutable body = C.TIfRawBool(C.EVar stop, C.THalt(C.EVar capture), C.THalt(C.ECall(C.EFuncAddr sibling, [C.ELit 1L; C.EVar ptr])))
        for i = depth downto 1 do
            body <- C.TSeqTerm(C.THalt(C.ELit 0L), C.TSeq([C.SStore(W8, C.EVar ptr, C.ELit(int64 i))], body))
        { Name = name; Params = [stop; ptr]; Rest = None; Conv = FunConv.plain; Body = body }
    let group = C.TLetRec([fn a b x; fn b a y], C.THalt(C.EJsNewArray [C.EFuncAddr b; C.EFuncAddr a]))
    let cfg = ClosureConvert.convert { C.Main = C.TSeq([C.SLet(x, C.ELit 9L); C.SLet(y, C.ELit 25L)], group) } |> CoreToCFG.convert
    let main = cfg.MainBlocks |> List.find (fun blk -> blk.Id = cfg.MainEntry)
    let captures =
        main.Stmts |> List.choose (function G.SLet([v], G.EMakeClosure(target, caps)) -> Some(target, (v, caps)) | _ -> None) |> Map.ofList
    let ca, layoutA = captures.[a]
    let cb, layoutB = captures.[b]
    let boxOf closure =
        main.Stmts |> List.pick (function G.SStoreBox(box, G.AVar v) when v = closure -> Some box | _ -> None)
    let boxA, boxB = boxOf ca, boxOf cb
    expect "mutual callers captured more than their own value and the callee box"
        (layoutA.Length = 2 && Set.ofList layoutA = Set.ofList [G.AVar x; boxB]
         && layoutB.Length = 2 && Set.ofList layoutB = Set.ofList [G.AVar y; boxA])
    expect "returned sibling closures are out of order" (main.Stmts |> List.exists (function G.SLet([_], G.EJsNewArray [G.AVar v; G.AVar w]) -> v = cb && w = ca | _ -> false))
    expect "lost a sibling" (cfg.Functions.Length = 2)
    for f in cfg.Functions do
        let entry = f.Blocks |> List.find (fun blk -> blk.Id = f.Entry)
        let stores = entry.Stmts |> List.choose (function G.SStore(W8, G.AVar dest, G.AInt n) when dest = ptr -> Some n | _ -> None)
        expect "lost or reordered stores in a sibling" (stores.Length = depth && (stores |> List.indexed |> List.forall (fun (i, v) -> v = int64 (i+1))))
        match entry.Term with
        | G.TIfRawBool(G.AVar flag, thn, els) when flag = stop ->
            let arm id = (f.Blocks |> List.find (fun blk -> blk.Id = id)).Stmts
            let layout, capture, target, targetBox =
                if f.Name = a then layoutA, x, b, boxB else layoutB, y, a, boxA
            let slot = List.findIndex ((=) (G.AVar capture)) layout
            expect "sibling read wrong slot" (arm thn |> List.exists (function G.SLet([_], G.EEnvGet s) -> s = slot | _ -> false))
            let boxSlot = List.findIndex ((=) targetBox) layout
            let boxValue =
                arm els |> List.pick (function G.SLet([v], G.EEnvGet s) when s = boxSlot -> Some v | _ -> None)
            let callee =
                arm els |> List.pick (function G.SLet([v], G.ELoadBox(G.AVar p)) when p = boxValue -> Some v | _ -> None)
            expect "direct sibling call lost the callee's closure or arguments"
                (arm els |> List.exists (function G.SCall(_, t, [G.AVar e; G.AInt 1L; G.AVar dest]) -> t = target && e = callee && dest = ptr | _ -> false))
        | _ -> failwith "wrong branch in sibling"

// One nested reference to a first-class sibling must not cause the other
// matcher-sized siblings to capture its closure box or each other's locals.
let private compactSiblingLayouts _ =
    let common = genStated "common" ValueKind.Value
    let carrier, child = genStated "carrier" ValueKind.Ref, genStated "child" ValueKind.Ref
    let fn name body : C.FunDef = { Name = name; Params = []; Conv = FunConv.plain; Rest = None; Body = body }
    let workers =
        [ for i = 1 to 230 do
            let own = make "workerValue" i |> withKind ValueKind.Value
            let name = make "worker" i |> withKind ValueKind.Ref
            yield own, fn name (C.THalt(C.EJsNewArray [C.EVar common; C.EVar own])) ]
    let _, target = workers.Head
    let nested = fn child (C.THalt(C.EJsNewArray [C.EVar target.Name; C.EFuncAddr carrier]))
    let factory = fn carrier (C.TLetRec([nested], C.THalt(C.EFuncAddr child)))
    let exposed = C.EFuncAddr carrier :: (workers |> List.map (fun (_, f) -> C.EFuncAddr f.Name))
    let defs = C.SLet(common, C.ELit 9L) :: (workers |> List.map (fun (v, f) -> C.SLet(v, C.ELit(int64 f.Name.Ns))))
    let body = C.TSeq([C.SSet(common, C.ELit 25L)], C.THalt(C.EJsNewArray exposed))
    let group = C.TLetRec(factory :: List.map snd workers, body)
    let cfg = ClosureConvert.convert { C.Main = C.TSeq(defs, group) } |> CoreToCFG.convert
    let stmts = (cfg.MainBlocks |> List.find (fun b -> b.Id = cfg.MainEntry)).Stmts
    let allocations =
        stmts |> List.choose (function G.SLet([v], G.EMakeClosure(name, caps)) -> Some(name, (v, caps)) | _ -> None)
        |> Map.ofList
    let commonBox = stmts |> List.pick (function G.SStoreBox(box, G.AInt 25L) -> Some box | _ -> None)
    for own, worker in workers do
        let _, fields = allocations.[worker.Name]
        expect "worker lost its shared mutable box or captured an unrelated field"
            (fields.Length = 2 && Set.ofList fields = Set.ofList [commonBox; G.AVar own])
    let targetClosure, _ = allocations.[target.Name]
    let targetBox =
        stmts |> List.pick (function G.SStoreBox(box, G.AVar v) when v = targetClosure -> Some box | _ -> None)
    expect "factory did not capture exactly the target identity" (snd allocations.[carrier] = [targetBox])
    let factoryFn = cfg.Functions |> List.find (fun f -> f.Name = carrier)
    let factoryStmts = (factoryFn.Blocks |> List.find (fun b -> b.Id = factoryFn.Entry)).Stmts
    let factoryEnv = FunConv.envParam factoryFn.Conv factoryFn.Params |> Option.get
    let self = factoryStmts |> List.pick (function G.SLet([v], G.EAtom(G.AVar e)) when e = factoryEnv -> Some v | _ -> None)
    let sibling = factoryStmts |> List.pick (function G.SLet([v], G.ELoadBox _) -> Some v | _ -> None)
    expect "nested child did not capture the exact enclosing closure values"
        (factoryStmts |> List.exists (function
            | G.SLet([_], G.EMakeClosure(name, caps)) when name = child ->
                caps.Length = 2 && Set.ofList caps = Set.ofList [G.AVar self; G.AVar sibling]
            | _ -> false))

// Feed already closure-converted Core directly so CFG, not ClosureConvert,
// discovers the late requirement through two named, lambda-lifted helpers.
let private lateSiblingCapture _ =
    let x, y, z, late = genStated "x" ValueKind.Value, genStated "y" ValueKind.Value, genStated "z" ValueKind.Value, genStated "late" ValueKind.Value
    let a, b = genStated "caller" ValueKind.Value, genStated "unrelated" ValueKind.Value
    let middle, leaf = genStated "middle" ValueKind.Value, genStated "leaf" ValueKind.Value
    let def name conv pars body : C.FunDef = { Name = name; Params = pars; Conv = conv; Rest = None; Body = body }
    let envConv, envParams = FunConv.addEnv Ident.closureEnv FunConv.plain []
    let funcs =
        [ def a envConv envParams (C.THalt(C.EJsNewArray [C.EEnvGet 0; C.ECall(C.EFuncAddr middle, [])]))
          def b envConv envParams (C.THalt(C.EJsNewArray [C.EEnvGet 0; C.EEnvGet 1]))
          def middle FunConv.plain [] (C.THalt(C.ECall(C.EFuncAddr leaf, [])))
          def leaf FunConv.plain [] (C.THalt(C.EVar late)) ]
    let constructors = C.THalt(C.EJsNewArray [C.EMakeClosure(a, [C.EVar x]); C.EMakeClosure(b, [C.EVar y; C.EVar z])])
    let vars = [x; y; z; late] |> List.mapi (fun i v -> C.SLet(v, C.ELit(int64 i)))
    let cfg = CoreToCFG.convert { C.Main = C.TSeq(vars, C.TLetRec(funcs, constructors)) }
    let stmts = (cfg.MainBlocks |> List.find (fun block -> block.Id = cfg.MainEntry)).Stmts
    let layouts =
        stmts |> List.choose (function G.SLet([_], G.EMakeClosure(name, caps)) -> Some(name, caps) | _ -> None)
        |> Map.ofList
    expect "CFG appended the late capture to the wrong layout"
        (layouts.[a] = [G.AVar x; G.AVar late] && layouts.[b] = [G.AVar y; G.AVar z])
    let entry name =
        let f = cfg.Functions |> List.find (fun f -> f.Name = name)
        (f.Blocks |> List.find (fun b -> b.Id = f.Entry))
    expect "caller did not load and forward the late argument from its own base offset"
        (((entry a).Stmts |> List.exists (function G.SLet([v], G.EEnvGet 1) when v = late -> true | _ -> false))
         && ((entry a).Stmts |> List.exists (function G.SCall(_, t, [G.AVar v]) -> t = middle && v = late | _ -> false)))
    expect "lifted helpers lost the transitive late argument"
        (((entry middle).Stmts |> List.exists (function G.SCall(_, t, [G.AVar v]) -> t = leaf && v = late | _ -> false))
         && (entry leaf).Term = G.THalt(G.AVar late))

// The value does not exist when the closure is allocated. A capture reached
// only through sibling calls must still see the box populated by the body.
let private transitiveLateBox _ =
    let late = genStated "late" ValueKind.Value
    let caller, middle, leaf = genStated "caller" ValueKind.Value, genStated "middle" ValueKind.Value, genStated "leaf" ValueKind.Value
    let def name expr : C.FunDef =
        { Name = name; Params = []; Conv = FunConv.plain; Rest = None; Body = C.THalt expr }
    let call name = C.ECall(C.EFuncAddr name, [])
    let funcs = [def caller (call middle); def middle (call leaf); def leaf (C.EVar late)]
    let body = C.TSeq([C.SLet(late, C.ELit 42L)], C.THalt(C.EFuncAddr caller))
    let cfg = ClosureConvert.convert { C.Main = C.TLetRec(funcs, body) } |> CoreToCFG.convert
    let stmts = (cfg.MainBlocks |> List.find (fun b -> b.Id = cfg.MainEntry)).Stmts
    let lateBox = stmts |> List.pick (function G.SStoreBox(box, G.AInt 42L) -> Some box | _ -> None)
    let leafClosure, leafCapture =
        stmts |> List.pick (function G.SLet([v], G.EMakeClosure(name, [cap])) when name = leaf -> Some(v, cap) | _ -> None)
    let leafBox = stmts |> List.pick (function G.SStoreBox(box, G.AVar v) when v = leafClosure -> Some box | _ -> None)
    expect "transitive capture did not retain the value's late-initialized box" (leafCapture = lateBox)
    expect "caller did not retain the closure that supplies the transitive value"
        (stmts |> List.exists (function
            | G.SLet([_], G.EMakeClosure(name, [cap])) -> name = caller && cap = leafBox
            | _ -> false))
    let instructions name =
        let f = cfg.Functions |> List.find (fun f -> f.Name = name)
        (f.Blocks |> List.find (fun b -> b.Id = f.Entry)).Stmts
    let callerBox =
        instructions caller |> List.pick (function G.SLet([v], G.EEnvGet 0) -> Some v | _ -> None)
    let middleBody = instructions middle
    let forwarded =
        middleBody |> List.pick (function G.SLet([v], G.ELoadBox p) when p = leafBox -> Some v | _ -> None)
    expect "direct calls did not forward the closure box and then the canonical environment"
        ((instructions caller |> List.exists (function G.SCall(_, t, [G.AVar v]) -> t = middle && v = callerBox | _ -> false))
         && (middleBody |> List.exists (function G.SCall(_, t, [G.AVar v]) -> t = leaf && v = forwarded | _ -> false)))

let private captureVariables fields =
    fields |> List.map (function C.EVar v -> v | _ -> failwith "expected a captured variable") |> Set.ofList

// A handler-only closure exposes three distinct lifetimes: an incoming
// parameter, a let inside the loop, and the exception at handler entry.
let private compoundBoxScopes depth =
    let value n = genStated n ValueKind.Value
    let owner, reader = value "boxOwner", value "boxReader"
    let arg, local, caught = value "boxArg", value "boxLocal", value "boxCaught"
    let fn name pars body : C.FunDef =
        { Name = name; Params = pars; Rest = None; Conv = FunConv.plain; Body = body }
    let read = fn reader [] (C.THalt(C.EJsNewArray [C.EVar arg; C.EVar local; C.EVar caught]))
    let handler =
        C.TSeq([C.SSet(caught,C.ELit 4L)],C.TLetRec([read],C.THalt(C.EFuncAddr reader)))
    let protectedBody = C.TSeq([C.SSet(local,C.ELit 3L)], C.THalt(C.EVar arg))
    let mutable iteration =
        C.TSeq([C.SLet(local,C.ELit 2L)],
            C.TIfRawBool(C.EVar arg, C.THalt(C.EVar local), C.TTry(protectedBody,caught,handler)))
    for _ = 1 to depth do iteration <- C.TBlock iteration
    let body = C.TSeq([C.SSet(arg,C.ELit 1L)], C.TSeqTerm(C.THalt(C.EVar arg), C.TLoop iteration))
    let input = C.TLetRec([fn owner [arg] body], C.THalt(C.EFuncAddr owner))
    let result = ClosureConvert.convert { C.Main = input }
    let rec findOwner = function
        | C.TLetRec([f],_) when f.Name = owner -> f.Body
        | C.TSeq(_,tail) -> findOwner tail
        | _ -> failwith "lost owner of compound boxes"
    let argBox, loopBody =
        match findOwner result.Main with
        | C.TSeq([C.SLet(box,C.EAllocBox(C.EVar seed))],
            C.TSeq([C.SStoreBox(C.EVar ptr,C.ELit 1L)],
                C.TSeqTerm(C.THalt(C.ELoadBox(C.EVar first)),C.TLoop loop))) ->
            expect "prefix and earlier sibling lost the incoming parameter box" (seed = arg && ptr = box && first = box)
            box, loop
        | _ -> failwith "parameter box did not dominate the loop"
    let localBox, mutableBody =
        match loopBody with
        | C.TSeq([C.SLet(box,C.EAllocBox C.EUndefined)],rest) -> box,rest
        | _ -> failwith "loop-local box was not freshly allocated per iteration"
    let mutable inner = mutableBody
    for _ = 1 to depth do
        match inner with C.TBlock next -> inner <- next | _ -> failwith "lost loop block"
    match inner with
    | C.TSeq([C.SStoreBox(C.EVar init,C.ELit 2L)],
        C.TIfRawBool(C.ELoadBox(C.EVar test),C.THalt(C.ELoadBox(C.EVar yes)),
            C.TTry(C.TSeq([C.SStoreBox(C.EVar write,C.ELit 3L)],C.THalt(C.ELoadBox(C.EVar outer))),exn,
                C.TSeq([C.SLet(exnBox,C.EAllocBox(C.EVar seed))],
                    C.TSeq([C.SStoreBox(C.EVar exnPtr,C.ELit 4L)],
                        C.TLetRec(_,C.TSeq([C.SLet(_,C.EMakeClosure(name,caps))],_))))))) ->
        expect "conditional and protected writes did not share the right cells"
            (init = localBox && test = argBox && yes = localBox && write = localBox && outer = argBox)
        expect "handler closed over a stale or uninitialized cell"
            (exn = caught && seed = caught && exnPtr = exnBox && name = reader &&
             caps.Length = 3 && captureVariables caps = Set.ofList [argBox; localBox; exnBox])
    | _ -> failwith "missing boxed branch or handler accesses"

let private recursiveCaptureComponents _ =
    let value n = genStated n ValueKind.Value
    let a,b,c,d = value "cycleA",value "cycleB",value "entryC",value "independentD"
    let x,y,z = value "cycleX",value "cycleY",value "independentZ"
    let fn name body : C.FunDef =
        { Name = name; Params = []; Rest = None; Conv = FunConv.plain; Body = body }
    let call name = C.THalt(C.ECall(C.EFuncAddr name,[]))
    let cycle name v next = fn name (C.TIfRawBool(C.EVar v,C.THalt(C.EVar v),call next))
    let group = [cycle a x b; cycle b y a; fn c (call a); fn d (C.THalt(C.EVar z))]
    let defs = [C.SLet(x,C.ELit 1L); C.SLet(y,C.ELit 2L); C.SLet(z,C.ELit 3L)]
    let input = C.TSeq(defs,C.TLetRec(group,C.THalt(C.EJsNewArray [C.EFuncAddr c; C.EFuncAddr d])))
    match (ClosureConvert.convert { C.Main = input }).Main with
    | C.TSeq(_,C.TLetRec(_,C.TSeq([C.SLet(_,C.EMakeClosure(first,fields)); C.SLet(_,C.EMakeClosure(second,[C.EVar own]))],_))) ->
        expect "recursive component lost or leaked captures"
            (first = c && second = d && own = z && fields.Length = 2 &&
             captureVariables fields = Set.ofList [x; y])
    | _ -> failwith "plain recursive helpers unexpectedly became closure objects"

// Reassigning a function binding must change what an already created
// sibling calls, not just the variable in the group's continuation.
let private reassignedSibling _ =
    let value n = genStated n ValueKind.Value
    let a,b,reader = value "original",value "replacement",value "callCurrent"
    let fn name expr : C.FunDef =
        { Name = name; Params = []; Rest = None; Conv = FunConv.plain; Body = C.THalt expr }
    let defs = [fn a (C.ELit 1L); fn b (C.ELit 2L); fn reader (C.ECall(C.EFuncAddr a,[]))]
    let body = C.TSeq([C.SSet(a,C.EFuncAddr b)], C.THalt(C.EFuncAddr reader))
    let result = ClosureConvert.convert { C.Main = C.TLetRec(defs,body) }
    match result.Main with
    | C.TSeq([C.SLet(cell,C.EAllocBox C.EUndefined)],
        C.TLetRec(fs,C.TSeq(stmts,C.TSeq([C.SStoreBox(C.EVar dst,C.EVar replacement)],_)))) ->
        let binding name =
            stmts |> List.pick (function C.SLet(v,C.EMakeClosure(n,xs)) when n = name -> Some(v,xs) | _ -> None)
        expect "reassignment bypassed the cell captured by the sibling"
            (cell = dst && fst (binding b) = replacement && captureVariables (snd (binding reader)) = Set.singleton cell)
        let rec callsCurrent = function
            | C.TSeq(_,tail) -> callsCurrent tail
            | C.THalt(C.EInternalClosureCall(C.ELoadBox(C.EEnvGet 0),[],_)) -> true
            | _ -> false
        expect "sibling still called the original code after reassignment"
            (callsCurrent (fs |> List.find (fun f -> f.Name = reader)).Body)
    | _ -> failwith "missing shared mutable function binding"

// QuoteLang emits the same generated callback label for unrelated local
// definitions. Neither their captures nor their box allocations are shared.
let private repeatedCallbackLabels _ =
    let value n = genStated n ValueKind.Value
    let callback = value "fulfilled"
    let factory name local seed : C.FunDef =
        let child : C.FunDef =
            { Name = callback; Params = []; Rest = None; Conv = FunConv.plain
              Body = C.THalt(C.EVar local) }
        { Name = name; Params = []; Rest = None; Conv = FunConv.plain
          Body = C.TSeq([C.SLet(local,C.ELit seed); C.SSet(local,C.ELit(seed + 1L))],
                         C.TLetRec([child], C.THalt(C.EFuncAddr callback))) }
    let a = factory (value "firstFactory") (value "firstLocal") 1L
    let b = factory (value "secondFactory") (value "secondLocal") 3L
    let input = C.TLetRec([a;b],C.THalt(C.EJsNewArray [C.EFuncAddr a.Name; C.EFuncAddr b.Name]))
    let result = ClosureConvert.convert { C.Main = input }
    let check (f: C.FunDef) =
        match f.Body with
        | C.TSeq([C.SLet(cell,C.EAllocBox C.EUndefined)],
            C.TSeq([C.SStoreBox(C.EVar init,_); C.SStoreBox(C.EVar update,_)],
                C.TLetRec(_,C.TSeq([C.SLet(_,C.EMakeClosure(target,[C.EVar capture]))],_)))) ->
            expect "callback used the other factory's box"
                (target = callback && init = cell && update = cell && capture = cell)
            cell
        | _ -> failwith "callback box escaped its owning factory"
    match result.Main with
    | C.TLetRec([first;second],C.TSeq([C.SLet(_,C.EMakeClosure(_,[])); C.SLet(_,C.EMakeClosure(_,[]))],_)) ->
        expect "unrelated callbacks shared one cell" (check first <> check second)
    | _ -> failwith "a factory captured another factory's local at module entry"

// Feed CoreToCFG directly: ClosureConvert normally supplies the missing env.
// A real capture and a direct caller select lambda lifting. The unexpected
// reads lie on opposite sides of a deep left spine, in non-numeric slot order.
let private lambdaLiftedEnvDiagnostic depth =
    let capture = genStated "outer" ValueKind.Int
    let name = genStated "reader" ValueKind.Int
    let read slot = C.TSeq([C.SDo(C.EEnvGet slot)], C.THalt C.EUndefined)
    let mutable left = read 17
    for _ = 1 to depth do left <- C.TSeqTerm(left, C.THalt C.EUndefined)
    let fn : C.FunDef =
        { Name = name; Params = []; Conv = FunConv.plain; Rest = None
          Body = C.TSeqTerm(left, C.TSeqTerm(read 3, C.THalt(C.EVar capture))) }
    let input = C.TSeq([C.SLet(capture, C.ELit 9L)], C.TLetRec([fn], C.THalt(C.ECall(C.EFuncAddr name, []))))
    let buffer = Array.zeroCreate<char> 1024
    let mutable count = 0
    use sink =
        { new IO.TextWriter() with
            override _.Encoding = Text.Encoding.UTF8
            override _.Write(ch: char) =
                if count = buffer.Length then failwith "lambda-lift diagnostic exceeded capture bound"
                buffer.[count] <- ch
                count <- count + 1 }
    let old = Console.Error
    let cfg =
        try
            Console.SetError sink
            CoreToCFG.convert { C.Main = input }
        finally Console.SetError old
    let lifted = List.exactlyOne cfg.Functions
    expect "diagnostic fixture did not lambda-lift its free variable"
        (lifted.Name = name && not lifted.Conv.HasEnv && lifted.Params = [capture] && lifted.CaptureCount = 1)
    let lines = String(buffer, 0, count).Split([| Environment.NewLine |], StringSplitOptions.RemoveEmptyEntries)
    let prefix = "[coretocfg-diag] lambdaLifted-core-envget "
    match lines with
    | [|header; first; second|] ->
        expect "missing lambda-lift diagnostic header" (header.StartsWith("[coretocfg-diag] site=lambdaLifted ", StringComparison.Ordinal))
        expect "lambda-lift diagnostic lost or reordered environment reads"
            (first = prefix + "SDo(EEnvGet(17))" && second = prefix + "SDo(EEnvGet(3))")
    | _ -> failwithf "expected one lambda-lift header and two slot diagnostics; got %d lines" lines.Length

// A long sequence of *distinct groups* in continuation position. Each is
// closed: unlike the mutable/escaping input this needs no closure allocation.
let private coreGroups depth =
    let mutable body = C.THalt(C.ELit 617L)
    for i = depth downto 1 do
        let fn : C.FunDef =
            { Name = make "leaf" i; Params = []; Conv = FunConv.plain; Rest = None; Body = C.THalt(C.ELit(int64 i)) }
        body <- C.TLetRec([fn], body)
    let cfg = CoreToCFG.convert { C.Main = body }
    let seen = HashSet<int>()
    for f in cfg.Functions do
        let entry = f.Blocks |> List.find (fun b -> b.Id = f.Entry)
        match entry.Term with
        | G.THalt(G.AInt n) when n = int64 f.Name.Ns && n >= 1L && n <= int64 depth && seen.Add f.Name.Ns -> ()
        | _ -> failwith "lost definition, identity or body in consecutive TLetRec groups"
    expect "wrong group count or main continuation" (seen.Count = depth && (cfg.MainBlocks |> List.exists (fun b -> b.Id = cfg.MainEntry && b.Term = G.THalt(G.AInt 617L))))

// CpsEmit puts the *rest of the statement list* in each call-return
// continuation definition. Following LLetCont.body instead would visit just
// one call. At depth 1 the second callee is still reached only via contBody.
let private callReturns depth =
    let first, next = genStated "first" ValueKind.Int, genStated "next" ValueKind.Int
    let result i = make "result" (2+i) |> withKind ValueKind.Int
    let n = depth + 1
    let stmts = [ for i in 0 .. n-1 -> G.SCall(result i, (if i = 0 then first else next), [G.AInt(int64 i)]) ]
    let block : G.CoreBlock = { Id = 0; Stmts = stmts; Term = G.THalt(G.AVar(result (n-1))) }
    let cfg = CFG.buildCFG (src "entry") [] FunConv.plain 0 [block] |> CFG.computePreds
    let dom = Dominators.computeDominators cfg
    let emitted = CpsEmit.emitMain (SSA.constructSSA cfg dom) dom
    boundary "CpsEmit"
    let arg = genStated "arg" ValueKind.Int
    let fn name : P.CpsFunDef = { Name = name; Params = [arg]; Conv = FunConv.plain; Body = P.CpsHalt(P.CpsVar arg) }
    let linear = L.linearizeProgram { Functions = [fn first; fn next]; Main = emitted }
    let mutable cursor = linear.Main
    let mutable last = None
    for i = 0 to n-1 do
        match cursor with
        | L.LLetCont(k, [p], L.OneShot, def, L.LCall(tmp, target, [L.LConst a], L.LAppCont(j, [L.LVar returned])))
            when k = j && tmp = returned && tmp.Kind = ValueSome ValueKind.Int && p.Kind = tmp.Kind && a = int64 i && target = (if i = 0 then first else next) ->
            cursor <- def
            last <- Some p
        | _ -> failwithf "incorrect one-shot call target/result at %d" i
    match cursor with L.LHalt(L.LVar v) when Some v = last -> () | _ -> failwith "wrong final call result"
    boundary "Linearity"
    let low = withEnv "JS_LOWIR_INLINE_ONESHOT" "1" (fun () -> LowerToLowIR.lowerProgram linear true false)
    expect "call confined to a return continuation was missed in direct-call pre-scan" (low.Functions.Length = 2 && List.forall (fun (f: Low.FunDef) -> f.DirectCallAbi) low.Functions)
    let mutable body = low.Main
    let mutable ret = None
    for i = 0 to n-1 do
        match body with
        | Low.Call(v, target, [Low.Lit arg], tail) when target = toLabel (if i = 0 then first else next) && arg = int64 i && v.Kind = ValueKind.Int ->
            ret <- Some v
            body <- tail
        | _ -> failwithf "wrong lowered call at %d" i
    match body with Low.Return(Low.Vreg v) when Some v = ret -> () | _ -> failwith "wrong lowered return register"

let private escapingSlots depth =
    let cap i = make "capture" (i+2) |> withKind (if i % 2 = 0 then ValueKind.Value else ValueKind.Ref)
    let k, arg = genStated "escape" ValueKind.Ref, genStated "argument" ValueKind.Value
    let mutable def = P.CpsHalt(P.CpsVar arg)
    // Use variables in the reverse of slot order. Reusing occurrence order would
    // still produce a well-shaped closure; check both sides of every slot.
    for i = 0 to depth-1 do def <- P.CpsStore(W32, P.CpsConst(int64 i), P.CpsVar(cap i), def)
    let fn : P.CpsFunDef =
        { Name = genStated "make" ValueKind.Ref; Params = List.init depth cap; Conv = FunConv.plain
          Body = P.CpsLetCont(k, [arg], P.Escaping, def, P.CpsHalt(P.CpsVar k)) }
    let prog = L.linearizeProgram { Functions = [fn]; Main = P.CpsHalt(P.CpsConst 3L) }
    match (List.exactlyOne prog.Functions).Body with
    | L.LLetCont(name, [env; p], L.Escaping true, def, L.LLetMakeClosure(v, target, caps, L.LHalt(L.LVar ret))) ->
        expect "escaping closure lost identity, parameter or env kind" (name = k && p = arg && env.Kind = ValueSome ValueKind.Ref && v = k && target = k && ret = k)
        let mutable rest = caps
        let mutable body = def
        for i = 0 to depth-1 do
            match rest, body with
            | L.LVar c :: tail, L.LLetEnvGet(x, e, slot, b) when c = cap i && c.Kind = (cap i).Kind && x = c && x.Kind = c.Kind && e = env && slot = i ->
                rest <- tail
                body <- b
            | _ -> failwithf "capture/load mismatch at slot %d" i
        expect "spurious escaping capture" rest.IsEmpty
        for i = depth-1 downto 0 do
            match body with
            | L.LStore(W32, L.LConst addr, L.LVar x, b) when addr = int64 i && x = cap i -> body <- b
            | _ -> failwithf "escaping continuation reordered store %d" i
        match body with L.LHalt(L.LVar x) when x = arg -> () | _ -> failwith "escaping continuation lost argument"
    | _ -> failwith "escaping continuation did not acquire an environment"

// The inlinable body is tiny. Its caller is not: the call lies at the end of
// a first-arm spine, followed by a long chain of observable writes. Keep the
// caller reachable only through its address (also exercises reference scans).
let private smallInliner depth =
    let leaf : Low.FunDef =
        { Name = "tiny"; Params = []; ThisParam = false; EnvParam = false; DirectCallAbi = true
          Body = Low.Return(Low.Lit 73L) }
    let ptr, condition = Low.Vreg(ra 0), Low.Vreg(ri 1)
    let mutable large = Low.Call(ri 2, "tiny", [], Low.Store(W8, ptr, Low.Vreg(ri 2), Low.Return(Low.Lit 701L)))
    for i = depth downto 1 do large <- Low.Store(W8, ptr, Low.Lit(int64 (i % 251)), large)
    for i = depth downto 1 do large <- Low.CaseRawBool(condition, large, Low.Return(Low.Lit(int64 i)))
    let writer = { leaf with Name = "writer"; Params = [ra 0; ri 1]; Body = large }
    let program : Low.Program =
        { Functions = [leaf; writer]; Main = Low.LetFuncAddr(ra 0, writer.Name, Low.Return(Low.Vreg(ra 0))) }
    withEnv "JS_LOWIR_INLINE_DIRECT" "1" (fun () ->
        for whole in [false; true] do
            let contract = { ProgramOptimizationContract.openWorld with WholeProgram = whole }
            let optimized, stats = withEnv "JS_LOWIR_INLINE_SIMPLE_DIRECT" (if whole then "0" else "1") (fun () -> LowIROptimize.optimizeProgramWithContractAndStats contract program)
            expect "wrong inline or address-retention decision" (stats.DirectCallsInlined = 1L && (List.map (fun (f: Low.FunDef) -> f.Name) optimized.Functions = ["writer"]))
            let mutable body = (List.exactlyOne optimized.Functions).Body
            for i = 1 to depth do
                match body with
                | Low.CaseRawBool(c, thn, Low.Return(Low.Lit n)) when c = condition && n = int64 i -> body <- thn
                | _ -> failwithf "inliner moved or lost arm %d" i
            for i = 1 to depth do
                match body with
                | Low.Store(W8, p, Low.Lit v, b) when p = ptr && v = int64 (i % 251) -> body <- b
                | _ -> failwithf "inliner reordered store %d" i
            match body with
            | Low.Store(W8, p, Low.Lit 73L, Low.Return(Low.Lit 701L)) when p = ptr -> ()
            | _ -> failwith "inlined value was not stored before returning")

let private forwarders depth =
    let emit cycle =
        let blocks : A.CBlock[] = Array.init (depth + 1) (fun i ->
            { Insns = ResizeArray(); BlockRefs = []
              Term = Some(if i < depth then A.CJmp(i+1) elif cycle then A.CJmp 0 else A.CRet) })
        let labels = Dictionary<string,int>()
        labels.Add("entry", 0)
        let func : A.CFunc = { Blocks = blocks; Entry = 0; LabelMap = labels; PlacementRoots = Set.empty }
        let code, sites, offsets = A.emitWithSites (backend()) func
        expect "unexpected forwarder relocation or entry offset" (sites.IsEmpty && offsets.["entry"] = 0)
        code
    // Byte checks: x64 encodings (ret, jmp $).
    if Js.Asm.Target.current = Js.Asm.Target.X64 then
        expect "acyclic path must fold to ret" (emit false = [|0xC3uy|])
        expect "cycle must fold to backward self jump" (emit true = [|0xEBuy; 0xFEuy|])
    else
        emit false |> ignore
        emit true |> ignore

// Leaving the inner protected region via a nonlocal goto must pop exactly
// one catch frame. Throwing immediately afterwards distinguishes the handlers.
let private nativeCatch structured depth =
    Js.Program.ensureJitInitialized() |> ignore
    let mutable spine = Low.Goto "throwOutside"
    for i = depth downto 1 do
        spine <- Low.LetPrim(ri 0, Low.LowOp(IAdd W64), [Low.Vreg(ri 0); Low.Lit 8L], spine)
    let inner = Low.PushCatchFrame(Low.Lit 0L, "wrongHandler", Low.MultiLabel ["innerEntry", [], Low.Goto "innerLocal"; "innerLocal", [], spine], Low.Return(Low.Lit -7L))
    let outer = Low.PushCatch("caught", Low.MultiLabel ["outerEntry", [], inner; "throwOutside", [], Low.ThrowWithUnwind(Low.Lit 0L, Low.Vreg(ri 0))])
    let program : Low.Program =
        { Functions = []; Main = Low.MultiLabel ["entry", [], Low.LetAtom(ri 0, Low.Lit 1L, outer); "caught", [], Low.LetPrim(r 1, Low.LowBuiltin "load_exn_value", [], Low.Return(Low.Vreg(r 1)))] }
    let builtins = Js.Compile.Compile.getBuiltinRegistry()
    let bytes =
        if structured then LowCodeGen.compileProgramToBytes (backend()) builtins program true
        else
            let bytes, _, _ = LowCodeGen.compileProgramToBytesWithSites (backend()) builtins program true
            bytes
    boundary (if structured then "structured native emission" else "primary native emission")
    // AddrPatch slots already hold their full-width target. The optional rel32
    // shortening applied by the runtime's code cache is unnecessary here.
    use region = new Js.Asm.Memory.ExecutableRegion(bytes.Length)
    let entry = region.Write bytes |> Js.Asm.Memory.createDelegate<Js.Compile.Compile.CompiledFuncWithHeap>
    let actual = Js.Compile.Compile.runWithHeapNamedWithoutCheckpoint "compiler-depth-catch" entry
    expect "throw reached the wrong catch or lost its payload" (actual = 1L + int64 depth * 8L)

let private packDefinition depth =
    let k i = make "ret" (2+i)
    let agg, item = genStated "a" ValueKind.Ref, genStated "item" ValueKind.Int
    let prim name = L.LSemanticBuiltin(HighLang.semanticBuiltinRef SemanticDomains.FSharpSemantics name)
    let mutable input = L.LLetPrim(agg, prim "fsharp_array_new:gc=0", [L.LConst 13L; L.LConst 73L], L.LLetPrim(item, prim "fsharp_array_get_index", [L.LVar agg; L.LConst 1L], L.LHalt(L.LVar item)))
    for i = depth downto 1 do input <- L.LLetCont(k i, [], L.OneShot, input, L.LAppCont(k i, []))
    let prog : L.LProgram = { Functions = []; Main = input }
    let optimized = withEnv "JS_LINEAR_FSHARP_AGG" "1" (fun () -> (prog, Js.FSharpBackend.LinearPasses.programPasses) ||> List.fold (fun p pass -> pass.Run p))
    let mutable body = optimized.Main
    for i = 1 to depth do
        match body with
        | L.LLetCont(name, [], L.OneShot, def, L.LAppCont(target, [])) when name = k i && target = name -> body <- def
        | _ -> failwithf "pack changed continuation scope at %d" i
    match body with
    | L.LLetVal(v, L.LConst 73L, L.LHalt(L.LVar x)) when v = item && x = v -> ()
    | _ -> failwith "pack did not forward the selected field inside contBody"

let private packNoByteLane depth =
    let mutable tree = Low.Return(Low.Lit -1L)
    for i = depth downto 1 do tree <- Low.CaseRawBool(Low.Vreg(ri 0), tree, Low.Return(Low.Lit(int64 i)))
    let mutable result = tree
    withEnv "JS_LOWIR_OPT_BYTE_ARRAY_LANES" "1" (fun () ->
        for pass in Js.FSharpBackend.LowIRPasses.afterCse do
            let next, stats = pass.Run result
            expect "spurious byte-lane match" (stats.ByteArrayLaneReadsFolded = 0L)
            result <- next)
    for i = 1 to depth do
        match result with
        | Low.CaseRawBool(Low.Vreg cond, thn, Low.Return(Low.Lit n)) when cond = ri 0 && n = int64 i -> result <- thn
        | _ -> failwithf "wrong no-match branch at %d" i
    match result with Low.Return(Low.Lit -1L) -> () | _ -> failwith "lost no-match terminal"

// Use freshly constructed equal operands, not the same expression object.
// The first pair must cancel. The surviving spine must retain its widths and
// right operands through the optimizer's subsequent unchanged pass.
let private packFixedPoint depth =
    let x, y = genStated "x" ValueKind.Int, genStated "y" ValueKind.Int
    let width i = if i % 2 = 0 then W32 else W64
    let spine id =
        let mutable e = HighLang.Var id
        for i = 1 to depth do e <- HighLang.Op(IXor(width i), [e; HighLang.lit (int64 i)])
        e
    let cancelled = HighLang.Op(ISub W64, [HighLang.Op(IAdd W64, [spine x; HighLang.Var y]); spine x])
    let m = HighLangOptimize.optimizeModule { Main = HighLang.Op(IOr W64, [cancelled; spine y]) }
    match m.Main with
    | HighLang.Op(IOr W64, [HighLang.Var v; tail]) when v = y ->
        let mutable body = tail
        for i = depth downto 1 do
            match body with
            | HighLang.Op(IXor w, [b; HighLang.Lit(HighLang.LInt n)]) when w = width i && n = int64 i -> body <- b
            | _ -> failwithf "pack changed operator, width or operand order at %d" i
        match body with HighLang.Var v when v = y -> () | _ -> failwith "lost unchanged operand"
    | _ -> failwith "pack did not cancel two independently built equal trees"

let private packFloatSeeds depth =
    let alias, raw, count = genStated "copy" ValueKind.Float, genStated "bits" ValueKind.Float, genStated "count" ValueKind.Int
    let mutable e = C.EIntrinsic(FloatToInt, [C.EVar alias])
    for _ = 1 to depth do e <- C.EPrim(IXor W64, [C.EVar count; e])
    let term = C.TSeq([C.SLet(alias, C.EVar raw)], C.THalt e)
    let actual = Js.FSharpBackend.ClosureBoxes.rawFloatBoxHook.Analyze term
    expect "raw float argument or its copy was missed, or integer was misclassified" (actual = Set.ofList [raw; alias])

let private orderedRootMaps depth =
    let mutable tree = Low.Return(Low.Lit 3L)
    for i = depth downto 1 do
        let root = Low.VReg.stated (2*i) (if i % 2 = 0 then ValueKind.Ref else ValueKind.Value)
        let result = r (2*i+1)
        // A separate vreg at every allocation distinguishes equal counts with
        // transposed maps. Bind it in its arm so live sets stay of bounded size.
        let leaf = Low.LetAtom(root, Low.Lit 0L, Low.LetJsNewArray(result, [Low.Vreg root], Low.Return(Low.Vreg result)))
        tree <- Low.CaseRawBool(Low.Vreg(ri 0), tree, leaf)
    let maps = LowCodeGen.computeAllocSafepointRoots tree
    expect "wrong number of allocation root maps" (maps.Length = depth)
    for i = 1 to depth do
        let kind = if i % 2 = 0 then ValueKind.Ref else ValueKind.Value
        match maps.[depth-i] with
        | [|v|] when v.Id = 2*i && v.Kind = kind -> ()
        | _ -> failwithf "wrong allocation root or kind for branch %d" i

let private asmScopes depth =
  // Raw x64 instruction bytes (mov al, imm8 / nop / ret): x64 only.
  if Js.Asm.Target.current = Js.Asm.Target.X64 then
    let instruction i = A.Instr [|0xB0uy; byte (i % 251)|] // mov al, imm8
    let mutable left, right = A.Nil, A.Nil
    for i = 1 to depth do left <- A.Seq(left, instruction i)
    for i = depth downto 1 do right <- A.Seq(instruction i, right)
    for _ = 1 to depth do left <- A.LabelBlock ["local", left]
    // Keep entry addressable: otherwise branch folding bypasses its empty
    // forwarding block and places that exported alias after the return.
    let entry = A.Seq(A.Instr [|0x90uy|], A.Seq(left, A.Goto "exit"))
    let code = A.compile (backend()) "scopes" (A.LabelBlock ["entry", entry; "exit", A.Seq(right, A.Ret)])
    expect "unexpected instruction/branch bytes after scope flattening" (code.Length = 4*depth + 2 && code.[0] = 0x90uy && code.[4*depth+1] = 0xC3uy)
    for i = 0 to 2*depth-1 do
        expect "instructions reordered across nested scope or Seq association" (code.[1+2*i] = 0xB0uy && code.[2+2*i] = byte ((1+i%depth) % 251))

let cases : (string * (int -> unit)) list =
    [ "core-captured-box", coreBox; "cfg-consecutive-groups", coreGroups
      "cfg-lambda-lifted-env-diagnostic", lambdaLiftedEnvDiagnostic
      "core-closed-singleton", closedUnit; "core-sibling-environments", siblingClosures
      "core-compact-sibling-layouts", compactSiblingLayouts; "cfg-late-sibling-capture", lateSiblingCapture
      "core-transitive-late-box", transitiveLateBox
      "core-compound-box-scopes", compoundBoxScopes; "core-recursive-capture-components", recursiveCaptureComponents
      "core-reassigned-sibling", reassignedSibling
      "core-repeated-callback-labels", repeatedCallbackLabels
      "cps-call-returns", callReturns; "linear-escaping-slots", escapingSlots
      "low-inline-effect-order", smallInliner; "asm-forwarder-path-cycle", forwarders
      "asm-deep-scopes", asmScopes; "native-ordered-root-maps", orderedRootMaps
      "native-catch-structured", nativeCatch true; "native-catch-primary", nativeCatch false
      "fsharp-unchanged-fixed-point", packFixedPoint; "fsharp-raw-float-seeds", packFloatSeeds
      "fsharp-cont-definition", packDefinition; "fsharp-byte-lane-no-match", packNoByteLane ]
