/// Low-level IR for code generation
/// Inspired by STG/Cmm - nested structure with virtual registers
module Js.IR.LowIR

open Js.IR.Types
open Js.IR.Ident

/// Virtual register
type VReg = int

/// Atom - source operands
type Atom =
    | Lit of int64
    | Vreg of VReg

/// Primitive operation in Low IR
/// Uses shared types from Types.fs
type Primop =
    | LowOp of Op               // Sized arithmetic/logic (IAdd W64, etc.)
    | LowIntrinsic of Intrinsic // CPU-level intrinsics (MemRead64, etc.)
    | LowBuiltin of Builtin     // Runtime calls ("ArrayGet", "NewRecord", etc.)
    | LowJsOp of JsOp           // JS semantics operations

let primopSemanticDomain = function
    | LowOp _
    | LowIntrinsic _ -> HighLang.MachineSemantics
    | LowJsOp _ -> HighLang.JavaScriptSemantics
    | LowBuiltin name -> HighLang.builtinSemanticDomain name

let isFSharpPackedAggregateConstructorName (name: string) =
    name = "fsharp_array_new"
    || name.StartsWith("fsharp_array_new:", System.StringComparison.Ordinal)
    || name = "fsharp_tuple_new"
    || name.StartsWith("fsharp_tuple_new:", System.StringComparison.Ordinal)
    || name = "fsharp_list_cons"
    || name.StartsWith("fsharp_list_cons:", System.StringComparison.Ordinal)
    || name.StartsWith("fsharp_record_new:", System.StringComparison.Ordinal)
    || name.StartsWith("fsharp_union_new:", System.StringComparison.Ordinal)

let isFSharpByteArrayConstructorName (name: string) =
    name = "fsharp_byte_array_new"

let isFSharpAggregateAllocationConstructorName (name: string) =
    isFSharpPackedAggregateConstructorName name
    || isFSharpByteArrayConstructorName name

let private smi (n: int64) =
    (n <<< 3) ||| 1L

/// Low-level expression (nested, like STG)
type Expr =
    // Let vreg = atom in body
    | LetAtom of VReg * Atom * Expr

    // Let vreg = primop(args...) in body
    | LetPrim of VReg * Primop * Atom list * Expr

    // Nested control flow
    | CaseJsBool of Atom * Expr * Expr
    | CaseRawBool of Atom * Expr * Expr
    | Return of Atom

    // Loop label and jump (for while loops)
    | Label of name:string * body:Expr   // Define a label
    | Goto of name:string                // Jump to a label (loop back)
    | GotoArgs of name:string * args:Atom list // Jump to a parameterized join label
    // Multi-block label (for join points with multiple callers)
    // First block is entry, rest are jump targets
    // VReg list = parameter VRegs to pre-allocate (empty for entry block)
    | MultiLabel of blocks:(string * VReg list * Expr) list

    // Loop with parameters (while loop)
    // Loop(loopVars, initValues, condition, body, after)
    // loopVars are reassigned on each iteration
    | Loop of loopVars:VReg list * initValues:Atom list * condition:Atom * body:Expr * after:Expr

    // Function call: Let vreg = call func(args) in body
    // Simple internal call - no this/argCount
    | Call of VReg * func:string * args:Atom list * body:Expr

    // Indirect call through function pointer: Let vreg = call_indirect addr(args) in body
    | CallIndirect of VReg * addr:Atom * args:Atom list * body:Expr

    // Direct call to absolute address: Let vreg = call_direct addr(args) in body
    | CallDirect of VReg * addr:int64 * args:Atom list * body:Expr

    // JavaScript function call with this and argCount
    // Stack layout: [args...] [argCount] [this] [retAddr]
    | JsCall of VReg * func:string * thisArg:Atom * args:Atom list * body:Expr

    // JavaScript indirect call (for closures)
    | JsCallIndirect of VReg * addr:Atom * thisArg:Atom * args:Atom list * body:Expr

    // Allocation pointer (pinned to R12)
    | LetAllocPtr of VReg * body:Expr               // vreg aliases R12
    | SetAllocPtr of Atom * body:Expr               // write to R12

    // Memory operations (first-class nodes)
    | LetLoad of VReg * Width * ptr:Atom * body:Expr        // vreg = load[width] ptr
    | Store of Width * ptr:Atom * value:Atom * body:Expr    // store[width] ptr value (effect, no binding)
    | LetPtrAdd of VReg * ptr:Atom * offset:Atom * body:Expr // vreg = ptr + offset
    | LetHeapLoad of VReg * Width * ptr:Atom * offset:int64 * body:Expr // vreg = load[width] [R14 + ptr + offset]
    | HeapStore of Width * ptr:Atom * offset:int64 * value:Atom * body:Expr // store[width] [R14 + ptr + offset] = value

    // Inline cache property get
    // Generates: load shape, cmp with cached shape, branch hit/miss, load from slot
    // propHash is needed for slow path lookup
    | LetICGet of VReg * obj:Atom * propHash:int64 * icDataAddr:int64 * body:Expr

    // Get function address by name (for closures)
    // Uses LEA with RIP-relative addressing to get label address
    | LetFuncAddr of VReg * funcName:string * body:Expr

    | LetJsArgCount of VReg * body:Expr
    | LetJsArgsBase of VReg * body:Expr

    // Exception handling (two-continuation CPS)
    // Throw jumps to exception continuation label with value
    | Throw of contLabel:string * value:Atom

    // Stack-based exception frames (for cross-function throws)
    // PushCatchFrame: allocate frame, link to chain, run body
    | PushCatchFrame of ctxAddr:Atom * handlerLabel:string * body:Expr * afterBody:Expr
    // Flat catch frame push/pop (handler is a separate MultiLabel block)
    // PushCatch: push catch frame pointing at handlerGotoLabel (via stub), continue with body
    | PushCatch of handlerGotoLabel:string * body:Expr
    // PopCatch: pop catch frame, continue with body
    | PopCatch of body:Expr
    // ThrowWithUnwind: unwind to handler in chain
    | ThrowWithUnwind of ctxAddr:Atom * value:Atom

    // JS structural operations (first-class IR nodes)
    | LetJsPropGet of VReg * obj:Atom * prop:string * body:Expr
    | LetJsPropGetDyn of VReg * obj:Atom * key:Atom * body:Expr
    | JsPropSet of obj:Atom * prop:string * value:Atom * body:Expr
    | JsPropSetDyn of obj:Atom * key:Atom * value:Atom * body:Expr
    | LetJsArrayGet of VReg * arr:Atom * idx:Atom * body:Expr
    | JsArraySet of arr:Atom * idx:Atom * value:Atom * body:Expr
    | LetJsNewArray of VReg * elems:Atom list * body:Expr
    // F# private aggregate/vector constructors. The current backend may share a
    // compact physical allocation path with JS arrays, but this node preserves
    // F# semantics so later passes cannot treat normal F# data as JS arrays.
    | LetFSharpPackedAggregate of VReg * ctorName:string * elems:Atom list * body:Expr
    | LetJsNewObject of VReg * props:(string * Atom) list * body:Expr

/// Function definition
type FunDef = {
    Name: string
    Params: int  // Number of parameters (including __this if ThisParam=true, and env if EnvParam=true)
    ThisParam: bool  // If true, param 0 = this from JsCall [RBP+16]; params 1+ from [RBP+32+]
    EnvParam: bool   // If true, param 1 = closure env from [RBP+32]; user params from [RBP+40+]
    DirectCallAbi: bool  // If true under JsCallConvention, params are loaded from direct-call stack slots.
    Body: Expr
}

/// Program with function definitions
type Program = {
    Functions: FunDef list
    Main: Expr
}

let private atomMaxVReg = function
    | Lit _ -> -1
    | Vreg v -> v

let private atomsMaxVReg atoms =
    atoms |> List.fold (fun acc atom -> max acc (atomMaxVReg atom)) -1

let rec private exprMaxVReg expr =
    match expr with
    | LetAtom(v, atom, body) ->
        max v (max (atomMaxVReg atom) (exprMaxVReg body))
    | LetPrim(v, _, args, body) ->
        max v (max (atomsMaxVReg args) (exprMaxVReg body))
    | CaseJsBool(cond, thn, els)
    | CaseRawBool(cond, thn, els) ->
        max (atomMaxVReg cond) (max (exprMaxVReg thn) (exprMaxVReg els))
    | Return atom ->
        atomMaxVReg atom
    | Label(_, body) ->
        exprMaxVReg body
    | Goto _ ->
        -1
    | GotoArgs(_, args) ->
        atomsMaxVReg args
    | MultiLabel blocks ->
        blocks
        |> List.fold (fun acc (_, pars, body) -> max acc (max (List.fold max -1 pars) (exprMaxVReg body))) -1
    | Loop(loopVars, initValues, condition, body, after) ->
        max (List.fold max -1 loopVars) (max (atomsMaxVReg initValues) (max (atomMaxVReg condition) (max (exprMaxVReg body) (exprMaxVReg after))))
    | Call(v, _, args, body)
    | CallDirect(v, _, args, body) ->
        max v (max (atomsMaxVReg args) (exprMaxVReg body))
    | CallIndirect(v, addr, args, body) ->
        max v (max (atomMaxVReg addr) (max (atomsMaxVReg args) (exprMaxVReg body)))
    | JsCall(v, _, thisArg, args, body) ->
        max v (max (atomMaxVReg thisArg) (max (atomsMaxVReg args) (exprMaxVReg body)))
    | JsCallIndirect(v, addr, thisArg, args, body) ->
        max v (max (atomMaxVReg addr) (max (atomMaxVReg thisArg) (max (atomsMaxVReg args) (exprMaxVReg body))))
    | LetAllocPtr(v, body)
    | LetFuncAddr(v, _, body)
    | LetJsArgCount(v, body)
    | LetJsArgsBase(v, body) ->
        max v (exprMaxVReg body)
    | SetAllocPtr(atom, body) ->
        max (atomMaxVReg atom) (exprMaxVReg body)
    | LetLoad(v, _, ptr, body) ->
        max v (max (atomMaxVReg ptr) (exprMaxVReg body))
    | Store(_, ptr, value, body) ->
        max (atomMaxVReg ptr) (max (atomMaxVReg value) (exprMaxVReg body))
    | LetPtrAdd(v, ptr, offset, body) ->
        max v (max (atomMaxVReg ptr) (max (atomMaxVReg offset) (exprMaxVReg body)))
    | LetHeapLoad(v, _, ptr, _, body) ->
        max v (max (atomMaxVReg ptr) (exprMaxVReg body))
    | HeapStore(_, ptr, _, value, body) ->
        max (atomMaxVReg ptr) (max (atomMaxVReg value) (exprMaxVReg body))
    | LetICGet(v, obj, _, _, body) ->
        max v (max (atomMaxVReg obj) (exprMaxVReg body))
    | Throw(_, value) ->
        atomMaxVReg value
    | PushCatchFrame(ctxAddr, _, body, afterBody) ->
        max (atomMaxVReg ctxAddr) (max (exprMaxVReg body) (exprMaxVReg afterBody))
    | PushCatch(_, body)
    | PopCatch body ->
        exprMaxVReg body
    | ThrowWithUnwind(ctxAddr, value) ->
        max (atomMaxVReg ctxAddr) (atomMaxVReg value)
    | LetJsPropGet(v, obj, _, body) ->
        max v (max (atomMaxVReg obj) (exprMaxVReg body))
    | LetJsPropGetDyn(v, obj, key, body)
    | LetJsArrayGet(v, obj, key, body) ->
        max v (max (atomMaxVReg obj) (max (atomMaxVReg key) (exprMaxVReg body)))
    | JsPropSet(obj, _, value, body) ->
        max (atomMaxVReg obj) (max (atomMaxVReg value) (exprMaxVReg body))
    | JsPropSetDyn(obj, key, value, body)
    | JsArraySet(obj, key, value, body) ->
        max (atomMaxVReg obj) (max (atomMaxVReg key) (max (atomMaxVReg value) (exprMaxVReg body)))
    | LetJsNewArray(v, elems, body)
    | LetFSharpPackedAggregate(v, _, elems, body) ->
        max v (max (atomsMaxVReg elems) (exprMaxVReg body))
    | LetJsNewObject(v, props, body) ->
        max v (max (props |> List.map snd |> atomsMaxVReg) (exprMaxVReg body))

let lowerGotoArgsToAssignments (expr: Expr) : Expr =
    let mutable nextVReg = exprMaxVReg expr + 1
    let fresh () =
        let v = nextVReg
        nextVReg <- nextVReg + 1
        v

    let collectLabelParams expr =
        let labels = System.Collections.Generic.Dictionary<string, VReg list>(System.StringComparer.Ordinal)
        let rec collect e =
            match e with
            | MultiLabel blocks ->
                for (name, pars, body) in blocks do
                    labels.[name] <- pars
                    collect body
            | LetAtom(_, _, body)
            | LetPrim(_, _, _, body)
            | LetLoad(_, _, _, body)
            | Store(_, _, _, body)
            | LetPtrAdd(_, _, _, body)
            | LetHeapLoad(_, _, _, _, body)
            | HeapStore(_, _, _, _, body)
            | LetAllocPtr(_, body)
            | SetAllocPtr(_, body)
            | LetFuncAddr(_, _, body)
            | LetJsArgCount(_, body)
            | LetJsArgsBase(_, body)
            | LetICGet(_, _, _, _, body)
            | Call(_, _, _, body)
            | CallIndirect(_, _, _, body)
            | CallDirect(_, _, _, body)
            | JsCall(_, _, _, _, body)
            | JsCallIndirect(_, _, _, _, body)
            | Label(_, body)
            | PushCatch(_, body)
            | PopCatch body
            | LetJsPropGet(_, _, _, body)
            | LetJsPropGetDyn(_, _, _, body)
            | JsPropSet(_, _, _, body)
            | JsPropSetDyn(_, _, _, body)
            | LetJsArrayGet(_, _, _, body)
            | JsArraySet(_, _, _, body)
            | LetJsNewArray(_, _, body)
            | LetFSharpPackedAggregate(_, _, _, body)
            | LetJsNewObject(_, _, body) ->
                collect body
            | CaseJsBool(_, thn, els)
            | CaseRawBool(_, thn, els) ->
                collect thn
                collect els
            | Loop(_, _, _, body, after) ->
                collect body
                collect after
            | PushCatchFrame(_, _, body, afterBody) ->
                collect body
                collect afterBody
            | Return _
            | Goto _
            | GotoArgs _
            | Throw _
            | ThrowWithUnwind _ ->
                ()
        collect expr
        labels
        |> Seq.map (fun kvp -> kvp.Key, kvp.Value)
        |> Map.ofSeq

    let buildJump (labelParams: Map<string, VReg list>) label (args: Atom list) =
        match Map.tryFind label labelParams with
        | Some pars when pars.Length <> args.Length ->
            failwithf "GotoArgs target '%s' arity mismatch: %d args, %d params" label args.Length pars.Length
        | None when not (List.isEmpty args) ->
            failwithf "GotoArgs target '%s' has no parameterized label in scope" label
        | _ when List.isEmpty args ->
            Goto label
        | Some pars ->
            let destinationSet = pars |> Set.ofList
            let staged =
                args
                |> List.map (function
                    | Vreg src when destinationSet.Contains src ->
                        let temp = fresh()
                        Some(temp, Vreg src), Vreg temp
                    | atom ->
                        None, atom)
            let mutable res = Goto label
            for i = pars.Length - 1 downto 0 do
                let (_, atom) = staged.[i]
                res <- LetAtom(pars.[i], atom, res)
            for i = staged.Length - 1 downto 0 do
                match fst staged.[i] with
                | Some(temp, atom) -> res <- LetAtom(temp, atom, res)
                | None -> ()
            res
        | None ->
            failwithf "GotoArgs target '%s' has no parameterized label in scope" label

    let rec go labelParams expr =
        match expr with
        | LetAtom(v, atom, body) -> LetAtom(v, atom, go labelParams body)
        | LetPrim(v, prim, args, body) -> LetPrim(v, prim, args, go labelParams body)
        | CaseJsBool(cond, thn, els) -> CaseJsBool(cond, go labelParams thn, go labelParams els)
        | CaseRawBool(cond, thn, els) -> CaseRawBool(cond, go labelParams thn, go labelParams els)
        | Return _ -> expr
        | Label(name, body) -> Label(name, go labelParams body)
        | Goto _ -> expr
        | GotoArgs(label, args) -> buildJump labelParams label args
        | MultiLabel blocks ->
            let labelParams' =
                blocks
                |> List.fold (fun acc (name, pars, _) -> Map.add name pars acc) labelParams
            MultiLabel(blocks |> List.map (fun (name, pars, body) -> name, pars, go labelParams' body))
        | Loop(loopVars, initValues, condition, body, after) ->
            Loop(loopVars, initValues, condition, go labelParams body, go labelParams after)
        | Call(v, func, args, body) -> Call(v, func, args, go labelParams body)
        | CallIndirect(v, addr, args, body) -> CallIndirect(v, addr, args, go labelParams body)
        | CallDirect(v, addr, args, body) -> CallDirect(v, addr, args, go labelParams body)
        | JsCall(v, func, thisArg, args, body) -> JsCall(v, func, thisArg, args, go labelParams body)
        | JsCallIndirect(v, addr, thisArg, args, body) -> JsCallIndirect(v, addr, thisArg, args, go labelParams body)
        | LetAllocPtr(v, body) -> LetAllocPtr(v, go labelParams body)
        | SetAllocPtr(atom, body) -> SetAllocPtr(atom, go labelParams body)
        | LetLoad(v, width, ptr, body) -> LetLoad(v, width, ptr, go labelParams body)
        | Store(width, ptr, value, body) -> Store(width, ptr, value, go labelParams body)
        | LetPtrAdd(v, ptr, offset, body) -> LetPtrAdd(v, ptr, offset, go labelParams body)
        | LetHeapLoad(v, width, ptr, offset, body) -> LetHeapLoad(v, width, ptr, offset, go labelParams body)
        | HeapStore(width, ptr, offset, value, body) -> HeapStore(width, ptr, offset, value, go labelParams body)
        | LetICGet(v, obj, propHash, icDataAddr, body) -> LetICGet(v, obj, propHash, icDataAddr, go labelParams body)
        | LetFuncAddr(v, funcName, body) -> LetFuncAddr(v, funcName, go labelParams body)
        | LetJsArgCount(v, body) -> LetJsArgCount(v, go labelParams body)
        | LetJsArgsBase(v, body) -> LetJsArgsBase(v, go labelParams body)
        | Throw _ -> expr
        | PushCatchFrame(ctxAddr, handlerLabel, body, afterBody) ->
            PushCatchFrame(ctxAddr, handlerLabel, go labelParams body, go labelParams afterBody)
        | PushCatch(handlerLabel, body) -> PushCatch(handlerLabel, go labelParams body)
        | PopCatch body -> PopCatch(go labelParams body)
        | ThrowWithUnwind _ -> expr
        | LetJsPropGet(v, obj, prop, body) -> LetJsPropGet(v, obj, prop, go labelParams body)
        | LetJsPropGetDyn(v, obj, key, body) -> LetJsPropGetDyn(v, obj, key, go labelParams body)
        | JsPropSet(obj, prop, value, body) -> JsPropSet(obj, prop, value, go labelParams body)
        | JsPropSetDyn(obj, key, value, body) -> JsPropSetDyn(obj, key, value, go labelParams body)
        | LetJsArrayGet(v, arr, idx, body) -> LetJsArrayGet(v, arr, idx, go labelParams body)
        | JsArraySet(arr, idx, value, body) -> JsArraySet(arr, idx, value, go labelParams body)
        | LetJsNewArray(v, elems, body) -> LetJsNewArray(v, elems, go labelParams body)
        | LetFSharpPackedAggregate(v, ctorName, elems, body) -> LetFSharpPackedAggregate(v, ctorName, elems, go labelParams body)
        | LetJsNewObject(v, props, body) -> LetJsNewObject(v, props, go labelParams body)

    go (collectLabelParams expr) expr

let lowerProgramGotoArgsToAssignments (program: Program) : Program =
    let lowerFunction f =
        try
            { f with Body = lowerGotoArgsToAssignments f.Body }
        with ex ->
            failwithf "while lowering GotoArgs in function '%s': %s" f.Name ex.Message
    let main =
        try
            lowerGotoArgsToAssignments program.Main
        with ex ->
            failwithf "while lowering GotoArgs in <main>: %s" ex.Message
    { Functions = program.Functions |> List.map lowerFunction
      Main = main }

/// Lower Linear CPS to Low IR with initial variable mapping
/// Eliminates: LetDup (becomes copy), string-based variables (becomes VRegs)
let lowerWithVars (initVars: (Ident * VReg) list) (cps: LinearCps.Expr) : Expr =
    let mutable nextVReg = initVars |> List.map snd |> function | [] -> 0 | xs -> (List.max xs) + 1
    let fresh() = let v = nextVReg in nextVReg <- nextVReg + 1; v

    let vars = System.Collections.Generic.Dictionary<Ident, VReg>()
    initVars |> List.iter (fun (name, vreg) -> vars.[name] <- vreg)
    let constants = System.Collections.Generic.Dictionary<Ident, int64>()

    // Track current loop continuation for loop detection
    let mutable currentLoopCont : (Ident * Ident list * VReg list) option = None

    // Track pending continuations that should be inlined when AppCont is encountered
    // Maps: continuation name -> (params, cbody)
    let pendingConts = System.Collections.Generic.Dictionary<Ident, Ident list * LinearCps.Expr>()

    let atomOf = function
        | LinearCps.Const n -> Lit n
        | LinearCps.Var v -> Vreg(vars.[v])

    // Helper to lower a CPS expression that ends with AppCont to a specific continuation
    // Returns the lowered expression with the continuation body inlined
    let rec lowerWithCont go contName contParams contBody expr =
        match expr with
        | LinearCps.AppCont(k, args) when k = contName ->
            // Bind args to params and continue with contBody
            match args, contParams with
            | [arg], [param] ->
                let r = fresh()
                vars.[param] <- r
                LetAtom(r, atomOf arg, go contBody)
            | [], [] -> go contBody
            | args, cParams when List.length args = List.length cParams ->
                // Multiple params - FIRST bind all params to vars, THEN evaluate body
                let argAtoms = args |> List.map atomOf  // evaluate atomOf before changing vars
                let vregs = cParams |> List.map (fun p ->
                    let r = fresh()
                    vars.[p] <- r
                    r)
                // Now lower the body with params in scope
                let loweredBody = go contBody
                // Wrap with LetAtom bindings
                let rec wrap vregs argAtoms body =
                    match vregs, argAtoms with
                    | [], [] -> body
                    | v::vrest, a::arest -> LetAtom(v, a, wrap vrest arest body)
                    | _ -> failwith "Mismatched args and params"
                wrap vregs argAtoms loweredBody
            | _ -> failwithf "Mismatched continuation args: %d args, %d params" (List.length args) (List.length contParams)
        | LinearCps.LetVal(v, value, body) ->
            let r = fresh()
            vars.[v] <- r
            match value with
            | LinearCps.Const n -> constants.[v] <- n
            | _ -> ()
            LetAtom(r, atomOf value, lowerWithCont go contName contParams contBody body)
        | LinearCps.LetPrim(v, prim, args, body) ->
            let r = fresh()
            vars.[v] <- r
            match prim with
            | LinearCps.POp op -> LetPrim(r, LowOp op, List.map atomOf args, lowerWithCont go contName contParams contBody body)
            | LinearCps.PIntrinsic intr -> LetPrim(r, LowIntrinsic intr, List.map atomOf args, lowerWithCont go contName contParams contBody body)
            | LinearCps.PBuiltin "fsharp_resize_array_new" ->
                LetPrim(r, LowBuiltin "arr_alloc_empty_capacity", [Lit (smi 4L)], lowerWithCont go contName contParams contBody body)
            | LinearCps.PBuiltin b when isFSharpAggregateAllocationConstructorName b ->
                LetFSharpPackedAggregate(r, b, List.map atomOf args, lowerWithCont go contName contParams contBody body)
            | LinearCps.PBuiltin b -> LetPrim(r, LowBuiltin b, List.map atomOf args, lowerWithCont go contName contParams contBody body)
            | LinearCps.PJsOp jsOp -> LetPrim(r, LowJsOp jsOp, List.map atomOf args, lowerWithCont go contName contParams contBody body)
        | LinearCps.Call(v, func, args, body) ->
            let r = fresh()
            vars.[v] <- r
            Call(r, Ident.toLabel func, List.map atomOf args, lowerWithCont go contName contParams contBody body)
        | LinearCps.CallIndirect(v, addr, args, body) ->
            let r = fresh()
            vars.[v] <- r
            CallIndirect(r, atomOf addr, List.map atomOf args, lowerWithCont go contName contParams contBody body)
        | LinearCps.IfJsBool(cond, thenBr, elseBr) ->
            CaseJsBool(atomOf cond,
                 lowerWithCont go contName contParams contBody thenBr,
                 lowerWithCont go contName contParams contBody elseBr)
        | LinearCps.LetCont(k, kParams, kCbody, kBody) ->
            // Handle nested LetCont while keeping track of outer continuation
            // Check if this is a loop
            let rec hasLoopBack expr =
                match expr with
                | LinearCps.AppCont(kname, _) when kname = k -> true
                | LinearCps.IfJsBool(_, thn, els) -> hasLoopBack thn || hasLoopBack els
                | LinearCps.LetVal(_, _, b) -> hasLoopBack b
                | LinearCps.LetPrim(_, _, _, b) -> hasLoopBack b
                | LinearCps.LetCont(_, _, cb, b) -> hasLoopBack cb || hasLoopBack b
                | LinearCps.LetDup(_, _, _, b) -> hasLoopBack b
                | LinearCps.Drop(_, b) -> hasLoopBack b
                | LinearCps.Call(_, _, _, b) -> hasLoopBack b
                | LinearCps.CallIndirect(_, _, _, b) -> hasLoopBack b
                | LinearCps.LetAwait(_, _, _, b) -> hasLoopBack b
                | _ -> false
            match kBody, hasLoopBack kCbody with
            | LinearCps.AppCont(kname, initArgs), true when kname = k ->
                // This is a loop - handle it, but use lowerWithCont for the loop body
                // to keep tracking the outer continuation
                let paramVregs = kParams |> List.map (fun p ->
                    let r = fresh()
                    vars.[p] <- r
                    r)
                let savedLoopCont = currentLoopCont
                currentLoopCont <- Some (k, kParams, paramVregs)
                let loopLabel = sprintf "loop_%s" (Ident.toLabel k)
                let rec buildInits vregs args cont =
                    match vregs, args with
                    | [], [] -> cont
                    | v::vrest, a::arest ->
                        LetAtom(v, atomOf a, buildInits vrest arest cont)
                    | _ -> failwith "Mismatched loop params and init args"
                // Use lowerWithCont for loop body to keep tracking outer continuation
                let loopBody = Label(loopLabel, lowerWithCont go contName contParams contBody kCbody)
                let result = buildInits paramVregs initArgs loopBody
                currentLoopCont <- savedLoopCont
                result
            | _ ->
                // Not a loop - track this continuation in pendingConts and process body
                pendingConts.[k] <- (kParams, kCbody)
                let result = lowerWithCont go contName contParams contBody kBody
                pendingConts.Remove(k) |> ignore
                result
        | LinearCps.AppCont(k, args) when pendingConts.ContainsKey(k) ->
            // AppCont to a tracked pending continuation - inline it
            let (kParams, kCbody) = pendingConts.[k]
            match args, kParams with
            | [arg], [param] ->
                let r = fresh()
                vars.[param] <- r
                LetAtom(r, atomOf arg, lowerWithCont go contName contParams contBody kCbody)
            | [], [] -> lowerWithCont go contName contParams contBody kCbody
            | args, kParams when List.length args = List.length kParams ->
                // FIRST bind all params to vars, THEN evaluate body
                let argAtoms = args |> List.map atomOf  // evaluate atomOf before changing vars
                let vregs = kParams |> List.map (fun p ->
                    let r = fresh()
                    vars.[p] <- r
                    r)
                // Now lower the body with params in scope
                let loweredBody = lowerWithCont go contName contParams contBody kCbody
                // Wrap with LetAtom bindings
                let rec wrap vregs argAtoms body =
                    match vregs, argAtoms with
                    | [], [] -> body
                    | v::vrest, a::arest -> LetAtom(v, a, wrap vrest arest body)
                    | _ -> failwith "Mismatched args and params"
                wrap vregs argAtoms loweredBody
            | _ -> failwithf "Mismatched continuation args: %d args, %d params" (List.length args) (List.length kParams)
        | _ -> go expr  // Fallback to regular lowering

    let rec go = function
        | LinearCps.LetVal(v, value, body) ->
            let r = fresh()
            vars.[v] <- r
            // Track if this is a constant for later substitution
            match value with
            | LinearCps.Const n -> constants.[v] <- n
            | _ -> ()
            LetAtom(r, atomOf value, go body)

        | LinearCps.LetPrim(v, prim, args, body) ->
            let r = fresh()
            vars.[v] <- r
            match prim with
            | LinearCps.POp op ->
                // Sized arithmetic/logic operations - pass through directly
                LetPrim(r, LowOp op, List.map atomOf args, go body)

            | LinearCps.PIntrinsic intrinsic ->
                // CPU-level intrinsics - pass through directly
                LetPrim(r, LowIntrinsic intrinsic, List.map atomOf args, go body)

            | LinearCps.PBuiltin "fsharp_resize_array_new" ->
                LetPrim(r, LowBuiltin "arr_alloc_empty_capacity", [Lit (smi 4L)], go body)

            | LinearCps.PBuiltin builtin when isFSharpAggregateAllocationConstructorName builtin ->
                LetFSharpPackedAggregate(r, builtin, List.map atomOf args, go body)

            | LinearCps.PBuiltin builtin ->
                // Runtime builtins - pass through directly
                LetPrim(r, LowBuiltin builtin, List.map atomOf args, go body)

            | LinearCps.PJsOp jsOp ->
                // JS semantics operations - pass through directly
                LetPrim(r, LowJsOp jsOp, List.map atomOf args, go body)

        | LinearCps.LetDup(v1, v2, src, body) ->
            // KEY: Duplication becomes two copy operations
            let r1 = fresh()
            let r2 = fresh()
            vars.[v1] <- r1
            vars.[v2] <- r2
            LetAtom(r1, atomOf src,
                LetAtom(r2, Vreg r1, go body))

        | LinearCps.Drop(_, body) -> go body

        | LinearCps.Call(v, func, args, body) ->
            let r = fresh()
            vars.[v] <- r
            Call(r, Ident.toLabel func, List.map atomOf args, go body)

        | LinearCps.CallIndirect(v, addr, args, body) ->
            let r = fresh()
            vars.[v] <- r
            CallIndirect(r, atomOf addr, List.map atomOf args, go body)

        | LinearCps.CallDirect(v, addr, args, body) ->
            let r = fresh()
            vars.[v] <- r
            CallDirect(r, addr, List.map atomOf args, go body)

        | LinearCps.JsCall(v, func, thisArg, args, body) ->
            let r = fresh()
            vars.[v] <- r
            JsCall(r, Ident.toLabel func, atomOf thisArg, List.map atomOf args, go body)

        | LinearCps.JsCallIndirect(v, addr, thisArg, args, body) ->
            let r = fresh()
            vars.[v] <- r
            JsCallIndirect(r, atomOf addr, atomOf thisArg, List.map atomOf args, go body)

        | LinearCps.LetAllocPtr(v, body) ->
            // v aliases R12 - allocate a VReg that codegen will map to R12
            let r = fresh()
            vars.[v] <- r
            LetAllocPtr(r, go body)

        | LinearCps.SetAllocPtr(value, body) ->
            SetAllocPtr(atomOf value, go body)

        | LinearCps.LetLoad(v, width, ptr, body) ->
            let r = fresh()
            vars.[v] <- r
            LetLoad(r, width, atomOf ptr, go body)

        | LinearCps.Store(width, ptr, value, body) ->
            Store(width, atomOf ptr, atomOf value, go body)

        | LinearCps.LetPtrAdd(v, ptr, offset, body) ->
            let r = fresh()
            vars.[v] <- r
            LetPtrAdd(r, atomOf ptr, atomOf offset, go body)

        | LinearCps.LetICGet(v, obj, propHash, icDataAddr, body) ->
            let r = fresh()
            vars.[v] <- r
            LetICGet(r, atomOf obj, propHash, icDataAddr, go body)

        | LinearCps.LetFuncAddr(v, funcName, body) ->
            let r = fresh()
            vars.[v] <- r
            LetFuncAddr(r, Ident.toLabel funcName, go body)

        | LinearCps.LetJsArgCount(v, body) ->
            let r = fresh()
            vars.[v] <- r
            LetJsArgCount(r, go body)

        | LinearCps.LetJsArgsBase(v, body) ->
            let r = fresh()
            vars.[v] <- r
            LetJsArgsBase(r, go body)

        | LinearCps.Halt(value) -> Return(atomOf value)

        | LinearCps.Throw(contLabel, value) ->
            // Throw jumps to exception continuation with value
            Throw(Ident.toLabel contLabel, atomOf value)

        | LinearCps.PushCatchFrame(ctxAddr, handlerLabel, body, afterBody) ->
            // Lower both body and after-body
            PushCatchFrame(atomOf ctxAddr, handlerLabel, go body, go afterBody)

        | LinearCps.ThrowWithUnwind(ctxAddr, value) ->
            ThrowWithUnwind(atomOf ctxAddr, atomOf value)

        // JS structural operations
        | LinearCps.LetJsPropGet(v, obj, prop, body) ->
            let r = fresh()
            vars.[v] <- r
            LetJsPropGet(r, atomOf obj, prop, go body)

        | LinearCps.LetJsPropGetDyn(v, obj, key, body) ->
            let r = fresh()
            vars.[v] <- r
            LetJsPropGetDyn(r, atomOf obj, atomOf key, go body)

        | LinearCps.JsPropSet(obj, prop, value, body) ->
            JsPropSet(atomOf obj, prop, atomOf value, go body)

        | LinearCps.JsPropSetDyn(obj, key, value, body) ->
            JsPropSetDyn(atomOf obj, atomOf key, atomOf value, go body)

        | LinearCps.LetJsArrayGet(v, arr, idx, body) ->
            let r = fresh()
            vars.[v] <- r
            LetJsArrayGet(r, atomOf arr, atomOf idx, go body)

        | LinearCps.JsArraySet(arr, idx, value, body) ->
            JsArraySet(atomOf arr, atomOf idx, atomOf value, go body)

        | LinearCps.LetJsNewArray(v, elems, body) ->
            let r = fresh()
            vars.[v] <- r
            LetJsNewArray(r, List.map atomOf elems, go body)

        | LinearCps.LetJsNewObject(v, props, body) ->
            let r = fresh()
            vars.[v] <- r
            LetJsNewObject(r, List.map (fun (k, v) -> (k, atomOf v)) props, go body)

        | LinearCps.LetAwait(v, promise, asyncPromise, body) ->
            // Await: check promise state
            // - If resolved (state == 0): get value and continue
            // - If pending (state == 1): save continuation and return asyncPromise
            let promiseReg = fresh()
            let stateReg = fresh()
            let r = fresh()
            vars.[v] <- r
            // Get the async function's promise variable
            let asyncPromiseReg =
                match vars.TryGetValue(asyncPromise) with
                | true, reg -> reg
                | false, _ ->
                    // Should exist - async function sets it up
                    let reg = fresh()
                    vars.[asyncPromise] <- reg
                    reg
            LetAtom(promiseReg, atomOf promise,
                LetPrim(stateReg, LowBuiltin "promise_get_state", [Vreg promiseReg],
                    CaseJsBool(Vreg stateReg,
                        // state != 0: pending - save continuation and return async promise
                        // TODO: properly save continuation closure here
                        // For now, just return the async function's promise
                        Return(Vreg asyncPromiseReg),
                        // state == 0: resolved - get value and continue
                        LetPrim(r, LowBuiltin "promise_get_value", [Vreg promiseReg],
                            go body))))

        | LinearCps.IfJsBool(cond, thenBranch, elseBranch) ->
            CaseJsBool(atomOf cond, go thenBranch, go elseBranch)

        | LinearCps.LetCont(k, contParams, cbody, body) ->
            // Check if this is a while loop: body is AppCont(k, initArgs) and cbody loops back
            let rec hasLoopBack expr =
                match expr with
                | LinearCps.AppCont(kname, _) when kname = k -> true
                | LinearCps.IfJsBool(_, thn, els) -> hasLoopBack thn || hasLoopBack els
                | LinearCps.LetVal(_, _, b) -> hasLoopBack b
                | LinearCps.LetPrim(_, _, _, b) -> hasLoopBack b
                | LinearCps.LetCont(_, _, cb, b) -> hasLoopBack cb || hasLoopBack b
                | LinearCps.LetDup(_, _, _, b) -> hasLoopBack b
                | LinearCps.Drop(_, b) -> hasLoopBack b
                | LinearCps.Call(_, _, _, b) -> hasLoopBack b
                | LinearCps.CallIndirect(_, _, _, b) -> hasLoopBack b
                | LinearCps.LetAwait(_, _, _, b) -> hasLoopBack b
                | _ -> false

            match body, hasLoopBack cbody with
            | LinearCps.AppCont(kname, initArgs), true when kname = k ->
                // This is a while loop!
                // Allocate vregs for loop parameters
                let paramVregs = contParams |> List.map (fun p ->
                    let r = fresh()
                    vars.[p] <- r
                    r)

                // Set loop context before lowering body
                let savedLoopCont = currentLoopCont
                currentLoopCont <- Some (k, contParams, paramVregs)

                // Initialize loop variables and wrap body in a Label
                let loopLabel = sprintf "loop_%s" (Ident.toLabel k)
                let rec buildInits vregs args cont =
                    match vregs, args with
                    | [], [] -> cont
                    | v::vrest, a::arest ->
                        LetAtom(v, atomOf a, buildInits vrest arest cont)
                    | _ -> failwith "Mismatched loop params and init args"

                let loopBody = Label(loopLabel, go cbody)
                let result = buildInits paramVregs initArgs loopBody
                currentLoopCont <- savedLoopCont
                result
            | _ ->
                // Not a loop, handle as before
                match body with
                | LinearCps.IfJsBool(cond, thenBranch, elseBranch) ->
                    // Check if branches end in AppCont or Halt
                    match (thenBranch, elseBranch) with
                    | (LinearCps.AppCont(k1, thenArgs), LinearCps.AppCont(k2, elseArgs)) when k1 = k && k2 = k ->
                        // Both branches jump to same continuation with different args
                        CaseJsBool(atomOf cond,
                            // Then branch: bind result to params, continue with cbody
                            (match thenArgs, contParams with
                             | [arg], [param] ->
                                 let r = fresh()
                                 vars.[param] <- r
                                 LetAtom(r, atomOf arg, go cbody)
                             | [], [] -> go cbody
                             | _ -> failwith "Multiple continuation params not yet supported"),
                            // Else branch: bind result to params, continue with cbody
                            (match elseArgs, contParams with
                             | [arg], [param] ->
                                 let r = fresh()
                                 vars.[param] <- r
                                 LetAtom(r, atomOf arg, go cbody)
                             | [], [] -> go cbody
                             | _ -> failwith "Multiple continuation params not yet supported"))
                    | _ when List.isEmpty contParams ->
                        // No modified variables - LetCont is unused, just lower the If
                        CaseJsBool(atomOf cond, go thenBranch, go elseBranch)
                    | _ ->
                        // General case: branches have computation before reaching continuation
                        // Use lowerWithCont to inline the continuation body at each AppCont
                        CaseJsBool(atomOf cond,
                            lowerWithCont go k contParams cbody thenBranch,
                            lowerWithCont go k contParams cbody elseBranch)
                | _ ->
                    // Exception continuation or other non-If body pattern
                    // Check if body contains any Throw to this continuation
                    let rec containsThrow expr =
                        match expr with
                        | LinearCps.Throw(kname, _) -> kname = k
                        | LinearCps.LetVal(_, _, b) -> containsThrow b
                        | LinearCps.LetPrim(_, _, _, b) -> containsThrow b
                        | LinearCps.LetDup(_, _, _, b) -> containsThrow b
                        | LinearCps.Drop(_, b) -> containsThrow b
                        | LinearCps.LetCont(_, _, cb, b) -> containsThrow cb || containsThrow b
                        | LinearCps.IfJsBool(_, t, e) -> containsThrow t || containsThrow e
                        | LinearCps.Call(_, _, _, b) -> containsThrow b
                        | LinearCps.CallIndirect(_, _, _, b) -> containsThrow b
                        | LinearCps.CallDirect(_, _, _, b) -> containsThrow b
                        | LinearCps.LetAllocPtr(_, b) -> containsThrow b
                        | LinearCps.SetAllocPtr(_, b) -> containsThrow b
                        | LinearCps.LetICGet(_, _, _, _, b) -> containsThrow b
                        | LinearCps.LetLoad(_, _, _, b) -> containsThrow b
                        | LinearCps.Store(_, _, _, b) -> containsThrow b
                        | LinearCps.LetPtrAdd(_, _, _, b) -> containsThrow b
                        | LinearCps.LetFuncAddr(_, _, b) -> containsThrow b
                        | LinearCps.LetThis(_, b) | LinearCps.LetJsArgCount(_, b) | LinearCps.LetJsArgsBase(_, b) -> containsThrow b
                        | LinearCps.JsCall(_, _, _, _, b) -> containsThrow b
                        | LinearCps.JsCallIndirect(_, _, _, _, b) -> containsThrow b
                        | LinearCps.PushCatchFrame(_, _, body, after) -> containsThrow body || containsThrow after
                        | LinearCps.ThrowWithUnwind _ -> false
                        | LinearCps.LetJsPropGet(_, _, _, b) -> containsThrow b
                        | LinearCps.LetJsPropGetDyn(_, _, _, b) -> containsThrow b
                        | LinearCps.JsPropSet(_, _, _, b) -> containsThrow b
                        | LinearCps.JsPropSetDyn(_, _, _, b) -> containsThrow b
                        | LinearCps.LetJsArrayGet(_, _, _, b) -> containsThrow b
                        | LinearCps.JsArraySet(_, _, _, b) -> containsThrow b
                        | LinearCps.LetJsNewArray(_, _, b) -> containsThrow b
                        | LinearCps.LetJsNewObject(_, _, b) -> containsThrow b
                        | LinearCps.LetAwait(_, _, _, b) -> containsThrow b
                        | LinearCps.AppCont _ | LinearCps.Halt _ -> false

                    if not (containsThrow body) then
                        // Body doesn't throw to this continuation
                        // Use lowerWithCont to handle AppCont to this continuation
                        lowerWithCont go k contParams cbody body
                    else
                        // Body may throw - need to emit continuation as label
                        // Allocate vregs for continuation parameters
                        contParams |> List.iter (fun p ->
                            let r = fresh()
                            vars.[p] <- r)

                        // Use Label to define the exception handler
                        // Body comes first, then the labeled continuation
                        // Throw will jump to the label
                        let contLabel = sprintf "exn_%s" (Ident.toLabel k)
                        Label(contLabel, go cbody)
                        // TODO: This needs more work - we need to emit body then label
                        // For now, just emit body (exception handling incomplete)
                        |> ignore
                        go body

        | LinearCps.AppCont(k, args) ->
            // Check if this is a loop-back
            match currentLoopCont with
            | Some (loopK, loopParams, loopVregs) when k = loopK ->
                // This is a loop-back! Reassign loop variables and jump
                let loopLabel = sprintf "loop_%s" (Ident.toLabel k)
                let rec buildReassigns vregs args cont =
                    match vregs, args with
                    | [], [] -> cont
                    | v::vrest, a::arest ->
                        LetAtom(v, atomOf a, buildReassigns vrest arest cont)
                    | _ -> failwith "Mismatched loop params and args in loop-back"
                buildReassigns loopVregs args (Goto loopLabel)
            | _ ->
                failwith "Unexpected AppCont (should be inlined by LetCont handler)"

        | _ -> failwith "TODO: other constructs"

    go cps

/// Lower Linear CPS to Low IR (wrapper with empty initial vars)
let lower (cps: LinearCps.Expr) : Expr =
    lowerWithVars [] cps

/// Lower a program with function definitions
let lowerProgram (cpsProg: LinearCps.Program) : Program =
    // Lower each function - parameters need to be in the vars dictionary
    let lowFuncs =
        cpsProg.Functions |> List.map (fun cpsFunc ->
            // Create fresh vregs for parameters
            let paramVars =
                cpsFunc.Params |> List.mapi (fun i param -> (param, i))

            // Lower body with parameters in scope
            { FunDef.Name = Ident.toLabel cpsFunc.Name
              Params = List.length cpsFunc.Params
              ThisParam = false
              EnvParam = false
              DirectCallAbi = false
              Body = lowerWithVars paramVars cpsFunc.Body })

    // Lower main
    let lowMain = lower cpsProg.Main

    { Program.Functions = lowFuncs
      Main = lowMain }

/// Lower a single function definition
let lowerFunction (cpsFunc: LinearCps.FunDef) : FunDef =
    // Create fresh vregs for parameters
    let paramVars =
        cpsFunc.Params |> List.mapi (fun i param -> (param, i))

    // Lower body with parameters in scope
    { FunDef.Name = Ident.toLabel cpsFunc.Name
      Params = List.length cpsFunc.Params
      ThisParam = false
      EnvParam = false
      DirectCallAbi = false
      Body = lowerWithVars paramVars cpsFunc.Body }
