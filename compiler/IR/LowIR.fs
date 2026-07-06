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
    | LowSemanticBuiltin of HighLang.SemanticBuiltinRef
    | LowJsOp of JsOp           // JS semantics operations

let primopSemanticDomain = function
    | LowOp _
    | LowIntrinsic _ -> HighLang.MachineSemantics
    | LowJsOp _ -> HighLang.JavaScriptSemantics
    | LowBuiltin _ -> HighLang.UnknownSemantics
    | LowSemanticBuiltin builtin -> builtin.Domain

let primopBuiltinName = function
    | LowBuiltin name -> Some name
    | LowSemanticBuiltin builtin -> Some builtin.Name
    | _ -> None

let semanticLowBuiltin domain name =
    LowSemanticBuiltin(HighLang.semanticBuiltinRef domain name)

let fsharpLowBuiltin name =
    semanticLowBuiltin HighLang.FSharpSemantics name

let javaScriptLowBuiltin name =
    semanticLowBuiltin HighLang.JavaScriptSemantics name

let sharedAbiLowBuiltin name =
    semanticLowBuiltin HighLang.SharedAbiSemantics name

let runtimeLowBuiltin name =
    semanticLowBuiltin HighLang.RuntimeSemantics name

let lowBuiltinLike _ name =
    fsharpLowBuiltin name

let normalizeSemanticPrimop = function
    | LowSemanticBuiltin builtin -> LowBuiltin builtin.Name
    | prim -> prim

let private primopSemanticDomainMismatches path prim =
    SemanticDomains.semanticDomainMismatchErrors
        HighLang.builtinSemanticDomain
        path
        None
        (fun _ -> None)
        (function LowSemanticBuiltin builtin -> Some builtin | _ -> None)
        prim

let isFSharpPackedAggregateConstructorName (name: string) =
    BuiltinMetadata.isFSharpPackedAggregateConstructorName name

let isFSharpByteArrayConstructorName (name: string) =
    BuiltinMetadata.isFSharpByteArrayConstructorName name

let isFSharpAggregateAllocationConstructorName (name: string) =
    BuiltinMetadata.isFSharpAggregateAllocationConstructorName name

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

    go Map.empty expr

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

let validateSemanticBuiltinDomains (expr: Expr) : string list =
    let rec go path expr =
        match expr with
        | LetPrim(v, prim, _, body) ->
            primopSemanticDomainMismatches (sprintf "%s.LetPrim(v%d)" path v) prim
            @ go (sprintf "%s.body" path) body
        | LetAtom(_, _, body)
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
            go (sprintf "%s.body" path) body
        | CaseJsBool(_, thn, els)
        | CaseRawBool(_, thn, els) ->
            go (sprintf "%s.then" path) thn @ go (sprintf "%s.else" path) els
        | MultiLabel blocks ->
            blocks
            |> List.collect (fun (name, _, body) -> go (sprintf "%s.%s" path name) body)
        | Loop(_, _, _, body, after) ->
            go (sprintf "%s.loop-body" path) body @ go (sprintf "%s.after" path) after
        | PushCatchFrame(_, _, body, afterBody) ->
            go (sprintf "%s.catch-body" path) body @ go (sprintf "%s.after-catch" path) afterBody
        | Return _
        | Goto _
        | GotoArgs _
        | Throw _
        | ThrowWithUnwind _ ->
            []

    go "root" expr

let requireSemanticBuiltinDomains context expr =
    match validateSemanticBuiltinDomains expr with
    | [] -> expr
    | errors ->
        failwithf
            "LowIR semantic builtin validation failed for %s:\n%s"
            context
            (String.concat "\n" errors)

let normalizeSemanticBuiltins (expr: Expr) : Expr =
    let expr = requireSemanticBuiltinDomains "normalizeSemanticBuiltins" expr
    let rec go expr =
        match expr with
        | LetAtom(v, atom, body) -> LetAtom(v, atom, go body)
        | LetPrim(v, prim, args, body) -> LetPrim(v, normalizeSemanticPrimop prim, args, go body)
        | CaseJsBool(cond, thn, els) -> CaseJsBool(cond, go thn, go els)
        | CaseRawBool(cond, thn, els) -> CaseRawBool(cond, go thn, go els)
        | Return _ -> expr
        | Label(name, body) -> Label(name, go body)
        | Goto _ -> expr
        | GotoArgs _ -> expr
        | MultiLabel blocks ->
            MultiLabel(blocks |> List.map (fun (name, pars, body) -> name, pars, go body))
        | Loop(loopVars, initValues, condition, body, after) ->
            Loop(loopVars, initValues, condition, go body, go after)
        | Call(v, func, args, body) -> Call(v, func, args, go body)
        | CallIndirect(v, addr, args, body) -> CallIndirect(v, addr, args, go body)
        | CallDirect(v, addr, args, body) -> CallDirect(v, addr, args, go body)
        | JsCall(v, func, thisArg, args, body) -> JsCall(v, func, thisArg, args, go body)
        | JsCallIndirect(v, addr, thisArg, args, body) -> JsCallIndirect(v, addr, thisArg, args, go body)
        | LetAllocPtr(v, body) -> LetAllocPtr(v, go body)
        | SetAllocPtr(atom, body) -> SetAllocPtr(atom, go body)
        | LetLoad(v, width, ptr, body) -> LetLoad(v, width, ptr, go body)
        | Store(width, ptr, value, body) -> Store(width, ptr, value, go body)
        | LetPtrAdd(v, ptr, offset, body) -> LetPtrAdd(v, ptr, offset, go body)
        | LetHeapLoad(v, width, ptr, offset, body) -> LetHeapLoad(v, width, ptr, offset, go body)
        | HeapStore(width, ptr, offset, value, body) -> HeapStore(width, ptr, offset, value, go body)
        | LetICGet(v, obj, propHash, icDataAddr, body) -> LetICGet(v, obj, propHash, icDataAddr, go body)
        | LetFuncAddr(v, funcName, body) -> LetFuncAddr(v, funcName, go body)
        | LetJsArgCount(v, body) -> LetJsArgCount(v, go body)
        | LetJsArgsBase(v, body) -> LetJsArgsBase(v, go body)
        | Throw _ -> expr
        | PushCatchFrame(ctxAddr, handlerLabel, body, afterBody) ->
            PushCatchFrame(ctxAddr, handlerLabel, go body, go afterBody)
        | PushCatch(handlerLabel, body) -> PushCatch(handlerLabel, go body)
        | PopCatch body -> PopCatch(go body)
        | ThrowWithUnwind _ -> expr
        | LetJsPropGet(v, obj, prop, body) -> LetJsPropGet(v, obj, prop, go body)
        | LetJsPropGetDyn(v, obj, key, body) -> LetJsPropGetDyn(v, obj, key, go body)
        | JsPropSet(obj, prop, value, body) -> JsPropSet(obj, prop, value, go body)
        | JsPropSetDyn(obj, key, value, body) -> JsPropSetDyn(obj, key, value, go body)
        | LetJsArrayGet(v, arr, idx, body) -> LetJsArrayGet(v, arr, idx, go body)
        | JsArraySet(arr, idx, value, body) -> JsArraySet(arr, idx, value, go body)
        | LetJsNewArray(v, elems, body) -> LetJsNewArray(v, elems, go body)
        | LetFSharpPackedAggregate(v, ctorName, elems, body) -> LetFSharpPackedAggregate(v, ctorName, elems, go body)
        | LetJsNewObject(v, props, body) -> LetJsNewObject(v, props, go body)

    go expr

let normalizeSemanticBuiltinProgram (program: Program) : Program =
    { Functions =
        program.Functions
        |> List.map (fun f -> { f with Body = normalizeSemanticBuiltins f.Body })
      Main = normalizeSemanticBuiltins program.Main }
