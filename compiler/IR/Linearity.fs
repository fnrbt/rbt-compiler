/// Linearity Pass for CPS
/// Transforms CpsExpr to enforce linear use of variables:
/// - Variables used 0 times → insert Drop
/// - Variables used 2+ times → insert LetDup
///
/// After this pass, each variable is used exactly once.
module Js.IR.Linearity

open Js.IR.Ident
open Js.IR.CpsConvert
open Js.IR.FrameState
open System.Threading

// ============================================================================
// Linear CPS IR (CpsExpr + linearity nodes)
// ============================================================================

/// Lambda/continuation classification (mirrored from CpsConvert)
type LambdaKind =
    | OneShot      // Administrative: join points, loops - stack/inline
    | AwaitResume  // Await continuation: OneShot semantics, but lifted to function for saving
    | Escaping     // User lambdas: stored, returned - needs heap closure

/// Linear CPS values
type LValue =
    | LConst of int64
    | LVar of Ident

/// Linear CPS primitives
type LPrim =
    | LOp of Js.IR.Types.Op
    | LJsOp of Js.IR.Types.JsOp
    | LBuiltin of string
    | LIntrinsic of Js.IR.Types.Intrinsic

/// Linear CPS expressions
type LExpr =
    // Bind value
    | LLetVal of var: Ident * value: LValue * body: LExpr

    // Primitive operation
    | LLetPrim of var: Ident * prim: LPrim * args: LValue list * body: LExpr

    // Linearity management
    | LLetDup of var1: Ident * var2: Ident * source: LValue * body: LExpr
    | LDrop of var: Ident * body: LExpr

    // Memory operations
    | LLetLoad of var: Ident * width: Js.IR.Types.Width * ptr: LValue * body: LExpr
    | LStore of width: Js.IR.Types.Width * ptr: LValue * value: LValue * body: LExpr

    // Box operations (will lower to memory)
    | LLetAllocBox of var: Ident * initial: LValue * body: LExpr
    | LLetLoadBox of var: Ident * box: LValue * body: LExpr
    | LStoreBox of box: LValue * value: LValue * body: LExpr

    // Closure operations (will lower to memory)
    | LLetMakeClosure of var: Ident * funcName: Ident * captures: LValue list * body: LExpr
    | LLetEnvGet of var: Ident * env: Ident * slot: int * body: LExpr

    // JS structural
    | LLetJsPropGet of var: Ident * obj: LValue * prop: string * body: LExpr
    | LJsPropSet of obj: LValue * prop: string * value: LValue * body: LExpr
    | LLetJsPropGetDyn of var: Ident * obj: LValue * key: LValue * body: LExpr
    | LJsPropSetDyn of obj: LValue * key: LValue * value: LValue * body: LExpr
    | LLetJsArrayGet of var: Ident * arr: LValue * idx: LValue * body: LExpr
    | LJsArraySet of arr: LValue * idx: LValue * value: LValue * body: LExpr
    | LLetJsNewArray of var: Ident * elems: LValue list * body: LExpr
    | LLetJsNewObject of var: Ident * props: (string * LValue) list * body: LExpr
    | LLetFuncAddr of var: Ident * funcName: Ident * body: LExpr
    | LLetICGet of var: Ident * obj: LValue * propHash: int64 * icDataAddr: int64 * body: LExpr
    | LLetAwait of var: Ident * promise: LValue * asyncPromise: Ident * resumeCont: Ident * resumeBody: LExpr

    // Continuation definition and application
    | LLetCont of name: Ident * params: Ident list * kind: LambdaKind * contBody: LExpr * body: LExpr
    | LAppCont of cont: Ident * args: LValue list

    // Conditional
    | LIf of cond: LValue * thn: LExpr * els: LExpr

    // Calls
    | LCall of var: Ident * func: Ident * args: LValue list * body: LExpr
    | LCallIndirect of var: Ident * addr: LValue * args: LValue list * body: LExpr
    | LClosureCall of var: Ident * closure: LValue * args: LValue list * body: LExpr

    // Exception handling
    | LTry of body: LExpr
           * catches: (int * Ident list * LExpr) list
           * catchAll: LExpr option
    | LThrow of tag: int * payload: LValue list
    | LRethrow of depth: int

    // Note: LAwait no longer exists - await is expanded at CPS level

    // Halt
    | LHalt of LValue

/// Linear function definition
type LFunDef = {
    Name: Ident
    Params: Ident list
    HasThisParam: bool
    HasEnvParam: bool
    Body: LExpr
}

/// Linear program
type LProgram = {
    Functions: LFunDef list
    Main: LExpr
}

type AwaitResumeOsrInput = {
    ContName: Ident
    OutcomeTagParam: Ident
    RejectedOutcomeTagBits: int64
    ResumeValueParam: Ident
    ThrowMarkerBits: int64
    RejectedContName: Ident option
}

let private detectFunParams (ps: Ident list) : bool * bool =
    let hasThis =
        match ps with
        | first :: _ ->
            first = Ident.gen "this" || (Ident.name first).StartsWith("arrowThis")
        | [] -> false
    let hasEnv =
        match ps with
        | _ :: second :: _ when hasThis -> Ident.name second = "env" || (Ident.name second).StartsWith("env_")
        | first :: _ -> Ident.name first = "env" || (Ident.name first).StartsWith("env_")
        | [] -> false
    hasThis, hasEnv

// ============================================================================
// Free variable collection for LExpr (syntactic - no analysis needed)
// ============================================================================

/// Collect free variables in an LExpr
let rec freeVarsL (e: LExpr) : Set<Ident> =
    let freeValue v =
        match v with
        | LVar x -> Set.singleton x
        | LConst _ -> Set.empty

    let freeValues vs = vs |> List.map freeValue |> Set.unionMany

    match e with
    | LLetVal(var, value, body) ->
        Set.union (freeValue value) (Set.remove var (freeVarsL body))

    | LLetPrim(var, _, args, body) ->
        Set.union (freeValues args) (Set.remove var (freeVarsL body))

    | LLetDup(var1, var2, src, body) ->
        let bodyFv = freeVarsL body
        Set.union (freeValue src) (bodyFv |> Set.remove var1 |> Set.remove var2)

    | LDrop(var, body) ->
        Set.add var (freeVarsL body)

    | LLetLoad(var, _, ptr, body) ->
        Set.union (freeValue ptr) (Set.remove var (freeVarsL body))

    | LStore(_, ptr, value, body) ->
        Set.unionMany [freeValue ptr; freeValue value; freeVarsL body]

    | LLetAllocBox(var, initial, body) ->
        Set.union (freeValue initial) (Set.remove var (freeVarsL body))

    | LLetLoadBox(var, box, body) ->
        Set.union (freeValue box) (Set.remove var (freeVarsL body))

    | LStoreBox(box, value, body) ->
        Set.unionMany [freeValue box; freeValue value; freeVarsL body]

    | LLetMakeClosure(var, _, captures, body) ->
        Set.union (freeValues captures) (Set.remove var (freeVarsL body))

    | LLetEnvGet(var, env, _, body) ->
        Set.add env (Set.remove var (freeVarsL body))

    | LLetJsPropGet(var, obj, _, body) ->
        Set.union (freeValue obj) (Set.remove var (freeVarsL body))

    | LJsPropSet(obj, _, value, body) ->
        Set.unionMany [freeValue obj; freeValue value; freeVarsL body]

    | LLetJsPropGetDyn(var, obj, key, body) ->
        Set.unionMany [freeValue obj; freeValue key; Set.remove var (freeVarsL body)]

    | LJsPropSetDyn(obj, key, value, body) ->
        Set.unionMany [freeValue obj; freeValue key; freeValue value; freeVarsL body]

    | LLetJsArrayGet(var, arr, idx, body) ->
        Set.unionMany [freeValue arr; freeValue idx; Set.remove var (freeVarsL body)]

    | LJsArraySet(arr, idx, value, body) ->
        Set.unionMany [freeValue arr; freeValue idx; freeValue value; freeVarsL body]

    | LLetJsNewArray(var, elems, body) ->
        Set.union (freeValues elems) (Set.remove var (freeVarsL body))

    | LLetJsNewObject(var, props, body) ->
        let propFvs = props |> List.map (snd >> freeValue) |> Set.unionMany
        Set.union propFvs (Set.remove var (freeVarsL body))

    | LLetFuncAddr(var, _, body) ->
        Set.remove var (freeVarsL body)

    | LLetICGet(var, obj, _, _, body) ->
        Set.union (freeValue obj) (Set.remove var (freeVarsL body))

    | LLetAwait(var, promise, asyncPromise, resumeCont, resumeBody) ->
        Set.unionMany [
            freeValue promise
            Set.ofList [asyncPromise; resumeCont]
            Set.remove var (freeVarsL resumeBody)
        ]

    | LLetCont(name, pars, _, contBody, body) ->
        // Free vars of cont body minus params, union with free vars of body
        let contFv = Set.difference (freeVarsL contBody) (Set.ofList pars)
        Set.union contFv (freeVarsL body)

    | LAppCont(_, args) ->
        freeValues args

    | LIf(cond, thn, els) ->
        Set.unionMany [freeValue cond; freeVarsL thn; freeVarsL els]

    | LCall(var, _, args, body) ->
        Set.union (freeValues args) (Set.remove var (freeVarsL body))

    | LCallIndirect(var, addr, args, body) ->
        Set.unionMany [freeValue addr; freeValues args; Set.remove var (freeVarsL body)]

    | LClosureCall(var, closure, args, body) ->
        Set.unionMany [freeValue closure; freeValues args; Set.remove var (freeVarsL body)]

    | LTry(body, catches, catchAll) ->
        let bodyFv = freeVarsL body
        let catchFvs = catches |> List.map (fun (_, pars, h) ->
            Set.difference (freeVarsL h) (Set.ofList pars))
        let catchAllFv = catchAll |> Option.map freeVarsL |> Option.defaultValue Set.empty
        Set.unionMany (bodyFv :: catchAllFv :: catchFvs)

    | LThrow(_, payload) ->
        freeValues payload

    | LRethrow _ ->
        Set.empty

    | LHalt v ->
        freeValue v

type AwaitResumeInfo = {
    EnclosingFunction: Ident option
    ContName: Ident
    ContParams: Ident list
    AwaitResultVar: Ident option
    AwaitResultUsed: bool
    AwaitPromiseVar: Ident option
    AwaitPendingOrigin: FrameSlotOrigin option
    AwaitResumeOrigin: FrameSlotOrigin option
    AwaitControlStack: FrameSlotOrigin list
    RejectedContName: Ident option
    AsyncPromise: Ident option
    ResumeCont: Ident option
    FreeVars: Ident list
    ResumeBodyFreeVars: Ident list
    EnvBindings: (Ident * int) list
    ClosureCaptures: Ident list
    ClosureCaptureValues: LValue list
    // Placeholder for the OSR frame-state migration. These origins are still
    // mostly unknown until B3 safepoints export their abstract frame slots, but
    // the metadata shape is now present so callers stop treating source names as
    // the OSR contract.
    ClosureCaptureOrigins: FrameSlotOrigin list
    ClosureCaptureDescriptors: FrameState.ContinuationCaptureDescriptor list
    HasEnvParam: bool
}

let private valueVars = function
    | LVar id -> Set.singleton id
    | LConst _ -> Set.empty

let private originOfLValue = function
    | LConst bits -> FrameConst bits
    | LVar id -> FrameState.getOrUnknown id

let private bindIfMissing (id: Ident) (origin: FrameSlotOrigin) =
    match FrameState.tryGet id, origin with
    | Some (FrameUnknown _), FrameEval _ -> FrameState.set id origin
    | Some _ , _ -> ()
    | None, _ -> FrameState.set id origin

let private bindJsResultIfMissing (id: Ident) (kind: FrameResultKind) =
    match FrameState.tryGet id with
    | Some _ -> ()
    | None ->
        match FrameState.tryTakeJsResultOriginKind kind with
        | Some origin -> FrameState.set id origin
        | None -> FrameState.set id (FrameUnknown(Ident.toLabel id))

let private valuesVars values = values |> List.map valueVars |> Set.unionMany

let private collectContLiveParamSets (prog: LProgram) =
    let live = System.Collections.Generic.Dictionary<Ident, Ident list * Set<Ident>>()
    let rec walk = function
        | LLetCont(name, pars, _, contBody, body) ->
            live.[name] <- (pars, Set.intersect (Set.ofList pars) (freeVarsL contBody))
            walk contBody; walk body
        | LLetVal(_, _, body)
        | LLetPrim(_, _, _, body)
        | LLetDup(_, _, _, body)
        | LDrop(_, body)
        | LLetLoad(_, _, _, body)
        | LStore(_, _, _, body)
        | LLetAllocBox(_, _, body)
        | LLetLoadBox(_, _, body)
        | LStoreBox(_, _, body)
        | LLetMakeClosure(_, _, _, body)
        | LLetEnvGet(_, _, _, body)
        | LLetJsPropGet(_, _, _, body)
        | LJsPropSet(_, _, _, body)
        | LLetJsPropGetDyn(_, _, _, body)
        | LJsPropSetDyn(_, _, _, body)
        | LLetJsArrayGet(_, _, _, body)
        | LJsArraySet(_, _, _, body)
        | LLetJsNewArray(_, _, body)
        | LLetJsNewObject(_, _, body)
        | LLetFuncAddr(_, _, body)
        | LLetICGet(_, _, _, _, body)
        | LLetAwait(_, _, _, _, body)
        | LCall(_, _, _, body)
        | LCallIndirect(_, _, _, body)
        | LClosureCall(_, _, _, body) -> walk body
        | LIf(_, thn, els) -> walk thn; walk els
        | LTry(body, catches, catchAll) -> walk body; for (_, _, h) in catches do walk h; catchAll |> Option.iter walk
        | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ -> ()
    for f in prog.Functions do walk f.Body
    walk prog.Main
    live |> Seq.map (fun kv -> kv.Key, kv.Value) |> Map.ofSeq

let private meaningfulValueUses (liveParams: Map<Ident, Ident list * Set<Ident>>) (expr: LExpr) =
    let rec loop e =
        match e with
        | LLetVal(var, value, body) -> Set.union (valueVars value) (Set.remove var (loop body))
        | LLetPrim(var, _, args, body) -> Set.union (valuesVars args) (Set.remove var (loop body))
        | LLetDup(var1, var2, _, body) -> loop body |> Set.remove var1 |> Set.remove var2
        | LDrop(_, body) -> loop body
        | LLetLoad(var, _, ptr, body) -> Set.union (valueVars ptr) (Set.remove var (loop body))
        | LStore(_, ptr, value, body) -> Set.unionMany [valueVars ptr; valueVars value; loop body]
        | LLetAllocBox(var, initial, body) -> Set.union (valueVars initial) (Set.remove var (loop body))
        | LLetLoadBox(var, box, body) -> Set.union (valueVars box) (Set.remove var (loop body))
        | LStoreBox(box, value, body) -> Set.unionMany [valueVars box; valueVars value; loop body]
        | LLetMakeClosure(var, _, captures, body) -> Set.union (valuesVars captures) (Set.remove var (loop body))
        | LLetEnvGet(var, env, _, body) -> Set.add env (Set.remove var (loop body))
        | LLetJsPropGet(var, obj, _, body) -> Set.union (valueVars obj) (Set.remove var (loop body))
        | LJsPropSet(obj, _, value, body) -> Set.unionMany [valueVars obj; valueVars value; loop body]
        | LLetJsPropGetDyn(var, obj, key, body) -> Set.unionMany [valueVars obj; valueVars key; Set.remove var (loop body)]
        | LJsPropSetDyn(obj, key, value, body) -> Set.unionMany [valueVars obj; valueVars key; valueVars value; loop body]
        | LLetJsArrayGet(var, arr, idx, body) -> Set.unionMany [valueVars arr; valueVars idx; Set.remove var (loop body)]
        | LJsArraySet(arr, idx, value, body) -> Set.unionMany [valueVars arr; valueVars idx; valueVars value; loop body]
        | LLetJsNewArray(var, elems, body) -> Set.union (valuesVars elems) (Set.remove var (loop body))
        | LLetJsNewObject(var, props, body) -> Set.union (props |> List.map snd |> valuesVars) (Set.remove var (loop body))
        | LLetFuncAddr(var, _, body) -> Set.remove var (loop body)
        | LLetICGet(var, obj, _, _, body) -> Set.union (valueVars obj) (Set.remove var (loop body))
        | LLetAwait(var, promise, asyncPromise, resumeCont, resumeBody) -> Set.unionMany [valueVars promise; Set.ofList [asyncPromise; resumeCont]; Set.remove var (loop resumeBody)]
        | LLetCont(name, pars, _, contBody, body) ->
            let contUses = pars |> List.fold (fun s p -> Set.remove p s) (loop contBody) |> Set.remove name
            Set.union contUses (loop body)
        | LAppCont(cont, args) ->
            match Map.tryFind cont liveParams with
            | Some (pars, live) ->
                args
                |> List.mapi (fun i a -> i, a)
                |> List.choose (fun (i, a) ->
                    match List.tryItem i pars with
                    | Some p when not (Set.contains p live) -> None
                    | _ -> Some a)
                |> valuesVars
            | None -> valuesVars args
        | LIf(cond, thn, els) -> Set.unionMany [valueVars cond; loop thn; loop els]
        | LCall(var, _, args, body) -> Set.union (valuesVars args) (Set.remove var (loop body))
        | LCallIndirect(var, addr, args, body) -> Set.unionMany [valueVars addr; valuesVars args; Set.remove var (loop body)]
        | LClosureCall(var, closure, args, body) ->
            let argUses =
                match closure with
                | LVar cont ->
                    match Map.tryFind cont liveParams with
                    | Some (pars, live) ->
                        // Closure calls to lifted continuations carry an explicit thisArg
                        // in args[0]. Escaping/lifted continuations also have an implicit
                        // env param which is supplied by the closure object, not by args.
                        // Therefore args[1] maps to params[1] when params[0] is env.
                        let callPars =
                            match pars with
                            | p :: rest when Ident.name p = "env" || (Ident.name p).StartsWith("env_") -> rest
                            | _ -> pars
                        args
                        |> List.mapi (fun i a -> i, a)
                        |> List.choose (fun (i, a) ->
                            if i = 0 then Some a
                            else
                                match List.tryItem (i - 1) callPars with
                                | Some p when not (Set.contains p live) -> None
                                | _ -> Some a)
                        |> valuesVars
                    | None -> valuesVars args
                | _ -> valuesVars args
            Set.unionMany [valueVars closure; argUses; Set.remove var (loop body)]
        | LTry(body, catches, catchAll) ->
            Set.unionMany ([loop body] @ (catches |> List.map (fun (_, _, h) -> loop h)) @ [catchAll |> Option.map loop |> Option.defaultValue Set.empty])
        | LThrow(_, payload) -> valuesVars payload
        | LRethrow _ -> Set.empty
        | LHalt v -> valueVars v
    loop expr

let private tryFindClosureCaptureValuesInExpr (name: Ident) (e: LExpr) : LValue list option =
    let rec loop = function
        | LLetMakeClosure(var, funcName, captures, _) when var = name && funcName = name ->
            Some captures
        | LLetVal(_, _, body)
        | LLetPrim(_, _, _, body)
        | LLetDup(_, _, _, body)
        | LDrop(_, body)
        | LLetLoad(_, _, _, body)
        | LStore(_, _, _, body)
        | LLetAllocBox(_, _, body)
        | LLetLoadBox(_, _, body)
        | LStoreBox(_, _, body)
        | LLetMakeClosure(_, _, _, body)
        | LLetEnvGet(_, _, _, body)
        | LLetJsPropGet(_, _, _, body)
        | LJsPropSet(_, _, _, body)
        | LLetJsPropGetDyn(_, _, _, body)
        | LJsPropSetDyn(_, _, _, body)
        | LLetJsArrayGet(_, _, _, body)
        | LJsArraySet(_, _, _, body)
        | LLetJsNewArray(_, _, body)
        | LLetJsNewObject(_, _, body)
        | LLetFuncAddr(_, _, body)
        | LLetICGet(_, _, _, _, body)
        | LLetAwait(_, _, _, _, body)
        | LCall(_, _, _, body)
        | LCallIndirect(_, _, _, body)
        | LClosureCall(_, _, _, body) -> loop body
        | LIf(_, thn, els) -> match loop thn with Some x -> Some x | None -> loop els
        | LTry(body, catches, catchAll) ->
            match loop body with
            | Some x -> Some x
            | None -> catches |> List.tryPick (fun (_, _, h) -> loop h) |> Option.orElseWith (fun () -> catchAll |> Option.bind loop)
        | LLetCont(_, _, _, contBody, body) -> match loop contBody with Some x -> Some x | None -> loop body
        | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ -> None
    loop e

let tryFindClosureCaptureValues (name: Ident) (prog: LProgram) : LValue list option =
    prog.Functions
    |> List.tryPick (fun f -> tryFindClosureCaptureValuesInExpr name f.Body)
    |> Option.orElseWith (fun () -> tryFindClosureCaptureValuesInExpr name prog.Main)

type ContinuationCaptureInfo = {
    Values: LValue list
    Labels: string list
    Descriptors: FrameState.ContinuationCaptureDescriptor list
}

let propagateLinearFrameOrigins (prog: LProgram) =
    let originOfValue = function
        | LConst bits -> FrameConst bits
        | LVar id -> FrameState.getOrUnknown id
    let bindIfUnknown id origin =
        match FrameState.tryGet id with
        | Some (FrameUnknown _) -> FrameState.set id origin
        | Some _ -> ()
        | None -> FrameState.set id origin
    let rec walk contParams expr =
        match expr with
        | LLetVal(var, value, body) ->
            bindIfUnknown var (originOfValue value)
            walk contParams body
        | LLetDup(_, copy, value, body) ->
            bindIfUnknown copy (originOfValue value)
            walk contParams body
        | LLetAllocBox(var, initial, body) ->
            bindIfUnknown var (FrameBox(Ident.toLabel var, originOfValue initial))
            walk contParams body
        | LLetCont(name, pars, _, contBody, body) ->
            let contParamsForBody = Map.add name pars contParams
            walk contParamsForBody body
            walk contParamsForBody contBody
        | LAppCont(k, args) ->
            match Map.tryFind k contParams with
            | Some pars -> (pars, args) ||> List.iter2 (fun p a -> bindIfUnknown p (originOfValue a))
            | None -> ()
        | LLetPrim(_, _, _, body)
        | LDrop(_, body)
        | LLetLoad(_, _, _, body)
        | LStore(_, _, _, body)
        | LLetLoadBox(_, _, body)
        | LStoreBox(_, _, body)
        | LLetMakeClosure(_, _, _, body)
        | LLetEnvGet(_, _, _, body)
        | LLetJsPropGet(_, _, _, body)
        | LJsPropSet(_, _, _, body)
        | LLetJsPropGetDyn(_, _, _, body)
        | LJsPropSetDyn(_, _, _, body)
        | LLetJsArrayGet(_, _, _, body)
        | LJsArraySet(_, _, _, body)
        | LLetJsNewArray(_, _, body)
        | LLetJsNewObject(_, _, body)
        | LLetFuncAddr(_, _, body)
        | LLetICGet(_, _, _, _, body)
        | LLetAwait(_, _, _, _, body)
        | LCall(_, _, _, body)
        | LCallIndirect(_, _, _, body)
        | LClosureCall(_, _, _, body) -> walk contParams body
        | LIf(_, thn, els) -> walk contParams thn; walk contParams els
        | LTry(body, catches, catchAll) ->
            walk contParams body
            catches |> List.iter (fun (_, _, h) -> walk contParams h)
            catchAll |> Option.iter (walk contParams)
        | LThrow _ | LRethrow _ | LHalt _ -> ()
    prog.Functions |> List.iter (fun f -> walk Map.empty f.Body)
    walk Map.empty prog.Main

let private collectLinearityEnvParams (prog: LProgram) =
    let rec walk acc = function
        | LLetEnvGet(_, env, _, body) -> walk (Set.add env acc) body
        | LLetVal(_, _, body)
        | LLetPrim(_, _, _, body)
        | LLetDup(_, _, _, body)
        | LDrop(_, body)
        | LLetLoad(_, _, _, body)
        | LStore(_, _, _, body)
        | LLetAllocBox(_, _, body)
        | LLetLoadBox(_, _, body)
        | LStoreBox(_, _, body)
        | LLetMakeClosure(_, _, _, body)
        | LLetJsPropGet(_, _, _, body)
        | LJsPropSet(_, _, _, body)
        | LLetJsPropGetDyn(_, _, _, body)
        | LJsPropSetDyn(_, _, _, body)
        | LLetJsArrayGet(_, _, _, body)
        | LJsArraySet(_, _, _, body)
        | LLetJsNewArray(_, _, body)
        | LLetJsNewObject(_, _, body)
        | LLetFuncAddr(_, _, body)
        | LLetICGet(_, _, _, _, body)
        | LLetAwait(_, _, _, _, body)
        | LCall(_, _, _, body)
        | LCallIndirect(_, _, _, body)
        | LClosureCall(_, _, _, body) -> walk acc body
        | LLetCont(_, _, _, contBody, body) -> walk (walk acc body) contBody
        | LIf(_, thn, els) -> walk (walk acc thn) els
        | LTry(body, catches, catchAll) ->
            let acc = walk acc body
            let acc = catches |> List.fold (fun a (_, _, h) -> walk a h) acc
            catchAll |> Option.map (walk acc) |> Option.defaultValue acc
        | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ -> acc
    let acc = prog.Functions |> List.fold (fun a f -> walk a f.Body) Set.empty
    walk acc prog.Main

let describeCaptureValuesWithOrigins (values: LValue list) (priorOrigins: Map<string, FrameSlotOrigin>) : ContinuationCaptureInfo =
    let originOfValue = function
        | LConst bits -> FrameConst bits
        | LVar id ->
            let label = Ident.toLabel id
            let origin = FrameState.getOrUnknown id
            priorOrigins |> Map.tryFind label |> Option.defaultValue origin
    let labels = values |> List.map (function LVar id -> Ident.toLabel id | LConst bits -> sprintf "#const:0x%X" (uint64 bits))
    let descriptors = values |> List.mapi (fun i value -> { FrameState.Index = i; FrameState.Origin = originOfValue value })
    { Values = values; Labels = labels; Descriptors = descriptors }

let describeContinuationCapturesWithOrigins (name: Ident) (priorOrigins: Map<string, FrameSlotOrigin>) (prog: LProgram) : ContinuationCaptureInfo option =
    let envParams = collectLinearityEnvParams prog
    let priorOrigins =
        envParams
        |> Set.fold (fun acc id -> Map.add (Ident.toLabel id) FrameEnv acc) priorOrigins
    tryFindClosureCaptureValues name prog
    |> Option.map (fun values -> describeCaptureValuesWithOrigins values priorOrigins)

let describeContinuationCaptures (name: Ident) (prog: LProgram) : ContinuationCaptureInfo option =
    describeContinuationCapturesWithOrigins name Map.empty prog

let private leadingEnvBindings (e: LExpr) : (Ident * int) list =
    let rec loop acc = function
        | LLetEnvGet(var, env, slot, body) -> loop ((var, slot) :: acc) body
        | other -> List.rev acc
    loop [] e

let rec private containsEnvGet (e: LExpr) : bool =
    match e with
    | LLetEnvGet _ -> true
    | LLetVal(_, _, body)
    | LLetPrim(_, _, _, body)
    | LLetDup(_, _, _, body)
    | LDrop(_, body)
    | LLetLoad(_, _, _, body)
    | LStore(_, _, _, body)
    | LLetAllocBox(_, _, body)
    | LLetLoadBox(_, _, body)
    | LStoreBox(_, _, body)
    | LLetMakeClosure(_, _, _, body)
    | LLetJsPropGet(_, _, _, body)
    | LJsPropSet(_, _, _, body)
    | LLetJsPropGetDyn(_, _, _, body)
    | LJsPropSetDyn(_, _, _, body)
    | LLetJsArrayGet(_, _, _, body)
    | LJsArraySet(_, _, _, body)
    | LLetJsNewArray(_, _, body)
    | LLetJsNewObject(_, _, body)
    | LLetFuncAddr(_, _, body)
    | LLetICGet(_, _, _, _, body)
    | LCall(_, _, _, body)
    | LCallIndirect(_, _, _, body)
    | LClosureCall(_, _, _, body)
    | LLetCont(_, _, _, _, body) -> containsEnvGet body
    | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ -> false
    | LLetAwait(_, _, _, _, resumeBody) -> containsEnvGet resumeBody
    | LIf(_, thn, els) -> containsEnvGet thn || containsEnvGet els
    | LTry(body, catches, catchAll) ->
        containsEnvGet body
        || (catches |> List.exists (fun (_, _, h) -> containsEnvGet h))
        || (catchAll |> Option.exists containsEnvGet)

let rec private valueUses names = function
    | LVar v -> Set.contains v names
    | LConst _ -> false

let rec private exprUses names = function
    | LLetVal(_, x, body) -> valueUses names x || exprUses names body
    | LLetPrim(_, _, args, body) -> List.exists (valueUses names) args || exprUses names body
    | LLetDup(_, _, v, body) -> valueUses names v || exprUses names body
    | LDrop(v, body) -> Set.contains v names || exprUses names body
    | LLetLoad(_, _, p, body) -> valueUses names p || exprUses names body
    | LStore(_, p, v, body) -> valueUses names p || valueUses names v || exprUses names body
    | LLetAllocBox(_, init, body) -> valueUses names init || exprUses names body
    | LLetLoadBox(_, bx, body) -> valueUses names bx || exprUses names body
    | LStoreBox(bx, v, body) -> valueUses names bx || valueUses names v || exprUses names body
    | LLetMakeClosure(_, _, caps, body) -> List.exists (valueUses names) caps || exprUses names body
    | LLetEnvGet(_, env, _, body) -> Set.contains env names || exprUses names body
    | LLetJsPropGet(_, o, _, body) -> valueUses names o || exprUses names body
    | LJsPropSet(o, _, v, body) -> valueUses names o || valueUses names v || exprUses names body
    | LLetJsPropGetDyn(_, o, k, body) -> valueUses names o || valueUses names k || exprUses names body
    | LJsPropSetDyn(o, k, v, body) -> valueUses names o || valueUses names k || valueUses names v || exprUses names body
    | LLetJsArrayGet(_, a, i, body) -> valueUses names a || valueUses names i || exprUses names body
    | LJsArraySet(a, i, v, body) -> valueUses names a || valueUses names i || valueUses names v || exprUses names body
    | LLetJsNewArray(_, elems, body) -> List.exists (valueUses names) elems || exprUses names body
    | LLetJsNewObject(_, props, body) -> props |> List.exists (fun (_, v) -> valueUses names v) || exprUses names body
    | LLetFuncAddr(_, _, body) -> exprUses names body
    | LLetICGet(_, o, _, _, body) -> valueUses names o || exprUses names body
    | LLetAwait(_, p, ap, k, body) -> valueUses names p || Set.contains ap names || Set.contains k names || exprUses names body
    | LCall(_, f, args, body) -> Set.contains f names || List.exists (valueUses names) args || exprUses names body
    | LCallIndirect(_, f, args, body) -> valueUses names f || List.exists (valueUses names) args || exprUses names body
    | LClosureCall(_, f, args, body) -> valueUses names f || List.exists (valueUses names) args || exprUses names body
    | LIf(c, t, e) -> valueUses names c || exprUses names t || exprUses names e
    | LTry(body, catches, catchAll) -> exprUses names body || (catches |> List.exists (fun (_, _, h) -> exprUses names h)) || (catchAll |> Option.exists (exprUses names))
    | LLetCont(_, ps, _, cb, body) -> exprUses (ps |> List.fold (fun acc p -> Set.remove p acc) names) cb || exprUses names body
    | LAppCont(_, args) -> List.exists (valueUses names) args
    | LThrow(_, args) -> List.exists (valueUses names) args
    | LRethrow _ -> false
    | LHalt v -> valueUses names v

let private tryDeadParamContBody target expr =
    let rec go = function
        | LLetCont(name, pars, _, contBody, body) when name = target && not (exprUses (Set.ofList pars) contBody) -> Some contBody
        | LLetVal(_, _, body)
        | LLetPrim(_, _, _, body)
        | LLetDup(_, _, _, body)
        | LDrop(_, body)
        | LLetLoad(_, _, _, body)
        | LStore(_, _, _, body)
        | LLetAllocBox(_, _, body)
        | LLetLoadBox(_, _, body)
        | LStoreBox(_, _, body)
        | LLetMakeClosure(_, _, _, body)
        | LLetEnvGet(_, _, _, body)
        | LLetJsPropGet(_, _, _, body)
        | LJsPropSet(_, _, _, body)
        | LLetJsPropGetDyn(_, _, _, body)
        | LJsPropSetDyn(_, _, _, body)
        | LLetJsArrayGet(_, _, _, body)
        | LJsArraySet(_, _, _, body)
        | LLetJsNewArray(_, _, body)
        | LLetJsNewObject(_, _, body)
        | LLetFuncAddr(_, _, body)
        | LLetICGet(_, _, _, _, body)
        | LLetAwait(_, _, _, _, body)
        | LCall(_, _, _, body)
        | LCallIndirect(_, _, _, body)
        | LClosureCall(_, _, _, body) -> go body
        | LIf(_, t, e) -> go t |> Option.orElseWith (fun () -> go e)
        | LTry(body, catches, catchAll) ->
            go body
            |> Option.orElseWith (fun () -> catches |> List.tryPick (fun (_, _, h) -> go h))
            |> Option.orElseWith (fun () -> catchAll |> Option.bind go)
        | LLetCont(_, _, _, contBody, body) -> go body |> Option.orElseWith (fun () -> go contBody)
        | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ -> None
    go expr

let private substituteContParams (resumeValueParam: Ident) target expr =
    let substValue subst = function
        | LVar v -> subst |> Map.tryFind v |> Option.defaultValue (LVar v)
        | LConst _ as c -> c
    let removeAll ids subst = ids |> List.fold (fun acc id -> Map.remove id acc) subst
    let rec substExpr subst = function
        | LLetVal(v, x, body) -> LLetVal(v, substValue subst x, substExpr (Map.remove v subst) body)
        | LLetPrim(v, p, args, body) -> LLetPrim(v, p, args |> List.map (substValue subst), substExpr (Map.remove v subst) body)
        | LLetDup(a, b, x, body) -> LLetDup(a, b, substValue subst x, substExpr (subst |> Map.remove a |> Map.remove b) body)
        | LDrop(v, body) ->
            match Map.tryFind v subst with
            | Some (LVar replacement) -> LDrop(replacement, substExpr subst body)
            | Some (LConst _) -> substExpr subst body
            | None -> LDrop(v, substExpr subst body)
        | LLetLoad(v, w, p, body) -> LLetLoad(v, w, substValue subst p, substExpr (Map.remove v subst) body)
        | LStore(w, p, v, body) -> LStore(w, substValue subst p, substValue subst v, substExpr subst body)
        | LLetAllocBox(v, init, body) -> LLetAllocBox(v, substValue subst init, substExpr (Map.remove v subst) body)
        | LLetLoadBox(v, bx, body) -> LLetLoadBox(v, substValue subst bx, substExpr (Map.remove v subst) body)
        | LStoreBox(bx, v, body) -> LStoreBox(substValue subst bx, substValue subst v, substExpr subst body)
        | LLetMakeClosure(v, f, caps, body) -> LLetMakeClosure(v, f, caps |> List.map (substValue subst), substExpr (Map.remove v subst) body)
        | LLetEnvGet(v, env, slot, body) -> LLetEnvGet(v, env, slot, substExpr (subst |> Map.remove v |> Map.remove env) body)
        | LLetJsPropGet(v, o, p, body) -> LLetJsPropGet(v, substValue subst o, p, substExpr (Map.remove v subst) body)
        | LJsPropSet(o, p, v, body) -> LJsPropSet(substValue subst o, p, substValue subst v, substExpr subst body)
        | LLetJsPropGetDyn(v, o, k, body) -> LLetJsPropGetDyn(v, substValue subst o, substValue subst k, substExpr (Map.remove v subst) body)
        | LJsPropSetDyn(o, k, v, body) -> LJsPropSetDyn(substValue subst o, substValue subst k, substValue subst v, substExpr subst body)
        | LLetJsArrayGet(v, a, i, body) -> LLetJsArrayGet(v, substValue subst a, substValue subst i, substExpr (Map.remove v subst) body)
        | LJsArraySet(a, i, v, body) -> LJsArraySet(substValue subst a, substValue subst i, substValue subst v, substExpr subst body)
        | LLetJsNewArray(v, elems, body) -> LLetJsNewArray(v, elems |> List.map (substValue subst), substExpr (Map.remove v subst) body)
        | LLetJsNewObject(v, props, body) -> LLetJsNewObject(v, props |> List.map (fun (k, v) -> k, substValue subst v), substExpr (Map.remove v subst) body)
        | LLetFuncAddr(v, f, body) -> LLetFuncAddr(v, f, substExpr (Map.remove v subst) body)
        | LLetICGet(v, o, h, ic, body) -> LLetICGet(v, substValue subst o, h, ic, substExpr (Map.remove v subst) body)
        | LLetAwait(v, p, ap, k, body) -> LLetAwait(v, substValue subst p, ap, k, substExpr (Map.remove v subst) body)
        | LCall(v, f, args, body) -> LCall(v, f, args |> List.map (substValue subst), substExpr (Map.remove v subst) body)
        | LCallIndirect(v, f, args, body) -> LCallIndirect(v, substValue subst f, args |> List.map (substValue subst), substExpr (Map.remove v subst) body)
        | LClosureCall(v, f, args, body) -> LClosureCall(v, substValue subst f, args |> List.map (substValue subst), substExpr (Map.remove v subst) body)
        | LIf(c, t, e) -> LIf(substValue subst c, substExpr subst t, substExpr subst e)
        | LTry(body, catches, catchAll) ->
            LTry(substExpr subst body,
                 catches |> List.map (fun (tag, ps, h) -> tag, ps, substExpr (removeAll ps subst) h),
                 catchAll |> Option.map (substExpr subst))
        | LLetCont(name, pars, kind, contBody, body) ->
            LLetCont(name, pars, kind, substExpr (removeAll pars subst) contBody, substExpr subst body)
        | LAppCont(k, args) -> LAppCont(k, args |> List.map (substValue subst))
        | LThrow(tag, args) -> LThrow(tag, args |> List.map (substValue subst))
        | LRethrow tag -> LRethrow tag
        | LHalt v -> LHalt(substValue subst v)

    let rec go = function
        | LLetCont(name, pars, _, contBody, _) when name = target ->
            let replacements =
                pars
                |> List.mapi (fun i p -> p, if i = 0 then LVar resumeValueParam else LConst 3L)
                |> Map.ofList
            Some(substExpr replacements contBody)
        | LLetVal(_, _, body)
        | LLetPrim(_, _, _, body)
        | LLetDup(_, _, _, body)
        | LDrop(_, body)
        | LLetLoad(_, _, _, body)
        | LStore(_, _, _, body)
        | LLetAllocBox(_, _, body)
        | LLetLoadBox(_, _, body)
        | LStoreBox(_, _, body)
        | LLetMakeClosure(_, _, _, body)
        | LLetEnvGet(_, _, _, body)
        | LLetJsPropGet(_, _, _, body)
        | LJsPropSet(_, _, _, body)
        | LLetJsPropGetDyn(_, _, _, body)
        | LJsPropSetDyn(_, _, _, body)
        | LLetJsArrayGet(_, _, _, body)
        | LJsArraySet(_, _, _, body)
        | LLetJsNewArray(_, _, body)
        | LLetJsNewObject(_, _, body)
        | LLetFuncAddr(_, _, body)
        | LLetICGet(_, _, _, _, body)
        | LLetAwait(_, _, _, _, body)
        | LCall(_, _, _, body)
        | LCallIndirect(_, _, _, body)
        | LClosureCall(_, _, _, body) -> go body
        | LIf(_, t, e) -> go t |> Option.orElseWith (fun () -> go e)
        | LTry(body, catches, catchAll) ->
            go body
            |> Option.orElseWith (fun () -> catches |> List.tryPick (fun (_, _, h) -> go h))
            |> Option.orElseWith (fun () -> catchAll |> Option.bind go)
        | LLetCont(_, _, _, contBody, body) -> go body |> Option.orElseWith (fun () -> go contBody)
        | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ -> None
    go expr

let private findRejectedContinuationBody resumeValueParam rejectedContName prog =
    prog.Functions
    |> List.tryPick (fun f -> tryDeadParamContBody rejectedContName f.Body)
    |> Option.orElseWith (fun () -> tryDeadParamContBody rejectedContName prog.Main)
    |> Option.orElseWith (fun () -> prog.Functions |> List.tryPick (fun f -> substituteContParams resumeValueParam rejectedContName f.Body))
    |> Option.orElseWith (fun () -> substituteContParams resumeValueParam rejectedContName prog.Main)

let private enterRejectedContinuation resumeValueParam rejectedContName resumeBody =
    let storeExnThenJump argCount =
        let storeTmp = Ident.gen "osrStoreExn"
        let args = List.init argCount (fun _ -> LConst 3L)
        LLetPrim(storeTmp, LBuiltin "store_exn_value", [LVar resumeValueParam], LAppCont(rejectedContName, args))

    let rec go = function
        | LLetCont(name, pars, kind, contBody, body) when name = rejectedContName && not (exprUses (Set.ofList pars) contBody) ->
            Some(LLetCont(name, pars, kind, contBody, storeExnThenJump pars.Length))
        | LLetVal(v, x, body) -> go body |> Option.map (fun b -> LLetVal(v, x, b))
        | LLetPrim(v, p, args, body) -> go body |> Option.map (fun b -> LLetPrim(v, p, args, b))
        | LLetDup(a, b, v, body) -> go body |> Option.map (fun bd -> LLetDup(a, b, v, bd))
        | LDrop(v, body) -> go body |> Option.map (fun b -> LDrop(v, b))
        | LLetLoad(v, w, p, body) -> go body |> Option.map (fun b -> LLetLoad(v, w, p, b))
        | LStore(p, w, v, body) -> go body |> Option.map (fun b -> LStore(p, w, v, b))
        | LLetAllocBox(v, init, body) -> go body |> Option.map (fun b -> LLetAllocBox(v, init, b))
        | LLetLoadBox(v, bx, body) -> go body |> Option.map (fun b -> LLetLoadBox(v, bx, b))
        | LStoreBox(bx, v, body) -> go body |> Option.map (fun b -> LStoreBox(bx, v, b))
        | LLetMakeClosure(v, f, caps, body) -> go body |> Option.map (fun b -> LLetMakeClosure(v, f, caps, b))
        | LLetEnvGet(v, env, slot, body) -> go body |> Option.map (fun b -> LLetEnvGet(v, env, slot, b))
        | LLetJsPropGet(v, o, p, body) -> go body |> Option.map (fun b -> LLetJsPropGet(v, o, p, b))
        | LJsPropSet(o, p, v, body) -> go body |> Option.map (fun b -> LJsPropSet(o, p, v, b))
        | LLetJsPropGetDyn(v, o, k, body) -> go body |> Option.map (fun b -> LLetJsPropGetDyn(v, o, k, b))
        | LJsPropSetDyn(o, k, v, body) -> go body |> Option.map (fun b -> LJsPropSetDyn(o, k, v, b))
        | LLetJsArrayGet(v, a, i, body) -> go body |> Option.map (fun b -> LLetJsArrayGet(v, a, i, b))
        | LJsArraySet(a, i, v, body) -> go body |> Option.map (fun b -> LJsArraySet(a, i, v, b))
        | LLetJsNewArray(v, elems, body) -> go body |> Option.map (fun b -> LLetJsNewArray(v, elems, b))
        | LLetJsNewObject(v, props, body) -> go body |> Option.map (fun b -> LLetJsNewObject(v, props, b))
        | LLetFuncAddr(v, f, body) -> go body |> Option.map (fun b -> LLetFuncAddr(v, f, b))
        | LLetICGet(v, o, h, ic, body) -> go body |> Option.map (fun b -> LLetICGet(v, o, h, ic, b))
        | LCall(v, f, args, body) -> go body |> Option.map (fun b -> LCall(v, f, args, b))
        | LCallIndirect(v, f, args, body) -> go body |> Option.map (fun b -> LCallIndirect(v, f, args, b))
        | LClosureCall(v, f, args, body) -> go body |> Option.map (fun b -> LClosureCall(v, f, args, b))
        | LIf(c, t, e) ->
            match go t with
            | Some t' -> Some(LIf(c, t', e))
            | None -> go e |> Option.map (fun e' -> LIf(c, t, e'))
        | LTry(body, catches, catchAll) ->
            match go body with
            | Some body' -> Some(LTry(body', catches, catchAll))
            | None ->
                let mutable found = false
                let catches' =
                    catches
                    |> List.map (fun (tag, ps, h) ->
                        if found then tag, ps, h
                        else
                            match go h with
                            | Some h' -> found <- true; tag, ps, h'
                            | None -> tag, ps, h)
                if found then Some(LTry(body, catches', catchAll))
                else catchAll |> Option.bind go |> Option.map (fun h' -> LTry(body, catches, Some h'))
        | LLetCont(name, pars, kind, contBody, body) ->
            match go body with
            | Some body' -> Some(LLetCont(name, pars, kind, contBody, body'))
            | None -> go contBody |> Option.map (fun contBody' -> LLetCont(name, pars, kind, contBody', body))
        | LLetAwait(v, p, ap, k, body) -> go body |> Option.map (fun b -> LLetAwait(v, p, ap, k, b))
        | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ -> None
    go resumeBody

let makeAwaitResumeOsrProgram (input: AwaitResumeOsrInput) (prog: LProgram) : LProgram =
    let contName = input.ContName
    let outcomeTagParam = input.OutcomeTagParam
    let rejectedOutcomeTagBits = input.RejectedOutcomeTagBits
    let resumeValueParam = input.ResumeValueParam
    let throwMarkerBits = input.ThrowMarkerBits
    let rejectedContName = input.RejectedContName
    let existingTargetCaptures = tryFindClosureCaptureValues contName prog |> Option.defaultValue []
    let existingTargetCaptureIds =
        existingTargetCaptures
        |> List.choose (function LVar id -> Some id | LConst _ -> None)
        |> Set.ofList
    let mutable targetExtraCaptures : Ident list = []

    let rememberTargetExtraCaptures (pars: Ident list) (contBody: LExpr) =
        let bound = Set.ofList (contName :: pars)
        let existing = Set.union existingTargetCaptureIds (Set.ofList targetExtraCaptures)
        let extras =
            Set.difference (freeVarsL contBody) bound
            |> Set.filter (fun id -> id <> resumeValueParam && not (Set.contains id existing))
            |> Set.toList
        targetExtraCaptures <- targetExtraCaptures @ extras
        extras

    let prependExtraCaptureLoads (pars: Ident list) (extras: Ident list) (contBody: LExpr) =
        match pars with
        | envParam :: _ ->
            extras
            |> List.mapi (fun i id -> id, existingTargetCaptures.Length + i)
            |> List.foldBack (fun (id, slot) body -> LLetEnvGet(id, envParam, slot, body)) <| contBody
        | [] -> contBody

    let extendTargetClosureCaptures captures =
        if targetExtraCaptures.IsEmpty then captures
        else captures @ (targetExtraCaptures |> List.map LVar)

    let dropStaleCatchPops expr =
        let rec go catchDepth = function
            | LLetVal(v, x, body) -> LLetVal(v, x, go catchDepth body)
            | LLetPrim(v, LBuiltin name, [], body) when name.StartsWith("push_catch:") ->
                LLetPrim(v, LBuiltin name, [], go (catchDepth + 1) body)
            | LLetPrim(v, LBuiltin "pop_catch", [], LDrop(dropVar, body)) when catchDepth = 0 && v = dropVar ->
                go catchDepth body
            | LLetPrim(_, LBuiltin "pop_catch", [], body) when catchDepth = 0 ->
                go catchDepth body
            | LLetPrim(v, LBuiltin "pop_catch", [], body) ->
                LLetPrim(v, LBuiltin "pop_catch", [], go (catchDepth - 1) body)
            | LLetPrim(v, p, args, body) -> LLetPrim(v, p, args, go catchDepth body)
            | LLetDup(a, b, v, body) -> LLetDup(a, b, v, go catchDepth body)
            | LDrop(v, body) -> LDrop(v, go catchDepth body)
            | LLetLoad(v, w, p, body) -> LLetLoad(v, w, p, go catchDepth body)
            | LStore(p, w, v, body) -> LStore(p, w, v, go catchDepth body)
            | LLetAllocBox(v, init, body) -> LLetAllocBox(v, init, go catchDepth body)
            | LLetLoadBox(v, bx, body) -> LLetLoadBox(v, bx, go catchDepth body)
            | LStoreBox(bx, v, body) -> LStoreBox(bx, v, go catchDepth body)
            | LLetMakeClosure(v, f, caps, body) -> LLetMakeClosure(v, f, caps, go catchDepth body)
            | LLetEnvGet(v, env, slot, body) -> LLetEnvGet(v, env, slot, go catchDepth body)
            | LLetJsPropGet(v, o, p, body) -> LLetJsPropGet(v, o, p, go catchDepth body)
            | LJsPropSet(o, p, v, body) -> LJsPropSet(o, p, v, go catchDepth body)
            | LLetJsPropGetDyn(v, o, k, body) -> LLetJsPropGetDyn(v, o, k, go catchDepth body)
            | LJsPropSetDyn(o, k, v, body) -> LJsPropSetDyn(o, k, v, go catchDepth body)
            | LLetJsArrayGet(v, a, i, body) -> LLetJsArrayGet(v, a, i, go catchDepth body)
            | LJsArraySet(a, i, v, body) -> LJsArraySet(a, i, v, go catchDepth body)
            | LLetJsNewArray(v, elems, body) -> LLetJsNewArray(v, elems, go catchDepth body)
            | LLetJsNewObject(v, props, body) -> LLetJsNewObject(v, props, go catchDepth body)
            | LLetFuncAddr(v, f, body) -> LLetFuncAddr(v, f, go catchDepth body)
            | LLetICGet(v, o, h, ic, body) -> LLetICGet(v, o, h, ic, go catchDepth body)
            | LLetAwait(v, p, ap, k, body) -> LLetAwait(v, p, ap, k, go catchDepth body)
            | LCall(v, f, args, body) -> LCall(v, f, args, go catchDepth body)
            | LCallIndirect(v, f, args, body) -> LCallIndirect(v, f, args, go catchDepth body)
            | LClosureCall(v, f, args, body) -> LClosureCall(v, f, args, go catchDepth body)
            | LIf(c, t, e) -> LIf(c, go catchDepth t, go catchDepth e)
            | LTry(body, catches, catchAll) ->
                LTry(go catchDepth body, catches |> List.map (fun (tag, ps, h) -> tag, ps, go catchDepth h), catchAll |> Option.map (go catchDepth))
            | LLetCont(n, ps, k, cb, body) -> LLetCont(n, ps, k, go catchDepth cb, go catchDepth body)
            | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ as e -> e
        go 0 expr

    let rejectedContDeadBody =
        rejectedContName
        |> Option.bind (fun rejected -> findRejectedContinuationBody resumeValueParam rejected prog)

    let rec replaceAwait = function
        | LLetAwait(var, _, _, _, resumeBody) ->
            let fulfilledReplacement = LLetVal(var, LVar resumeValueParam, resumeBody)
            let replacement =
                match rejectedContName with
                | Some rejected ->
                    let storeExnThen body =
                        let storeTmp = Ident.gen "osrStoreExn"
                        LLetPrim(storeTmp, LBuiltin "store_exn_value", [LVar resumeValueParam], rewriteAsyncResolve body)
                    let rejectedReplacement =
                        match rejectedContDeadBody with
                        | Some body -> storeExnThen body
                        | None ->
                            enterRejectedContinuation resumeValueParam rejected resumeBody
                            |> Option.defaultValue (LThrow(0, [LVar resumeValueParam]))
                    let isRejected = Ident.gen "osrIsRejectedOutcome"
                    LLetPrim(
                        isRejected,
                        LOp(Js.IR.Types.ICmp(Js.IR.Types.W64, Js.IR.Types.Eq)),
                        [LVar outcomeTagParam; LConst rejectedOutcomeTagBits],
                        LIf(LVar isRejected, rejectedReplacement, fulfilledReplacement))
                | None -> fulfilledReplacement
            dropStaleCatchPops (rewriteAsyncResolve replacement), true
        | LLetVal(v, x, body) -> let b, ok = replaceAwait body in LLetVal(v, x, b), ok
        | LLetPrim(v, p, args, body) -> let b, ok = replaceAwait body in LLetPrim(v, p, args, b), ok
        | LLetDup(a, b, v, body) -> let bd, ok = replaceAwait body in LLetDup(a, b, v, bd), ok
        | LDrop(v, body) -> let b, ok = replaceAwait body in LDrop(v, b), ok
        | LLetLoad(v, w, p, body) -> let b, ok = replaceAwait body in LLetLoad(v, w, p, b), ok
        | LStore(p, w, v, body) -> let b, ok = replaceAwait body in LStore(p, w, v, b), ok
        | LLetAllocBox(v, init, body) -> let b, ok = replaceAwait body in LLetAllocBox(v, init, b), ok
        | LLetLoadBox(v, bx, body) -> let b, ok = replaceAwait body in LLetLoadBox(v, bx, b), ok
        | LStoreBox(bx, v, body) -> let b, ok = replaceAwait body in LStoreBox(bx, v, b), ok
        | LLetMakeClosure(v, f, caps, body) -> let b, ok = replaceAwait body in LLetMakeClosure(v, f, caps, b), ok
        | LLetEnvGet(v, env, slot, body) -> let b, ok = replaceAwait body in LLetEnvGet(v, env, slot, b), ok
        | LLetJsPropGet(v, o, p, body) -> let b, ok = replaceAwait body in LLetJsPropGet(v, o, p, b), ok
        | LJsPropSet(o, p, v, body) -> let b, ok = replaceAwait body in LJsPropSet(o, p, v, b), ok
        | LLetJsPropGetDyn(v, o, k, body) -> let b, ok = replaceAwait body in LLetJsPropGetDyn(v, o, k, b), ok
        | LJsPropSetDyn(o, k, v, body) -> let b, ok = replaceAwait body in LJsPropSetDyn(o, k, v, b), ok
        | LLetJsArrayGet(v, a, i, body) -> let b, ok = replaceAwait body in LLetJsArrayGet(v, a, i, b), ok
        | LJsArraySet(a, i, v, body) -> let b, ok = replaceAwait body in LJsArraySet(a, i, v, b), ok
        | LLetJsNewArray(v, elems, body) -> let b, ok = replaceAwait body in LLetJsNewArray(v, elems, b), ok
        | LLetJsNewObject(v, props, body) -> let b, ok = replaceAwait body in LLetJsNewObject(v, props, b), ok
        | LLetFuncAddr(v, f, body) -> let b, ok = replaceAwait body in LLetFuncAddr(v, f, b), ok
        | LLetICGet(v, o, h, ic, body) -> let b, ok = replaceAwait body in LLetICGet(v, o, h, ic, b), ok
        | LCall(v, f, args, body) -> let b, ok = replaceAwait body in LCall(v, f, args, b), ok
        | LCallIndirect(v, f, args, body) -> let b, ok = replaceAwait body in LCallIndirect(v, f, args, b), ok
        | LClosureCall(v, f, args, body) -> let b, ok = replaceAwait body in LClosureCall(v, f, args, b), ok
        | LIf(c, t, e) ->
            let t', okT = replaceAwait t
            if okT then LIf(c, t', e), true else let e', okE = replaceAwait e in LIf(c, t, e'), okE
        | LTry(body, catches, catchAll) ->
            let body', ok = replaceAwait body
            if ok then LTry(body', catches, catchAll), true
            else
                let mutable found = false
                let catches' = catches |> List.map (fun (tag, ps, h) -> if found then (tag, ps, h) else let h', ok = replaceAwait h in found <- ok; (tag, ps, h'))
                if found then LTry(body, catches', catchAll), true
                else
                    match catchAll with
                    | Some h -> let h', ok = replaceAwait h in LTry(body, catches, Some h'), ok
                    | None -> LTry(body, catches, None), false
        | LLetCont(n, ps, k, cb, body) ->
            let cb', okCb = replaceAwait cb
            if okCb then LLetCont(n, ps, k, cb', body), true else let b', ok = replaceAwait body in LLetCont(n, ps, k, cb, b'), ok
        | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ as e -> e, false

    and rewriteAsyncResolve = function
        | LLetVal(v, x, body) -> LLetVal(v, x, rewriteAsyncResolve body)
        | LLetPrim(_, LBuiltin "promise_resolve", [_asyncPromise; value], LHalt _) -> LHalt value
        | LLetPrim(tmp, LBuiltin "promise_resolve", [_asyncPromise; value], LDrop(dropVar, LHalt _)) when tmp = dropVar -> LHalt value
        | LLetPrim(v, p, args, body) -> LLetPrim(v, p, args, rewriteAsyncResolve body)
        | LLetDup(a, b, v, body) -> LLetDup(a, b, v, rewriteAsyncResolve body)
        | LDrop(v, body) -> LDrop(v, rewriteAsyncResolve body)
        | LLetLoad(v, w, p, body) -> LLetLoad(v, w, p, rewriteAsyncResolve body)
        | LStore(p, w, v, body) -> LStore(p, w, v, rewriteAsyncResolve body)
        | LLetAllocBox(v, init, body) -> LLetAllocBox(v, init, rewriteAsyncResolve body)
        | LLetLoadBox(v, bx, body) -> LLetLoadBox(v, bx, rewriteAsyncResolve body)
        | LStoreBox(bx, v, body) -> LStoreBox(bx, v, rewriteAsyncResolve body)
        | LLetMakeClosure(v, f, caps, body) -> LLetMakeClosure(v, f, caps, rewriteAsyncResolve body)
        | LLetEnvGet(v, env, slot, body) -> LLetEnvGet(v, env, slot, rewriteAsyncResolve body)
        | LLetJsPropGet(v, o, p, body) -> LLetJsPropGet(v, o, p, rewriteAsyncResolve body)
        | LJsPropSet(o, p, v, body) -> LJsPropSet(o, p, v, rewriteAsyncResolve body)
        | LLetJsPropGetDyn(v, o, k, body) -> LLetJsPropGetDyn(v, o, k, rewriteAsyncResolve body)
        | LJsPropSetDyn(o, k, v, body) -> LJsPropSetDyn(o, k, v, rewriteAsyncResolve body)
        | LLetJsArrayGet(v, a, i, body) -> LLetJsArrayGet(v, a, i, rewriteAsyncResolve body)
        | LJsArraySet(a, i, v, body) -> LJsArraySet(a, i, v, rewriteAsyncResolve body)
        | LLetJsNewArray(v, elems, body) -> LLetJsNewArray(v, elems, rewriteAsyncResolve body)
        | LLetJsNewObject(v, props, body) -> LLetJsNewObject(v, props, rewriteAsyncResolve body)
        | LLetFuncAddr(v, f, body) -> LLetFuncAddr(v, f, rewriteAsyncResolve body)
        | LLetICGet(v, o, h, ic, body) -> LLetICGet(v, o, h, ic, rewriteAsyncResolve body)
        | LLetAwait(v, p, ap, k, body) -> LLetAwait(v, p, ap, k, rewriteAsyncResolve body)
        | LCall(v, f, args, body) -> LCall(v, f, args, rewriteAsyncResolve body)
        | LCallIndirect(v, f, args, body) -> LCallIndirect(v, f, args, rewriteAsyncResolve body)
        | LClosureCall(v, f, args, body) -> LClosureCall(v, f, args, rewriteAsyncResolve body)
        | LIf(c, t, e) -> LIf(c, rewriteAsyncResolve t, rewriteAsyncResolve e)
        | LTry(body, catches, catchAll) -> LTry(rewriteAsyncResolve body, catches |> List.map (fun (t, ps, h) -> t, ps, rewriteAsyncResolve h), catchAll |> Option.map rewriteAsyncResolve)
        | LLetCont(n, ps, k, cb, body) -> LLetCont(n, ps, k, rewriteAsyncResolve cb, rewriteAsyncResolve body)
        | LThrow(_, value :: _) ->
            let arr = Ident.gen "osrThrow"
            LLetJsNewArray(arr, [LConst throwMarkerBits; value], LHalt(LVar arr))
        | LThrow _ ->
            let arr = Ident.gen "osrThrow"
            LLetJsNewArray(arr, [LConst throwMarkerBits; LConst 3L], LHalt(LVar arr))
        | LAppCont _ | LRethrow _ | LHalt _ as e -> e

    let rec mapExpr = function
        | LLetCont(n, pars, AwaitResume, contBody, body) when n = contName ->
            let contBody', _ = replaceAwait contBody
            let pars' = pars @ [outcomeTagParam; resumeValueParam]
            let contBody' =
                match rejectedContDeadBody with
                | Some _ ->
                    let extras = rememberTargetExtraCaptures pars' contBody'
                    prependExtraCaptureLoads pars' extras contBody'
                | None -> contBody'
            LLetCont(n, pars', AwaitResume, contBody', mapExpr body)
        | LLetVal(v, x, body) -> LLetVal(v, x, mapExpr body)
        | LLetPrim(v, p, args, body) -> LLetPrim(v, p, args, mapExpr body)
        | LLetDup(a, b, v, body) -> LLetDup(a, b, v, mapExpr body)
        | LDrop(v, body) -> LDrop(v, mapExpr body)
        | LLetLoad(v, w, p, body) -> LLetLoad(v, w, p, mapExpr body)
        | LStore(p, w, v, body) -> LStore(p, w, v, mapExpr body)
        | LLetAllocBox(v, init, body) -> LLetAllocBox(v, init, mapExpr body)
        | LLetLoadBox(v, bx, body) -> LLetLoadBox(v, bx, mapExpr body)
        | LStoreBox(bx, v, body) -> LStoreBox(bx, v, mapExpr body)
        | LLetMakeClosure(v, f, caps, body) ->
            let caps = if f = contName then extendTargetClosureCaptures caps else caps
            LLetMakeClosure(v, f, caps, mapExpr body)
        | LLetEnvGet(v, env, slot, body) -> LLetEnvGet(v, env, slot, mapExpr body)
        | LLetJsPropGet(v, o, p, body) -> LLetJsPropGet(v, o, p, mapExpr body)
        | LJsPropSet(o, p, v, body) -> LJsPropSet(o, p, v, mapExpr body)
        | LLetJsPropGetDyn(v, o, k, body) -> LLetJsPropGetDyn(v, o, k, mapExpr body)
        | LJsPropSetDyn(o, k, v, body) -> LJsPropSetDyn(o, k, v, mapExpr body)
        | LLetJsArrayGet(v, a, i, body) -> LLetJsArrayGet(v, a, i, mapExpr body)
        | LJsArraySet(a, i, v, body) -> LJsArraySet(a, i, v, mapExpr body)
        | LLetJsNewArray(v, elems, body) -> LLetJsNewArray(v, elems, mapExpr body)
        | LLetJsNewObject(v, props, body) -> LLetJsNewObject(v, props, mapExpr body)
        | LLetFuncAddr(v, f, body) -> LLetFuncAddr(v, f, mapExpr body)
        | LLetICGet(v, o, h, ic, body) -> LLetICGet(v, o, h, ic, mapExpr body)
        | LLetAwait(v, p, ap, k, body) -> LLetAwait(v, p, ap, k, mapExpr body)
        | LCall(v, f, args, body) -> LCall(v, f, args, mapExpr body)
        | LCallIndirect(v, f, args, body) -> LCallIndirect(v, f, args, mapExpr body)
        | LClosureCall(v, f, args, body) -> LClosureCall(v, f, args, mapExpr body)
        | LIf(c, t, e) -> LIf(c, mapExpr t, mapExpr e)
        | LTry(body, catches, catchAll) -> LTry(mapExpr body, catches |> List.map (fun (t, ps, h) -> t, ps, mapExpr h), catchAll |> Option.map mapExpr)
        | LLetCont(n, ps, k, cb, body) -> LLetCont(n, ps, k, rewriteAsyncResolve (mapExpr cb), mapExpr body)
        | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ as e -> e
    { prog with Functions = prog.Functions |> List.map (fun f -> { f with Body = mapExpr f.Body }); Main = mapExpr prog.Main }

let collectAwaitResumeInfos (prog: LProgram) : AwaitResumeInfo list =
    let infos = ResizeArray<AwaitResumeInfo>()
    let liveParams = lazy (collectContLiveParamSets prog)
    let envParams = collectLinearityEnvParams prog

    let rec tryFindAwait = function
        | LLetAwait(var, promise, asyncPromise, resumeCont, resumeBody) ->
            Some(var, promise, asyncPromise, resumeCont, resumeBody)
        | LLetVal(_, _, body)
        | LLetPrim(_, _, _, body)
        | LLetDup(_, _, _, body)
        | LDrop(_, body)
        | LLetLoad(_, _, _, body)
        | LStore(_, _, _, body)
        | LLetAllocBox(_, _, body)
        | LLetLoadBox(_, _, body)
        | LStoreBox(_, _, body)
        | LLetMakeClosure(_, _, _, body)
        | LLetEnvGet(_, _, _, body)
        | LLetJsPropGet(_, _, _, body)
        | LJsPropSet(_, _, _, body)
        | LLetJsPropGetDyn(_, _, _, body)
        | LJsPropSetDyn(_, _, _, body)
        | LLetJsArrayGet(_, _, _, body)
        | LJsArraySet(_, _, _, body)
        | LLetJsNewArray(_, _, body)
        | LLetJsNewObject(_, _, body)
        | LLetFuncAddr(_, _, body)
        | LLetICGet(_, _, _, _, body)
        | LCall(_, _, _, body)
        | LCallIndirect(_, _, _, body)
        | LClosureCall(_, _, _, body) -> tryFindAwait body
        | LIf(_, thn, els) ->
            match tryFindAwait thn with Some x -> Some x | None -> tryFindAwait els
        | LTry(body, catches, catchAll) ->
            match tryFindAwait body with
            | Some x -> Some x
            | None ->
                catches
                |> List.tryPick (fun (_, _, h) -> tryFindAwait h)
                |> Option.orElseWith (fun () -> catchAll |> Option.bind tryFindAwait)
        | LLetCont(_, _, _, contBody, body) ->
            match tryFindAwait contBody with Some x -> Some x | None -> tryFindAwait body
        | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ -> None

    let rec walk enclosing e =
        match e with
        | LLetCont(name, pars, AwaitResume, contBody, body) ->
            let awaitInfo = tryFindAwait contBody
            let contFree = Set.difference (freeVarsL contBody) (Set.ofList (name :: pars)) |> Set.toList
            let resumeFree =
                match awaitInfo with
                | Some(_, _, _, _, resumeBody) -> Set.difference (freeVarsL resumeBody) (Set.ofList pars) |> Set.toList
                | None -> []
            let envBindings = leadingEnvBindings contBody
            let envUses = meaningfulValueUses liveParams.Value contBody
            let captureValues = defaultArg (tryFindClosureCaptureValuesInExpr name body) []
            let resumeUses =
                match awaitInfo with
                | Some(_, _, _, _, resumeBody) -> meaningfulValueUses liveParams.Value resumeBody
                | None -> Set.empty
            let captureOrigin slot value =
                match value with
                | LConst bits -> FrameConst bits
                | LVar id ->
                    let isRequiredRuntimeCapture =
                        match awaitInfo with
                        | Some(_, promise, asyncPromise, resumeCont, _) ->
                            id = asyncPromise || id = resumeCont || (match promise with LVar p -> id = p | _ -> false)
                        | None -> false
                    let origin = FrameState.getOrUnknown id
                    let label = Ident.toLabel id
                    let root =
                        let dollar = label.IndexOf('$')
                        let baseLabel = if dollar >= 0 then label.Substring(0, dollar) else label
                        let parts = baseLabel.Split('_')
                        if parts.Length >= 3 && parts.[0] = "r" then String.concat "_" parts.[0..1]
                        elif parts.Length >= 3 then String.concat "_" parts.[0..parts.Length-3]
                        else baseLabel
                    let origin =
                        if Set.contains id envParams then FrameEnv
                        elif isRequiredRuntimeCapture then
                            match awaitInfo with
                            | Some(_, _, asyncPromise, _, _) when id = asyncPromise -> FrameAsyncPromise
                            | _ -> origin
                        else origin
                    match origin with
                    | FrameUnknown _ when not isRequiredRuntimeCapture ->
                        match envBindings |> List.tryFind (fun (_, s) -> s = slot) with
                        | Some (envVar, _) when not (Set.contains envVar envUses) -> FrameConst Js.IR.Types.Tag.Undefined
                        | _ when not (Set.contains id resumeUses) -> FrameConst Js.IR.Types.Tag.Undefined
                        | _ -> origin
                    | _ -> origin
            let closureCaptureOrigins = captureValues |> List.mapi captureOrigin
            infos.Add({
                EnclosingFunction = enclosing
                ContName = name
                ContParams = pars
                AwaitResultVar = awaitInfo |> Option.map (fun (v, _, _, _, _) -> v)
                AwaitResultUsed = awaitInfo |> Option.exists (fun (v, _, _, _, resumeBody) -> Set.contains v (freeVarsL resumeBody))
                AwaitPromiseVar = awaitInfo |> Option.bind (fun (_, p, _, _, _) -> match p with LVar id -> Some id | _ -> None)
                AwaitPendingOrigin = awaitInfo |> Option.map (fun (_, p, _, _, _) -> originOfLValue p)
                AwaitResumeOrigin = awaitInfo |> Option.map (fun (v, _, _, _, _) -> FrameState.getOrUnknown v)
                AwaitControlStack = awaitInfo |> Option.bind (fun (v, _, _, _, _) -> FrameState.tryGetAwaitControlStack v) |> Option.defaultValue []
                RejectedContName = awaitInfo |> Option.bind (fun (v, _, _, _, _) -> FrameState.tryGetAwaitRejectedContinuation v)
                AsyncPromise = awaitInfo |> Option.map (fun (_, _, p, _, _) -> p)
                ResumeCont = awaitInfo |> Option.map (fun (_, _, _, k, _) -> k)
                FreeVars = contFree
                ResumeBodyFreeVars = resumeFree
                EnvBindings = envBindings
                ClosureCaptureValues = captureValues
                ClosureCaptures = captureValues |> List.choose (function LVar id -> Some id | _ -> None)
                ClosureCaptureOrigins = closureCaptureOrigins
                ClosureCaptureDescriptors = closureCaptureOrigins |> List.mapi (fun i origin -> { FrameState.Index = i; FrameState.Origin = origin })
                HasEnvParam = pars |> List.exists (fun p -> Set.contains p envParams)
            })
            walk enclosing contBody
            walk enclosing body
        | LLetCont(_, _, _, contBody, body) -> walk enclosing contBody; walk enclosing body
        | LLetVal(_, _, body)
        | LLetPrim(_, _, _, body)
        | LLetDup(_, _, _, body)
        | LDrop(_, body)
        | LLetLoad(_, _, _, body)
        | LStore(_, _, _, body)
        | LLetAllocBox(_, _, body)
        | LLetLoadBox(_, _, body)
        | LStoreBox(_, _, body)
        | LLetMakeClosure(_, _, _, body)
        | LLetEnvGet(_, _, _, body)
        | LLetJsPropGet(_, _, _, body)
        | LJsPropSet(_, _, _, body)
        | LLetJsPropGetDyn(_, _, _, body)
        | LJsPropSetDyn(_, _, _, body)
        | LLetJsArrayGet(_, _, _, body)
        | LJsArraySet(_, _, _, body)
        | LLetJsNewArray(_, _, body)
        | LLetJsNewObject(_, _, body)
        | LLetFuncAddr(_, _, body)
        | LLetICGet(_, _, _, _, body)
        | LLetAwait(_, _, _, _, body)
        | LCall(_, _, _, body)
        | LCallIndirect(_, _, _, body)
        | LClosureCall(_, _, _, body) -> walk enclosing body
        | LIf(_, thn, els) -> walk enclosing thn; walk enclosing els
        | LTry(body, catches, catchAll) ->
            walk enclosing body
            for (_, _, h) in catches do walk enclosing h
            catchAll |> Option.iter (walk enclosing)
        | LAppCont _ | LThrow _ | LRethrow _ | LHalt _ -> ()

    for f in prog.Functions do walk (Some f.Name) f.Body
    walk None prog.Main
    infos |> Seq.toList

// ============================================================================
// Use counting
// ============================================================================

/// Count uses of each variable in an expression using a single mutable dictionary.
/// Iterative walk to avoid stack overflows on long cons-shaped CPS terms.
let countUses (e: CpsExpr) : System.Collections.Generic.Dictionary<Ident, int> =
    let counts = System.Collections.Generic.Dictionary<Ident, int>()
    let inline addUse (var: Ident) =
        match counts.TryGetValue(var) with
        | true, n -> counts.[var] <- n + 1
        | _ -> counts.[var] <- 1
    let countValue = function CpsVar x -> addUse x | CpsConst _ -> ()
    let countValues vs = List.iter countValue vs
    let work = System.Collections.Generic.Stack<CpsExpr>()
    work.Push(e)
    while work.Count > 0 do
        match work.Pop() with
        | CpsLetVal(_, v, body) ->
            countValue v
            work.Push(body)
        | CpsLetPrim(_, _, args, body) ->
            countValues args
            work.Push(body)
        | CpsLetLoad(_, _, ptr, body) ->
            countValue ptr
            work.Push(body)
        | CpsStore(_, ptr, value, body) ->
            countValue ptr
            countValue value
            work.Push(body)
        | CpsLetAllocBox(_, initial, body) ->
            countValue initial
            work.Push(body)
        | CpsLetLoadBox(_, box, body) ->
            countValue box
            work.Push(body)
        | CpsStoreBox(box, value, body) ->
            countValue box
            countValue value
            work.Push(body)
        | CpsLetMakeClosure(_, _, captures, body) ->
            countValues captures
            work.Push(body)
        | CpsLetEnvGet(_, _, body) ->
            work.Push(body)
        | CpsLetJsPropGet(_, obj, _, body) ->
            countValue obj
            work.Push(body)
        | CpsJsPropSet(obj, _, value, body) ->
            countValue obj
            countValue value
            work.Push(body)
        | CpsLetJsPropGetDyn(_, obj, key, body) ->
            countValue obj
            countValue key
            work.Push(body)
        | CpsJsPropSetDyn(obj, key, value, body) ->
            countValue obj
            countValue key
            countValue value
            work.Push(body)
        | CpsLetJsArrayGet(_, arr, idx, body) ->
            countValue arr
            countValue idx
            work.Push(body)
        | CpsJsArraySet(arr, idx, value, body) ->
            countValue arr
            countValue idx
            countValue value
            work.Push(body)
        | CpsLetJsNewArray(_, elems, body) ->
            countValues elems
            work.Push(body)
        | CpsLetJsNewObject(_, props, body) ->
            List.iter (snd >> countValue) props
            work.Push(body)
        | CpsLetFuncAddr(_, _, body) ->
            work.Push(body)
        | CpsLetICGet(_, obj, _, _, body) ->
            countValue obj
            work.Push(body)
        | CpsAppFun(_, args, _) ->
            countValues args
        | CpsAppFunIndirect(addr, args, _) ->
            countValue addr
            countValues args
        | CpsAppClosure(closure, args, _) ->
            countValue closure
            countValues args
        | CpsLetCont(_, _, _, contBody, body) ->
            work.Push(body)
            work.Push(contBody)
        | CpsIf(cond, thn, els) ->
            countValue cond
            work.Push(els)
            work.Push(thn)
        | CpsLetRec(funs, body) ->
            work.Push(body)
            for f in funs do work.Push(f.Body)
        | CpsTry(body, catches, catchAll) ->
            work.Push(body)
            for (_, _, h) in catches do work.Push(h)
            match catchAll with
            | Some h -> work.Push(h)
            | None -> ()
        | CpsAppCont(_, args) ->
            countValues args
        | CpsThrow(_, payload) ->
            countValues payload
        | CpsRethrow _ -> ()
        | CpsHalt v ->
            countValue v

    counts

// ============================================================================
// Linearization transformation
// ============================================================================

type FreshGen() =
    let mutable counter = 0
    member _.Fresh(prefix: string) : Ident =
        counter <- counter + 1
        Ident.gen (prefix + "_" + string counter)

/// Context for linearization
type LinearCtx = {
    Fresh: FreshGen
    /// Mutable map from original var to list of available copies
    /// Consuming a copy shortens the list; empty means consumed
    Copies: System.Collections.Generic.Dictionary<Ident, Ident list>
    /// Functions hoisted out of CpsLetRec during linearization.
    HoistedFuns: ResizeArray<LFunDef>
}

type private LinearizeWorkItem = {
    Ctx: LinearCtx
    Expr: CpsExpr
    Stack: (LExpr -> LExpr) list
    Cont: LExpr -> unit
}

/// Get a copy of a variable (consumes one copy, mutates ctx.Copies)
let getCopy (ctx: LinearCtx) (var: Ident) : Ident =
    match ctx.Copies.TryGetValue(var) with
    | true, (copy :: rest) ->
        ctx.Copies.[var] <- rest
        copy
    | true, [] ->
        failwithf "Variable %s already consumed (no copies left)" (Ident.toLabel var)
    | false, _ ->
        // Not tracked, use as-is (external variable)
        var

/// Convert CpsValue to LValue, consuming a copy if needed (mutates ctx.Copies)
let linearizeValue (ctx: LinearCtx) (v: CpsValue) : LValue =
    match v with
    | CpsConst n -> LConst n
    | CpsVar x -> LVar (getCopy ctx x)

/// Convert list of values (mutates ctx.Copies)
let linearizeValues (ctx: LinearCtx) (vs: CpsValue list) : LValue list =
    vs |> List.map (linearizeValue ctx)

/// Convert CpsPrim to LPrim
let linearizePrim (p: CpsPrim) : LPrim =
    match p with
    | CpsOp op -> LOp op
    | CpsJsOp op -> LJsOp op
    | CpsBuiltin name -> LBuiltin name
    | CpsIntrinsic intr -> LIntrinsic intr

/// Linearize an expression (iterative for sequential cases, stack-safe)
/// For each binding, we look up pre-computed use counts and insert LetDup as needed
let rec linearize (ctx: LinearCtx) (e: CpsExpr) : LExpr =
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let counts = countUses e
    let tCount = sw.ElapsedMilliseconds
    sw.Restart()
    let result = linearizeWithCounts ctx counts e
    let tLinear = sw.ElapsedMilliseconds
    if tCount > 100L || tLinear > 100L then
        eprintfn "[linearity-detail] countUses=%dms linearizeWithCounts=%dms entries=%d" tCount tLinear counts.Count
    result

and linearizeWithCounts (ctx: LinearCtx) (useCounts: System.Collections.Generic.Dictionary<Ident, int>) (e: CpsExpr) : LExpr =
    let inline getUseCount (var: Ident) =
        match useCounts.TryGetValue(var) with
        | true, n -> n
        | _ -> 0

    let applyStack (result: LExpr) (stack: (LExpr -> LExpr) list) : LExpr =
        let mutable res = result
        let mutable remaining = stack
        while not (List.isEmpty remaining) do
            match remaining with
            | [] -> ()
            | frame :: rest ->
                res <- frame res
                remaining <- rest
        res

    let work = System.Collections.Generic.Stack<LinearizeWorkItem>()
    let mutable result : LExpr option = None

    let push ctx expr stack cont =
        work.Push({ Ctx = ctx; Expr = expr; Stack = stack; Cont = cont })

    let rec addEnvGets (envParam: Ident) (slot: int) (fvs: Ident list) (innerBody: LExpr) : LExpr =
        match fvs with
        | [] -> innerBody
        | fv :: rest -> LLetEnvGet(fv, envParam, slot, addEnvGets envParam (slot + 1) rest innerBody)

    let rec scheduleCatchHandlers (curCtx: LinearCtx) (catches: (int * Ident list * CpsExpr) list)
                                 (acc: (int * Ident list * LExpr) list)
                                 (finish: (int * Ident list * LExpr) list -> unit) =
        match catches with
        | [] -> finish (List.rev acc)
        | (tag, pars, h) :: rest ->
            push curCtx h [] (fun lh ->
                scheduleCatchHandlers curCtx rest ((tag, pars, lh) :: acc) finish)

    push ctx e [] (fun l -> result <- Some l)

    while work.Count > 0 do
        let item = work.Pop()
        let mutable curCtx = item.Ctx
        let mutable curExpr = item.Expr
        let mutable curStack = item.Stack
        let mutable continuePeeling = true

        while continuePeeling do
            match curExpr with
            | CpsLetVal(var, value, body) ->
                let lv = linearizeValue curCtx value
                bindIfMissing var (originOfLValue lv)
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetVal(var, lv, wrapper result)) :: curStack
                curExpr <- body
            | CpsLetPrim(var, prim, args, body) ->
                let largs = linearizeValues curCtx args
                bindJsResultIfMissing var ResultEval
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetPrim(var, linearizePrim prim, largs, wrapper result)) :: curStack
                curExpr <- body
            | CpsLetLoad(var, width, ptr, body) ->
                let lptr = linearizeValue curCtx ptr
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetLoad(var, width, lptr, wrapper result)) :: curStack
                curExpr <- body
            | CpsStore(width, ptr, value, body) ->
                let lptr = linearizeValue curCtx ptr
                let lvalue = linearizeValue curCtx value
                curStack <- (fun result -> LStore(width, lptr, lvalue, result)) :: curStack
                curExpr <- body
            | CpsLetAllocBox(var, initial, body) ->
                let linitial = linearizeValue curCtx initial
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetAllocBox(var, linitial, wrapper result)) :: curStack
                curExpr <- body
            | CpsLetLoadBox(var, box, body) ->
                let lbox = linearizeValue curCtx box
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetLoadBox(var, lbox, wrapper result)) :: curStack
                curExpr <- body
            | CpsStoreBox(box, value, body) ->
                let lbox = linearizeValue curCtx box
                let lvalue = linearizeValue curCtx value
                curStack <- (fun result -> LStoreBox(lbox, lvalue, result)) :: curStack
                curExpr <- body
            | CpsLetMakeClosure(var, funcName, captures, body) ->
                let lcaptures = linearizeValues curCtx captures
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetMakeClosure(var, funcName, lcaptures, wrapper result)) :: curStack
                curExpr <- body
            | CpsLetEnvGet(var, slot, body) ->
                bindIfMissing var (FrameEnvSlot slot)
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetEnvGet(var, Ident.gen "env", slot, wrapper result)) :: curStack
                curExpr <- body
            | CpsLetJsPropGet(var, obj, prop, body) ->
                let lobj = linearizeValue curCtx obj
                match originOfLValue lobj with
                | FrameGlobalThis
                | FrameEnvSlot 1 -> bindIfMissing var (FrameLocal prop)
                | baseOrigin -> bindIfMissing var (FrameProperty(baseOrigin, prop))
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetJsPropGet(var, lobj, prop, wrapper result)) :: curStack
                curExpr <- body
            | CpsJsPropSet(obj, prop, value, body) ->
                let lobj = linearizeValue curCtx obj
                let lvalue = linearizeValue curCtx value
                curStack <- (fun result -> LJsPropSet(lobj, prop, lvalue, result)) :: curStack
                curExpr <- body
            | CpsLetJsPropGetDyn(var, obj, key, body) ->
                let lobj = linearizeValue curCtx obj
                let lkey = linearizeValue curCtx key
                bindJsResultIfMissing var ResultPropGetDyn
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetJsPropGetDyn(var, lobj, lkey, wrapper result)) :: curStack
                curExpr <- body
            | CpsJsPropSetDyn(obj, key, value, body) ->
                let lobj = linearizeValue curCtx obj
                let lkey = linearizeValue curCtx key
                let lvalue = linearizeValue curCtx value
                curStack <- (fun result -> LJsPropSetDyn(lobj, lkey, lvalue, result)) :: curStack
                curExpr <- body
            | CpsLetJsArrayGet(var, arr, idx, body) ->
                let larr = linearizeValue curCtx arr
                let lidx = linearizeValue curCtx idx
                bindJsResultIfMissing var ResultArrayGet
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetJsArrayGet(var, larr, lidx, wrapper result)) :: curStack
                curExpr <- body
            | CpsJsArraySet(arr, idx, value, body) ->
                let larr = linearizeValue curCtx arr
                let lidx = linearizeValue curCtx idx
                let lvalue = linearizeValue curCtx value
                curStack <- (fun result -> LJsArraySet(larr, lidx, lvalue, result)) :: curStack
                curExpr <- body
            | CpsLetJsNewArray(var, elems, body) ->
                let lelems = linearizeValues curCtx elems
                bindJsResultIfMissing var ResultNewArray
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetJsNewArray(var, lelems, wrapper result)) :: curStack
                curExpr <- body
            | CpsLetJsNewObject(var, props, body) ->
                let lprops = props |> List.map (fun (name, v) -> (name, linearizeValue curCtx v))
                bindJsResultIfMissing var ResultNewObject
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetJsNewObject(var, lprops, wrapper result)) :: curStack
                curExpr <- body
            | CpsLetFuncAddr(var, funcName, body) ->
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetFuncAddr(var, funcName, wrapper result)) :: curStack
                curExpr <- body
            | CpsLetICGet(var, obj, propHash, icDataAddr, body) ->
                let lobj = linearizeValue curCtx obj
                let uses = getUseCount var
                let copies, wrapper = createCopies curCtx.Fresh var uses
                curCtx.Copies.[var] <- copies
                curStack <- (fun result -> LLetICGet(var, lobj, propHash, icDataAddr, wrapper result)) :: curStack
                curExpr <- body
            | _ ->
                continuePeeling <- false

        match curExpr with
        | CpsAppFun(func, args, cont) ->
            let largs = linearizeValues curCtx args
            let tmp = curCtx.Fresh.Fresh "call"
            item.Cont (applyStack (LCall(tmp, func, largs, LAppCont(cont, [LVar tmp]))) curStack)
        | CpsAppFunIndirect(addr, args, cont) ->
            let laddr = linearizeValue curCtx addr
            let largs = linearizeValues curCtx args
            let tmp = curCtx.Fresh.Fresh "calli"
            item.Cont (applyStack (LCallIndirect(tmp, laddr, largs, LAppCont(cont, [LVar tmp]))) curStack)
        | CpsAppClosure(closure, args, cont) ->
            let lclosure = linearizeValue curCtx closure
            let largs = linearizeValues curCtx args
            let tmp = curCtx.Fresh.Fresh "clo"
            item.Cont (applyStack (LClosureCall(tmp, lclosure, largs, LAppCont(cont, [LVar tmp]))) curStack)
        | CpsIf(cond, thn, els) ->
            let lcond = linearizeValue curCtx cond
            push curCtx thn [] (fun lthn ->
                push curCtx els [] (fun lels ->
                    item.Cont (applyStack (LIf(lcond, lthn, lels)) curStack)))
        | CpsTry(body, catches, catchAll) ->
            push curCtx body [] (fun lbody ->
                scheduleCatchHandlers curCtx catches [] (fun lcatches ->
                    match catchAll with
                    | Some h ->
                        push curCtx h [] (fun lcatchAll ->
                            item.Cont (applyStack (LTry(lbody, lcatches, Some lcatchAll)) curStack))
                    | None ->
                        item.Cont (applyStack (LTry(lbody, lcatches, None)) curStack)))
        | CpsAppCont(cont, args) ->
            let largs = linearizeValues curCtx args
            item.Cont (applyStack (LAppCont(cont, largs)) curStack)
        | CpsThrow(tag, payload) ->
            let lpayload = linearizeValues curCtx payload
            item.Cont (applyStack (LThrow(tag, lpayload)) curStack)
        | CpsRethrow depth ->
            item.Cont (applyStack (LRethrow depth) curStack)
        | CpsHalt v ->
            let lv = linearizeValue curCtx v
            item.Cont (applyStack (LHalt lv) curStack)
        | CpsLetCont(name, pars, kind, contBody, body) ->
            let contCtx = { curCtx with Copies = System.Collections.Generic.Dictionary<Ident, Ident list>() }
            push contCtx contBody [] (fun lcontBody ->
                let lkind =
                    match kind with
                    | CpsConvert.OneShot -> OneShot
                    | CpsConvert.AwaitResume -> AwaitResume
                    | CpsConvert.Escaping -> Escaping

                match lkind with
                | OneShot ->
                    push curCtx body ((fun result -> LLetCont(name, pars, OneShot, lcontBody, result)) :: curStack) item.Cont
                | AwaitResume
                | Escaping ->
                    match lkind, pars, body with
                    | AwaitResume, [resumeParam], CpsLetPrim(v, CpsBuiltin "await", [promise; CpsVar asyncPromise], CpsAppCont(kname, [CpsVar arg]))
                        when kname = name && v = arg ->
                        let promiseValue = linearizeValue curCtx promise
                        let awaitBody = LLetAwait(resumeParam, promiseValue, asyncPromise, name, lcontBody)
                        let freeVars = freeVarsL awaitBody |> Set.toList
                        let isSelfRef = List.contains name freeVars
                        let captureVars = if isSelfRef then List.filter (fun v -> v <> name) freeVars else freeVars
                        let needsEnvParam = containsEnvGet awaitBody

                        if List.isEmpty captureVars && not isSelfRef && not needsEnvParam then
                            item.Cont (applyStack (LLetCont(name, [], AwaitResume, awaitBody,
                                LLetMakeClosure(name, name, [], awaitBody))) curStack)
                        else
                            let envParam = Ident.gen ("env_" + Ident.toLabel name)
                            let envParams = [envParam]
                            let awaitBodyWithEnv = addEnvGets envParam 0 captureVars awaitBody
                            let awaitBodyFinal =
                                if isSelfRef then LLetVal(name, LVar envParam, awaitBodyWithEnv)
                                else awaitBodyWithEnv
                            let captureVals = captureVars |> List.map (fun fv -> linearizeValue curCtx (CpsVar fv))
                            item.Cont (applyStack (LLetCont(name, envParams, AwaitResume, awaitBodyFinal,
                                LLetMakeClosure(name, name, captureVals, awaitBody))) curStack)
                    | _ ->
                    let bodyFreeVars = freeVarsL lcontBody
                    let freeVars = Set.difference bodyFreeVars (Set.ofList pars) |> Set.toList
                    let isSelfRef = List.contains name freeVars
                    let captureVars = if isSelfRef then List.filter (fun v -> v <> name) freeVars else freeVars
                    let needsEnvParam = containsEnvGet lcontBody

                    if List.isEmpty captureVars && not isSelfRef && not needsEnvParam then
                        let frame =
                            fun result ->
                                LLetCont(name, pars, lkind, lcontBody,
                                    LLetMakeClosure(name, name, [], result))
                        push curCtx body (frame :: curStack) item.Cont
                    else
                        let envParam = Ident.gen ("env_" + Ident.toLabel name)
                        let envParams = envParam :: pars
                        let lcontBodyWithEnv = addEnvGets envParam 0 captureVars lcontBody
                        let lcontBodyFinal =
                            if isSelfRef then LLetVal(name, LVar envParam, lcontBodyWithEnv)
                            else lcontBodyWithEnv
                        let captureVals = captureVars |> List.map (fun fv -> linearizeValue curCtx (CpsVar fv))
                        let frame =
                            fun result ->
                                LLetCont(name, envParams, lkind, lcontBodyFinal,
                                    LLetMakeClosure(name, name, captureVals, result))
                        push curCtx body (frame :: curStack) item.Cont)
        | CpsLetRec(funs, body) ->
            let rec scheduleFuns (remaining: CpsFunDef list) : unit =
                match remaining with
                | [] -> push curCtx body curStack item.Cont
                | f :: rest ->
                    let funCtx = { curCtx with Copies = System.Collections.Generic.Dictionary<Ident, Ident list>() }
                    push funCtx f.Body [] (fun lfunBody ->
                        let hasThisParam, hasEnvParam = detectFunParams f.Params
                        curCtx.HoistedFuns.Add(({ Name = f.Name; Params = f.Params; HasThisParam = hasThisParam; HasEnvParam = hasEnvParam; Body = lfunBody } : LFunDef))
                        scheduleFuns rest)
            scheduleFuns funs
        | _ ->
            failwith "internal linearizeWithCounts: unhandled sequential form after peeling"

    match result with
    | Some l -> l
    | None -> failwith "linearizeWithCounts produced no result"

/// Create copies for a variable based on use count
/// Returns: list of copy names, wrapper function
and createCopies (fresh: FreshGen) (var: Ident) (uses: int) : Ident list * (LExpr -> LExpr) =
    match uses with
    | 0 ->
        // Not used - will need Drop
        [], fun body -> LDrop(var, body)
    | 1 ->
        // Used exactly once - no duplication needed
        [var], id
    | n ->
        // Used multiple times - create n-1 dups
        // Chain of dups: var -> (var, copy1) -> (copy1, copy2) -> ...
        let rec makeDups prev remaining acc wrappers =
            if remaining <= 1 then
                prev :: acc, wrappers
            else
                let copy = fresh.Fresh "dup"
                FrameState.copy copy prev
                let wrapper body = LLetDup(prev, copy, LVar prev, body)
                makeDups copy (remaining - 1) (prev :: acc) (wrapper :: wrappers)
        let copies, wrappers = makeDups var n [] []
        // Compose wrappers so that the first dup (var -> copy1) is outermost
        // (acc >> w)(x) = w(acc(x)), so wrappers are applied in list order
        let wrapper = wrappers |> List.fold (fun acc w -> acc >> w) id
        copies, wrapper

// ============================================================================
// Entry points
// ============================================================================

let private propagateContParamOrigins (prog: CpsProgram) =
    let originOfCpsValue = function
        | CpsConst bits -> FrameConst bits
        | CpsVar id -> FrameState.getOrUnknown id
    let bindParamOrigin param arg =
        match FrameState.tryGet param with
        | Some (FrameUnknown _) -> FrameState.set param (originOfCpsValue arg)
        | Some _ -> ()
        | None -> FrameState.set param (originOfCpsValue arg)
    let rec walk contParams expr =
        match expr with
        | CpsLetCont(name, pars, _, contBody, body) ->
            walk (Map.add name pars contParams) contBody
            walk contParams body
        | CpsAppCont(k, args) ->
            match Map.tryFind k contParams with
            | Some pars -> (pars, args) ||> List.iter2 bindParamOrigin
            | None -> ()
        | CpsLetVal(_, _, body)
        | CpsLetPrim(_, _, _, body)
        | CpsLetLoad(_, _, _, body)
        | CpsStore(_, _, _, body)
        | CpsLetAllocBox(_, _, body)
        | CpsLetLoadBox(_, _, body)
        | CpsStoreBox(_, _, body)
        | CpsLetMakeClosure(_, _, _, body)
        | CpsLetEnvGet(_, _, body)
        | CpsLetJsPropGet(_, _, _, body)
        | CpsJsPropSet(_, _, _, body)
        | CpsLetJsPropGetDyn(_, _, _, body)
        | CpsJsPropSetDyn(_, _, _, body)
        | CpsLetJsArrayGet(_, _, _, body)
        | CpsJsArraySet(_, _, _, body)
        | CpsLetJsNewArray(_, _, body)
        | CpsLetJsNewObject(_, _, body)
        | CpsLetFuncAddr(_, _, body)
        | CpsLetICGet(_, _, _, _, body) -> walk contParams body
        | CpsIf(_, thn, els) -> walk contParams thn; walk contParams els
        | CpsAppFun(_, _, _) | CpsAppFunIndirect(_, _, _) | CpsAppClosure(_, _, _) -> ()
        | CpsTry(body, catches, catchAll) ->
            walk contParams body
            catches |> List.iter (fun (_, _, h) -> walk contParams h)
            catchAll |> Option.iter (walk contParams)
        | CpsThrow _ | CpsRethrow _ | CpsHalt _ -> ()
    for f in prog.Functions do walk Map.empty f.Body
    walk Map.empty prog.Main

/// Linearize a CPS program
let private linearizeProgramDirect (prog: CpsProgram) : LProgram =
    propagateContParamOrigins prog
    let fresh = FreshGen()
    let hoisted = ResizeArray<LFunDef>()

    let linearizeFun (f: CpsFunDef) : LFunDef =
        let sw = System.Diagnostics.Stopwatch.StartNew()
        let ctx = { Fresh = fresh; Copies = System.Collections.Generic.Dictionary<Ident, Ident list>(); HoistedFuns = hoisted }
        let body = linearize ctx f.Body
        let t = sw.ElapsedMilliseconds
        if t > 200L then
            eprintfn "[linearity-func] '%s' linearized in %dms" (Ident.toLabel f.Name) t
        let hasThisParam, hasEnvParam = detectFunParams f.Params
        { Name = f.Name
          Params = f.Params
          HasThisParam = hasThisParam
          HasEnvParam = hasEnvParam
          Body = body }

    { Functions = (prog.Functions |> List.map linearizeFun) @ (hoisted |> Seq.toList)
      Main = linearize { Fresh = fresh; Copies = System.Collections.Generic.Dictionary<Ident, Ident list>(); HoistedFuns = hoisted } prog.Main }

let linearizeProgram (prog: CpsProgram) : LProgram =
    let mutable result = Unchecked.defaultof<LProgram>
    let mutable error: exn option = None
    let worker =
        Thread(ThreadStart(fun () ->
            try
                result <- linearizeProgramDirect prog
            with ex ->
                error <- Some ex
        ), 1024 * 1024 * 1024)
    worker.Start()
    worker.Join()
    match error with
    | Some ex -> raise ex
    | None -> result

// ============================================================================
// Pretty printer
// ============================================================================

let rec prettyValue (v: LValue) : string =
    match v with
    | LConst n -> string n
    | LVar x -> Ident.toLabel x

let rec prettyExpr (indent: string) (e: LExpr) : string =
    let i = indent + "  "
    match e with
    | LLetVal(x, v, body) ->
        sprintf "%slet %s = %s\n%s" indent (Ident.toLabel x) (prettyValue v) (prettyExpr indent body)
    | LLetPrim(x, _, args, body) ->
        let argsStr = args |> List.map prettyValue |> String.concat ", "
        sprintf "%slet %s = prim(%s)\n%s" indent (Ident.toLabel x) argsStr (prettyExpr indent body)
    | LLetDup(x1, x2, src, body) ->
        sprintf "%slet (%s, %s) = dup(%s)\n%s" indent (Ident.toLabel x1) (Ident.toLabel x2) (prettyValue src) (prettyExpr indent body)
    | LDrop(x, body) ->
        sprintf "%sdrop %s\n%s" indent (Ident.toLabel x) (prettyExpr indent body)
    | LLetCont(name, pars, kind, contBody, body) ->
        let kindStr = match kind with OneShot -> "oneshot" | AwaitResume -> "await-resume" | Escaping -> "escaping"
        sprintf "%sletcont[%s] %s(%s) =\n%s%sin\n%s" indent kindStr (Ident.toLabel name) (pars |> List.map Ident.toLabel |> String.concat ", ") (prettyExpr i contBody) indent (prettyExpr indent body)
    | LAppCont(cont, args) ->
        sprintf "%s%s(%s)" indent (Ident.toLabel cont) (args |> List.map prettyValue |> String.concat ", ")
    | LIf(c, t, e) ->
        sprintf "%sif %s then\n%s%selse\n%s" indent (prettyValue c) (prettyExpr i t) indent (prettyExpr i e)
    | LHalt v ->
        sprintf "%shalt %s" indent (prettyValue v)
    | LStore(width, ptr, value, body) ->
        sprintf "%sstore[%A] %s <- %s\n%s" indent width (prettyValue ptr) (prettyValue value) (prettyExpr indent body)
    | LLetLoad(x, width, ptr, body) ->
        sprintf "%slet %s = load[%A] %s\n%s" indent (Ident.toLabel x) width (prettyValue ptr) (prettyExpr indent body)
    | LLetAllocBox(x, init, body) ->
        sprintf "%slet %s = allocbox(%s)\n%s" indent (Ident.toLabel x) (prettyValue init) (prettyExpr indent body)
    | LLetLoadBox(x, box, body) ->
        sprintf "%slet %s = loadbox(%s)\n%s" indent (Ident.toLabel x) (prettyValue box) (prettyExpr indent body)
    | LStoreBox(box, value, body) ->
        sprintf "%sstorebox %s <- %s\n%s" indent (prettyValue box) (prettyValue value) (prettyExpr indent body)
    | LCall(x, func, args, body) ->
        let argsStr = args |> List.map prettyValue |> String.concat ", "
        sprintf "%slet %s = call %s(%s)\n%s" indent (Ident.toLabel x) (Ident.toLabel func) argsStr (prettyExpr indent body)
    | LCallIndirect(x, addr, args, body) ->
        let argsStr = args |> List.map prettyValue |> String.concat ", "
        sprintf "%slet %s = call_indirect %s(%s)\n%s" indent (Ident.toLabel x) (prettyValue addr) argsStr (prettyExpr indent body)
    | LLetAwait(x, promise, asyncPromise, resumeCont, resumeBody) ->
        sprintf "%slet %s = await %s (asyncPromise=%s, resume=%s) in\n%s"
            indent
            (Ident.toLabel x)
            (prettyValue promise)
            (Ident.toLabel asyncPromise)
            (Ident.toLabel resumeCont)
            (prettyExpr i resumeBody)
    | LLetFuncAddr(x, funcName, body) ->
        sprintf "%slet %s = &%s\n%s" indent (Ident.toLabel x) (Ident.toLabel funcName) (prettyExpr indent body)
    | LLetMakeClosure(x, funcName, caps, body) ->
        sprintf "%slet %s = closure(%s, [%s])\n%s" indent (Ident.toLabel x) (Ident.toLabel funcName) (caps |> List.map prettyValue |> String.concat ", ") (prettyExpr indent body)
    | LLetJsNewObject(x, props, body) ->
        let propsStr = props |> List.map (fun (k, v) -> sprintf "%s: %s" k (prettyValue v)) |> String.concat ", "
        sprintf "%slet %s = { %s }\n%s" indent (Ident.toLabel x) propsStr (prettyExpr indent body)
    | LLetJsPropGet(x, obj, prop, body) ->
        sprintf "%slet %s = %s.%s\n%s" indent (Ident.toLabel x) (prettyValue obj) prop (prettyExpr indent body)
    | LLetJsPropGetDyn(x, obj, key, body) ->
        sprintf "%slet %s = %s[%s]\n%s" indent (Ident.toLabel x) (prettyValue obj) (prettyValue key) (prettyExpr indent body)
    | LJsPropSet(obj, prop, v, body) ->
        sprintf "%s%s.%s = %s\n%s" indent (prettyValue obj) prop (prettyValue v) (prettyExpr indent body)
    | LJsPropSetDyn(obj, key, v, body) ->
        sprintf "%s%s[%s] = %s\n%s" indent (prettyValue obj) (prettyValue key) (prettyValue v) (prettyExpr indent body)
    | LLetJsArrayGet(x, arr, idx, body) ->
        sprintf "%slet %s = %s[%s]\n%s" indent (Ident.toLabel x) (prettyValue arr) (prettyValue idx) (prettyExpr indent body)
    | LJsArraySet(arr, idx, v, body) ->
        sprintf "%s%s[%s] = %s\n%s" indent (prettyValue arr) (prettyValue idx) (prettyValue v) (prettyExpr indent body)
    | LLetJsNewArray(x, elems, body) ->
        sprintf "%slet %s = [%s]\n%s" indent (Ident.toLabel x) (elems |> List.map prettyValue |> String.concat ", ") (prettyExpr indent body)
    | LLetICGet(x, obj, propHash, _, body) ->
        sprintf "%slet %s = ic_get(%s, 0x%X)\n%s" indent (Ident.toLabel x) (prettyValue obj) propHash (prettyExpr indent body)
    | LTry(body, catches, catchAll) ->
        let catchesStr =
            catches
            |> List.map (fun (tag, pars, h) ->
                sprintf "%scatch #%d (%s) =\n%s" indent tag (pars |> List.map Ident.toLabel |> String.concat ", ") (prettyExpr i h))
            |> String.concat "\n"
        let catchAllStr =
            match catchAll with
            | Some h -> sprintf "\n%scatch_all =\n%s" indent (prettyExpr i h)
            | None -> ""
        sprintf "%stry =\n%s\n%s%s" indent (prettyExpr i body) catchesStr catchAllStr
    | LClosureCall(x, clo, args, body) ->
        sprintf "%slet %s = closure_call %s(%s)\n%s" indent (Ident.toLabel x) (prettyValue clo) (args |> List.map prettyValue |> String.concat ", ") (prettyExpr indent body)
    | LLetEnvGet(x, env, slot, body) ->
        sprintf "%slet %s = %s[%d]\n%s" indent (Ident.toLabel x) (Ident.toLabel env) slot (prettyExpr indent body)
    | _ -> sprintf "%s<unhandled>" indent
