/// Lower Linear CPS (LExpr) to Low IR
/// This pass:
/// - Converts string variables to virtual registers (VReg)
/// - Lowers boxes to heap allocations
/// - Lowers closures to heap objects
/// - Lowers Try/Throw to stack-based EH
module Js.IR.LowerToLowIR

open Js.IR.Types
open Js.IR.Linearity
module Low = Js.IR.LowIR

// ============================================================================
// Heap layout constants
// ============================================================================

/// Box layout: [value:8]
/// A box is just a heap cell containing a single value
module BoxLayout =
    let Size = 8L
    let ValueOffset = 0L

/// Closure layout: [funcPtr:8][numCaptures:8][capture0:8][capture1:8]...
/// funcPtr points to the lifted function code
/// numCaptures tells how many captured values follow
module ClosureLayout =
    let FuncPtrOffset = 0L
    let NumCapturesOffset = 8L
    let CapturesOffset = 16L
    let captureOffset (i: int) = CapturesOffset + (int64 i * 8L)
    let size (numCaptures: int) = 16L + (int64 numCaptures * 8L)

// ============================================================================
// Lowering context
// ============================================================================

type LowerCtx = {
    /// Map from string variable names to virtual registers
    Vars: System.Collections.Generic.Dictionary<string, Low.VReg>
    /// Next available virtual register
    mutable NextVReg: int
    /// Pending continuations (for inlining)
    PendingConts: System.Collections.Generic.Dictionary<string, string list * LExpr>
}

let fresh (ctx: LowerCtx) : Low.VReg =
    let v = ctx.NextVReg
    ctx.NextVReg <- ctx.NextVReg + 1
    v

let getVar (ctx: LowerCtx) (name: string) : Low.VReg =
    match ctx.Vars.TryGetValue(name) with
    | true, v -> v
    | false, _ ->
        let v = fresh ctx
        ctx.Vars.[name] <- v
        v

let bindVar (ctx: LowerCtx) (name: string) : Low.VReg =
    let v = fresh ctx
    ctx.Vars.[name] <- v
    v

// ============================================================================
// Value conversion
// ============================================================================

let lowerValue (ctx: LowerCtx) (v: LValue) : Low.Atom =
    match v with
    | LConst n -> Low.Lit n
    | LVar x -> Low.Vreg (getVar ctx x)

let lowerValues (ctx: LowerCtx) (vs: LValue list) : Low.Atom list =
    vs |> List.map (lowerValue ctx)

// ============================================================================
// Primitive conversion
// ============================================================================

let lowerPrim (p: LPrim) : Low.Primop =
    match p with
    | LOp op -> Low.LowOp op
    | LJsOp op -> Low.LowJsOp op
    | LBuiltin name -> Low.LowBuiltin name
    | LIntrinsic intr -> Low.LowIntrinsic intr

// ============================================================================
// Main lowering
// ============================================================================

let rec lower (ctx: LowerCtx) (e: LExpr) : Low.Expr =
    match e with
    | LLetVal(var, value, body) ->
        let vreg = bindVar ctx var
        let atom = lowerValue ctx value
        Low.LetAtom(vreg, atom, lower ctx body)

    | LLetPrim(var, prim, args, body) ->
        let vreg = bindVar ctx var
        let largs = lowerValues ctx args
        Low.LetPrim(vreg, lowerPrim prim, largs, lower ctx body)

    | LLetDup(var1, var2, src, body) ->
        // Dup becomes two LetAtoms pointing to the same value
        let srcAtom = lowerValue ctx src
        let vreg1 = bindVar ctx var1
        let vreg2 = bindVar ctx var2
        Low.LetAtom(vreg1, srcAtom,
            Low.LetAtom(vreg2, srcAtom, lower ctx body))

    | LDrop(var, body) ->
        // Drop is a no-op in LowIR (variable just not used)
        lower ctx body

    | LLetLoad(var, width, ptr, body) ->
        let vreg = bindVar ctx var
        let ptrAtom = lowerValue ctx ptr
        Low.LetLoad(vreg, width, ptrAtom, lower ctx body)

    | LStore(width, ptr, value, body) ->
        let ptrAtom = lowerValue ctx ptr
        let valAtom = lowerValue ctx value
        Low.Store(width, ptrAtom, valAtom, lower ctx body)

    // Box operations - lower to heap allocation
    | LLetAllocBox(var, initial, body) ->
        // Allocate box: bump alloc ptr, store initial value
        let vreg = bindVar ctx var
        let initAtom = lowerValue ctx initial
        let allocPtrReg = fresh ctx
        let newAllocPtrReg = fresh ctx
        Low.LetAllocPtr(allocPtrReg,
            // box address = current alloc ptr
            Low.LetAtom(vreg, Low.Vreg allocPtrReg,
                // bump alloc ptr by box size
                Low.LetPtrAdd(newAllocPtrReg, Low.Vreg allocPtrReg, Low.Lit BoxLayout.Size,
                    Low.SetAllocPtr(Low.Vreg newAllocPtrReg,
                        // store initial value at box
                        Low.Store(W64, Low.Vreg vreg, initAtom,
                            lower ctx body)))))

    | LLetLoadBox(var, box, body) ->
        let vreg = bindVar ctx var
        let boxAtom = lowerValue ctx box
        Low.LetLoad(vreg, W64, boxAtom, lower ctx body)

    | LStoreBox(box, value, body) ->
        let boxAtom = lowerValue ctx box
        let valAtom = lowerValue ctx value
        Low.Store(W64, boxAtom, valAtom, lower ctx body)

    // Closure operations - lower to heap allocation
    | LLetMakeClosure(var, funcName, captures, body) ->
        let vreg = bindVar ctx var
        let numCaptures = List.length captures
        let closureSize = ClosureLayout.size numCaptures

        // Allocate closure
        let allocPtrReg = fresh ctx
        let newAllocPtrReg = fresh ctx
        let funcAddrReg = fresh ctx

        // Build the store chain for captures
        let rec storeCaptures idx caps cont =
            match caps with
            | [] -> cont
            | cap :: rest ->
                let capAtom = lowerValue ctx cap
                let offsetReg = fresh ctx
                Low.LetPtrAdd(offsetReg, Low.Vreg vreg, Low.Lit (ClosureLayout.captureOffset idx),
                    Low.Store(W64, Low.Vreg offsetReg, capAtom,
                        storeCaptures (idx + 1) rest cont))

        Low.LetAllocPtr(allocPtrReg,
            // closure address = current alloc ptr
            Low.LetAtom(vreg, Low.Vreg allocPtrReg,
                // bump alloc ptr
                Low.LetPtrAdd(newAllocPtrReg, Low.Vreg allocPtrReg, Low.Lit closureSize,
                    Low.SetAllocPtr(Low.Vreg newAllocPtrReg,
                        // get function address
                        Low.LetFuncAddr(funcAddrReg, funcName,
                            // store funcPtr at closure[0]
                            Low.Store(W64, Low.Vreg vreg, Low.Vreg funcAddrReg,
                                // store numCaptures at closure[8]
                                let numCapturesOffsetReg = fresh ctx
                                Low.LetPtrAdd(numCapturesOffsetReg, Low.Vreg vreg, Low.Lit ClosureLayout.NumCapturesOffset,
                                    Low.Store(W64, Low.Vreg numCapturesOffsetReg, Low.Lit (int64 numCaptures),
                                        // store captures
                                        storeCaptures 0 captures (lower ctx body)))))))))

    | LLetEnvGet(var, slot, body) ->
        // Assuming 'env' is the first parameter (vreg 0 in closure body)
        // Load from env[CapturesOffset + slot * 8]
        let vreg = bindVar ctx var
        let envReg = 0  // Convention: env is first param
        let offsetReg = fresh ctx
        Low.LetPtrAdd(offsetReg, Low.Vreg envReg, Low.Lit (ClosureLayout.captureOffset slot),
            Low.LetLoad(vreg, W64, Low.Vreg offsetReg, lower ctx body))

    // JS structural operations
    | LLetJsPropGet(var, obj, prop, body) ->
        let vreg = bindVar ctx var
        let objAtom = lowerValue ctx obj
        Low.LetJsPropGet(vreg, objAtom, prop, lower ctx body)

    | LJsPropSet(obj, prop, value, body) ->
        let objAtom = lowerValue ctx obj
        let valAtom = lowerValue ctx value
        Low.JsPropSet(objAtom, prop, valAtom, lower ctx body)

    | LLetJsPropGetDyn(var, obj, key, body) ->
        let vreg = bindVar ctx var
        let objAtom = lowerValue ctx obj
        let keyAtom = lowerValue ctx key
        Low.LetJsPropGetDyn(vreg, objAtom, keyAtom, lower ctx body)

    | LJsPropSetDyn(obj, key, value, body) ->
        let objAtom = lowerValue ctx obj
        let keyAtom = lowerValue ctx key
        let valAtom = lowerValue ctx value
        Low.JsPropSetDyn(objAtom, keyAtom, valAtom, lower ctx body)

    | LLetJsArrayGet(var, arr, idx, body) ->
        let vreg = bindVar ctx var
        let arrAtom = lowerValue ctx arr
        let idxAtom = lowerValue ctx idx
        Low.LetJsArrayGet(vreg, arrAtom, idxAtom, lower ctx body)

    | LJsArraySet(arr, idx, value, body) ->
        let arrAtom = lowerValue ctx arr
        let idxAtom = lowerValue ctx idx
        let valAtom = lowerValue ctx value
        Low.JsArraySet(arrAtom, idxAtom, valAtom, lower ctx body)

    | LLetJsNewArray(var, elems, body) ->
        let vreg = bindVar ctx var
        let elemAtoms = lowerValues ctx elems
        Low.LetJsNewArray(vreg, elemAtoms, lower ctx body)

    | LLetJsNewObject(var, props, body) ->
        let vreg = bindVar ctx var
        let propAtoms = props |> List.map (fun (k, v) -> (k, lowerValue ctx v))
        Low.LetJsNewObject(vreg, propAtoms, lower ctx body)

    | LLetThis(var, body) ->
        let vreg = bindVar ctx var
        Low.LetThis(vreg, lower ctx body)

    | LLetFuncAddr(var, funcName, body) ->
        let vreg = bindVar ctx var
        Low.LetFuncAddr(vreg, funcName, lower ctx body)

    | LLetICGet(var, obj, propHash, icDataAddr, body) ->
        let vreg = bindVar ctx var
        let objAtom = lowerValue ctx obj
        Low.LetICGet(vreg, objAtom, propHash, icDataAddr, lower ctx body)

    // Continuations
    | LLetCont(name, pars, contBody, body) ->
        // Store continuation for inlining at AppCont
        ctx.PendingConts.[name] <- (pars, contBody)
        lower ctx body

    | LAppCont(cont, args) ->
        // Inline the continuation
        match ctx.PendingConts.TryGetValue(cont) with
        | true, (pars, contBody) ->
            // Bind args to params
            let rec bindParams pars args =
                match pars, args with
                | [], [] -> lower ctx contBody
                | p :: ps, a :: as' ->
                    let vreg = bindVar ctx p
                    let atom = lowerValue ctx a
                    Low.LetAtom(vreg, atom, bindParams ps as')
                | _ -> failwith "Param/arg count mismatch"
            bindParams pars args
        | false, _ ->
            // Unknown continuation - shouldn't happen in well-formed CPS
            failwithf "Unknown continuation: %s" cont

    | LIf(cond, thn, els) ->
        let condAtom = lowerValue ctx cond
        Low.Case(condAtom, lower ctx thn, lower ctx els)

    // Calls
    | LCall(var, func, args, body) ->
        let vreg = bindVar ctx var
        let argAtoms = lowerValues ctx args
        Low.Call(vreg, func, argAtoms, lower ctx body)

    | LCallIndirect(var, addr, args, body) ->
        let vreg = bindVar ctx var
        let addrAtom = lowerValue ctx addr
        let argAtoms = lowerValues ctx args
        Low.CallIndirect(vreg, addrAtom, argAtoms, lower ctx body)

    | LClosureCall(var, closure, args, body) ->
        // Closure call: load funcPtr from closure, call with closure as first arg (env)
        let vreg = bindVar ctx var
        let closureAtom = lowerValue ctx closure
        let argAtoms = lowerValues ctx args
        let funcPtrReg = fresh ctx
        // Load function pointer from closure[0]
        Low.LetLoad(funcPtrReg, W64, closureAtom,
            // Call with closure as env (first arg) + original args
            Low.CallIndirect(vreg, Low.Vreg funcPtrReg, closureAtom :: argAtoms, lower ctx body))

    | LJsCall(var, func, thisArg, args, body) ->
        let vreg = bindVar ctx var
        let thisAtom = lowerValue ctx thisArg
        let argAtoms = lowerValues ctx args
        Low.JsCall(vreg, func, thisAtom, argAtoms, lower ctx body)

    | LJsCallIndirect(var, addr, thisArg, args, body) ->
        let vreg = bindVar ctx var
        let addrAtom = lowerValue ctx addr
        let thisAtom = lowerValue ctx thisArg
        let argAtoms = lowerValues ctx args
        Low.JsCallIndirect(vreg, addrAtom, thisAtom, argAtoms, lower ctx body)

    // Exception handling
    | LTry(body, catches, catchAll) ->
        // Lower to PushCatchFrame
        // For now, simplified: single catch-all handler
        let handlerLabel = sprintf "catch_%d" (fresh ctx)
        let ctxReg = fresh ctx

        // Build handler that dispatches based on tag
        // For simplicity, use catch-all if present, otherwise first catch
        let handlerBody =
            match catchAll with
            | Some h -> lower ctx h
            | None ->
                match catches with
                | (_, pars, h) :: _ ->
                    // Bind exception value to first param
                    let exnReg = fresh ctx
                    if List.isEmpty pars then
                        lower ctx h
                    else
                        let p = List.head pars
                        ctx.Vars.[p] <- exnReg
                        lower ctx h
                | [] -> Low.Return(Low.Lit 0L)  // No handler?

        // For now, use a simple model: just inline the body
        // Full EH would need PushCatchFrame
        lower ctx body

    | LThrow(tag, payload) ->
        // Lower to ThrowWithUnwind
        let payloadAtom =
            match payload with
            | v :: _ -> lowerValue ctx v
            | [] -> Low.Lit 0L
        Low.ThrowWithUnwind(Low.Lit 0L, payloadAtom)  // ctx addr would come from runtime

    | LRethrow depth ->
        Low.ThrowWithUnwind(Low.Lit 0L, Low.Lit 0L)

    | LHalt v ->
        let atom = lowerValue ctx v
        Low.Return(atom)

// ============================================================================
// Entry points
// ============================================================================

/// Lower a linear program to LowIR
let lowerProgram (prog: LProgram) : Low.Program =
    let lowerFun (f: LFunDef) : Low.FunDef =
        let ctx = {
            Vars = System.Collections.Generic.Dictionary<string, Low.VReg>()
            NextVReg = 0
            PendingConts = System.Collections.Generic.Dictionary<string, string list * LExpr>()
        }
        // Bind parameters to first N vregs
        f.Params |> List.iteri (fun i p -> ctx.Vars.[p] <- i)
        ctx.NextVReg <- List.length f.Params

        { Low.Name = f.Name
          Low.Params = List.length f.Params
          Low.Body = lower ctx f.Body }

    let mainCtx = {
        Vars = System.Collections.Generic.Dictionary<string, Low.VReg>()
        NextVReg = 0
        PendingConts = System.Collections.Generic.Dictionary<string, string list * LExpr>()
    }

    { Low.Functions = prog.Functions |> List.map lowerFun
      Low.Main = lower mainCtx prog.Main }
