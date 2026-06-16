/// Linear CPS IR - values used exactly once
module Js.IR.LinearCps

open Js.IR.Types
open Js.IR.Ident

/// Linear CPS values (atomic, can be copied freely)
type Value =
    | Const of int64
    | Var of Ident

/// Primitive operations in CPS form
/// Separates different categories for cleaner code gen
type Prim =
    | POp of Op               // Sized arithmetic/logic (IAdd W64, etc.)
    | PIntrinsic of Intrinsic // CPU-level intrinsics (MemRead64, etc.)
    | PBuiltin of Builtin     // Runtime calls ("ArrayGet", "NewRecord", etc.)
    | PJsOp of JsOp           // JS semantics operations

/// Linear CPS expressions
/// Invariant: each variable is used exactly once
type Expr =
    // Bind a value (value still available for single use)
    | LetVal of var:Ident * value:Value * body:Expr

    // Compute primitive (arguments consumed, result available for single use)
    | LetPrim of var:Ident * prim:Prim * args:Value list * body:Expr

    // Duplicate a value into two copies (original consumed, copies available)
    | LetDup of var1:Ident * var2:Ident * source:Value * body:Expr

    // Drop unused value (explicit discard)
    | Drop of var:Ident * body:Expr

    // Define continuation (params consumed when jumped to)
    // Note: params can be empty list, single param, or multiple params
    | LetCont of name:Ident * params:Ident list * cbody:Expr * body:Expr

    // Jump to continuation (values consumed)
    | AppCont of cont:Ident * args:Value list

    // Conditional (condition consumed, branches are continuations)
    | IfJsBool of cond:Value * thn:Expr * els:Expr

    // Function call (args consumed, result bound to var in body)
    | Call of var:Ident * func:Ident * args:Value list * body:Expr

    // Indirect call through function pointer (args consumed, result bound to var in body)
    | CallIndirect of var:Ident * addr:Value * args:Value list * body:Expr

    // Direct call to absolute address (args consumed, result bound to var in body)
    | CallDirect of var:Ident * addr:int64 * args:Value list * body:Expr

    // JavaScript function call with this binding and argCount
    // Stack layout after call: [args...] [argCount] [this] [retAddr]
    | JsCall of var:Ident * func:Ident * thisArg:Value * args:Value list * body:Expr

    // JavaScript indirect call (for closures) with this binding
    | JsCallIndirect of var:Ident * addr:Value * thisArg:Value * args:Value list * body:Expr

    // Allocation pointer (pinned to R12)
    | LetAllocPtr of var:Ident * body:Expr             // var aliases R12 (no copy)
    | SetAllocPtr of value:Value * body:Expr            // write value to R12

    // Memory operations (first-class nodes, not intrinsics)
    | LetLoad of var:Ident * width:Width * ptr:Value * body:Expr       // var = load[width] ptr
    | Store of width:Width * ptr:Value * value:Value * body:Expr        // store[width] ptr value (effect, no binding)
    | LetPtrAdd of var:Ident * ptr:Value * offset:Value * body:Expr    // var = ptr + offset

    // Inline cache property access
    // Generates: load shape, cmp with cached, branch, load from slot
    // propHash is needed for slow path lookup
    | LetICGet of var:Ident * obj:Value * propHash:int64 * icDataAddr:int64 * body:Expr

    // Get function address by name (for closures)
    // Resolved to actual address during code generation
    | LetFuncAddr of var:Ident * funcName:Ident * body:Expr

    // Read 'this' from JavaScript stack frame
    // Stack layout: [args...][argCount][this][retAddr][savedRBP]
    // 'this' is at RBP+16
    | LetThis of var:Ident * body:Expr
    | LetJsArgCount of var:Ident * body:Expr   // argCount from [RBP+24]
    | LetJsArgsBase of var:Ident * body:Expr   // args base addr (RBP+32)

    // Exception handling (two-continuation CPS)
    // Throw jumps to exception continuation with value
    | Throw of exnCont:Ident * value:Value

    // Stack-based exception frames (for cross-function throws)
    // PushCatchFrame: allocate frame on stack, link to chain, execute body
    // On normal completion, frame is unlinked
    | PushCatchFrame of ctxAddr:Value * handlerLabel:string * body:Expr * afterBody:Expr
    // ThrowWithUnwind: find handler in chain, restore frame, jump with value
    | ThrowWithUnwind of ctxAddr:Value * value:Value

    // JS structural operations (first-class IR nodes, not builtins)
    // These have specific shapes that don't fit the uniform "op + args" pattern
    | LetJsPropGet of var:Ident * obj:Value * prop:string * body:Expr
    | LetJsPropGetDyn of var:Ident * obj:Value * key:Value * body:Expr
    | JsPropSet of obj:Value * prop:string * value:Value * body:Expr
    | JsPropSetDyn of obj:Value * key:Value * value:Value * body:Expr
    | LetJsArrayGet of var:Ident * arr:Value * idx:Value * body:Expr
    | JsArraySet of arr:Value * idx:Value * value:Value * body:Expr
    | LetJsNewArray of var:Ident * elems:Value list * body:Expr
    | LetJsNewObject of var:Ident * props:(string * Value) list * body:Expr

    // Async/await
    // Await checks promise state: if resolved, returns value; if pending, suspends
    // asyncPromise is the async function's own promise to return when pending
    | LetAwait of var:Ident * promise:Value * asyncPromise:Ident * body:Expr

    // Halt (value consumed)
    | Halt of Value

/// Function definition in CPS
type FunDef = {
    Name: Ident
    Params: Ident list
    Body: Expr
}

/// Program with function definitions
type Program = {
    Functions: FunDef list
    Main: Expr
}

/// Register allocation state
type RegAlloc = {
    /// Stack of available registers
    FreeRegs: int list
    /// Next spill slot
    NextSpill: int
    /// Variable to location mapping
    VarLoc: Map<Ident, Location>
}

and Location =
    | InReg of int      // In register (virtual reg ID)
    | Stack of int      // On stack

/// Fresh variable generator
type FreshGen() =
    let mutable counter = 0

    member _.Fresh(prefix: string) : Ident =
        counter <- counter + 1
        Ident.gen (sprintf "%s%d" prefix counter)

    member _.FreshCont(prefix: string) : Ident =
        counter <- counter + 1
        Ident.gen (sprintf "k_%s%d" prefix counter)

/// Pretty printer
let rec prettyValue (v: Value) : string =
    match v with
    | Const n -> string n
    | Var x -> Ident.toLabel x

let rec prettyPrint (expr: Expr) : string =
    match expr with
    | LetVal(x, v, b) ->
        sprintf "let %s = %s in\n%s" (Ident.toLabel x) (prettyValue v) (prettyPrint b)

    | LetPrim(x, prim, args, b) ->
        let opStr =
            match prim with
            | POp op -> sprintf "Op.%A" op
            | PIntrinsic intr -> sprintf "Intrinsic.%A" intr
            | PBuiltin name -> name
            | PJsOp jsOp -> sprintf "JsOp.%A" jsOp
        let argsStr = args |> List.map prettyValue |> String.concat ", "
        sprintf "let %s = %s(%s) in\n%s" (Ident.toLabel x) opStr argsStr (prettyPrint b)

    | LetDup(x1, x2, v, b) ->
        sprintf "let (%s, %s) = dup(%s) in\n%s" (Ident.toLabel x1) (Ident.toLabel x2) (prettyValue v) (prettyPrint b)

    | Drop(x, b) ->
        sprintf "drop %s in\n%s" (Ident.toLabel x) (prettyPrint b)

    | LetCont(k, params, kb, b) ->
        let paramsStr = params |> List.map Ident.toLabel |> String.concat ", "
        sprintf "letcont %s(%s) =\n  %s\nin\n%s" (Ident.toLabel k) paramsStr (prettyPrint kb) (prettyPrint b)

    | AppCont(k, args) ->
        let argsStr = args |> List.map prettyValue |> String.concat ", "
        sprintf "%s(%s)" (Ident.toLabel k) argsStr

    | IfJsBool(c, t, e) ->
        sprintf "if %s then\n  %s\nelse\n  %s" (prettyValue c) (prettyPrint t) (prettyPrint e)

    | Call(x, f, args, b) ->
        let argsStr = args |> List.map prettyValue |> String.concat ", "
        sprintf "let %s = call %s(%s) in\n%s" (Ident.toLabel x) (Ident.toLabel f) argsStr (prettyPrint b)

    | CallIndirect(x, addr, args, b) ->
        let argsStr = args |> List.map prettyValue |> String.concat ", "
        sprintf "let %s = call_indirect %s(%s) in\n%s" (Ident.toLabel x) (prettyValue addr) argsStr (prettyPrint b)

    | Halt(v) ->
        sprintf "halt(%s)" (prettyValue v)

    | LetJsPropGet(x, obj, prop, b) ->
        sprintf "let %s = %s.%s in\n%s" (Ident.toLabel x) (prettyValue obj) prop (prettyPrint b)

    | LetJsPropGetDyn(x, obj, key, b) ->
        sprintf "let %s = %s[%s] in\n%s" (Ident.toLabel x) (prettyValue obj) (prettyValue key) (prettyPrint b)

    | JsPropSet(obj, prop, value, b) ->
        sprintf "%s.%s = %s;\n%s" (prettyValue obj) prop (prettyValue value) (prettyPrint b)

    | JsPropSetDyn(obj, key, value, b) ->
        sprintf "%s[%s] = %s;\n%s" (prettyValue obj) (prettyValue key) (prettyValue value) (prettyPrint b)

    | LetJsArrayGet(x, arr, idx, b) ->
        sprintf "let %s = %s[%s] in\n%s" (Ident.toLabel x) (prettyValue arr) (prettyValue idx) (prettyPrint b)

    | JsArraySet(arr, idx, value, b) ->
        sprintf "%s[%s] = %s;\n%s" (prettyValue arr) (prettyValue idx) (prettyValue value) (prettyPrint b)

    | LetJsNewArray(x, elems, b) ->
        let elemsStr = elems |> List.map prettyValue |> String.concat ", "
        sprintf "let %s = [%s] in\n%s" (Ident.toLabel x) elemsStr (prettyPrint b)

    | LetJsNewObject(x, props, b) ->
        let propsStr = props |> List.map (fun (k, v) -> sprintf "%s: %s" k (prettyValue v)) |> String.concat ", "
        sprintf "let %s = { %s } in\n%s" (Ident.toLabel x) propsStr (prettyPrint b)

    | LetAwait(x, promise, asyncPromise, b) ->
        sprintf "let %s = await %s (asyncPromise=%s) in\n%s" (Ident.toLabel x) (prettyValue promise) (Ident.toLabel asyncPromise) (prettyPrint b)

    | _ -> "..."

/// Allocate a register for a variable
let allocReg (var: Ident) (alloc: RegAlloc) : Location * RegAlloc =
    match alloc.FreeRegs with
    | r :: rest ->
        // Use free register
        let loc = InReg r
        let alloc' = { alloc with
                        FreeRegs = rest
                        VarLoc = Map.add var loc alloc.VarLoc }
        (loc, alloc')
    | [] ->
        // Spill to stack
        let loc = Stack alloc.NextSpill
        let alloc' = { alloc with
                        NextSpill = alloc.NextSpill + 8
                        VarLoc = Map.add var loc alloc.VarLoc }
        (loc, alloc')

/// Free a register (after variable's single use)
let freeReg (var: Ident) (alloc: RegAlloc) : RegAlloc =
    match Map.tryFind var alloc.VarLoc with
    | Some (InReg r) ->
        // Push register back onto free stack
        { alloc with
            FreeRegs = r :: alloc.FreeRegs
            VarLoc = Map.remove var alloc.VarLoc }
    | Some (Stack _) ->
        // Stack slot stays allocated (no reuse in this simple version)
        { alloc with VarLoc = Map.remove var alloc.VarLoc }
    | None ->
        alloc  // Variable not in map

/// Get location of variable
let getLocation (var: Ident) (alloc: RegAlloc) : Location =
    match Map.tryFind var alloc.VarLoc with
    | Some loc -> loc
    | None -> failwithf "Variable %s not allocated" (Ident.toLabel var)

/// Initial register allocation state
/// Using registers 0-7 (mapped to actual x64 regs later)
let initialRegAlloc = {
    FreeRegs = [0; 1; 2; 3; 4; 5; 6; 7]
    NextSpill = 0
    VarLoc = Map.empty
}

/// Analyze live ranges in linear CPS
/// Returns: Map of variable -> (birth, death) instruction indices
let analyzeLiveRanges (expr: Expr) : Map<Ident, int * int> =
    let mutable instrCount = 0
    let mutable ranges = Map.empty

    let recordBirth var =
        let idx = instrCount
        instrCount <- instrCount + 1
        ranges <- Map.add var (idx, -1) ranges  // Birth, death unknown

    let recordDeath var =
        let idx = instrCount
        match Map.tryFind var ranges with
        | Some (birth, _) ->
            ranges <- Map.add var (birth, idx) ranges
        | None ->
            failwithf "Variable %s used before defined" (Ident.toLabel var)

    let rec walk = function
        | LetVal(var, _, body) ->
            recordBirth var
            walk body

        | LetPrim(var, _, args, body) ->
            // Args are consumed (death)
            for arg in args do
                match arg with
                | Var v -> recordDeath v
                | Const _ -> ()
            // Result is born
            recordBirth var
            walk body

        | LetDup(var1, var2, source, body) ->
            // Source consumed
            match source with
            | Var v -> recordDeath v
            | Const _ -> ()
            // Two copies born
            recordBirth var1
            recordBirth var2
            walk body

        | Drop(var, body) ->
            recordDeath var
            walk body

        | LetCont(_, params, cbody, body) ->
            for param in params do
                recordBirth param
            walk cbody
            walk body

        | AppCont(_, args) ->
            for arg in args do
                match arg with
                | Var v -> recordDeath v
                | Const _ -> ()

        | IfJsBool(cond, thn, els) ->
            match cond with
            | Var v -> recordDeath v
            | Const _ -> ()
            walk thn
            walk els

        | Halt(value) ->
            match value with
            | Var v -> recordDeath v
            | Const _ -> ()

    walk expr
    ranges
