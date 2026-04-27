module Js.Compile.BaselineJIT

open Js.Compile.JsIR
open Js.IR.Ident
open Js.IR.Types
module HL = Js.IR.HighLang

/// Transitional compatibility facade.
/// The legacy baseline implementation has been archived under
/// js/Compile/reference/baseline-legacy/. Active baseline work now belongs in
/// BaselineJIT3. This module preserves the old call surface so Compile.fs can
/// be migrated incrementally.

type PendingFunctionBody =
    | PendingHL of HL.Expr
    | PendingJsIR of Stmt list * Set<string> option

type PendingFunctionInfo =
    string * int * Ident list * Ident option * PendingFunctionBody * string list

let mutable tierUpCallbackAddr : nativeint = 0n
let mutable tierUpThreshold : int = 1000

let getTierUpStats () : int * int =
    0, 0

let isAlreadyTieredUp (_ftIdx: int) : bool =
    false

let markTieredUp (_ftIdx: int) : unit =
    ()

let getBodyForTierUp (_ftIdx: int) :
    (string * Ident list * Ident option * HL.Expr * string list) option =
    None

let getPendingFunctionsSnapshot () : PendingFunctionInfo list =
    []

let patchFuncTable (_codeBase: int64) (_labelOffsets: Map<string, int>) : unit =
    ()

let private unsupported entryPoint =
    let msg =
        sprintf
            "BaselineJIT v3 scaffold: %s is not implemented yet. Compile through BaselineJIT3's AST-direct path instead of the archived baseline pipeline."
            entryPoint
    raise (System.NotSupportedException(msg))

let compileProgram (_builtins: BuiltinRegistry) (_prog: HL.Module) : byte[] * Map<string, int> =
    unsupported "compileProgram"

let compileProgramMainOnly (_builtins: BuiltinRegistry) (_prog: HL.Module) :
    byte[] * Map<string, int> * PendingFunctionInfo list =
    unsupported "compileProgramMainOnly"

let compileProgramFromJsIR (_builtins: BuiltinRegistry) (_program: Program) : byte[] * Map<string, int> =
    unsupported "compileProgramFromJsIR"

let compileProgramMainOnlyFromJsIR (_builtins: BuiltinRegistry) (_program: Program) :
    byte[] * Map<string, int> * PendingFunctionInfo list =
    unsupported "compileProgramMainOnlyFromJsIR"

let compilePendingFunctionsOnly (_builtins: BuiltinRegistry) (_funcs: PendingFunctionInfo list) :
    byte[] * Map<string, int> * PendingFunctionInfo list =
    unsupported "compilePendingFunctionsOnly"
