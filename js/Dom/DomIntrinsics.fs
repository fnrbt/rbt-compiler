/// DOM intrinsics using QuoteLang (F# quotations → machine code)
/// These compile to native code that reads/writes the ring buffer directly
module Js.Dom.DomIntrinsics

open Microsoft.FSharp.Quotations
open Js.IR.MemoryIntrinsics
open Js.IR.QuotationCompiler
open Js.IR.ImperativeToLinearCps
open Js.IR.LinearCodeGen
open Js.Asm.Backend
open Js.Asm.Jit
open System.Runtime.InteropServices

/// Ring buffer header offsets
[<Literal>]
let HEAD_OFFSET = 0L

[<Literal>]
let TAIL_OFFSET = 8L

[<Literal>]
let CAPACITY_OFFSET = 16L

/// Compile a quotation to machine code
let private compileQuotation (jit: JitCompiler) (expr: Expr) : nativeint =
    // Convert to imperative AST
    let impStmt = quotationToStmt expr

    // Transform to linear CPS
    let cps = transform impStmt

    // Lower to Low IR
    let lowIR = Js.IR.LowIR.lower cps

    // Compile to machine code
    let backend = X64Backend() :> Js.Asm.BackendInterface.IBackend
    let code = Js.IR.LowCodeGen.compileToBytes backend lowIR

    // Write to JIT memory
    jit.WriteCode(code)

/// Ring buffer: read head position
/// ringHead(headerPtr) -> int64
let ringHeadQuotation = <@
    fun (headerPtr: int64) ->
        memBarrier()
        memRead64 headerPtr HEAD_OFFSET
@>

/// Ring buffer: read tail position
/// ringTail(headerPtr) -> int64
let ringTailQuotation = <@
    fun (headerPtr: int64) ->
        memBarrier()
        memRead64 headerPtr TAIL_OFFSET
@>

/// Ring buffer: write head position
/// writeHead(headerPtr, value) -> unit
let writeHeadQuotation = <@
    fun (headerPtr: int64) (value: int64) ->
        memWrite64 headerPtr HEAD_OFFSET value
        memBarrier()
@>

/// Ring buffer: write tail position
/// writeTail(headerPtr, value) -> unit
let writeTailQuotation = <@
    fun (headerPtr: int64) (value: int64) ->
        memWrite64 headerPtr TAIL_OFFSET value
        memBarrier()
@>

/// Ring buffer: read capacity
/// ringCapacity(headerPtr) -> int64
let ringCapacityQuotation = <@
    fun (headerPtr: int64) ->
        memRead64 headerPtr CAPACITY_OFFSET
@>

/// Ring buffer: calculate available write space
/// ringAvailable(headerPtr) -> int64
let ringAvailableQuotation = <@
    fun (headerPtr: int64) ->
        let head = memRead64 headerPtr HEAD_OFFSET
        let tail = memRead64 headerPtr TAIL_OFFSET
        let capacity = memRead64 headerPtr CAPACITY_OFFSET
        let mask = capacity - 1L
        (capacity - 1L) - ((head - tail) &&& mask)
@>

/// Ring buffer: calculate readable bytes
/// ringReadable(headerPtr) -> int64
let ringReadableQuotation = <@
    fun (headerPtr: int64) ->
        let head = memRead64 headerPtr HEAD_OFFSET
        let tail = memRead64 headerPtr TAIL_OFFSET
        let capacity = memRead64 headerPtr CAPACITY_OFFSET
        (head - tail) &&& (capacity - 1L)
@>

/// Compiled intrinsics table
type DomIntrinsicsTable = {
    RingHead: nativeint
    RingTail: nativeint
    WriteHead: nativeint
    WriteTail: nativeint
    RingCapacity: nativeint
    RingAvailable: nativeint
    RingReadable: nativeint
}

/// Initialize and compile all DOM intrinsics
let init (jit: JitCompiler) : DomIntrinsicsTable =
    {
        RingHead = compileQuotation jit ringHeadQuotation.Raw
        RingTail = compileQuotation jit ringTailQuotation.Raw
        WriteHead = compileQuotation jit writeHeadQuotation.Raw
        WriteTail = compileQuotation jit writeTailQuotation.Raw
        RingCapacity = compileQuotation jit ringCapacityQuotation.Raw
        RingAvailable = compileQuotation jit ringAvailableQuotation.Raw
        RingReadable = compileQuotation jit ringReadableQuotation.Raw
    }

/// Delegate for calling compiled ring buffer functions
module Delegates =
    type RingOp = delegate of int64 -> int64
    type WriteOp = delegate of int64 * int64 -> unit

/// Create callable delegates from the intrinsics table
let createDelegates (table: DomIntrinsicsTable) =
    {|
        RingHead = Marshal.GetDelegateForFunctionPointer<Delegates.RingOp>(table.RingHead)
        RingTail = Marshal.GetDelegateForFunctionPointer<Delegates.RingOp>(table.RingTail)
        RingCapacity = Marshal.GetDelegateForFunctionPointer<Delegates.RingOp>(table.RingCapacity)
        RingAvailable = Marshal.GetDelegateForFunctionPointer<Delegates.RingOp>(table.RingAvailable)
        RingReadable = Marshal.GetDelegateForFunctionPointer<Delegates.RingOp>(table.RingReadable)
        WriteHead = Marshal.GetDelegateForFunctionPointer<Delegates.WriteOp>(table.WriteHead)
        WriteTail = Marshal.GetDelegateForFunctionPointer<Delegates.WriteOp>(table.WriteTail)
    |}
