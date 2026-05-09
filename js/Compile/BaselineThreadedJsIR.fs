module Js.Compile.BaselineThreadedJsIR

open System
open Js.Asm.Encoding
open Js.Asm.Jit
open Js.Asm.X64Codec
open Js.Compile.JsIR

type CompileResult = {
    Code: byte[]
    AddrPatches: Js.Asm.StructuredAsm.AddrPatch list
    WordCount: int
    UnsupportedCount: int
}

type private ThreadedEmitter = {
    Buffer: CodeBuffer
    Patches: ResizeArray<Js.Asm.StructuredAsm.AddrPatch>
    Locals: System.Collections.Generic.Dictionary<string, int32>
    mutable WordCount: int
    mutable UnsupportedCount: int
    mutable NextLocalDisp: int32
}

let private propertyNameOffsetCache = System.Collections.Generic.Dictionary<string, int64>(StringComparer.Ordinal)
let private builtinAddrCache = System.Collections.Generic.Dictionary<string, int64>(StringComparer.Ordinal)
let private binaryWordAddrCache = System.Collections.Generic.Dictionary<string * bool, int64>()
let private unaryWordAddrCache = System.Collections.Generic.Dictionary<string, int64>(StringComparer.Ordinal)

let private contextSize = Js.Runtime.Context.ContextSize
let private globalThisDisp = int32 (Js.Runtime.Context.ContextOffsets.GlobalThis - int64 contextSize)
let private allocPtrDisp = int32 (Js.Runtime.Context.ContextOffsets.AllocPtr - int64 contextSize)

let mutable private wordPushI64Addr = 0L
let mutable private wordPushGlobalThisAddr = 0L
let mutable private wordLoadLocalAddr = 0L
let mutable private wordStoreLocalAddr = 0L
let mutable private wordDupAddr = 0L
let mutable private wordDropAddr = 0L
let mutable private wordResultAddr = 0L
let mutable private wordUnsupportedAddr = 0L
let mutable private wordJumpAddr = 0L
let mutable private wordJumpIfFalseAddr = 0L
let mutable private wordSemanticUnaryAddr = 0L
let mutable private wordSemanticBinaryFallbackAddr = 0L
let mutable private wordSemanticReadAddr = 0L
let mutable private wordSemanticWriteAddr = 0L
let mutable private wordSemanticNamedReadAddr = 0L
let mutable private wordSemanticNamedWriteAddr = 0L
let mutable private wordSemanticGlobalNamedWriteAddr = 0L
let mutable private wordSemanticCallAddr = 0L
let mutable private wordSemanticObjectAddr = 0L
let mutable private wordSemanticArrayAddr = 0L
let mutable private wordSemanticObjectSetAddr = 0L
let mutable private wordSemanticArrayPushAddr = 0L
let mutable private wordSemanticFunctionAddr = 0L
let mutable private wordSemanticThrowAddr = 0L

let private emitThreadedCall (emitter: ThreadedEmitter) (target: int64) =
    let patchOffset = emitter.Buffer.Position + 1
    emitter.Buffer.Emit(X64.callRel32 0)
    emitter.Patches.Add({ Offset = patchOffset; Target = target })
    emitter.WordCount <- emitter.WordCount + 1

let private emitI64 (emitter: ThreadedEmitter) (value: int64) =
    emitter.Buffer.Emit(BitConverter.GetBytes(value))

let private emitI32 (emitter: ThreadedEmitter) (value: int32) =
    emitter.Buffer.Emit(BitConverter.GetBytes(value))

let private emitI32Placeholder (emitter: ThreadedEmitter) =
    let pos = emitter.Buffer.Position
    emitI32 emitter 0
    pos

let private patchRel32FromAfterOperand (emitter: ThreadedEmitter) (operandPos: int) (targetPos: int) =
    emitter.Buffer.PatchInt32(operandPos, targetPos - (operandPos + 4))

let private localDisp (emitter: ThreadedEmitter) name =
    match emitter.Locals.TryGetValue name with
    | true, disp -> disp
    | false, _ ->
        emitter.NextLocalDisp <- emitter.NextLocalDisp + 8
        let disp = -emitter.NextLocalDisp
        emitter.Locals.[name] <- disp
        disp

let private taggedLiteralBits = function
    | LUndefined -> Some(int64 Js.Value.Tagged.jsUndefined)
    | LNull -> Some(int64 Js.Value.Tagged.jsNull)
    | LBool value -> Some(int64 (Js.Value.Tagged.mkBool value))
    | LNumber n when Double.IsFinite n && Math.Truncate n = n && n >= float Int32.MinValue && n <= float Int32.MaxValue ->
        Some(int64 (Js.Value.Tagged.mkSmi (int32 n)))
    | _ -> None

let private makePropertyNameOffset (s: string) : int64 =
    let ptr = Js.Runtime.Heap.get().AllocPermanentString(s)
    int64 ptr - int64 Js.Value.Tagged.heapBase

let private getPropertyNameOffset (value: string) =
    match propertyNameOffsetCache.TryGetValue value with
    | true, offset -> offset
    | _ ->
        let offset = makePropertyNameOffset value
        propertyNameOffsetCache.[value] <- offset
        offset

let private getInternedStringBits (value: string) =
    getPropertyNameOffset value

let private getBuiltinAddr (name: string) =
    match builtinAddrCache.TryGetValue name with
    | true, addr -> addr
    | _ ->
        let addr = Js.Runtime.BuiltinRegistry.getAddress name
        builtinAddrCache.[name] <- addr
        addr

let private emitRawCall (buf: CodeBuffer) (addr: int64) =
    buf.Emit(X64.movImm64 Reg.R11 (uint64 addr))
    buf.Emit(X64.callReg Reg.R11)

let private stableNameId (name: string) =
    let mutable h = 2166136261u
    for ch in name do
        h <- h ^^^ uint32 (int ch &&& 0xFFFF)
        h <- h * 16777619u
    int32 h

let private unaryOpcode = function
    | Js.Lang.Ast.Neg -> 0 | Js.Lang.Ast.Pos -> 1 | Js.Lang.Ast.Not -> 2 | Js.Lang.Ast.TypeOf -> 3
    | Js.Lang.Ast.BitNot -> 4 | Js.Lang.Ast.Void -> 5 | Js.Lang.Ast.Delete -> 6
    | Js.Lang.Ast.PreInc -> 7 | Js.Lang.Ast.PreDec -> 8 | Js.Lang.Ast.PostInc -> 9 | Js.Lang.Ast.PostDec -> 10

let private binaryOpcode = function
    | Js.Lang.Ast.Add -> 0 | Js.Lang.Ast.Sub -> 1 | Js.Lang.Ast.Mul -> 2 | Js.Lang.Ast.Div -> 3
    | Js.Lang.Ast.Mod -> 4 | Js.Lang.Ast.Exp -> 5 | Js.Lang.Ast.Lt -> 6 | Js.Lang.Ast.Gt -> 7
    | Js.Lang.Ast.Le -> 8 | Js.Lang.Ast.Ge -> 9 | Js.Lang.Ast.Eq -> 10 | Js.Lang.Ast.Ne -> 11
    | Js.Lang.Ast.StrictEq -> 12 | Js.Lang.Ast.StrictNe -> 13 | Js.Lang.Ast.And -> 14 | Js.Lang.Ast.Or -> 15
    | Js.Lang.Ast.NullCoalesce -> 16 | Js.Lang.Ast.BitAnd -> 17 | Js.Lang.Ast.BitOr -> 18 | Js.Lang.Ast.BitXor -> 19
    | Js.Lang.Ast.Shl -> 20 | Js.Lang.Ast.Shr -> 21 | Js.Lang.Ast.UShr -> 22 | Js.Lang.Ast.In -> 23
    | Js.Lang.Ast.InstanceOf -> 24
let private callKindOpcode = function
    | Plain -> 0
    | Method -> 1
    | Construct -> 2

let private propertyKeyOperand = function
    | Named name -> int32 (getPropertyNameOffset name)
    | Private id -> int32 id
    | Computed _ -> 0x40000000

let private propertyKeyBits = function
    | Named name -> getPropertyNameOffset name
    | Private id -> int64 (Js.Value.Tagged.mkSmi (int32 id))
    | Computed _ -> int64 (Js.Value.Tagged.mkSmi 0x40000000)

let private movsxdRegMem (dst: Reg) (src: Reg) =
    [| rex 1 (Reg.rexBit dst) 0 (Reg.rexBit src); 0x63uy; modrm 0b00 (Reg.low3 dst) (Reg.low3 src) |]

let private compilePushI64Word (jit: JitCompiler) =
    let buf = CodeBuffer()
    // Native subroutine-threaded convention: R10 is the stream return address.
    // R13 is the JS value-stack pointer for this activation.
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(movRegMem Reg.RAX Reg.R10)
    buf.Emit(X64.addImm32 Reg.R10 8)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    int64 (jit.WriteCode(buf.ToArray()))

let private compilePushGlobalThisWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R14 globalThisDisp)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    int64 (jit.WriteCode(buf.ToArray()))

let private compileLoadLocalWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(movRegMem Reg.RAX Reg.R10)
    buf.Emit(X64.addImm32 Reg.R10 8)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.movRegReg Reg.R11 Reg.RBP)
    buf.Emit(X64.addRegReg Reg.R11 Reg.RAX)
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.R11 0y)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    int64 (jit.WriteCode(buf.ToArray()))

let private compileStoreLocalWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(movRegMem Reg.RAX Reg.R10)
    buf.Emit(X64.addImm32 Reg.R10 8)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.subImm32 Reg.R13 8)
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.R13 0y)
    buf.Emit(X64.movRegReg Reg.R11 Reg.RBP)
    buf.Emit(X64.addRegReg Reg.R11 Reg.RAX)
    buf.Emit(movMemDisp8Reg Reg.R11 0y Reg.RDX)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RDX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    int64 (jit.WriteCode(buf.ToArray()))

let private compileDupWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.R13 -8y)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    int64 (jit.WriteCode(buf.ToArray()))

let private compileDropWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.subImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    int64 (jit.WriteCode(buf.ToArray()))

let private compileResultWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.subImm32 Reg.R13 8)
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.R13 0y)
    buf.Emit(X64.ret())
    int64 (jit.WriteCode(buf.ToArray()))

let private compileUnsupportedWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    // Temporary runtime word while coverage is brought up: preserve stream
    // progress and make unsupported nodes visible through counters/tracing.
    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    int64 (jit.WriteCode(buf.ToArray()))

let private compileJumpWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(movsxdRegMem Reg.RAX Reg.R10)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.addRegReg Reg.R10 Reg.RAX)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.ret())
    int64 (jit.WriteCode(buf.ToArray()))

let private compileJumpIfFalseWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(movsxdRegMem Reg.R11 Reg.R10)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.subImm32 Reg.R13 8)
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.R13 0y)
    let emitJumpToFalse () =
        buf.Emit(X64.addRegReg Reg.R10 Reg.R11)
        buf.Emit(X64.push Reg.R10)
        buf.Emit(X64.ret())
    buf.Emit(X64.cmpImm32 Reg.RAX (int32 Js.Value.Tagged.jsUndefined))
    let jeUndefined = buf.Position
    buf.Emit(X64.jeRel32 0)
    buf.Emit(X64.cmpImm32 Reg.RAX (int32 Js.Value.Tagged.jsNull))
    let jeNull = buf.Position
    buf.Emit(X64.jeRel32 0)
    buf.Emit(X64.cmpImm32 Reg.RAX (int32 (Js.Value.Tagged.mkBool false)))
    let jeFalse = buf.Position
    buf.Emit(X64.jeRel32 0)
    buf.Emit(X64.cmpImm32 Reg.RAX (int32 (Js.Value.Tagged.mkSmi 0)))
    let jeZero = buf.Position
    buf.Emit(X64.jeRel32 0)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.ret())
    let falsePos = buf.Position
    emitJumpToFalse ()
    buf.PatchInt32(jeUndefined + 2, falsePos - (jeUndefined + 6))
    buf.PatchInt32(jeNull + 2, falsePos - (jeNull + 6))
    buf.PatchInt32(jeFalse + 2, falsePos - (jeFalse + 6))
    buf.PatchInt32(jeZero + 2, falsePos - (jeZero + 6))
    int64 (jit.WriteCode(buf.ToArray()))

let private compileSemanticWord (jit: JitCompiler) (popCount: int) (pushUndefined: bool) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R10 0)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.push Reg.R10)
    if popCount > 0 then
        buf.Emit(X64.subImm32 Reg.R13 (popCount * 8))
    if pushUndefined then
        buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
        buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
        buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    int64 (jit.WriteCode(buf.ToArray()))

let private compileNamedReadWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R10 0)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.subImm32 Reg.R13 16)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 8y)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitRawCall buf (getBuiltinAddr "blv3_named_get")
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 16)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    int64 (jit.WriteCode(buf.ToArray()))

let private compileNamedWriteWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R10 0)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.subImm32 Reg.R13 24)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 8y)
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.R13 16y)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitRawCall buf (getBuiltinAddr "blv3_named_set")
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 24)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    int64 (jit.WriteCode(buf.ToArray()))

let private compileGlobalNamedWriteWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(movsxdRegMem Reg.RSI Reg.R10)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.subImm32 Reg.R13 8)
    buf.Emit(mov32RegMemDisp32 Reg.RDI Reg.R14 globalThisDisp)
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.R13 0y)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitRawCall buf (getBuiltinAddr "blv3_named_set")
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 24)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    int64 (jit.WriteCode(buf.ToArray()))

let private compilePropertyReadWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R10 0)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.subImm32 Reg.R13 16)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 8y)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitRawCall buf (getBuiltinAddr "obj_get_by_val")
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 16)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    int64 (jit.WriteCode(buf.ToArray()))

let private compilePropertyWriteWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R10 0)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.subImm32 Reg.R13 24)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 8y)
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.R13 16y)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitRawCall buf (getBuiltinAddr "obj_set_by_val")
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 24)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    int64 (jit.WriteCode(buf.ToArray()))

let private compileCreateObjectWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(X64.movImm64 Reg.RAX 0UL)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RAX)
    emitRawCall buf (getBuiltinAddr "obj_create_default")
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 8)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    int64 (jit.WriteCode(buf.ToArray()))

let private compileCreateArrayWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(X64.push Reg.R13)
    emitRawCall buf (getBuiltinAddr "emptyArray")
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    int64 (jit.WriteCode(buf.ToArray()))

let private compileObjectSetWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.subImm32 Reg.R13 24)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 8y)
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.R13 16y)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RDI)
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitRawCall buf (getBuiltinAddr "obj_set_by_val")
    buf.Emit(X64.addImm32 Reg.RSP 24)
    buf.Emit(X64.pop Reg.RAX)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    int64 (jit.WriteCode(buf.ToArray()))

let private compileArrayPushWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.subImm32 Reg.R13 16)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 8y)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RDI)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitRawCall buf (getBuiltinAddr "arr_push")
    buf.Emit(X64.addImm32 Reg.RSP 16)
    buf.Emit(X64.pop Reg.RAX)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    int64 (jit.WriteCode(buf.ToArray()))

let private compileCallWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.subImm32 Reg.R13 24)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 8y)
    buf.Emit(movRegMemDisp8 Reg.RDX Reg.R13 16y)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitRawCall buf (getBuiltinAddr "fn_apply")
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 24)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    int64 (jit.WriteCode(buf.ToArray()))

let private compileUnaryBuiltinWord (jit: JitCompiler) (builtinName: string) =
    let buf = CodeBuffer()
    buf.Emit(X64.subImm32 Reg.R13 8)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RDI)
    emitRawCall buf (getBuiltinAddr builtinName)
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 8)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    int64 (jit.WriteCode(buf.ToArray()))

let private compileBinaryBuiltinWord (jit: JitCompiler) (builtinName: string) (invertBool: bool) =
    let buf = CodeBuffer()
    buf.Emit(X64.subImm32 Reg.R13 16)
    buf.Emit(movRegMemDisp8 Reg.RDI Reg.R13 0y)
    buf.Emit(movRegMemDisp8 Reg.RSI Reg.R13 8y)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitRawCall buf (getBuiltinAddr builtinName)
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 16)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    if invertBool then
        buf.Emit(X64.cmpImm32 Reg.RAX (int32 (Js.Value.Tagged.mkBool true)))
        buf.Emit(X64.movImm64 Reg.RAX (uint64 (Js.Value.Tagged.mkBool true)))
        buf.Emit(X64.movImm64 Reg.RDX (uint64 (Js.Value.Tagged.mkBool false)))
        buf.Emit(X64.cmove Reg.RAX Reg.RDX)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    int64 (jit.WriteCode(buf.ToArray()))

let private getBinaryBuiltinWord jit builtinName invertBool =
    let key = (builtinName, invertBool)
    match binaryWordAddrCache.TryGetValue key with
    | true, addr -> addr
    | _ ->
        let addr = compileBinaryBuiltinWord jit builtinName invertBool
        binaryWordAddrCache.[key] <- addr
        addr

let private getUnaryBuiltinWord jit builtinName =
    match unaryWordAddrCache.TryGetValue builtinName with
    | true, addr -> addr
    | _ ->
        let addr = compileUnaryBuiltinWord jit builtinName
        unaryWordAddrCache.[builtinName] <- addr
        addr

let private tryGetUnaryWordForOp jit = function
    | Js.Lang.Ast.Not -> Some(getUnaryBuiltinWord jit "js_not")
    | Js.Lang.Ast.BitNot -> Some(getUnaryBuiltinWord jit "js_bitnot")
    | Js.Lang.Ast.TypeOf -> Some(getUnaryBuiltinWord jit "typeof_to_str")
    | _ -> None

let private tryGetBinaryWordForOp jit = function
    | Js.Lang.Ast.Add -> Some(getBinaryBuiltinWord jit "js_add_slow" false)
    | Js.Lang.Ast.Sub -> Some(getBinaryBuiltinWord jit "js_sub_slow" false)
    | Js.Lang.Ast.Mul -> Some(getBinaryBuiltinWord jit "js_mul_slow" false)
    | Js.Lang.Ast.Div -> Some(getBinaryBuiltinWord jit "js_div_slow" false)
    | Js.Lang.Ast.Mod -> Some(getBinaryBuiltinWord jit "js_mod_slow" false)
    | Js.Lang.Ast.Exp -> Some(getBinaryBuiltinWord jit "math_pow" false)
    | Js.Lang.Ast.Eq -> Some(getBinaryBuiltinWord jit "loose_eq" false)
    | Js.Lang.Ast.Ne -> Some(getBinaryBuiltinWord jit "loose_eq" true)
    | Js.Lang.Ast.StrictEq -> Some(getBinaryBuiltinWord jit "strictEqual" false)
    | Js.Lang.Ast.StrictNe -> Some(getBinaryBuiltinWord jit "strictEqual" true)
    | Js.Lang.Ast.BitAnd -> Some(getBinaryBuiltinWord jit "js_bitand" false)
    | Js.Lang.Ast.BitOr -> Some(getBinaryBuiltinWord jit "js_bitor" false)
    | Js.Lang.Ast.BitXor -> Some(getBinaryBuiltinWord jit "js_bitxor" false)
    | Js.Lang.Ast.Shl -> Some(getBinaryBuiltinWord jit "js_shl" false)
    | Js.Lang.Ast.Shr -> Some(getBinaryBuiltinWord jit "js_shr" false)
    | Js.Lang.Ast.UShr -> Some(getBinaryBuiltinWord jit "js_ushr" false)
    | Js.Lang.Ast.In -> Some(getBinaryBuiltinWord jit "js_in" false)
    | Js.Lang.Ast.InstanceOf -> Some(getBinaryBuiltinWord jit "js_instanceof" false)
    | _ -> None

let private compileSemanticCountedWord (jit: JitCompiler) (extraPop: int) (pushUndefined: bool) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(mov32RegMemDisp32 Reg.RAX Reg.R10 0)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(andImm32 Reg.RAX 0xFFFF)
    if extraPop <> 0 then
        buf.Emit(X64.addImm32 Reg.RAX extraPop)
    buf.Emit(X64.shlImm Reg.RAX 3)
    buf.Emit(subRegReg Reg.R13 Reg.RAX)
    if pushUndefined then
        buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
        buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
        buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    int64 (jit.WriteCode(buf.ToArray()))

let private getPushI64Word jit =
    if wordPushI64Addr = 0L then wordPushI64Addr <- compilePushI64Word jit
    wordPushI64Addr

let private getPushGlobalThisWord jit =
    if wordPushGlobalThisAddr = 0L then wordPushGlobalThisAddr <- compilePushGlobalThisWord jit
    wordPushGlobalThisAddr

let private getLoadLocalWord jit =
    if wordLoadLocalAddr = 0L then wordLoadLocalAddr <- compileLoadLocalWord jit
    wordLoadLocalAddr

let private getStoreLocalWord jit =
    if wordStoreLocalAddr = 0L then wordStoreLocalAddr <- compileStoreLocalWord jit
    wordStoreLocalAddr

let private getDupWord jit =
    if wordDupAddr = 0L then wordDupAddr <- compileDupWord jit
    wordDupAddr

let private getDropWord jit =
    if wordDropAddr = 0L then wordDropAddr <- compileDropWord jit
    wordDropAddr

let private getResultWord jit =
    if wordResultAddr = 0L then wordResultAddr <- compileResultWord jit
    wordResultAddr

let private getUnsupportedWord jit =
    if wordUnsupportedAddr = 0L then wordUnsupportedAddr <- compileUnsupportedWord jit
    wordUnsupportedAddr

let private getJumpWord jit =
    if wordJumpAddr = 0L then wordJumpAddr <- compileJumpWord jit
    wordJumpAddr

let private getJumpIfFalseWord jit =
    if wordJumpIfFalseAddr = 0L then wordJumpIfFalseAddr <- compileJumpIfFalseWord jit
    wordJumpIfFalseAddr

let private getSemanticUnaryWord jit =
    if wordSemanticUnaryAddr = 0L then wordSemanticUnaryAddr <- compileSemanticWord jit 1 true
    wordSemanticUnaryAddr

let private getSemanticBinaryFallbackWord jit =
    if wordSemanticBinaryFallbackAddr = 0L then wordSemanticBinaryFallbackAddr <- compileSemanticWord jit 2 true
    wordSemanticBinaryFallbackAddr

let private getSemanticReadWord jit =
    if wordSemanticReadAddr = 0L then wordSemanticReadAddr <- compilePropertyReadWord jit
    wordSemanticReadAddr

let private getSemanticWriteWord jit =
    if wordSemanticWriteAddr = 0L then wordSemanticWriteAddr <- compilePropertyWriteWord jit
    wordSemanticWriteAddr

let private getSemanticNamedReadWord jit =
    if wordSemanticNamedReadAddr = 0L then wordSemanticNamedReadAddr <- compileNamedReadWord jit
    wordSemanticNamedReadAddr

let private getSemanticNamedWriteWord jit =
    if wordSemanticNamedWriteAddr = 0L then wordSemanticNamedWriteAddr <- compileNamedWriteWord jit
    wordSemanticNamedWriteAddr

let private getSemanticGlobalNamedWriteWord jit =
    if wordSemanticGlobalNamedWriteAddr = 0L then wordSemanticGlobalNamedWriteAddr <- compileGlobalNamedWriteWord jit
    wordSemanticGlobalNamedWriteAddr

let private getSemanticCallWord jit =
    if wordSemanticCallAddr = 0L then wordSemanticCallAddr <- compileCallWord jit
    wordSemanticCallAddr

let private getSemanticObjectWord jit =
    if wordSemanticObjectAddr = 0L then wordSemanticObjectAddr <- compileCreateObjectWord jit
    wordSemanticObjectAddr

let private getSemanticArrayWord jit =
    if wordSemanticArrayAddr = 0L then wordSemanticArrayAddr <- compileCreateArrayWord jit
    wordSemanticArrayAddr

let private getSemanticObjectSetWord jit =
    if wordSemanticObjectSetAddr = 0L then wordSemanticObjectSetAddr <- compileObjectSetWord jit
    wordSemanticObjectSetAddr

let private getSemanticArrayPushWord jit =
    if wordSemanticArrayPushAddr = 0L then wordSemanticArrayPushAddr <- compileArrayPushWord jit
    wordSemanticArrayPushAddr

let private getSemanticFunctionWord jit =
    if wordSemanticFunctionAddr = 0L then wordSemanticFunctionAddr <- compileSemanticWord jit 0 true
    wordSemanticFunctionAddr

let private getSemanticThrowWord jit =
    if wordSemanticThrowAddr = 0L then wordSemanticThrowAddr <- compileSemanticWord jit 1 true
    wordSemanticThrowAddr

let private emitPushBits jit emitter bits =
    emitThreadedCall emitter (getPushI64Word jit)
    emitI64 emitter bits

let private emitSemantic0 jit emitter word opcode =
    emitThreadedCall emitter (word jit)
    emitI32 emitter opcode

let private emitDropInline emitter =
    emitter.Buffer.Emit(X64.subImm32 Reg.R13 8)

let private emitResultInline emitter =
    emitter.Buffer.Emit(X64.subImm32 Reg.R13 8)
    emitter.Buffer.Emit(movRegMemDisp8 Reg.RAX Reg.R13 0y)

let private emitLoadLocalInline emitter name =
    let disp = localDisp emitter name
    emitter.Buffer.Emit(movRegMemDisp32 Reg.RAX Reg.RBP disp)
    emitter.Buffer.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    emitter.Buffer.Emit(X64.addImm32 Reg.R13 8)

let private emitPushGlobalThisInline emitter =
    emitter.Buffer.Emit(mov32RegMemDisp32 Reg.RAX Reg.R14 globalThisDisp)
    emitter.Buffer.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    emitter.Buffer.Emit(X64.addImm32 Reg.R13 8)

let private emitStoreLocalInline emitter name =
    let disp = localDisp emitter name
    emitter.Buffer.Emit(movRegMemDisp8 Reg.RAX Reg.R13 -8y)
    emitter.Buffer.Emit(movMemDisp32Reg Reg.RBP disp Reg.RAX)

let private emitGlobalNamedStore jit emitter name =
    emitThreadedCall emitter (getSemanticGlobalNamedWriteWord jit)
    emitI32 emitter (int32 (getPropertyNameOffset name))

let private emitJumpInline emitter =
    let pos = emitter.Buffer.Position
    emitter.Buffer.Emit(X64.jmpRel32 0)
    pos + 1

let private emitJumpIfFalseInline emitter =
    emitter.Buffer.Emit(X64.subImm32 Reg.R13 8)
    emitter.Buffer.Emit(movRegMemDisp8 Reg.RAX Reg.R13 0y)
    emitter.Buffer.Emit(X64.cmpImm32 Reg.RAX (int32 Js.Value.Tagged.jsUndefined))
    let jeUndefined = emitter.Buffer.Position
    emitter.Buffer.Emit(X64.jeRel32 0)
    emitter.Buffer.Emit(X64.cmpImm32 Reg.RAX (int32 Js.Value.Tagged.jsNull))
    let jeNull = emitter.Buffer.Position
    emitter.Buffer.Emit(X64.jeRel32 0)
    emitter.Buffer.Emit(X64.cmpImm32 Reg.RAX (int32 (Js.Value.Tagged.mkBool false)))
    let jeFalse = emitter.Buffer.Position
    emitter.Buffer.Emit(X64.jeRel32 0)
    emitter.Buffer.Emit(X64.cmpImm32 Reg.RAX (int32 (Js.Value.Tagged.mkSmi 0)))
    let jeZero = emitter.Buffer.Position
    emitter.Buffer.Emit(X64.jeRel32 0)
    [jeUndefined + 2; jeNull + 2; jeFalse + 2; jeZero + 2]

let private patchRel32Operands emitter patches targetPos =
    for patch in patches do
        patchRel32FromAfterOperand emitter patch targetPos

let private emitUnsupported jit emitter =
    emitter.UnsupportedCount <- emitter.UnsupportedCount + 1
    emitThreadedCall emitter (getUnsupportedWord jit)

let rec private emitExpr (jit: JitCompiler) (emitter: ThreadedEmitter) (expr: Expr) =
    match expr with
    | ELiteral lit ->
        match lit, taggedLiteralBits lit with
        | _, Some bits -> emitPushBits jit emitter bits
        | LString s, None -> emitPushBits jit emitter (getInternedStringBits s)
        | _, None ->
            emitThreadedCall emitter (getSemanticFunctionWord jit)
            emitI32 emitter (match lit with | LString s -> stableNameId s | LBigInt s -> stableNameId s | LNumber _ -> 0 | _ -> 0)
    | EVar name ->
        emitLoadLocalInline emitter name
    | ESequence items ->
        match items with
        | [] -> emitPushBits jit emitter (int64 Js.Value.Tagged.jsUndefined)
        | _ ->
            let leading, last = items |> List.rev |> fun xs -> List.rev xs.Tail, xs.Head
            for item in leading do
                emitExpr jit emitter item
                emitDropInline emitter
            emitExpr jit emitter last
    | EThis
    | EGlobalThis ->
        emitPushGlobalThisInline emitter
    | EObject props ->
        emitThreadedCall emitter (getSemanticObjectWord jit)
        for (key, value) in props do
            match key with
            | Computed keyExpr -> emitExpr jit emitter keyExpr
            | _ -> emitPushBits jit emitter (propertyKeyBits key)
            emitExpr jit emitter value
            emitThreadedCall emitter (getSemanticObjectSetWord jit)
    | EArray items ->
        emitThreadedCall emitter (getSemanticArrayWord jit)
        for item in items do
            emitExpr jit emitter item
            emitThreadedCall emitter (getSemanticArrayPushWord jit)
    | EFunction _fn ->
        emitThreadedCall emitter (getSemanticFunctionWord jit)
        emitI32 emitter 0
    | ERead(baseExpr, key, _isOptional) ->
        emitExpr jit emitter baseExpr
        match key with
        | Named _ ->
            emitPushBits jit emitter (propertyKeyBits key)
            emitThreadedCall emitter (getSemanticNamedReadWord jit)
            emitI32 emitter (propertyKeyOperand key)
        | Computed keyExpr ->
            emitExpr jit emitter keyExpr
            emitThreadedCall emitter (getSemanticReadWord jit)
            emitI32 emitter (propertyKeyOperand key)
        | _ ->
            emitPushBits jit emitter (propertyKeyBits key)
            emitThreadedCall emitter (getSemanticReadWord jit)
            emitI32 emitter (propertyKeyOperand key)
    | EWrite(baseExpr, key, value, _isStrict) ->
        emitExpr jit emitter baseExpr
        match key with
        | Computed keyExpr -> emitExpr jit emitter keyExpr
        | _ -> emitPushBits jit emitter (propertyKeyBits key)
        emitExpr jit emitter value
        match key with
        | Named _ -> emitThreadedCall emitter (getSemanticNamedWriteWord jit)
        | _ -> emitThreadedCall emitter (getSemanticWriteWord jit)
        emitI32 emitter (propertyKeyOperand key)
    | EDelete(baseExpr, key) ->
        emitExpr jit emitter baseExpr
        match key with
        | Computed keyExpr -> emitExpr jit emitter keyExpr
        | _ -> emitPushBits jit emitter (int64 (Js.Value.Tagged.mkSmi (propertyKeyOperand key)))
        emitThreadedCall emitter (getSemanticUnaryWord jit)
        emitI32 emitter 6
    | ECall(target, thisArg, args, kind, _isOptional) ->
        emitExpr jit emitter target
        match thisArg with
        | Some thisExpr -> emitExpr jit emitter thisExpr
        | None -> emitPushBits jit emitter (int64 Js.Value.Tagged.jsUndefined)
        emitThreadedCall emitter (getSemanticArrayWord jit)
        for arg in args do
            emitExpr jit emitter arg
            emitThreadedCall emitter (getSemanticArrayPushWord jit)
        emitThreadedCall emitter (getSemanticCallWord jit)
        emitI32 emitter (args.Length ||| ((callKindOpcode kind) <<< 16))
    | EUnary(op, inner) ->
        emitExpr jit emitter inner
        match tryGetUnaryWordForOp jit op with
        | Some word -> emitThreadedCall emitter word
        | None ->
            emitThreadedCall emitter (getSemanticUnaryWord jit)
            emitI32 emitter (unaryOpcode op)
    | EBinary(op, a, b) ->
        emitExpr jit emitter a
        emitExpr jit emitter b
        match tryGetBinaryWordForOp jit op with
        | Some word -> emitThreadedCall emitter word
        | None ->
            emitThreadedCall emitter (getSemanticBinaryFallbackWord jit)
            emitI32 emitter (binaryOpcode op)
    | EConditional(cond, thn, els) ->
        emitExpr jit emitter cond
        let elsePatches = emitJumpIfFalseInline emitter
        emitExpr jit emitter thn
        let endPatch = emitJumpInline emitter
        let elsePos = emitter.Buffer.Position
        patchRel32Operands emitter elsePatches elsePos
        emitExpr jit emitter els
        patchRel32FromAfterOperand emitter endPatch emitter.Buffer.Position
    | EAssign(EVar name, value) ->
        emitExpr jit emitter value
        emitStoreLocalInline emitter name
        emitGlobalNamedStore jit emitter name
    | EAssign(lhs, value) ->
        emitExpr jit emitter lhs
        emitExpr jit emitter value
        emitThreadedCall emitter (getSemanticWriteWord jit)
        emitI32 emitter 0
    | EAwait inner
    | EYield(Some inner)
    | ETypeOf inner ->
        emitExpr jit emitter inner
        emitThreadedCall emitter (getUnaryBuiltinWord jit "typeof_to_str")
    | EYield None ->
        emitPushBits jit emitter (int64 Js.Value.Tagged.jsUndefined)
    | EInstanceOf(a, b) ->
        emitExpr jit emitter a
        emitExpr jit emitter b
        emitThreadedCall emitter (getBinaryBuiltinWord jit "js_instanceof" false)
    | EIn(a, b) ->
        emitExpr jit emitter a
        emitExpr jit emitter b
        emitThreadedCall emitter (getBinaryBuiltinWord jit "js_in" false)
    | _ ->
        emitUnsupported jit emitter

let rec private emitStmt (jit: JitCompiler) (emitter: ThreadedEmitter) (stmt: Stmt) =
    match stmt with
    | SExpr expr ->
        emitExpr jit emitter expr
        emitDropInline emitter
    | SBlock body ->
        for stmt in body do emitStmt jit emitter stmt
    | SVarDecl decls ->
        for decl in decls do
            match decl.Value with
            | Some value ->
                emitExpr jit emitter value
                emitStoreLocalInline emitter decl.Name
                emitGlobalNamedStore jit emitter decl.Name
                emitDropInline emitter
            | None ->
                emitPushBits jit emitter (int64 Js.Value.Tagged.jsUndefined)
                emitStoreLocalInline emitter decl.Name
                emitDropInline emitter
    | SFunctionDecl(name, fn) ->
        emitExpr jit emitter (EFunction fn)
        emitStoreLocalInline emitter name
        emitGlobalNamedStore jit emitter name
        emitDropInline emitter
    | SReturn value ->
        match value with
        | Some expr -> emitExpr jit emitter expr
        | None -> emitPushBits jit emitter (int64 Js.Value.Tagged.jsUndefined)
        emitDropInline emitter
    | SThrow expr ->
        emitExpr jit emitter expr
        emitThreadedCall emitter (getSemanticThrowWord jit)
        emitI32 emitter 0
        emitDropInline emitter
    | SIf(cond, thn, els) ->
        emitExpr jit emitter cond
        let elsePatches = emitJumpIfFalseInline emitter
        for stmt in thn do emitStmt jit emitter stmt
        let endPatch = emitJumpInline emitter
        let elsePos = emitter.Buffer.Position
        patchRel32Operands emitter elsePatches elsePos
        match els with
        | Some body -> for stmt in body do emitStmt jit emitter stmt
        | None -> ()
        patchRel32FromAfterOperand emitter endPatch emitter.Buffer.Position
    | SLoop(kind, init, cond, step, body) ->
        init |> Option.iter (emitStmt jit emitter)
        let loopPos = emitter.Buffer.Position
        let exitPatch =
            match cond with
            | Some condExpr ->
                emitExpr jit emitter condExpr
                Some(emitJumpIfFalseInline emitter)
            | None -> None
        for stmt in body do emitStmt jit emitter stmt
        step |> Option.iter (fun expr -> emitExpr jit emitter expr; emitDropInline emitter)
        let backPatch = emitJumpInline emitter
        patchRel32FromAfterOperand emitter backPatch loopPos
        exitPatch |> Option.iter (fun patches -> patchRel32Operands emitter patches emitter.Buffer.Position)
    | STry(body, catchClause, finallyBody) ->
        for stmt in body do emitStmt jit emitter stmt
        catchClause |> Option.iter (fun c -> for stmt in c.Body do emitStmt jit emitter stmt)
        finallyBody |> Option.iter (fun body -> for stmt in body do emitStmt jit emitter stmt)
    | SSwitch(expr, cases) ->
        emitExpr jit emitter expr
        emitDropInline emitter
        for case in cases do
            case.Test |> Option.iter (fun test -> emitExpr jit emitter test; emitDropInline emitter)
            for stmt in case.Body do emitStmt jit emitter stmt
    | SWith(expr, body) ->
        emitExpr jit emitter expr
        emitDropInline emitter
        for stmt in body do emitStmt jit emitter stmt
    | SLabel(_, body) ->
        for stmt in body do emitStmt jit emitter stmt
    | SBreak _
    | SContinue _
    | SExportNamed _ -> ()
    | SExportDefault expr ->
        emitExpr jit emitter expr
        emitDropInline emitter

let compileProgram (jit: JitCompiler) (program: Program) : CompileResult =
    let emitter = {
        Buffer = CodeBuffer(4096)
        Patches = ResizeArray()
        Locals = System.Collections.Generic.Dictionary<string, int32>()
        WordCount = 0
        UnsupportedCount = 0
        NextLocalDisp = 32
    }
    let stackBytes = 8192
    emitter.Buffer.Emit(X64.push Reg.RBP)
    emitter.Buffer.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    emitter.Buffer.Emit(X64.push Reg.R12)
    emitter.Buffer.Emit(X64.push Reg.R13)
    emitter.Buffer.Emit(X64.push Reg.R14)
    emitter.Buffer.Emit(X64.push Reg.R15)
    emitter.Buffer.Emit(movRegMemDisp8 Reg.R14 Reg.RDI 48y)
    emitter.Buffer.Emit(movRegMemDisp8 Reg.R12 Reg.RDI 0y)
    emitter.Buffer.Emit(X64.subImm32 Reg.RSP stackBytes)
    emitter.Buffer.Emit(X64.movRegReg Reg.R13 Reg.RSP)

    for stmt in program.Body do
        emitStmt jit emitter stmt

    emitPushBits jit emitter (int64 Js.Value.Tagged.jsUndefined)
    emitResultInline emitter

    emitter.Buffer.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitter.Buffer.Emit(X64.addImm32 Reg.RSP stackBytes)
    emitter.Buffer.Emit(X64.pop Reg.R15)
    emitter.Buffer.Emit(X64.pop Reg.R14)
    emitter.Buffer.Emit(X64.pop Reg.R13)
    emitter.Buffer.Emit(X64.pop Reg.R12)
    emitter.Buffer.Emit(X64.pop Reg.RBP)
    emitter.Buffer.Emit(X64.ret())
    {
        Code = emitter.Buffer.ToArray()
        AddrPatches = List.ofSeq emitter.Patches
        WordCount = emitter.WordCount
        UnsupportedCount = emitter.UnsupportedCount
    }
