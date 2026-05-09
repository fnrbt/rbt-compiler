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
    Layout: FunctionLayout
    ReturnPatches: ResizeArray<int>
    mutable WordCount: int
    mutable UnsupportedCount: int
    mutable NextLocalDisp: int32
    mutable ActiveExceptionHandlers: int
    mutable NextChildIndex: int
}

and private BindingRef =
    | StackLocal
    | LocalEnv of slot: int
    | ParentEnv of depth: int * slot: int
    | Global

and private FunctionLayout = {
    Id: int
    Locals: Set<string>
    CapturedLocals: Set<string>
    EnvSlots: System.Collections.Generic.Dictionary<string, int>
    Bindings: System.Collections.Generic.Dictionary<string, BindingRef>
    Children: FunctionLayout array
    NeedsEnv: bool
}

let private propertyNameOffsetCache = System.Collections.Generic.Dictionary<string, int64>(StringComparer.Ordinal)
let private builtinAddrCache = System.Collections.Generic.Dictionary<string, int64>(StringComparer.Ordinal)
let private binaryWordAddrCache = System.Collections.Generic.Dictionary<string * bool, int64>()
let private unaryWordAddrCache = System.Collections.Generic.Dictionary<string, int64>(StringComparer.Ordinal)

let private contextSize = Js.Runtime.Context.ContextSize
let private globalThisDisp = int32 (Js.Runtime.Context.ContextOffsets.GlobalThis - int64 contextSize)
let private allocPtrDisp = int32 (Js.Runtime.Context.ContextOffsets.AllocPtr - int64 contextSize)
let private exceptionValueDisp = int32 (Js.Runtime.Context.ContextOffsets.ExceptionValue - int64 contextSize)
let private entryRBPDisp = int32 (Js.Runtime.Context.ContextOffsets.EntryRBP - int64 contextSize)
let private exceptionHandlerChainDisp = int32 (Js.Runtime.Context.ContextOffsets.ExceptionHandlerChain - int64 contextSize)
let private gcRootSpillBaseDisp = int32 (Js.Runtime.Context.ContextOffsets.GcRootSpillBase - int64 contextSize)
let private gcRootSpillCountDisp = int32 (Js.Runtime.Context.ContextOffsets.GcRootSpillCount - int64 contextSize)
let private accessorGetterFnDisp = int32 (Js.Runtime.Context.ContextOffsets.AccessorGetterFn - int64 contextSize)
let private accessorSetterValueDisp = int32 (Js.Runtime.Context.ContextOffsets.AccessorSetterValue - int64 contextSize)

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
let mutable private wordGlobalBindingReadAddr = 0L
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

let private patchRel32 (buf: CodeBuffer) (operandPos: int) (targetPos: int) =
    buf.PatchInt32(operandPos, targetPos - (operandPos + 4))

let private emitLeaRipRel32Placeholder (buf: CodeBuffer) (dst: Reg) =
    let rex = 0x48uy ||| (if int dst >= 8 then 0x04uy else 0uy)
    let modrm = byte (0x05 ||| (((int dst) &&& 7) <<< 3))
    buf.Emit([| rex; 0x8Duy; modrm; 0uy; 0uy; 0uy; 0uy |])
    buf.Position - 4

let private localDisp (emitter: ThreadedEmitter) name =
    match emitter.Locals.TryGetValue name with
    | true, disp -> disp
    | false, _ ->
        emitter.NextLocalDisp <- emitter.NextLocalDisp + 8
        let disp = -emitter.NextLocalDisp
        emitter.Locals.[name] <- disp
        disp

let private align8 value = (value + 7) &&& ~~~7

let private envFrameDisp = -40

let rec private exprRefs (expr: Expr) =
    seq {
        match expr with
        | EVar name -> yield name
        | EObject props ->
            for _, value in props do yield! exprRefs value
        | EArray items
        | ESequence items ->
            for item in items do yield! exprRefs item
        | EFunction _ -> ()
        | ERead(baseExpr, Computed key, _)
        | EDelete(baseExpr, Computed key) ->
            yield! exprRefs baseExpr
            yield! exprRefs key
        | ERead(baseExpr, _, _)
        | EDelete(baseExpr, _) -> yield! exprRefs baseExpr
        | EWrite(baseExpr, Computed key, value, _) ->
            yield! exprRefs baseExpr
            yield! exprRefs key
            yield! exprRefs value
        | EWrite(baseExpr, _, value, _) ->
            yield! exprRefs baseExpr
            yield! exprRefs value
        | ECall(target, thisArg, args, _, _) ->
            yield! exprRefs target
            match thisArg with Some thisExpr -> yield! exprRefs thisExpr | None -> ()
            for arg in args do yield! exprRefs arg
        | EAwait inner
        | EYield(Some inner)
        | EUnary(_, inner)
        | ETypeOf inner -> yield! exprRefs inner
        | EBinary(_, a, b)
        | EAssign(a, b)
        | EInstanceOf(a, b)
        | EIn(a, b) ->
            yield! exprRefs a
            yield! exprRefs b
        | EConditional(cond, thn, els) ->
            yield! exprRefs cond
            yield! exprRefs thn
            yield! exprRefs els
        | ELiteral _
        | EThis
        | EGlobalThis
        | EYield None -> ()
    }

let rec private stmtRefs (stmt: Stmt) =
    seq {
        match stmt with
        | SExpr expr
        | SThrow expr
        | SExportDefault expr -> yield! exprRefs expr
        | SReturn value ->
            match value with
            | Some expr -> yield! exprRefs expr
            | None -> ()
        | SBlock body
        | SLabel(_, body)
        | SWith(_, body) -> for stmt in body do yield! stmtRefs stmt
        | SVarDecl decls ->
            for decl in decls do
                match decl.Value with Some expr -> yield! exprRefs expr | None -> ()
        | SFunctionDecl(_, _) -> ()
        | SIf(cond, thn, els) ->
            yield! exprRefs cond
            for stmt in thn do yield! stmtRefs stmt
            match els with
            | Some body -> for stmt in body do yield! stmtRefs stmt
            | None -> ()
        | STry(body, catchClause, finallyBody) ->
            for stmt in body do yield! stmtRefs stmt
            match catchClause with
            | Some c -> for stmt in c.Body do yield! stmtRefs stmt
            | None -> ()
            match finallyBody with
            | Some body -> for stmt in body do yield! stmtRefs stmt
            | None -> ()
        | SSwitch(expr, cases) ->
            yield! exprRefs expr
            for case in cases do
                match case.Test with
                | Some test -> yield! exprRefs test
                | None -> ()
                for stmt in case.Body do yield! stmtRefs stmt
        | SLoop(_, init, cond, step, body) ->
            match init with
            | Some stmt -> yield! stmtRefs stmt
            | None -> ()
            match cond with
            | Some expr -> yield! exprRefs expr
            | None -> ()
            match step with
            | Some expr -> yield! exprRefs expr
            | None -> ()
            for stmt in body do yield! stmtRefs stmt
        | SBreak _
        | SContinue _
        | SExportNamed _ -> ()
    }

let rec private stmtDecls (stmt: Stmt) =
    seq {
        match stmt with
        | SVarDecl decls ->
            for decl in decls do yield decl.Name
        | SFunctionDecl(name, _) -> yield name
        | SBlock body
        | SLabel(_, body)
        | SWith(_, body) -> for stmt in body do yield! stmtDecls stmt
        | SIf(_, thn, els) ->
            for stmt in thn do yield! stmtDecls stmt
            match els with
            | Some body -> for stmt in body do yield! stmtDecls stmt
            | None -> ()
        | STry(body, catchClause, finallyBody) ->
            for stmt in body do yield! stmtDecls stmt
            match catchClause with
            | Some c ->
                match c.Binding with
                | Some name -> yield name
                | None -> ()
                for stmt in c.Body do yield! stmtDecls stmt
            | None -> ()
            match finallyBody with
            | Some body -> for stmt in body do yield! stmtDecls stmt
            | None -> ()
        | SSwitch(_, cases) ->
            for case in cases do
                for stmt in case.Body do yield! stmtDecls stmt
        | SLoop(_, init, _, _, body) ->
            match init with
            | Some stmt -> yield! stmtDecls stmt
            | None -> ()
            for stmt in body do yield! stmtDecls stmt
        | _ -> ()
    }

let private localNamesOfFunc (fn: FuncDef) =
    seq {
        yield! fn.Parameters
        match fn.RestParameter with Some name -> yield name | None -> ()
        for stmt in fn.Body do yield! stmtDecls stmt
    }
    |> Set.ofSeq

let private referencedNamesOfFunc (fn: FuncDef) =
    fn.Body |> Seq.collect stmtRefs |> Set.ofSeq

let rec private exprChildren (expr: Expr) =
    seq {
        match expr with
        | EFunction fn -> yield fn
        | EObject props -> for _, value in props do yield! exprChildren value
        | EArray items
        | ESequence items -> for item in items do yield! exprChildren item
        | ERead(baseExpr, Computed key, _)
        | EDelete(baseExpr, Computed key) ->
            yield! exprChildren baseExpr
            yield! exprChildren key
        | ERead(baseExpr, _, _)
        | EDelete(baseExpr, _) -> yield! exprChildren baseExpr
        | EWrite(baseExpr, Computed key, value, _) ->
            yield! exprChildren baseExpr
            yield! exprChildren key
            yield! exprChildren value
        | EWrite(baseExpr, _, value, _) ->
            yield! exprChildren baseExpr
            yield! exprChildren value
        | ECall(target, thisArg, args, _, _) ->
            yield! exprChildren target
            match thisArg with Some thisExpr -> yield! exprChildren thisExpr | None -> ()
            for arg in args do yield! exprChildren arg
        | EAwait inner
        | EYield(Some inner)
        | EUnary(_, inner)
        | ETypeOf inner -> yield! exprChildren inner
        | EBinary(_, a, b)
        | EAssign(a, b)
        | EInstanceOf(a, b)
        | EIn(a, b) ->
            yield! exprChildren a
            yield! exprChildren b
        | EConditional(cond, thn, els) ->
            yield! exprChildren cond
            yield! exprChildren thn
            yield! exprChildren els
        | ELiteral _
        | EVar _
        | EThis
        | EGlobalThis
        | EYield None -> ()
    }

let rec private stmtChildren (stmt: Stmt) =
    seq {
        match stmt with
        | SExpr expr
        | SThrow expr
        | SExportDefault expr -> yield! exprChildren expr
        | SReturn value ->
            match value with
            | Some expr -> yield! exprChildren expr
            | None -> ()
        | SBlock body
        | SLabel(_, body)
        | SWith(_, body) -> for stmt in body do yield! stmtChildren stmt
        | SVarDecl decls ->
            for decl in decls do
                match decl.Value with
                | Some expr -> yield! exprChildren expr
                | None -> ()
        | SFunctionDecl(_, fn) -> yield fn
        | SIf(cond, thn, els) ->
            yield! exprChildren cond
            for stmt in thn do yield! stmtChildren stmt
            match els with
            | Some body -> for stmt in body do yield! stmtChildren stmt
            | None -> ()
        | STry(body, catchClause, finallyBody) ->
            for stmt in body do yield! stmtChildren stmt
            match catchClause with
            | Some c -> for stmt in c.Body do yield! stmtChildren stmt
            | None -> ()
            match finallyBody with
            | Some body -> for stmt in body do yield! stmtChildren stmt
            | None -> ()
        | SSwitch(expr, cases) ->
            yield! exprChildren expr
            for case in cases do
                match case.Test with
                | Some test -> yield! exprChildren test
                | None -> ()
                for stmt in case.Body do yield! stmtChildren stmt
        | SLoop(_, init, cond, step, body) ->
            match init with
            | Some stmt -> yield! stmtChildren stmt
            | None -> ()
            match cond with
            | Some expr -> yield! exprChildren expr
            | None -> ()
            match step with
            | Some expr -> yield! exprChildren expr
            | None -> ()
            for stmt in body do yield! stmtChildren stmt
        | SBreak _
        | SContinue _
        | SExportNamed _ -> ()
    }

type private RawFunctionLayout = {
    Id: int
    Locals: Set<string>
    DirectRefs: Set<string>
    UpwardRefs: Set<string>
    CapturedLocals: Set<string>
    Children: RawFunctionLayout array
}

let private analyzeFunctionTree (nextId: int ref) (locals: Set<string>) (body: Stmt list) =
    let rec analyze locals body =
        let id = nextId.Value
        nextId.Value <- nextId.Value + 1
        let directRefs = body |> Seq.collect stmtRefs |> Set.ofSeq
        let children = body |> Seq.collect stmtChildren |> Seq.map (fun fn -> analyze (localNamesOfFunc fn) fn.Body) |> Seq.toArray
        let childUpward = children |> Seq.fold (fun acc child -> Set.union acc child.UpwardRefs) Set.empty
        let capturedLocals = Set.intersect locals childUpward
        let upwardRefs = Set.union (Set.difference directRefs locals) (Set.difference childUpward locals)
        {
            Id = id
            Locals = locals
            DirectRefs = directRefs
            UpwardRefs = upwardRefs
            CapturedLocals = capturedLocals
            Children = children
        }
    analyze locals body

let private buildFunctionLayouts rootRaw =
    let rec build (ancestors: System.Collections.Generic.Dictionary<string, int> list) (raw: RawFunctionLayout) =
        let envSlots = System.Collections.Generic.Dictionary<string, int>(StringComparer.Ordinal)
        raw.CapturedLocals |> Seq.iteri (fun i name -> envSlots.[name] <- i)
        let resolve name =
            if Set.contains name raw.Locals then
                match envSlots.TryGetValue name with
                | true, slot -> LocalEnv slot
                | false, _ -> StackLocal
            else
                let rec find depth (envs: System.Collections.Generic.Dictionary<string, int> list) =
                    match envs with
                    | [] -> Global
                    | env :: rest ->
                        match env.TryGetValue name with
                        | true, slot -> ParentEnv(depth, slot)
                        | false, _ -> find (depth + 1) rest
                let firstParentDepth = if raw.CapturedLocals.Count > 0 then 1 else 0
                find firstParentDepth ancestors
        let bindings = System.Collections.Generic.Dictionary<string, BindingRef>(StringComparer.Ordinal)
        raw.DirectRefs |> Seq.iter (fun name -> bindings.[name] <- resolve name)
        let childAncestors = envSlots :: ancestors
        let children = raw.Children |> Array.map (build childAncestors)
        {
            Id = raw.Id
            Locals = raw.Locals
            CapturedLocals = raw.CapturedLocals
            EnvSlots = envSlots
            Bindings = bindings
            Children = children
            NeedsEnv = envSlots.Count > 0
        }
    build [] rootRaw

let private analyzeProgram (program: Program) =
    let nextId = ref 0
    let rootLocals = program.Body |> Seq.collect stmtDecls |> Set.ofSeq
    let raw = analyzeFunctionTree nextId rootLocals program.Body
    buildFunctionLayouts raw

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
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitRawCall buf (getBuiltinAddr "blv3_named_get")
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 16)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    buf.Emit(X64.addImm32 Reg.R13 8)
    buf.Emit(X64.ret())
    int64 (jit.WriteCode(buf.ToArray()))

let private emitThrowValueInRaxForWord (buf: CodeBuffer) =
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(movRegMemDisp32 Reg.RDX Reg.R14 exceptionHandlerChainDisp)
    buf.Emit(X64.testRegReg Reg.RDX Reg.RDX)
    buf.Emit(X64.jeRel32 0)
    let jeUncaughtPatch = buf.Position - 4
    buf.Emit(movRegMemDisp8 Reg.R8 Reg.RDX 8y)
    buf.Emit(movRegMem Reg.R9 Reg.RDX)
    buf.Emit(movMemDisp32Reg Reg.R14 exceptionHandlerChainDisp Reg.R9)
    buf.Emit(movRegMemDisp8 Reg.R9 Reg.RDX 24y)
    buf.Emit(movMemDisp32Reg Reg.R14 gcRootSpillBaseDisp Reg.R9)
    buf.Emit(X64.testRegReg Reg.R9 Reg.R9)
    let jeNoRootFramePatch = buf.Position
    buf.Emit(X64.jeRel32 0)
    buf.Emit(movRegMemDisp8 Reg.R9 Reg.R9 8y)
    let jmpRootCountDonePatch = buf.Position
    buf.Emit(X64.jmpRel32 0)
    let noRootFramePos = buf.Position
    patchRel32 buf (jeNoRootFramePatch + 2) noRootFramePos
    buf.Emit(X64.xorRegReg Reg.R9 Reg.R9)
    let rootCountDonePos = buf.Position
    patchRel32 buf (jmpRootCountDonePatch + 1) rootCountDonePos
    buf.Emit(movMemDisp32Reg Reg.R14 gcRootSpillCountDisp Reg.R9)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(movRegMemDisp8 Reg.RBP Reg.RDX 16y)
    buf.Emit(movRegMemDisp8 Reg.R13 Reg.RDX 32y)
    buf.Emit(movRegMemDisp8 Reg.R14 Reg.RDX 40y)
    buf.Emit(movRegMemDisp8 Reg.R15 Reg.RDX 48y)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RDX)
    buf.Emit(jmpReg Reg.R8)
    let uncaughtPos = buf.Position
    patchRel32 buf jeUncaughtPatch uncaughtPos
    buf.Emit(movMemDisp32Reg Reg.R14 exceptionValueDisp Reg.RAX)
    buf.Emit(movRegMemDisp32 Reg.RDI Reg.R14 entryRBPDisp)
    buf.Emit(X64.testRegReg Reg.RDI Reg.RDI)
    buf.Emit(X64.jeRel32 0)
    let jeFallbackPatch = buf.Position - 4
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(movRegMemDisp8 Reg.R15 Reg.RDI -32y)
    buf.Emit(movRegMemDisp8 Reg.R14 Reg.RDI -24y)
    buf.Emit(movRegMemDisp8 Reg.R13 Reg.RDI -16y)
    buf.Emit(movRegMemDisp8 Reg.R12 Reg.RDI -8y)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RDI)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret())
    let fallbackPos = buf.Position
    patchRel32 buf jeFallbackPatch fallbackPos
    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
    buf.Emit(X64.ret())

let private compileGlobalBindingReadWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    let referenceErrorObjBits = getPropertyNameOffset "referenceErrorObj"
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(movsxdRegMem Reg.RDX Reg.R10)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.push Reg.R10)

    buf.Emit(mov32RegMemDisp32 Reg.RDI Reg.R14 globalThisDisp)
    buf.Emit(X64.movRegReg Reg.RSI Reg.RDX)
    buf.Emit(X64.movRegReg Reg.RAX Reg.RDX)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(X64.push Reg.RDX)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitRawCall buf (getBuiltinAddr "blv3_named_get")
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 16)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(X64.pop Reg.RDX)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(X64.cmpImm32 Reg.RAX (int32 Js.Value.Tagged.jsUndefined))
    buf.Emit(X64.jneRel32 0)
    let jneHasValuePatch = buf.Position - 4

    buf.Emit(mov32RegMemDisp32 Reg.RDI Reg.R14 globalThisDisp)
    buf.Emit(X64.movImm64 Reg.RSI (uint64 referenceErrorObjBits))
    buf.Emit(X64.movImm64 Reg.RAX (uint64 referenceErrorObjBits))
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(X64.push Reg.R13)
    buf.Emit(X64.push Reg.RSI)
    buf.Emit(X64.push Reg.RDI)
    emitRawCall buf (getBuiltinAddr "blv3_named_get")
    buf.Emit(X64.truncate32 Reg.RAX)
    buf.Emit(X64.addImm32 Reg.RSP 16)
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    emitThrowValueInRaxForWord buf

    let hasValuePos = buf.Position
    patchRel32 buf jneHasValuePatch hasValuePos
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
    buf.Emit(movMemDisp32Reg Reg.R14 accessorGetterFnDisp Reg.RDI)
    buf.Emit(movMemDisp32Reg Reg.R14 accessorSetterValueDisp Reg.RSI)
    buf.Emit(X64.push Reg.R13)
    emitRawCall buf (getBuiltinAddr "method_arr_push_ctx")
    buf.Emit(X64.pop Reg.R13)
    buf.Emit(movRegMemDisp32 Reg.RAX Reg.R14 accessorGetterFnDisp)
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

let private compileThrowWord (jit: JitCompiler) =
    let buf = CodeBuffer()
    buf.Emit(X64.pop Reg.R10)
    buf.Emit(X64.addImm32 Reg.R10 4)
    buf.Emit(X64.push Reg.R10)
    buf.Emit(X64.subImm32 Reg.R13 8)
    buf.Emit(movRegMemDisp8 Reg.RAX Reg.R13 0y)
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(movRegMemDisp32 Reg.RDX Reg.R14 exceptionHandlerChainDisp)
    buf.Emit(X64.testRegReg Reg.RDX Reg.RDX)
    buf.Emit(X64.jeRel32 0)
    let jeUncaughtPatch = buf.Position - 4
    buf.Emit(movRegMemDisp8 Reg.R8 Reg.RDX 8y)
    buf.Emit(movRegMem Reg.R9 Reg.RDX)
    buf.Emit(movMemDisp32Reg Reg.R14 exceptionHandlerChainDisp Reg.R9)
    buf.Emit(movRegMemDisp8 Reg.R9 Reg.RDX 24y)
    buf.Emit(movMemDisp32Reg Reg.R14 gcRootSpillBaseDisp Reg.R9)
    buf.Emit(X64.testRegReg Reg.R9 Reg.R9)
    let jeNoRootFramePatch = buf.Position
    buf.Emit(X64.jeRel32 0)
    buf.Emit(movRegMemDisp8 Reg.R9 Reg.R9 8y)
    let jmpRootCountDonePatch = buf.Position
    buf.Emit(X64.jmpRel32 0)
    let noRootFramePos = buf.Position
    patchRel32 buf (jeNoRootFramePatch + 2) noRootFramePos
    buf.Emit(X64.xorRegReg Reg.R9 Reg.R9)
    let rootCountDonePos = buf.Position
    patchRel32 buf (jmpRootCountDonePatch + 1) rootCountDonePos
    buf.Emit(movMemDisp32Reg Reg.R14 gcRootSpillCountDisp Reg.R9)
    buf.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    buf.Emit(movRegMemDisp8 Reg.RBP Reg.RDX 16y)
    buf.Emit(movRegMemDisp8 Reg.R13 Reg.RDX 32y)
    buf.Emit(movRegMemDisp8 Reg.R14 Reg.RDX 40y)
    buf.Emit(movRegMemDisp8 Reg.R15 Reg.RDX 48y)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RDX)
    buf.Emit(jmpReg Reg.R8)
    let uncaughtPos = buf.Position
    patchRel32 buf jeUncaughtPatch uncaughtPos
    buf.Emit(movMemDisp32Reg Reg.R14 exceptionValueDisp Reg.RAX)
    buf.Emit(movRegMemDisp32 Reg.RDI Reg.R14 entryRBPDisp)
    buf.Emit(X64.testRegReg Reg.RDI Reg.RDI)
    buf.Emit(X64.jeRel32 0)
    let jeFallbackPatch = buf.Position - 4
    buf.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    buf.Emit(movRegMemDisp8 Reg.R15 Reg.RDI -32y)
    buf.Emit(movRegMemDisp8 Reg.R14 Reg.RDI -24y)
    buf.Emit(movRegMemDisp8 Reg.R13 Reg.RDI -16y)
    buf.Emit(movRegMemDisp8 Reg.R12 Reg.RDI -8y)
    buf.Emit(X64.movRegReg Reg.RSP Reg.RDI)
    buf.Emit(X64.pop Reg.RBP)
    buf.Emit(X64.ret())
    let fallbackPos = buf.Position
    patchRel32 buf jeFallbackPatch fallbackPos
    buf.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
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

let private getGlobalBindingReadWord jit =
    if wordGlobalBindingReadAddr = 0L then wordGlobalBindingReadAddr <- compileGlobalBindingReadWord jit
    wordGlobalBindingReadAddr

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
    if wordSemanticThrowAddr = 0L then wordSemanticThrowAddr <- compileThrowWord jit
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

let private bindingRef emitter name =
    match emitter.Layout.Bindings.TryGetValue name with
    | true, binding -> binding
    | false, _ ->
        match emitter.Layout.EnvSlots.TryGetValue name with
        | true, slot -> LocalEnv slot
        | false, _ -> if Set.contains name emitter.Layout.Locals then StackLocal else Global

let private emitLoadEnvToRDX emitter depth =
    emitter.Buffer.Emit(mov32RegMemDisp32 Reg.RDX Reg.RBP envFrameDisp)
    for _ = 1 to depth do
        emitter.Buffer.Emit(X64.addRegReg Reg.RDX Reg.R14)
        emitter.Buffer.Emit(mov32RegMemDisp32 Reg.RDX Reg.RDX 4)

let private emitLoadBindingToRax emitter name =
    match bindingRef emitter name with
    | StackLocal ->
        let disp = localDisp emitter name
        emitter.Buffer.Emit(movRegMemDisp32 Reg.RAX Reg.RBP disp)
    | LocalEnv slot ->
        emitter.Buffer.Emit(mov32RegMemDisp32 Reg.RDX Reg.RBP envFrameDisp)
        emitter.Buffer.Emit(X64.addRegReg Reg.RDX Reg.R14)
        emitter.Buffer.Emit(movRegMemDisp32 Reg.RAX Reg.RDX (8 + slot * 4))
    | ParentEnv(depth, slot) ->
        emitLoadEnvToRDX emitter depth
        emitter.Buffer.Emit(X64.addRegReg Reg.RDX Reg.R14)
        emitter.Buffer.Emit(movRegMemDisp32 Reg.RAX Reg.RDX (8 + slot * 4))
    | Global ->
        emitter.Buffer.Emit(mov32RegMemDisp32 Reg.RAX Reg.R14 globalThisDisp)

let private emitStoreRaxToBinding emitter name =
    match bindingRef emitter name with
    | StackLocal ->
        let disp = localDisp emitter name
        emitter.Buffer.Emit(movMemDisp32Reg Reg.RBP disp Reg.RAX)
    | LocalEnv slot ->
        emitter.Buffer.Emit(mov32RegMemDisp32 Reg.RDX Reg.RBP envFrameDisp)
        emitter.Buffer.Emit(X64.addRegReg Reg.RDX Reg.R14)
        emitter.Buffer.Emit(movMemDisp32Reg Reg.RDX (8 + slot * 4) Reg.RAX)
    | ParentEnv(depth, slot) ->
        emitLoadEnvToRDX emitter depth
        emitter.Buffer.Emit(X64.addRegReg Reg.RDX Reg.R14)
        emitter.Buffer.Emit(movMemDisp32Reg Reg.RDX (8 + slot * 4) Reg.RAX)
    | Global -> ()

let private emitLoadLocalInline emitter name =
    emitLoadBindingToRax emitter name
    emitter.Buffer.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    emitter.Buffer.Emit(X64.addImm32 Reg.R13 8)

let private emitLoadNameInline jit emitter name =
    match bindingRef emitter name with
    | StackLocal
    | LocalEnv _
    | ParentEnv _ ->
        emitLoadBindingToRax emitter name
        emitter.Buffer.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
        emitter.Buffer.Emit(X64.addImm32 Reg.R13 8)
    | Global ->
        emitThreadedCall emitter (getGlobalBindingReadWord jit)
        emitI32 emitter (int32 (getPropertyNameOffset name))

let private emitPushGlobalThisInline emitter =
    emitter.Buffer.Emit(mov32RegMemDisp32 Reg.RAX Reg.R14 globalThisDisp)
    emitter.Buffer.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    emitter.Buffer.Emit(X64.addImm32 Reg.R13 8)

let private emitPushFunctionObjectInline emitter funcIdx nameBits =
    let funcIdxSmiBits = int64 ((funcIdx <<< 3) ||| 1)
    let slotCount = 4
    let objectSize = 24
    emitter.Buffer.Emit(X64.movRegReg Reg.RAX Reg.R12)
    emitter.Buffer.Emit(subRegReg Reg.RAX Reg.R14)
    emitter.Buffer.Emit(X64.movImm64 Reg.RCX (uint64 (3L ||| (0x42L <<< 8) ||| (int64 slotCount <<< 16))))
    emitter.Buffer.Emit(movMemDisp32Reg32 Reg.R12 0 Reg.RCX)
    emitter.Buffer.Emit(X64.movImm64 Reg.RCX (uint64 funcIdxSmiBits))
    emitter.Buffer.Emit(movMemDisp32Reg32 Reg.R12 4 Reg.RCX)
    emitter.Buffer.Emit(X64.movImm64 Reg.RCX (uint64 Js.Value.Tagged.jsUndefined))
    emitter.Buffer.Emit(movMemDisp32Reg32 Reg.R12 8 Reg.RCX)
    emitter.Buffer.Emit(movRegMemDisp32 Reg.RCX Reg.RBP envFrameDisp)
    emitter.Buffer.Emit(movMemDisp32Reg32 Reg.R12 12 Reg.RCX)
    emitter.Buffer.Emit(X64.movImm64 Reg.RCX (uint64 nameBits))
    emitter.Buffer.Emit(movMemDisp32Reg32 Reg.R12 16 Reg.RCX)
    emitter.Buffer.Emit(X64.addImm32 Reg.R12 objectSize)
    emitter.Buffer.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitter.Buffer.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
    emitter.Buffer.Emit(X64.addImm32 Reg.R13 8)

let private emitStoreLocalInline emitter name =
    emitter.Buffer.Emit(movRegMemDisp8 Reg.RAX Reg.R13 -8y)
    emitStoreRaxToBinding emitter name

let private emitAllocateEnvInline emitter =
    let slotCount = emitter.Layout.EnvSlots.Count
    if slotCount > 0 then
        let objectSlots = 1 + slotCount
        let objectSize = align8 (8 + slotCount * 4)
        emitter.Buffer.Emit(X64.movRegReg Reg.RAX Reg.R12)
        emitter.Buffer.Emit(subRegReg Reg.RAX Reg.R14)
        emitter.Buffer.Emit(X64.movImm64 Reg.RCX (uint64 (2L ||| (0x42L <<< 8) ||| (int64 objectSlots <<< 16))))
        emitter.Buffer.Emit(movMemDisp32Reg32 Reg.R12 0 Reg.RCX)
        emitter.Buffer.Emit(movRegMemDisp32 Reg.RCX Reg.RBP envFrameDisp)
        emitter.Buffer.Emit(movMemDisp32Reg32 Reg.R12 4 Reg.RCX)
        for i = 0 to slotCount - 1 do
            emitter.Buffer.Emit(X64.movImm64 Reg.RCX (uint64 Js.Value.Tagged.jsUndefined))
            emitter.Buffer.Emit(movMemDisp32Reg32 Reg.R12 (8 + i * 4) Reg.RCX)
        emitter.Buffer.Emit(X64.addImm32 Reg.R12 objectSize)
        emitter.Buffer.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
        emitter.Buffer.Emit(movMemDisp32Reg Reg.RBP envFrameDisp Reg.RAX)

let private emitCreateEmptyArrayToRaxInline emitter =
    emitter.Buffer.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitter.Buffer.Emit(X64.push Reg.R13)
    emitRawCall emitter.Buffer (getBuiltinAddr "emptyArray")
    emitter.Buffer.Emit(X64.truncate32 Reg.RAX)
    emitter.Buffer.Emit(X64.pop Reg.R13)
    emitter.Buffer.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)

let private emitInitializeRestParameterInline emitter fixedArgCount restName =
    emitCreateEmptyArrayToRaxInline emitter
    emitStoreRaxToBinding emitter restName
    emitter.Buffer.Emit(X64.movImm64 Reg.RCX (uint64 fixedArgCount))
    let loopPos = emitter.Buffer.Position
    emitter.Buffer.Emit(movRegMemDisp8 Reg.RAX Reg.RBP 24y)
    emitter.Buffer.Emit(X64.subImm32 Reg.RAX 1)
    emitter.Buffer.Emit(X64.cmpRegReg Reg.RAX Reg.RCX)
    emitter.Buffer.Emit(X64.jleRel32 0)
    let donePatch = emitter.Buffer.Position - 4
    emitter.Buffer.Emit(X64.movRegReg Reg.R9 Reg.RCX)
    emitter.Buffer.Emit(X64.shlImm Reg.R9 3)
    emitter.Buffer.Emit(X64.addRegReg Reg.R9 Reg.RBP)
    emitter.Buffer.Emit(X64.addImm32 Reg.R9 40)
    emitter.Buffer.Emit(movRegMem Reg.RSI Reg.R9)
    emitLoadBindingToRax emitter restName
    emitter.Buffer.Emit(X64.movRegReg Reg.RDI Reg.RAX)
    emitter.Buffer.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitter.Buffer.Emit(movMemDisp32Reg Reg.R14 accessorGetterFnDisp Reg.RDI)
    emitter.Buffer.Emit(movMemDisp32Reg Reg.R14 accessorSetterValueDisp Reg.RSI)
    emitter.Buffer.Emit(X64.push Reg.RCX)
    emitter.Buffer.Emit(X64.push Reg.R13)
    emitRawCall emitter.Buffer (getBuiltinAddr "method_arr_push_ctx")
    emitter.Buffer.Emit(movRegMemDisp32 Reg.RAX Reg.R14 accessorGetterFnDisp)
    emitter.Buffer.Emit(X64.pop Reg.R13)
    emitter.Buffer.Emit(X64.pop Reg.RCX)
    emitter.Buffer.Emit(movRegMemDisp32 Reg.R12 Reg.R14 allocPtrDisp)
    emitStoreRaxToBinding emitter restName
    emitter.Buffer.Emit(X64.addImm32 Reg.RCX 1)
    let backPatch = emitter.Buffer.Position
    emitter.Buffer.Emit(X64.jmpRel32 0)
    let backPatchOperand = backPatch + 1
    patchRel32FromAfterOperand emitter backPatchOperand loopPos
    patchRel32 emitter.Buffer donePatch emitter.Buffer.Position

let private emitPushExceptionHandlerInline emitter =
    emitter.Buffer.Emit(movRegMemDisp32 Reg.RDX Reg.R14 exceptionHandlerChainDisp)
    emitter.Buffer.Emit(X64.subImm32 Reg.RSP 56)
    emitter.Buffer.Emit(movMemReg Reg.RSP Reg.RDX)
    let catchTargetPatch = emitLeaRipRel32Placeholder emitter.Buffer Reg.RDX
    emitter.Buffer.Emit(movMemDisp8Reg Reg.RSP 8y Reg.RDX)
    emitter.Buffer.Emit(movMemDisp8Reg Reg.RSP 16y Reg.RBP)
    emitter.Buffer.Emit(movRegMemDisp32 Reg.RDX Reg.R14 gcRootSpillBaseDisp)
    emitter.Buffer.Emit(movMemDisp8Reg Reg.RSP 24y Reg.RDX)
    emitter.Buffer.Emit(movMemDisp8Reg Reg.RSP 32y Reg.R13)
    emitter.Buffer.Emit(movMemDisp8Reg Reg.RSP 40y Reg.R14)
    emitter.Buffer.Emit(movMemDisp8Reg Reg.RSP 48y Reg.R15)
    emitter.Buffer.Emit(movMemDisp32Reg Reg.R14 exceptionHandlerChainDisp Reg.RSP)
    catchTargetPatch

let private emitPopExceptionHandlerInline emitter =
    emitter.Buffer.Emit(movRegMem Reg.RDX Reg.RSP)
    emitter.Buffer.Emit(movMemDisp32Reg Reg.R14 exceptionHandlerChainDisp Reg.RDX)
    emitter.Buffer.Emit(X64.addImm32 Reg.RSP 56)

let private emitPopActiveExceptionHandlersInline emitter =
    for _ = 1 to emitter.ActiveExceptionHandlers do
        emitPopExceptionHandlerInline emitter

let private emitGlobalNamedStore jit emitter name =
    emitThreadedCall emitter (getSemanticGlobalNamedWriteWord jit)
    emitI32 emitter (int32 (getPropertyNameOffset name))

let private emitGlobalNamedStoreIfNeeded jit emitter name =
    match bindingRef emitter name with
    | Global -> emitGlobalNamedStore jit emitter name
    | _ when emitter.Layout.Id = 0 -> emitGlobalNamedStore jit emitter name
    | _ -> ()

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

let rec private compileFunctionBody (jit: JitCompiler) (fn: FuncDef) (layout: FunctionLayout) =
    let emitter = {
        Buffer = CodeBuffer(1024)
        Patches = ResizeArray()
        Locals = System.Collections.Generic.Dictionary<string, int32>()
        Layout = layout
        ReturnPatches = ResizeArray()
        WordCount = 0
        UnsupportedCount = 0
        NextLocalDisp = 40
        ActiveExceptionHandlers = 0
        NextChildIndex = 0
    }
    let stackBytes = 8192
    emitter.Buffer.Emit(X64.push Reg.RBP)
    emitter.Buffer.Emit(X64.movRegReg Reg.RBP Reg.RSP)
    emitter.Buffer.Emit(X64.push Reg.R12)
    emitter.Buffer.Emit(X64.push Reg.R13)
    emitter.Buffer.Emit(X64.push Reg.R14)
    emitter.Buffer.Emit(X64.push Reg.R15)
    emitter.Buffer.Emit(X64.subImm32 Reg.RSP stackBytes)
    emitter.Buffer.Emit(X64.movRegReg Reg.R13 Reg.RSP)

    emitter.Buffer.Emit(movRegMemDisp8 Reg.RAX Reg.RBP 32y)
    emitter.Buffer.Emit(X64.addRegReg Reg.RAX Reg.R14)
    emitter.Buffer.Emit(mov32RegMemDisp32 Reg.RAX Reg.RAX 12)
    emitter.Buffer.Emit(movMemDisp32Reg Reg.RBP envFrameDisp Reg.RAX)
    emitAllocateEnvInline emitter

    fn.Parameters
    |> List.iteri (fun i name ->
        emitter.Buffer.Emit(movRegMemDisp8 Reg.RAX Reg.RBP 24y)
        emitter.Buffer.Emit(X64.cmpImm32 Reg.RAX (i + 2))
        let hasArgPos = emitter.Buffer.Position
        emitter.Buffer.Emit([| 0x0Fuy; 0x8Duy; 0uy; 0uy; 0uy; 0uy |])
        emitter.Buffer.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
        let endPatch = emitJumpInline emitter
        let loadPos = emitter.Buffer.Position
        emitter.Buffer.PatchInt32(hasArgPos + 2, loadPos - (hasArgPos + 6))
        emitter.Buffer.Emit(movRegMemDisp32 Reg.RAX Reg.RBP (40 + i * 8))
        patchRel32FromAfterOperand emitter endPatch emitter.Buffer.Position
        emitStoreRaxToBinding emitter name)

    fn.RestParameter
    |> Option.iter (emitInitializeRestParameterInline emitter fn.Parameters.Length)

    for stmt in fn.Body do
        emitStmt jit emitter stmt
    emitPushBits jit emitter (int64 Js.Value.Tagged.jsUndefined)
    let epiloguePos = emitter.Buffer.Position
    for patch in emitter.ReturnPatches do
        patchRel32FromAfterOperand emitter patch epiloguePos
    emitResultInline emitter
    emitter.Buffer.Emit(movMemDisp32Reg Reg.R14 allocPtrDisp Reg.R12)
    emitter.Buffer.Emit(X64.addImm32 Reg.RSP stackBytes)
    emitter.Buffer.Emit(X64.pop Reg.R15)
    emitter.Buffer.Emit(X64.pop Reg.R14)
    emitter.Buffer.Emit(X64.pop Reg.R13)
    emitter.Buffer.Emit(X64.pop Reg.R12)
    emitter.Buffer.Emit(X64.pop Reg.RBP)
    emitter.Buffer.Emit(X64.ret())
    let addr = int64 (jit.WriteCodeWithPatches(emitter.Buffer.ToArray(), List.ofSeq emitter.Patches))
    Js.Runtime.FuncTable.register addr

and private emitExpr (jit: JitCompiler) (emitter: ThreadedEmitter) (expr: Expr) =
    match expr with
    | ELiteral lit ->
        match lit, taggedLiteralBits lit with
        | _, Some bits -> emitPushBits jit emitter bits
        | LString s, None -> emitPushBits jit emitter (getInternedStringBits s)
        | _, None ->
            emitThreadedCall emitter (getSemanticFunctionWord jit)
            emitI32 emitter (match lit with | LString s -> stableNameId s | LBigInt s -> stableNameId s | LNumber _ -> 0 | _ -> 0)
    | EVar name ->
        emitLoadNameInline jit emitter name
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
    | EFunction fn ->
        let childLayout = emitter.Layout.Children.[emitter.NextChildIndex]
        emitter.NextChildIndex <- emitter.NextChildIndex + 1
        let funcIdx = compileFunctionBody jit fn childLayout
        let nameBits = fn.Name |> Option.map getInternedStringBits |> Option.defaultValue (int64 Js.Value.Tagged.jsUndefined)
        emitPushFunctionObjectInline emitter funcIdx nameBits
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
        match target with
        | ERead(EGlobalThis, Named name, false) ->
            emitThreadedCall emitter (getGlobalBindingReadWord jit)
            emitI32 emitter (int32 (getPropertyNameOffset name))
        | _ -> emitExpr jit emitter target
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
        let elsePatches =
            match cond with
            | EBinary(Js.Lang.Ast.And, a, b) ->
                emitExpr jit emitter a
                let leftFalse = emitJumpIfFalseInline emitter
                emitExpr jit emitter b
                let rightFalse = emitJumpIfFalseInline emitter
                leftFalse @ rightFalse
            | EBinary(Js.Lang.Ast.Or, a, b) ->
                emitExpr jit emitter a
                let evalRightPatches = emitJumpIfFalseInline emitter
                let thenPatch = emitJumpInline emitter
                let rightPos = emitter.Buffer.Position
                patchRel32Operands emitter evalRightPatches rightPos
                emitExpr jit emitter b
                let rightFalse = emitJumpIfFalseInline emitter
                patchRel32FromAfterOperand emitter thenPatch emitter.Buffer.Position
                rightFalse
            | _ ->
                emitExpr jit emitter cond
                emitJumpIfFalseInline emitter
        emitExpr jit emitter thn
        let endPatch = emitJumpInline emitter
        let elsePos = emitter.Buffer.Position
        patchRel32Operands emitter elsePatches elsePos
        emitExpr jit emitter els
        patchRel32FromAfterOperand emitter endPatch emitter.Buffer.Position
    | EAssign(EVar name, value) ->
        emitExpr jit emitter value
        emitStoreLocalInline emitter name
        emitGlobalNamedStoreIfNeeded jit emitter name
    | EAssign(ERead(baseExpr, key, _), value) ->
        emitExpr jit emitter baseExpr
        match key with
        | Computed keyExpr -> emitExpr jit emitter keyExpr
        | _ -> emitPushBits jit emitter (propertyKeyBits key)
        emitExpr jit emitter value
        match key with
        | Named _ -> emitThreadedCall emitter (getSemanticNamedWriteWord jit)
        | _ -> emitThreadedCall emitter (getSemanticWriteWord jit)
        emitI32 emitter (propertyKeyOperand key)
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

and private emitStmt (jit: JitCompiler) (emitter: ThreadedEmitter) (stmt: Stmt) =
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
                emitGlobalNamedStoreIfNeeded jit emitter decl.Name
                emitDropInline emitter
            | None ->
                emitPushBits jit emitter (int64 Js.Value.Tagged.jsUndefined)
                emitStoreLocalInline emitter decl.Name
                emitDropInline emitter
    | SFunctionDecl(name, fn) ->
        emitExpr jit emitter (EFunction fn)
        emitStoreLocalInline emitter name
        emitGlobalNamedStoreIfNeeded jit emitter name
        emitDropInline emitter
    | SReturn value ->
        match value with
        | Some expr -> emitExpr jit emitter expr
        | None -> emitPushBits jit emitter (int64 Js.Value.Tagged.jsUndefined)
        emitPopActiveExceptionHandlersInline emitter
        emitter.ReturnPatches.Add(emitJumpInline emitter)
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
        let catchTargetPatch = emitPushExceptionHandlerInline emitter
        emitter.ActiveExceptionHandlers <- emitter.ActiveExceptionHandlers + 1
        for stmt in body do
            emitStmt jit emitter stmt
        emitter.ActiveExceptionHandlers <- emitter.ActiveExceptionHandlers - 1
        emitPopExceptionHandlerInline emitter
        let noExceptionPatch = emitJumpInline emitter
        let catchPos = emitter.Buffer.Position
        patchRel32 emitter.Buffer catchTargetPatch catchPos
        emitter.Buffer.Emit(X64.addImm32 Reg.RSP 56)
        match catchClause with
        | Some c ->
            match c.Binding with
            | Some name ->
                emitter.Buffer.Emit(movMemDisp8Reg Reg.R13 0y Reg.RAX)
                emitter.Buffer.Emit(X64.addImm32 Reg.R13 8)
                emitStoreLocalInline emitter name
                emitDropInline emitter
            | None -> ()
            for stmt in c.Body do emitStmt jit emitter stmt
        | None -> ()
        let noExceptionPos = emitter.Buffer.Position
        patchRel32FromAfterOperand emitter noExceptionPatch noExceptionPos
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
    let layout = analyzeProgram program
    let emitter = {
        Buffer = CodeBuffer(4096)
        Patches = ResizeArray()
        Locals = System.Collections.Generic.Dictionary<string, int32>()
        Layout = layout
        ReturnPatches = ResizeArray()
        WordCount = 0
        UnsupportedCount = 0
        NextLocalDisp = 40
        ActiveExceptionHandlers = 0
        NextChildIndex = 0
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
    emitter.Buffer.Emit(X64.movImm64 Reg.RAX (uint64 Js.Value.Tagged.jsUndefined))
    emitter.Buffer.Emit(movMemDisp32Reg Reg.RBP envFrameDisp Reg.RAX)
    emitAllocateEnvInline emitter

    match program.Body with
    | [] ->
        emitPushBits jit emitter (int64 Js.Value.Tagged.jsUndefined)
    | _ ->
        let leading, lastStmt =
            program.Body
            |> List.rev
            |> function
                | last :: revLeading -> List.rev revLeading, last
                | [] -> [], SBlock []
        for stmt in leading do
            emitStmt jit emitter stmt
        match lastStmt with
        | SExpr expr -> emitExpr jit emitter expr
        | stmt ->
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
