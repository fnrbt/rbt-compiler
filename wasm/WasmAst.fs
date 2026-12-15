/// WASM Abstract Syntax Tree
/// Represents parsed WASM modules
module WasmEngine.Ast

// ============================================================================
// Value Types
// ============================================================================

type ValType =
    | I32
    | I64
    | F32
    | F64

type BlockType =
    | BlockEmpty
    | BlockVal of ValType
    | BlockTypeIdx of int

// ============================================================================
// Function Types
// ============================================================================

type FuncType = {
    Params: ValType list
    Results: ValType list
}

// ============================================================================
// Instructions
// ============================================================================

type MemArg = {
    Align: int
    Offset: int
}

/// WASM instruction set (subset for MVP)
type Instr =
    // Control
    | Unreachable
    | Nop
    | Block of BlockType * Instr list
    | Loop of BlockType * Instr list
    | If of BlockType * Instr list * Instr list  // if-then-else
    | Br of int          // branch to label
    | BrIf of int        // conditional branch
    | BrTable of int list * int  // branch table with default
    | Return
    | Call of int        // function index
    | CallIndirect of int * int  // type index, table index

    // Parametric
    | Drop
    | Select

    // Variable
    | LocalGet of int
    | LocalSet of int
    | LocalTee of int
    | GlobalGet of int
    | GlobalSet of int

    // Memory - i32
    | I32Load of MemArg
    | I64Load of MemArg
    | F32Load of MemArg
    | F64Load of MemArg
    | I32Load8S of MemArg
    | I32Load8U of MemArg
    | I32Load16S of MemArg
    | I32Load16U of MemArg
    | I64Load8S of MemArg
    | I64Load8U of MemArg
    | I64Load16S of MemArg
    | I64Load16U of MemArg
    | I64Load32S of MemArg
    | I64Load32U of MemArg
    | I32Store of MemArg
    | I64Store of MemArg
    | F32Store of MemArg
    | F64Store of MemArg
    | I32Store8 of MemArg
    | I32Store16 of MemArg
    | I64Store8 of MemArg
    | I64Store16 of MemArg
    | I64Store32 of MemArg
    | MemorySize
    | MemoryGrow

    // Constants
    | I32Const of int32
    | I64Const of int64
    | F32Const of float32
    | F64Const of float

    // i32 comparison
    | I32Eqz
    | I32Eq
    | I32Ne
    | I32LtS
    | I32LtU
    | I32GtS
    | I32GtU
    | I32LeS
    | I32LeU
    | I32GeS
    | I32GeU

    // i64 comparison
    | I64Eqz
    | I64Eq
    | I64Ne
    | I64LtS
    | I64LtU
    | I64GtS
    | I64GtU
    | I64LeS
    | I64LeU
    | I64GeS
    | I64GeU

    // f32 comparison
    | F32Eq
    | F32Ne
    | F32Lt
    | F32Gt
    | F32Le
    | F32Ge

    // f64 comparison
    | F64Eq
    | F64Ne
    | F64Lt
    | F64Gt
    | F64Le
    | F64Ge

    // i32 arithmetic
    | I32Clz
    | I32Ctz
    | I32Popcnt
    | I32Add
    | I32Sub
    | I32Mul
    | I32DivS
    | I32DivU
    | I32RemS
    | I32RemU
    | I32And
    | I32Or
    | I32Xor
    | I32Shl
    | I32ShrS
    | I32ShrU
    | I32Rotl
    | I32Rotr

    // i64 arithmetic
    | I64Clz
    | I64Ctz
    | I64Popcnt
    | I64Add
    | I64Sub
    | I64Mul
    | I64DivS
    | I64DivU
    | I64RemS
    | I64RemU
    | I64And
    | I64Or
    | I64Xor
    | I64Shl
    | I64ShrS
    | I64ShrU
    | I64Rotl
    | I64Rotr

    // f32 arithmetic
    | F32Abs
    | F32Neg
    | F32Ceil
    | F32Floor
    | F32Trunc
    | F32Nearest
    | F32Sqrt
    | F32Add
    | F32Sub
    | F32Mul
    | F32Div
    | F32Min
    | F32Max
    | F32Copysign

    // f64 arithmetic
    | F64Abs
    | F64Neg
    | F64Ceil
    | F64Floor
    | F64Trunc
    | F64Nearest
    | F64Sqrt
    | F64Add
    | F64Sub
    | F64Mul
    | F64Div
    | F64Min
    | F64Max
    | F64Copysign

    // Conversions
    | I32WrapI64
    | I32TruncF32S
    | I32TruncF32U
    | I32TruncF64S
    | I32TruncF64U
    | I64ExtendI32S
    | I64ExtendI32U
    | I64TruncF32S
    | I64TruncF32U
    | I64TruncF64S
    | I64TruncF64U
    | F32ConvertI32S
    | F32ConvertI32U
    | F32ConvertI64S
    | F32ConvertI64U
    | F32DemoteF64
    | F64ConvertI32S
    | F64ConvertI32U
    | F64ConvertI64S
    | F64ConvertI64U
    | F64PromoteF32
    | I32ReinterpretF32
    | I64ReinterpretF64
    | F32ReinterpretI32
    | F64ReinterpretI64

    // Saturating float-to-int conversions (0xFC 0x00..0x07)
    | I32TruncSatF32S
    | I32TruncSatF32U
    | I32TruncSatF64S
    | I32TruncSatF64U
    | I64TruncSatF32S
    | I64TruncSatF32U
    | I64TruncSatF64S
    | I64TruncSatF64U

    // Bulk memory operations (0xFC 0x08..0x0B)
    | MemoryInit of int
    | DataDrop of int
    | MemoryCopy
    | MemoryFill

    // Sign extension (WASM 1.0)
    | I32Extend8S
    | I32Extend16S
    | I64Extend8S
    | I64Extend16S
    | I64Extend32S

    // Atomics (0xFE prefix)
    | MemoryAtomicNotify of MemArg
    | MemoryAtomicWait32 of MemArg
    | MemoryAtomicWait64 of MemArg
    | AtomicFence
    | I32AtomicLoad of MemArg
    | I64AtomicLoad of MemArg
    | I32AtomicLoad8U of MemArg
    | I32AtomicLoad16U of MemArg
    | I64AtomicLoad8U of MemArg
    | I64AtomicLoad16U of MemArg
    | I64AtomicLoad32U of MemArg
    | I32AtomicStore of MemArg
    | I64AtomicStore of MemArg
    | I32AtomicStore8 of MemArg
    | I32AtomicStore16 of MemArg
    | I64AtomicStore8 of MemArg
    | I64AtomicStore16 of MemArg
    | I64AtomicStore32 of MemArg
    | AtomicRmw of op: AtomicRmwOp * valType: ValType * width: int * mem: MemArg
    | AtomicCmpXchg of valType: ValType * width: int * mem: MemArg

and [<RequireQualifiedAccess>] AtomicRmwOp =
    | Add
    | Sub
    | And
    | Or
    | Xor
    | Xchg

/// Preorder, then arm before else arm. Suspend only at a nested body, not at
/// each instruction of a straight-line sequence.
let internal iterInstrsWithDepth visit (body: Instr list) =
    let pending = System.Collections.Generic.Stack<struct (int * Instr list)>()
    let mutable depth = 0
    let mutable code = body
    while not code.IsEmpty || pending.Count <> 0 do
        match code with
        | instr :: rest ->
            visit depth instr
            match instr with
            | Block(_, nested) | Loop(_, nested) ->
                if not rest.IsEmpty then pending.Push(struct (depth, rest))
                depth <- depth + 1
                code <- nested
            | If(_, yes, no) ->
                if not rest.IsEmpty then pending.Push(struct (depth, rest))
                depth <- depth + 1
                if not no.IsEmpty then pending.Push(struct (depth, no))
                code <- yes
            | _ -> code <- rest
        | [] ->
            let struct (nextDepth, next) = pending.Pop()
            code <- next
            depth <- nextDepth

// ============================================================================
// Module Sections
// ============================================================================

type Limits = {
    Min: int
    Max: int option
    Shared: bool
}

type MemType = Limits

type TableType = {
    ElemType: byte  // 0x70 = funcref
    Limits: Limits
}

type GlobalType = {
    ValType: ValType
    Mutable: bool
}

type ImportDesc =
    | ImportFunc of int    // type index
    | ImportTable of TableType
    | ImportMem of MemType
    | ImportGlobal of GlobalType

type Import = {
    Module: string
    Name: string
    Desc: ImportDesc
}

type ExportDesc =
    | ExportFunc of int
    | ExportTable of int
    | ExportMem of int
    | ExportGlobal of int

type Export = {
    Name: string
    Desc: ExportDesc
}

type Global = {
    Type: GlobalType
    Init: Instr list
}

type Elem = {
    TableIdx: int
    Offset: Instr list
    FuncIdxs: int list
}

type Locals = {
    Count: int
    Type: ValType
}

type Func = {
    TypeIdx: int
    Locals: Locals list
    Body: Instr list
}

type Data = {
    MemIdx: int
    Offset: Instr list option
    Init: byte[]
}

// ============================================================================
// Module
// ============================================================================

type Module = {
    Types: FuncType list
    Imports: Import list
    Functions: int list       // type indices for defined functions
    Tables: TableType list
    Memories: MemType list
    Globals: Global list
    Exports: Export list
    Start: int option
    Elements: Elem list
    Code: Func list          // function bodies
    Data: Data list
    DataCount: int option
}

let emptyModule = {
    Types = []
    Imports = []
    Functions = []
    Tables = []
    Memories = []
    Globals = []
    Exports = []
    Start = None
    Elements = []
    Code = []
    Data = []
    DataCount = None
}
