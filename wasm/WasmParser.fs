/// WASM Binary Parser
/// Parses WASM binary format into AST
module WasmEngine.Parser

open System
open WasmEngine.Ast

// ============================================================================
// Binary Reader
// ============================================================================

type Reader(data: byte[]) =
    let mutable pos = 0

    member _.Position = pos
    member _.Length = data.Length
    member _.Remaining = data.Length - pos
    member _.IsEof = pos >= data.Length

    member _.ReadByte() =
        if pos >= data.Length then failwith "Unexpected end of data"
        let b = data.[pos]
        pos <- pos + 1
        b

    member _.PeekByte() =
        if pos >= data.Length then failwith "Unexpected end of data"
        data.[pos]

    member this.ReadBytes(count: int) =
        if pos + count > data.Length then failwith "Unexpected end of data"
        let bytes = data.[pos..pos+count-1]
        pos <- pos + count
        bytes

    /// Read unsigned LEB128
    member this.ReadU32() =
        let mutable result = 0u
        let mutable shift = 0
        let mutable b = 0uy
        let mutable cont = true
        while cont do
            b <- this.ReadByte()
            result <- result ||| ((uint32 (b &&& 0x7Fuy)) <<< shift)
            shift <- shift + 7
            cont <- (b &&& 0x80uy) <> 0uy
        result

    /// Read signed LEB128 (32-bit)
    member this.ReadI32() =
        let mutable result = 0
        let mutable shift = 0
        let mutable b = 0uy
        let mutable cont = true
        while cont do
            b <- this.ReadByte()
            result <- result ||| (int (b &&& 0x7Fuy) <<< shift)
            shift <- shift + 7
            cont <- (b &&& 0x80uy) <> 0uy
        // Sign extend if needed
        if shift < 32 && (b &&& 0x40uy) <> 0uy then
            result <- result ||| (~~~0 <<< shift)
        result

    /// Read signed LEB128 (64-bit)
    member this.ReadI64() =
        let mutable result = 0L
        let mutable shift = 0
        let mutable b = 0uy
        let mutable cont = true
        while cont do
            b <- this.ReadByte()
            result <- result ||| (int64 (b &&& 0x7Fuy) <<< shift)
            shift <- shift + 7
            cont <- (b &&& 0x80uy) <> 0uy
        // Sign extend if needed
        if shift < 64 && (b &&& 0x40uy) <> 0uy then
            result <- result ||| (~~~0L <<< shift)
        result

    member this.ReadF32() =
        let bytes = this.ReadBytes(4)
        BitConverter.ToSingle(bytes, 0)

    member this.ReadF64() =
        let bytes = this.ReadBytes(8)
        BitConverter.ToDouble(bytes, 0)

    member this.ReadName() =
        let len = int (this.ReadU32())
        let bytes = this.ReadBytes(len)
        System.Text.Encoding.UTF8.GetString(bytes)

    /// Read a vector (length-prefixed list)
    member this.ReadVec(readElem: unit -> 'T) =
        let count = int (this.ReadU32())
        [ for _ in 1..count -> readElem() ]

// ============================================================================
// Type Parsing
// ============================================================================

let parseValType (r: Reader) : ValType =
    match r.ReadByte() with
    | 0x7Fuy -> I32
    | 0x7Euy -> I64
    | 0x7Duy -> F32
    | 0x7Cuy -> F64
    | b -> failwithf "Unknown value type: 0x%02X" b

let parseBlockType (r: Reader) : BlockType =
    let b = r.PeekByte()
    if b = 0x40uy then
        r.ReadByte() |> ignore
        BlockEmpty
    elif b >= 0x7Cuy && b <= 0x7Fuy then
        BlockVal (parseValType r)
    else
        BlockTypeIdx (r.ReadI32())

let parseFuncType (r: Reader) : FuncType =
    let tag = r.ReadByte()
    if tag <> 0x60uy then failwithf "Expected functype tag 0x60, got 0x%02X" tag
    let ps = r.ReadVec(fun () -> parseValType r)
    let rs = r.ReadVec(fun () -> parseValType r)
    { Params = ps; Results = rs }

let parseLimits (r: Reader) : Limits =
    let tag = r.ReadByte()
    match tag with
    | 0x00uy ->
        { Min = int (r.ReadU32()); Max = None; Shared = false }
    | 0x01uy ->
        let min = int (r.ReadU32())
        let max = int (r.ReadU32())
        { Min = min; Max = Some max; Shared = false }
    | 0x03uy ->
        let min = int (r.ReadU32())
        let max = int (r.ReadU32())
        { Min = min; Max = Some max; Shared = true }
    | _ -> failwithf "Unknown limits tag: 0x%02X" tag

let parseTableType (r: Reader) : TableType =
    let elemType = r.ReadByte()
    let limits = parseLimits r
    { ElemType = elemType; Limits = limits }

let parseGlobalType (r: Reader) : GlobalType =
    let vt = parseValType r
    let mut = r.ReadByte() = 0x01uy
    { ValType = vt; Mutable = mut }

// ============================================================================
// Instruction Parsing
// ============================================================================

let parseMemArg (r: Reader) : MemArg =
    { Align = int (r.ReadU32()); Offset = int (r.ReadU32()) }

let private atomicVariant = function
    | 0 -> I32, 4
    | 1 -> I64, 8
    | 2 -> I32, 1
    | 3 -> I32, 2
    | 4 -> I64, 1
    | 5 -> I64, 2
    | 6 -> I64, 4
    | _ -> failwith "Invalid atomic variant"

let private parseAtomic (r: Reader) : Instr =
    let sub = r.ReadU32()
    match sub with
    | 0x00u -> MemoryAtomicNotify (parseMemArg r)
    | 0x01u -> MemoryAtomicWait32 (parseMemArg r)
    | 0x02u -> MemoryAtomicWait64 (parseMemArg r)
    | 0x03u ->
        if r.ReadByte() <> 0x00uy then failwith "Invalid atomic.fence immediate"
        AtomicFence
    | 0x10u -> I32AtomicLoad (parseMemArg r)
    | 0x11u -> I64AtomicLoad (parseMemArg r)
    | 0x12u -> I32AtomicLoad8U (parseMemArg r)
    | 0x13u -> I32AtomicLoad16U (parseMemArg r)
    | 0x14u -> I64AtomicLoad8U (parseMemArg r)
    | 0x15u -> I64AtomicLoad16U (parseMemArg r)
    | 0x16u -> I64AtomicLoad32U (parseMemArg r)
    | 0x17u -> I32AtomicStore (parseMemArg r)
    | 0x18u -> I64AtomicStore (parseMemArg r)
    | 0x19u -> I32AtomicStore8 (parseMemArg r)
    | 0x1Au -> I32AtomicStore16 (parseMemArg r)
    | 0x1Bu -> I64AtomicStore8 (parseMemArg r)
    | 0x1Cu -> I64AtomicStore16 (parseMemArg r)
    | 0x1Du -> I64AtomicStore32 (parseMemArg r)
    | sub when sub >= 0x1Eu && sub <= 0x47u ->
        let idx = int (sub - 0x1Eu)
        let op =
            match idx / 7 with
            | 0 -> AtomicRmwOp.Add
            | 1 -> AtomicRmwOp.Sub
            | 2 -> AtomicRmwOp.And
            | 3 -> AtomicRmwOp.Or
            | 4 -> AtomicRmwOp.Xor
            | _ -> AtomicRmwOp.Xchg
        let vt, width = atomicVariant (idx % 7)
        AtomicRmw(op, vt, width, parseMemArg r)
    | sub when sub >= 0x48u && sub <= 0x4Eu ->
        let vt, width = atomicVariant (int (sub - 0x48u))
        AtomicCmpXchg(vt, width, parseMemArg r)
    | _ -> failwithf "Unknown atomic opcode: 0xFE 0x%02X at position %d" sub r.Position

let private parseMisc (r: Reader) : Instr =
    let sub = r.ReadU32()
    match sub with
    | 0u -> I32TruncSatF32S
    | 1u -> I32TruncSatF32U
    | 2u -> I32TruncSatF64S
    | 3u -> I32TruncSatF64U
    | 4u -> I64TruncSatF32S
    | 5u -> I64TruncSatF32U
    | 6u -> I64TruncSatF64S
    | 7u -> I64TruncSatF64U
    | 8u ->
        let dataIdx = int (r.ReadU32())
        if r.ReadByte() <> 0x00uy then failwith "Invalid memory.init memory index"
        MemoryInit dataIdx
    | 9u -> DataDrop (int (r.ReadU32()))
    | 10u ->
        if r.ReadByte() <> 0x00uy || r.ReadByte() <> 0x00uy then failwith "Invalid memory.copy memory index"
        MemoryCopy
    | 11u ->
        if r.ReadByte() <> 0x00uy then failwith "Invalid memory.fill memory index"
        MemoryFill
    | _ -> failwithf "Unknown misc opcode: 0xFC 0x%02X at position %d" sub r.Position

let private parseLeaf (r: Reader) opcode : Instr =
    match opcode with
    // Control
    | 0x00uy -> Unreachable
    | 0x01uy -> Nop
    | 0x0Cuy -> Br (int (r.ReadU32()))
    | 0x0Duy -> BrIf (int (r.ReadU32()))
    | 0x0Euy ->
        let labels = r.ReadVec(fun () -> int (r.ReadU32()))
        let default_ = int (r.ReadU32())
        BrTable(labels, default_)
    | 0x0Fuy -> Return
    | 0x10uy -> Call (int (r.ReadU32()))
    | 0x11uy ->
        let typeIdx = int (r.ReadU32())
        let tableIdx = int (r.ReadU32())
        CallIndirect(typeIdx, tableIdx)

    // Parametric
    | 0x1Auy -> Drop
    | 0x1Buy -> Select

    // Variable
    | 0x20uy -> LocalGet (int (r.ReadU32()))
    | 0x21uy -> LocalSet (int (r.ReadU32()))
    | 0x22uy -> LocalTee (int (r.ReadU32()))
    | 0x23uy -> GlobalGet (int (r.ReadU32()))
    | 0x24uy -> GlobalSet (int (r.ReadU32()))

    // Memory
    | 0x28uy -> I32Load (parseMemArg r)
    | 0x29uy -> I64Load (parseMemArg r)
    | 0x2Auy -> F32Load (parseMemArg r)
    | 0x2Buy -> F64Load (parseMemArg r)
    | 0x2Cuy -> I32Load8S (parseMemArg r)
    | 0x2Duy -> I32Load8U (parseMemArg r)
    | 0x2Euy -> I32Load16S (parseMemArg r)
    | 0x2Fuy -> I32Load16U (parseMemArg r)
    | 0x30uy -> I64Load8S (parseMemArg r)
    | 0x31uy -> I64Load8U (parseMemArg r)
    | 0x32uy -> I64Load16S (parseMemArg r)
    | 0x33uy -> I64Load16U (parseMemArg r)
    | 0x34uy -> I64Load32S (parseMemArg r)
    | 0x35uy -> I64Load32U (parseMemArg r)
    | 0x36uy -> I32Store (parseMemArg r)
    | 0x37uy -> I64Store (parseMemArg r)
    | 0x38uy -> F32Store (parseMemArg r)
    | 0x39uy -> F64Store (parseMemArg r)
    | 0x3Auy -> I32Store8 (parseMemArg r)
    | 0x3Buy -> I32Store16 (parseMemArg r)
    | 0x3Cuy -> I64Store8 (parseMemArg r)
    | 0x3Duy -> I64Store16 (parseMemArg r)
    | 0x3Euy -> I64Store32 (parseMemArg r)
    | 0x3Fuy -> r.ReadByte() |> ignore; MemorySize
    | 0x40uy -> r.ReadByte() |> ignore; MemoryGrow

    // Constants
    | 0x41uy -> I32Const (r.ReadI32())
    | 0x42uy -> I64Const (r.ReadI64())
    | 0x43uy -> F32Const (r.ReadF32())
    | 0x44uy -> F64Const (r.ReadF64())

    // i32 comparison
    | 0x45uy -> I32Eqz
    | 0x46uy -> I32Eq
    | 0x47uy -> I32Ne
    | 0x48uy -> I32LtS
    | 0x49uy -> I32LtU
    | 0x4Auy -> I32GtS
    | 0x4Buy -> I32GtU
    | 0x4Cuy -> I32LeS
    | 0x4Duy -> I32LeU
    | 0x4Euy -> I32GeS
    | 0x4Fuy -> I32GeU

    // i64 comparison
    | 0x50uy -> I64Eqz
    | 0x51uy -> I64Eq
    | 0x52uy -> I64Ne
    | 0x53uy -> I64LtS
    | 0x54uy -> I64LtU
    | 0x55uy -> I64GtS
    | 0x56uy -> I64GtU
    | 0x57uy -> I64LeS
    | 0x58uy -> I64LeU
    | 0x59uy -> I64GeS
    | 0x5Auy -> I64GeU

    // f32 comparison
    | 0x5Buy -> F32Eq
    | 0x5Cuy -> F32Ne
    | 0x5Duy -> F32Lt
    | 0x5Euy -> F32Gt
    | 0x5Fuy -> F32Le
    | 0x60uy -> F32Ge

    // f64 comparison
    | 0x61uy -> F64Eq
    | 0x62uy -> F64Ne
    | 0x63uy -> F64Lt
    | 0x64uy -> F64Gt
    | 0x65uy -> F64Le
    | 0x66uy -> F64Ge

    // i32 arithmetic
    | 0x67uy -> I32Clz
    | 0x68uy -> I32Ctz
    | 0x69uy -> I32Popcnt
    | 0x6Auy -> I32Add
    | 0x6Buy -> I32Sub
    | 0x6Cuy -> I32Mul
    | 0x6Duy -> I32DivS
    | 0x6Euy -> I32DivU
    | 0x6Fuy -> I32RemS
    | 0x70uy -> I32RemU
    | 0x71uy -> I32And
    | 0x72uy -> I32Or
    | 0x73uy -> I32Xor
    | 0x74uy -> I32Shl
    | 0x75uy -> I32ShrS
    | 0x76uy -> I32ShrU
    | 0x77uy -> I32Rotl
    | 0x78uy -> I32Rotr

    // i64 arithmetic
    | 0x79uy -> I64Clz
    | 0x7Auy -> I64Ctz
    | 0x7Buy -> I64Popcnt
    | 0x7Cuy -> I64Add
    | 0x7Duy -> I64Sub
    | 0x7Euy -> I64Mul
    | 0x7Fuy -> I64DivS
    | 0x80uy -> I64DivU
    | 0x81uy -> I64RemS
    | 0x82uy -> I64RemU
    | 0x83uy -> I64And
    | 0x84uy -> I64Or
    | 0x85uy -> I64Xor
    | 0x86uy -> I64Shl
    | 0x87uy -> I64ShrS
    | 0x88uy -> I64ShrU
    | 0x89uy -> I64Rotl
    | 0x8Auy -> I64Rotr

    // f32 arithmetic
    | 0x8Buy -> F32Abs
    | 0x8Cuy -> F32Neg
    | 0x8Duy -> F32Ceil
    | 0x8Euy -> F32Floor
    | 0x8Fuy -> F32Trunc
    | 0x90uy -> F32Nearest
    | 0x91uy -> F32Sqrt
    | 0x92uy -> F32Add
    | 0x93uy -> F32Sub
    | 0x94uy -> F32Mul
    | 0x95uy -> F32Div
    | 0x96uy -> F32Min
    | 0x97uy -> F32Max
    | 0x98uy -> F32Copysign

    // f64 arithmetic
    | 0x99uy -> F64Abs
    | 0x9Auy -> F64Neg
    | 0x9Buy -> F64Ceil
    | 0x9Cuy -> F64Floor
    | 0x9Duy -> F64Trunc
    | 0x9Euy -> F64Nearest
    | 0x9Fuy -> F64Sqrt
    | 0xA0uy -> F64Add
    | 0xA1uy -> F64Sub
    | 0xA2uy -> F64Mul
    | 0xA3uy -> F64Div
    | 0xA4uy -> F64Min
    | 0xA5uy -> F64Max
    | 0xA6uy -> F64Copysign

    // Conversions
    | 0xA7uy -> I32WrapI64
    | 0xA8uy -> I32TruncF32S
    | 0xA9uy -> I32TruncF32U
    | 0xAAuy -> I32TruncF64S
    | 0xABuy -> I32TruncF64U
    | 0xACuy -> I64ExtendI32S
    | 0xADuy -> I64ExtendI32U
    | 0xAEuy -> I64TruncF32S
    | 0xAFuy -> I64TruncF32U
    | 0xB0uy -> I64TruncF64S
    | 0xB1uy -> I64TruncF64U
    | 0xB2uy -> F32ConvertI32S
    | 0xB3uy -> F32ConvertI32U
    | 0xB4uy -> F32ConvertI64S
    | 0xB5uy -> F32ConvertI64U
    | 0xB6uy -> F32DemoteF64
    | 0xB7uy -> F64ConvertI32S
    | 0xB8uy -> F64ConvertI32U
    | 0xB9uy -> F64ConvertI64S
    | 0xBAuy -> F64ConvertI64U
    | 0xBBuy -> F64PromoteF32
    | 0xBCuy -> I32ReinterpretF32
    | 0xBDuy -> I64ReinterpretF64
    | 0xBEuy -> F32ReinterpretI32
    | 0xBFuy -> F64ReinterpretI64

    // Sign extension
    | 0xC0uy -> I32Extend8S
    | 0xC1uy -> I32Extend16S
    | 0xC2uy -> I64Extend8S
    | 0xC3uy -> I64Extend16S
    | 0xC4uy -> I64Extend32S

    // Misc (0xFC prefix: saturating truncations and bulk memory)
    | 0xFCuy -> parseMisc r

    // Atomics (0xFE prefix)
    | 0xFEuy -> parseAtomic r

    | b -> failwithf "Unknown opcode: 0x%02X at position %d" b r.Position

/// Frames retain the parent's reversed prefix; an else frame also retains
/// the completed then arm. The standalone reader has no nesting limit.
let parseInstr (r: Reader) : Instr =
    let first = r.ReadByte()
    match first with
    | 0x02uy | 0x03uy | 0x04uy ->
        let frames = Collections.Generic.Stack<struct (byte * BlockType * Instr list * Instr list)>()
        frames.Push(struct (first, parseBlockType r, [], []))
        let mutable revBody = []
        let mutable result = Unreachable
        while frames.Count > 0 do
            match r.ReadByte() with
            | (0x02uy | 0x03uy | 0x04uy) as op ->
                frames.Push(struct (op, parseBlockType r, revBody, []))
                revBody <- []
            | 0x05uy ->
                let struct (op, bt, prefix, _) = frames.Pop()
                if op <> 0x04uy then failwithf "Unknown opcode: 0x05 at position %d" r.Position
                frames.Push(struct (0x05uy, bt, prefix, List.rev revBody))
                revBody <- []
            | 0x0Buy ->
                let struct (op, bt, prefix, yes) = frames.Pop()
                let body = List.rev revBody
                let node =
                    match op with
                    | 0x02uy -> Block(bt, body)
                    | 0x03uy -> Loop(bt, body)
                    | 0x04uy -> If(bt, body, [])
                    | _ -> If(bt, yes, body)
                if frames.Count = 0 then result <- node
                else revBody <- node :: prefix
            | op -> revBody <- parseLeaf r op :: revBody
        result
    | op -> parseLeaf r op

let parseInstrSeq (r: Reader) (endOpcode: byte) : Instr list =
    let instrs = [ while r.PeekByte() <> endOpcode do yield parseInstr r ]
    r.ReadByte() |> ignore  // consume end opcode
    instrs

let parseInstrSeqWithElse (r: Reader) : Instr list * bool =
    let instrs =
        [ while r.PeekByte() <> 0x0Buy && r.PeekByte() <> 0x05uy do yield parseInstr r ]
    let hasElse = r.PeekByte() = 0x05uy
    if hasElse then r.ReadByte() |> ignore  // consume else opcode
    (instrs, hasElse)

// ============================================================================
// Section Parsing
// ============================================================================

let parseCode (r: Reader) : Func =
    let size = int (r.ReadU32())
    let startPos = r.Position

    // Parse locals
    let localDecls = r.ReadVec(fun () ->
        let count = int (r.ReadU32())
        let vt = parseValType r
        { Count = count; Type = vt })

    // Parse body (until we've consumed 'size' bytes)
    let bodyEnd = startPos + size
    let instrs = [ while r.Position < bodyEnd - 1 do yield parseInstr r ]
    r.ReadByte() |> ignore  // consume end (0x0B)

    { TypeIdx = 0; Locals = localDecls; Body = instrs }

let parseSection (r: Reader) (m: Module) : Module =
    let sectionId = r.ReadByte()
    let size = int (r.ReadU32())
    let endPos = r.Position + size

    let result =
        match sectionId with
        | 0uy ->
            // Custom section - skip
            r.ReadBytes(size) |> ignore
            m

        | 1uy ->
            // Type section
            let types = r.ReadVec(fun () -> parseFuncType r)
            { m with Types = types }

        | 2uy ->
            // Import section
            let imports = r.ReadVec(fun () ->
                let modName = r.ReadName()
                let name = r.ReadName()
                let desc =
                    match r.ReadByte() with
                    | 0x00uy -> ImportFunc (int (r.ReadU32()))
                    | 0x01uy -> ImportTable (parseTableType r)
                    | 0x02uy -> ImportMem (parseLimits r)
                    | 0x03uy -> ImportGlobal (parseGlobalType r)
                    | b -> failwithf "Unknown import kind: 0x%02X" b
                { Module = modName; Name = name; Desc = desc })
            { m with Imports = imports }

        | 3uy ->
            // Function section (type indices)
            let funcs = r.ReadVec(fun () -> int (r.ReadU32()))
            { m with Functions = funcs }

        | 4uy ->
            // Table section
            let tables = r.ReadVec(fun () -> parseTableType r)
            { m with Tables = tables }

        | 5uy ->
            // Memory section
            let mems = r.ReadVec(fun () -> parseLimits r)
            { m with Memories = mems }

        | 6uy ->
            // Global section
            let globals = r.ReadVec(fun () ->
                let gt = parseGlobalType r
                let init = parseInstrSeq r 0x0Buy
                { Type = gt; Init = init })
            { m with Globals = globals }

        | 7uy ->
            // Export section
            let exports = r.ReadVec(fun () ->
                let name = r.ReadName()
                let desc =
                    match r.ReadByte() with
                    | 0x00uy -> ExportFunc (int (r.ReadU32()))
                    | 0x01uy -> ExportTable (int (r.ReadU32()))
                    | 0x02uy -> ExportMem (int (r.ReadU32()))
                    | 0x03uy -> ExportGlobal (int (r.ReadU32()))
                    | b -> failwithf "Unknown export kind: 0x%02X" b
                { Name = name; Desc = desc })
            { m with Exports = exports }

        | 8uy ->
            // Start section
            let startIdx = int (r.ReadU32())
            { m with Start = Some startIdx }

        | 9uy ->
            // Element section
            let elems = r.ReadVec(fun () ->
                let tableIdx = int (r.ReadU32())
                let offset = parseInstrSeq r 0x0Buy
                let funcIdxs = r.ReadVec(fun () -> int (r.ReadU32()))
                { TableIdx = tableIdx; Offset = offset; FuncIdxs = funcIdxs })
            { m with Elements = elems }

        | 10uy ->
            // Code section
            let codes = r.ReadVec(fun () -> parseCode r)
            // Associate type indices from function section
            let codesWithTypes =
                List.zip m.Functions codes
                |> List.map (fun (typeIdx, code) -> { code with TypeIdx = typeIdx })
            { m with Code = codesWithTypes }

        | 11uy ->
            // Data section
            let data = r.ReadVec(fun () ->
                let mode = r.ReadU32()
                match mode with
                | 0u ->
                    let offset = parseInstrSeq r 0x0Buy
                    let len = int (r.ReadU32())
                    let init = r.ReadBytes(len)
                    { MemIdx = 0; Offset = Some offset; Init = init }
                | 1u ->
                    let len = int (r.ReadU32())
                    let init = r.ReadBytes(len)
                    { MemIdx = 0; Offset = None; Init = init }
                | 2u ->
                    let memIdx = int (r.ReadU32())
                    let offset = parseInstrSeq r 0x0Buy
                    let len = int (r.ReadU32())
                    let init = r.ReadBytes(len)
                    { MemIdx = memIdx; Offset = Some offset; Init = init }
                | _ -> failwithf "Unknown data segment mode: %d" mode)
            { m with Data = data }

        | 12uy ->
            // DataCount section
            let count = int (r.ReadU32())
            { m with DataCount = Some count }

        | _ ->
            // Unknown section - skip
            r.ReadBytes(size) |> ignore
            m

    // Ensure we consumed exactly the section
    if r.Position <> endPos then
        failwithf "Section %d: expected to end at %d but at %d" sectionId endPos r.Position

    result

// ============================================================================
// Module Parsing
// ============================================================================

let parse (data: byte[]) : Module =
    let r = Reader(data)

    // Check magic number
    let magic = r.ReadBytes(4)
    if magic <> [| 0x00uy; 0x61uy; 0x73uy; 0x6Duy |] then
        failwith "Invalid WASM magic number"

    // Check version
    let version = r.ReadBytes(4)
    if version <> [| 0x01uy; 0x00uy; 0x00uy; 0x00uy |] then
        failwith "Unsupported WASM version"

    // Parse sections
    let mutable m = emptyModule
    while not r.IsEof do
        m <- parseSection r m

    m

let parseFile (path: string) : Module =
    let data = System.IO.File.ReadAllBytes(path)
    parse data
