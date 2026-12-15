/// WASM Binary Generator
/// Generates WASM binary format from AST
module WasmEngine.Gen

open System
open WasmEngine.Ast

// ============================================================================
// Binary Writer
// ============================================================================

type Writer() =
    let buf = ResizeArray<byte>()

    member _.WriteByte(b: byte) = buf.Add(b)
    member _.WriteBytes(bs: byte[]) = buf.AddRange(bs)
    member _.Length = buf.Count
    member _.ToArray() = buf.ToArray()

    /// Write unsigned LEB128
    member _.WriteU32(n: uint32) =
        let mutable value = n
        let mutable more = true
        while more do
            let b = byte (value &&& 0x7Fu)
            value <- value >>> 7
            if value = 0u then
                buf.Add(b)
                more <- false
            else
                buf.Add(b ||| 0x80uy)

    /// Write signed LEB128 (32-bit)
    member _.WriteI32(n: int) =
        let mutable value = n
        let mutable more = true
        while more do
            let b = byte (value &&& 0x7F)
            value <- value >>> 7
            let signBit = (b &&& 0x40uy) <> 0uy
            if (value = 0 && not signBit) || (value = -1 && signBit) then
                buf.Add(b)
                more <- false
            else
                buf.Add(b ||| 0x80uy)

    /// Write signed LEB128 (64-bit)
    member _.WriteI64(n: int64) =
        let mutable value = n
        let mutable more = true
        while more do
            let b = byte (value &&& 0x7FL)
            value <- value >>> 7
            let signBit = (b &&& 0x40uy) <> 0uy
            if (value = 0L && not signBit) || (value = -1L && signBit) then
                buf.Add(b)
                more <- false
            else
                buf.Add(b ||| 0x80uy)

    member _.WriteF32(f: float32) =
        buf.AddRange(BitConverter.GetBytes(f))

    member _.WriteF64(f: float) =
        buf.AddRange(BitConverter.GetBytes(f))

    member this.WriteName(s: string) =
        let bytes = Text.Encoding.UTF8.GetBytes(s)
        this.WriteU32(uint32 bytes.Length)
        buf.AddRange(bytes)

    /// Write a vector (length-prefixed list)
    member this.WriteVec(items: 'T list, write: 'T -> unit) =
        this.WriteU32(uint32 items.Length)
        for item in items do write item

// ============================================================================
// Type Generation
// ============================================================================

let writeValType (w: Writer) (vt: ValType) =
    match vt with
    | I32 -> w.WriteByte(0x7Fuy)
    | I64 -> w.WriteByte(0x7Euy)
    | F32 -> w.WriteByte(0x7Duy)
    | F64 -> w.WriteByte(0x7Cuy)

let writeBlockType (w: Writer) (bt: BlockType) =
    match bt with
    | BlockEmpty -> w.WriteByte(0x40uy)
    | BlockVal vt -> writeValType w vt
    | BlockTypeIdx idx -> w.WriteI32(idx)

let writeFuncType (w: Writer) (ft: FuncType) =
    w.WriteByte(0x60uy)
    w.WriteVec(ft.Params, writeValType w)
    w.WriteVec(ft.Results, writeValType w)

let writeLimits (w: Writer) (lim: Limits) =
    match lim.Max with
    | None ->
        w.WriteByte(0x00uy)
        w.WriteU32(uint32 lim.Min)
    | Some max ->
        w.WriteByte(0x01uy)
        w.WriteU32(uint32 lim.Min)
        w.WriteU32(uint32 max)

let writeTableType (w: Writer) (tt: TableType) =
    w.WriteByte(tt.ElemType)
    writeLimits w tt.Limits

let writeGlobalType (w: Writer) (gt: GlobalType) =
    writeValType w gt.ValType
    w.WriteByte(if gt.Mutable then 0x01uy else 0x00uy)

// ============================================================================
// Instruction Generation
// ============================================================================

let writeMemArg (w: Writer) (ma: MemArg) =
    w.WriteU32(uint32 ma.Align)
    w.WriteU32(uint32 ma.Offset)

let private writeLeaf (w: Writer) (instr: Instr) =
    match instr with
    // Control
    | Unreachable -> w.WriteByte(0x00uy)
    | Nop -> w.WriteByte(0x01uy)
    | Block _ | Loop _ | If _ -> invalidOp "Structured instruction in leaf writer"
    | Br idx -> w.WriteByte(0x0Cuy); w.WriteU32(uint32 idx)
    | BrIf idx -> w.WriteByte(0x0Duy); w.WriteU32(uint32 idx)
    | BrTable(labels, default_) ->
        w.WriteByte(0x0Euy)
        w.WriteVec(labels, fun l -> w.WriteU32(uint32 l))
        w.WriteU32(uint32 default_)
    | Return -> w.WriteByte(0x0Fuy)
    | Call idx -> w.WriteByte(0x10uy); w.WriteU32(uint32 idx)
    | CallIndirect(typeIdx, tableIdx) ->
        w.WriteByte(0x11uy)
        w.WriteU32(uint32 typeIdx)
        w.WriteU32(uint32 tableIdx)

    // Parametric
    | Drop -> w.WriteByte(0x1Auy)
    | Select -> w.WriteByte(0x1Buy)

    // Variable
    | LocalGet idx -> w.WriteByte(0x20uy); w.WriteU32(uint32 idx)
    | LocalSet idx -> w.WriteByte(0x21uy); w.WriteU32(uint32 idx)
    | LocalTee idx -> w.WriteByte(0x22uy); w.WriteU32(uint32 idx)
    | GlobalGet idx -> w.WriteByte(0x23uy); w.WriteU32(uint32 idx)
    | GlobalSet idx -> w.WriteByte(0x24uy); w.WriteU32(uint32 idx)

    // Memory
    | I32Load ma -> w.WriteByte(0x28uy); writeMemArg w ma
    | I64Load ma -> w.WriteByte(0x29uy); writeMemArg w ma
    | F32Load ma -> w.WriteByte(0x2Auy); writeMemArg w ma
    | F64Load ma -> w.WriteByte(0x2Buy); writeMemArg w ma
    | I32Load8S ma -> w.WriteByte(0x2Cuy); writeMemArg w ma
    | I32Load8U ma -> w.WriteByte(0x2Duy); writeMemArg w ma
    | I32Load16S ma -> w.WriteByte(0x2Euy); writeMemArg w ma
    | I32Load16U ma -> w.WriteByte(0x2Fuy); writeMemArg w ma
    | I64Load8S ma -> w.WriteByte(0x30uy); writeMemArg w ma
    | I64Load8U ma -> w.WriteByte(0x31uy); writeMemArg w ma
    | I64Load16S ma -> w.WriteByte(0x32uy); writeMemArg w ma
    | I64Load16U ma -> w.WriteByte(0x33uy); writeMemArg w ma
    | I64Load32S ma -> w.WriteByte(0x34uy); writeMemArg w ma
    | I64Load32U ma -> w.WriteByte(0x35uy); writeMemArg w ma
    | I32Store ma -> w.WriteByte(0x36uy); writeMemArg w ma
    | I64Store ma -> w.WriteByte(0x37uy); writeMemArg w ma
    | F32Store ma -> w.WriteByte(0x38uy); writeMemArg w ma
    | F64Store ma -> w.WriteByte(0x39uy); writeMemArg w ma
    | I32Store8 ma -> w.WriteByte(0x3Auy); writeMemArg w ma
    | I32Store16 ma -> w.WriteByte(0x3Buy); writeMemArg w ma
    | I64Store8 ma -> w.WriteByte(0x3Cuy); writeMemArg w ma
    | I64Store16 ma -> w.WriteByte(0x3Duy); writeMemArg w ma
    | I64Store32 ma -> w.WriteByte(0x3Euy); writeMemArg w ma
    | MemorySize -> w.WriteByte(0x3Fuy); w.WriteByte(0x00uy)
    | MemoryGrow -> w.WriteByte(0x40uy); w.WriteByte(0x00uy)

    // Constants
    | I32Const n -> w.WriteByte(0x41uy); w.WriteI32(n)
    | I64Const n -> w.WriteByte(0x42uy); w.WriteI64(n)
    | F32Const f -> w.WriteByte(0x43uy); w.WriteF32(f)
    | F64Const f -> w.WriteByte(0x44uy); w.WriteF64(f)

    // i32 comparison
    | I32Eqz -> w.WriteByte(0x45uy)
    | I32Eq -> w.WriteByte(0x46uy)
    | I32Ne -> w.WriteByte(0x47uy)
    | I32LtS -> w.WriteByte(0x48uy)
    | I32LtU -> w.WriteByte(0x49uy)
    | I32GtS -> w.WriteByte(0x4Auy)
    | I32GtU -> w.WriteByte(0x4Buy)
    | I32LeS -> w.WriteByte(0x4Cuy)
    | I32LeU -> w.WriteByte(0x4Duy)
    | I32GeS -> w.WriteByte(0x4Euy)
    | I32GeU -> w.WriteByte(0x4Fuy)

    // i64 comparison
    | I64Eqz -> w.WriteByte(0x50uy)
    | I64Eq -> w.WriteByte(0x51uy)
    | I64Ne -> w.WriteByte(0x52uy)
    | I64LtS -> w.WriteByte(0x53uy)
    | I64LtU -> w.WriteByte(0x54uy)
    | I64GtS -> w.WriteByte(0x55uy)
    | I64GtU -> w.WriteByte(0x56uy)
    | I64LeS -> w.WriteByte(0x57uy)
    | I64LeU -> w.WriteByte(0x58uy)
    | I64GeS -> w.WriteByte(0x59uy)
    | I64GeU -> w.WriteByte(0x5Auy)

    // f32 comparison
    | F32Eq -> w.WriteByte(0x5Buy)
    | F32Ne -> w.WriteByte(0x5Cuy)
    | F32Lt -> w.WriteByte(0x5Duy)
    | F32Gt -> w.WriteByte(0x5Euy)
    | F32Le -> w.WriteByte(0x5Fuy)
    | F32Ge -> w.WriteByte(0x60uy)

    // f64 comparison
    | F64Eq -> w.WriteByte(0x61uy)
    | F64Ne -> w.WriteByte(0x62uy)
    | F64Lt -> w.WriteByte(0x63uy)
    | F64Gt -> w.WriteByte(0x64uy)
    | F64Le -> w.WriteByte(0x65uy)
    | F64Ge -> w.WriteByte(0x66uy)

    // i32 arithmetic
    | I32Clz -> w.WriteByte(0x67uy)
    | I32Ctz -> w.WriteByte(0x68uy)
    | I32Popcnt -> w.WriteByte(0x69uy)
    | I32Add -> w.WriteByte(0x6Auy)
    | I32Sub -> w.WriteByte(0x6Buy)
    | I32Mul -> w.WriteByte(0x6Cuy)
    | I32DivS -> w.WriteByte(0x6Duy)
    | I32DivU -> w.WriteByte(0x6Euy)
    | I32RemS -> w.WriteByte(0x6Fuy)
    | I32RemU -> w.WriteByte(0x70uy)
    | I32And -> w.WriteByte(0x71uy)
    | I32Or -> w.WriteByte(0x72uy)
    | I32Xor -> w.WriteByte(0x73uy)
    | I32Shl -> w.WriteByte(0x74uy)
    | I32ShrS -> w.WriteByte(0x75uy)
    | I32ShrU -> w.WriteByte(0x76uy)
    | I32Rotl -> w.WriteByte(0x77uy)
    | I32Rotr -> w.WriteByte(0x78uy)

    // i64 arithmetic
    | I64Clz -> w.WriteByte(0x79uy)
    | I64Ctz -> w.WriteByte(0x7Auy)
    | I64Popcnt -> w.WriteByte(0x7Buy)
    | I64Add -> w.WriteByte(0x7Cuy)
    | I64Sub -> w.WriteByte(0x7Duy)
    | I64Mul -> w.WriteByte(0x7Euy)
    | I64DivS -> w.WriteByte(0x7Fuy)
    | I64DivU -> w.WriteByte(0x80uy)
    | I64RemS -> w.WriteByte(0x81uy)
    | I64RemU -> w.WriteByte(0x82uy)
    | I64And -> w.WriteByte(0x83uy)
    | I64Or -> w.WriteByte(0x84uy)
    | I64Xor -> w.WriteByte(0x85uy)
    | I64Shl -> w.WriteByte(0x86uy)
    | I64ShrS -> w.WriteByte(0x87uy)
    | I64ShrU -> w.WriteByte(0x88uy)
    | I64Rotl -> w.WriteByte(0x89uy)
    | I64Rotr -> w.WriteByte(0x8Auy)

    // f32 arithmetic
    | F32Abs -> w.WriteByte(0x8Buy)
    | F32Neg -> w.WriteByte(0x8Cuy)
    | F32Ceil -> w.WriteByte(0x8Duy)
    | F32Floor -> w.WriteByte(0x8Euy)
    | F32Trunc -> w.WriteByte(0x8Fuy)
    | F32Nearest -> w.WriteByte(0x90uy)
    | F32Sqrt -> w.WriteByte(0x91uy)
    | F32Add -> w.WriteByte(0x92uy)
    | F32Sub -> w.WriteByte(0x93uy)
    | F32Mul -> w.WriteByte(0x94uy)
    | F32Div -> w.WriteByte(0x95uy)
    | F32Min -> w.WriteByte(0x96uy)
    | F32Max -> w.WriteByte(0x97uy)
    | F32Copysign -> w.WriteByte(0x98uy)

    // f64 arithmetic
    | F64Abs -> w.WriteByte(0x99uy)
    | F64Neg -> w.WriteByte(0x9Auy)
    | F64Ceil -> w.WriteByte(0x9Buy)
    | F64Floor -> w.WriteByte(0x9Cuy)
    | F64Trunc -> w.WriteByte(0x9Duy)
    | F64Nearest -> w.WriteByte(0x9Euy)
    | F64Sqrt -> w.WriteByte(0x9Fuy)
    | F64Add -> w.WriteByte(0xA0uy)
    | F64Sub -> w.WriteByte(0xA1uy)
    | F64Mul -> w.WriteByte(0xA2uy)
    | F64Div -> w.WriteByte(0xA3uy)
    | F64Min -> w.WriteByte(0xA4uy)
    | F64Max -> w.WriteByte(0xA5uy)
    | F64Copysign -> w.WriteByte(0xA6uy)

    // Conversions
    | I32WrapI64 -> w.WriteByte(0xA7uy)
    | I32TruncF32S -> w.WriteByte(0xA8uy)
    | I32TruncF32U -> w.WriteByte(0xA9uy)
    | I32TruncF64S -> w.WriteByte(0xAAuy)
    | I32TruncF64U -> w.WriteByte(0xABuy)
    | I64ExtendI32S -> w.WriteByte(0xACuy)
    | I64ExtendI32U -> w.WriteByte(0xADuy)
    | I64TruncF32S -> w.WriteByte(0xAEuy)
    | I64TruncF32U -> w.WriteByte(0xAFuy)
    | I64TruncF64S -> w.WriteByte(0xB0uy)
    | I64TruncF64U -> w.WriteByte(0xB1uy)
    | F32ConvertI32S -> w.WriteByte(0xB2uy)
    | F32ConvertI32U -> w.WriteByte(0xB3uy)
    | F32ConvertI64S -> w.WriteByte(0xB4uy)
    | F32ConvertI64U -> w.WriteByte(0xB5uy)
    | F32DemoteF64 -> w.WriteByte(0xB6uy)
    | F64ConvertI32S -> w.WriteByte(0xB7uy)
    | F64ConvertI32U -> w.WriteByte(0xB8uy)
    | F64ConvertI64S -> w.WriteByte(0xB9uy)
    | F64ConvertI64U -> w.WriteByte(0xBAuy)
    | F64PromoteF32 -> w.WriteByte(0xBBuy)
    | I32ReinterpretF32 -> w.WriteByte(0xBCuy)
    | I64ReinterpretF64 -> w.WriteByte(0xBDuy)
    | F32ReinterpretI32 -> w.WriteByte(0xBEuy)
    | F64ReinterpretI64 -> w.WriteByte(0xBFuy)

    // Sign extension
    | I32Extend8S -> w.WriteByte(0xC0uy)
    | I32Extend16S -> w.WriteByte(0xC1uy)
    | I64Extend8S -> w.WriteByte(0xC2uy)
    | I64Extend16S -> w.WriteByte(0xC3uy)
    | I64Extend32S -> w.WriteByte(0xC4uy)

    // Misc (0xFC prefix)
    | I32TruncSatF32S -> w.WriteByte(0xFCuy); w.WriteU32(0u)
    | I32TruncSatF32U -> w.WriteByte(0xFCuy); w.WriteU32(1u)
    | I32TruncSatF64S -> w.WriteByte(0xFCuy); w.WriteU32(2u)
    | I32TruncSatF64U -> w.WriteByte(0xFCuy); w.WriteU32(3u)
    | I64TruncSatF32S -> w.WriteByte(0xFCuy); w.WriteU32(4u)
    | I64TruncSatF32U -> w.WriteByte(0xFCuy); w.WriteU32(5u)
    | I64TruncSatF64S -> w.WriteByte(0xFCuy); w.WriteU32(6u)
    | I64TruncSatF64U -> w.WriteByte(0xFCuy); w.WriteU32(7u)
    | MemoryInit dataIdx -> w.WriteByte(0xFCuy); w.WriteU32(8u); w.WriteU32(uint32 dataIdx); w.WriteByte(0x00uy)
    | DataDrop dataIdx -> w.WriteByte(0xFCuy); w.WriteU32(9u); w.WriteU32(uint32 dataIdx)
    | MemoryCopy -> w.WriteByte(0xFCuy); w.WriteU32(10u); w.WriteByte(0x00uy); w.WriteByte(0x00uy)
    | MemoryFill -> w.WriteByte(0xFCuy); w.WriteU32(11u); w.WriteByte(0x00uy)

let private writeInstructions (w: Writer) (instrs: Instr list) =
    let pending = Collections.Generic.Stack<struct (byte * Instr list)>()
    let mutable code = instrs
    while not code.IsEmpty || pending.Count <> 0 do
        match code with
        | instr :: rest ->
            match instr with
            | Block(bt, body) | Loop(bt, body) ->
                w.WriteByte(match instr with Block _ -> 0x02uy | _ -> 0x03uy)
                writeBlockType w bt
                pending.Push(struct (0x0Buy, rest))
                code <- body
            | If(bt, yes, no) ->
                w.WriteByte(0x04uy)
                writeBlockType w bt
                pending.Push(struct (0x0Buy, rest))
                if not no.IsEmpty then pending.Push(struct (0x05uy, no))
                code <- yes
            | _ ->
                writeLeaf w instr
                code <- rest
        | [] ->
            let struct (marker, next) = pending.Pop()
            w.WriteByte marker
            code <- next

let writeInstr (w: Writer) (instr: Instr) =
    match instr with
    | Block _ | Loop _ | If _ -> writeInstructions w [instr]
    | _ -> writeLeaf w instr

// ============================================================================
// Section Generation
// ============================================================================

let writeSection (w: Writer) (id: byte) (content: byte[]) =
    w.WriteByte(id)
    w.WriteU32(uint32 content.Length)
    w.WriteBytes(content)

let writeCode (func: Func) : byte[] =
    let cw = Writer()
    // Locals
    cw.WriteVec(func.Locals, fun l ->
        cw.WriteU32(uint32 l.Count)
        writeValType cw l.Type)
    // Body
    writeInstructions cw func.Body
    cw.WriteByte(0x0Buy)  // end

    // Wrap with size
    let body = cw.ToArray()
    let sw = Writer()
    sw.WriteU32(uint32 body.Length)
    sw.WriteBytes(body)
    sw.ToArray()

// ============================================================================
// Module Generation
// ============================================================================

let generate (m: Module) : byte[] =
    let w = Writer()

    // Magic number + version
    w.WriteBytes([| 0x00uy; 0x61uy; 0x73uy; 0x6Duy |])  // \0asm
    w.WriteBytes([| 0x01uy; 0x00uy; 0x00uy; 0x00uy |])  // version 1

    // Type section (1)
    if not (List.isEmpty m.Types) then
        let tw = Writer()
        tw.WriteVec(m.Types, writeFuncType tw)
        writeSection w 1uy (tw.ToArray())

    // Import section (2)
    if not (List.isEmpty m.Imports) then
        let iw = Writer()
        iw.WriteVec(m.Imports, fun imp ->
            iw.WriteName(imp.Module)
            iw.WriteName(imp.Name)
            match imp.Desc with
            | ImportFunc idx -> iw.WriteByte(0x00uy); iw.WriteU32(uint32 idx)
            | ImportTable tt -> iw.WriteByte(0x01uy); writeTableType iw tt
            | ImportMem lim -> iw.WriteByte(0x02uy); writeLimits iw lim
            | ImportGlobal gt -> iw.WriteByte(0x03uy); writeGlobalType iw gt)
        writeSection w 2uy (iw.ToArray())

    // Function section (3)
    if not (List.isEmpty m.Functions) then
        let fw = Writer()
        fw.WriteVec(m.Functions, fun idx -> fw.WriteU32(uint32 idx))
        writeSection w 3uy (fw.ToArray())

    // Table section (4)
    if not (List.isEmpty m.Tables) then
        let tw = Writer()
        tw.WriteVec(m.Tables, writeTableType tw)
        writeSection w 4uy (tw.ToArray())

    // Memory section (5)
    if not (List.isEmpty m.Memories) then
        let mw = Writer()
        mw.WriteVec(m.Memories, writeLimits mw)
        writeSection w 5uy (mw.ToArray())

    // Global section (6)
    if not (List.isEmpty m.Globals) then
        let gw = Writer()
        gw.WriteVec(m.Globals, fun g ->
            writeGlobalType gw g.Type
            for instr in g.Init do writeInstr gw instr
            gw.WriteByte(0x0Buy))
        writeSection w 6uy (gw.ToArray())

    // Export section (7)
    if not (List.isEmpty m.Exports) then
        let ew = Writer()
        ew.WriteVec(m.Exports, fun exp ->
            ew.WriteName(exp.Name)
            match exp.Desc with
            | ExportFunc idx -> ew.WriteByte(0x00uy); ew.WriteU32(uint32 idx)
            | ExportTable idx -> ew.WriteByte(0x01uy); ew.WriteU32(uint32 idx)
            | ExportMem idx -> ew.WriteByte(0x02uy); ew.WriteU32(uint32 idx)
            | ExportGlobal idx -> ew.WriteByte(0x03uy); ew.WriteU32(uint32 idx))
        writeSection w 7uy (ew.ToArray())

    // Start section (8)
    match m.Start with
    | Some idx ->
        let sw = Writer()
        sw.WriteU32(uint32 idx)
        writeSection w 8uy (sw.ToArray())
    | None -> ()

    // Element section (9)
    if not (List.isEmpty m.Elements) then
        let ew = Writer()
        ew.WriteVec(m.Elements, fun elem ->
            ew.WriteU32(uint32 elem.TableIdx)
            for instr in elem.Offset do writeInstr ew instr
            ew.WriteByte(0x0Buy)
            ew.WriteVec(elem.FuncIdxs, fun idx -> ew.WriteU32(uint32 idx)))
        writeSection w 9uy (ew.ToArray())

    // DataCount section (12) — canonical order places it before Code (10)
    match m.DataCount with
    | Some count ->
        let dcw = Writer()
        dcw.WriteU32(uint32 count)
        writeSection w 12uy (dcw.ToArray())
    | None -> ()

    // Code section (10)
    if not (List.isEmpty m.Code) then
        let cw = Writer()
        let codeBodies = m.Code |> List.map writeCode
        cw.WriteU32(uint32 codeBodies.Length)
        for body in codeBodies do cw.WriteBytes(body)
        writeSection w 10uy (cw.ToArray())

    // Data section (11)
    if not (List.isEmpty m.Data) then
        let dw = Writer()
        dw.WriteVec(m.Data, fun d ->
            match d.Offset with
            | None ->
                dw.WriteU32(1u)
            | Some offset ->
                if d.MemIdx = 0 then
                    dw.WriteU32(0u)
                else
                    dw.WriteU32(2u)
                    dw.WriteU32(uint32 d.MemIdx)
                for instr in offset do writeInstr dw instr
                dw.WriteByte(0x0Buy)
            dw.WriteU32(uint32 d.Init.Length)
            dw.WriteBytes(d.Init))
        writeSection w 11uy (dw.ToArray())

    w.ToArray()
