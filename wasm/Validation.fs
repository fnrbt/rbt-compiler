/// Strict, resource-bounded decoder for the native-callable i32 Wasm subset.
module WasmEngine.Validation

open System
open System.Collections.Generic
open System.Text
open WasmEngine.Ast

[<Sealed>]
type ValidatedModule internal (ast: WasmEngine.Ast.Module, table: int[] option) =
    member internal _.Ast = ast
    member internal _.InitialTable = table

let internal moduleAst (m: ValidatedModule) = m.Ast
/// Immutable after validation: null slots are -1; an out-of-bounds initializer
/// makes instantiation fail rather than making the binary invalid.
let internal initialTable (m: ValidatedModule) : int[] option = m.InitialTable

/// Export metadata without instantiating native code.
let exports (m: ValidatedModule) : (string * int * int * bool)[] =
    let ast = moduleAst m
    let types = List.toArray ast.Types
    let functions = List.toArray ast.Functions
    ast.Exports
    |> List.map (fun e ->
        match e.Desc with
        | ExportFunc i ->
            let signature = types.[functions.[i]]
            e.Name, i, signature.Params.Length, not signature.Results.IsEmpty
        | _ -> invalidOp "Validated module contains non-function export")
    |> List.toArray

exception private InvalidWasm of string
let private reject message = raise (InvalidWasm message)

[<Literal>]
let private MaxBytes = 65536
[<Literal>]
let private MaxFunctions = 64 // One bit per function in each call site's target mask.
[<Literal>]
let private MaxTypes = 64
[<Literal>]
let private MaxExports = 64
[<Literal>]
let private MaxNames = 8192
[<Literal>]
let private MaxLocals = 64
[<Literal>]
let private MaxParameters = 16
[<Literal>]
let private MaxInstructions = 4096
[<Literal>]
let private MaxBodyInstructions = 128
[<Literal>]
let private MaxStack = 128
[<Literal>]
let private MaxDynamicCost = 100000L
[<Literal>]
let private MaxCallDepth = 32
[<Literal>]
let private MaxMemoryPages = 4
[<Literal>]
let private MaxGlobals = 64
[<Literal>]
let private MaxDataSegments = 512
[<Literal>]
let private MaxTableEntries = 1024
[<Literal>]
let private MaxElementSegments = 512

/// Bounds are absolute positions in the original input, so no section/body copies occur.
type private Reader(data: byte[], first: int, last: int) =
    let mutable pos = first
    member _.Remaining = last - pos
    member _.Position = pos
    member _.Byte() =
        if pos >= last then reject "Truncated Wasm input"
        let b = data.[pos]
        pos <- pos + 1
        b
    member this.U32() =
        let mutable value = 0u
        let mutable doneReading = false
        let mutable index = 0
        while not doneReading do
            let b = this.Byte()
            let bits = uint32 (b &&& 0x7fuy)
            if index = 4 && (bits > 15u || b &&& 0x80uy <> 0uy) then reject "Invalid u32 LEB"
            value <- value ||| (bits <<< (7 * index))
            doneReading <- b &&& 0x80uy = 0uy
            index <- index + 1
        value
    member this.Count(limit: int) =
        let count = this.U32()
        if count > uint32 limit then reject "Wasm count exceeds limit"
        int count
    member this.I32() =
        let mutable value = 0u
        let mutable byteValue = 0uy
        let mutable index = 0
        let mutable doneReading = false
        while not doneReading do
            byteValue <- this.Byte()
            let bits = uint32 (byteValue &&& 0x7fuy)
            if index = 4 && (byteValue &&& 0x80uy <> 0uy ||
                            (bits &&& 0x70u) <> (if bits &&& 8u <> 0u then 0x70u else 0u)) then
                reject "Invalid i32 LEB"
            value <- value ||| (bits <<< (7 * index))
            doneReading <- byteValue &&& 0x80uy = 0uy
            index <- index + 1
        let width = 7 * index
        if width < 32 && byteValue &&& 0x40uy <> 0uy then value <- value ||| (UInt32.MaxValue <<< width)
        int32 value
    member this.I32ConstValue() =
        if this.Byte() <> 0x41uy then reject "Expected i32.const in Wasm initializer"
        let value = this.I32()
        if this.Byte() <> 0x0buy then reject "Expected end of Wasm initializer"
        value
    member this.I32ConstExpr() = [I32Const (this.I32ConstValue())]
    member this.Limits(kind, limit) : Limits =
        let flags = this.Byte()
        if flags > 1uy then reject ("Unsupported Wasm " + kind + " limits")
        let minimum = this.Count(limit)
        let maximum = if flags = 1uy then Some (this.Count(limit)) else None
        match maximum with
        | Some n when n < minimum -> reject ("Invalid Wasm " + kind + " limits")
        | _ -> { Min = minimum; Max = maximum }
    member this.ByteVector() =
        let length = this.Count(MaxBytes)
        if length > this.Remaining then reject "Truncated Wasm byte vector"
        let bytes = ReadOnlySpan<byte>(data, pos, length).ToArray()
        pos <- pos + length
        bytes
    member this.Name() =
        let length = this.Count(MaxNames)
        if length > this.Remaining then reject "Truncated Wasm name"
        let decoder = UTF8Encoding(false, true)
        let text =
            try decoder.GetString(data, pos, length)
            with :? DecoderFallbackException -> reject "Invalid UTF-8 name"
        pos <- pos + length
        text
    member this.Slice(length: int) =
        if length > this.Remaining then reject "Truncated Wasm section"
        let slice = Reader(data, pos, pos + length)
        pos <- pos + length
        slice
    member _.SkipRemaining() = pos <- last
    member _.Finish() =
        if pos <> last then reject "Trailing bytes in Wasm section or body"

let private vec (r: Reader) limit readElement =
    let count = r.Count(limit)
    Array.init count (fun _ -> readElement ())

let private typeIndex (types: FuncType[]) (r: Reader) =
    let index = r.U32()
    if index >= uint32 types.Length then reject "Invalid function type index"
    int index

type private ControlFrame = {
    Floor: int
    Result: int
    IsIf: bool
    IsLoop: bool
    ParentPolymorphic: bool
    Parent: ResizeArray<Instr>
    ThenBody: ResizeArray<Instr>
    mutable ElseSeen: bool
}

let private decodeBody (types: FuncType[]) (functionTypes: int[]) (globals: Global[]) hasMemory hasTable (tableTargets: uint64[]) (index: int) (r: Reader) =
    let signature = types.[functionTypes.[index]]
    let locals = vec r MaxLocals (fun () ->
        let count = r.Count(MaxLocals)
        if r.Byte() <> 0x7fuy then reject "Only i32 locals are supported"
        { Count = count; Type = I32 })
    let localCount = Array.sumBy (fun l -> l.Count) locals
    if localCount + signature.Params.Length > MaxLocals then reject "Too many Wasm locals"
    let mutable stack = 0
    let mutable polymorphic = false
    let mutable instructions = 0
    let calls = ResizeArray<uint64>()
    let frames = ResizeArray<ControlFrame>()
    let mutable body = ResizeArray<Instr>()
    let mutable ended = false
    while not ended do
        instructions <- instructions + 1
        if instructions > MaxBodyInstructions then reject "Too many Wasm instructions in one function"
        let op = r.Byte()
        let immediateStart = r.Position
        let emit instr = body.Add instr
        let floor = if frames.Count = 0 then 0 else frames.[frames.Count - 1].Floor
        // Only the current arm becomes polymorphic after an unconditional
        // transfer. Entering a nested frame starts a fresh, typed stack.
        let require count =
            if not polymorphic && stack - count < floor then reject "Wasm operand stack underflow"
        let pop count =
            require count
            stack <- max floor (stack - count)
        let push () =
            stack <- stack + 1
            if stack > MaxStack then reject "Wasm operand stack exceeds limit"
        let terminate () =
            stack <- floor
            polymorphic <- true
        let checkEnd frameFloor result =
            if stack > frameFloor + result || (not polymorphic && stack <> frameFloor + result) then
                reject "Wrong Wasm block result stack"
        let label depth =
            if depth > uint32 frames.Count then reject "Invalid Wasm branch depth"
            if depth = uint32 frames.Count then None
            else Some frames.[frames.Count - 1 - int depth]
        let labelArity target =
            match target with
            | None -> signature.Results.Length
            | Some frame -> if frame.IsLoop then 0 else frame.Result
        let branch target =
            let arity = labelArity target
            pop arity
            terminate ()
        let local () =
            let n = r.U32()
            if n >= uint32 (localCount + signature.Params.Length) then reject "Invalid Wasm local index"
            int n
        let globalIndex () =
            let n = r.U32()
            if n >= uint32 globals.Length then reject "Invalid Wasm global index"
            int n
        let call (callee: FuncType) =
            pop callee.Params.Length
            if not callee.Results.IsEmpty then push ()
        let memarg naturalAlignment =
            if not hasMemory then reject "Wasm memory instruction requires a memory"
            let alignment = r.U32()
            if alignment > uint32 naturalAlignment then reject "Invalid Wasm memory alignment"
            // Offset is an int in the shared AST; preserve all 32 bits for unsigned address arithmetic.
            let offset = int32 (r.U32()) |> int
            { Align = int alignment; Offset = offset }
        match op with
        | 0x0buy ->
            if frames.Count = 0 then
                checkEnd 0 signature.Results.Length
                ended <- true
            else
                let frame = frames.[frames.Count - 1]
                checkEnd frame.Floor frame.Result
                if frame.IsIf && frame.Result <> 0 && not frame.ElseSeen then
                    reject "Value-producing Wasm if requires else"
                frames.RemoveAt(frames.Count - 1)
                let blockType = if frame.Result = 0 then BlockEmpty else BlockVal I32
                let nested =
                    if frame.IsIf then
                        If(blockType, List.ofSeq frame.ThenBody,
                           if frame.ElseSeen then List.ofSeq body else [])
                    elif frame.IsLoop then Loop(blockType, List.ofSeq body)
                    else Block(blockType, List.ofSeq body)
                body <- frame.Parent
                emit nested
                stack <- frame.Floor + frame.Result
                polymorphic <- frame.ParentPolymorphic
        | 0x05uy ->
            if frames.Count = 0 then reject "Unexpected Wasm else"
            let frame = frames.[frames.Count - 1]
            if not frame.IsIf || frame.ElseSeen then reject "Unexpected Wasm else"
            checkEnd frame.Floor frame.Result
            frame.ElseSeen <- true
            stack <- frame.Floor
            polymorphic <- false
            body <- ResizeArray<Instr>()
        | 0x02uy | 0x03uy | 0x04uy ->
            let blockType = r.Byte()
            let result =
                match blockType with
                | 0x40uy -> 0
                | 0x7fuy -> 1
                | _ -> reject "Only empty and i32 Wasm block types are supported"
            let isIf = op = 0x04uy
            if isIf then pop 1
            let nested = ResizeArray<Instr>()
            frames.Add { Floor = stack; Result = result; IsIf = isIf; IsLoop = op = 0x03uy
                         ParentPolymorphic = polymorphic
                         Parent = body; ThenBody = nested; ElseSeen = false }
            polymorphic <- false
            body <- nested
        | 0x00uy -> emit Unreachable; terminate ()
        | 0x0cuy ->
            let depth = r.U32()
            let target = label depth
            branch target
            emit (Br(int depth))
        | 0x0duy ->
            let depth = r.U32()
            let target = label depth
            pop 1
            let arity = labelArity target
            pop arity
            for _ = 1 to arity do push ()
            emit (BrIf(int depth))
        | 0x0euy ->
            let count = r.Count(MaxBodyInstructions)
            let targets = Array.init count (fun _ -> r.U32())
            let defaultTarget = r.U32()
            let fallback = label defaultTarget
            let defaultArity = labelArity fallback
            for depth in targets do
                let target = label depth
                if labelArity target <> defaultArity then
                    reject "Wasm branch table target arity mismatch"
            pop 1
            branch fallback
            emit (BrTable(List.ofArray (Array.map int targets), int defaultTarget))
            instructions <- instructions + count
        | 0x0fuy ->
            branch None
            emit Return
        | 0x01uy -> emit Nop
        | 0x1auy -> pop 1; emit Drop
        | 0x20uy -> let n = local () in push (); emit (LocalGet n)
        | 0x21uy -> let n = local () in pop 1; emit (LocalSet n)
        | 0x22uy -> let n = local () in pop 1; push (); emit (LocalTee n)
        | 0x23uy -> let n = globalIndex () in push (); emit (GlobalGet n)
        | 0x24uy ->
            let n = globalIndex ()
            if not globals.[n].Type.Mutable then reject "Cannot set immutable Wasm global"
            pop 1
            emit (GlobalSet n)
        | 0x41uy -> let n = r.I32() in push (); emit (I32Const n)
        | 0x28uy -> let arg = memarg 2 in pop 1; push (); emit (I32Load arg)
        | 0x2cuy -> let arg = memarg 0 in pop 1; push (); emit (I32Load8S arg)
        | 0x2duy -> let arg = memarg 0 in pop 1; push (); emit (I32Load8U arg)
        | 0x2euy -> let arg = memarg 1 in pop 1; push (); emit (I32Load16S arg)
        | 0x2fuy -> let arg = memarg 1 in pop 1; push (); emit (I32Load16U arg)
        | 0x36uy -> let arg = memarg 2 in pop 2; emit (I32Store arg)
        | 0x3auy -> let arg = memarg 0 in pop 2; emit (I32Store8 arg)
        | 0x3buy -> let arg = memarg 1 in pop 2; emit (I32Store16 arg)
        | 0x3fuy ->
            if not hasMemory then reject "Wasm memory instruction requires a memory"
            if r.Byte() <> 0uy then reject "Invalid Wasm memory index"
            push (); emit MemorySize
        | 0x10uy ->
            let target = r.U32()
            if target >= uint32 functionTypes.Length then reject "Invalid direct call index"
            let target = int target
            let callee = types.[functionTypes.[target]]
            call callee
            calls.Add(1UL <<< target)
            emit (Call target)
        | 0x11uy ->
            let signatureIndex = typeIndex types r
            if r.U32() <> 0u || not hasTable then reject "Invalid Wasm call_indirect table index"
            pop 1 // table slot, above the arguments
            call types.[signatureIndex]
            calls.Add tableTargets.[signatureIndex]
            emit (CallIndirect(signatureIndex, 0))
        | 0x45uy -> pop 1; push (); emit I32Eqz
        | 0x46uy -> pop 2; push (); emit I32Eq
        | 0x47uy -> pop 2; push (); emit I32Ne
        | 0x48uy -> pop 2; push (); emit I32LtS
        | 0x49uy -> pop 2; push (); emit I32LtU
        | 0x4auy -> pop 2; push (); emit I32GtS
        | 0x4buy -> pop 2; push (); emit I32GtU
        | 0x4cuy -> pop 2; push (); emit I32LeS
        | 0x4duy -> pop 2; push (); emit I32LeU
        | 0x4euy -> pop 2; push (); emit I32GeS
        | 0x4fuy -> pop 2; push (); emit I32GeU
        | 0x67uy -> pop 1; push (); emit I32Clz
        | 0x68uy -> pop 1; push (); emit I32Ctz
        | 0x69uy -> pop 1; push (); emit I32Popcnt
        | 0x6auy -> pop 2; push (); emit I32Add
        | 0x6buy -> pop 2; push (); emit I32Sub
        | 0x6cuy -> pop 2; push (); emit I32Mul
        | 0x6duy -> pop 2; push (); emit I32DivS
        | 0x6euy -> pop 2; push (); emit I32DivU
        | 0x6fuy -> pop 2; push (); emit I32RemS
        | 0x70uy -> pop 2; push (); emit I32RemU
        | 0x71uy -> pop 2; push (); emit I32And
        | 0x72uy -> pop 2; push (); emit I32Or
        | 0x73uy -> pop 2; push (); emit I32Xor
        | 0x74uy -> pop 2; push (); emit I32Shl
        | 0x75uy -> pop 2; push (); emit I32ShrS
        | 0x76uy -> pop 2; push (); emit I32ShrU
        | 0x77uy -> pop 2; push (); emit I32Rotl
        | 0x78uy -> pop 2; push (); emit I32Rotr
        | 0xc0uy -> pop 1; push (); emit I32Extend8S
        | 0xc1uy -> pop 1; push (); emit I32Extend16S
        | _ -> reject (sprintf "Unsupported Wasm opcode 0x%02x" op)
        instructions <- instructions + r.Position - immediateStart
        if instructions > MaxBodyInstructions then reject "Too many Wasm instructions in one function"
    r.Finish()
    { TypeIdx = functionTypes.[index]; Locals = List.ofArray locals; Body = List.ofSeq body }, calls.ToArray(), instructions + localCount + signature.Params.Length

// Each site contributes its most expensive possible callee, not the sum of
// mutually exclusive targets. Repeated calls remain separate sites.
let private validateCalls (edges: uint64[][]) (weights: int[]) =
    let state = Array.zeroCreate<byte> edges.Length
    let cost = Array.zeroCreate<int64> edges.Length
    let depth = Array.zeroCreate<int> edges.Length
    let rec visit index =
        if state.[index] = 1uy then reject "Recursive Wasm calls are unsupported"
        if state.[index] = 0uy then
            state.[index] <- 1uy
            let mutable total = int64 weights.[index]
            let mutable maxDepth = 1
            for site in edges.[index] do
                let mutable remaining = site
                let mutable worst = 0L
                while remaining <> 0UL do
                    let target = Numerics.BitOperations.TrailingZeroCount remaining
                    remaining <- remaining &&& (remaining - 1UL)
                    visit target
                    maxDepth <- max maxDepth (1 + depth.[target])
                    worst <- max worst cost.[target]
                if maxDepth > MaxCallDepth then reject "Wasm call depth exceeds limit"
                total <- total + worst
                if total > MaxDynamicCost then reject "Wasm expanded call cost exceeds limit"
            cost.[index] <- total
            depth.[index] <- maxDepth
            state.[index] <- 2uy
    for i = 0 to edges.Length - 1 do visit i

let private indirectTargets (types: FuncType[]) (functions: int[]) (table: int[] option) =
    let targets = Array.zeroCreate<uint64> types.Length
    match table with
    | Some slots when slots.Length > 0 ->
        let mutable initialized = 0UL
        for index in slots do
            if index >= 0 then initialized <- initialized ||| (1UL <<< index)
        while initialized <> 0UL do
            let index = Numerics.BitOperations.TrailingZeroCount initialized
            initialized <- initialized &&& (initialized - 1UL)
            let signature = types.[functions.[index]]
            for t = 0 to types.Length - 1 do
                if types.[t] = signature then targets.[t] <- targets.[t] ||| (1UL <<< index)
    | _ -> ()
    targets

let private decode (data: byte[]) =
    if isNull data then reject "Null Wasm input"
    if data.Length > MaxBytes then reject "Wasm module exceeds 64 KiB"
    let r = Reader(data, 0, data.Length)
    for b in [| 0uy; 97uy; 115uy; 109uy; 1uy; 0uy; 0uy; 0uy |] do
        if r.Byte() <> b then reject "Invalid Wasm magic or version"
    let mutable types = [||]
    let mutable functions = [||]
    let mutable tables: TableType[] = [||]
    let mutable table = Some Array.empty<int>
    let mutable elements: Elem list = []
    let mutable memories: MemType[] = [||]
    let mutable globals: Global[] = [||]
    let mutable segments: Data list = []
    let mutable exports = [||]
    let mutable code = [||]
    let mutable lastSection = 0
    while r.Remaining > 0 do
        let section = int (r.Byte())
        let length = r.Count(MaxBytes)
        let s = r.Slice(length)
        if section <> 0 then
            if section > 11 || section <= lastSection then reject "Unsupported, duplicate, or unordered Wasm section"
            lastSection <- section
        match section with
        | 0 -> ignore (s.Name()); s.SkipRemaining() // Custom metadata is inert.
        | 1 ->
            types <- vec s MaxTypes (fun () ->
                if s.Byte() <> 0x60uy then reject "Invalid Wasm function type"
                let ps = vec s MaxParameters (fun () -> if s.Byte() = 0x7fuy then I32 else reject "Only i32 parameters are supported")
                let rs = vec s 1 (fun () -> if s.Byte() = 0x7fuy then I32 else reject "Only i32 results are supported")
                { Params = List.ofArray ps; Results = List.ofArray rs })
        | 3 -> functions <- vec s MaxFunctions (fun () -> typeIndex types s)
        | 4 ->
            tables <- vec s 1 (fun () ->
                if s.Byte() <> 0x70uy then reject "Only Wasm funcref tables are supported"
                let limits = s.Limits("table", MaxTableEntries)
                table <- Some (Array.create limits.Min -1)
                { ElemType = 0x70uy; Limits = limits })
        | 5 ->
            memories <- vec s 1 (fun () -> s.Limits("memory", MaxMemoryPages))
        | 6 ->
            globals <- vec s MaxGlobals (fun () ->
                if s.Byte() <> 0x7fuy then reject "Only i32 globals are supported"
                let mutability = s.Byte()
                if mutability > 1uy then reject "Invalid Wasm global mutability"
                { Type = { ValType = I32; Mutable = mutability = 1uy }; Init = s.I32ConstExpr() })
        | 7 ->
            let names = HashSet<string>(StringComparer.Ordinal)
            exports <- vec s MaxExports (fun () ->
                let name = s.Name()
                if not (names.Add name) then reject "Duplicate Wasm export name"
                if s.Byte() <> 0uy then reject "Only function exports are supported"
                let index = s.U32()
                if index >= uint32 functions.Length then reject "Invalid Wasm export index"
                { Name = name; Desc = ExportFunc(int index) })
        | 9 ->
            elements <- List.init (s.Count(MaxElementSegments)) (fun _ ->
                if tables.Length = 0 then reject "Active Wasm element segment requires a table"
                let flags = s.U32()
                match flags with
                | 0u -> ()
                | 2u -> if s.U32() <> 0u then reject "Invalid Wasm element table index"
                | _ -> reject "Only active Wasm function-index element segments are supported"
                let offset = s.I32ConstValue()
                if flags = 2u && s.Byte() <> 0uy then reject "Invalid Wasm element kind"
                let count = s.Count(s.Remaining)
                match table with
                | Some slots when uint32 offset > uint32 slots.Length || count > slots.Length - int offset ->
                    table <- None
                | _ -> ()
                let indices = List.init count (fun i ->
                    let index = s.U32()
                    if index >= uint32 functions.Length then reject "Invalid Wasm element function index"
                    match table with
                    | Some slots -> slots.[int offset + i] <- int index
                    | None -> ()
                    int index)
                { TableIdx = 0; Offset = [I32Const offset]; FuncIdxs = indices })
        | 10 ->
            code <- vec s MaxFunctions (fun () ->
                let length = s.Count(MaxBytes)
                s.Slice(length))
        | 11 ->
            segments <- List.init (s.Count(MaxDataSegments)) (fun _ ->
                if memories.Length = 0 then reject "Active Wasm data requires a memory"
                match s.U32() with
                | 0u -> ()
                | 2u -> if s.U32() <> 0u then reject "Invalid Wasm data memory index"
                | _ -> reject "Only active Wasm data segments are supported"
                let offset = s.I32ConstExpr()
                { MemIdx = 0; Offset = offset; Init = s.ByteVector() })
        | _ -> reject (sprintf "Unsupported Wasm section %d" section)
        s.Finish()
    if functions.Length <> code.Length then reject "Wasm function/code count mismatch"
    let tableTargets = if tables.Length = 0 then Array.empty else indirectTargets types functions table
    let edges = Array.zeroCreate<uint64[]> code.Length
    let weights = Array.zeroCreate<int> code.Length
    let bodies = Array.init code.Length (fun i ->
        let body, calls, weight = decodeBody types functions globals (memories.Length <> 0) (tables.Length <> 0) tableTargets i code.[i]
        edges.[i] <- calls
        weights.[i] <- weight
        body)
    if Array.sumBy int64 weights > int64 MaxInstructions then reject "Too many total Wasm instructions"
    validateCalls edges weights
    let ast = { emptyModule with
                    Types = List.ofArray types
                    Functions = List.ofArray functions
                    Tables = List.ofArray tables
                    Elements = elements
                    Memories = List.ofArray memories
                    Globals = List.ofArray globals
                    Data = segments
                    Exports = List.ofArray exports
                    Code = List.ofArray bodies }
    ValidatedModule(ast, table)

/// Decode and fully validate before a module can reach the native compiler.
let validate (data: byte[]) : Result<ValidatedModule, string> =
    try Ok (decode data)
    with InvalidWasm message -> Error message
