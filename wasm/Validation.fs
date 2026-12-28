/// Strict, resource-bounded decoder for native Wasm.
module WasmEngine.Validation

open System
open System.Collections.Generic
open System.Text
open WasmEngine.Ast
open WasmEngine.WasmIR

type private FunctionLoops =
    { Sites: LoopSite[]
      Shapes: StackCell[]
      Locals: ValType[]
      Control: ControlFloor[]
      Cells: int }

let internal moduleAst (m: WasmIR.Module) = m.Ast
/// Immutable after validation: null slots are -1; an out-of-bounds initializer
/// makes instantiation fail rather than making the binary invalid.
let internal initialTable (m: WasmIR.Module) : int[] option = m.InitialTable
/// Fixed work charged on each checked function entry, indexed by module function index.
let internal functionCharges (m: WasmIR.Module) : int[] = m.FunctionCharges

/// All validated loop sites, ordered by function index and then pre-order.
/// Includes control-unreachable loops with Reachable = false.
/// Allocates the concatenation; the compiler path should use
/// functionLoopSites or the internal per-function arrays.
let loopSites (m: WasmIR.Module) : LoopSite[] =
    let sitesByFunction = m.LoopSitesByFunction
    let total = Array.sumBy (fun (sites: LoopSite[]) -> sites.Length) sitesByFunction
    let result = Array.create total Unchecked.defaultof<LoopSite>
    let mutable position = 0
    for sites in sitesByFunction do
        Array.blit sites 0 result position sites.Length
        position <- position + sites.Length
    result

/// Loop sites of one module function, the shared validated array (do not
/// mutate); empty for imports or an unknown index. No copy.
let functionLoopSites (m: WasmIR.Module) (functionIndex: int) : LoopSite[] =
    if functionIndex < 0 || functionIndex >= m.LoopSitesByFunction.Length then Array.empty
    else m.LoopSitesByFunction.[functionIndex]

/// Assembly-local read of one shared stack cell. A consumer copies a header
/// prefix by walking Parent exactly StackHeight (or BranchArgCount) times and
/// writing at height-1-slot, with no allocation and no reverse pass.
let internal tryStackCell (m: WasmIR.Module) (functionIndex: int) (index: int) : StackCell voption =
    if functionIndex < 0 || functionIndex >= m.StackCells.Length then ValueNone
    else
        let cells = m.StackCells.[functionIndex]
        if index <= 0 || index > cells.Length then ValueNone else ValueSome cells.[index - 1]

/// Fill bottom-to-top from a shared shape chain, allocating exactly `height`
/// entries. The shape index is an arena ordinal, unrelated to stack height.
let private shapeTypes (cells: StackCell[]) (top: int) (height: int) : ValType[] =
    if height <= 0 || top <= 0 || top > cells.Length then Array.empty
    else
        let types = Array.zeroCreate<ValType> height
        let mutable index = top
        let mutable slot = height - 1
        let mutable ok = true
        while ok && slot >= 0 do
            if index <= 0 || index > cells.Length then ok <- false
            else
                let cell = cells.[index - 1]
                match cell.Type with
                | ValueSome t ->
                    types.[slot] <- t
                    slot <- slot - 1
                    index <- cell.Parent
                | ValueNone -> ok <- false
        if not ok || index <> 0 then Array.empty else types

/// Operand-stack types at the loop header, bottom to top. These are the
/// operands already present when the loop opcode is reached (the implicit
/// prefix the body must not disturb); empty for an unreachable loop.
/// Allocates exactly StackHeight entries; the compiler path may instead walk
/// the internal shared cells.
let loopStackTypes (m: WasmIR.Module) (site: LoopSite) : ValType[] =
    if not site.Reachable || site.FunctionIndex < 0 || site.FunctionIndex >= m.StackCells.Length then Array.empty
    else shapeTypes m.StackCells.[site.FunctionIndex] site.StackShape site.StackHeight

/// Types a branch to this loop label must carry, bottom to top. This Wasm
/// subset has no loop parameters, so the result is empty; unreachable loops
/// also report empty.
let loopBranchArgTypes (m: WasmIR.Module) (site: LoopSite) : ValType[] =
    if not site.Reachable || site.FunctionIndex < 0 || site.FunctionIndex >= m.StackCells.Length then Array.empty
    else shapeTypes m.StackCells.[site.FunctionIndex] site.BranchArgs site.BranchArgCount

/// Local types (parameters first, then declared locals) of the function that
/// defines the loop. The array is shared by every loop in that function.
let loopLocalTypes (m: WasmIR.Module) (site: LoopSite) : ValType[] =
    if site.FunctionIndex < 0 || site.FunctionIndex >= m.LocalTypes.Length then Array.empty
    else m.LocalTypes.[site.FunctionIndex]

/// Local types of one module function; empty for imports or an unknown index.
let functionLocalTypes (m: WasmIR.Module) (functionIndex: int) : ValType[] =
    if functionIndex < 0 || functionIndex >= m.LocalTypes.Length then Array.empty
    else m.LocalTypes.[functionIndex]

/// Absolute operand-stack heights of the control frames enclosing a loop,
/// outermost to innermost. Length is site.ControlDepth; a loop directly in the
/// function body yields an empty array. Allocates exactly ControlDepth entries.
/// A side entry uses these to split the validated header prefix back into the
/// continuation stack of each enclosing construct.
let loopFrameFloors (m: WasmIR.Module) (site: LoopSite) : int[] =
    if site.FunctionIndex < 0 || site.FunctionIndex >= m.ControlFloors.Length then Array.empty
    else
        let nodes = m.ControlFloors.[site.FunctionIndex]
        let depth = site.ControlDepth
        if depth < 0 || depth = 0 then Array.empty
        elif site.Enclosing <= 0 || site.Enclosing > nodes.Length then Array.empty
        else
            let floors = Array.zeroCreate depth
            let mutable index = site.Enclosing
            let mutable slot = depth - 1
            let mutable ok = true
            while ok && slot >= 0 do
                if index <= 0 || index > nodes.Length then ok <- false
                else
                    let node = nodes.[index - 1]
                    floors.[slot] <- node.Floor
                    slot <- slot - 1
                    index <- node.Parent
            // An unreachable loop still has lexical frames; a chain shorter
            // than ControlDepth would mean the metadata no longer matches.
            if not ok || slot <> -1 then Array.empty else floors

/// Retained loop-metadata cells (site records, shared stack cells, local type
/// entries and shared control-spine nodes). Grows linearly with validated body
/// size, not per instruction copies of the operand stack or control path.
let loopMetadataCells (m: WasmIR.Module) : int = m.LoopMetadataCells

/// Pre-order identities of every Loop node in one function body, in the same
/// convention the validator records: (InstructionId, SiteId). It lets a
/// consumer match a source `Loop` node to a validated site without changing
/// lowering or runtime semantics.
let loopSiteIds (body: Instr list) : (int * int)[] =
    let result = ResizeArray<int * int>()
    let mutable nodeId = 0
    let mutable siteId = 0
    body |> iterInstrsWithDepth (fun _ instr ->
        let id = nodeId
        nodeId <- nodeId + 1
        match instr with
        | Loop _ ->
            result.Add((id, siteId))
            siteId <- siteId + 1
        | _ -> ())
    result.ToArray()

/// In export-section order; several names may refer to the same export target.
[<RequireQualifiedAccess>]
type ExportDescriptor =
    | Function of name: string * index: int * signature: CallableSignature
    | Memory of name: string
    | Table of name: string

let exports (m: WasmIR.Module) : ExportDescriptor[] =
    let ast = moduleAst m
    ast.Exports
    |> List.map (fun e ->
        match e.Desc with
        | ExportFunc i -> ExportDescriptor.Function(e.Name, i, m.CallableSignatures.[i])
        | ExportMem 0 -> ExportDescriptor.Memory e.Name
        | ExportTable 0 -> ExportDescriptor.Table e.Name
        | _ -> invalidOp "Validated module contains an unsupported export")
    |> List.toArray

exception private InvalidWasm of string
let private reject message = raise (InvalidWasm message)

// Admission limits: the WebAssembly JS-API implementation limits
// (https://webassembly.github.io/spec/js-api/#limits). A module over one of
// them is rejected with a CompileError, as engines do. Where this engine cannot
// meet a limit, its own lower limit follows with the reason.

/// JS-API: module size 1 GiB.
[<Literal>]
let MaxModuleBytes = 1073741824
[<Literal>]
let private MaxTypes = 1000000
[<Literal>]
let private MaxFunctions = 1000000
[<Literal>]
let private MaxImports = 1000000
[<Literal>]
let private MaxExports = 1000000
[<Literal>]
let private MaxGlobals = 1000000
[<Literal>]
let private MaxDataSegments = 100000
/// JS-API: table size, and the entries of one table initialization.
[<Literal>]
let private MaxTableEntries = 10000000
/// JS-API: a wasm32 memory's minimum and maximum (4 GiB).
[<Literal>]
let MaxMemoryPages = 65536
[<Literal>]
let private MaxParameters = 1000
[<Literal>]
let private MaxResults = 1000
/// JS-API: function body size, including its local declarations.
[<Literal>]
let private MaxBodyBytes = 7654321
/// JS-API: locals of a function, including its parameters.
[<Literal>]
let private MaxLocals = 50000

// Not JS-API limits, so bounded only by this implementation:
/// Open blocks/loops/ifs in one body. The spec sets none; both tiers compile
/// structured control recursively on a 256 MiB compile stack, measured at this
/// depth (wasm/Program.fs, admission limits).
[<Literal>]
let private MaxControlNesting = 10000
/// Operand stack height in one body. The spec sets none; a frame holds one
/// 8-byte slot per operand, so the native frame limit (Compile.fs) is what
/// really bounds it.
[<Literal>]
let private MaxStack = 65536
/// The JS boundary of this engine (WebAssembly.js) packs at most 32 arguments
/// of an exported or imported function into its invocation packet.
[<Literal>]
let private MaxHostParameters = 32

/// What is decoded: a module to compile, or only checked (WebAssembly.validate).
/// Both apply the same limits; only a module to compile is checked against the
/// JS boundary this engine supports.
type private DecodeMode =
    | Compile
    | CheckOnly
    member m.Emits = m <> CheckOnly

/// A wasm32 maximum is a declaration, not a reservation or a promise that grow
/// succeeds: no declared maximum means the wasm32 limit. Exported memory is a
/// JS ArrayBuffer whose size the realm's heap budget bounds at instantiation
/// and growth (app/src/BrowserWasm.fs), not here.
let internal memoryMaxPages (m: WasmIR.Module) =
    match m.Memory with
    | None -> 0
    | Some memory -> defaultArg memory.Max MaxMemoryPages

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
    member this.F32() =
        if this.Remaining < 4 then reject "Truncated f32 constant"
        let value = Buffers.Binary.BinaryPrimitives.ReadSingleLittleEndian(ReadOnlySpan<byte>(data, pos, 4))
        pos <- pos + 4
        value
    member this.F64() =
        if this.Remaining < 8 then reject "Truncated f64 constant"
        let value = Buffers.Binary.BinaryPrimitives.ReadDoubleLittleEndian(ReadOnlySpan<byte>(data, pos, 8))
        pos <- pos + 8
        value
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
    /// A count with a JS-API (or implementation) limit: the message names both.
    member this.Count(limit: int, what: string) =
        let count = this.U32()
        if count > uint32 limit then reject (sprintf "Wasm %s (%d) exceeds the limit of %d" what count limit)
        int count
    /// A count bounded only by the bytes that remain: each element takes at least one.
    member this.Elements() =
        let count = this.U32()
        if count > uint32 this.Remaining then reject "Truncated Wasm vector"
        int count
    member private this.SignedLeb(width: int) =
        let mutable value = 0UL
        let mutable shift = 0
        let mutable b = 0uy
        let mutable more = true
        while more do
            b <- this.Byte()
            let payload = int (b &&& 0x7fuy)
            more <- b &&& 0x80uy <> 0uy
            let remaining = width - shift
            if remaining < 7 then
                // At the last possible byte, unused bits must repeat the sign bit.
                let signMask = (0x7f <<< (remaining - 1)) &&& 0x7f
                let signBits = payload &&& signMask
                if more || (signBits <> 0 && signBits <> signMask) then reject (sprintf "Invalid i%d LEB" width)
            value <- value ||| (uint64 payload <<< shift)
            shift <- shift + 7
        if shift < 64 && b &&& 0x40uy <> 0uy then value <- value ||| (UInt64.MaxValue <<< shift)
        int64 value
    member this.I32() = int32 (this.SignedLeb(32))
    member this.I64() = this.SignedLeb(64)
    member this.I32ConstValue() =
        if this.Byte() <> 0x41uy then reject "Expected i32.const in Wasm initializer"
        let value = this.I32()
        if this.Byte() <> 0x0buy then reject "Expected end of Wasm initializer"
        value
    member this.I32ConstExpr() = [I32Const (this.I32ConstValue())]
    member this.Limits(kind, limit) : Limits =
        let flags = this.Byte()
        if kind = "memory" then
            if flags = 2uy || flags > 3uy then reject ("Unsupported Wasm " + kind + " limits")
        elif flags > 1uy then
            reject ("Unsupported Wasm " + kind + " limits")
        let minimum = this.Count(limit)
        let maximum = if (flags &&& 1uy) <> 0uy then Some (this.Count(limit)) else None
        let shared = flags = 3uy
        match maximum with
        | Some n when n < minimum -> reject ("Invalid Wasm " + kind + " limits")
        | _ -> { Min = minimum; Max = maximum; Shared = shared }
    member this.ByteVector(retain) =
        let length = this.Count(this.Remaining)
        if length > this.Remaining then reject "Truncated Wasm byte vector"
        let bytes = if retain then ReadOnlySpan<byte>(data, pos, length).ToArray() else Array.empty
        pos <- pos + length
        bytes
    member this.Name() =
        let length = this.Elements()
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

let private valueType = function
    | 0x7fuy -> I32
    | 0x7euy -> I64
    | 0x7duy -> F32
    | 0x7cuy -> F64
    | _ -> reject "Unsupported Wasm value type"

/// Only control instructions need a location. Marks are sparse, in append
/// order; finalizing a sequence attaches each location while constructing the
/// same cons cells that become its AST, without revisiting any suffix.
type private InstructionSequence =
    { Instructions: ResizeArray<Instr>
      mutable Marks: ResizeArray<struct (int * int * int)> }

let private instructionSequence () =
    { Instructions = ResizeArray<Instr>(); Marks = null }

type private ControlFrame = {
    Floor: int
    Result: ValType voption
    IsIf: bool
    IsLoop: bool
    ParentPolymorphic: bool
    /// Reachability of the enclosing sequence at this frame's opening opcode.
    /// Unlike Polymorphic, it survives entry into nested blocks so a loop in
    /// dead code stays marked unreachable at any depth.
    ParentReachable: bool
    /// A reachable branch targets this frame's end label (never a loop, whose
    /// label is a continue).
    mutable Exited: bool
    /// Fallthrough of the then arm, captured at `else`, for if exits.
    mutable ThenFallthrough: bool
    Parent: InstructionSequence
    mutable ThenBody: Instr list
    ControlIndex: int
    LoopIndex: int
    NestedLoopStart: int
    mutable ElseSeen: bool
}

let private decodeBody (mode: DecodeMode) (types: FuncType[]) (popOrder: ValType list[]) (functionTypes: int[]) (globals: Global[]) hasMemory hasTable (dataCount: int option) (index: int) (r: Reader) =
    let signature = types.[functionTypes.[index]]
    // Sum in 64 bits: up to 50,000 groups of up to 50,000 locals each.
    let mutable declared = int64 signature.Params.Length
    let locals = vec r MaxLocals (fun () ->
        let count = r.Count(MaxLocals, "local count")
        declared <- declared + int64 count
        if declared > int64 MaxLocals then reject (sprintf "Wasm function has more than %d locals (including parameters)" MaxLocals)
        { Count = count; Type = valueType (r.Byte()) })
    let localCount = Array.sumBy (fun l -> l.Count) locals
    let localTypes = Array.zeroCreate (localCount + signature.Params.Length)
    let mutable nextLocal = 0
    for t in signature.Params do
        localTypes.[nextLocal] <- t
        nextLocal <- nextLocal + 1
    for group in locals do
        Array.fill localTypes nextLocal group.Count group.Type
        nextLocal <- nextLocal + group.Count
    let functionResult = match signature.Results with t :: _ -> ValueSome t | [] -> ValueNone
    // Untyped select can leave an unknown numeric type on an unreachable stack.
    let stack = ResizeArray<ValType voption>()
    let mutable polymorphic = false
    let mutable tableTargets = 0
    let mutable nodes = 0
    let frames = ResizeArray<ControlFrame>()
    let mutable body = instructionSequence ()
    let mutable ended = false
    let mutable usesMemoryGrow = false
    let mutable reachable = true
    let mutable instructionId = 0
    let mutable loopCount = 0
    let loopSites = ResizeArray<LoopSite>()
    // Shared operand-stack spine. A push appends one cell whose Parent is the
    // previous shape, so every recorded header stack is O(1) and shared.
    let shapesOn = mode.Emits
    let shapeNodes = ResizeArray<StackCell>()
    let shapeStack = ResizeArray<int>()
    let mutable shape = 0
    let shapePush (t: ValType voption) =
        if shapesOn then
            shapeNodes.Add { Type = t; Parent = shape }
            shape <- shapeNodes.Count
            shapeStack.Add shape
    let shapePop () =
        if shapesOn then
            shapeStack.RemoveAt(shapeStack.Count - 1)
            shape <- if shapeStack.Count = 0 then 0 else shapeStack.[shapeStack.Count - 1]
    let shapeTruncate (n: int) =
        if shapesOn then
            let removed = shapeStack.Count - n
            if removed > 0 then shapeStack.RemoveRange(n, removed)
            shape <- if n = 0 then 0 else shapeStack.[n - 1]
    // Shared enclosing-control spine: one node per opened construct whose
    // floor may be needed by a loop site. Sites store only the innermost
    // index, so retained metadata stays linear rather than copying each
    // site's control path.
    let controlNodes = ResizeArray<ControlFloor>()
    let controlStack = ResizeArray<int>()
    let mutable controlTop = 0
    let controlPush frameFloor =
        if shapesOn then
            controlNodes.Add { Floor = frameFloor; Parent = controlTop; Code = [] }
            controlStack.Add controlNodes.Count
            controlTop <- controlNodes.Count
        controlTop
    let controlPop () =
        if shapesOn then
            controlStack.RemoveAt(controlStack.Count - 1)
            controlTop <- if controlStack.Count = 0 then 0 else controlStack.[controlStack.Count - 1]
    // One per AST instruction, including each completed block/loop/if but not
    // its delimiters or immediate bytes. The separate decoder limits count those.
    let emit instr =
        nodes <- nodes + 1
        if mode.Emits then body.Instructions.Add instr
    let emitControl instr (frame: ControlFrame) =
        emit instr
        if mode.Emits then
            let controlIndex = if loopSites.Count > frame.NestedLoopStart then frame.ControlIndex else 0
            if frame.LoopIndex >= 0 || controlIndex > 0 then
                if isNull body.Marks then body.Marks <- ResizeArray()
                body.Marks.Add(struct (body.Instructions.Count - 1, frame.LoopIndex, controlIndex))
    let finishSequence (sequence: InstructionSequence) =
        if not mode.Emits then []
        else
            let instrs = sequence.Instructions
            let marks = sequence.Marks
            let mutable mark = if isNull marks then -1 else marks.Count - 1
            let mutable result = []
            for i = instrs.Count - 1 downto 0 do
                result <- instrs.[i] :: result
                if mark >= 0 then
                    let struct (position, loopIndex, controlIndex) = marks.[mark]
                    if position = i then
                        if loopIndex >= 0 then
                            let site = loopSites.[loopIndex]
                            loopSites.[loopIndex] <- { site with Code = result }
                        if controlIndex > 0 then
                            let node = controlNodes.[controlIndex - 1]
                            controlNodes.[controlIndex - 1] <- { node with Code = result }
                        mark <- mark - 1
            result
    let floor () = if frames.Count = 0 then 0 else frames.[frames.Count - 1].Floor
    // Unreachable code supplies an arbitrary operand only at the current floor.
    // Values explicitly pushed above it still have to match their consumers.
    let popAny () =
        if stack.Count = floor () then
            if not polymorphic then reject "Wasm operand stack underflow"
            ValueNone
        else
            let top = stack.Count - 1
            let t = stack.[top]
            stack.RemoveAt(top)
            shapePop ()
            t
    let pop expected =
        match popAny () with
        | ValueSome actual when actual <> expected -> reject "Wasm operand type mismatch"
        | _ -> ()
    let pushOperand t =
        if stack.Count >= MaxStack then reject (sprintf "Wasm operand stack exceeds the implementation limit of %d" MaxStack)
        stack.Add t
        shapePush t
    let push t = pushOperand (ValueSome t)
    let popResult = function ValueSome t -> pop t | ValueNone -> ()
    let pushResult = function ValueSome t -> push t | ValueNone -> ()
    let terminate () =
        let n = floor ()
        stack.RemoveRange(n, stack.Count - n)
        shapeTruncate n
        polymorphic <- true
        reachable <- false
    // Exact control-graph reachability, separate from Wasm stack-polymorphism:
    // only a reachable branch to a non-loop label makes that frame's end
    // reachable. A branch to a loop label is a continue, and branches in dead
    // code are not executed, so neither contributes an exit.
    let noteBranch (depth: uint32) =
        if reachable && depth < uint32 frames.Count then
            let frame = frames.[frames.Count - 1 - int depth]
            if not frame.IsLoop then frame.Exited <- true
    let checkEnd result =
        popResult result
        if stack.Count <> floor () then reject "Wrong Wasm block result stack"
    let labelResult depth =
        if depth > uint32 frames.Count then reject "Invalid Wasm branch depth"
        if depth = uint32 frames.Count then functionResult
        else
            let frame = frames.[frames.Count - 1 - int depth]
            if frame.IsLoop then ValueNone else frame.Result
    let branch result =
        popResult result
        terminate ()
    let local () =
        let n = r.U32()
        if n >= uint32 localTypes.Length then reject "Invalid Wasm local index"
        int n
    let globalIndex () =
        let n = r.U32()
        if n >= uint32 globals.Length then reject "Invalid Wasm global index"
        int n
    let call ti =
        let rec consume = function
            | [] -> ()
            | _ when polymorphic && stack.Count = floor () -> ()
            | t :: rest -> pop t; consume rest
        consume popOrder.[ti]
        for t in types.[ti].Results do push t
    let memarg naturalAlignment =
        if not hasMemory then reject "Wasm memory instruction requires a memory"
        let alignment = r.U32()
        if alignment > uint32 naturalAlignment then reject "Invalid Wasm memory alignment"
        // Offset is an int in the shared AST; preserve all 32 bits for unsigned address arithmetic.
        let offset = int32 (r.U32()) |> int
        { Align = int alignment; Offset = offset }
    let exactMemarg naturalAlignment =
        if not hasMemory then reject "Wasm memory instruction requires a memory"
        let alignment = r.U32()
        if alignment <> uint32 naturalAlignment then reject "Invalid Wasm atomic memory alignment"
        let offset = int32 (r.U32()) |> int
        { Align = int alignment; Offset = offset }
    let atomicVariant = function
        | 0 -> I32, 4, 2
        | 1 -> I64, 8, 3
        | 2 -> I32, 1, 0
        | 3 -> I32, 2, 1
        | 4 -> I64, 1, 0
        | 5 -> I64, 2, 1
        | _ -> I64, 4, 2
    let unary input result instr = pop input; push result; emit instr
    let binary input result instr = pop input; pop input; push result; emit instr
    let load alignment t instr = unary I32 t (instr (memarg alignment))
    let store alignment t instr =
        let arg = memarg alignment
        pop t
        pop I32
        emit (instr arg)
    while not ended do
        let opOffset = r.Position
        let op = r.Byte()
        // Containers occupy their opening position in pre-order; else/end are
        // delimiters, not AST nodes.
        let isNode = op <> 0x0buy && op <> 0x05uy
        let thisInstructionId = instructionId
        if isNode then instructionId <- instructionId + 1
        match op with
        | 0x0buy ->
            if frames.Count = 0 then
                checkEnd functionResult
                ended <- true
            else
                let frame = frames.[frames.Count - 1]
                checkEnd frame.Result
                if frame.IsIf && frame.Result.IsSome && not frame.ElseSeen then
                    reject "Value-producing Wasm if requires else"
                // Exact exit reachability: fallthrough out of the body, or a
                // reachable branch to this (non-loop) label. An if without an
                // explicit else also falls through on the implicit empty arm.
                let bodyFallthrough = reachable
                let exitReachable =
                    if frame.IsLoop then bodyFallthrough
                    elif frame.IsIf && not frame.ElseSeen then
                        bodyFallthrough || frame.Exited || frame.ParentReachable
                    elif frame.IsIf then
                        bodyFallthrough || frame.Exited || frame.ThenFallthrough
                    else
                        bodyFallthrough || frame.Exited
                frames.RemoveAt(frames.Count - 1)
                controlPop ()
                if mode.Emits then
                    let blockType = match frame.Result with ValueNone -> BlockEmpty | ValueSome t -> BlockVal t
                    let nestedBody = finishSequence body
                    let nested =
                        if frame.IsIf then
                            if frame.ElseSeen then If(blockType, frame.ThenBody, nestedBody)
                            else If(blockType, nestedBody, [])
                        elif frame.IsLoop then Loop(blockType, nestedBody)
                        else Block(blockType, nestedBody)
                    body <- frame.Parent
                    emitControl nested frame
                else
                    body <- frame.Parent
                    nodes <- nodes + 1
                pushResult frame.Result
                polymorphic <- frame.ParentPolymorphic
                reachable <- exitReachable
        | 0x05uy ->
            if frames.Count = 0 then reject "Unexpected Wasm else"
            let frame = frames.[frames.Count - 1]
            if not frame.IsIf || frame.ElseSeen then reject "Unexpected Wasm else"
            checkEnd frame.Result
            frame.ThenBody <- finishSequence body
            frame.ElseSeen <- true
            frame.ThenFallthrough <- reachable
            polymorphic <- false
            reachable <- frame.ParentReachable
            body <- if mode.Emits then instructionSequence () else body
        | 0x02uy | 0x03uy | 0x04uy ->
            if frames.Count >= MaxControlNesting then
                reject (sprintf "Wasm control nesting exceeds the implementation limit of %d" MaxControlNesting)
            let blockType = r.Byte()
            let result =
                match blockType with
                | 0x40uy -> ValueNone
                | b -> ValueSome (valueType b)
            let isIf = op = 0x04uy
            if isIf then pop I32
            let parentReachable = reachable
            let isLoop = op = 0x03uy
            let loopIndex = if isLoop && mode.Emits then loopSites.Count else -1
            if isLoop && mode.Emits then
                loopSites.Add
                    { FunctionIndex = index
                      SiteId = loopCount
                      InstructionId = thisInstructionId
                      ControlDepth = frames.Count
                      OpcodeOffset = opOffset
                      Reachable = parentReachable
                      StackHeight = (if parentReachable then stack.Count else -1)
                      StackShape = (if parentReachable then shape else -1)
                      BranchArgCount = 0
                      BranchArgs = (if parentReachable then 0 else -1)
                      Result = result
                      Enclosing = controlTop
                      Code = [] }
                loopCount <- loopCount + 1
            let nested = if mode.Emits then instructionSequence () else body
            let controlIndex = controlPush stack.Count
            frames.Add { Floor = stack.Count; Result = result; IsIf = isIf; IsLoop = isLoop
                         ParentPolymorphic = polymorphic
                         ParentReachable = parentReachable
                         Exited = false; ThenFallthrough = false
                         Parent = body; ThenBody = []; ElseSeen = false
                         ControlIndex = controlIndex; LoopIndex = loopIndex
                         NestedLoopStart = loopSites.Count }
            polymorphic <- false
            body <- nested
        | 0x00uy -> emit Unreachable; terminate ()
        | 0x0cuy ->
            let depth = r.U32()
            let result = labelResult depth
            noteBranch depth
            branch result
            emit (Br(int depth))
        | 0x0duy ->
            let depth = r.U32()
            let result = labelResult depth
            pop I32
            popResult result
            pushResult result
            noteBranch depth
            emit (BrIf(int depth))
        | 0x0euy ->
            let count = r.Elements()
            let targets = Array.init count (fun _ -> r.U32())
            let defaultTarget = r.U32()
            let fallback = labelResult defaultTarget
            for depth in targets do
                if labelResult depth <> fallback then reject "Wasm branch table target type mismatch"
            pop I32
            for depth in targets do noteBranch depth
            noteBranch defaultTarget
            branch fallback
            if mode.Emits then emit (BrTable(List.ofArray (Array.map int targets), int defaultTarget))
            // Each explicit target expands into a comparison and a branch in
            // CPS. Execution takes only one branch, regardless of table size.
            tableTargets <- tableTargets + count
        | 0x0fuy ->
            branch functionResult
            emit Return
        | 0x01uy -> emit Nop
        | 0x1auy -> popAny () |> ignore; emit Drop
        | 0x1buy ->
            pop I32
            let right = popAny ()
            let left = popAny ()
            match left, right with
            | ValueSome a, ValueSome b when a <> b -> reject "Wasm select operand type mismatch"
            | ValueNone, _ -> pushOperand right
            | _ -> pushOperand left
            emit Select
        | 0x20uy -> let n = local () in push localTypes.[n]; emit (LocalGet n)
        | 0x21uy -> let n = local () in pop localTypes.[n]; emit (LocalSet n)
        | 0x22uy -> let n = local () in unary localTypes.[n] localTypes.[n] (LocalTee n)
        | 0x23uy -> let n = globalIndex () in push globals.[n].Type.ValType; emit (GlobalGet n)
        | 0x24uy ->
            let n = globalIndex ()
            if not globals.[n].Type.Mutable then reject "Cannot set immutable Wasm global"
            pop globals.[n].Type.ValType
            emit (GlobalSet n)
        | 0x41uy -> let n = r.I32() in push I32; emit (I32Const n)
        | 0x42uy -> let n = r.I64() in push I64; emit (I64Const n)
        | 0x43uy -> let n = r.F32() in push F32; emit (F32Const n)
        | 0x44uy -> let n = r.F64() in push F64; emit (F64Const n)
        | 0x28uy -> load 2 I32 I32Load
        | 0x29uy -> load 3 I64 I64Load
        | 0x2auy -> load 2 F32 F32Load
        | 0x2buy -> load 3 F64 F64Load
        | 0x2cuy -> load 0 I32 I32Load8S
        | 0x2duy -> load 0 I32 I32Load8U
        | 0x2euy -> load 1 I32 I32Load16S
        | 0x2fuy -> load 1 I32 I32Load16U
        | 0x30uy -> load 0 I64 I64Load8S
        | 0x31uy -> load 0 I64 I64Load8U
        | 0x32uy -> load 1 I64 I64Load16S
        | 0x33uy -> load 1 I64 I64Load16U
        | 0x34uy -> load 2 I64 I64Load32S
        | 0x35uy -> load 2 I64 I64Load32U
        | 0x36uy -> store 2 I32 I32Store
        | 0x37uy -> store 3 I64 I64Store
        | 0x38uy -> store 2 F32 F32Store
        | 0x39uy -> store 3 F64 F64Store
        | 0x3auy -> store 0 I32 I32Store8
        | 0x3buy -> store 1 I32 I32Store16
        | 0x3cuy -> store 0 I64 I64Store8
        | 0x3duy -> store 1 I64 I64Store16
        | 0x3euy -> store 2 I64 I64Store32
        | 0x3fuy | 0x40uy ->
            if not hasMemory then reject "Wasm memory instruction requires a memory"
            if r.Byte() <> 0uy then reject "Invalid Wasm memory index"
            if op = 0x3fuy then
                push I32; emit MemorySize
            else
                usesMemoryGrow <- true
                unary I32 I32 MemoryGrow
        | 0x10uy ->
            let target = r.U32()
            if target >= uint32 functionTypes.Length then reject "Invalid direct call index"
            let target = int target
            call functionTypes.[target]
            emit (Call target)
        | 0x11uy ->
            let signatureIndex = typeIndex types r
            if r.U32() <> 0u || not hasTable then reject "Invalid Wasm call_indirect table index"
            pop I32 // table slot, above the arguments
            call signatureIndex
            emit (CallIndirect(signatureIndex, 0))
        | 0x45uy -> unary I32 I32 I32Eqz
        | 0x46uy -> binary I32 I32 I32Eq
        | 0x47uy -> binary I32 I32 I32Ne
        | 0x48uy -> binary I32 I32 I32LtS
        | 0x49uy -> binary I32 I32 I32LtU
        | 0x4auy -> binary I32 I32 I32GtS
        | 0x4buy -> binary I32 I32 I32GtU
        | 0x4cuy -> binary I32 I32 I32LeS
        | 0x4duy -> binary I32 I32 I32LeU
        | 0x4euy -> binary I32 I32 I32GeS
        | 0x4fuy -> binary I32 I32 I32GeU
        | 0x50uy -> unary I64 I32 I64Eqz
        | 0x51uy -> binary I64 I32 I64Eq
        | 0x52uy -> binary I64 I32 I64Ne
        | 0x53uy -> binary I64 I32 I64LtS
        | 0x54uy -> binary I64 I32 I64LtU
        | 0x55uy -> binary I64 I32 I64GtS
        | 0x56uy -> binary I64 I32 I64GtU
        | 0x57uy -> binary I64 I32 I64LeS
        | 0x58uy -> binary I64 I32 I64LeU
        | 0x59uy -> binary I64 I32 I64GeS
        | 0x5auy -> binary I64 I32 I64GeU
        | 0x5buy -> binary F32 I32 F32Eq
        | 0x5cuy -> binary F32 I32 F32Ne
        | 0x5duy -> binary F32 I32 F32Lt
        | 0x5euy -> binary F32 I32 F32Gt
        | 0x5fuy -> binary F32 I32 F32Le
        | 0x60uy -> binary F32 I32 F32Ge
        | 0x61uy -> binary F64 I32 F64Eq
        | 0x62uy -> binary F64 I32 F64Ne
        | 0x63uy -> binary F64 I32 F64Lt
        | 0x64uy -> binary F64 I32 F64Gt
        | 0x65uy -> binary F64 I32 F64Le
        | 0x66uy -> binary F64 I32 F64Ge
        | 0x67uy -> unary I32 I32 I32Clz
        | 0x68uy -> unary I32 I32 I32Ctz
        | 0x69uy -> unary I32 I32 I32Popcnt
        | 0x6auy -> binary I32 I32 I32Add
        | 0x6buy -> binary I32 I32 I32Sub
        | 0x6cuy -> binary I32 I32 I32Mul
        | 0x6duy -> binary I32 I32 I32DivS
        | 0x6euy -> binary I32 I32 I32DivU
        | 0x6fuy -> binary I32 I32 I32RemS
        | 0x70uy -> binary I32 I32 I32RemU
        | 0x71uy -> binary I32 I32 I32And
        | 0x72uy -> binary I32 I32 I32Or
        | 0x73uy -> binary I32 I32 I32Xor
        | 0x74uy -> binary I32 I32 I32Shl
        | 0x75uy -> binary I32 I32 I32ShrS
        | 0x76uy -> binary I32 I32 I32ShrU
        | 0x77uy -> binary I32 I32 I32Rotl
        | 0x78uy -> binary I32 I32 I32Rotr
        | 0x79uy -> unary I64 I64 I64Clz
        | 0x7auy -> unary I64 I64 I64Ctz
        | 0x7buy -> unary I64 I64 I64Popcnt
        | 0x7cuy -> binary I64 I64 I64Add
        | 0x7duy -> binary I64 I64 I64Sub
        | 0x7euy -> binary I64 I64 I64Mul
        | 0x7fuy -> binary I64 I64 I64DivS
        | 0x80uy -> binary I64 I64 I64DivU
        | 0x81uy -> binary I64 I64 I64RemS
        | 0x82uy -> binary I64 I64 I64RemU
        | 0x83uy -> binary I64 I64 I64And
        | 0x84uy -> binary I64 I64 I64Or
        | 0x85uy -> binary I64 I64 I64Xor
        | 0x86uy -> binary I64 I64 I64Shl
        | 0x87uy -> binary I64 I64 I64ShrS
        | 0x88uy -> binary I64 I64 I64ShrU
        | 0x89uy -> binary I64 I64 I64Rotl
        | 0x8auy -> binary I64 I64 I64Rotr
        | 0x8buy -> unary F32 F32 F32Abs
        | 0x8cuy -> unary F32 F32 F32Neg
        | 0x8duy -> unary F32 F32 F32Ceil
        | 0x8euy -> unary F32 F32 F32Floor
        | 0x8fuy -> unary F32 F32 F32Trunc
        | 0x90uy -> unary F32 F32 F32Nearest
        | 0x91uy -> unary F32 F32 F32Sqrt
        | 0x92uy -> binary F32 F32 F32Add
        | 0x93uy -> binary F32 F32 F32Sub
        | 0x94uy -> binary F32 F32 F32Mul
        | 0x95uy -> binary F32 F32 F32Div
        | 0x96uy -> binary F32 F32 F32Min
        | 0x97uy -> binary F32 F32 F32Max
        | 0x98uy -> binary F32 F32 F32Copysign
        | 0x99uy -> unary F64 F64 F64Abs
        | 0x9auy -> unary F64 F64 F64Neg
        | 0x9buy -> unary F64 F64 F64Ceil
        | 0x9cuy -> unary F64 F64 F64Floor
        | 0x9duy -> unary F64 F64 F64Trunc
        | 0x9euy -> unary F64 F64 F64Nearest
        | 0x9fuy -> unary F64 F64 F64Sqrt
        | 0xa0uy -> binary F64 F64 F64Add
        | 0xa1uy -> binary F64 F64 F64Sub
        | 0xa2uy -> binary F64 F64 F64Mul
        | 0xa3uy -> binary F64 F64 F64Div
        | 0xa4uy -> binary F64 F64 F64Min
        | 0xa5uy -> binary F64 F64 F64Max
        | 0xa6uy -> binary F64 F64 F64Copysign
        | 0xa7uy -> unary I64 I32 I32WrapI64
        | 0xa8uy -> unary F32 I32 I32TruncF32S
        | 0xa9uy -> unary F32 I32 I32TruncF32U
        | 0xaauy -> unary F64 I32 I32TruncF64S
        | 0xabuy -> unary F64 I32 I32TruncF64U
        | 0xacuy -> unary I32 I64 I64ExtendI32S
        | 0xaduy -> unary I32 I64 I64ExtendI32U
        | 0xaeuy -> unary F32 I64 I64TruncF32S
        | 0xafuy -> unary F32 I64 I64TruncF32U
        | 0xb0uy -> unary F64 I64 I64TruncF64S
        | 0xb1uy -> unary F64 I64 I64TruncF64U
        | 0xb2uy -> unary I32 F32 F32ConvertI32S
        | 0xb3uy -> unary I32 F32 F32ConvertI32U
        | 0xb4uy -> unary I64 F32 F32ConvertI64S
        | 0xb5uy -> unary I64 F32 F32ConvertI64U
        | 0xb6uy -> unary F64 F32 F32DemoteF64
        | 0xb7uy -> unary I32 F64 F64ConvertI32S
        | 0xb8uy -> unary I32 F64 F64ConvertI32U
        | 0xb9uy -> unary I64 F64 F64ConvertI64S
        | 0xbauy -> unary I64 F64 F64ConvertI64U
        | 0xbbuy -> unary F32 F64 F64PromoteF32
        | 0xbcuy -> unary F32 I32 I32ReinterpretF32
        | 0xbduy -> unary F64 I64 I64ReinterpretF64
        | 0xbeuy -> unary I32 F32 F32ReinterpretI32
        | 0xbfuy -> unary I64 F64 F64ReinterpretI64
        | 0xc0uy -> unary I32 I32 I32Extend8S
        | 0xc1uy -> unary I32 I32 I32Extend16S
        | 0xc2uy -> unary I64 I64 I64Extend8S
        | 0xc3uy -> unary I64 I64 I64Extend16S
        | 0xc4uy -> unary I64 I64 I64Extend32S
        | 0xfcuy ->
            let sub = r.U32()
            match sub with
            | 0x00u -> unary F32 I32 I32TruncSatF32S
            | 0x01u -> unary F32 I32 I32TruncSatF32U
            | 0x02u -> unary F64 I32 I32TruncSatF64S
            | 0x03u -> unary F64 I32 I32TruncSatF64U
            | 0x04u -> unary F32 I64 I64TruncSatF32S
            | 0x05u -> unary F32 I64 I64TruncSatF32U
            | 0x06u -> unary F64 I64 I64TruncSatF64S
            | 0x07u -> unary F64 I64 I64TruncSatF64U
            | 0x08u ->
                let dataIdx = r.U32()
                match dataCount with
                | Some count when dataIdx < uint32 count -> ()
                | _ -> reject "Invalid Wasm memory.init data segment index"
                if not hasMemory then reject "Wasm memory instruction requires a memory"
                if r.Byte() <> 0uy then reject "Invalid Wasm memory.init memory index"
                pop I32
                pop I32
                pop I32
                emit (MemoryInit (int dataIdx))
            | 0x09u ->
                let dataIdx = r.U32()
                match dataCount with
                | Some count when dataIdx < uint32 count -> ()
                | _ -> reject "Invalid Wasm data.drop data segment index"
                emit (DataDrop (int dataIdx))
            | 0x0au ->
                if not hasMemory then reject "Wasm memory instruction requires a memory"
                if r.Byte() <> 0uy || r.Byte() <> 0uy then reject "Invalid Wasm memory.copy memory index"
                pop I32
                pop I32
                pop I32
                emit MemoryCopy
            | 0x0bu ->
                if not hasMemory then reject "Wasm memory instruction requires a memory"
                if r.Byte() <> 0uy then reject "Invalid Wasm memory.fill memory index"
                pop I32
                pop I32
                pop I32
                emit MemoryFill
            | _ -> reject (sprintf "Unsupported Wasm misc opcode 0xfc 0x%02x" sub)
        | 0xfeuy ->
            let sub = r.U32()
            match sub with
            | 0x00u ->
                let arg = exactMemarg 2
                pop I32
                pop I32
                push I32
                emit (MemoryAtomicNotify arg)
            | 0x01u ->
                let arg = exactMemarg 2
                pop I64
                pop I32
                pop I32
                push I32
                emit (MemoryAtomicWait32 arg)
            | 0x02u ->
                let arg = exactMemarg 3
                pop I64
                pop I64
                pop I32
                push I32
                emit (MemoryAtomicWait64 arg)
            | 0x03u ->
                if r.Byte() <> 0uy then reject "Invalid Wasm atomic.fence immediate"
                emit AtomicFence
            | sub when sub >= 0x10u && sub <= 0x16u ->
                let vt, _, alignBits = atomicVariant (int (sub - 0x10u))
                let arg = exactMemarg alignBits
                pop I32
                push vt
                let instr =
                    match sub with
                    | 0x10u -> I32AtomicLoad arg
                    | 0x11u -> I64AtomicLoad arg
                    | 0x12u -> I32AtomicLoad8U arg
                    | 0x13u -> I32AtomicLoad16U arg
                    | 0x14u -> I64AtomicLoad8U arg
                    | 0x15u -> I64AtomicLoad16U arg
                    | _ -> I64AtomicLoad32U arg
                emit instr
            | sub when sub >= 0x17u && sub <= 0x1Du ->
                let vt, _, alignBits = atomicVariant (int (sub - 0x17u))
                let arg = exactMemarg alignBits
                pop vt
                pop I32
                let instr =
                    match sub with
                    | 0x17u -> I32AtomicStore arg
                    | 0x18u -> I64AtomicStore arg
                    | 0x19u -> I32AtomicStore8 arg
                    | 0x1Au -> I32AtomicStore16 arg
                    | 0x1Bu -> I64AtomicStore8 arg
                    | 0x1Cu -> I64AtomicStore16 arg
                    | _ -> I64AtomicStore32 arg
                emit instr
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
                let vt, width, alignBits = atomicVariant (idx % 7)
                let arg = exactMemarg alignBits
                pop vt
                pop I32
                push vt
                emit (AtomicRmw(op, vt, width, arg))
            | sub when sub >= 0x48u && sub <= 0x4Eu ->
                let vt, width, alignBits = atomicVariant (int (sub - 0x48u))
                let arg = exactMemarg alignBits
                pop vt
                pop vt
                pop I32
                push vt
                emit (AtomicCmpXchg(vt, width, arg))
            | _ -> reject (sprintf "Unsupported Wasm atomic opcode 0xfe 0x%02x" sub)
        | _ -> reject (sprintf "Unsupported Wasm opcode 0x%02x" op)
    r.Finish()
    let finalBody = finishSequence body
    let sites = loopSites.ToArray()
    // Keep only shared cells reachable from a recorded header prefix. Cell
    // parents always precede their children, so one ascending pass remaps.
    let shapes, sites =
        if not shapesOn || shapeNodes.Count = 0 then Array.empty, sites
        else
            let live = Array.zeroCreate<bool> (shapeNodes.Count + 1)
            live.[0] <- true
            for site in sites do
                if site.Reachable then
                    let mutable i = site.StackShape
                    while i > 0 && not live.[i] do
                        live.[i] <- true
                        i <- shapeNodes.[i - 1].Parent
                    let mutable b = site.BranchArgs
                    while b > 0 && not live.[b] do
                        live.[b] <- true
                        b <- shapeNodes.[b - 1].Parent
            let remap = Array.zeroCreate<int> (shapeNodes.Count + 1)
            let kept = ResizeArray<StackCell>()
            for old in 1 .. shapeNodes.Count do
                if live.[old] then
                    let cell = shapeNodes.[old - 1]
                    let parent = if cell.Parent = 0 then 0 else remap.[cell.Parent]
                    kept.Add { cell with Parent = parent }
                    remap.[old] <- kept.Count
            let remapped =
                sites |> Array.map (fun site ->
                    if not site.Reachable then site
                    else
                        { site with
                            StackShape = (if site.StackShape = 0 then 0 else remap.[site.StackShape])
                            BranchArgs = (if site.BranchArgs = 0 then 0 else remap.[site.BranchArgs]) })
            kept.ToArray(), remapped
    // Keep only control-spine nodes reachable from a recorded site, then remap
    // both the parent links and each site's innermost index. Nodes precede
    // their children, so one ascending pass is enough.
    let control, sites =
        if not shapesOn || controlNodes.Count = 0 then Array.empty, sites
        else
            let live = Array.zeroCreate<bool> (controlNodes.Count + 1)
            live.[0] <- true
            for site in sites do
                let mutable i = site.Enclosing
                while i > 0 && not live.[i] do
                    live.[i] <- true
                    i <- controlNodes.[i - 1].Parent
            let remap = Array.zeroCreate<int> (controlNodes.Count + 1)
            let kept = ResizeArray<ControlFloor>()
            for old in 1 .. controlNodes.Count do
                if live.[old] then
                    let node = controlNodes.[old - 1]
                    let parent = if node.Parent = 0 then 0 else remap.[node.Parent]
                    kept.Add { node with Parent = parent }
                    remap.[old] <- kept.Count
            let remapped =
                sites |> Array.map (fun site ->
                    if site.Enclosing = 0 then site
                    else { site with Enclosing = remap.[site.Enclosing] })
            kept.ToArray(), remapped
    let retainedLocals = if mode.Emits then localTypes else Array.empty
    let metadata =
        { Sites = sites
          Shapes = shapes
          Locals = retainedLocals
          Control = control
          Cells = sites.Length + shapes.Length + retainedLocals.Length + control.Length }
    let body = { TypeIdx = functionTypes.[index]; Locals = List.ofArray locals; Body = finalBody }
    let charge = max 1 (nodes + localTypes.Length)
    struct (body, charge + tableTargets, charge, usesMemoryGrow, metadata)

let private checkHostArity (signature: FuncType) =
    if signature.Params.Length > MaxHostParameters then reject (sprintf "A Wasm function called across the JS boundary may have at most %d parameters in this engine" MaxHostParameters)

let internal boundarySignature (signature: FuncType) =
    checkHostArity signature
    let result =
        match signature.Results with
        | [] -> ValueNone
        | [I32] -> ValueSome I32
        | [I64] -> ValueSome I64
        | [F32] -> ValueSome F32
        | [F64] -> ValueSome F64
        | _ -> reject "Only single numeric results of an exported Wasm function are supported by this engine"
    let mutable f32Mask = 0u
    let mutable f64Mask = 0u
    let mutable i64Mask = 0u
    signature.Params |> List.iteri (fun i t ->
        match t with
        | I32 -> ()
        | I64 -> i64Mask <- i64Mask ||| (1u <<< i)
        | F32 -> f32Mask <- f32Mask ||| (1u <<< i)
        | F64 -> f64Mask <- f64Mask ||| (1u <<< i))
    { Arity = signature.Params.Length
      F32ParameterMask = f32Mask
      F64ParameterMask = f64Mask
      I64ParameterMask = i64Mask
      Result = result }

let private decode (mode: DecodeMode) (data: byte[]) =
    if isNull data then reject "Null Wasm input"
    if data.Length > MaxModuleBytes then reject (sprintf "Wasm module of %d bytes exceeds the limit of %d" data.Length MaxModuleBytes)
    let r = Reader(data, 0, data.Length)
    for b in [| 0uy; 97uy; 115uy; 109uy; 1uy; 0uy; 0uy; 0uy |] do
        if r.Byte() <> b then reject "Invalid Wasm magic or version"
    let mutable types = [||]
    let mutable imports: Import[] = [||]
    // Function indices always name imports first, even without a function section.
    let mutable functionTypes = [||]
    let mutable functions = [||]
    let mutable tables: TableType[] = [||]
    let mutable table = Some Array.empty<int>
    let mutable elements: Elem list = []
    let mutable memory: MemType option = None
    let mutable memoryImportIndex = -1
    let mutable globals: Global[] = [||]
    let mutable segments: Data list = []
    let mutable dataCount: int option = None
    let mutable startFunc: int option = None
    let mutable exports = [||]
    let mutable code = [||]
    let mutable lastRank = 0
    let sectionRank = function
        | 12 -> 10
        | 10 -> 11
        | 11 -> 12
        | s -> s
    let mutable compilationInputBytes = r.Position
    while r.Remaining > 0 do
        let start = r.Position
        let section = int (r.Byte())
        let length = r.Count(MaxModuleBytes)
        compilationInputBytes <- compilationInputBytes + (r.Position - start) + (if section = 11 then 0 else length)
        let s = r.Slice(length)
        if section <> 0 then
            if section > 12 then reject "Unsupported, duplicate, or unordered Wasm section"
            let rank = sectionRank section
            if rank <= lastRank then reject "Unsupported, duplicate, or unordered Wasm section"
            lastRank <- rank
        match section with
        | 0 -> ignore (s.Name()); s.SkipRemaining() // Custom metadata is inert.
        | 1 ->
            types <- Array.init (s.Count(MaxTypes, "type count")) (fun _ ->
                if s.Byte() <> 0x60uy then reject "Invalid Wasm function type"
                // Native calls pass arguments on the stack. The smaller packet limit
                // applies only to functions actually exposed to or invoked from JS.
                let ps = Array.init (s.Count(MaxParameters, "parameter count")) (fun _ -> valueType (s.Byte()))
                let resultCount = s.Count(MaxResults, "result count")
                // Implementation limit: neither tier returns more than one value
                // (no multi-value), so a wider type is a CompileError here.
                if resultCount > 1 then reject "Wasm multi-value results are not supported"
                let rs = Array.init resultCount (fun _ -> valueType (s.Byte()))
                { Params = List.ofArray ps; Results = List.ofArray rs })
        | 2 ->
            let count = s.Count(MaxImports, "import count")
            functionTypes <- Array.zeroCreate count
            imports <- Array.init count (fun index ->
                let moduleName = s.Name()
                let name = s.Name()
                let desc =
                    match s.Byte() with
                    | 0uy ->
                        let ti = typeIndex types s
                        if mode.Emits then ignore (boundarySignature types.[ti])
                        functionTypes.[if memoryImportIndex < 0 then index else index - 1] <- ti
                        ImportFunc ti
                    | 2uy ->
                        if memory.IsSome then reject "Multiple Wasm memories are not supported"
                        let limits = s.Limits("memory", MaxMemoryPages)
                        memory <- Some limits
                        memoryImportIndex <- index
                        ImportMem limits
                    | _ -> reject "Only Wasm function and memory imports are supported"
                { Module = moduleName; Name = name; Desc = desc })
            if memoryImportIndex >= 0 then functionTypes <- Array.take (count - 1) functionTypes
        | 3 ->
            functions <- Array.init (s.Count(MaxFunctions, "function count")) (fun _ -> typeIndex types s)
            functionTypes <- if functionTypes.Length = 0 then functions else Array.append functionTypes functions
        | 4 ->
            tables <- vec s 1 (fun () ->
                if s.Byte() <> 0x70uy then reject "Only Wasm funcref tables are supported"
                let limits = s.Limits("table", MaxTableEntries)
                table <- Some (Array.create limits.Min -1)
                { ElemType = 0x70uy; Limits = limits })
        | 5 ->
            if s.Count(1) <> 0 then
                if memory.IsSome then reject "Multiple Wasm memories are not supported"
                memory <- Some (s.Limits("memory", MaxMemoryPages))
        | 6 ->
            globals <- Array.init (s.Count(MaxGlobals, "global count")) (fun _ ->
                if s.Byte() <> 0x7fuy then reject "Only i32 globals are supported"
                let mutability = s.Byte()
                if mutability > 1uy then reject "Invalid Wasm global mutability"
                { Type = { ValType = I32; Mutable = mutability = 1uy }; Init = s.I32ConstExpr() })
        | 7 ->
            let names = HashSet<string>(StringComparer.Ordinal)
            exports <- Array.init (s.Count(MaxExports, "export count")) (fun _ ->
                let name = s.Name()
                if not (names.Add name) then reject "Duplicate Wasm export name"
                let kind = s.Byte()
                let index = s.U32()
                let desc =
                    match kind with
                    | 0uy ->
                        if index >= uint32 functionTypes.Length then reject "Invalid Wasm function export index"
                        // Boundary signatures are checked together with final table targets below.
                        ExportFunc(int index)
                    | 1uy ->
                        if index <> 0u || tables.Length = 0 then reject "Invalid Wasm table export index"
                        ExportTable 0
                    | 2uy ->
                        if index <> 0u || memory.IsNone then reject "Invalid Wasm memory export index"
                        ExportMem 0
                    | _ -> reject "Only function, table and memory exports are supported"
                { Name = name; Desc = desc })
        | 8 ->
            let idx = s.U32()
            if idx >= uint32 functionTypes.Length then reject "Invalid Wasm start function index"
            let sigTy = types.[functionTypes.[int idx]]
            if not sigTy.Params.IsEmpty || not sigTy.Results.IsEmpty then
                reject "Wasm start function must have type [] -> []"
            startFunc <- Some (int idx)
        | 9 ->
            elements <- List.init (s.Elements()) (fun _ ->
                if tables.Length = 0 then reject "Active Wasm element segment requires a table"
                let flags = s.U32()
                match flags with
                | 0u -> ()
                | 2u -> if s.U32() <> 0u then reject "Invalid Wasm element table index"
                | _ -> reject "Only active Wasm function-index element segments are supported"
                let offset = s.I32ConstValue()
                if flags = 2u && s.Byte() <> 0uy then reject "Invalid Wasm element kind"
                let count = s.Count(MaxTableEntries, "element segment entry count")
                match table with
                | Some slots when uint32 offset > uint32 slots.Length || count > slots.Length - int offset ->
                    table <- None
                | _ -> ()
                let readIndex i =
                    let index = s.U32()
                    if index >= uint32 functionTypes.Length then reject "Invalid Wasm element function index"
                    match table with
                    | Some slots -> slots.[int offset + i] <- int index
                    | None -> ()
                    int index
                let indices =
                    if mode.Emits then List.init count readIndex
                    else
                        for i = 0 to count - 1 do readIndex i |> ignore
                        []
                { TableIdx = 0; Offset = [I32Const offset]; FuncIdxs = indices })
        | 10 ->
            code <- vec s MaxFunctions (fun () ->
                let length = s.Count(MaxBodyBytes, "function body size")
                s.Slice(length))
        | 11 ->
            segments <- List.init (s.Count(MaxDataSegments, "data segment count")) (fun _ ->
                match s.U32() with
                | 0u ->
                    if memory.IsNone then reject "Active Wasm data requires a memory"
                    let offset = s.I32ConstExpr()
                    { MemIdx = 0; Offset = Some offset; Init = s.ByteVector(mode.Emits) }
                | 1u ->
                    { MemIdx = 0; Offset = None; Init = s.ByteVector(mode.Emits) }
                | 2u ->
                    if s.U32() <> 0u || memory.IsNone then reject "Invalid Wasm data memory index"
                    let offset = s.I32ConstExpr()
                    { MemIdx = 0; Offset = Some offset; Init = s.ByteVector(mode.Emits) }
                | _ -> reject "Unsupported Wasm data segment mode")
            if mode.Emits then
                compilationInputBytes <- compilationInputBytes + length - List.sumBy (fun s -> s.Init.Length) segments
        | 12 ->
            dataCount <- Some (s.Count(MaxDataSegments, "data count"))
        | _ -> reject (sprintf "Unsupported Wasm section %d" section)
        s.Finish()
    match dataCount with
    | Some expected when expected <> segments.Length -> reject "Wasm data count mismatch"
    | _ -> ()
    if functions.Length <> code.Length then reject "Wasm function/code count mismatch"
    let callable = Array.create functionTypes.Length { Arity = -1; F32ParameterMask = 0u; F64ParameterMask = 0u; I64ParameterMask = 0u; Result = ValueNone }
    let expose index =
        if mode.Emits && callable.[index].Arity < 0 then
            callable.[index] <- boundarySignature types.[functionTypes.[index]]
    let mutable tableExported = false
    for e in exports do
        match e.Desc with
        | ExportFunc index -> expose index
        | ExportTable _ -> tableExported <- true
        | _ -> ()
    match table with
    | Some slots when tableExported ->
        for index in slots do
            if index >= 0 then expose index
    | _ -> ()
    match startFunc with
    | Some index -> expose index
    | None -> ()
    let charges = Array.zeroCreate<int> functionTypes.Length
    let functionImports = functionTypes.Length - functions.Length
    for i = 0 to functionImports - 1 do
        charges.[i] <- 1 + types.[functionTypes.[i]].Params.Length
    // Imports have no body to promote.
    let compilationWork = Array.zeroCreate<int> functionTypes.Length
    let mutable usesMemoryGrow = false
    // Pop only concrete operands; many unreachable calls of the same wide
    // type must not repeatedly walk its entire parameter list.
    let popOrder = if code.Length = 0 then [||] else Array.map (fun (t: FuncType) -> List.rev t.Params) types
    let functionLoops = Array.create functionTypes.Length ({ Sites = Array.empty; Shapes = Array.empty; Locals = Array.empty; Control = Array.empty; Cells = 0 }: FunctionLoops)
    let bodies = List.init code.Length (fun i ->
        let index = functionImports + i
        let struct (body, size, charge, grows, loops) =
            decodeBody mode types popOrder functionTypes globals memory.IsSome (tables.Length <> 0) dataCount index code.[i]
        usesMemoryGrow <- usesMemoryGrow || grows
        compilationWork.[index] <- size
        charges.[index] <- charge
        functionLoops.[index] <- loops
        body)
    let loopSitesByFunction = Array.init functionLoops.Length (fun i -> functionLoops.[i].Sites)
    let stackCells = Array.init functionLoops.Length (fun i -> functionLoops.[i].Shapes)
    let functionLocals = Array.init functionLoops.Length (fun i -> functionLoops.[i].Locals)
    let controlFloors = Array.init functionLoops.Length (fun i -> functionLoops.[i].Control)
    let metadataCells = functionLoops |> Array.sumBy (fun loops -> loops.Cells)
    let ast = { emptyModule with
                    Types = List.ofArray types
                    Imports = List.ofArray imports
                    Functions = List.ofArray functions
                    Tables = List.ofArray tables
                    Elements = elements
                    Memories = if memoryImportIndex < 0 then Option.toList memory else []
                    Globals = List.ofArray globals
                    Data = segments
                    DataCount = dataCount
                    Start = startFunc
                    Exports = List.ofArray exports
                    Code = bodies }
    WasmIR.Module(ast, table, memory, memoryImportIndex, callable, charges, compilationWork, usesMemoryGrow, compilationInputBytes, loopSitesByFunction, stackCells, functionLocals, controlFloors, metadataCells)

/// Decode and fully validate before a module can reach the native compiler.
let validate (data: byte[]) : Result<WasmIR.Module, string> =
    try Ok (decode Compile data)
    with InvalidWasm message -> Error message

/// The supervised compiler job (EngineProcessSupervisor.ColdWasm) admits
/// exactly what a page does.
let validateCold (data: byte[]) : Result<WasmIR.Module, string> = validate data

/// Validate the supported binary language without applying native host-call
/// or compilation limits. All instructions, including dead code, are checked.
let isValidBinary (data: byte[]) =
    try decode CheckOnly data |> ignore; true
    with InvalidWasm _ -> false
