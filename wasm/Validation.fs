/// Strict, resource-bounded decoder for native Wasm.
module WasmEngine.Validation

open System
open System.Collections.Generic
open System.Text
open WasmEngine.Ast

/// Types admitted for an exported function or an initialized, exported table slot.
[<Struct>]
type CallableSignature =
    { Arity: int
      F64ParameterMask: int
      I64ParameterMask: int
      Result: ValType voption }
    member s.ReturnsI32 = s.Result = ValueSome I32

/// One shared operand-stack cell. Cell indices are 1-based; 0 is the empty
/// stack. A cell's Parent is always a smaller index, so a stack is a shared
/// prefix, never a per-instruction copy.
[<Struct>]
type internal StackCell =
    { Type: ValType voption
      Parent: int }

/// A validated loop header. Identity is stable for a given module body:
/// FunctionIndex is the module function index (imports first) and SiteId is
/// the per-function pre-order ordinal among Loop nodes. InstructionId is the
/// pre-order ordinal among all instruction nodes in the same function.
/// Header state is the operand stack at the loop opcode; the normal loop fuel
/// charge happens at the header and changes only the counter, so a transfer
/// keyed by this site must not charge fuel or call depth again.
[<Struct>]
type LoopSite =
    { FunctionIndex: int
      /// Ordinal among Loop nodes of this function, 0-based, pre-order.
      SiteId: int
      /// Pre-order ordinal among all instruction nodes of this function.
      InstructionId: int
      /// Number of enclosing block/loop/if frames at the loop opcode.
      ControlDepth: int
      /// Absolute byte offset of the loop opcode in the original input.
      OpcodeOffset: int
      /// Exact control-flow reachability of the header, not Wasm validator
      /// stack-polymorphism: false when no path reaches the loop, including
      /// code after a block/loop/if that cannot fall through and has no
      /// reachable branch to its end.
      Reachable: bool
      /// Operand-stack height at the loop opcode; -1 when not reachable.
      StackHeight: int
      /// Shared prefix shape (index into the function's stack cells); -1 when
      /// not reachable. Resolve with loopStackTypes.
      StackShape: int
      /// Loop label parameter count (0 for this Wasm subset).
      BranchArgCount: int
      /// Shared shape of the branch-argument types; -1 when not reachable.
      BranchArgs: int
      /// Declared fallthrough result, independent of reachability.
      Result: ValType voption
      /// Innermost enclosing control frame in the function's shared control
      /// spine; 0 means the loop is directly in the function body. Resolve with
      /// loopFrameFloors. Never a per-site copy of the enclosing stack.
      Enclosing: int }

/// One shared enclosing-control-frame record. A loop site stores only the
/// innermost index; Parent walks outward, so every path shares its prefix and
/// the retained metadata stays linear in the number of opened constructs.
[<Struct>]
type internal ControlFloor =
    { Floor: int
      Parent: int }

type private FunctionLoops =
    { Sites: LoopSite[]
      Shapes: StackCell[]
      Locals: ValType[]
      Control: ControlFloor[]
      Cells: int }

[<Sealed>]
type ValidatedModule internal (ast: WasmEngine.Ast.Module, table: int[] option, callableSignatures: CallableSignature[], charges: int[], usesMemoryGrow: bool, compilationInputBytes: int, loopSitesByFunction: LoopSite[][], stackCells: StackCell[][], localTypes: ValType[][], controlFloors: ControlFloor[][], loopMetadataCells: int) =
    member internal _.Ast = ast
    member internal _.InitialTable = table
    // Indexed by function; arity -1 means this function has no host entry.
    member internal _.CallableSignatures = callableSignatures
    member internal _.FunctionCharges = charges
    member internal _.UsesMemoryGrow = usesMemoryGrow
    /// Authoritative per-function site arrays; consumers must not mutate them.
    member internal _.LoopSitesByFunction = loopSitesByFunction
    member internal _.StackCells = stackCells
    member internal _.LocalTypes = localTypes
    member internal _.ControlFloors = controlFloors
    member internal _.LoopMetadataCells = loopMetadataCells
    /// Bytes other than active data payloads. Initializer expressions and
    /// segment headers still count against the compiler input budget.
    member _.CompilationInputBytes = compilationInputBytes

let internal moduleAst (m: ValidatedModule) = m.Ast
/// Immutable after validation: null slots are -1; an out-of-bounds initializer
/// makes instantiation fail rather than making the binary invalid.
let internal initialTable (m: ValidatedModule) : int[] option = m.InitialTable
/// Fixed work charged on each checked function entry, indexed by module function index.
let internal functionCharges (m: ValidatedModule) : int[] = m.FunctionCharges

/// All validated loop sites, ordered by function index and then pre-order.
/// Includes control-unreachable loops with Reachable = false.
/// Allocates the concatenation; the compiler path should use
/// functionLoopSites or the internal per-function arrays.
let loopSites (m: ValidatedModule) : LoopSite[] =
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
let functionLoopSites (m: ValidatedModule) (functionIndex: int) : LoopSite[] =
    if functionIndex < 0 || functionIndex >= m.LoopSitesByFunction.Length then Array.empty
    else m.LoopSitesByFunction.[functionIndex]

/// Assembly-local read of one shared stack cell. A consumer copies a header
/// prefix by walking Parent exactly StackHeight (or BranchArgCount) times and
/// writing at height-1-slot, with no allocation and no reverse pass.
let internal tryStackCell (m: ValidatedModule) (functionIndex: int) (index: int) : StackCell voption =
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
let loopStackTypes (m: ValidatedModule) (site: LoopSite) : ValType[] =
    if not site.Reachable || site.FunctionIndex < 0 || site.FunctionIndex >= m.StackCells.Length then Array.empty
    else shapeTypes m.StackCells.[site.FunctionIndex] site.StackShape site.StackHeight

/// Types a branch to this loop label must carry, bottom to top. This Wasm
/// subset has no loop parameters, so the result is empty; unreachable loops
/// also report empty.
let loopBranchArgTypes (m: ValidatedModule) (site: LoopSite) : ValType[] =
    if not site.Reachable || site.FunctionIndex < 0 || site.FunctionIndex >= m.StackCells.Length then Array.empty
    else shapeTypes m.StackCells.[site.FunctionIndex] site.BranchArgs site.BranchArgCount

/// Local types (parameters first, then declared locals) of the function that
/// defines the loop. The array is shared by every loop in that function.
let loopLocalTypes (m: ValidatedModule) (site: LoopSite) : ValType[] =
    if site.FunctionIndex < 0 || site.FunctionIndex >= m.LocalTypes.Length then Array.empty
    else m.LocalTypes.[site.FunctionIndex]

/// Local types of one module function; empty for imports or an unknown index.
let functionLocalTypes (m: ValidatedModule) (functionIndex: int) : ValType[] =
    if functionIndex < 0 || functionIndex >= m.LocalTypes.Length then Array.empty
    else m.LocalTypes.[functionIndex]

/// Absolute operand-stack heights of the control frames enclosing a loop,
/// outermost to innermost. Length is site.ControlDepth; a loop directly in the
/// function body yields an empty array. Allocates exactly ControlDepth entries.
/// A side entry uses these to split the validated header prefix back into the
/// continuation stack of each enclosing construct.
let loopFrameFloors (m: ValidatedModule) (site: LoopSite) : int[] =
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
let loopMetadataCells (m: ValidatedModule) : int = m.LoopMetadataCells

/// Pre-order identities of every Loop node in one function body, in the same
/// convention the validator records: (InstructionId, SiteId). It lets a
/// consumer match a source `Loop` node to a validated site without changing
/// lowering or runtime semantics.
let loopSiteIds (body: Instr list) : (int * int)[] =
    let result = ResizeArray<int * int>()
    let mutable nodeId = 0
    let mutable siteId = 0
    let rec walk instrs =
        for instr in instrs do
            let id = nodeId
            nodeId <- nodeId + 1
            match instr with
            | Loop(_, nested) ->
                result.Add((id, siteId))
                siteId <- siteId + 1
                walk nested
            | Block(_, nested) -> walk nested
            | If(_, thenBody, elseBody) -> walk thenBody; walk elseBody
            | _ -> ()
    walk body
    result.ToArray()

/// In export-section order; several names may refer to the same export target.
[<RequireQualifiedAccess>]
type ExportDescriptor =
    | Function of name: string * index: int * signature: CallableSignature
    | Memory of name: string
    | Table of name: string

let exports (m: ValidatedModule) : ExportDescriptor[] =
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

[<Literal>]
let private MaxCompilationInputBytes = 65536
[<Literal>]
let private MaxFunctions = 64
[<Literal>]
let private MaxTypes = 64
[<Literal>]
let private MaxExports = 64
[<Literal>]
let private MaxNames = 8192
[<Literal>]
let private MaxLocals = 64
[<Literal>]
let private MaxHostParameters = 16
[<Literal>]
let private MaxInstructions = 4096
[<Literal>]
let private MaxBodyInstructions = 128
[<Literal>]
let private MaxStack = 128
[<Literal>]
let private MaxPrivatePages = 4
[<Literal>]
let private MaxExportedPages = 384 // kimono.avif grows to 370 pages

let private pageCap exported = if exported then MaxExportedPages else MaxPrivatePages
[<Literal>]
let private MaxGlobals = 64
[<Literal>]
let private MaxDataSegments = 512
[<Literal>]
let private MaxTableEntries = 1024
[<Literal>]
let private MaxElementSegments = 512

/// Limit the complete source snapshot independently of native compilation.
[<Literal>]
let MaxModuleBytes = 2097152

type private DecodeMode =
    | Native
    | ColdNative
    | CheckOnly
    member m.Emits = m <> CheckOnly
    member m.NonDataBytes = if m = Native then MaxCompilationInputBytes else 1048576
    member m.Functions = match m with Native -> MaxFunctions | ColdNative -> 1024 | CheckOnly -> 4096
    member m.Locals = match m with Native -> MaxLocals | ColdNative -> 512 | CheckOnly -> 1024
    member m.OperandSlots = match m with Native -> MaxStack | ColdNative -> 256 | CheckOnly -> 4096
    member m.BodyWork = match m with Native -> MaxBodyInstructions | ColdNative -> 131072 | CheckOnly -> 262144
    member m.TotalWork = match m with Native -> MaxInstructions | ColdNative -> MaxModuleBytes | CheckOnly -> 2 * MaxModuleBytes

/// A wasm32 maximum is a declaration, not a reservation or a promise that grow succeeds.
let internal memoryMaxPages (m: ValidatedModule) =
    match m.Ast.Memories with
    | [] -> 0
    | memory :: _ ->
        let cap = pageCap (m.Ast.Exports |> List.exists (fun e -> e.Desc = ExportMem 0))
        min cap (defaultArg memory.Max cap)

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
        if flags > 1uy then reject ("Unsupported Wasm " + kind + " limits")
        let minimum = this.Count(limit)
        let maximum = if flags = 1uy then Some (this.Count(limit)) else None
        match maximum with
        | Some n when n < minimum -> reject ("Invalid Wasm " + kind + " limits")
        | _ -> { Min = minimum; Max = maximum }
    member this.ByteVector(retain) =
        let length = this.Count(this.Remaining)
        if length > this.Remaining then reject "Truncated Wasm byte vector"
        let bytes = if retain then ReadOnlySpan<byte>(data, pos, length).ToArray() else Array.empty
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

let private valueType = function
    | 0x7fuy -> I32
    | 0x7euy -> I64
    | 0x7duy -> F32
    | 0x7cuy -> F64
    | _ -> reject "Unsupported Wasm value type"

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
    Parent: ResizeArray<Instr>
    ThenBody: ResizeArray<Instr>
    mutable ElseSeen: bool
}

let private decodeBody (mode: DecodeMode) (types: FuncType[]) (popOrder: ValType list[]) (functionTypes: int[]) (globals: Global[]) hasMemory memoryExported hasTable (index: int) (r: Reader) =
    let signature = types.[functionTypes.[index]]
    let locals = vec r mode.Locals (fun () ->
        let count = r.Count(mode.Locals)
        { Count = count; Type = valueType (r.Byte()) })
    let localCount = Array.sumBy (fun l -> l.Count) locals
    if localCount + signature.Params.Length > mode.Locals then reject "Too many Wasm locals"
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
    let mutable instructions = 0
    let mutable nodes = 0
    let frames = ResizeArray<ControlFrame>()
    let mutable body = ResizeArray<Instr>()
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
            controlNodes.Add { Floor = frameFloor; Parent = controlTop }
            controlStack.Add controlNodes.Count
            controlTop <- controlNodes.Count
    let controlPop () =
        if shapesOn then
            controlStack.RemoveAt(controlStack.Count - 1)
            controlTop <- if controlStack.Count = 0 then 0 else controlStack.[controlStack.Count - 1]
    // One per AST instruction, including each completed block/loop/if but not
    // its delimiters or immediate bytes. The separate decoder limits count those.
    let emit instr =
        nodes <- nodes + 1
        if mode.Emits then body.Add instr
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
        if stack.Count >= mode.OperandSlots then reject "Wasm operand stack exceeds limit"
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
    let unary input result instr = pop input; push result; emit instr
    let binary input result instr = pop input; pop input; push result; emit instr
    let load alignment t instr = unary I32 t (instr (memarg alignment))
    let store alignment t instr =
        let arg = memarg alignment
        pop t
        pop I32
        emit (instr arg)
    while not ended do
        instructions <- instructions + 1
        if instructions > mode.BodyWork then reject "Too many Wasm instructions in one function"
        let op = r.Byte()
        let immediateStart = r.Position
        let opOffset = immediateStart - 1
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
                let blockType = match frame.Result with ValueNone -> BlockEmpty | ValueSome t -> BlockVal t
                let nested =
                    if frame.IsIf then
                        If(blockType, List.ofSeq frame.ThenBody,
                           if frame.ElseSeen then List.ofSeq body else [])
                    elif frame.IsLoop then Loop(blockType, List.ofSeq body)
                    else Block(blockType, List.ofSeq body)
                body <- frame.Parent
                emit nested
                pushResult frame.Result
                polymorphic <- frame.ParentPolymorphic
                reachable <- exitReachable
        | 0x05uy ->
            if frames.Count = 0 then reject "Unexpected Wasm else"
            let frame = frames.[frames.Count - 1]
            if not frame.IsIf || frame.ElseSeen then reject "Unexpected Wasm else"
            checkEnd frame.Result
            frame.ElseSeen <- true
            frame.ThenFallthrough <- reachable
            polymorphic <- false
            reachable <- frame.ParentReachable
            body <- ResizeArray<Instr>()
        | 0x02uy | 0x03uy | 0x04uy ->
            if frames.Count >= 256 then reject "Wasm control nesting exceeds limit"
            let blockType = r.Byte()
            let result =
                match blockType with
                | 0x40uy -> ValueNone
                | b -> ValueSome (valueType b)
            let isIf = op = 0x04uy
            if isIf then pop I32
            let parentReachable = reachable
            let isLoop = op = 0x03uy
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
                      Enclosing = controlTop }
                loopCount <- loopCount + 1
            let nested = ResizeArray<Instr>()
            controlPush stack.Count
            frames.Add { Floor = stack.Count; Result = result; IsIf = isIf; IsLoop = isLoop
                         ParentPolymorphic = polymorphic
                         ParentReachable = parentReachable
                         Exited = false; ThenFallthrough = false
                         Parent = body; ThenBody = nested; ElseSeen = false }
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
            let count = r.Count(min mode.BodyWork r.Remaining)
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
            instructions <- instructions + count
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
                if mode.Emits && memoryExported then reject "memory.grow is not supported on exported Wasm memory"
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
        | 0x5duy -> binary F32 I32 F32Lt
        | 0x5euy -> binary F32 I32 F32Gt
        | 0x60uy -> binary F32 I32 F32Ge
        | 0x61uy -> binary F64 I32 F64Eq
        | 0x62uy -> binary F64 I32 F64Ne
        | 0x63uy -> binary F64 I32 F64Lt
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
        | 0x8euy -> unary F32 F32 F32Floor
        | 0x92uy -> binary F32 F32 F32Add
        | 0x93uy -> binary F32 F32 F32Sub
        | 0x94uy -> binary F32 F32 F32Mul
        | 0x95uy -> binary F32 F32 F32Div
        | 0x99uy -> unary F64 F64 F64Abs
        | 0x9auy -> unary F64 F64 F64Neg
        | 0xa0uy -> binary F64 F64 F64Add
        | 0xa1uy -> binary F64 F64 F64Sub
        | 0xa2uy -> binary F64 F64 F64Mul
        | 0xa3uy -> binary F64 F64 F64Div
        | 0xa7uy -> unary I64 I32 I32WrapI64
        | 0xa8uy -> unary F32 I32 I32TruncF32S
        | 0xa9uy -> unary F32 I32 I32TruncF32U
        | 0xaauy -> unary F64 I32 I32TruncF64S
        | 0xabuy -> unary F64 I32 I32TruncF64U
        | 0xacuy -> unary I32 I64 I64ExtendI32S
        | 0xaduy -> unary I32 I64 I64ExtendI32U
        | 0xb2uy -> unary I32 F32 F32ConvertI32S
        | 0xb3uy -> unary I32 F32 F32ConvertI32U
        | 0xb7uy -> unary I32 F64 F64ConvertI32S
        | 0xb8uy -> unary I32 F64 F64ConvertI32U
        | 0xbauy -> unary I64 F64 F64ConvertI64U
        | 0xbcuy -> unary F32 I32 I32ReinterpretF32
        | 0xbduy -> unary F64 I64 I64ReinterpretF64
        | 0xbeuy -> unary I32 F32 F32ReinterpretI32
        | 0xbfuy -> unary I64 F64 F64ReinterpretI64
        | 0xc0uy -> unary I32 I32 I32Extend8S
        | 0xc1uy -> unary I32 I32 I32Extend16S
        | 0xc2uy -> unary I64 I64 I64Extend8S
        | 0xc3uy -> unary I64 I64 I64Extend16S
        | 0xc4uy -> unary I64 I64 I64Extend32S
        | _ -> reject (sprintf "Unsupported Wasm opcode 0x%02x" op)
        instructions <- instructions + r.Position - immediateStart
        if instructions > mode.BodyWork then reject "Too many Wasm instructions in one function"
    r.Finish()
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
    let body = { TypeIdx = functionTypes.[index]; Locals = List.ofArray locals; Body = List.ofSeq body }
    struct (body, instructions + localTypes.Length, max 1 (nodes + localTypes.Length), usesMemoryGrow, metadata)

let private checkHostArity (signature: FuncType) =
    if signature.Params.Length > MaxHostParameters then reject "Too many parameters at the Wasm host boundary"

let private boundarySignature (signature: FuncType) =
    checkHostArity signature
    let result =
        match signature.Results with
        | [] -> ValueNone
        | [I32] -> ValueSome I32
        | [I64] -> ValueSome I64
        | _ -> reject "Only integer Wasm results may be exposed to the host"
    let mutable i64Mask = 0
    let mutable mask = 0
    signature.Params |> List.iteri (fun i t ->
        match t with
        | I32 -> ()
        | I64 -> i64Mask <- i64Mask ||| (1 <<< i)
        | F64 -> mask <- mask ||| (1 <<< i)
        | _ -> reject "Only i32, i64 and f64 Wasm parameters may be exposed to the host")
    { Arity = signature.Params.Length; F64ParameterMask = mask; I64ParameterMask = i64Mask; Result = result }

let private decode (mode: DecodeMode) (data: byte[]) =
    if isNull data then reject "Null Wasm input"
    if data.Length > MaxModuleBytes then reject "Wasm module exceeds byte limit"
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
    let mutable memories: MemType[] = [||]
    let mutable globals: Global[] = [||]
    let mutable segments: Data list = []
    let mutable exports = [||]
    let mutable memoryExported = false
    let mutable code = [||]
    let mutable lastSection = 0
    let mutable compilationInputBytes = r.Position
    while r.Remaining > 0 do
        let start = r.Position
        let section = int (r.Byte())
        let length = r.Count(MaxModuleBytes)
        compilationInputBytes <- compilationInputBytes + (r.Position - start) + (if section = 11 then 0 else length)
        if mode.Emits && compilationInputBytes > mode.NonDataBytes then reject "Wasm non-data input exceeds byte limit"
        let s = r.Slice(length)
        if section <> 0 then
            if section > 11 || section <= lastSection then reject "Unsupported, duplicate, or unordered Wasm section"
            lastSection <- section
        match section with
        | 0 -> ignore (s.Name()); s.SkipRemaining() // Custom metadata is inert.
        | 1 ->
            types <- vec s MaxTypes (fun () ->
                if s.Byte() <> 0x60uy then reject "Invalid Wasm function type"
                // Native calls pass arguments on the stack. The smaller packet limit
                // applies only to functions actually exposed to or invoked from JS.
                let ps = vec s MaxLocals (fun () -> valueType (s.Byte()))
                let rs = vec s 1 (fun () -> valueType (s.Byte()))
                { Params = List.ofArray ps; Results = List.ofArray rs })
        | 2 ->
            let count = s.Count(mode.Functions)
            functionTypes <- Array.zeroCreate count
            imports <- Array.init count (fun index ->
                let moduleName = s.Name()
                let name = s.Name()
                if s.Byte() <> 0uy then reject "Only Wasm function imports are supported"
                let ti = typeIndex types s
                let signature = types.[ti]
                if mode.Emits then
                    checkHostArity signature
                    if List.exists ((<>) I32) signature.Params then reject "Only i32 Wasm import parameters are supported"
                    match signature.Results with
                    | [] | [I32] | [F64] -> ()
                    | _ -> reject "Only i32 and f64 Wasm import results are supported"
                functionTypes.[index] <- ti
                { Module = moduleName; Name = name; Desc = ImportFunc ti })
        | 3 ->
            functions <- vec s (mode.Functions - imports.Length) (fun () -> typeIndex types s)
            functionTypes <- if imports.Length = 0 then functions else Array.append functionTypes functions
        | 4 ->
            tables <- vec s 1 (fun () ->
                if s.Byte() <> 0x70uy then reject "Only Wasm funcref tables are supported"
                let limits = s.Limits("table", MaxTableEntries)
                table <- Some (Array.create limits.Min -1)
                { ElemType = 0x70uy; Limits = limits })
        | 5 ->
            memories <- vec s 1 (fun () -> s.Limits("memory", 65536))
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
                        if index <> 0u || memories.Length = 0 then reject "Invalid Wasm memory export index"
                        memoryExported <- true
                        ExportMem 0
                    | _ -> reject "Only function, table and memory exports are supported"
                { Name = name; Desc = desc })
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
            code <- vec s mode.Functions (fun () ->
                let length = s.Count(MaxModuleBytes)
                s.Slice(length))
        | 11 ->
            segments <- List.init (s.Count(MaxDataSegments)) (fun _ ->
                if memories.Length = 0 then reject "Active Wasm data requires a memory"
                match s.U32() with
                | 0u -> ()
                | 2u -> if s.U32() <> 0u then reject "Invalid Wasm data memory index"
                | _ -> reject "Only active Wasm data segments are supported"
                let offset = s.I32ConstExpr()
                { MemIdx = 0; Offset = offset; Init = s.ByteVector(mode.Emits) })
            if mode.Emits then
                compilationInputBytes <- compilationInputBytes + length - List.sumBy (fun s -> s.Init.Length) segments
                if compilationInputBytes > mode.NonDataBytes then reject "Wasm non-data input exceeds byte limit"
        | _ -> reject (sprintf "Unsupported Wasm section %d" section)
        s.Finish()
    if functions.Length <> code.Length then reject "Wasm function/code count mismatch"
    if mode.Emits && memories.Length <> 0 && memories.[0].Min > pageCap memoryExported then
        reject "Initial Wasm memory exceeds implementation limit"
    let callable = Array.create functionTypes.Length { Arity = -1; F64ParameterMask = 0; I64ParameterMask = 0; Result = ValueNone }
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
    let charges = Array.zeroCreate<int> functionTypes.Length
    for i = 0 to imports.Length - 1 do
        charges.[i] <- 1 + types.[functionTypes.[i]].Params.Length
    let mutable total = 0
    let mutable usesMemoryGrow = false
    // Pop only concrete operands; many unreachable calls of the same wide
    // type must not repeatedly walk its entire parameter list.
    let popOrder = if code.Length = 0 then [||] else Array.map (fun (t: FuncType) -> List.rev t.Params) types
    let functionLoops = Array.create functionTypes.Length ({ Sites = Array.empty; Shapes = Array.empty; Locals = Array.empty; Control = Array.empty; Cells = 0 }: FunctionLoops)
    let bodies = List.init code.Length (fun i ->
        let index = imports.Length + i
        let struct (body, size, charge, grows, loops) =
            decodeBody mode types popOrder functionTypes globals (memories.Length <> 0) memoryExported (tables.Length <> 0) index code.[i]
        usesMemoryGrow <- usesMemoryGrow || grows
        total <- total + size
        if total > mode.TotalWork then reject "Too many total Wasm instructions"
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
                    Memories = List.ofArray memories
                    Globals = List.ofArray globals
                    Data = segments
                    Exports = List.ofArray exports
                    Code = bodies }
    ValidatedModule(ast, table, callable, charges, usesMemoryGrow, compilationInputBytes, loopSitesByFunction, stackCells, functionLocals, controlFloors, metadataCells)

/// Decode and fully validate before a module can reach the native compiler.
let validate (data: byte[]) : Result<ValidatedModule, string> =
    try Ok (decode Native data)
    with InvalidWasm message -> Error message

/// For a host-selected, resource-limited compilation job. Only shape/work
/// limits differ: all native instructions and JS boundary signatures are checked.
let validateCold (data: byte[]) : Result<ValidatedModule, string> =
    try Ok (decode ColdNative data)
    with InvalidWasm message -> Error message

/// Validate the supported binary language without applying native host-call
/// or compilation limits. All instructions, including dead code, are checked.
let isValidBinary (data: byte[]) =
    try decode CheckOnly data |> ignore; true
    with InvalidWasm _ -> false
