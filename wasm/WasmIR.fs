/// Checked, structured Wasm shared by baseline, CPS and loop-side entries.
module WasmEngine.WasmIR

open WasmEngine.Ast

/// Types admitted for an exported function or an initialized, exported table slot.
[<Struct>]
type CallableSignature =
    { Arity: int
      F32ParameterMask: uint32
      F64ParameterMask: uint32
      I64ParameterMask: uint32
      Result: ValType voption }
    member s.ReturnsI32 = s.Result = ValueSome I32
    member s.ReturnsF32 = s.Result = ValueSome F32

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
      Enclosing: int
      /// The exact AST list cell starting with this loop in its containing
      /// instruction sequence, followed by its lexical continuation.
      Code: Instr list }

/// One shared enclosing-control-frame record. A loop site stores only the
/// innermost index; Parent walks outward, so every path shares its prefix and
/// the retained metadata stays linear in the number of opened constructs.
[<Struct>]
type internal ControlFloor =
    { Floor: int
      Parent: int
      /// The exact AST list cell starting with this enclosing construct.
      Code: Instr list }

/// Validation retains the decoded instructions and attaches shared type and control facts.
[<Sealed>]
type Module internal (ast: WasmEngine.Ast.Module, table: int[] option, memory: MemType option, memoryImportIndex: int, callableSignatures: CallableSignature[], charges: int[], compilationWork: int[], usesMemoryGrow: bool, compilationInputBytes: int, loopSitesByFunction: LoopSite[][], stackCells: StackCell[][], localTypes: ValType[][], controlFloors: ControlFloor[][], loopMetadataCells: int) =
    // Memory index zero may be imported without being re-exported. Its growth
    // still goes through the host, since other instances can see the buffer.
    let hostMemory = memoryImportIndex >= 0 || List.exists (fun e -> e.Desc = ExportMem 0) ast.Exports
    member internal _.Ast = ast
    member internal _.Memory = memory
    member internal _.IsSharedMemory = match memory with Some m -> m.Shared | None -> false
    member internal _.MemoryImportIndex = memoryImportIndex
    member internal _.HostMemory = hostMemory
    member internal _.InitialTable = table
    // Indexed by function; arity -1 means this function has no host entry.
    member internal _.CallableSignatures = callableSignatures
    member internal _.FunctionCharges = charges
    member internal _.CompilationWork = compilationWork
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
