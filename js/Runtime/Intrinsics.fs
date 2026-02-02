/// Low-level CPU intrinsics for JavaScript value operations
/// Uses bitwise operations on the actual JsValue representation:
/// - LSB=0: Smi (small integer, value << 1)
/// - LSB=1: Heap pointer
module Js.Runtime.Intrinsics

open System
open System.Runtime.InteropServices
open Js.Asm.Backend
open Js.Asm.BackendInterface
open Js.Asm.Jit
open Js.IR.NamedFunctions
open Js.IR.HighLang
open Js.QuoteLang.QuoteLang  // Markers
open Js.QuoteLang.Compile    // Compiler
open Js.QuoteLang.TypedPtr
open Js.IR.Types

module HL = Js.IR.HighLang
module ANF = Js.IR.ANF
module CpsConvert = Js.IR.CpsConvert
module Linearity = Js.IR.Linearity
module LowerToLowIR = Js.IR.LowerToLowIR

/// Transform HighLang expression through full pipeline to LowIR
let private transformToLowIR (expr: Expr) : Js.IR.LowIR.Expr =
    let hlModule: HL.Module = { Functions = []; Main = expr }
    let anfModule = ANF.anfModule hlModule
    let cpsModule = CpsConvert.convertModule anfModule
    let linearModule = Linearity.linearizeProgram cpsModule
    let lowModule = LowerToLowIR.lowerProgram linearModule
    lowModule.Main

// ============================================================================
// Real Intrinsic Implementations
// These work with actual JsValue bit patterns
// ============================================================================

/// Check if value is Smi (LSB = 0)
/// Returns 1 if Smi, 0 if heap pointer
let isSmi (x: int64) : int64 = failwith "marker"

/// Check if value is heap object (LSB = 1)
let isHeapObject (x: int64) : int64 = failwith "marker"

/// Extract integer from Smi (arithmetic right shift by 1)
/// Only valid if isSmi(x) = 1
let smiValue (x: int64) : int64 = failwith "marker"

/// Create Smi from integer (left shift by 1)
let mkSmi (x: int64) : int64 = failwith "marker"

/// Add two Smis (direct addition preserves Smi encoding)
/// (a<<1) + (b<<1) = (a+b)<<1
let smiAdd (a: int64) (b: int64) : int64 = failwith "marker"

/// Subtract two Smis
/// (a<<1) - (b<<1) = (a-b)<<1
let smiSub (a: int64) (b: int64) : int64 = failwith "marker"

/// Negate Smi (works directly because -(a<<1) = (-a)<<1)
let smiNeg (x: int64) : int64 = failwith "marker"

/// Get heap pointer from tagged value (clear LSB)
let toPointer (x: int64) : int64 = failwith "marker"

/// Tag a pointer (set LSB)
let tagPointer (x: int64) : int64 = failwith "marker"

// ============================================================================
// Arguments Object
// ============================================================================

/// Shape ID for Arguments objects (constant, set during init)
let mutable argumentsShapeId : int64 = 0L

/// Create an arguments object from stack arguments
/// ctxPtr: pointer to RuntimeContext (R13), allocPtr is at [ctxPtr+0]
/// argCount: number of arguments
/// argsStackPtr: pointer to first argument on stack
/// Returns: tagged pointer to the arguments object
///
/// Layout:
///   +0:  shapeId (int64)
///   +8:  length (int64)
///   +16: element 0 (int64)
///   +24: element 1
///   ...
let createArgumentsObject (ctxPtr: int64) (argCount: int64) (argsStackPtr: int64) : int64 = failwith "marker"

/// Get length of arguments object
let argumentsLength (argsObj: int64) : int64 = failwith "marker"

/// Get element from arguments object by index
let argumentsGet (argsObj: int64) (index: int64) : int64 = failwith "marker"

// ============================================================================
// JS Function Prologue Support
// ============================================================================

/// Undefined value constant (will be set during init)
let mutable undefinedValue : int64 = 0L

/// Normalize arguments for JS function call (slow path)
/// Called when argCount != declaredParamCount
/// Copies args and fills missing slots with undefined
/// declaredCount: number of declared parameters
/// argCount: actual number of arguments passed
/// srcPtr: pointer to args on stack
/// destPtr: pointer to local param slots
let normalizeArgs (declaredCount: int64) (argCount: int64) (srcPtr: int64) (destPtr: int64) : int64 = failwith "marker"

// ============================================================================
// Prototype Chain
// ============================================================================

/// Object layout:
///   +0:  shapeId (int64)
///   +8:  slot 0 = __proto__ (4 bytes, compressed)
///   +12: slot 1
///   ...
///
/// __proto__ is ALWAYS at slot 0. When creating an object, slot 0 must be set.

/// Slot index for __proto__ (always 0)
[<Literal>]
let PROTO_SLOT = 0

/// Byte offset of __proto__ in object (header size + slot 0)
[<Literal>]
let PROTO_OFFSET = 8L  // 8 byte header, then slot 0

/// Null value (tagged pointer to null object)
/// Will be set during init
let mutable nullValue : int64 = 0L

/// Get prototype of an object (read __proto__ from slot 0)
/// obj: tagged pointer to object
/// Returns: tagged pointer to prototype, or null
let getPrototype (obj: int64) : int64 = failwith "marker"

/// Set prototype of an object (write __proto__ to slot 0)
/// obj: tagged pointer to object
/// proto: tagged pointer to prototype
let setPrototype (obj: int64) (proto: int64) : int64 = failwith "marker"

/// Check if object has own property (not in prototype chain)
/// Uses property lookup callback
/// obj: tagged pointer
/// propHash: property name hash
/// lookupFunc: function pointer for property lookup (obj, propHash) -> slotOffset or -1
/// Returns: 1 if has own property, 0 otherwise
let hasOwnProperty (obj: int64) (propHash: int64) (lookupFunc: int64) : int64 = failwith "marker"

/// Get property with prototype chain walk
/// obj: tagged pointer to object
/// propHash: property name hash
/// lookupFunc: function pointer for (obj, propHash) -> value or undefined
/// Returns: property value or undefined
let getPropertyWithProto (obj: int64) (propHash: int64) (lookupFunc: int64) : int64 = failwith "marker"

// ============================================================================
// Compiler Infrastructure
// ============================================================================

/// Compile a quotation to machine code bytes
let compileQuotation (backend: IBackend) (bodyExpr: Microsoft.FSharp.Quotations.Expr) : byte[] =
    let (paramNames, impStmt) = compileFunctionBody bodyExpr
    // Wrap in a function definition
    let func: HL.FunDef = {
        Name = "compiled_quotation"
        Params = paramNames
        ResultCount = 1
        Body = impStmt
    }
    let hlModule: HL.Module = {
        Functions = [func]
        Main = HL.Return [HL.Const 0L]  // Dummy main - we only extract the function
    }
    // Compile through pipeline
    let anfModule = ANF.anfModule hlModule
    let cpsModule = CpsConvert.convertModule anfModule
    let linearModule = Linearity.linearizeProgram cpsModule
    let lowModule = LowerToLowIR.lowerProgram linearModule
    // Get the compiled function
    let lowFun = lowModule.Functions |> List.find (fun f -> f.Name = "compiled_quotation")
    Js.IR.LowCodeGen.compileFunctionToBytes backend Js.IR.Types.BuiltinRegistry.empty lowFun

// ============================================================================
// Intrinsics Table
// ============================================================================

type IntrinsicsTable = {
    IsSmi: nativeint
    IsHeapObject: nativeint
    SmiValue: nativeint
    MkSmi: nativeint
    SmiAdd: nativeint
    SmiSub: nativeint
    SmiNeg: nativeint
    ToPointer: nativeint
    TagPointer: nativeint
    // Arguments object
    CreateArgumentsObject: nativeint
    ArgumentsLength: nativeint
    ArgumentsGet: nativeint
    // JS prologue
    NormalizeArgs: nativeint
    // Prototype chain
    GetPrototype: nativeint
    SetPrototype: nativeint
    HasOwnProperty: nativeint
    GetPropertyWithProto: nativeint
    // Lookup functions (passed to HasOwnProperty/GetPropertyWithProto)
    LookupPropertyDirect: nativeint      // (obj, propHash) -> value or undefined
    HasOwnPropertyLookup: nativeint      // (obj, propHash) -> slot or -1
}

/// Compile an Expr program to native code (for complex intrinsics with loops)
let compileImpProgram (backend: IBackend) (paramNames: string list) (stmt: Expr) : byte[] =
    // Wrap in a function definition
    let func: HL.FunDef = {
        Name = "compiled_imp"
        Params = paramNames
        ResultCount = 1
        Body = stmt
    }
    let hlModule: HL.Module = {
        Functions = [func]
        Main = HL.Return [HL.Const 0L]  // Dummy main - we only extract the function
    }
    // Compile through pipeline
    let anfModule = ANF.anfModule hlModule
    let cpsModule = CpsConvert.convertModule anfModule
    let linearModule = Linearity.linearizeProgram cpsModule
    let lowModule = LowerToLowIR.lowerProgram linearModule
    // Get the compiled function
    let lowFun = lowModule.Functions |> List.find (fun f -> f.Name = "compiled_imp")
    Js.IR.LowCodeGen.compileFunctionToBytes backend Js.IR.Types.BuiltinRegistry.empty lowFun

/// Build the createArgumentsObject intrinsic as IR
/// Parameters: ctxPtr, argCount, argsStackPtr
/// Returns: tagged pointer to arguments object
let buildCreateArgumentsObject () : string list * Expr =
    // Layout: [shapeId:8][length:8][elements...]
    // Size = 16 + argCount * 8
    //
    // 1. Read allocPtr from [ctxPtr]
    // 2. Calculate size and new allocPtr
    // 3. Write new allocPtr back
    // 4. Initialize object: shapeId, length
    // 5. Copy args in a loop
    // 6. Return tagged pointer

    let paramNames = ["ctxPtr"; "argCount"; "argsStackPtr"]

    let body = seqList [
        // allocPtr = load64(ctxPtr)
        Assign("allocPtr", Load(W64, Var "ctxPtr"))

        // size = 16 + argCount * 8
        Assign("size", Op(IAdd W64, [Const 16L; Op(IMul W64, [Var "argCount"; Const 8L])]))

        // objPtr = allocPtr (save for later)
        Assign("objPtr", Var "allocPtr")

        // newAllocPtr = allocPtr + size
        Assign("newAllocPtr", Op(IAdd W64, [Var "allocPtr"; Var "size"]))

        // store64(ctxPtr, newAllocPtr) - update allocation pointer
        Assign("_", Store(W64, Var "ctxPtr", Var "newAllocPtr"))

        // store64(objPtr, argumentsShapeId) - write shape ID
        // For now use 0 as placeholder, will set properly when shape system is integrated
        Assign("_", Store(W64, Var "objPtr", Const 1L))  // Shape ID 1 = Arguments

        // store64(objPtr + 8, argCount) - write length
        Assign("_", Store(W64, PtrAdd(Var "objPtr", Const 8L), Var "argCount"))

        // Loop: copy args
        // i = 0
        Assign("i", Const 0L)

        // while i < argCount
        While(
            Op(ICmp(W64, Lt), [Var "i"; Var "argCount"]),
            seqList [
                // srcPtr = argsStackPtr + i * 8
                Assign("srcPtr", PtrAdd(Var "argsStackPtr", Op(IMul W64, [Var "i"; Const 8L])))
                // dstPtr = objPtr + 16 + i * 8
                Assign("dstPtr", PtrAdd(Var "objPtr", Op(IAdd W64, [Const 16L; Op(IMul W64, [Var "i"; Const 8L])])))
                // value = load64(srcPtr)
                Assign("value", Load(W64, Var "srcPtr"))
                // store64(dstPtr, value)
                Assign("_", Store(W64, Var "dstPtr", Var "value"))
                // i = i + 1
                Assign("i", Op(IAdd W64, [Var "i"; Const 1L]))
            ]
        )

        // Return tagged pointer (objPtr | 1)
        Return [Op(IOr W64, [Var "objPtr"; Const 1L])]
    ]

    (paramNames, body)

/// Build argumentsLength intrinsic
/// Parameters: argsObj (tagged pointer)
/// Returns: length (as Smi)
let buildArgumentsLength () : string list * Expr =
    let paramNames = ["argsObj"]
    let body = seqList [
        // ptr = argsObj & ~1 (clear tag)
        Assign("ptr", Op(IAnd W64, [Var "argsObj"; Const -2L]))
        // length = load64(ptr + 8)
        Assign("length", Load(W64, PtrAdd(Var "ptr", Const 8L)))
        // Return as Smi (length << 1)
        Return [Op(IShl W64, [Var "length"; Const 1L])]
    ]
    (paramNames, body)

/// Build argumentsGet intrinsic
/// Parameters: argsObj (tagged pointer), index (Smi)
/// Returns: element value
let buildArgumentsGet () : string list * Expr =
    let paramNames = ["argsObj"; "index"]
    let body = seqList [
        // ptr = argsObj & ~1 (clear tag)
        Assign("ptr", Op(IAnd W64, [Var "argsObj"; Const -2L]))
        // idx = index >> 1 (convert from Smi)
        Assign("idx", Op(IShr W64, [Var "index"; Const 1L]))
        // elemPtr = ptr + 16 + idx * 8
        Assign("elemPtr", PtrAdd(Var "ptr", Op(IAdd W64, [Const 16L; Op(IMul W64, [Var "idx"; Const 8L])])))
        // Return load64(elemPtr)
        Return [Load(W64, Var "elemPtr")]
    ]
    (paramNames, body)


/// Initialize intrinsics - compile quotations to native code
/// ctxAddr: RuntimeContext address (baked into lookup intrinsics)
let init (jit: JitCompiler) (ctxAddr: int64) : IntrinsicsTable =
    let backend = X64Backend() :> IBackend

    let compile body =
        let code = compileQuotation backend body
        jit.WriteCode(code)

    let compileImp paramNames stmt =
        let code = compileImpProgram backend paramNames stmt
        jit.WriteCode(code)

    /// Compile an Intrinsic (from Js.Runtime.Builtins) to native code
    let compileIntrinsic (intr: Js.Runtime.Builtins.Intrinsic) =
        compileImp intr.Parameters intr.Body

    printfn ""
    printfn "Compiling real System F# intrinsics..."

    // IsSmi: check if LSB is 0 → return 1, else 0
    // (x &&& 1) = 0 evaluates to 1 if Smi, but we need to invert
    // Actually: (1 - (x &&& 1)) gives 1 for Smi, 0 for heap
    let isSmiAddr = compile <@ fun x -> 1L - (x &&& 1L) @>

    // IsHeapObject: check if LSB is 1
    let isHeapObjectAddr = compile <@ fun x -> x &&& 1L @>

    // SmiValue: arithmetic right shift by 1
    let smiValueAddr = compile <@ fun x -> x >>> 1 @>

    // MkSmi: left shift by 1
    let mkSmiAddr = compile <@ fun x -> x <<< 1 @>

    // SmiAdd: direct addition (preserves Smi encoding)
    let smiAddAddr = compile <@ fun a b -> a + b @>

    // SmiSub: direct subtraction
    let smiSubAddr = compile <@ fun a b -> a - b @>

    // SmiNeg: direct negation
    let smiNegAddr = compile <@ fun x -> 0L - x @>

    // ToPointer: clear LSB (x &&& ~1)
    let toPointerAddr = compile <@ fun x -> x &&& ~~~1L @>

    // TagPointer: set LSB
    let tagPointerAddr = compile <@ fun x -> x ||| 1L @>

    printfn "Compiling arguments object intrinsics..."

    // CreateArgumentsObject: complex intrinsic with loop
    let (createArgsParams, createArgsBody) = buildCreateArgumentsObject()
    let createArgsAddr = compileImp createArgsParams createArgsBody

    // ArgumentsLength: get length from arguments object
    let (argsLenParams, argsLenBody) = buildArgumentsLength()
    let argsLenAddr = compileImp argsLenParams argsLenBody

    // ArgumentsGet: get element by index
    let (argsGetParams, argsGetBody) = buildArgumentsGet()
    let argsGetAddr = compileImp argsGetParams argsGetBody

    printfn "  createArgumentsObject: 0x%X" createArgsAddr
    printfn "  argumentsLength: 0x%X" argsLenAddr
    printfn "  argumentsGet: 0x%X" argsGetAddr

    printfn "Compiling JS prologue intrinsics..."

    // NormalizeArgs: copy args and fill missing with undefined
    // Uses mutable variable for loop counter
    let undefined = 0L  // TODO: get actual undefined value from Tagged module
    let normalizeArgsAddr = compile <@ fun declaredCount argCount srcPtr destPtr ->
        let mutable i = 0L
        // Phase 1: Copy available args
        while i < argCount && i < declaredCount do
            let src: Ptr<RuntimeSlot> = ptr (srcPtr + i * 8L)
            let dst: Ptr<RuntimeSlot> = ptr (destPtr + i * 8L)
            let value = (src .*-> fun s -> s.Value) |> deref
            (dst .*-> fun s -> s.Value) *<- value
            i <- i + 1L
        // Phase 2: Fill remaining with undefined
        while i < declaredCount do
            let dst: Ptr<RuntimeSlot> = ptr (destPtr + i * 8L)
            (dst .*-> fun s -> s.Value) *<- undefined
            i <- i + 1L
        0L
    @>

    printfn "  normalizeArgs: 0x%X" normalizeArgsAddr

    printfn "Compiling prototype chain intrinsics..."

    // GetPrototype: read __proto__ from slot 0
    // Object layout: [shapeId:8][slot0:4][slot1:4]...
    // Slot 0 is __proto__ at offset 8
    let getPrototypeAddr = compile <@ fun obj ->
        let objPtr: Ptr<RuntimeObjectHeader> = ptr (obj &&& ~~~1L)  // Clear tag, cast to object header
        let slot0Ptr: Ptr<JsObjectSlot> = (objPtr .+. 8L) |> cast  // Skip header, point to slot 0
        // Load 32-bit compressed value from slot 0, sign-extend
        let compressed = int64 ((slot0Ptr .*-> fun s -> s.Value) |> deref)
        // Sign extension: if bit 31 set, fill upper 32 bits with 1s
        let signBit = compressed &&& 0x80000000L
        if signBit <> 0L then
            compressed ||| 0xFFFFFFFF00000000L
        else
            compressed
    @>

    // SetPrototype: write __proto__ to slot 0
    let setPrototypeAddr = compile <@ fun obj proto ->
        let objPtr: Ptr<RuntimeObjectHeader> = ptr (obj &&& ~~~1L)  // Clear tag
        let slot0Ptr: Ptr<JsObjectSlot> = (objPtr .+. 8L) |> cast  // Skip header, point to slot 0
        // Store compressed 32-bit value to slot 0
        (slot0Ptr .*-> fun s -> s.Value) *<- int32 proto
        0L  // Return unit
    @>

    // HasOwnProperty: check if object has own property
    // lookupFunc(obj, propHash) returns slot offset (>= 0) or -1 if not found
    let hasOwnPropertyAddr = compile <@ fun obj propHash lookupFunc ->
        // Call lookup function: lookupFunc(obj, propHash) -> slot or -1
        let slot = callIndirect2 lookupFunc obj propHash
        if slot >= 0L then 1L else 0L
    @>

    // GetPropertyWithProto: walk prototype chain
    // lookupFunc(obj, propHash) returns value (or undefined if not found on this object)
    let getPropertyWithProtoAddr = compile <@ fun obj propHash lookupFunc ->
        let mutable current = obj
        let mutable result = undefinedValue
        let mutable found = 0L
        // Walk prototype chain until we find the property or reach null
        while current <> nullValue && current <> 0L && found = 0L do
            // Try lookup on current object
            let value = callIndirect2 lookupFunc current propHash
            if value <> undefinedValue then
                result <- value
                found <- 1L
            else
                // Move to prototype - read from slot 0 at offset 8
                let objPtr: Ptr<RuntimeObjectHeader> = ptr (current &&& ~~~1L)
                let slot0Ptr: Ptr<JsObjectSlot> = (objPtr .+. 8L) |> cast
                let proto = int64 ((slot0Ptr .*-> fun s -> s.Value) |> deref)
                // Sign extend compressed pointer
                let signBit = proto &&& 0x80000000L
                current <- if signBit <> 0L then proto ||| 0xFFFFFFFF00000000L else proto
        result
    @>

    printfn "  getPrototype: 0x%X" getPrototypeAddr
    printfn "  setPrototype: 0x%X" setPrototypeAddr
    printfn "  hasOwnProperty: 0x%X" hasOwnPropertyAddr
    printfn "  getPropertyWithProto: 0x%X" getPropertyWithProtoAddr

    printfn "Compiling property lookup intrinsics..."

    // Compile the direct property lookup (for prototype chain walking)
    let lookupDirectIntr = Js.Runtime.Builtins.createLookupPropertyDirectIntrinsic ctxAddr
    let lookupDirectAddr = compileIntrinsic lookupDirectIntr

    // Compile the hasOwnProperty lookup
    let hasOwnLookupIntr = Js.Runtime.Builtins.createHasOwnPropertyLookupIntrinsic ctxAddr
    let hasOwnLookupAddr = compileIntrinsic hasOwnLookupIntr

    printfn "  lookupPropertyDirect: 0x%X" lookupDirectAddr
    printfn "  hasOwnPropertyLookup: 0x%X" hasOwnLookupAddr

    {
        IsSmi = isSmiAddr
        IsHeapObject = isHeapObjectAddr
        SmiValue = smiValueAddr
        MkSmi = mkSmiAddr
        SmiAdd = smiAddAddr
        SmiSub = smiSubAddr
        SmiNeg = smiNegAddr
        ToPointer = toPointerAddr
        TagPointer = tagPointerAddr
        CreateArgumentsObject = createArgsAddr
        ArgumentsLength = argsLenAddr
        ArgumentsGet = argsGetAddr
        NormalizeArgs = normalizeArgsAddr
        GetPrototype = getPrototypeAddr
        SetPrototype = setPrototypeAddr
        HasOwnProperty = hasOwnPropertyAddr
        GetPropertyWithProto = getPropertyWithProtoAddr
        LookupPropertyDirect = lookupDirectAddr
        HasOwnPropertyLookup = hasOwnLookupAddr
    }

// ============================================================================
// Demo / Testing
// ============================================================================

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type TestFunc = delegate of unit -> int64

/// Compile a test stub that calls a function with constant arguments
let compileTestStub (backend: IBackend) (jit: JitCompiler) (funcAddr: nativeint) (args: int64 list) : nativeint =
    let stmt = Return [CallIndirect(Lit(LInt (int64 funcAddr)), args |> List.map Const)]
    let lowIR = transformToLowIR stmt
    let (code, patches) = Js.IR.LowCodeGen.compileToBytesWithPatches backend Js.IR.Types.BuiltinRegistry.empty lowIR
    jit.WriteCodeWithPatches(code, patches)

/// Demo: test the real intrinsics
let runDemo () =
    printfn ""
    printfn "=========================================="
    printfn "REAL SYSTEM F# INTRINSICS"
    printfn "=========================================="
    printfn ""
    printfn "JsValue representation:"
    printfn "  LSB=0: Smi (value << 1)"
    printfn "  LSB=1: Heap pointer"
    printfn ""

    let backend = X64Backend() :> IBackend
    let jit = new JitCompiler(1024 * 1024)

    // Create runtime context for intrinsics that need it
    use ctx = new Js.Runtime.Context.RuntimeContextManager()
    let ctxAddr = ctx.ContextAddress

    let table = init jit ctxAddr

    // Helper to create/decode Smi
    let mkSmi n = int64 n <<< 1
    let getSmi bits = bits >>> 1

    let test name funcAddr args expected =
        let addr = compileTestStub backend jit funcAddr args
        let func = Marshal.GetDelegateForFunctionPointer<TestFunc>(addr)
        let result = func.Invoke()
        let pass = result = expected
        printfn "  %-25s %s" name (if pass then "[PASS]" else sprintf "[FAIL] got %d, expected %d" result expected)
        pass

    printfn "Testing isSmi:"
    test "isSmi(Smi(42))" table.IsSmi [mkSmi 42] 1L |> ignore
    test "isSmi(HeapPtr)" table.IsSmi [0x12345L ||| 1L] 0L |> ignore

    printfn ""
    printfn "Testing isHeapObject:"
    test "isHeapObject(Smi)" table.IsHeapObject [mkSmi 42] 0L |> ignore
    test "isHeapObject(HeapPtr)" table.IsHeapObject [0x12345L ||| 1L] 1L |> ignore

    printfn ""
    printfn "Testing smiValue (extract int):"
    test "smiValue(Smi(42))" table.SmiValue [mkSmi 42] 42L |> ignore
    test "smiValue(Smi(-17))" table.SmiValue [mkSmi -17] -17L |> ignore

    printfn ""
    printfn "Testing mkSmi (create Smi):"
    test "mkSmi(42)" table.MkSmi [42L] (mkSmi 42) |> ignore
    test "mkSmi(-5)" table.MkSmi [-5L] (mkSmi -5) |> ignore

    printfn ""
    printfn "Testing smiAdd:"
    test "smiAdd(10, 32) = 42" table.SmiAdd [mkSmi 10; mkSmi 32] (mkSmi 42) |> ignore
    test "smiAdd(-5, 8) = 3" table.SmiAdd [mkSmi -5; mkSmi 8] (mkSmi 3) |> ignore

    printfn ""
    printfn "Testing smiSub:"
    test "smiSub(50, 8) = 42" table.SmiSub [mkSmi 50; mkSmi 8] (mkSmi 42) |> ignore

    printfn ""
    printfn "Testing smiNeg:"
    test "smiNeg(42) = -42" table.SmiNeg [mkSmi 42] (mkSmi -42) |> ignore

    printfn ""
    printfn "Testing toPointer (clear tag):"
    test "toPointer(0x123|1)" table.ToPointer [0x123L ||| 1L] 0x122L |> ignore

    printfn ""
    printfn "Testing tagPointer (set tag):"
    test "tagPointer(0x122)" table.TagPointer [0x122L] 0x123L |> ignore

    printfn ""
    printfn "=========================================="
    printfn "Intrinsic addresses:"
    printfn "  isSmi:        0x%X" table.IsSmi
    printfn "  isHeapObject: 0x%X" table.IsHeapObject
    printfn "  smiValue:     0x%X" table.SmiValue
    printfn "  mkSmi:        0x%X" table.MkSmi
    printfn "  smiAdd:       0x%X" table.SmiAdd
    printfn "  smiSub:       0x%X" table.SmiSub
    printfn "  smiNeg:       0x%X" table.SmiNeg
    printfn "  toPointer:    0x%X" table.ToPointer
    printfn "  tagPointer:   0x%X" table.TagPointer
    printfn "=========================================="
    printfn ""
