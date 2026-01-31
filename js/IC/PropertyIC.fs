/// Property Inline Caches for fast property access
///
/// Each property access site (e.g., obj.x) gets an inline cache.
/// The IC starts cold, then becomes monomorphic (one shape) or
/// polymorphic (multiple shapes) based on observed shapes.
module Js.IC.PropertyIC

open System
open System.Collections.Generic
open System.Runtime.InteropServices
open Js.Asm.Encoding
open Js.Asm.BinaryWriter
open Js.Asm.Memory
open Js.Asm.Jit
open Js.Value.Tagged
open Js.Object.Shape
open Js.Object.JsObject

/// IC state
type ICState =
    | Cold                                         // Never seen an object
    | Monomorphic of shapeId: int64 * slotIndex: int  // One shape seen
    | Polymorphic of entries: (int64 * int) list      // Multiple shapes (max 4)
    | Megamorphic                                  // Too many shapes, always slow

/// Property load IC
type PropertyLoadIC = {
    PropertyName: string
    mutable State: ICState
    mutable StubAddress: nativeint
    SlowPathAddress: nativeint
    JitCompiler: JitCompiler
}

/// Property store IC
type PropertyStoreIC = {
    PropertyName: string
    mutable State: ICState
    mutable StubAddress: nativeint
    SlowPathAddress: nativeint
    JitCompiler: JitCompiler
}

/// Maximum polymorphic entries before going megamorphic
[<Literal>]
let MAX_POLYMORPHIC_ENTRIES = 4

/// Generate monomorphic load stub
/// Input: object JsValue in RAX
/// Output: property value in RAX
let private generateMonomorphicLoadStub (jit: JitCompiler) (expectedShapeId: int64) (slotIndex: int) (slowPath: nativeint) =
    let code = CodeBuffer()

    // Check if value is an object
    // mov r11, rax
    code.MovRegReg(Reg.R11, Reg.RAX)

    // Get pointer from NaN-boxed value
    // and r11, PAYLOAD_MASK (0x0000_FFFF_FFFF_FFFF)
    code.Emit([| 0x49uy; 0x81uy; 0xE3uy; 0xFFuy; 0xFFuy; 0xFFuy; 0xFFuy; 0x00uy; 0x00uy |])  // and r11, 0xFFFFFFFF

    // Actually, we need to mask properly. Let's use mov + and
    // mov r10, 0x0000_FFFF_FFFF_FFFF
    code.Emit(X64.movImm64 Reg.R10 0x0000_FFFF_FFFF_FFFFUL)
    // and r11, r10
    code.Emit([| 0x4Duy; 0x21uy; 0xD3uy |])  // and r11, r10

    // r11 now has the object pointer
    // Load shape ID from object header: mov r10, [r11]
    code.Emit([| 0x4Duy; 0x8Buy; 0x13uy |])  // mov r10, [r11]

    // Compare with expected shape
    // mov r9, expectedShapeId
    code.Emit(X64.movImm64 Reg.R9 (uint64 expectedShapeId))
    // cmp r10, r9
    code.Emit([| 0x4Duy; 0x39uy; 0xCAuy |])  // cmp r10, r9

    // jne slow_path
    let jnePos = code.Position
    code.Emit(X64.jneRel32 0)  // placeholder

    // Fast path: load from slot
    // mov rax, [r11 + HEADER_SIZE + slotIndex * 8]
    let offset = HEADER_SIZE + slotIndex * SLOT_SIZE
    if offset < 128 then
        code.Emit([| 0x49uy; 0x8Buy; 0x43uy; byte offset |])  // mov rax, [r11 + offset]
    else
        code.Emit([| 0x49uy; 0x8Buy; 0x83uy |])
        code.Emit(BitConverter.GetBytes(int32 offset))

    code.Ret()

    // Slow path jump target
    let slowPathLabel = code.Position
    code.PatchInt32(jnePos + 2, slowPathLabel - (jnePos + 6))

    // Jump to slow path
    code.Emit(X64.movImm64 Reg.RAX (uint64 slowPath))
    code.Emit([| 0xFFuy; 0xE0uy |])  // jmp rax

    jit.WriteCode(code.ToArray())

/// Generate polymorphic load stub
let private generatePolymorphicLoadStub (jit: JitCompiler) (entries: (int64 * int) list) (slowPath: nativeint) =
    let code = CodeBuffer()

    // Extract pointer from NaN-boxed value
    code.MovRegReg(Reg.R11, Reg.RAX)
    code.Emit(X64.movImm64 Reg.R10 0x0000_FFFF_FFFF_FFFFUL)
    code.Emit([| 0x4Duy; 0x21uy; 0xD3uy |])  // and r11, r10

    // Load shape ID
    code.Emit([| 0x4Duy; 0x8Buy; 0x13uy |])  // mov r10, [r11]

    // Check each cached shape
    let mutable jumpPatches = []

    for (shapeId, slotIndex) in entries do
        // mov r9, shapeId
        code.Emit(X64.movImm64 Reg.R9 (uint64 shapeId))
        // cmp r10, r9
        code.Emit([| 0x4Duy; 0x39uy; 0xCAuy |])
        // je hit_N
        let jePos = code.Position
        code.Emit(X64.jeRel32 0)
        jumpPatches <- (jePos, slotIndex) :: jumpPatches

    // All misses - jump to slow path
    code.Emit(X64.movImm64 Reg.RAX (uint64 slowPath))
    code.Emit([| 0xFFuy; 0xE0uy |])

    // Emit hit handlers
    for (jePos, slotIndex) in List.rev jumpPatches do
        let hitLabel = code.Position
        code.PatchInt32(jePos + 2, hitLabel - (jePos + 6))

        // Load from slot
        let offset = HEADER_SIZE + slotIndex * SLOT_SIZE
        if offset < 128 then
            code.Emit([| 0x49uy; 0x8Buy; 0x43uy; byte offset |])
        else
            code.Emit([| 0x49uy; 0x8Buy; 0x83uy |])
            code.Emit(BitConverter.GetBytes(int32 offset))

        code.Ret()

    jit.WriteCode(code.ToArray())

/// Slow path for property load (called when IC misses)
type SlowLoadFunc = delegate of ValueBits * nativeint -> ValueBits

let private createSlowLoadPath (propName: string) : SlowLoadFunc =
    let propNamePtr = Marshal.StringToHGlobalAnsi(propName)
    SlowLoadFunc(fun objBits _ ->
        let obj = JsValue.FromBits(objBits)
        if obj.IsObject then
            (getProperty (obj.ToPointer()) propName).Bits
        else
            (Undefined()).Bits)

/// Create a property load IC
let createLoadIC (jit: JitCompiler) (propName: string) : PropertyLoadIC =
    // Create slow path
    let slowLoad = createSlowLoadPath propName
    let slowPathAddr = Marshal.GetFunctionPointerForDelegate(slowLoad)

    // Initially cold - use slow path
    let stub = jit.WriteCode(
        let code = CodeBuffer()
        code.Emit(X64.movImm64 Reg.R10 (uint64 slowPathAddr))
        code.Emit([| 0x41uy; 0xFFuy; 0xE2uy |])  // jmp r10
        code.ToArray())

    {
        PropertyName = propName
        State = Cold
        StubAddress = stub
        SlowPathAddress = slowPathAddr
        JitCompiler = jit
    }

/// Update load IC after observing a new shape
let updateLoadIC (ic: PropertyLoadIC) (shapeId: int64) (slotIndex: int) =
    match ic.State with
    | Cold ->
        // Transition to monomorphic
        ic.State <- Monomorphic(shapeId, slotIndex)
        ic.StubAddress <- generateMonomorphicLoadStub ic.JitCompiler shapeId slotIndex ic.SlowPathAddress

    | Monomorphic(existingShape, existingSlot) when existingShape = shapeId ->
        // Same shape, no change needed
        ()

    | Monomorphic(existingShape, existingSlot) ->
        // Different shape - go polymorphic
        let entries = [(existingShape, existingSlot); (shapeId, slotIndex)]
        ic.State <- Polymorphic entries
        ic.StubAddress <- generatePolymorphicLoadStub ic.JitCompiler entries ic.SlowPathAddress

    | Polymorphic entries when List.exists (fun (s, _) -> s = shapeId) entries ->
        // Shape already in cache
        ()

    | Polymorphic entries when entries.Length < MAX_POLYMORPHIC_ENTRIES ->
        // Add new entry
        let newEntries = entries @ [(shapeId, slotIndex)]
        ic.State <- Polymorphic newEntries
        ic.StubAddress <- generatePolymorphicLoadStub ic.JitCompiler newEntries ic.SlowPathAddress

    | Polymorphic _ ->
        // Too many shapes - go megamorphic (always slow path)
        ic.State <- Megamorphic

    | Megamorphic ->
        // Already megamorphic, nothing to do
        ()

/// Generate monomorphic store stub
let private generateMonomorphicStoreStub (jit: JitCompiler) (expectedShapeId: int64) (slotIndex: int) (slowPath: nativeint) =
    let code = CodeBuffer()

    // Input: object in R12, value in RAX
    // Need to get object pointer from NaN-boxed value in R12

    code.MovRegReg(Reg.R11, Reg.R12)
    code.Emit(X64.movImm64 Reg.R10 0x0000_FFFF_FFFF_FFFFUL)
    code.Emit([| 0x4Duy; 0x21uy; 0xD3uy |])  // and r11, r10

    // Load shape ID
    code.Emit([| 0x4Duy; 0x8Buy; 0x13uy |])  // mov r10, [r11]

    // Compare with expected
    code.Emit(X64.movImm64 Reg.R9 (uint64 expectedShapeId))
    code.Emit([| 0x4Duy; 0x39uy; 0xCAuy |])

    // jne slow_path
    let jnePos = code.Position
    code.Emit(X64.jneRel32 0)

    // Fast path: store to slot
    let offset = HEADER_SIZE + slotIndex * SLOT_SIZE
    if offset < 128 then
        code.Emit([| 0x49uy; 0x89uy; 0x43uy; byte offset |])  // mov [r11 + offset], rax
    else
        code.Emit([| 0x49uy; 0x89uy; 0x83uy |])
        code.Emit(BitConverter.GetBytes(int32 offset))

    code.Ret()

    // Slow path
    let slowPathLabel = code.Position
    code.PatchInt32(jnePos + 2, slowPathLabel - (jnePos + 6))

    code.Emit(X64.movImm64 Reg.R10 (uint64 slowPath))
    code.Emit([| 0x41uy; 0xFFuy; 0xE2uy |])

    jit.WriteCode(code.ToArray())

/// Slow path for property store
type SlowStoreFunc = delegate of ValueBits * ValueBits * nativeint -> ValueBits

let private createSlowStorePath (propName: string) : SlowStoreFunc =
    SlowStoreFunc(fun objBits valueBits _ ->
        let obj = JsValue.FromBits(objBits)
        let value = JsValue.FromBits(valueBits)
        if obj.IsObject then
            setProperty (obj.ToPointer()) propName value |> ignore
        valueBits)

/// Create a property store IC
let createStoreIC (jit: JitCompiler) (propName: string) : PropertyStoreIC =
    let slowStore = createSlowStorePath propName
    let slowPathAddr = Marshal.GetFunctionPointerForDelegate(slowStore)

    let stub = jit.WriteCode(
        let code = CodeBuffer()
        code.Emit(X64.movImm64 Reg.R10 (uint64 slowPathAddr))
        code.Emit([| 0x41uy; 0xFFuy; 0xE2uy |])
        code.ToArray())

    {
        PropertyName = propName
        State = Cold
        StubAddress = stub
        SlowPathAddress = slowPathAddr
        JitCompiler = jit
    }

/// Update store IC after observing a new shape
let updateStoreIC (ic: PropertyStoreIC) (shapeId: int64) (slotIndex: int) =
    match ic.State with
    | Cold ->
        ic.State <- Monomorphic(shapeId, slotIndex)
        ic.StubAddress <- generateMonomorphicStoreStub ic.JitCompiler shapeId slotIndex ic.SlowPathAddress

    | Monomorphic(existingShape, _) when existingShape = shapeId ->
        ()

    | Monomorphic _ | Polymorphic _ ->
        // For stores, we go straight to megamorphic on shape change
        // (stores often cause shape transitions)
        ic.State <- Megamorphic

    | Megamorphic ->
        ()

/// IC stats for debugging
type ICStats = {
    mutable Hits: int64
    mutable Misses: int64
    mutable ShapeTransitions: int
}

let mutable globalStats = { Hits = 0L; Misses = 0L; ShapeTransitions = 0 }

let printStats() =
    printfn "IC Stats:"
    printfn "  Hits: %d" globalStats.Hits
    printfn "  Misses: %d" globalStats.Misses
    printfn "  Shape Transitions: %d" globalStats.ShapeTransitions
    let total = globalStats.Hits + globalStats.Misses
    if total > 0L then
        printfn "  Hit Rate: %.2f%%" (float globalStats.Hits / float total * 100.0)
