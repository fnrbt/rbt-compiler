/// Two-space copying garbage collector
module Js.Runtime.Gc

open System
open System.Runtime.InteropServices
open Js.Asm.StructuredV2
open Js.Asm.Encoding
open Js.Asm.Jit
open Js.Value.Tagged
open Js.Object.JsObject
open Js.Runtime.Heap

/// Object size for copying (header + max slots)
let COPY_SIZE = HEADER_SIZE + SLOT_SIZE * MAX_SLOTS

/// Check if a value looks like a pointer into a memory region
let isPointerInto (value: uint64) (base': nativeint) (limit: nativeint) : bool =
    if value &&& 0x7UL <> 1UL then false  // Not an object tag
    else
        let ptr = nativeint (int64 (value >>> 3) <<< 3)
        ptr >= base' && ptr < limit

/// Copy an object from from-space to to-space
/// Returns new location
let copyObject (fromPtr: nativeint) (toPtr: nativeint) : nativeint =
    // Copy fixed size (wasteful but simple)
    let mutable src = fromPtr
    let mutable dst = toPtr
    for i = 0 to COPY_SIZE - 1 do
        Marshal.WriteByte(dst + nativeint i, Marshal.ReadByte(src + nativeint i))

    // Write forwarding pointer in old location (negative shape ID)
    Marshal.WriteInt64(fromPtr, -(int64 toPtr))

    toPtr

/// Get forwarding pointer if object was already copied
let getForwardingPtr (objPtr: nativeint) : nativeint option =
    let shapeId = Marshal.ReadInt64(objPtr)
    if shapeId < 0L then
        Some (nativeint -shapeId)
    else
        None

/// Scan an object's slots and update pointers
let scanObject (objPtr: nativeint) (fromBase: nativeint) (fromLimit: nativeint) (toPtr: nativeint ref) : unit =
    // Read shape to know how many slots
    let shapeId = Marshal.ReadInt64(objPtr)
    let shape = Js.Object.Shape.registry.GetShape(shapeId)

    match shape with
    | Some s ->
        let maxSlot =
            if s.PropertyMap.Count = 0 then 0
            else s.PropertyMap.Values |> Seq.max

        // Scan each slot
        for i = 0 to maxSlot do
            let slotOffset = HEADER_SIZE + i * SLOT_SIZE
            let slotValue = uint64 (Marshal.ReadInt64(objPtr + nativeint slotOffset))

            if isPointerInto slotValue fromBase fromLimit then
                let oldPtr = nativeint (int64 (slotValue >>> 3) <<< 3)

                match getForwardingPtr oldPtr with
                | Some newPtr ->
                    // Already copied, update pointer
                    let newValue = (uint64 newPtr) ||| 1UL
                    Marshal.WriteInt64(objPtr + nativeint slotOffset, int64 newValue)
                | None ->
                    // Not copied yet, copy now
                    let newPtr = !toPtr
                    copyObject oldPtr newPtr |> ignore
                    toPtr := newPtr + nativeint COPY_SIZE

                    // Update pointer in slot
                    let newValue = (uint64 newPtr) ||| 1UL
                    Marshal.WriteInt64(objPtr + nativeint slotOffset, int64 newValue)
    | None -> ()

/// Garbage collect: copy live objects from from-space to to-space
/// stackBase, stackTop: bounds of stack to scan for roots
let collect (heap: Heap) (stackBase: nativeint) (stackTop: nativeint) : unit =
    let fromBase = heap.FromSpaceBase()
    let fromLimit = heap.FromSpaceLimit()
    let toBase = heap.ToSpaceBase()

    let mutable toFree = toBase
    let mutable scanPtr = toBase

    // Phase 1: Scan stack for roots
    let mutable stackPtr = stackBase
    while stackPtr < stackTop do
        let value = uint64 (Marshal.ReadInt64(stackPtr))

        if isPointerInto value fromBase fromLimit then
            let objPtr = nativeint (int64 (value >>> 3) <<< 3)

            match getForwardingPtr objPtr with
            | Some newPtr ->
                // Already copied, update stack slot
                let newValue = (uint64 newPtr) ||| 1UL
                Marshal.WriteInt64(stackPtr, int64 newValue)
            | None ->
                // Copy object
                let newPtr = toFree
                copyObject objPtr newPtr |> ignore
                toFree <- toFree + nativeint COPY_SIZE

                // Update stack slot
                let newValue = (uint64 newPtr) ||| 1UL
                Marshal.WriteInt64(stackPtr, int64 newValue)

        stackPtr <- stackPtr + nativeint 8

    // Phase 2: Cheney scan - process copied objects
    let toFreeRef = ref toFree
    while scanPtr < !toFreeRef do
        scanObject scanPtr fromBase fromLimit toFreeRef
        scanPtr <- scanPtr + nativeint COPY_SIZE

    let toFree = !toFreeRef

    // Phase 3: Flip spaces
    let bytesUsed = int (toFree - toBase)
    heap.FlipSpaces(bytesUsed)

/// Delegate for GC routine
type GcFunc = delegate of stackBase: nativeint * stackTop: nativeint -> unit

/// Compile GC entry point (calls F# collect function)
let compileGcEntry (jit: JitCompiler) (heap: Heap) : nativeint =
    let collectFunc = Marshal.GetFunctionPointerForDelegate(GcFunc(fun stackBase stackTop ->
        collect heap stackBase stackTop
    ))

    // Simple wrapper that calls F# collect
    let code = asm (
        S.seq [
            // Args already in RDI, RSI (stack base, top)
            S.sub Reg.RSP 8
            S.movi64 Reg.RAX (uint64 collectFunc)
            S.raw [| 0xFFuy; 0xD0uy |]  // call rax
            S.addi Reg.RSP 8
            S.ret
        ]
    )

    jit.WriteCode(code)
