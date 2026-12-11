/// Hidden classes (shapes) for fast property access
///
/// Shapes form a transition tree rooted at the empty shape.
/// Each shape transition adds one property at a specific slot index.
/// Objects with the same property sequence share the same shape.
///
/// Example:
///   var p = {};      // Shape: {}
///   p.x = 1;         // Shape: {} -> {x:0}
///   p.y = 2;         // Shape: {x:0} -> {x:0, y:1}
module Js.Object.Shape

open System
open System.Collections.Generic

/// A shape (hidden class) describing object structure
type Shape = {
    /// Unique shape ID (used for IC checks)
    Id: int64
    /// Parent shape (before this property was added), None for root
    Parent: Shape option
    /// Property name added by this transition (None for root)
    PropertyName: string option
    /// Slot index for the property added by this transition
    PropertyIndex: int
    /// Child shapes (property name -> child shape)
    Transitions: Dictionary<string, Shape>
    /// All property names -> slot indices (cached for lookup)
    PropertyMap: Dictionary<string, int>
    /// Total number of slots needed for this shape
    SlotCount: int
    /// True if slot 0 is reserved for [[Prototype]] (not in PropertyMap)
    HasProto: bool
    /// True if this is a proxy shape (PROXY flag, bit 1 in descriptor flags)
    IsProxy: bool
}

/// Shape registry manages shape allocation and transitions
/// Shape IDs embed HeapTag.Object (2) in the low byte so that
/// readHeapTag correctly identifies JIT objects as objects.
/// Shape ID format: (counter << 8) | HeapTag.Object
/// This ensures the low byte of all shape IDs is 2, matching HeapTag.Object.
type ShapeRegistry() =
    let heapTagObject = 2L  // HeapTag.Object value
    let mutable nextCounter = 1L  // Counter for unique shape IDs (0 = empty shape)
    let shapes = Dictionary<int64, Shape>()
    let staticProtoShapes = Dictionary<string, Shape>(StringComparer.Ordinal)
    let overflowBlocks = Dictionary<int64, struct (int64 * int)>()

    /// The empty shape (root of all transition trees)
    /// ID = (0 << 8) | 2 = 2, so readHeapTag returns HeapTag.Object
    let emptyShape =
        let shapeId = (0L <<< 8) ||| heapTagObject  // = 2
        let shape = {
            Id = shapeId
            Parent = None
            PropertyName = None
            PropertyIndex = -1
            Transitions = Dictionary()
            PropertyMap = Dictionary()
            SlotCount = 0
            HasProto = false
            IsProxy = false
        }
        shapes.[shapeId] <- shape
        shape

    /// Proto base shape: slot 0 reserved for [[Prototype]], no named properties
    /// All proto-having objects transition from this shape
    let protoBaseShape =
        let shapeId = (nextCounter <<< 8) ||| heapTagObject
        nextCounter <- nextCounter + 1L
        let shape = {
            Id = shapeId
            Parent = None
            PropertyName = None
            PropertyIndex = -1
            Transitions = Dictionary()
            PropertyMap = Dictionary()
            SlotCount = 1  // slot 0 reserved for proto
            HasProto = true
            IsProxy = false
        }
        shapes.[shapeId] <- shape
        shape

    /// Proto+constructor shape: slot 0 = __proto__, slot 1 = constructor
    /// Used by auto-create function.prototype to include constructor property
    let protoCtorShape =
        let shapeId = (nextCounter <<< 8) ||| heapTagObject
        nextCounter <- nextCounter + 1L
        let propertyMap = Dictionary()
        propertyMap.["constructor"] <- 1
        let shape = {
            Id = shapeId
            Parent = Some protoBaseShape
            PropertyName = Some "constructor"
            PropertyIndex = 1
            Transitions = Dictionary()
            PropertyMap = propertyMap
            SlotCount = 2  // slot 0 = proto, slot 1 = constructor
            HasProto = true
            IsProxy = false
        }
        shapes.[shapeId] <- shape
        protoBaseShape.Transitions.["constructor"] <- shape
        shape

    /// Companion shape for functions with a single "prototype" property at slot 0
    /// Used by getProperty to lazily auto-create function.prototype
    let funcProtoCompanionShape =
        let shapeId = (nextCounter <<< 8) ||| heapTagObject
        nextCounter <- nextCounter + 1L
        let propertyMap = Dictionary()
        propertyMap.["prototype"] <- 0
        let shape = {
            Id = shapeId
            Parent = Some emptyShape
            PropertyName = Some "prototype"
            PropertyIndex = 0
            Transitions = Dictionary()
            PropertyMap = propertyMap
            SlotCount = 1
            HasProto = false
            IsProxy = false
        }
        shapes.[shapeId] <- shape
        shape

    /// Proxy shape: PROXY flag set (bit 1), 6 slots for internal proxy state
    /// Slot layout: [0]=__proto__(null), [1]=target, [2]=handler, [3]=getTrap, [4]=setTrap, [5]=hasTrap
    let proxyShape =
        let shapeId = (nextCounter <<< 8) ||| heapTagObject
        nextCounter <- nextCounter + 1L
        let shape = {
            Id = shapeId
            Parent = None
            PropertyName = None
            PropertyIndex = -1
            Transitions = Dictionary()
            PropertyMap = Dictionary()
            SlotCount = 6
            HasProto = false
            IsProxy = true
        }
        shapes.[shapeId] <- shape
        shape

    /// Data property descriptor shape used by native Object.getOwnPropertyDescriptor.
    /// Slot layout: [0]=[[Prototype]], [1]=enumerable, [2]=configurable,
    /// [3]=value, [4]=writable.
    let dataDescriptorShape =
        let mutable current = protoBaseShape
        for name in [ "enumerable"; "configurable"; "value"; "writable" ] do
            match current.Transitions.TryGetValue(name) with
            | true, existing ->
                current <- existing
            | false, _ ->
                let newSlotIndex = current.SlotCount
                let newPropertyMap = Dictionary(current.PropertyMap)
                newPropertyMap.[name] <- newSlotIndex

                let newId = (nextCounter <<< 8) ||| heapTagObject
                nextCounter <- nextCounter + 1L

                let newShape = {
                    Id = newId
                    Parent = Some current
                    PropertyName = Some name
                    PropertyIndex = newSlotIndex
                    Transitions = Dictionary()
                    PropertyMap = newPropertyMap
                    SlotCount = current.SlotCount + 1
                    HasProto = true
                    IsProxy = false
                }

                shapes.[newShape.Id] <- newShape
                current.Transitions.[name] <- newShape
                current <- newShape
        current

    /// Accessor property descriptor shape used by native Object.getOwnPropertyDescriptor.
    /// Slot layout: [0]=[[Prototype]], [1]=enumerable, [2]=configurable,
    /// [3]=get, [4]=set.
    let accessorDescriptorShape =
        let mutable current = protoBaseShape
        for name in [ "enumerable"; "configurable"; "get"; "set" ] do
            match current.Transitions.TryGetValue(name) with
            | true, existing ->
                current <- existing
            | false, _ ->
                let newSlotIndex = current.SlotCount
                let newPropertyMap = Dictionary(current.PropertyMap)
                newPropertyMap.[name] <- newSlotIndex

                let newId = (nextCounter <<< 8) ||| heapTagObject
                nextCounter <- nextCounter + 1L

                let newShape = {
                    Id = newId
                    Parent = Some current
                    PropertyName = Some name
                    PropertyIndex = newSlotIndex
                    Transitions = Dictionary()
                    PropertyMap = newPropertyMap
                    SlotCount = current.SlotCount + 1
                    HasProto = true
                    IsProxy = false
                }

                shapes.[newShape.Id] <- newShape
                current.Transitions.[name] <- newShape
                current <- newShape
        current

    member _.EmptyShape = emptyShape
    member _.ProtoBaseShape = protoBaseShape
    member _.ProtoCtorShape = protoCtorShape
    member _.FuncProtoCompanionShape = funcProtoCompanionShape
    member _.ProxyShape = proxyShape
    member _.DataDescriptorShape = dataDescriptorShape
    member _.AccessorDescriptorShape = accessorDescriptorShape

    /// Sync the managed counter with JIT runtime's ShapeCount to avoid ID collisions.
    /// JIT builtins (e.g., obj_set_prop) allocate shapes at runtime using ShapeCount,
    /// which is separate from this registry's nextCounter. Call this before compilation
    /// so new managed shapes get IDs beyond all JIT-allocated shapes.
    member _.SyncCounter(jitShapeCount: int64) =
        if jitShapeCount > nextCounter then
            nextCounter <- jitShapeCount

    /// Reset the counter to a checkpoint value (can go backwards).
    /// Also removes all managed shapes with counter >= the reset value,
    /// and clears their transition entries from parent shapes.
    /// Used by resetForNavigation to prevent shape table accumulation.
    member _.ResetCounter(targetCount: int64) =
        nextCounter <- targetCount
        staticProtoShapes.Clear()
        // Remove all shapes whose counter (top bits of ID) >= targetCount
        let toRemove = ResizeArray<int64>()
        for kvp in shapes do
            let counter = kvp.Key >>> 8
            if counter >= targetCount then
                toRemove.Add(kvp.Key)
        for id in toRemove do
            match shapes.TryGetValue(id) with
            | true, shape ->
                // Remove from parent's transition table
                match shape.Parent, shape.PropertyName with
                | Some parent, Some propName ->
                    parent.Transitions.Remove(propName) |> ignore
                | _ -> ()
                overflowBlocks.Remove(id) |> ignore
                shapes.Remove(id) |> ignore
            | _ -> ()

    /// Drop managed shape metadata with counter >= the checkpoint while keeping
    /// nextCounter unchanged. The native shape table remains authoritative for
    /// any already-synced/live runtime shapes that used these ids.
    member _.ForgetShapesFrom(targetCount: int64) =
        staticProtoShapes.Clear()
        let toRemove = ResizeArray<int64>()
        for kvp in shapes do
            let counter = kvp.Key >>> 8
            if counter >= targetCount then
                toRemove.Add(kvp.Key)
        for id in toRemove do
            match shapes.TryGetValue(id) with
            | true, shape ->
                match shape.Parent, shape.PropertyName with
                | Some parent, Some propName ->
                    parent.Transitions.Remove(propName) |> ignore
                | _ -> ()
                overflowBlocks.Remove(id) |> ignore
                shapes.Remove(id) |> ignore
            | _ -> ()

    /// Get the current counter value (next table index that would be allocated).
    /// Used by syncShapeTable to set ShapeCount correctly.
    member _.NextCounter = nextCounter

    member _.TryGetOverflowBlocks(shapeId: int64) =
        match overflowBlocks.TryGetValue(shapeId) with
        | true, blocks -> Some blocks
        | false, _ -> None

    member _.SetOverflowBlocks(shapeId: int64, startIndex: int64, blockCount: int) =
        overflowBlocks.[shapeId] <- struct (startIndex, blockCount)

    member _.GetShape(id: int64) =
        match shapes.TryGetValue(id) with
        | true, shape -> Some shape
        | false, _ -> None

    /// Transition from current shape by adding a property
    /// Returns existing transition if already cached, otherwise creates new shape
    member this.Transition(fromShape: Shape, propertyName: string) : Shape =
        // Check if transition already exists
        match fromShape.Transitions.TryGetValue(propertyName) with
        | true, existingShape -> existingShape
        | false, _ ->
            // Check if property already exists in this shape
            if fromShape.PropertyMap.ContainsKey(propertyName) then
                // Property already exists, no transition needed
                fromShape
            else
                // Create new shape with packed ID: (counter << 8) | HeapTag.Object
                let newSlotIndex = fromShape.SlotCount
                let newPropertyMap = Dictionary(fromShape.PropertyMap)
                newPropertyMap.[propertyName] <- newSlotIndex

                let newId = (nextCounter <<< 8) ||| heapTagObject
                nextCounter <- nextCounter + 1L

                let newShape = {
                    Id = newId
                    Parent = Some fromShape
                    PropertyName = Some propertyName
                    PropertyIndex = newSlotIndex
                    Transitions = Dictionary()
                    PropertyMap = newPropertyMap
                    SlotCount = fromShape.SlotCount + 1
                    HasProto = fromShape.HasProto
                    IsProxy = false
                }

                shapes.[newShape.Id] <- newShape
                fromShape.Transitions.[propertyName] <- newShape
                newShape

    /// Look up property slot in a shape
    member _.LookupSlot(shape: Shape, propertyName: string) : int option =
        match shape.PropertyMap.TryGetValue(propertyName) with
        | true, slot -> Some slot
        | false, _ -> None

    /// Get all property names for a shape
    member _.GetPropertyNames(shape: Shape) : string list =
        shape.PropertyMap.Keys |> Seq.toList

    /// Get shape by walking transition chain from empty
    /// Useful for reconstructing shapes from property lists
    member this.GetOrCreateShape(propertyNames: string list) : Shape =
        let mutable current = emptyShape
        for name in propertyNames do
            current <- this.Transition(current, name)
        current

    /// Get shape by walking transition chain from protoBaseShape
    /// Slot 0 is reserved for [[Prototype]], user properties start at slot 1
    member this.GetOrCreateShapeWithProto(propertyNames: string list) : Shape =
        let mutable current = protoBaseShape
        for name in propertyNames do
            current <- this.Transition(current, name)
        current

    /// Create/reuse a single final shape for a static object literal with a
    /// prototype slot. This avoids materializing every prefix transition for
    /// large immutable literal layouts; only the final shape is used by the
    /// object-literal fast path.
    member _.GetOrCreateStaticShapeWithProto(propertyNames: string list) : Shape * int list =
        let slotsByName = Dictionary<string, int>(StringComparer.Ordinal)
        let slotIndices = ResizeArray<int>()
        let uniqueNames = ResizeArray<string>()
        let propertyMap = Dictionary<string, int>(StringComparer.Ordinal)
        let mutable nextSlot = protoBaseShape.SlotCount
        for name in propertyNames do
            match slotsByName.TryGetValue name with
            | true, slot ->
                slotIndices.Add slot
            | false, _ ->
                let slot = nextSlot
                nextSlot <- nextSlot + 1
                slotsByName.[name] <- slot
                propertyMap.[name] <- slot
                uniqueNames.Add name
                slotIndices.Add slot
        if uniqueNames.Count = 0 then
            protoBaseShape, List.ofSeq slotIndices
        else
            let key = String.Join("\u001F", uniqueNames)
            match staticProtoShapes.TryGetValue key with
            | true, shape -> shape, List.ofSeq slotIndices
            | false, _ ->
                let shapeId = (nextCounter <<< 8) ||| heapTagObject
                nextCounter <- nextCounter + 1L
                let shape = {
                    Id = shapeId
                    Parent = Some protoBaseShape
                    PropertyName = None
                    PropertyIndex = -1
                    Transitions = Dictionary()
                    PropertyMap = propertyMap
                    SlotCount = nextSlot
                    HasProto = true
                    IsProxy = false
                }
                shapes.[shape.Id] <- shape
                staticProtoShapes.[key] <- shape
                shape, List.ofSeq slotIndices

    /// Enumerate managed IDs allocated since the native table's high-water mark.
    member _.ShapesFromCounter(first: int64) : ResizeArray<Shape> =
        let finish = nextCounter
        let list = ResizeArray<Shape>()
        for index in first .. finish - 1L do
            match shapes.TryGetValue((index <<< 8) ||| heapTagObject) with
            | true, shape -> list.Add shape
            | _ -> ()
        list

    /// Get all registered shapes
    member _.AllShapes() : Shape list =
        shapes.Values |> Seq.toList

/// Global shape registry (mutable for per-tab swapping)
let mutable registry = ShapeRegistry()

/// Get the empty shape
let empty() = registry.EmptyShape

/// Get the shape ID (for IC comparisons)
let shapeId (shape: Shape) = shape.Id

/// Get slot count (for allocation sizing)
let slotCount (shape: Shape) = shape.SlotCount
