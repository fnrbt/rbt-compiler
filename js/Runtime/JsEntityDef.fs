module Js.Runtime.JsEntityDef

type PropertyAttrs = {
    Writable: bool
    Enumerable: bool
    Configurable: bool
}

module PropertyAttrs =
    let create writable enumerable configurable = {
        Writable = writable
        Enumerable = enumerable
        Configurable = configurable
    }

    let data = create true true true
    let method_ = create true false true
    let frozen = create false false false

type ValueDef =
    | Constant of int64
    | RuntimeMethod of name: string * impl: (int64 -> int64 array -> int64)
    | ManagedServiceMethod of name: string * impl: (int64 -> int64 array -> int64)
    | SourceMethod of source: string
    | NativeBuiltin of builtinName: string * arityHint: int option
    | NativeBuiltinArgc1 of builtinName: string

type MemberKey =
    | StringKey of string
    | SymbolValueKey of int64

type MemberDef = {
    Key: MemberKey
    Value: ValueDef
    Attrs: PropertyAttrs
}

type AccessorDef = {
    Key: MemberKey
    Getter: ValueDef option
    Setter: ValueDef option
    Attrs: PropertyAttrs
}

type HiddenSlotInit = {
    Slot: Js.Runtime.LegacyManagedRuntime.HiddenSlot
    Value: int64 option
}

type EntityMember =
    | ValueMember of MemberDef
    | AccessorMember of AccessorDef

type PrototypeDef = {
    DebugName: string option
    PrototypeOf: unit -> int64
    SlotCapacity: int option
    HiddenSlots: HiddenSlotInit list
    Members: EntityMember list
}

type ClassDef = {
    Name: string
    Constructor: ValueDef
    ConstructorPrototype: unit -> int64
    HiddenSlots: HiddenSlotInit list
    InstancePrototype: PrototypeDef
    StaticMembers: EntityMember list
}

let valueMember key value attrs =
    ValueMember {
        Key = key
        Value = Constant value
        Attrs = attrs
    }

let data name value = valueMember (StringKey name) value PropertyAttrs.data

let readonlyData name value = valueMember (StringKey name) value PropertyAttrs.frozen

let symbolData keyBits value = valueMember (SymbolValueKey keyBits) value PropertyAttrs.data

let symbolReadonlyData keyBits value = valueMember (SymbolValueKey keyBits) value PropertyAttrs.frozen

let private methodMember key valueDef =
    ValueMember {
        Key = key
        Value = valueDef
        Attrs = PropertyAttrs.method_
    }

let methodRuntime name impl = methodMember (StringKey name) (RuntimeMethod(name, impl))

let methodManagedService name impl =
    ValueMember {
        Key = StringKey name
        Value = ManagedServiceMethod(name, impl)
        Attrs = PropertyAttrs.method_
    }

let methodSource name source = methodMember (StringKey name) (SourceMethod source)

let methodBuiltin name builtinName = methodMember (StringKey name) (NativeBuiltin(builtinName, None))

let methodBuiltin0 name builtinName = methodMember (StringKey name) (NativeBuiltin(builtinName, Some 0))

let methodBuiltin1 name builtinName = methodMember (StringKey name) (NativeBuiltin(builtinName, Some 1))

let methodBuiltin2 name builtinName = methodMember (StringKey name) (NativeBuiltin(builtinName, Some 2))

let methodBuiltin3 name builtinName = methodMember (StringKey name) (NativeBuiltin(builtinName, Some 3))

let accessor key getter setter attrs =
    AccessorMember {
        Key = key
        Getter = getter
        Setter = setter
        Attrs = attrs
    }

let accessorNamed name getter setter attrs = accessor (StringKey name) getter setter attrs

let accessorSymbol keyBits getter setter attrs = accessor (SymbolValueKey keyBits) getter setter attrs

let hiddenSlot slot value = { Slot = slot; Value = value }

let prototype debugName prototypeOf slotCapacity members = {
    DebugName = debugName
    PrototypeOf = prototypeOf
    SlotCapacity = slotCapacity
    HiddenSlots = []
    Members = members
}

let prototypeWithHidden debugName prototypeOf slotCapacity hiddenSlots members = {
    DebugName = debugName
    PrototypeOf = prototypeOf
    SlotCapacity = slotCapacity
    HiddenSlots = hiddenSlots
    Members = members
}

let classDef name ctor ctorProto instanceProto staticMembers = {
    Name = name
    Constructor = ctor
    ConstructorPrototype = ctorProto
    HiddenSlots = []
    InstancePrototype = instanceProto
    StaticMembers = staticMembers
}

let classDefWithHidden name ctor ctorProto hiddenSlots instanceProto staticMembers = {
    Name = name
    Constructor = ctor
    ConstructorPrototype = ctorProto
    HiddenSlots = hiddenSlots
    InstancePrototype = instanceProto
    StaticMembers = staticMembers
}
