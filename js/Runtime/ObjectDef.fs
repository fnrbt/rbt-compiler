/// Declarative runtime-side object/prototype builder.
///
/// This is a small managed API for defining JS objects, prototypes, and
/// constructor/prototype links without going through JS prelude code.
module Js.Runtime.ObjectDef

open System
open System.Collections.Generic
open System.Runtime.InteropServices
open Microsoft.FSharp.Quotations
open Js.Value.Tagged
open Js.Runtime.Context
open Js.Runtime.Heap
open Js.Runtime.JsEntityDef
open Js.Compile
open Js.QuoteLang.TypedPtr
open Js.QuoteLang.QuoteLang

let private baselineV4Enabled () =
    Environment.GetEnvironmentVariable("JS_BASELINE_V4") = "1"

type PropertyFlags = private PropertyFlags of int32

module PropertyFlags =
    let create (writable: bool) (enumerable: bool) (configurable: bool) =
        let bits =
            (if writable then 1 else 0)
            ||| (if enumerable then 2 else 0)
            ||| (if configurable then 4 else 0)
        PropertyFlags bits

    let data = create true true true
    let method_ = create true false true
    let frozen = create false false false

    let internal rawFlags (PropertyFlags bits) =
        bits &&& 0x7F

type PropertySpec = {
    Name: string
    Value: int64
    Flags: PropertyFlags
}

type PropertyKeySpec =
    | NamedKey of string
    | SymbolKey of int64

type KeyedPropertySpec = {
    Key: PropertyKeySpec
    Value: int64
    Flags: PropertyFlags
}

type ObjectSpec = {
    DebugName: string option
    Prototype: int64 option
    SlotCapacity: int option
    Properties: PropertySpec list
}

type NativeBuiltinMethodSpec =
    | NativeBuiltin0 of name: string * builtinName: string
    | NativeBuiltin1 of name: string * builtinName: string
    | NativeBuiltin2 of name: string * builtinName: string

type QuotedMethodSpec =
    | Quoted0 of name: string * quotation: Expr<Val -> int64>
    | Quoted1 of name: string * quotation: Expr<Val -> Val -> int64>
    | Quoted2 of name: string * quotation: Expr<Val -> Val -> Val -> int64>

type NativeMethodBody =
    | Builtin0 of builtinName: string
    | Builtin1 of builtinName: string
    | Builtin2 of builtinName: string
    | Quote0 of quotation: Expr<Val -> int64>
    | Quote1 of quotation: Expr<Val -> Val -> int64>
    | Quote2 of quotation: Expr<Val -> Val -> Val -> int64>

let mutable private propertyNameValueCache = Collections.Generic.Dictionary<string, int64>()
let mutable private activeObjectDefJit: Js.Asm.Jit.JitCompiler option = None
let mutable private publishGlobalThunk: Compile.CompiledFuncWithHeap option = None
let mutable private definePropertyThunk: Compile.CompiledFuncWithHeap option = None
let mutable private setPropertyFlagsThunk: Compile.CompiledFuncWithHeap option = None
let mutable private setAccessorSetterThunk: Compile.CompiledFuncWithHeap option = None
let mutable private createObjectThunk: Compile.CompiledFuncWithHeap option = None
let mutable private setPrototypeThunk: Compile.CompiledFuncWithHeap option = None
let mutable private setConstructImplementationThunk: Compile.CompiledFuncWithHeap option = None

let private syncHeapFromContext () =
    let jitAllocPtr = Marshal.ReadInt64(Context.contextPtr)
    if jitAllocPtr > 0L then
        Heap.get().SyncWithJitAllocPtr(nativeint jitAllocPtr)

let private syncAllocPtrToContext () =
    let freePtr = Heap.get().FreePtr()
    Marshal.WriteInt64(Context.contextPtr, int64 freePtr)

let propertyNameValue (name: string) =
    match propertyNameValueCache.TryGetValue name with
    | true, bits -> bits
    | _ ->
        syncHeapFromContext ()
        let bits = int64 (Heap.get().AllocPermanentStringValue(name).Bits)
        syncAllocPtrToContext ()
        propertyNameValueCache.[name] <- bits
        bits

let private setActiveObjectDefJit (jit: Js.Asm.Jit.JitCompiler) =
    activeObjectDefJit <- Some jit

let private requireActiveObjectDefJit () =
    match activeObjectDefJit with
    | Some jit -> jit
    | None -> invalidOp "ObjectDef JIT-side installer used before runtime bootstrap initialized the JIT"

let private compileObjectDefThunk
    (jit: Js.Asm.Jit.JitCompiler)
    (label: string)
    (quotation: Expr<Js.QuoteLang.JsHeap.Value>)
    =
    let hl = Js.QuoteLang.Compile.compileGcQuotation quotation.Raw
    let backend = Js.Asm.Backend.X64Backend() :> Js.Asm.BackendInterface.IBackend
    let addr = Compile.compileIRToMachineCode backend jit hl
    Marshal.GetDelegateForFunctionPointer<Compile.CompiledFuncWithHeap>(nativeint addr)

let private getPublishGlobalThunk (jit: Js.Asm.Jit.JitCompiler) =
    match publishGlobalThunk with
    | Some thunk -> thunk
    | None ->
        let quotation =
            <@
                let value = Js.QuoteLang.JsHeap.runtimeScratchRoot0()
                let name = Js.QuoteLang.JsHeap.runtimeScratchRoot1()
                Js.QuoteLang.JsHeap.setByValue (Js.QuoteLang.JsHeap.globalThis()) name value |> ignore
                Js.QuoteLang.JsHeap.undefined()
            @>
        let thunk = compileObjectDefThunk jit "objectdef-publish-global" quotation
        publishGlobalThunk <- Some thunk
        thunk

let private getDefinePropertyThunk (jit: Js.Asm.Jit.JitCompiler) =
    match definePropertyThunk with
    | Some thunk -> thunk
    | None ->
        let quotation =
            <@
                let target = Js.QuoteLang.JsHeap.runtimeScratchRoot0()
                let name = Js.QuoteLang.JsHeap.runtimeScratchRoot1()
                let value = Js.QuoteLang.JsHeap.runtimeScratchRoot2()
                let flags = Js.QuoteLang.JsHeap.runtimeScratchInt3()
                Js.QuoteLang.JsHeap.defineOwnDataByValue target name value |> ignore
                Js.QuoteLang.JsHeap.setOwnPropertyFlagsByValue target name flags |> ignore
                Js.QuoteLang.JsHeap.undefined()
            @>
        let thunk = compileObjectDefThunk jit "objectdef-define-property" quotation
        definePropertyThunk <- Some thunk
        thunk

let private getSetPropertyFlagsThunk (jit: Js.Asm.Jit.JitCompiler) =
    match setPropertyFlagsThunk with
    | Some thunk -> thunk
    | None ->
        let quotation =
            <@
                let target = Js.QuoteLang.JsHeap.runtimeScratchRoot0()
                let name = Js.QuoteLang.JsHeap.runtimeScratchRoot1()
                let flags = Js.QuoteLang.JsHeap.runtimeScratchInt3()
                Js.QuoteLang.JsHeap.setOwnPropertyFlagsByValue target name flags |> ignore
                Js.QuoteLang.JsHeap.undefined()
            @>
        let thunk = compileObjectDefThunk jit "objectdef-set-property-flags" quotation
        setPropertyFlagsThunk <- Some thunk
        thunk

let private getSetAccessorSetterThunk (jit: Js.Asm.Jit.JitCompiler) =
    match setAccessorSetterThunk with
    | Some thunk -> thunk
    | None ->
        let quotation =
            <@
                let target = Js.QuoteLang.JsHeap.runtimeScratchRoot0()
                let name = Js.QuoteLang.JsHeap.runtimeScratchRoot1()
                let setter = Js.QuoteLang.JsHeap.runtimeScratchRoot2()
                Js.QuoteLang.JsHeap.setAccessorSetter target name setter |> ignore
                Js.QuoteLang.JsHeap.undefined()
            @>
        let thunk = compileObjectDefThunk jit "objectdef-set-accessor-setter" quotation
        setAccessorSetterThunk <- Some thunk
        thunk

let private getCreateObjectThunk (jit: Js.Asm.Jit.JitCompiler) =
    match createObjectThunk with
    | Some thunk -> thunk
    | None ->
        let quotation =
            <@
                let proto = Js.QuoteLang.JsHeap.runtimeScratchRoot0()
                Js.QuoteLang.JsHeap.newObjectWithPrototype proto
            @>
        let thunk = compileObjectDefThunk jit "objectdef-create-object" quotation
        createObjectThunk <- Some thunk
        thunk

let private getSetPrototypeThunk (jit: Js.Asm.Jit.JitCompiler) =
    match setPrototypeThunk with
    | Some thunk -> thunk
    | None ->
        let quotation =
            <@
                let target = Js.QuoteLang.JsHeap.runtimeScratchRoot0()
                let proto = Js.QuoteLang.JsHeap.runtimeScratchRoot1()
                Js.QuoteLang.JsHeap.setPrototype target proto |> ignore
                Js.QuoteLang.JsHeap.undefined()
            @>
        let thunk = compileObjectDefThunk jit "objectdef-set-prototype" quotation
        setPrototypeThunk <- Some thunk
        thunk
let private getSetConstructImplementationThunk (jit: Js.Asm.Jit.JitCompiler) =
    match setConstructImplementationThunk with
    | Some thunk -> thunk
    | None ->
        let quotation =
            <@
                let target = Js.QuoteLang.JsHeap.runtimeScratchRoot0()
                let implementation = Js.QuoteLang.JsHeap.runtimeScratchRoot1()
                Js.QuoteLang.JsHeap.setConstructor target true |> ignore
                if implementation <> Js.QuoteLang.JsHeap.undefined() then
                    Js.QuoteLang.JsHeap.hiddenSet
                        target
                        Js.QuoteLang.JsHeap.HiddenSlot.constructImplementation
                        implementation
                    |> ignore
                Js.QuoteLang.JsHeap.undefined()
            @>
        let thunk = compileObjectDefThunk jit "objectdef-set-construct-implementation" quotation
        setConstructImplementationThunk <- Some thunk
        thunk

let private clearRuntimeScratchRoots () =
    writeCtx64 (int ContextOffsets.RuntimeScratchRoot0) 0L
    writeCtx64 (int ContextOffsets.RuntimeScratchRoot1) 0L
    writeCtx64 (int ContextOffsets.RuntimeScratchRoot2) 0L
    writeCtx64 (int ContextOffsets.RuntimeScratchRoot3) 0L
    writeCtx64 (int ContextOffsets.RuntimeScratchRoot4) 0L
    writeCtx64 (int ContextOffsets.RuntimeScratchRoot5) 0L
    writeCtx64 (int ContextOffsets.RuntimeScratchRoot6) 0L

let private writeRuntimeScratchRoot (index: int) (value: int64) =
    let offset =
        match index with
        | 0 -> ContextOffsets.RuntimeScratchRoot0
        | 1 -> ContextOffsets.RuntimeScratchRoot1
        | 2 -> ContextOffsets.RuntimeScratchRoot2
        | 3 -> ContextOffsets.RuntimeScratchRoot3
        | _ -> invalidArg "index" "ObjectDef runtime scratch root index must be in 0..3"
    writeCtx64 (int offset) value

let private runObjectDefThunk (label: string) (thunk: Compile.CompiledFuncWithHeap) (roots: int64 array) =
    if roots.Length > 4 then
        invalidArg "roots" "ObjectDef thunks have four runtime scratch roots"
    let rootStart = Js.Runtime.Roots.pushTemporaryRoots roots
    try
        let rooted = Js.Runtime.Roots.readTemporaryRoots rootStart roots.Length
        clearRuntimeScratchRoots ()
        for i = 0 to rooted.Length - 1 do
            writeRuntimeScratchRoot i rooted[i]
        let result = Compile.runWithHeapNamed label thunk
        for i = 0 to rooted.Length - 1 do
            let offset =
                match i with
                | 0 -> ContextOffsets.RuntimeScratchRoot0
                | 1 -> ContextOffsets.RuntimeScratchRoot1
                | 2 -> ContextOffsets.RuntimeScratchRoot2
                | _ -> ContextOffsets.RuntimeScratchRoot3
            Js.Runtime.Roots.writeTemporaryRoot (rootStart + i) (readCtx64 (int offset))
        syncAllocPtrToContext ()
        result
    finally
        clearRuntimeScratchRoots ()
        Js.Runtime.Roots.popTemporaryRoots rootStart

let private definePropertyViaJit (targetBits: int64) (property: PropertySpec) =
    let rootStart = Js.Runtime.Roots.pushTemporaryRoots [| targetBits; property.Value |]
    try
        let nameBits = propertyNameValue property.Name
        let rooted = Js.Runtime.Roots.readTemporaryRoots rootStart 2
        let thunk = getDefinePropertyThunk (requireActiveObjectDefJit ())
        runObjectDefThunk
            (sprintf "objectdef-define-property:%s" property.Name)
            thunk
            [|
                rooted[0]
                nameBits
                rooted[1]
                int64 (PropertyFlags.rawFlags property.Flags)
            |] |> ignore
    finally
        Js.Runtime.Roots.popTemporaryRoots rootStart

let private setPropertyRawFlagsViaJit (targetBits: int64) (propertyName: string) (rawFlags: int32) =
    let rootStart = Js.Runtime.Roots.pushTemporaryRoots [| targetBits |]
    try
        let nameBits = propertyNameValue propertyName
        let rooted = Js.Runtime.Roots.readTemporaryRoots rootStart 1
        let thunk = getSetPropertyFlagsThunk (requireActiveObjectDefJit ())
        runObjectDefThunk
            (sprintf "objectdef-set-property-flags:%s" propertyName)
            thunk
            [|
                rooted[0]
                nameBits
                0L
                int64 (rawFlags &&& 0x7F)
            |] |> ignore
    finally
        Js.Runtime.Roots.popTemporaryRoots rootStart

let private setAccessorSetterViaJit (targetBits: int64) (propertyName: string) (setterBits: int64) =
    let rootStart = Js.Runtime.Roots.pushTemporaryRoots [| targetBits; setterBits |]
    try
        let nameBits = propertyNameValue propertyName
        let rooted = Js.Runtime.Roots.readTemporaryRoots rootStart 2
        let thunk = getSetAccessorSetterThunk (requireActiveObjectDefJit ())
        runObjectDefThunk
            (sprintf "objectdef-set-accessor-setter:%s" propertyName)
            thunk
            [|
                rooted[0]
                nameBits
                rooted[1]
            |] |> ignore
    finally
        Js.Runtime.Roots.popTemporaryRoots rootStart

let private createObjectViaJit (protoBits: int64) =
    let thunk = getCreateObjectThunk (requireActiveObjectDefJit ())
    runObjectDefThunk "objectdef-create-object" thunk [| protoBits |]

let private setPrototypeBits (objBits: int64) (protoBits: int64) =
    let thunk = getSetPrototypeThunk (requireActiveObjectDefJit ())
    runObjectDefThunk "objectdef-set-prototype" thunk [| objBits; protoBits |] |> ignore
let private setConstructImplementation (ctorBits: int64) (implementationBits: int64) =
    let thunk = getSetConstructImplementationThunk (requireActiveObjectDefJit ())
    runObjectDefThunk "objectdef-set-construct-implementation" thunk [| ctorBits; implementationBits |] |> ignore

let private defineObjectInternal (spec: ObjectSpec) =
    syncHeapFromContext ()
    let protoRoot = spec.Prototype |> Option.defaultValue (int64 jsNull)
    let bits = createObjectViaJit protoRoot
    let initialRoots =
        Array.append
            [| bits |]
            (spec.Properties |> List.map (fun p -> p.Value) |> List.toArray)
    let rootStart = Js.Runtime.Roots.pushTemporaryRoots initialRoots
    try
        let rooted = Js.Runtime.Roots.readTemporaryRoots rootStart initialRoots.Length
        let liveBits = rooted[0]
        for i = 0 to spec.Properties.Length - 1 do
            let prop = spec.Properties[i]
            let liveTargetBits = Js.Runtime.Roots.readTemporaryRoots rootStart 1 |> fun xs -> xs[0]
            let liveValueBits = Js.Runtime.Roots.readTemporaryRoots (rootStart + 1 + i) 1 |> fun xs -> xs[0]
            definePropertyViaJit liveTargetBits { prop with Value = liveValueBits }
        syncAllocPtrToContext ()
        Js.Runtime.Roots.readTemporaryRoots rootStart 1 |> fun xs -> xs[0]
    finally
        Js.Runtime.Roots.popTemporaryRoots rootStart

let defineObjectRaw (spec: ObjectSpec) =
    defineObjectInternal spec

let definePrototypeRaw (spec: ObjectSpec) =
    defineObjectInternal spec

let defineProperty (targetBits: int64) (property: PropertySpec) =
    syncHeapFromContext ()
    definePropertyViaJit targetBits property
    syncAllocPtrToContext ()

let private symbolKeyToInternalName (keyBits: int64) =
    let tag = keyBits &&& 7L
    if tag = Tag.Symbol then
        match keyBits >>> 3 with
        | 1L -> "@@1"
        | 2L -> "@@2"
        | 3L -> "@@3"
        | 4L -> "@@4"
        | _ -> "@@0"
    elif tag = Tag.Heap && keyBits <> 0L then
        // "@@s<id>": the id symbol_alloc stored in the last slot of the symbol's property array.
        let heapBase = nativeint (Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.HeapBase))
        let propsRef = System.Runtime.InteropServices.Marshal.ReadInt32(heapBase + nativeint keyBits + 8n)
        let idSmi = System.Runtime.InteropServices.Marshal.ReadInt32(heapBase + nativeint propsRef + 64n)
        sprintf "@@s%d" (idSmi >>> 3)
    else
        "@@0"

let defineKeyedProperty (targetBits: int64) (property: KeyedPropertySpec) =
    match property.Key with
    | NamedKey name ->
        defineProperty targetBits { Name = name; Value = property.Value; Flags = property.Flags }
    | SymbolKey keyBits ->
        defineProperty targetBits { Name = symbolKeyToInternalName keyBits; Value = property.Value; Flags = property.Flags }

let private bootstrapNumberConstant (_value: double) =
    // NumberRuntime installs the JS-visible values from QuoteLang before user
    // code can observe them. Keep the bootstrap scaffold free of managed
    // number allocation.
    int64 jsUndefined

let private defineObjectGetOwnPropertyDescriptorMethod
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    =
    let codeAddr = Compile.compileJsObjectGetOwnPropertyDescriptorMethodAdapter jit
    let methodBits = int64 (BridgeClass.createFunction codeAddr)
    defineProperty targetBits { Name = "getOwnPropertyDescriptor"; Value = methodBits; Flags = PropertyFlags.method_ }
    methodBits

let private defineNativeMethodCode0 (jit: Js.Asm.Jit.JitCompiler) (builtinAddr: int64) =
    Compile.compileJsMethodBuiltinAdapter0 jit builtinAddr

let private defineNativeMethodCode1 (jit: Js.Asm.Jit.JitCompiler) (builtinAddr: int64) =
    Compile.compileJsMethodBuiltinAdapter1 jit builtinAddr

let private defineNativeMethodCode2 (jit: Js.Asm.Jit.JitCompiler) (builtinAddr: int64) =
    Compile.compileJsMethodBuiltinAdapter2 jit builtinAddr

let private defineNativeMethodCode3 (jit: Js.Asm.Jit.JitCompiler) (builtinAddr: int64) =
    Compile.compileJsMethodBuiltinAdapter3 jit builtinAddr

let private defineNativeFunctionCode0 (jit: Js.Asm.Jit.JitCompiler) (builtinAddr: int64) =
    Compile.compileJsBuiltinAdapter0 jit builtinAddr

let private defineNativeFunctionCode1 (jit: Js.Asm.Jit.JitCompiler) (builtinAddr: int64) =
    Compile.compileJsBuiltinAdapter1 jit builtinAddr

let private defineNativeFunctionCode1ReturnArg0 (jit: Js.Asm.Jit.JitCompiler) (builtinAddr: int64) =
    Compile.compileJsBuiltinAdapter1ReturnArg0 jit builtinAddr

let private compileObjectFreezeStaticAdapter (jit: Js.Asm.Jit.JitCompiler) =
    defineNativeFunctionCode1ReturnArg0 jit (Js.Runtime.BuiltinRegistry.getAddress "js_object_freeze")

let private compileObjectSealStaticAdapter (jit: Js.Asm.Jit.JitCompiler) =
    defineNativeFunctionCode1ReturnArg0 jit (Js.Runtime.BuiltinRegistry.getAddress "js_object_seal")

let private compileObjectPreventExtensionsStaticAdapter (jit: Js.Asm.Jit.JitCompiler) =
    defineNativeFunctionCode1ReturnArg0 jit (Js.Runtime.BuiltinRegistry.getAddress "js_object_prevent_extensions")

let private defineNativeFunctionCode2 (jit: Js.Asm.Jit.JitCompiler) (builtinAddr: int64) =
    Compile.compileJsBuiltinAdapter2 jit builtinAddr

let private defineNativeFunctionCode3 (jit: Js.Asm.Jit.JitCompiler) (builtinAddr: int64) =
    Compile.compileJsBuiltinAdapter3 jit builtinAddr

let private defineNativeFunctionCode4 (jit: Js.Asm.Jit.JitCompiler) (builtinAddr: int64) =
    Compile.compileJsBuiltinAdapter4 jit builtinAddr

let private builtinAddress (name: string) =
    Js.Runtime.BuiltinRegistry.getAddress name

let private defineBuiltinFunctionValue0 (jit: Js.Asm.Jit.JitCompiler) (builtinName: string) =
    int64 (BridgeClass.createFunction (defineNativeFunctionCode0 jit (builtinAddress builtinName)))

let private defineBuiltinFunctionValue1 (jit: Js.Asm.Jit.JitCompiler) (builtinName: string) =
    int64 (BridgeClass.createFunction (defineNativeFunctionCode1 jit (builtinAddress builtinName)))

let private defineBuiltinFunctionValueArgc1 (jit: Js.Asm.Jit.JitCompiler) (builtinName: string) =
    int64 (BridgeClass.createFunction (Compile.compileJsBuiltinAdapterArgc1 jit (builtinAddress builtinName)))

let private defineBuiltinFunctionValue2 (jit: Js.Asm.Jit.JitCompiler) (builtinName: string) =
    int64 (BridgeClass.createFunction (defineNativeFunctionCode2 jit (builtinAddress builtinName)))

let private defineBuiltinFunctionValue3 (jit: Js.Asm.Jit.JitCompiler) (builtinName: string) =
    int64 (BridgeClass.createFunction (defineNativeFunctionCode3 jit (builtinAddress builtinName)))

let private defineBuiltinFunctionValue4 (jit: Js.Asm.Jit.JitCompiler) (builtinName: string) =
    int64 (BridgeClass.createFunction (defineNativeFunctionCode4 jit (builtinAddress builtinName)))

let private defineBuiltinMethodValue0 (jit: Js.Asm.Jit.JitCompiler) (builtinName: string) =
    int64 (BridgeClass.createFunction (defineNativeMethodCode0 jit (builtinAddress builtinName)))

let private defineBuiltinMethodValue2 (jit: Js.Asm.Jit.JitCompiler) (builtinName: string) =
    int64 (BridgeClass.createFunction (defineNativeMethodCode2 jit (builtinAddress builtinName)))

let private defineBuiltinFunctionProperty1
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (builtinName: string)
    =
    let methodBits = defineBuiltinFunctionValue1 jit builtinName
    defineProperty targetBits { Name = name; Value = methodBits; Flags = flags }
    methodBits

let private defineBuiltinFunctionProperty2
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (builtinName: string)
    =
    let methodBits = defineBuiltinFunctionValue2 jit builtinName
    defineProperty targetBits { Name = name; Value = methodBits; Flags = flags }
    methodBits

let private defineBuiltinFunctionProperty3
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (builtinName: string)
    =
    let methodBits = defineBuiltinFunctionValue3 jit builtinName
    defineProperty targetBits { Name = name; Value = methodBits; Flags = flags }
    methodBits

let private defineBuiltinFunctionProperty4
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (builtinName: string)
    =
    let methodBits = defineBuiltinFunctionValue4 jit builtinName
    defineProperty targetBits { Name = name; Value = methodBits; Flags = flags }
    methodBits

let defineNativeMethodProperty0
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (builtinAddr: int64)
    =
    let codeAddr = defineNativeMethodCode0 jit builtinAddr
    let methodBits = int64 (BridgeClass.createFunction codeAddr)
    defineProperty targetBits { Name = name; Value = methodBits; Flags = flags }
    methodBits

let defineNativeMethodProperty1
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (builtinAddr: int64)
    =
    let codeAddr = defineNativeMethodCode1 jit builtinAddr
    let methodBits = int64 (BridgeClass.createFunction codeAddr)
    defineProperty targetBits { Name = name; Value = methodBits; Flags = flags }
    methodBits

let defineNativeMethodProperty2
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (builtinAddr: int64)
    =
    let codeAddr = defineNativeMethodCode2 jit builtinAddr
    let methodBits = int64 (BridgeClass.createFunction codeAddr)
    defineProperty targetBits { Name = name; Value = methodBits; Flags = flags }
    methodBits

let defineNativeMethodProperty3
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (builtinAddr: int64)
    =
    let codeAddr = defineNativeMethodCode3 jit builtinAddr
    let methodBits = int64 (BridgeClass.createFunction codeAddr)
    defineProperty targetBits { Name = name; Value = methodBits; Flags = flags }
    methodBits

let defineNativeBuiltinMethodProperty0
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (builtinName: string)
    =
    defineNativeMethodProperty0 jit targetBits name flags (builtinAddress builtinName)

let defineNativeBuiltinMethodProperty1
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (builtinName: string)
    =
    defineNativeMethodProperty1 jit targetBits name flags (builtinAddress builtinName)

let defineNativeBuiltinMethodProperty2
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (builtinName: string)
    =
    defineNativeMethodProperty2 jit targetBits name flags (builtinAddress builtinName)

let defineNativeBuiltinMethodProperty3
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (builtinName: string)
    =
    defineNativeMethodProperty3 jit targetBits name flags (builtinAddress builtinName)

let defineNativeBuiltinFoldMethodProperty1
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (builtinName: string)
    =
    let builtinAddr = builtinAddress builtinName
    let codeAddr = Compile.compileJsMethodBuiltinFoldAdapter1 jit builtinAddr
    let methodBits = int64 (BridgeClass.createFunction codeAddr)
    defineProperty targetBits { Name = name; Value = methodBits; Flags = flags }
    methodBits

let defineJsMethodPropertyCode
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (codeAddr: int64)
    =
    let methodBits = int64 (BridgeClass.createFunction codeAddr)
    defineProperty targetBits { Name = name; Value = methodBits; Flags = flags }
    methodBits

let defineQuotedMethodProperty0
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (quotation: Expr<Val -> int64>)
    =
    let builtin = Js.Runtime.Builtins.defineBuiltin name quotation.Raw
    let builtinAddr = Compile.compileBuiltinNative jit builtin 1
    defineNativeMethodProperty0 jit targetBits name flags builtinAddr

let defineQuotedMethodProperty1
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (quotation: Expr<Val -> Val -> int64>)
    =
    let builtin = Js.Runtime.Builtins.defineBuiltin name quotation.Raw
    let builtinAddr = Compile.compileBuiltinNative jit builtin 2
    defineNativeMethodProperty1 jit targetBits name flags builtinAddr

let defineQuotedMethodProperty2
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (name: string)
    (flags: PropertyFlags)
    (quotation: Expr<Val -> Val -> Val -> int64>)
    =
    let builtin = Js.Runtime.Builtins.defineBuiltin name quotation.Raw
    let builtinAddr = Compile.compileBuiltinNative jit builtin 3
    defineNativeMethodProperty2 jit targetBits name flags builtinAddr

let clearPerWorldCaches () =
    propertyNameValueCache.Clear()
    publishGlobalThunk <- None
    definePropertyThunk <- None
    setPropertyFlagsThunk <- None
    setAccessorSetterThunk <- None
    createObjectThunk <- None
    setPrototypeThunk <- None
    setConstructImplementationThunk <- None

let clearCachesForTesting () =
    clearPerWorldCaches()
    activeObjectDefJit <- None

let defineEventPreventDefaultMethodValue (jit: Js.Asm.Jit.JitCompiler) =
    defineBuiltinMethodValue0 jit "event_prevent_default"

let private propertyFlagsFromAttrs (attrs: Js.Runtime.JsEntityDef.PropertyAttrs) =
    PropertyFlags.create attrs.Writable attrs.Enumerable attrs.Configurable

let private realizeValueDef (jit: Js.Asm.Jit.JitCompiler) = function
    | Js.Runtime.JsEntityDef.ValueDef.Constant bits -> bits
    | Js.Runtime.JsEntityDef.ValueDef.NativeBuiltin(builtinName, arityHint) ->
        match arityHint with
        | Some 0 -> defineBuiltinFunctionValue0 jit builtinName
        | Some 1 -> defineBuiltinFunctionValue1 jit builtinName
        | Some 2 -> defineBuiltinFunctionValue2 jit builtinName
        | Some 3 -> defineBuiltinFunctionValue3 jit builtinName
        | Some n -> invalidArg "arityHint" (sprintf "Unsupported builtin arity hint: %d" n)
        | None -> defineBuiltinFunctionValue0 jit builtinName
    | Js.Runtime.JsEntityDef.ValueDef.NativeBuiltinArgc1 builtinName ->
        defineBuiltinFunctionValueArgc1 jit builtinName

let private memberKeyToKeyedSpec (key: Js.Runtime.JsEntityDef.MemberKey) (valueBits: int64) (flags: PropertyFlags) =
    let keySpec =
        match key with
        | Js.Runtime.JsEntityDef.StringKey name -> NamedKey name
        | Js.Runtime.JsEntityDef.SymbolValueKey bits -> SymbolKey bits
    {
        Key = keySpec
        Value = valueBits
        Flags = flags
    }

let private memberKeyToInternalName = function
    | Js.Runtime.JsEntityDef.StringKey name -> name
    | Js.Runtime.JsEntityDef.SymbolValueKey bits -> symbolKeyToInternalName bits

let private defineAccessorByKey (targetBits: int64) (key: Js.Runtime.JsEntityDef.MemberKey) (getterBits: int64 option) (setterBits: int64 option) (attrs: Js.Runtime.JsEntityDef.PropertyAttrs) =
    let name = memberKeyToInternalName key
    let visibleValue = getterBits |> Option.defaultValue (int64 jsUndefined)
    defineProperty
        targetBits
        { Name = name
          Value = visibleValue
          Flags = PropertyFlags.create false attrs.Enumerable attrs.Configurable }
    setterBits
    |> Option.iter (setAccessorSetterViaJit targetBits name)
    let mutable rawFlags = 0
    if attrs.Enumerable then rawFlags <- rawFlags ||| 2
    if attrs.Configurable then rawFlags <- rawFlags ||| 4
    if getterBits.IsSome then rawFlags <- rawFlags ||| 8
    if setterBits.IsSome then rawFlags <- rawFlags ||| 16
    setPropertyRawFlagsViaJit targetBits name rawFlags

let defineAccessorProperty
    (targetBits: int64)
    (name: string)
    (getterBits: int64 option)
    (setterBits: int64 option)
    (attrs: Js.Runtime.JsEntityDef.PropertyAttrs)
    =
    syncHeapFromContext ()
    defineAccessorByKey targetBits (Js.Runtime.JsEntityDef.StringKey name) getterBits setterBits attrs
    syncAllocPtrToContext ()

let private realizeMemberDef (jit: Js.Asm.Jit.JitCompiler) (targetBits: int64) (memberDef: Js.Runtime.JsEntityDef.MemberDef) =
    let valueBits = realizeValueDef jit memberDef.Value
    defineKeyedProperty targetBits (memberKeyToKeyedSpec memberDef.Key valueBits (propertyFlagsFromAttrs memberDef.Attrs))
    valueBits

let private realizeAccessorDef (jit: Js.Asm.Jit.JitCompiler) (targetBits: int64) (accessorDef: Js.Runtime.JsEntityDef.AccessorDef) =
    let getterBits = accessorDef.Getter |> Option.map (realizeValueDef jit)
    let setterBits = accessorDef.Setter |> Option.map (realizeValueDef jit)
    defineAccessorByKey targetBits accessorDef.Key getterBits setterBits accessorDef.Attrs

let private realizeEntityMember (jit: Js.Asm.Jit.JitCompiler) (targetBits: int64) = function
    | Js.Runtime.JsEntityDef.ValueMember memberDef ->
        ignore (realizeMemberDef jit targetBits memberDef)
    | Js.Runtime.JsEntityDef.AccessorMember accessorDef ->
        realizeAccessorDef jit targetBits accessorDef

let private realizePrototypeDef (jit: Js.Asm.Jit.JitCompiler) (protoDef: Js.Runtime.JsEntityDef.PrototypeDef) =
    let protoBits =
        definePrototypeRaw {
            DebugName = protoDef.DebugName
            Prototype = Some (protoDef.PrototypeOf())
            SlotCapacity = protoDef.SlotCapacity
            Properties = []
        }
    for memberDef in protoDef.Members do
        realizeEntityMember jit protoBits memberDef
    protoBits

let private realizeClassDef (jit: Js.Asm.Jit.JitCompiler) (classDef: Js.Runtime.JsEntityDef.ClassDef) =
    let instanceProtoBits = realizePrototypeDef jit classDef.InstancePrototype
    let ctorBits = realizeValueDef jit classDef.Constructor
    setConstructImplementation ctorBits (int64 jsUndefined)
    setPrototypeBits ctorBits (classDef.ConstructorPrototype())
    defineProperty ctorBits { Name = "prototype"; Value = instanceProtoBits; Flags = PropertyFlags.frozen }
    defineProperty instanceProtoBits { Name = "constructor"; Value = ctorBits; Flags = PropertyFlags.method_ }
    for memberDef in classDef.StaticMembers do
        realizeEntityMember jit ctorBits memberDef
    ctorBits, instanceProtoBits

let private installJsonRuntimeGlobals (jit: Js.Asm.Jit.JitCompiler) =
    let quotation = Js.QuoteLang.JsonRuntimeRegistration.installGlobalsQuotation
    let hl = Js.QuoteLang.Compile.compileGcQuotation quotation.Raw
    let backend = Js.Asm.Backend.X64Backend() :> Js.Asm.BackendInterface.IBackend
    let addr = Compile.compileIRToMachineCode backend jit hl
    let func = Marshal.GetDelegateForFunctionPointer<Compile.CompiledFuncWithHeap>(nativeint addr)
    Compile.runWithHeapNamed "quotelang-json-install" func |> ignore

let installArrayRuntimeGlobals (jit: Js.Asm.Jit.JitCompiler) =
    let quotation = Js.QuoteLang.ArrayRuntime.prototypeMethodsQuotation
    let hl = Js.QuoteLang.Compile.compileGcQuotation quotation.Raw
    let backend = Js.Asm.Backend.X64Backend() :> Js.Asm.BackendInterface.IBackend
    let addr = Compile.compileIRToMachineCode backend jit hl
    let func = Marshal.GetDelegateForFunctionPointer<Compile.CompiledFuncWithHeap>(nativeint addr)
    Compile.runWithHeapNamed "quotelang-array-install" func |> ignore

let private registerRuntimeHostCollationPrimitive (jit: Js.Asm.Jit.JitCompiler) =
    let compareInfo = lazy (Globalization.CultureInfo.GetCultureInfo("en-US").CompareInfo)
    Compile.registerManagedHostBuiltin jit "runtime_host_collate"
        [Compile.HostArg.Ref; Compile.HostArg.Ref] Compile.HostResult.Raw
        (Compile.DomBinaryDelegate(fun left right ->
            // Borrow the immutable UTF-16 payloads. The comparison does not enter the VM.
            let l = nativeint left
            let r = nativeint right
            let ll = int (uint32 (Marshal.ReadInt32 l) >>> 8)
            let rl = int (uint32 (Marshal.ReadInt32 r) >>> 8)
            let lspan = ReadOnlySpan<char>(NativeInterop.NativePtr.toVoidPtr (NativeInterop.NativePtr.ofNativeInt<char> (l + 4n)), ll)
            let rspan = ReadOnlySpan<char>(NativeInterop.NativePtr.toVoidPtr (NativeInterop.NativePtr.ofNativeInt<char> (r + 4n)), rl)
            int64 (Math.Sign(compareInfo.Value.Compare(lspan, rspan, Globalization.CompareOptions.None)))))

// Reuse the CLR's ICU discovery for whole-string casing. TextInfo only exposes
// simple mappings, not expansions or context-sensitive rules such as final sigma.
[<DllImport("System.Globalization.Native", EntryPoint = "GlobalizationNative_GetICUVersion")>]
extern int private getIcuVersion()

[<DllImport("System.Globalization.Native", EntryPoint = "GlobalizationNative_LoadICU")>]
extern int private loadIcu()

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private LocaleCaseMap = delegate of nativeint * int * nativeint * int * nativeint * byref<int> -> int

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private LocaleFromTag = delegate of nativeint * nativeint * int * byref<int> * byref<int> -> int

let private icuCasing = lazy (
    if getIcuVersion() = 0 && loadIcu() = 0 then
        invalidOp "Locale-sensitive string casing requires ICU"
    let version = getIcuVersion() >>> 24
    // macOS: the system ICU (libicucore) exports unversioned symbols.
    let library =
        if OperatingSystem.IsMacOS() then NativeLibrary.Load "/usr/lib/libicucore.A.dylib"
        else NativeLibrary.Load($"libicuuc.so.{version}")
    let entry name =
        if OperatingSystem.IsMacOS() then NativeLibrary.GetExport(library, name)
        else NativeLibrary.GetExport(library, $"{name}_{version}")
    let upper = Marshal.GetDelegateForFunctionPointer<LocaleCaseMap>(entry "u_strToUpper")
    let lower = Marshal.GetDelegateForFunctionPointer<LocaleCaseMap>(entry "u_strToLower")
    let fromTag = Marshal.GetDelegateForFunctionPointer<LocaleFromTag>(entry "uloc_forLanguageTag")
    upper, lower, fromTag)

let private rootLocale = [| 0uy |]

// Unicode language IDs exclude BCP 47's extlangs and grandfathered aliases.
// ICU checks complete consumption and duplicate subtags after this grammar check.
let private localeTagPattern = lazy (
    Text.RegularExpressions.Regex(
        @"\A(?:[A-Za-z]{2,3}|[A-Za-z]{5,8})(?:-[A-Za-z]{4})?(?:-(?:[A-Za-z]{2}|[0-9]{3}))?(?:-(?:[A-Za-z0-9]{5,8}|[0-9][A-Za-z0-9]{3}))*(?:-[0-9A-WY-Za-wy-z](?:-[A-Za-z0-9]{2,8})+)*(?:-[Xx](?:-[A-Za-z0-9]{1,8})+)?\z",
        Text.RegularExpressions.RegexOptions.NonBacktracking))

let private localeTagBytes (ptr: nativeint) =
    let length = int (uint32 (Marshal.ReadInt32 ptr) >>> 8)
    let tag = Array.zeroCreate<byte> (length + 1)
    for i = 0 to length - 1 do
        let code = uint16 (Marshal.ReadInt16(ptr, 4 + 2 * i))
        tag.[i] <- if code <= 127us then byte code else 255uy
    tag

let private registerRuntimeHostLocalePrimitives (jit: Js.Asm.Jit.JitCompiler) =
    let bufferOverflow = 15
    let lengthOf ptr = int (uint32 (Marshal.ReadInt32 ptr) >>> 8)
    let tagValid (locale: int64) =
        let ptr = nativeint locale
        let payload = NativeInterop.NativePtr.ofNativeInt<char> (ptr + 4n) |> NativeInterop.NativePtr.toVoidPtr
        if not (localeTagPattern.Value.IsMatch(ReadOnlySpan<char>(payload, lengthOf ptr))) then 0L
        else
            let _, _, fromTag = icuCasing.Value
            let tag = localeTagBytes ptr
            use bytes = fixed tag
            let mutable parsed = 0
            let mutable status = 0
            fromTag.Invoke(NativeInterop.NativePtr.toNativeInt bytes, 0n, 0, &parsed, &status) |> ignore
            if parsed = tag.Length - 1 && (status <= 0 || status = bufferOverflow) then 1L else 0L
    let caseMap upper source locale destination =
        let up, down, _ = icuCasing.Value
        let convert = if upper then up else down
        let src = nativeint source
        let dst = nativeint destination
        let tag = if locale = 0L then rootLocale else localeTagBytes (nativeint locale)
        use bytes = fixed tag
        let mutable status = 0
        let data, capacity = if dst = 0n then 0n, 0 else dst + 4n, lengthOf dst
        let length =
            convert.Invoke(data, capacity, src + 4n, lengthOf src, NativeInterop.NativePtr.toNativeInt bytes, &status)
        if status <= 0 || (dst = 0n && status = bufferOverflow) then int64 length else -1L
    Compile.registerManagedHostBuiltin jit "runtime_host_locale_tag_valid"
        [Compile.HostArg.Ref] Compile.HostResult.Raw (Compile.DomUnaryDelegate tagValid)
    let registerMap name upper =
        Compile.registerManagedHostBuiltin jit name
            [Compile.HostArg.Ref; Compile.HostArg.Ref; Compile.HostArg.Ref] Compile.HostResult.Raw
            (Compile.DomTernaryDelegate(fun source locale destination -> caseMap upper source locale destination))
    registerMap "runtime_host_locale_upper" true
    registerMap "runtime_host_locale_lower" false

let installStringRuntimeGlobals (jit: Js.Asm.Jit.JitCompiler) =
    registerRuntimeHostCollationPrimitive jit
    registerRuntimeHostLocalePrimitives jit
    Compile.registerSharedBufferPrimitives jit
    let quotation = Js.QuoteLang.StringRuntime.prototypeMethodsQuotation
    let hl = Js.QuoteLang.Compile.compileGcQuotation quotation.Raw
    let backend = Js.Asm.Backend.X64Backend() :> Js.Asm.BackendInterface.IBackend
    let addr = Compile.compileIRToMachineCode backend jit hl
    let func = Marshal.GetDelegateForFunctionPointer<Compile.CompiledFuncWithHeap>(nativeint addr)
    Compile.runWithHeapNamed "quotelang-string-install" func |> ignore

let installCollectionRuntimeGlobals (jit: Js.Asm.Jit.JitCompiler) =
    let quotation = Js.QuoteLang.CollectionRuntime.collectionGlobalsQuotation
    let hl = Js.QuoteLang.Compile.compileGcQuotation quotation.Raw
    let backend = Js.Asm.Backend.X64Backend() :> Js.Asm.BackendInterface.IBackend
    let addr = Compile.compileIRToMachineCode backend jit hl
    let func = Marshal.GetDelegateForFunctionPointer<Compile.CompiledFuncWithHeap>(nativeint addr)
    Compile.runWithHeapNamed "quotelang-collection-install" func |> ignore

let installCorePrototypeRuntimeGlobals (jit: Js.Asm.Jit.JitCompiler) =
    let quotation = Js.QuoteLang.CorePrototypeRuntime.corePrototypeMethodsQuotation
    let hl = Js.QuoteLang.Compile.compileGcQuotation quotation.Raw
    let backend = Js.Asm.Backend.X64Backend() :> Js.Asm.BackendInterface.IBackend
    let addr = Compile.compileIRToMachineCode backend jit hl
    let func = Marshal.GetDelegateForFunctionPointer<Compile.CompiledFuncWithHeap>(nativeint addr)
    Compile.runWithHeapNamed "quotelang-core-prototype-install" func |> ignore

let installFunctionRuntimeGlobals (jit: Js.Asm.Jit.JitCompiler) =
    let quotation = Js.QuoteLang.FunctionRuntime.functionGlobalsQuotation
    let hl = Js.QuoteLang.Compile.compileGcQuotation quotation.Raw
    let backend = Js.Asm.Backend.X64Backend() :> Js.Asm.BackendInterface.IBackend
    let addr = Compile.compileIRToMachineCode backend jit hl
    let func = Marshal.GetDelegateForFunctionPointer<Compile.CompiledFuncWithHeap>(nativeint addr)
    Compile.runWithHeapNamed "quotelang-function-install" func |> ignore

/// Natives feature-detecting polyfills look for (SpecGapsRuntime). After the other
/// runtime modules: it adds to their constructors and prototypes.
let installSpecGapsRuntime (jit: Js.Asm.Jit.JitCompiler) =
    let quotation = Js.QuoteLang.SpecGapsRuntime.specGapsQuotation
    let hl = Js.QuoteLang.Compile.compileGcQuotation quotation.Raw
    let backend = Js.Asm.Backend.X64Backend() :> Js.Asm.BackendInterface.IBackend
    let addr = Compile.compileIRToMachineCode backend jit hl
    let func = Marshal.GetDelegateForFunctionPointer<Compile.CompiledFuncWithHeap>(nativeint addr)
    Compile.runWithHeapNamed "quotelang-spec-gaps-install" func |> ignore

/// %TypedArray% and ArrayBuffer detaching (TypedArrayIntrinsicRuntime). After SpecGaps:
/// it copies Array.prototype methods (and Array.from) as they are by then.
let installTypedArrayIntrinsicRuntime (jit: Js.Asm.Jit.JitCompiler) =
    let quotation = Js.QuoteLang.TypedArrayIntrinsicRuntime.typedArrayIntrinsicQuotation
    let hl = Js.QuoteLang.Compile.compileGcQuotation quotation.Raw
    let backend = Js.Asm.Backend.X64Backend() :> Js.Asm.BackendInterface.IBackend
    let addr = Compile.compileIRToMachineCode backend jit hl
    let func = Marshal.GetDelegateForFunctionPointer<Compile.CompiledFuncWithHeap>(nativeint addr)
    Compile.runWithHeapNamed "quotelang-typed-array-intrinsic-install" func |> ignore

/// Spec `name` / `length` for the built-in functions (Node-derived table). Runs last:
/// every runtime module has installed its functions by then.
let installFunctionMetaTable (jit: Js.Asm.Jit.JitCompiler) =
    let thunk = compileObjectDefThunk jit "quotelang-function-meta-install" Js.QuoteLang.FunctionMetaRuntime.functionMetaQuotation
    for chunk in Js.QuoteLang.FunctionMetaRuntime.table do
        syncHeapFromContext ()
        let chunkBits = int64 (Heap.allocStringValue chunk).Bits
        syncAllocPtrToContext ()
        runObjectDefThunk "quotelang-function-meta-install" thunk [| chunkBits |] |> ignore

let installForOfRuntimeGlobals (jit: Js.Asm.Jit.JitCompiler) =
    let quotation = Js.QuoteLang.ForOfRuntime.forOfGlobalsQuotation
    let hl = Js.QuoteLang.Compile.compileGcQuotation quotation.Raw
    let backend = Js.Asm.Backend.X64Backend() :> Js.Asm.BackendInterface.IBackend
    let addr = Compile.compileIRToMachineCode backend jit hl
    let func = Marshal.GetDelegateForFunctionPointer<Compile.CompiledFuncWithHeap>(nativeint addr)
    Compile.runWithHeapNamed "quotelang-for-of-install" func |> ignore

let installCoroutineRuntime (jit: Js.Asm.Jit.JitCompiler) =
    let quotation = Js.QuoteLang.CoroutineRuntime.coroutineGlobalsQuotation
    let hl = Js.QuoteLang.Compile.compileGcQuotation quotation.Raw
    let backend = Js.Asm.Backend.X64Backend() :> Js.Asm.BackendInterface.IBackend
    let addr = Compile.compileIRToMachineCode backend jit hl
    let func = Marshal.GetDelegateForFunctionPointer<Compile.CompiledFuncWithHeap>(nativeint addr)
    Compile.runWithHeapNamed "quotelang-coroutine-install" func |> ignore

let installLangIntrinsicsRuntime (jit: Js.Asm.Jit.JitCompiler) =
    let quotation = Js.QuoteLang.LangIntrinsicsRuntime.langIntrinsicsQuotation
    let hl = Js.QuoteLang.Compile.compileGcQuotation quotation.Raw
    let backend = Js.Asm.Backend.X64Backend() :> Js.Asm.BackendInterface.IBackend
    let addr = Compile.compileIRToMachineCode backend jit hl
    let func = Marshal.GetDelegateForFunctionPointer<Compile.CompiledFuncWithHeap>(nativeint addr)
    Compile.runWithHeapNamed "quotelang-lang-intrinsics-install" func |> ignore

let installRegExpRuntimeGlobals (jit: Js.Asm.Jit.JitCompiler) =
    let quotation = Js.QuoteLang.RegExpRuntime.regexpPrototypeQuotation
    let hl = Js.QuoteLang.Compile.compileGcQuotation quotation.Raw
    let backend = Js.Asm.Backend.X64Backend() :> Js.Asm.BackendInterface.IBackend
    let addr = Compile.compileIRToMachineCode backend jit hl
    let func = Marshal.GetDelegateForFunctionPointer<Compile.CompiledFuncWithHeap>(nativeint addr)
    Compile.runWithHeapNamed "quotelang-regexp-install" func |> ignore

let installNumberRuntimeGlobals (jit: Js.Asm.Jit.JitCompiler) =
    let quotation = Js.QuoteLang.NumberRuntime.numberGlobalsQuotation
    let hl = Js.QuoteLang.Compile.compileGcQuotation quotation.Raw
    let backend = Js.Asm.Backend.X64Backend() :> Js.Asm.BackendInterface.IBackend
    let addr = Compile.compileIRToMachineCode backend jit hl
    let func = Marshal.GetDelegateForFunctionPointer<Compile.CompiledFuncWithHeap>(nativeint addr)
    Compile.runWithHeapNamed "quotelang-number-install" func |> ignore

let installIntlRuntimeGlobals (jit: Js.Asm.Jit.JitCompiler) =
    let quotation = Js.QuoteLang.IntlRuntime.intlGlobalsQuotation
    let hl = Js.QuoteLang.Compile.compileGcQuotation quotation.Raw
    let backend = Js.Asm.Backend.X64Backend() :> Js.Asm.BackendInterface.IBackend
    let addr = Compile.compileIRToMachineCode backend jit hl
    let func = Marshal.GetDelegateForFunctionPointer<Compile.CompiledFuncWithHeap>(nativeint addr)
    Compile.runWithHeapNamed "quotelang-intl-install" func |> ignore

let installMathRuntimeGlobals (jit: Js.Asm.Jit.JitCompiler) =
    let quotation = Js.QuoteLang.MathRuntime.mathGlobalsQuotation
    let hl = Js.QuoteLang.Compile.compileGcQuotation quotation.Raw
    let backend = Js.Asm.Backend.X64Backend() :> Js.Asm.BackendInterface.IBackend
    let addr = Compile.compileIRToMachineCode backend jit hl
    let func = Marshal.GetDelegateForFunctionPointer<Compile.CompiledFuncWithHeap>(nativeint addr)
    Compile.runWithHeapNamed "quotelang-math-install" func |> ignore

let installConsoleRuntimeGlobals (jit: Js.Asm.Jit.JitCompiler) =
    let quotation = Js.QuoteLang.ConsoleRuntime.consoleGlobalsQuotation
    let hl = Js.QuoteLang.Compile.compileGcQuotation quotation.Raw
    let backend = Js.Asm.Backend.X64Backend() :> Js.Asm.BackendInterface.IBackend
    let addr = Compile.compileIRToMachineCode backend jit hl
    let func = Marshal.GetDelegateForFunctionPointer<Compile.CompiledFuncWithHeap>(nativeint addr)
    Compile.runWithHeapNamed "quotelang-console-install" func |> ignore

let mutable private runtimeHostClockBaseTimestamp = Diagnostics.Stopwatch.GetTimestamp()

let private registerRuntimeHostClockPrimitive (jit: Js.Asm.Jit.JitCompiler) =
    runtimeHostClockBaseTimestamp <- Diagnostics.Stopwatch.GetTimestamp()
    Compile.registerManagedPrimitiveI32ResultBuiltin0 jit "runtime_host_now_ms"
        (Compile.DomNullaryDelegate(fun () ->
            (Diagnostics.Stopwatch.GetTimestamp() - runtimeHostClockBaseTimestamp) * 1000L
            / int64 Diagnostics.Stopwatch.Frequency))

let installPerformanceRuntimeGlobals (jit: Js.Asm.Jit.JitCompiler) =
    registerRuntimeHostClockPrimitive jit
    let quotation = Js.QuoteLang.PerformanceRuntime.performanceGlobalsQuotation
    let hl = Js.QuoteLang.Compile.compileGcQuotation quotation.Raw
    let backend = Js.Asm.Backend.X64Backend() :> Js.Asm.BackendInterface.IBackend
    let addr = Compile.compileIRToMachineCode backend jit hl
    let func = Marshal.GetDelegateForFunctionPointer<Compile.CompiledFuncWithHeap>(nativeint addr)
    Compile.runWithHeapNamed "quotelang-performance-install" func |> ignore

let private registerRuntimeHostDatePrimitive (jit: Js.Asm.Jit.JitCompiler) =
    Compile.registerManagedPrimitiveI64ResultBuiltin0 jit "runtime_host_date_now_ms"
        (Compile.DomNullaryDelegate(fun () ->
            DateTimeOffset.UtcNow.ToUnixTimeMilliseconds()))

let registerProcessLocalRuntimePrimitives (jit: Js.Asm.Jit.JitCompiler) =
    setActiveObjectDefJit jit
    registerRuntimeHostClockPrimitive jit
    registerRuntimeHostDatePrimitive jit
    registerRuntimeHostCollationPrimitive jit
    registerRuntimeHostLocalePrimitives jit
    Compile.registerSharedBufferPrimitives jit

let installDateRuntimeGlobals (jit: Js.Asm.Jit.JitCompiler) =
    registerRuntimeHostDatePrimitive jit
    let quotation = Js.QuoteLang.DateRuntime.dateGlobalsQuotation
    let hl = Js.QuoteLang.Compile.compileGcQuotation quotation.Raw
    let backend = Js.Asm.Backend.X64Backend() :> Js.Asm.BackendInterface.IBackend
    let addr = Compile.compileIRToMachineCode backend jit hl
    let func = Marshal.GetDelegateForFunctionPointer<Compile.CompiledFuncWithHeap>(nativeint addr)
    Compile.runWithHeapNamed "quotelang-date-install" func |> ignore

let installPromiseRuntimeGlobals (jit: Js.Asm.Jit.JitCompiler) =
    let quotation = Js.QuoteLang.BrowserPromiseRuntime.promiseGlobalsQuotation
    let hl = Js.QuoteLang.Compile.compileGcQuotation quotation.Raw
    let backend = Js.Asm.Backend.X64Backend() :> Js.Asm.BackendInterface.IBackend
    let addr = Compile.compileIRToMachineCode backend jit hl
    let func = Marshal.GetDelegateForFunctionPointer<Compile.CompiledFuncWithHeap>(nativeint addr)
    Compile.runWithHeapNamed "quotelang-promise-install" func |> ignore

let installErrorRuntimeGlobals (jit: Js.Asm.Jit.JitCompiler) =
    let quotation = Js.QuoteLang.ErrorRuntime.errorGlobalsQuotation
    let hl = Js.QuoteLang.Compile.compileGcQuotation quotation.Raw
    let backend = Js.Asm.Backend.X64Backend() :> Js.Asm.BackendInterface.IBackend
    let addr = Compile.compileIRToMachineCode backend jit hl
    let func = Marshal.GetDelegateForFunctionPointer<Compile.CompiledFuncWithHeap>(nativeint addr)
    Compile.runWithHeapNamed "quotelang-error-install" func |> ignore

let installSymbolRuntimeGlobals (jit: Js.Asm.Jit.JitCompiler) =
    let quotation = Js.QuoteLang.SymbolRuntime.symbolGlobalsQuotation
    let hl = Js.QuoteLang.Compile.compileGcQuotation quotation.Raw
    let backend = Js.Asm.Backend.X64Backend() :> Js.Asm.BackendInterface.IBackend
    let addr = Compile.compileIRToMachineCode backend jit hl
    let func = Marshal.GetDelegateForFunctionPointer<Compile.CompiledFuncWithHeap>(nativeint addr)
    Compile.runWithHeapNamed "quotelang-symbol-install" func |> ignore

let installUriRuntimeGlobals (jit: Js.Asm.Jit.JitCompiler) =
    let quotation = Js.QuoteLang.UriRuntime.uriGlobalsQuotation
    let hl = Js.QuoteLang.Compile.compileGcQuotation quotation.Raw
    let backend = Js.Asm.Backend.X64Backend() :> Js.Asm.BackendInterface.IBackend
    let addr = Compile.compileIRToMachineCode backend jit hl
    let func = Marshal.GetDelegateForFunctionPointer<Compile.CompiledFuncWithHeap>(nativeint addr)
    Compile.runWithHeapNamed "quotelang-uri-install" func |> ignore

let installMessageRuntimeGlobals (jit: Js.Asm.Jit.JitCompiler) =
    let quotation = Js.QuoteLang.BrowserMessageRuntime.messageGlobalsQuotation
    let hl = Js.QuoteLang.Compile.compileGcQuotation quotation.Raw
    let backend = Js.Asm.Backend.X64Backend() :> Js.Asm.BackendInterface.IBackend
    let addr = Compile.compileIRToMachineCode backend jit hl
    let func = Marshal.GetDelegateForFunctionPointer<Compile.CompiledFuncWithHeap>(nativeint addr)
    Compile.runWithHeapNamed "quotelang-message-install" func |> ignore

let installQuoteLangPrototypeRuntime (jit: Js.Asm.Jit.JitCompiler) =
    setActiveObjectDefJit jit
    installCorePrototypeRuntimeGlobals jit
    installErrorRuntimeGlobals jit
    installArrayRuntimeGlobals jit
    installStringRuntimeGlobals jit
    installCollectionRuntimeGlobals jit
    installFunctionRuntimeGlobals jit
    installForOfRuntimeGlobals jit
    installCoroutineRuntime jit
    installLangIntrinsicsRuntime jit
    installNumberRuntimeGlobals jit
    installIntlRuntimeGlobals jit
    installMathRuntimeGlobals jit
    installConsoleRuntimeGlobals jit
    installPerformanceRuntimeGlobals jit
    installDateRuntimeGlobals jit
    installRegExpRuntimeGlobals jit
    installSymbolRuntimeGlobals jit
    installUriRuntimeGlobals jit
    installPromiseRuntimeGlobals jit
    installMessageRuntimeGlobals jit
    installSpecGapsRuntime jit
    // Symbol.match, replace, search, split and species now exist.
    let protocols = compileObjectDefThunk jit "quotelang-regexp-protocols" Js.QuoteLang.StringRuntime.regExpMethodsQuotation
    runObjectDefThunk "quotelang-regexp-protocols" protocols [||] |> ignore
    let sabSpeciesQuotation =
        <@
            let rec speciesGetter (thisArg: Js.QuoteLang.JsHeap.Value) = thisArg
            let globalObj = Js.QuoteLang.JsHeap.globalThis()
            let symbolCtor = Js.QuoteLang.JsHeap.get globalObj (Js.QuoteLang.JsHeap.nameLiteral "Symbol")
            let sabCtor = Js.QuoteLang.JsHeap.get globalObj (Js.QuoteLang.JsHeap.nameLiteral "SharedArrayBuffer")
            if Js.QuoteLang.JsHeap.kind symbolCtor <> Js.QuoteLang.JsHeap.ValueKind.undefined
               && Js.QuoteLang.JsHeap.kind sabCtor <> Js.QuoteLang.JsHeap.ValueKind.undefined then
                let species = Js.QuoteLang.JsHeap.get symbolCtor (Js.QuoteLang.JsHeap.nameLiteral "species")
                if Js.QuoteLang.JsHeap.kind species <> Js.QuoteLang.JsHeap.ValueKind.undefined then
                    let descriptor = Js.QuoteLang.JsHeap.newObject()
                    let getter = Js.QuoteLang.JsHeap.functionValue speciesGetter (Js.QuoteLang.JsHeap.nameLiteral "get [Symbol.species]")
                    Js.QuoteLang.JsHeap.set descriptor (Js.QuoteLang.JsHeap.nameLiteral "get") getter |> ignore
                    Js.QuoteLang.JsHeap.set descriptor (Js.QuoteLang.JsHeap.nameLiteral "configurable") (Js.QuoteLang.JsHeap.bool true) |> ignore
                    Js.QuoteLang.JsHeap.defineProperty sabCtor species descriptor |> ignore
            Js.QuoteLang.JsHeap.undefined()
        @>
    let sabSpeciesThunk = compileObjectDefThunk jit "quotelang-sab-species-install" sabSpeciesQuotation
    runObjectDefThunk "quotelang-sab-species-install" sabSpeciesThunk [||] |> ignore
    installTypedArrayIntrinsicRuntime jit
    installFunctionMetaTable jit

let linkConstructorAndPrototype (ctorBits: int64) (protoBits: int64) =
    defineProperty ctorBits { Name = "prototype"; Value = protoBits; Flags = PropertyFlags.frozen }
    defineProperty protoBits { Name = "constructor"; Value = ctorBits; Flags = PropertyFlags.method_ }

let publishGlobal (name: string) (valueBits: int64) =
    let jit = requireActiveObjectDefJit ()
    let thunk = getPublishGlobalThunk jit
    let nameBits = propertyNameValue name
    runObjectDefThunk (sprintf "objectdef-publish-global:%s" name) thunk [| valueBits; nameBits |] |> ignore


let publishContext (offset: int64) (valueBits: int64) =
    writeCtx64 (int offset) valueBits

let stringValue (value: string) =
    syncHeapFromContext ()
    let bits = int64 (Heap.allocStringValue value).Bits
    syncAllocPtrToContext ()
    bits

type PrototypeDefiner internal (jit: Js.Asm.Jit.JitCompiler, targetBits: int64) =
    member _.Jit = jit

    member _.JsMethodCode(name: string, codeFactory: Js.Asm.Jit.JitCompiler -> int64, ?flags: PropertyFlags) =
        let codeAddr = codeFactory jit
        defineJsMethodPropertyCode
            targetBits
            name
            (defaultArg flags PropertyFlags.method_)
            codeAddr
        |> ignore

    member _.NativeMethod0(name: string, builtinAddr: int64, ?flags: PropertyFlags) =
        defineNativeMethodProperty0
            jit
            targetBits
            name
            (defaultArg flags PropertyFlags.method_)
            builtinAddr
        |> ignore

    member _.NativeMethod1(name: string, builtinAddr: int64, ?flags: PropertyFlags) =
        defineNativeMethodProperty1
            jit
            targetBits
            name
            (defaultArg flags PropertyFlags.method_)
            builtinAddr
        |> ignore

    member _.NativeMethod2(name: string, builtinAddr: int64, ?flags: PropertyFlags) =
        defineNativeMethodProperty2
            jit
            targetBits
            name
            (defaultArg flags PropertyFlags.method_)
            builtinAddr
        |> ignore

    member this.ArrayNativeMethod0(name: string, builtinAddr: int64, ?flags: PropertyFlags) =
        this.NativeMethod0(name, builtinAddr, ?flags = flags)

    member this.ArrayNativeMethod1(name: string, builtinAddr: int64, ?flags: PropertyFlags) =
        this.NativeMethod1(name, builtinAddr, ?flags = flags)

    member this.ArrayNativeMethod2(name: string, builtinAddr: int64, ?flags: PropertyFlags) =
        this.NativeMethod2(name, builtinAddr, ?flags = flags)

    member this.NativeBuiltinMethod(methodSpec: NativeBuiltinMethodSpec, ?flags: PropertyFlags) =
        let flags = defaultArg flags PropertyFlags.method_
        match methodSpec with
        | NativeBuiltin0(name, builtinName) -> this.NativeBuiltinMethod0(name, builtinName, flags)
        | NativeBuiltin1(name, builtinName) -> this.NativeBuiltinMethod1(name, builtinName, flags)
        | NativeBuiltin2(name, builtinName) -> this.NativeBuiltinMethod2(name, builtinName, flags)

    member _.NativeBuiltinMethod0(name: string, builtinName: string, ?flags: PropertyFlags) =
        defineNativeBuiltinMethodProperty0
            jit
            targetBits
            name
            (defaultArg flags PropertyFlags.method_)
            builtinName
        |> ignore

    member _.NativeBuiltinMethod1(name: string, builtinName: string, ?flags: PropertyFlags) =
        defineNativeBuiltinMethodProperty1
            jit
            targetBits
            name
            (defaultArg flags PropertyFlags.method_)
            builtinName
        |> ignore

    member _.NativeBuiltinMethod2(name: string, builtinName: string, ?flags: PropertyFlags) =
        defineNativeBuiltinMethodProperty2
            jit
            targetBits
            name
            (defaultArg flags PropertyFlags.method_)
            builtinName
        |> ignore

    member _.NativeBuiltinFunction1(name: string, builtinName: string, ?flags: PropertyFlags) =
        defineBuiltinFunctionProperty1
            jit
            targetBits
            name
            (defaultArg flags PropertyFlags.method_)
            builtinName
        |> ignore

    member _.NativeBuiltinFunction2(name: string, builtinName: string, ?flags: PropertyFlags) =
        defineBuiltinFunctionProperty2
            jit
            targetBits
            name
            (defaultArg flags PropertyFlags.method_)
            builtinName
        |> ignore

    member _.NativeBuiltinFunction3(name: string, builtinName: string, ?flags: PropertyFlags) =
        defineBuiltinFunctionProperty3
            jit
            targetBits
            name
            (defaultArg flags PropertyFlags.method_)
            builtinName
        |> ignore

    member _.NativeBuiltinMethod3(name: string, builtinName: string, ?flags: PropertyFlags) =
        defineNativeBuiltinMethodProperty3
            jit
            targetBits
            name
            (defaultArg flags PropertyFlags.method_)
            builtinName
        |> ignore

    member _.NativeBuiltinFoldMethod1(name: string, builtinName: string, ?flags: PropertyFlags) =
        defineNativeBuiltinFoldMethodProperty1
            jit
            targetBits
            name
            (defaultArg flags PropertyFlags.method_)
            builtinName
        |> ignore

    member this.ArrayNativeBuiltinMethod0(name: string, builtinName: string, ?flags: PropertyFlags) =
        this.NativeBuiltinMethod0(name, builtinName, ?flags = flags)

    member this.ArrayNativeBuiltinMethod1(name: string, builtinName: string, ?flags: PropertyFlags) =
        this.NativeBuiltinMethod1(name, builtinName, ?flags = flags)

    member this.ArrayNativeBuiltinMethod2(name: string, builtinName: string, ?flags: PropertyFlags) =
        this.NativeBuiltinMethod2(name, builtinName, ?flags = flags)

    member this.ArrayNativeBuiltinMethod3(name: string, builtinName: string, ?flags: PropertyFlags) =
        this.NativeBuiltinMethod3(name, builtinName, ?flags = flags)

    member this.ArrayNativeBuiltinMethod(methodSpec: NativeBuiltinMethodSpec, ?flags: PropertyFlags) =
        this.NativeBuiltinMethod(methodSpec, ?flags = flags)

    member this.NativeBuiltinMethods(methods: NativeBuiltinMethodSpec list, ?flags: PropertyFlags) =
        let flags = defaultArg flags PropertyFlags.method_
        for methodSpec in methods do
            this.NativeBuiltinMethod(methodSpec, flags)

    member this.NativeBuiltinMethods0(methods: (string * string) list, ?flags: PropertyFlags) =
        let flags = defaultArg flags PropertyFlags.method_
        for (name, builtinName) in methods do
            this.NativeBuiltinMethod0(name, builtinName, flags)

    member this.NativeBuiltinMethods1(methods: (string * string) list, ?flags: PropertyFlags) =
        let flags = defaultArg flags PropertyFlags.method_
        for (name, builtinName) in methods do
            this.NativeBuiltinMethod1(name, builtinName, flags)

    member this.ArrayNativeBuiltinMethods0(methods: (string * string) list, ?flags: PropertyFlags) =
        this.NativeBuiltinMethods0(methods, ?flags = flags)

    member this.ArrayNativeBuiltinMethods1(methods: (string * string) list, ?flags: PropertyFlags) =
        this.NativeBuiltinMethods1(methods, ?flags = flags)

    member this.ArrayNativeBuiltinMethods(methods: NativeBuiltinMethodSpec list, ?flags: PropertyFlags) =
        this.NativeBuiltinMethods(methods, ?flags = flags)

    member _.QuotedMethod0(name: string, quotation: Expr<Val -> int64>, ?flags: PropertyFlags) =
        defineQuotedMethodProperty0
            jit
            targetBits
            name
            (defaultArg flags PropertyFlags.method_)
            quotation
        |> ignore

    member _.QuotedMethod1(name: string, quotation: Expr<Val -> Val -> int64>, ?flags: PropertyFlags) =
        defineQuotedMethodProperty1
            jit
            targetBits
            name
            (defaultArg flags PropertyFlags.method_)
            quotation
        |> ignore

    member _.QuotedMethod2(name: string, quotation: Expr<Val -> Val -> Val -> int64>, ?flags: PropertyFlags) =
        defineQuotedMethodProperty2
            jit
            targetBits
            name
            (defaultArg flags PropertyFlags.method_)
            quotation
        |> ignore

    member this.ArrayQuotedMethod0(name: string, quotation: Expr<Val -> int64>, ?flags: PropertyFlags) =
        this.QuotedMethod0(name, quotation, ?flags = flags)

    member this.ArrayQuotedMethod1(name: string, quotation: Expr<Val -> Val -> int64>, ?flags: PropertyFlags) =
        this.QuotedMethod1(name, quotation, ?flags = flags)

    member this.ArrayQuotedMethod2(name: string, quotation: Expr<Val -> Val -> Val -> int64>, ?flags: PropertyFlags) =
        this.QuotedMethod2(name, quotation, ?flags = flags)

    member this.QuotedMethod(methodSpec: QuotedMethodSpec, ?flags: PropertyFlags) =
        let flags = defaultArg flags PropertyFlags.method_
        match methodSpec with
        | Quoted0(name, quotation) -> this.QuotedMethod0(name, quotation, flags)
        | Quoted1(name, quotation) -> this.QuotedMethod1(name, quotation, flags)
        | Quoted2(name, quotation) -> this.QuotedMethod2(name, quotation, flags)

    member this.ArrayQuotedMethod(methodSpec: QuotedMethodSpec, ?flags: PropertyFlags) =
        this.QuotedMethod(methodSpec, ?flags = flags)

    member this.Native(name: string, body: NativeMethodBody, ?flags: PropertyFlags) =
        let flags = defaultArg flags PropertyFlags.method_
        match body with
        | Builtin0 builtinName -> this.NativeBuiltinMethod0(name, builtinName, flags)
        | Builtin1 builtinName -> this.NativeBuiltinMethod1(name, builtinName, flags)
        | Builtin2 builtinName -> this.NativeBuiltinMethod2(name, builtinName, flags)
        | Quote0 quotation -> this.QuotedMethod0(name, quotation, flags)
        | Quote1 quotation -> this.QuotedMethod1(name, quotation, flags)
        | Quote2 quotation -> this.QuotedMethod2(name, quotation, flags)

    member this.ArrayNative(name: string, body: NativeMethodBody, ?flags: PropertyFlags) =
        this.Native(name, body, ?flags = flags)

    member this.NativeGroup(methods: (string * NativeMethodBody) list, ?flags: PropertyFlags) =
        let flags = defaultArg flags PropertyFlags.method_
        for (name, body) in methods do
            this.Native(name, body, flags)

    member this.ArrayNativeGroup(methods: (string * NativeMethodBody) list, ?flags: PropertyFlags) =
        this.NativeGroup(methods, ?flags = flags)

    member this.QuotedMethods(methods: QuotedMethodSpec list, ?flags: PropertyFlags) =
        let flags = defaultArg flags PropertyFlags.method_
        for methodSpec in methods do
            this.QuotedMethod(methodSpec, flags)

    member this.QuotedMethods0(methods: (string * Expr<Val -> int64>) list, ?flags: PropertyFlags) =
        let flags = defaultArg flags PropertyFlags.method_
        for (name, quotation) in methods do
            this.QuotedMethod0(name, quotation, flags)

    member this.QuotedMethods1(methods: (string * Expr<Val -> Val -> int64>) list, ?flags: PropertyFlags) =
        let flags = defaultArg flags PropertyFlags.method_
        for (name, quotation) in methods do
            this.QuotedMethod1(name, quotation, flags)

    member this.ArrayQuotedMethods0(methods: (string * Expr<Val -> int64>) list, ?flags: PropertyFlags) =
        this.QuotedMethods0(methods, ?flags = flags)

    member this.ArrayQuotedMethods1(methods: (string * Expr<Val -> Val -> int64>) list, ?flags: PropertyFlags) =
        this.QuotedMethods1(methods, ?flags = flags)

    member this.ArrayQuotedMethods(methods: QuotedMethodSpec list, ?flags: PropertyFlags) =
        this.QuotedMethods(methods, ?flags = flags)

    member _.Data(name: string, valueBits: int64, ?flags: PropertyFlags) =
        defineProperty targetBits {
            Name = name
            Value = valueBits
            Flags = defaultArg flags PropertyFlags.data
        }

type PrototypeDirective = PrototypeDefiner -> unit

type PrototypeTarget =
    | ObjectPrototype
    | ArrayPrototype
    | FunctionPrototype
    | StringPrototype
    | NumberPrototype
    | BooleanPrototype
    | RegExpPrototype
    | ObjectConstructor
    | ArrayConstructor

let private registeredPrototypes = Collections.Generic.Dictionary<PrototypeTarget, ResizeArray<PrototypeDirective>>()
let mutable private bootstrapObjectConstructor = 0L
let mutable private bootstrapArrayConstructor = 0L

let private resolvePrototypeTarget = function
    | ObjectPrototype -> readCtx64 (int ContextOffsets.ObjectProtoAddr)
    | ArrayPrototype -> readCtx64 (int ContextOffsets.ArrayProtoAddr)
    | FunctionPrototype -> readCtx64 (int ContextOffsets.FunctionProtoAddr)
    | StringPrototype -> readCtx64 (int ContextOffsets.StringProtoAddr)
    | NumberPrototype -> readCtx64 (int ContextOffsets.NumberProtoAddr)
    | BooleanPrototype -> readCtx64 (int ContextOffsets.BooleanProtoAddr)
    | RegExpPrototype -> readCtx64 (int ContextOffsets.RegExpProtoAddr)
    | ObjectConstructor -> bootstrapObjectConstructor
    | ArrayConstructor -> bootstrapArrayConstructor

type PrototypeDslBuilder() =
    member _.Yield(()) : PrototypeDirective list = []
    member _.Zero() : PrototypeDirective list = []
    member _.Delay(f: unit -> PrototypeDirective list) = f()
    member _.Combine(a: PrototypeDirective list, b: PrototypeDirective list) = a @ b
    member _.Run(directives: PrototypeDirective list) : PrototypeDirective =
        fun definer ->
            for directive in directives do
                directive definer

    [<CustomOperation("method_")>]
    member _.Method(directives: PrototypeDirective list, name: string, body: NativeMethodBody) =
        directives @ [ fun (definer: PrototypeDefiner) -> definer.Native(name, body) ]

    [<CustomOperation("data")>]
    member _.Data(directives: PrototypeDirective list, name: string, valueBits: int64) =
        directives @ [ fun (definer: PrototypeDefiner) -> definer.Data(name, valueBits) ]

let prototype = PrototypeDslBuilder()

let definePrototypeOn
    (jit: Js.Asm.Jit.JitCompiler)
    (targetBits: int64)
    (build: PrototypeDefiner -> unit)
    =
    let definer = PrototypeDefiner(jit, targetBits)
    build definer
    targetBits

let definePrototype
    (target: PrototypeTarget)
    (build: PrototypeDirective)
    =
    match registeredPrototypes.TryGetValue target with
    | true, directives -> directives.Add build
    | _ ->
        let directives = ResizeArray()
        directives.Add build
        registeredPrototypes.[target] <- directives

let installRegisteredPrototypes (jit: Js.Asm.Jit.JitCompiler) =
    setActiveObjectDefJit jit
    for KeyValue(target, directives) in registeredPrototypes do
        let targetBits = resolvePrototypeTarget target
        if targetBits <> 0L && targetBits <> int64 jsUndefined then
            for directive in directives do
                definePrototypeOn jit targetBits directive |> ignore

let bootstrapCoreRuntime (jit: Js.Asm.Jit.JitCompiler) =
    setActiveObjectDefJit jit
    let dbg = System.Environment.GetEnvironmentVariable("JS_BROWSER_DEBUG") = "1"
    if dbg then eprintfn "[objectdef-bootstrap] start"
    let objectProto =
        definePrototypeRaw {
            DebugName = Some "Object.prototype"
            Prototype = None
            SlotCapacity = Some 64
            Properties = []
        }
    publishContext ContextOffsets.ObjectProtoAddr objectProto
    if dbg then eprintfn "[objectdef-bootstrap] after-object-proto"

    let functionProto =
        realizePrototypeDef jit (
            Js.Runtime.JsEntityDef.prototype
                (Some "Function.prototype")
                (fun () -> objectProto)
                (Some 64)
                [])
    // Function.prototype.toString needs its receiver: `methodBuiltin0` realizes a plain
    // function adapter that pushes no arguments, so the builtin read an unset parameter
    // (and, once `to_string` learned ToPrimitive, dereferenced it: SIGSEGV on any
    // `fn.toString()`). The method adapter passes `this`; the builtin is the primitive
    // conversion, not the coercing one, which would call this method again.
    ignore (defineNativeBuiltinMethodProperty0 jit functionProto "toString" PropertyFlags.method_ "function_proto_to_string")
    publishContext ContextOffsets.FunctionProtoAddr functionProto
    if dbg then eprintfn "[objectdef-bootstrap] after-function-proto"

    let arrayProtoDef =
        Js.Runtime.JsEntityDef.prototype
            (Some "Array.prototype")
            (fun () -> objectProto)
            (Some 64)
            []
    if dbg then eprintfn "[objectdef-bootstrap] after-array-proto"

    let stringProto =
        realizePrototypeDef jit (
            Js.Runtime.JsEntityDef.prototype
                (Some "String.prototype")
                (fun () -> objectProto)
                (Some 64)
                [
                    Js.Runtime.JsEntityDef.methodBuiltin1 "normalize" "unicode_normalize"
                    Js.Runtime.JsEntityDef.methodBuiltin1 "at" "method_str_at"
                    Js.Runtime.JsEntityDef.methodBuiltin1 "charAt" "method_str_charAt"
                    Js.Runtime.JsEntityDef.methodBuiltin1 "charCodeAt" "method_str_charCodeAt"
                    Js.Runtime.JsEntityDef.methodBuiltin2 "substring" "method_str_substring"
                    Js.Runtime.JsEntityDef.methodBuiltin2 "slice" "method_str_slice"
                    Js.Runtime.JsEntityDef.methodBuiltin2 "substr" "method_str_substr"
                    Js.Runtime.JsEntityDef.methodBuiltin2 "indexOf" "method_str_indexOf"
                    Js.Runtime.JsEntityDef.methodBuiltin1 "lastIndexOf" "method_str_lastIndexOf"
                    Js.Runtime.JsEntityDef.methodBuiltin0 "toUpperCase" "method_str_toUpperCase"
                    Js.Runtime.JsEntityDef.methodBuiltin0 "toLowerCase" "method_str_toLowerCase"
                    Js.Runtime.JsEntityDef.methodBuiltin0 "trim" "method_str_trim"
                    Js.Runtime.JsEntityDef.methodBuiltin0 "trimStart" "method_str_trimStart"
                    Js.Runtime.JsEntityDef.methodBuiltin0 "trimEnd" "method_str_trimEnd"
                    Js.Runtime.JsEntityDef.methodBuiltin0 "trimLeft" "method_str_trimStart"
                    Js.Runtime.JsEntityDef.methodBuiltin0 "trimRight" "method_str_trimEnd"
                    Js.Runtime.JsEntityDef.methodBuiltin1 "startsWith" "method_str_startsWith"
                    Js.Runtime.JsEntityDef.methodBuiltin1 "endsWith" "method_str_endsWith"
                    Js.Runtime.JsEntityDef.methodBuiltin1 "includes" "method_str_includes"
                    Js.Runtime.JsEntityDef.methodBuiltin1 "repeat" "method_str_repeat"
                    Js.Runtime.JsEntityDef.methodBuiltin2 "padStart" "method_str_padStart"
                    Js.Runtime.JsEntityDef.methodBuiltin2 "padEnd" "method_str_padEnd"
                ])
    publishContext ContextOffsets.StringProtoAddr stringProto
    ignore (defineNativeBuiltinMethodProperty0 jit stringProto "toString" PropertyFlags.method_ "method_str_toString")
    ignore (defineNativeBuiltinMethodProperty0 jit stringProto "valueOf" PropertyFlags.method_ "method_str_toString")
    if dbg then eprintfn "[objectdef-bootstrap] after-string-proto"

    let numberProto =
        definePrototypeRaw {
            DebugName = Some "Number.prototype"
            Prototype = Some objectProto
            SlotCapacity = Some 32
            Properties = []
        }
    publishContext ContextOffsets.NumberProtoAddr numberProto
    if dbg then eprintfn "[objectdef-bootstrap] after-number-proto"

    let booleanProto =
        definePrototypeRaw {
            DebugName = Some "Boolean.prototype"
            Prototype = Some objectProto
            SlotCapacity = Some 32
            Properties = []
        }
    publishContext ContextOffsets.BooleanProtoAddr booleanProto
    if dbg then eprintfn "[objectdef-bootstrap] after-boolean-proto"

    let regexpProto =
        definePrototypeRaw {
            DebugName = Some "RegExp.prototype"
            Prototype = Some objectProto
            SlotCapacity = Some 32
            Properties = []
        }
    publishContext ContextOffsets.RegExpProtoAddr regexpProto
    if dbg then eprintfn "[objectdef-bootstrap] after-regexp-proto"

    let objectGetOwnPropertyDescriptorFn =
        int64 (BridgeClass.createFunction (Compile.compileJsObjectGetOwnPropertyDescriptorMethodAdapter jit))
    let arrayOfFn =
        int64 (BridgeClass.createFunction (Compile.compileJsArrayOfAdapter jit))
    let placeholder name =
        Js.Runtime.JsEntityDef.valueMember
            (Js.Runtime.JsEntityDef.StringKey name)
            (int64 jsUndefined)
            Js.Runtime.JsEntityDef.PropertyAttrs.method_
    let objectClass =
        Js.Runtime.JsEntityDef.classDef
            "Object"
            (Js.Runtime.JsEntityDef.ValueDef.NativeBuiltin("js_object_constructor", Some 1))
            (fun () -> functionProto)
            (Js.Runtime.JsEntityDef.prototype (Some "Object.prototype") (fun () -> int64 jsNull) (Some 64) [])
            [
                // Node's order of Object's own properties. The statics installed later (the
                // prototype directives below, the QuoteLang installers) take the place their
                // placeholder holds here: a defined property keeps its position.
                placeholder "assign"
                Js.Runtime.JsEntityDef.valueMember
                    (Js.Runtime.JsEntityDef.StringKey "getOwnPropertyDescriptor")
                    objectGetOwnPropertyDescriptorFn
                    Js.Runtime.JsEntityDef.PropertyAttrs.method_
                placeholder "getOwnPropertyDescriptors"
                Js.Runtime.JsEntityDef.methodBuiltin1 "getOwnPropertyNames" "obj_keys"
                Js.Runtime.JsEntityDef.methodBuiltin1 "getOwnPropertySymbols" "js_object_get_own_property_symbols"
                placeholder "hasOwn"
                placeholder "is"
                placeholder "preventExtensions"
                placeholder "seal"
                Js.Runtime.JsEntityDef.methodBuiltin2 "create" "js_object_create_static_native"
                placeholder "defineProperties"
                placeholder "defineProperty"
                placeholder "freeze"
                Js.Runtime.JsEntityDef.methodBuiltin1 "getPrototypeOf" "js_object_get_prototype_static"
                Js.Runtime.JsEntityDef.methodBuiltin2 "setPrototypeOf" "js_object_set_prototype_static"
                placeholder "isExtensible"
                placeholder "isFrozen"
                placeholder "isSealed"
                Js.Runtime.JsEntityDef.methodBuiltin1 "keys" "obj_keys_enum"
                Js.Runtime.JsEntityDef.methodBuiltin1 "entries" "obj_entries"
                placeholder "fromEntries"
                Js.Runtime.JsEntityDef.methodBuiltin1 "values" "obj_values"
                placeholder "groupBy"
            ]
    let objectCtor, _ = realizeClassDef jit objectClass
    // Keep the live Object constructor bound to the bootstrap Object.prototype
    // instance published in context. Plain object allocation already uses
    // ContextOffsets.ObjectProtoAddr as its default prototype, so letting
    // realizeClassDef keep its freshly allocated duplicate instance prototype
    // splits `Object.prototype` from `{}`'s actual prototype chain.
    linkConstructorAndPrototype objectCtor objectProto
    bootstrapObjectConstructor <- objectCtor
    if dbg then eprintfn "[objectdef-bootstrap] after-object-ctor"
    if dbg then eprintfn "[objectdef-bootstrap] after-object-link"
    publishGlobal "Object" objectCtor
    if dbg then eprintfn "[objectdef-bootstrap] after-object-globals"
    if dbg then eprintfn "[objectdef-bootstrap] after-object-proto-methods"
    // Keep prototype mutation semantics in shared runtime code instead of
    // relying on source-compiled proto helpers. Both optimized and
    // baseline-v2 paths need the same behavior here, including host-wrapper
    // shadow prototypes.

    let arrayClass =
        Js.Runtime.JsEntityDef.classDef
            "Array"
            (Js.Runtime.JsEntityDef.ValueDef.NativeBuiltinArgc1 "js_array_constructor_bootstrap")
            (fun () -> functionProto)
            arrayProtoDef
            [
                Js.Runtime.JsEntityDef.methodBuiltin1 "isArray" "js_array_is_array_static"
                Js.Runtime.JsEntityDef.methodBuiltin3 "from" "js_array_from_static"
                Js.Runtime.JsEntityDef.valueMember
                    (Js.Runtime.JsEntityDef.StringKey "of")
                    arrayOfFn
                    Js.Runtime.JsEntityDef.PropertyAttrs.method_
            ]
    let arrayCtor, arrayProto = realizeClassDef jit arrayClass
    bootstrapArrayConstructor <- arrayCtor
    publishContext ContextOffsets.ArrayProtoAddr arrayProto
    publishGlobal "Array" arrayCtor
    if dbg then eprintfn "[objectdef-bootstrap] after-array-ctor"

    // Accessor calls pass the receiver as `this`, not as a JS argument.
    let viewGetter name builtin =
        let getter = defineBuiltinMethodValue0 jit builtin
        Js.Runtime.JsEntityDef.accessor
            (Js.Runtime.JsEntityDef.StringKey name) (Some (Js.Runtime.JsEntityDef.Constant getter)) None
            (Js.Runtime.JsEntityDef.PropertyAttrs.create false false true)
    let typedArrayGetters = [
        viewGetter "length" "js_typed_array_length"
        viewGetter "byteLength" "js_typed_array_byte_length"
        viewGetter "byteOffset" "js_typed_array_byte_offset"
        viewGetter "buffer" "js_typed_array_buffer"
    ]
    let mutable typedArraySetMethod = 0L
    let mutable typedArraySubarrayMethod = 0L
    let mutable typedArraySliceMethod = 0L
    let defineTypedArrayCtor name builtinName =
        let typedArrayClass =
            Js.Runtime.JsEntityDef.classDef
                name
                (Js.Runtime.JsEntityDef.ValueDef.NativeBuiltin(builtinName, Some 3))
                (fun () -> functionProto)
                (Js.Runtime.JsEntityDef.prototype (Some (name + ".prototype")) (fun () -> arrayProto) (Some 32) typedArrayGetters)
                []
        let ctor, proto = realizeClassDef jit typedArrayClass
        if typedArraySetMethod = 0L then
            typedArraySetMethod <- defineNativeBuiltinMethodProperty2 jit proto "set" PropertyFlags.method_ "js_typed_array_set"
            publishContext ContextOffsets.TypedArraySetFn typedArraySetMethod
        else
            let liveSetMethod = readCtx64 (int ContextOffsets.TypedArraySetFn)
            defineProperty proto { Name = "set"; Value = liveSetMethod; Flags = PropertyFlags.method_ }
        if typedArraySubarrayMethod = 0L then
            typedArraySubarrayMethod <- defineNativeBuiltinMethodProperty2 jit proto "subarray" PropertyFlags.method_ "js_typed_array_subarray"
            publishContext ContextOffsets.TypedArraySubarrayFn typedArraySubarrayMethod
        else
            defineProperty proto { Name = "subarray"; Value = typedArraySubarrayMethod; Flags = PropertyFlags.method_ }
        if typedArraySliceMethod = 0L then
            typedArraySliceMethod <- defineNativeBuiltinMethodProperty2 jit proto "slice" PropertyFlags.method_ "js_typed_array_slice"
            publishContext ContextOffsets.TypedArraySliceFn typedArraySliceMethod
        else
            defineProperty proto { Name = "slice"; Value = typedArraySliceMethod; Flags = PropertyFlags.method_ }
        publishGlobal name ctor

    let arrayBufferClass =
        Js.Runtime.JsEntityDef.classDef
            "ArrayBuffer"
            (Js.Runtime.JsEntityDef.ValueDef.NativeBuiltin("js_array_buffer_constructor_call", Some 2))
            (fun () -> functionProto)
            (Js.Runtime.JsEntityDef.prototype
                (Some "ArrayBuffer.prototype")
                (fun () -> objectProto)
                (Some 16)
                [viewGetter "byteLength" "js_array_buffer_byte_length"])
            [
                Js.Runtime.JsEntityDef.methodBuiltin1 "isView" "js_array_buffer_is_view"
            ]
    let arrayBufferCtor, arrayBufferProto = realizeClassDef jit arrayBufferClass
    setConstructImplementation arrayBufferCtor (defineBuiltinMethodValue2 jit "js_array_buffer_constructor")
    ignore (defineNativeBuiltinMethodProperty2 jit arrayBufferProto "slice" PropertyFlags.method_ "js_array_buffer_slice")
    publishGlobal "ArrayBuffer" arrayBufferCtor

    let symbolToStringTagBits = (3L <<< 3) ||| Tag.Symbol
    let toStringTagFlags = PropertyFlags.create false false true
    let sabCtor =
        let ctorBits = defineBuiltinFunctionValue2 jit "js_shared_array_buffer_constructor_call"
        let constructBits = defineBuiltinMethodValue2 jit "js_shared_array_buffer_constructor"
        setConstructImplementation ctorBits constructBits
        let protoBits =
            defineObjectRaw {
                DebugName = Some "SharedArrayBuffer.prototype"
                Prototype = Some objectProto
                SlotCapacity = Some 16
                Properties = []
            }
        defineKeyedProperty protoBits { Key = SymbolKey symbolToStringTagBits; Value = stringValue "SharedArrayBuffer"; Flags = toStringTagFlags }
        realizeAccessorDef jit protoBits {
            Key = Js.Runtime.JsEntityDef.StringKey "byteLength"
            Getter = Some (Js.Runtime.JsEntityDef.Constant (defineBuiltinMethodValue0 jit "js_shared_array_buffer_byte_length"))
            Setter = None
            Attrs = Js.Runtime.JsEntityDef.PropertyAttrs.create false false true
        }
        realizeAccessorDef jit protoBits {
            Key = Js.Runtime.JsEntityDef.StringKey "maxByteLength"
            Getter = Some (Js.Runtime.JsEntityDef.Constant (defineBuiltinMethodValue0 jit "js_shared_array_buffer_max_byte_length"))
            Setter = None
            Attrs = Js.Runtime.JsEntityDef.PropertyAttrs.create false false true
        }
        realizeAccessorDef jit protoBits {
            Key = Js.Runtime.JsEntityDef.StringKey "growable"
            Getter = Some (Js.Runtime.JsEntityDef.Constant (defineBuiltinMethodValue0 jit "js_shared_array_buffer_growable"))
            Setter = None
            Attrs = Js.Runtime.JsEntityDef.PropertyAttrs.create false false true
        }
        ignore (defineNativeBuiltinMethodProperty1 jit protoBits "grow" PropertyFlags.method_ "js_shared_array_buffer_grow")
        ignore (defineNativeBuiltinMethodProperty2 jit protoBits "slice" PropertyFlags.method_ "js_shared_array_buffer_slice")
        linkConstructorAndPrototype ctorBits protoBits
        ctorBits
    setPrototypeBits sabCtor functionProto
    publishGlobal "SharedArrayBuffer" sabCtor

    let atomicsObj =
        defineObjectRaw {
            DebugName = Some "Atomics"
            Prototype = Some objectProto
            SlotCapacity = Some 24
            Properties = []
        }
    defineKeyedProperty atomicsObj { Key = SymbolKey symbolToStringTagBits; Value = stringValue "Atomics"; Flags = toStringTagFlags }
    ignore (defineBuiltinFunctionProperty2 jit atomicsObj "load" PropertyFlags.method_ "js_atomics_load")
    ignore (defineBuiltinFunctionProperty3 jit atomicsObj "store" PropertyFlags.method_ "js_atomics_store")
    ignore (defineBuiltinFunctionProperty3 jit atomicsObj "add" PropertyFlags.method_ "js_atomics_add")
    ignore (defineBuiltinFunctionProperty3 jit atomicsObj "sub" PropertyFlags.method_ "js_atomics_sub")
    ignore (defineBuiltinFunctionProperty3 jit atomicsObj "and" PropertyFlags.method_ "js_atomics_and")
    ignore (defineBuiltinFunctionProperty3 jit atomicsObj "or" PropertyFlags.method_ "js_atomics_or")
    ignore (defineBuiltinFunctionProperty3 jit atomicsObj "xor" PropertyFlags.method_ "js_atomics_xor")
    ignore (defineBuiltinFunctionProperty3 jit atomicsObj "exchange" PropertyFlags.method_ "js_atomics_exchange")
    ignore (defineBuiltinFunctionProperty4 jit atomicsObj "compareExchange" PropertyFlags.method_ "js_atomics_compare_exchange")
    ignore (defineBuiltinFunctionProperty1 jit atomicsObj "isLockFree" PropertyFlags.method_ "js_atomics_is_lock_free")
    ignore (defineBuiltinFunctionProperty4 jit atomicsObj "wait" PropertyFlags.method_ "js_atomics_wait")
    ignore (defineBuiltinFunctionProperty3 jit atomicsObj "notify" PropertyFlags.method_ "js_atomics_notify")
    ignore (defineBuiltinFunctionProperty1 jit atomicsObj "pause" PropertyFlags.method_ "js_atomics_pause")
    publishGlobal "Atomics" atomicsObj

    defineTypedArrayCtor "Uint8Array" "js_uint8_array_constructor"
    defineTypedArrayCtor "Uint16Array" "js_uint16_array_constructor"
    defineTypedArrayCtor "Int32Array" "js_int32_array_constructor"
    defineTypedArrayCtor "Uint32Array" "js_uint32_array_constructor"
    defineTypedArrayCtor "Int8Array" "js_int8_array_constructor"
    defineTypedArrayCtor "Uint8ClampedArray" "js_uint8_clamped_array_constructor"
    defineTypedArrayCtor "Int16Array" "js_int16_array_constructor"
    defineTypedArrayCtor "Float32Array" "js_float32_array_constructor"
    defineTypedArrayCtor "Float64Array" "js_float64_array_constructor"
    defineTypedArrayCtor "BigInt64Array" "js_bigint64_array_constructor"
    defineTypedArrayCtor "BigUint64Array" "js_biguint64_array_constructor"

    let dataViewClass =
        Js.Runtime.JsEntityDef.classDef
            "DataView"
            (Js.Runtime.JsEntityDef.ValueDef.NativeBuiltin("js_dataview_constructor", Some 3))
            (fun () -> functionProto)
            (Js.Runtime.JsEntityDef.prototype (Some "DataView.prototype") (fun () -> objectProto) (Some 32) [
                viewGetter "buffer" "js_dataview_buffer"
                viewGetter "byteLength" "js_dataview_byte_length"
                viewGetter "byteOffset" "js_dataview_byte_offset"
            ])
            []
    let dataViewCtor, dataViewProto = realizeClassDef jit dataViewClass
    ignore (defineNativeBuiltinMethodProperty1 jit dataViewProto "getUint8" PropertyFlags.method_ "js_dataview_get_uint8")
    ignore (defineNativeBuiltinMethodProperty1 jit dataViewProto "getInt8" PropertyFlags.method_ "js_dataview_get_int8")
    ignore (defineNativeBuiltinMethodProperty2 jit dataViewProto "getUint16" PropertyFlags.method_ "js_dataview_get_uint16")
    ignore (defineNativeBuiltinMethodProperty2 jit dataViewProto "getInt16" PropertyFlags.method_ "js_dataview_get_int16")
    ignore (defineNativeBuiltinMethodProperty2 jit dataViewProto "getUint32" PropertyFlags.method_ "js_dataview_get_uint32")
    ignore (defineNativeBuiltinMethodProperty2 jit dataViewProto "getInt32" PropertyFlags.method_ "js_dataview_get_int32")
    ignore (defineNativeBuiltinMethodProperty2 jit dataViewProto "getFloat32" PropertyFlags.method_ "js_dataview_get_float32")
    ignore (defineNativeBuiltinMethodProperty2 jit dataViewProto "getFloat64" PropertyFlags.method_ "js_dataview_get_float64")
    ignore (defineNativeBuiltinMethodProperty2 jit dataViewProto "setUint8" PropertyFlags.method_ "js_dataview_set_uint8")
    ignore (defineNativeBuiltinMethodProperty2 jit dataViewProto "setInt8" PropertyFlags.method_ "js_dataview_set_int8")
    ignore (defineNativeBuiltinMethodProperty3 jit dataViewProto "setUint16" PropertyFlags.method_ "js_dataview_set_uint16")
    ignore (defineNativeBuiltinMethodProperty3 jit dataViewProto "setInt16" PropertyFlags.method_ "js_dataview_set_int16")
    ignore (defineNativeBuiltinMethodProperty3 jit dataViewProto "setUint32" PropertyFlags.method_ "js_dataview_set_uint32")
    ignore (defineNativeBuiltinMethodProperty3 jit dataViewProto "setInt32" PropertyFlags.method_ "js_dataview_set_int32")
    ignore (defineNativeBuiltinMethodProperty3 jit dataViewProto "setFloat32" PropertyFlags.method_ "js_dataview_set_float32")
    ignore (defineNativeBuiltinMethodProperty3 jit dataViewProto "setFloat64" PropertyFlags.method_ "js_dataview_set_float64")
    ignore (defineNativeBuiltinMethodProperty2 jit dataViewProto "getBigInt64" PropertyFlags.method_ "js_dataview_get_bigint64")
    ignore (defineNativeBuiltinMethodProperty2 jit dataViewProto "getBigUint64" PropertyFlags.method_ "js_dataview_get_biguint64")
    ignore (defineNativeBuiltinMethodProperty3 jit dataViewProto "setBigInt64" PropertyFlags.method_ "js_dataview_set_bigint64")
    ignore (defineNativeBuiltinMethodProperty3 jit dataViewProto "setBigUint64" PropertyFlags.method_ "js_dataview_set_biguint64")
    publishGlobal "DataView" dataViewCtor

    // Temporary bring-up override:
    // the current shared QuoteLang array mutator builtins are still corrupting
    // dense arrays under baseline runtime-exec (pop/shift observed
    // returning/mutating the wrong slots). Keep semantics on the shared runtime
    // surface by replacing the live Array.prototype entries with JIT builtins
    // that use the shared dense array get/set/length primitives.
    if not (baselineV4Enabled ()) then
        ignore (defineNativeBuiltinMethodProperty0 jit arrayProto "pop" PropertyFlags.method_ "method_arr_pop")
        ignore (defineNativeBuiltinMethodProperty0 jit arrayProto "shift" PropertyFlags.method_ "method_arr_shift")
    if dbg then eprintfn "[objectdef-bootstrap] after-array-overrides"

    let functionClass =
        Js.Runtime.JsEntityDef.classDef
            "Function"
            (Js.Runtime.JsEntityDef.ValueDef.NativeBuiltinArgc1 "js_function_constructor_bootstrap")
            (fun () -> functionProto)
            (Js.Runtime.JsEntityDef.prototype (Some "Function.prototype") (fun () -> objectProto) (Some 64) [])
            []
    let functionCtor, _ = realizeClassDef jit functionClass
    linkConstructorAndPrototype functionCtor functionProto
    publishGlobal "Function" functionCtor
    if dbg then eprintfn "[objectdef-bootstrap] after-function-ctor"

    let stringClass =
        Js.Runtime.JsEntityDef.classDef
            "String"
            (Js.Runtime.JsEntityDef.ValueDef.NativeBuiltinArgc1 "js_string_constructor")
            (fun () -> functionProto)
            (Js.Runtime.JsEntityDef.prototype (Some "String.prototype") (fun () -> objectProto) (Some 40) [])
            []
    let stringCtor, _ = realizeClassDef jit stringClass
    linkConstructorAndPrototype stringCtor stringProto
    publishGlobal "String" stringCtor
    if dbg then eprintfn "[objectdef-bootstrap] after-string-ctor"

    let numberClass =
        Js.Runtime.JsEntityDef.classDef
            "Number"
            (Js.Runtime.JsEntityDef.ValueDef.NativeBuiltinArgc1 "js_number_constructor_bootstrap")
            (fun () -> functionProto)
            (Js.Runtime.JsEntityDef.prototype (Some "Number.prototype") (fun () -> objectProto) (Some 24) [])
            [
                Js.Runtime.JsEntityDef.data "NaN" (bootstrapNumberConstant System.Double.NaN)
                Js.Runtime.JsEntityDef.data "POSITIVE_INFINITY" (bootstrapNumberConstant System.Double.PositiveInfinity)
                Js.Runtime.JsEntityDef.data "NEGATIVE_INFINITY" (bootstrapNumberConstant System.Double.NegativeInfinity)
                Js.Runtime.JsEntityDef.data "MAX_VALUE" (bootstrapNumberConstant System.Double.MaxValue)
                Js.Runtime.JsEntityDef.data "MIN_VALUE" (bootstrapNumberConstant System.Double.Epsilon)
                Js.Runtime.JsEntityDef.data "MAX_SAFE_INTEGER" (bootstrapNumberConstant 9007199254740991.0)
                Js.Runtime.JsEntityDef.data "MIN_SAFE_INTEGER" (bootstrapNumberConstant -9007199254740991.0)
                Js.Runtime.JsEntityDef.data "EPSILON" (bootstrapNumberConstant System.Double.Epsilon)
                Js.Runtime.JsEntityDef.methodBuiltin1 "isNaN" "number_isNaN"
                Js.Runtime.JsEntityDef.methodBuiltin1 "isFinite" "number_isFinite"
                Js.Runtime.JsEntityDef.methodBuiltin1 "isInteger" "number_isInteger"
                Js.Runtime.JsEntityDef.methodBuiltin1 "isSafeInteger" "number_isSafeInteger"
            ]
    let numberCtor, _ = realizeClassDef jit numberClass
    linkConstructorAndPrototype numberCtor numberProto
    publishGlobal "Number" numberCtor
    if dbg then eprintfn "[objectdef-bootstrap] after-number-ctor"

    let booleanClass =
        Js.Runtime.JsEntityDef.classDef
            "Boolean"
            (Js.Runtime.JsEntityDef.ValueDef.NativeBuiltin("js_boolean_constructor", Some 1))
            (fun () -> functionProto)
            (Js.Runtime.JsEntityDef.prototype (Some "Boolean.prototype") (fun () -> objectProto) (Some 8) [])
            []
    let booleanCtor, _ = realizeClassDef jit booleanClass
    linkConstructorAndPrototype booleanCtor booleanProto
    publishGlobal "Boolean" booleanCtor
    if dbg then eprintfn "[objectdef-bootstrap] after-boolean-ctor"

    publishGlobal "regexCompileNative" (defineBuiltinFunctionValue2 jit "regex_compile")
    let regexpCtor = defineBuiltinFunctionValue2 jit "regex_compile"
    setConstructImplementation regexpCtor (int64 jsUndefined)
    linkConstructorAndPrototype regexpCtor regexpProto
    publishGlobal "RegExp" regexpCtor
    if dbg then eprintfn "[objectdef-bootstrap] after-regexp-ctor"

    if dbg then eprintfn "[objectdef-bootstrap] before-runtime-helper-globals"
    publishGlobal "symbolAllocNative" (defineBuiltinFunctionValue0 jit "symbol_alloc")
    publishGlobal "symbolWellKnownNative" (defineBuiltinFunctionValue1 jit "symbol_wellknown")
    let microtaskEnqueueFn = defineBuiltinFunctionValue1 jit "microtask_enqueue"
    publishGlobal "dateNowNative" (defineBuiltinFunctionValue0 jit "date_now")
    publishGlobal "isRegexValue" (defineBuiltinFunctionValue1 jit "is_regex")
    publishGlobal "regexIsGlobalNative" (defineBuiltinFunctionValue1 jit "regex_is_global")
    publishGlobal "regexGetLastIndexNative" (defineBuiltinFunctionValue1 jit "regex_get_last_index")
    publishGlobal "regexSetLastIndexNative" (defineBuiltinFunctionValue2 jit "regex_set_last_index")
    publishGlobal "regexGetSourceNative" (defineBuiltinFunctionValue1 jit "regex_get_source")
    publishGlobal "regexGetFlagsBitsNative" (defineBuiltinFunctionValue1 jit "regex_get_flags_bits")
    publishGlobal "regexExecFromNative" (defineBuiltinFunctionValue3 jit "regex_exec_from")
    publishGlobal "regexTestNative" (defineBuiltinFunctionValue2 jit "regex_test")
    publishGlobal "strSearchRegexNative" (defineBuiltinFunctionValue2 jit "str_search_re")
    publishGlobal "strMatchRegexNative" (defineBuiltinFunctionValue2 jit "str_match_re")
    publishGlobal "__toStringNative" (defineBuiltinFunctionValue1 jit "to_string")
    publishGlobal "strCharAtNative" (defineBuiltinFunctionValue2 jit "method_str_charAt")
    publishGlobal "strCharCodeAtNative" (defineBuiltinFunctionValue2 jit "method_str_charCodeAt")
    publishGlobal "strSubstringNative" (defineBuiltinFunctionValue3 jit "method_str_substring")
    publishGlobal "strSubstrNative" (defineBuiltinFunctionValue3 jit "method_str_substr")
    publishGlobal "strSliceNative" (defineBuiltinFunctionValue3 jit "method_str_slice")
    publishGlobal "strIndexOfNative" (defineBuiltinFunctionValue3 jit "method_str_indexOf")
    publishGlobal "strLastIndexOfNative" (defineBuiltinFunctionValue2 jit "method_str_lastIndexOf")
    publishGlobal "strToUpperCaseNative" (defineBuiltinFunctionValue1 jit "method_str_toUpperCase")
    publishGlobal "strToLowerCaseNative" (defineBuiltinFunctionValue1 jit "method_str_toLowerCase")
    publishGlobal "strTrimNative" (defineBuiltinFunctionValue1 jit "method_str_trim")
    publishGlobal "strTrimStartNative" (defineBuiltinFunctionValue1 jit "method_str_trimStart")
    publishGlobal "strTrimEndNative" (defineBuiltinFunctionValue1 jit "method_str_trimEnd")
    publishGlobal "strRepeatNative" (defineBuiltinFunctionValue2 jit "method_str_repeat")
    publishGlobal "strPadStartNative" (defineBuiltinFunctionValue3 jit "method_str_padStart")
    publishGlobal "strPadEndNative" (defineBuiltinFunctionValue3 jit "method_str_padEnd")
    publishGlobal "compiledCountNative" (defineBuiltinFunctionValue0 jit "lazy_compiled_count")
    // Test hook: a minor collection on demand. An ordinary global function; no tier knows its name.
    publishGlobal "__forceMinorGC" (defineBuiltinFunctionValue0 jit "force_minor_gc")
    if dbg then eprintfn "[objectdef-bootstrap] after-runtime-helper-globals"

    let asyncFunctionCtor = functionCtor
    publishGlobal "AsyncFunction" asyncFunctionCtor
    if dbg then eprintfn "[objectdef-bootstrap] after-asyncfunction-ctor"

    installSymbolRuntimeGlobals jit
    if dbg then eprintfn "[objectdef-bootstrap] after-symbol-runtime"

    installJsonRuntimeGlobals jit
    if dbg then eprintfn "[objectdef-bootstrap] after-json"

    let proxyCtor =
        let ctorBits = defineBuiltinFunctionValue2 jit "js_proxy_constructor_call"
        let constructBits = defineBuiltinFunctionValue2 jit "js_proxy_constructor"
        setConstructImplementation ctorBits constructBits
        let protoBits =
            defineObjectRaw {
                DebugName = Some "Proxy.prototype"
                Prototype = Some objectProto
                SlotCapacity = Some 8
                Properties = []
            }
        linkConstructorAndPrototype ctorBits protoBits
        ctorBits
    setPrototypeBits proxyCtor functionProto
    publishGlobal "Proxy" proxyCtor

    // Keep Reflect methods as standalone shared-runtime functions. The previous
    // single source blob returned an object literal full of nested closures, and
    // baseline-v2 hit a FuncTable/ABI mismatch on one of those nested methods
    // (ftIdx=194 in reduced Kevlar). Defining methods one-by-one keeps Reflect on
    // the shared runtime surface while avoiding that bad clustered registration path.
    let reflectObj =
        defineObjectRaw {
            DebugName = Some "Reflect"
            Prototype = Some objectProto
            SlotCapacity = Some 16
            Properties = []
        }
    ignore (defineBuiltinFunctionProperty3 jit reflectObj "get" PropertyFlags.method_ "reflect_get")
    ignore (defineBuiltinFunctionProperty3 jit reflectObj "set" PropertyFlags.method_ "reflect_set")
    ignore (defineBuiltinFunctionProperty2 jit reflectObj "has" PropertyFlags.method_ "reflect_has")
    ignore (defineBuiltinFunctionProperty2 jit reflectObj "deleteProperty" PropertyFlags.method_ "reflect_delete_property")
    ignore (defineBuiltinFunctionProperty1 jit reflectObj "ownKeys" PropertyFlags.method_ "reflect_own_keys")
    ignore (defineBuiltinFunctionProperty3 jit reflectObj "construct" PropertyFlags.method_ "reflect_construct")
    ignore (defineBuiltinFunctionProperty1 jit reflectObj "getPrototypeOf" PropertyFlags.method_ "js_object_get_prototype_static")
    ignore (defineBuiltinFunctionProperty2 jit reflectObj "setPrototypeOf" PropertyFlags.method_ "reflect_set_prototype_of")
    ignore (defineBuiltinFunctionProperty3 jit reflectObj "defineProperty" PropertyFlags.method_ "reflect_define_property")
    ignore (defineObjectGetOwnPropertyDescriptorMethod jit reflectObj)
    ignore (defineBuiltinFunctionProperty1 jit reflectObj "isExtensible" PropertyFlags.method_ "reflect_is_extensible")
    ignore (defineBuiltinFunctionProperty1 jit reflectObj "preventExtensions" PropertyFlags.method_ "reflect_prevent_extensions")
    publishGlobal "Reflect" reflectObj

    let queueMicrotaskFn = microtaskEnqueueFn
    publishGlobal "queueMicrotask" queueMicrotaskFn

    publishGlobal "jsInstanceOfOp" (defineBuiltinFunctionValue2 jit "js_instanceof")
    publishGlobal "jsInOp" (defineBuiltinFunctionValue2 jit "js_in")
    let objDeleteFn = defineBuiltinFunctionValue2 jit "reflect_delete_property"
    publishGlobal "objDeleteByNameOp" objDeleteFn
    publishGlobal "objDeleteByKeyOp" objDeleteFn

    publishGlobal "forInKeysIter" (defineBuiltinFunctionValue1 jit "obj_keys_enum_proto")

    // Browser frame/idle timers are installed by the QuoteLang browser timer
    // runtime. Do not publish managed callback wrappers here.

    let globalThisBits = Context.readCtx64 (int ContextOffsets.GlobalThis)
    // The global object is allocated (RuntimeWorld.initGlobalThis) before Object.prototype
    // exists, without a prototype slot: getPrototypeOf reported Object.prototype but reads,
    // `in` and Object.create(globalThis) stopped at the global object
    // (`globalThis.hasOwnProperty` was undefined).
    setPrototypeBits globalThisBits objectProto
    publishGlobal "globalThis" globalThisBits
    publishGlobal "self" globalThisBits
    publishGlobal "global" globalThisBits
    publishGlobal "NaN" (bootstrapNumberConstant Double.NaN)
    publishGlobal "Infinity" (bootstrapNumberConstant Double.PositiveInfinity)


let mutable private corePrototypeOverridesRegistered = false

let resetRegisteredPrototypesForTesting () =
    registeredPrototypes.Clear()
    corePrototypeOverridesRegistered <- false
    bootstrapObjectConstructor <- 0L
    bootstrapArrayConstructor <- 0L

let registerCorePrototypeOverrides () =
    if not corePrototypeOverridesRegistered then
        corePrototypeOverridesRegistered <- true

        definePrototype ArrayConstructor <|
            fun p ->
                p.NativeBuiltinFunction1("isArray", "js_array_is_array_static")
                p.NativeBuiltinMethod3("from", "js_array_from")
                p.JsMethodCode("of", Compile.compileJsArrayOfAdapter)

        definePrototype ArrayPrototype <|
            fun p ->
                // These mutators operate on the shared dense-array storage.
                p.ArrayNativeBuiltinMethod0("pop", "method_arr_pop")
                p.ArrayNativeBuiltinMethod0("shift", "method_arr_shift")

        definePrototype ObjectPrototype <|
            fun p ->
                p.JsMethodCode("hasOwnProperty", Compile.compileJsObjectHasOwnPropertyMethodAdapter)

        definePrototype FunctionPrototype <|
            fun p ->
                p.JsMethodCode("call", Compile.compileJsFunctionCallMethodAdapter)
                p.JsMethodCode("bind", Compile.compileJsBindAdapter)

        definePrototype StringPrototype <|
            fun p ->
                p.NativeBuiltinMethod0("toString", "method_str_toString")
                p.NativeBuiltinMethod0("valueOf", "method_str_toString")
                p.NativeBuiltinMethod1("normalize", "unicode_normalize")

        definePrototype BooleanPrototype <|
            fun _p ->
                ()

        definePrototype ObjectConstructor <|
            fun p ->
                p.NativeBuiltinFunction1("keys", "obj_keys_enum")
                p.NativeBuiltinFunction1("values", "obj_values")
                p.NativeBuiltinFunction1("entries", "obj_entries")
                p.NativeBuiltinFoldMethod1("assign", "js_object_assign")
                p.NativeBuiltinMethod3("defineProperty", "js_object_define_property")
                p.NativeBuiltinFunction2("defineProperties", "js_object_define_properties_static")
                p.NativeBuiltinFunction1("getPrototypeOf", "js_object_get_prototype_static")
                p.NativeBuiltinFunction2("setPrototypeOf", "js_object_set_prototype_static")
                p.NativeBuiltinFunction2("create", "js_object_create_static_native")
                p.JsMethodCode("getOwnPropertyDescriptor", Compile.compileJsObjectGetOwnPropertyDescriptorMethodAdapter)
                p.NativeBuiltinFunction1("getOwnPropertySymbols", "js_object_get_own_property_symbols")
                p.NativeBuiltinFunction1("getOwnPropertyNames", "obj_keys")
                p.JsMethodCode("freeze", compileObjectFreezeStaticAdapter)
                p.JsMethodCode("seal", compileObjectSealStaticAdapter)
                p.NativeBuiltinFunction1("isFrozen", "js_object_is_frozen")
                p.NativeBuiltinFunction1("isSealed", "js_object_is_sealed")
                p.JsMethodCode("fromEntries", Compile.compileJsObjectFromEntriesMethodAdapter)
                p.NativeBuiltinFunction2("is", "js_same_value")
                p.JsMethodCode("preventExtensions", compileObjectPreventExtensionsStaticAdapter)
                p.NativeBuiltinFunction1("isExtensible", "js_object_is_extensible")
                p.JsMethodCode("hasOwn", Compile.compileJsObjectHasOwnMethodAdapter)
