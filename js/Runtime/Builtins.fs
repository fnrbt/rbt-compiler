/// QuoteLang builtin definitions for JavaScript runtime
/// All definitions use <@ ... @> quotations compiled via QuoteLang
module Js.Runtime.Builtins

open System
open System.Collections.Generic
open System.Runtime.InteropServices
open Microsoft.FSharp.Quotations
open Microsoft.FSharp.Quotations.Patterns
open Microsoft.FSharp.Quotations.DerivedPatterns
open Microsoft.FSharp.Reflection
open Js.IR.Types
open Js.Value.Tagged
module JsTypes = Js.Value.JsTypes
open Js.Object.JsObject
open Js.Runtime.Context
open Js.Runtime.Heap
open Js.Runtime.Promise
open Js.Runtime.Microtask
open Js.QuoteLang.TypedPtr
open Js.QuoteLang.QuoteLang

/// Alias for HighLang to avoid conflicts with Quotations.Expr
module HL = Js.IR.HighLang

/// Use consolidated quotation compiler
module QLang = Js.QuoteLang.Compile
module FloatI = Js.QuoteLang.Float

/// Markers module
module QMarkers = Js.QuoteLang.QuoteLang

let private builtinStub name = failwithf "builtin:%s" name
let obj_get_by_name (obj: int64) (nameStr: int64) : int64 = builtinStub "obj_get_by_name"
let shape_transition_lookup (parentShapeIdx: int64) (nameHash: int64) : int64 = builtinStub "shape_transition_lookup"
let shape_transition_record (parentShapeIdx: int64) (nameHash: int64) (childShapeIdx: int64) : int64 = builtinStub "shape_transition_record"

// ============================================================================
// Helpers (used by live code)
// ============================================================================

/// Helper to extract field name from a lambda expression
let private extractFieldName (expr: Expr) : string * System.Type =
    match expr with
    | Patterns.Lambda(_, Patterns.FieldGet(_, fi)) -> fi.Name, fi.FieldType
    | Patterns.Lambda(_, Patterns.PropertyGet(_, pi, _)) -> pi.Name, pi.PropertyType
    | _ -> failwithf "Expected field access lambda, got: %A" expr

/// Helper to get field offset for a struct type
let private getFieldOffset (structType: System.Type) (fieldName: string) : int64 =
    int64 (Marshal.OffsetOf(structType, fieldName))

/// Helper to get field size as Width
let private getFieldWidth (fieldType: System.Type) : Width =
    if fieldType = typeof<int64> || fieldType = typeof<uint64> || fieldType = typeof<nativeint> then W64
    elif fieldType = typeof<int32> || fieldType = typeof<uint32> then W32
    elif fieldType = typeof<int16> || fieldType = typeof<uint16> then W32  // Use W32 for 16-bit
    elif fieldType = typeof<byte> || fieldType = typeof<sbyte> then W8
    else W64  // Default to 64-bit for pointers etc

// ============================================================================
// Builtin Definition
// ============================================================================

/// A builtin is an IR template with named parameters
type Builtin = {
    Name: string
    Parameters: string list
    Body: HL.Expr  // IR fragment (will be inlined and then CPS-transformed with context)
    Mode: QLang.BuiltinMode option
}

let private quoteCompileProfileEnabled () =
    System.Environment.GetEnvironmentVariable("JS_BUILTIN_COMPILE_PROFILE") = "1"

let private logQuoteCompile (source: string) (kind: string) (name: string) (paramCount: int) (elapsedMs: int64) =
    if quoteCompileProfileEnabled() then
        eprintfn
            "[builtin-quote] source=%s kind=%s name=%s params=%d total=%dms"
            source
            kind
            name
            paramCount
            elapsedMs

/// Extract parameters from nested lambdas
let rec extractParams (expr: Expr) : string list * Expr =
    match expr with
    | Patterns.Lambda(p, body) ->
        let (more, inner) = extractParams body
        (p.Name :: more, inner)
    | _ -> ([], expr)

/// Define a builtin from a quotation using consolidated compiler
let defineBuiltin (name: string) (quotation: Expr) : Builtin =
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let (parameters, body) = extractParams quotation
    // Use consolidated QuoteLang compiler with TypedPtr support
    let impBody = QLang.compileTypedQuotationOnCompilerStack name body
    logQuoteCompile "Builtins" "raw" name parameters.Length sw.ElapsedMilliseconds
    { Name = name; Parameters = parameters; Body = impBody; Mode = None }

let defineRuntimeBuiltin (name: string) (quotation: Expr) : Builtin =
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let (parameters, body) = extractParams quotation
    let impBody = QLang.compileBuiltinQuotationOnCompilerStack QLang.RuntimeGc name body
    logQuoteCompile "Builtins" "runtime-gc" name parameters.Length sw.ElapsedMilliseconds
    { Name = name; Parameters = parameters; Body = impBody; Mode = Some QLang.RuntimeGc }

let defineLowLevelBuiltin (name: string) (quotation: Expr) : Builtin =
    let sw = System.Diagnostics.Stopwatch.StartNew()
    let (parameters, body) = extractParams quotation
    let impBody = QLang.compileBuiltinQuotationOnCompilerStack QLang.LowLevelNoGc name body
    logQuoteCompile "Builtins" "low-no-gc" name parameters.Length sw.ElapsedMilliseconds
    { Name = name; Parameters = parameters; Body = impBody; Mode = Some QLang.LowLevelNoGc }

/// Extract sibling let-bound function definitions from a quotation group.
/// The terminal expression is ignored; all collected functions are returned.
let private extractBuiltinGroupDefs (expr: Expr) : (string * Expr) list =
    let rec go acc e =
        match e with
        | Patterns.Let(v, (Patterns.Lambda(_, _) as lambdaExpr), body) ->
            go ((v.Name, lambdaExpr) :: acc) body
        | _ ->
            List.rev acc
    go [] expr

/// Define a group of sibling QuoteLang builtin functions compiled with a shared local-function context.
/// Functions in the group can reference each other directly by name.
let defineBuiltins (quotation: Expr) : Builtin list =
    let defs = extractBuiltinGroupDefs quotation
    if List.isEmpty defs then
        failwithf "Expected let-bound function definitions in builtin group, got: %A" quotation
    let localFuncNames = defs |> List.map fst |> Set.ofList
    let funcFreeVars = defs |> List.map (fun (name, _) -> name, []) |> Map.ofList
    defs
    |> List.map (fun (name, lambdaExpr) ->
        let sw = System.Diagnostics.Stopwatch.StartNew()
        let (parameters, body) = extractParams lambdaExpr
        let paramIds = parameters |> List.map (fun p -> p, Js.IR.Ident.gen p)
        let paramEnv : QLang.TypeEnv =
            { Types = parameters |> List.map (fun p -> p, QLang.TInt64) |> Map.ofList
              VarIds = Map.empty
              NameIds = paramIds |> Map.ofList }
        let ctx: QLang.CompileCtx =
            { TypeEnv = paramEnv
              LocalFuncs = localFuncNames
              FuncFreeVars = funcFreeVars }
        let (stmt, _) = QLang.compileStmtWithCtxOnCompilerStack name ctx body
        logQuoteCompile "Builtins" "group" name parameters.Length sw.ElapsedMilliseconds
        { Name = name; Parameters = parameters; Body = stmt; Mode = None })

// ============================================================================
// Lightweight builtin perf counters
// ============================================================================

[<Struct>]
type BuiltinPerfSnapshot = {
    IcSlowGet: int64
    ObjGetByName: int64
    ObjGetPropFlags: int64
    ObjSetProp: int64
    GetLength: int64
    SetLength: int64
    GetYt: int64
    SetYt: int64
    GetScheduler: int64
    SetScheduler: int64
    GetInstance: int64
    SetInstance: int64
    GetInitialized: int64
    SetInitialized: int64
    GetNumeric: int64
    SetNumeric: int64
    GetReflect: int64
    GetConstruct: int64
    GetPrototype: int64
    GetCall: int64
    GetApply: int64
    GetSetPrototypeOf: int64
    GetCreate: int64
    GetDefineProperty: int64
    GetDefineProperties: int64
    GetAssign: int64
    GetNext: int64
    GetValue: int64
    HotName0Bits: int64
    HotName0Count: int64
    HotName1Bits: int64
    HotName1Count: int64
    HotName2Bits: int64
    HotName2Count: int64
    HotName3Bits: int64
    HotName3Count: int64
    ShapeAllocBuiltin: int64
    ShapeAllocCatchup: int64
    ShapeAllocNamedNew: int64
    ShapeAllocNamedOverflow: int64
    ShapeAllocCompanionNew: int64
    ShapeAllocCompanionOverflow: int64
    ShapeAllocFunctionPrototype: int64
    ShapeAllocPropFlags: int64
    ShapeAllocDefinePropertyFlags: int64
    ShapeAllocPreventExtensions: int64
    FlagHotName0Bits: int64
    FlagHotName0Count: int64
    FlagHotName0FtIdx: int64
    FlagHotName1Bits: int64
    FlagHotName1Count: int64
    FlagHotName1FtIdx: int64
    FlagHotName2Bits: int64
    FlagHotName2Count: int64
    FlagHotName2FtIdx: int64
    FlagHotName3Bits: int64
    FlagHotName3Count: int64
    FlagHotName3FtIdx: int64
    ObjSetPropComputed: int64
    IcSlowOwnShapeHit: int64
    IcSlowOwnDynHit: int64
    IcSlowProtoShapeHit: int64
    IcSlowProtoDynHit: int64
    IcSlowAccessorHit: int64
    IcSlowMissing: int64
    IcSlowNonOrdinary: int64
    DynMapGet: int64
    DynMapGetWithMap: int64
    DynMapGetNoMap: int64
    DynMapGetHit: int64
    DynMapGetProbes: int64
    DynMapSet: int64
    DynMapSetCreated: int64
    DynMapSetUpdate: int64
    DynMapSetInsert: int64
    DynMapSetGrow: int64
    DynMapSetProbes: int64
    DataViewGetUint8Fast: int64
    DataViewGetUint8Slow: int64
    DataViewGetUint8MissThis: int64
    DataViewGetUint8MissViewSlots: int64
    DataViewGetUint8MissBuffer: int64
    DataViewGetUint8MissBufferSlots: int64
    DataViewGetUint8MissData: int64
    DataViewGetUint8MissBounds: int64
    DataViewGetUint8LastBase: int64
    DataViewGetUint8LastIndex: int64
    DataViewGetUint8LastByteIndex: int64
    DataViewGetUint8LastDataLength: int64
}

// Snapshot reload requires this buffer's absolute address to be the same
// across processes (baked into compiled-builtin JIT bytes as int64
// immediates).  Allocate from the StableAlloc fixed-address pool instead
// of AllocHGlobal so addresses are consistent across runs.
let private builtinPerfSlotCount = 100
let private builtinPerfEnabledSlot = 36
// Slot 38: "current write is syntactically computed" flag (1 = computed o[expr],
// 0 = named o.foo). Set by the BaselineV4 by-val write word at the computed-write
// site; read+reset at obj_set_prop entry. Lives in the stable fixed-address pool
// so its address can be baked as an int64 immediate into compiled JIT bytes (and
// the snapshot). Untouched by resetBuiltinPerfCounters (which only clears 0-35,37).
let private computedKeyWriteFlagSlot = 38
// Slots 39-40 were previously used for per-code-site named-shape throttling.
// Keep them reserved so existing shape/perf counter slot numbers stay stable.
let private shapeAllocBuiltinSlot = 41
let private shapeAllocCatchupSlot = 42
let private shapeAllocNamedNewSlot = 43
let private shapeAllocNamedOverflowSlot = 44
let private shapeAllocCompanionNewSlot = 45
let private shapeAllocCompanionOverflowSlot = 46
let private shapeAllocFunctionPrototypeSlot = 47
let private shapeAllocPropFlagsSlot = 48
let private shapeAllocDefinePropertyFlagsSlot = 49
let private shapeAllocPreventExtensionsSlot = 50
let private flagHotName0BitsSlot = 51
let private flagHotName0CountSlot = 52
let private flagHotName1BitsSlot = 53
let private flagHotName1CountSlot = 54
let private flagHotName2BitsSlot = 55
let private flagHotName2CountSlot = 56
let private flagHotName3BitsSlot = 57
let private flagHotName3CountSlot = 58
let private flagHotName0FtIdxSlot = 59
let private flagHotName1FtIdxSlot = 60
let private flagHotName2FtIdxSlot = 61
let private flagHotName3FtIdxSlot = 62
let private objSetPropComputedSlot = 63
let private icSlowOwnShapeHitSlot = 64
let private icSlowOwnDynHitSlot = 65
let private icSlowProtoShapeHitSlot = 66
let private icSlowProtoDynHitSlot = 67
let private icSlowAccessorHitSlot = 68
let private icSlowMissingSlot = 69
let private icSlowNonOrdinarySlot = 70
let private dynMapGetSlot = 71
let private dynMapGetWithMapSlot = 72
let private dynMapGetNoMapSlot = 73
let private dynMapGetHitSlot = 74
let private dynMapGetProbesSlot = 75
let private dynMapSetSlot = 76
let private dynMapSetCreatedSlot = 77
let private dynMapSetUpdateSlot = 78
let private dynMapSetInsertSlot = 79
let private dynMapSetGrowSlot = 80
let private dynMapSetProbesSlot = 81
let private dynMapGetLastPairIndexSlot = 82
let private dynMapGetLastKeyStrSlot = 83
let private dataViewGetUint8FastSlot = 84
let private dataViewGetUint8SlowSlot = 85
let private dataViewGetUint8MissThisSlot = 86
let private dataViewGetUint8MissViewSlotsSlot = 87
let private dataViewGetUint8MissBufferSlot = 88
let private dataViewGetUint8MissBufferSlotsSlot = 89
let private dataViewGetUint8MissDataSlot = 90
let private dataViewGetUint8MissBoundsSlot = 91
let private dataViewGetUint8LastBaseSlot = 92
let private dataViewGetUint8LastIndexSlot = 93
let private dataViewGetUint8LastByteIndexSlot = 94
let private dataViewGetUint8LastDataLengthSlot = 95
let private builtinPerfBuf =
    Js.Asm.Memory.StableAlloc.allocFixed 0x500100800000L (builtinPerfSlotCount * 8)
do
    for i in 0 .. (builtinPerfSlotCount - 1) do
        Marshal.WriteInt64(builtinPerfBuf + nativeint (i * 8), 0L)

let private builtinPerfAddr (slot: int) = int64 (builtinPerfBuf + nativeint (slot * 8))
let private builtinPerfEnabledAddr = builtinPerfAddr builtinPerfEnabledSlot
/// Stable address of the computed-key-write signal flag (see slot comment above).
let computedKeyWriteFlagAddr = builtinPerfAddr computedKeyWriteFlagSlot
let private shapeAllocBuiltinAddr = builtinPerfAddr shapeAllocBuiltinSlot
let private shapeAllocCatchupAddr = builtinPerfAddr shapeAllocCatchupSlot
let private shapeAllocNamedNewAddr = builtinPerfAddr shapeAllocNamedNewSlot
let private shapeAllocNamedOverflowAddr = builtinPerfAddr shapeAllocNamedOverflowSlot
let private shapeAllocCompanionNewAddr = builtinPerfAddr shapeAllocCompanionNewSlot
let private shapeAllocCompanionOverflowAddr = builtinPerfAddr shapeAllocCompanionOverflowSlot
let private shapeAllocFunctionPrototypeAddr = builtinPerfAddr shapeAllocFunctionPrototypeSlot
let private shapeAllocPropFlagsAddr = builtinPerfAddr shapeAllocPropFlagsSlot
let private shapeAllocDefinePropertyFlagsAddr = builtinPerfAddr shapeAllocDefinePropertyFlagsSlot
let private shapeAllocPreventExtensionsAddr = builtinPerfAddr shapeAllocPreventExtensionsSlot
let private flagHotName0BitsAddr = builtinPerfAddr flagHotName0BitsSlot
let private flagHotName0CountAddr = builtinPerfAddr flagHotName0CountSlot
let private flagHotName1BitsAddr = builtinPerfAddr flagHotName1BitsSlot
let private flagHotName1CountAddr = builtinPerfAddr flagHotName1CountSlot
let private flagHotName2BitsAddr = builtinPerfAddr flagHotName2BitsSlot
let private flagHotName2CountAddr = builtinPerfAddr flagHotName2CountSlot
let private flagHotName3BitsAddr = builtinPerfAddr flagHotName3BitsSlot
let private flagHotName3CountAddr = builtinPerfAddr flagHotName3CountSlot
let private flagHotName0FtIdxAddr = builtinPerfAddr flagHotName0FtIdxSlot
let private flagHotName1FtIdxAddr = builtinPerfAddr flagHotName1FtIdxSlot
let private flagHotName2FtIdxAddr = builtinPerfAddr flagHotName2FtIdxSlot
let private flagHotName3FtIdxAddr = builtinPerfAddr flagHotName3FtIdxSlot
let private objSetPropComputedAddr = builtinPerfAddr objSetPropComputedSlot
let private icSlowOwnShapeHitAddr = builtinPerfAddr icSlowOwnShapeHitSlot
let private icSlowOwnDynHitAddr = builtinPerfAddr icSlowOwnDynHitSlot
let private icSlowProtoShapeHitAddr = builtinPerfAddr icSlowProtoShapeHitSlot
let private icSlowProtoDynHitAddr = builtinPerfAddr icSlowProtoDynHitSlot
let private icSlowAccessorHitAddr = builtinPerfAddr icSlowAccessorHitSlot
let private icSlowMissingAddr = builtinPerfAddr icSlowMissingSlot
let private icSlowNonOrdinaryAddr = builtinPerfAddr icSlowNonOrdinarySlot
let private dynMapGetAddr = builtinPerfAddr dynMapGetSlot
let private dynMapGetWithMapAddr = builtinPerfAddr dynMapGetWithMapSlot
let private dynMapGetNoMapAddr = builtinPerfAddr dynMapGetNoMapSlot
let private dynMapGetHitAddr = builtinPerfAddr dynMapGetHitSlot
let private dynMapGetProbesAddr = builtinPerfAddr dynMapGetProbesSlot
let private dynMapSetAddr = builtinPerfAddr dynMapSetSlot
let private dynMapSetCreatedAddr = builtinPerfAddr dynMapSetCreatedSlot
let private dynMapSetUpdateAddr = builtinPerfAddr dynMapSetUpdateSlot
let private dynMapSetInsertAddr = builtinPerfAddr dynMapSetInsertSlot
let private dynMapSetGrowAddr = builtinPerfAddr dynMapSetGrowSlot
let private dynMapSetProbesAddr = builtinPerfAddr dynMapSetProbesSlot
let private dynMapGetLastPairIndexAddr = builtinPerfAddr dynMapGetLastPairIndexSlot
let private dynMapGetLastKeyStrAddr = builtinPerfAddr dynMapGetLastKeyStrSlot
let private dataViewGetUint8FastAddr = builtinPerfAddr dataViewGetUint8FastSlot
let private dataViewGetUint8SlowAddr = builtinPerfAddr dataViewGetUint8SlowSlot
let private dataViewGetUint8MissThisAddr = builtinPerfAddr dataViewGetUint8MissThisSlot
let private dataViewGetUint8MissViewSlotsAddr = builtinPerfAddr dataViewGetUint8MissViewSlotsSlot
let private dataViewGetUint8MissBufferAddr = builtinPerfAddr dataViewGetUint8MissBufferSlot
let private dataViewGetUint8MissBufferSlotsAddr = builtinPerfAddr dataViewGetUint8MissBufferSlotsSlot
let private dataViewGetUint8MissDataAddr = builtinPerfAddr dataViewGetUint8MissDataSlot
let private dataViewGetUint8MissBoundsAddr = builtinPerfAddr dataViewGetUint8MissBoundsSlot
let private dataViewGetUint8LastBaseAddr = builtinPerfAddr dataViewGetUint8LastBaseSlot
let private dataViewGetUint8LastIndexAddr = builtinPerfAddr dataViewGetUint8LastIndexSlot
let private dataViewGetUint8LastByteIndexAddr = builtinPerfAddr dataViewGetUint8LastByteIndexSlot
let private dataViewGetUint8LastDataLengthAddr = builtinPerfAddr dataViewGetUint8LastDataLengthSlot
let private builtinPerfEnabledPtr = builtinPerfBuf + nativeint (builtinPerfEnabledSlot * 8)

[<Struct; StructLayout(LayoutKind.Sequential, Pack=8)>]
type NamedShapeParentFanoutEntry =
    val mutable ParentShapeIdx: int64
    val mutable TransitionCount: int64

let private namedShapeParentFanoutCapacity = 1 <<< 18
let private namedShapeParentFanoutEntrySize = Marshal.SizeOf<NamedShapeParentFanoutEntry>()
let private namedShapeParentFanoutBuf =
    Js.Asm.Memory.StableAlloc.allocFixed
        0x500101000000L
        (namedShapeParentFanoutCapacity * namedShapeParentFanoutEntrySize)

let resetNamedShapeFanoutTable () =
    for i in 0 .. namedShapeParentFanoutCapacity - 1 do
        let entry = namedShapeParentFanoutBuf + nativeint (i * namedShapeParentFanoutEntrySize)
        Marshal.WriteInt64(entry, 0L)
        Marshal.WriteInt64(entry + 8n, 0L)

do resetNamedShapeFanoutTable()

let setBuiltinPerfCountersEnabled (enabled: bool) =
    Marshal.WriteInt64(builtinPerfEnabledPtr, if enabled then 1L else 0L)

let builtinPerfCountersEnabled () =
    Marshal.ReadInt64(builtinPerfEnabledPtr) <> 0L

let resetBuiltinPerfCounters () =
    for i in 0 .. 35 do
        Marshal.WriteInt64(builtinPerfBuf + nativeint (i * 8), 0L)
    Marshal.WriteInt64(builtinPerfBuf + nativeint (37 * 8), 0L)
    for i in shapeAllocBuiltinSlot .. builtinPerfSlotCount - 1 do
        Marshal.WriteInt64(builtinPerfBuf + nativeint (i * 8), 0L)

let readBuiltinPerfCounters () : BuiltinPerfSnapshot =
    {
        IcSlowGet = Marshal.ReadInt64(builtinPerfBuf + 0n)
        ObjGetByName = Marshal.ReadInt64(builtinPerfBuf + 8n)
        ObjGetPropFlags = Marshal.ReadInt64(builtinPerfBuf + 16n)
        ObjSetProp = Marshal.ReadInt64(builtinPerfBuf + 24n)
        GetLength = Marshal.ReadInt64(builtinPerfBuf + 32n)
        SetLength = Marshal.ReadInt64(builtinPerfBuf + 40n)
        GetYt = Marshal.ReadInt64(builtinPerfBuf + 48n)
        SetYt = Marshal.ReadInt64(builtinPerfBuf + 56n)
        GetScheduler = Marshal.ReadInt64(builtinPerfBuf + 64n)
        SetScheduler = Marshal.ReadInt64(builtinPerfBuf + 72n)
        GetInstance = Marshal.ReadInt64(builtinPerfBuf + 80n)
        SetInstance = Marshal.ReadInt64(builtinPerfBuf + 88n)
        GetInitialized = Marshal.ReadInt64(builtinPerfBuf + 96n)
        SetInitialized = Marshal.ReadInt64(builtinPerfBuf + 104n)
        GetNumeric = Marshal.ReadInt64(builtinPerfBuf + 112n)
        SetNumeric = Marshal.ReadInt64(builtinPerfBuf + 120n)
        GetReflect = Marshal.ReadInt64(builtinPerfBuf + 128n)
        GetConstruct = Marshal.ReadInt64(builtinPerfBuf + 136n)
        GetPrototype = Marshal.ReadInt64(builtinPerfBuf + 144n)
        GetCall = Marshal.ReadInt64(builtinPerfBuf + 152n)
        GetApply = Marshal.ReadInt64(builtinPerfBuf + 160n)
        GetSetPrototypeOf = Marshal.ReadInt64(builtinPerfBuf + 168n)
        GetCreate = Marshal.ReadInt64(builtinPerfBuf + 176n)
        GetDefineProperty = Marshal.ReadInt64(builtinPerfBuf + 184n)
        GetDefineProperties = Marshal.ReadInt64(builtinPerfBuf + 192n)
        GetAssign = Marshal.ReadInt64(builtinPerfBuf + 200n)
        GetNext = Marshal.ReadInt64(builtinPerfBuf + 208n)
        GetValue = Marshal.ReadInt64(builtinPerfBuf + 216n)
        HotName0Bits = Marshal.ReadInt64(builtinPerfBuf + 224n)
        HotName0Count = Marshal.ReadInt64(builtinPerfBuf + 232n)
        HotName1Bits = Marshal.ReadInt64(builtinPerfBuf + 240n)
        HotName1Count = Marshal.ReadInt64(builtinPerfBuf + 248n)
        HotName2Bits = Marshal.ReadInt64(builtinPerfBuf + 256n)
        HotName2Count = Marshal.ReadInt64(builtinPerfBuf + 264n)
        HotName3Bits = Marshal.ReadInt64(builtinPerfBuf + 272n)
        HotName3Count = Marshal.ReadInt64(builtinPerfBuf + 280n)
        ShapeAllocBuiltin = Marshal.ReadInt64(nativeint shapeAllocBuiltinAddr)
        ShapeAllocCatchup = Marshal.ReadInt64(nativeint shapeAllocCatchupAddr)
        ShapeAllocNamedNew = Marshal.ReadInt64(nativeint shapeAllocNamedNewAddr)
        ShapeAllocNamedOverflow = Marshal.ReadInt64(nativeint shapeAllocNamedOverflowAddr)
        ShapeAllocCompanionNew = Marshal.ReadInt64(nativeint shapeAllocCompanionNewAddr)
        ShapeAllocCompanionOverflow = Marshal.ReadInt64(nativeint shapeAllocCompanionOverflowAddr)
        ShapeAllocFunctionPrototype = Marshal.ReadInt64(nativeint shapeAllocFunctionPrototypeAddr)
        ShapeAllocPropFlags = Marshal.ReadInt64(nativeint shapeAllocPropFlagsAddr)
        ShapeAllocDefinePropertyFlags = Marshal.ReadInt64(nativeint shapeAllocDefinePropertyFlagsAddr)
        ShapeAllocPreventExtensions = Marshal.ReadInt64(nativeint shapeAllocPreventExtensionsAddr)
        FlagHotName0Bits = Marshal.ReadInt64(nativeint flagHotName0BitsAddr)
        FlagHotName0Count = Marshal.ReadInt64(nativeint flagHotName0CountAddr)
        FlagHotName0FtIdx = Marshal.ReadInt64(nativeint flagHotName0FtIdxAddr)
        FlagHotName1Bits = Marshal.ReadInt64(nativeint flagHotName1BitsAddr)
        FlagHotName1Count = Marshal.ReadInt64(nativeint flagHotName1CountAddr)
        FlagHotName1FtIdx = Marshal.ReadInt64(nativeint flagHotName1FtIdxAddr)
        FlagHotName2Bits = Marshal.ReadInt64(nativeint flagHotName2BitsAddr)
        FlagHotName2Count = Marshal.ReadInt64(nativeint flagHotName2CountAddr)
        FlagHotName2FtIdx = Marshal.ReadInt64(nativeint flagHotName2FtIdxAddr)
        FlagHotName3Bits = Marshal.ReadInt64(nativeint flagHotName3BitsAddr)
        FlagHotName3Count = Marshal.ReadInt64(nativeint flagHotName3CountAddr)
        FlagHotName3FtIdx = Marshal.ReadInt64(nativeint flagHotName3FtIdxAddr)
        ObjSetPropComputed = Marshal.ReadInt64(nativeint objSetPropComputedAddr)
        IcSlowOwnShapeHit = Marshal.ReadInt64(nativeint icSlowOwnShapeHitAddr)
        IcSlowOwnDynHit = Marshal.ReadInt64(nativeint icSlowOwnDynHitAddr)
        IcSlowProtoShapeHit = Marshal.ReadInt64(nativeint icSlowProtoShapeHitAddr)
        IcSlowProtoDynHit = Marshal.ReadInt64(nativeint icSlowProtoDynHitAddr)
        IcSlowAccessorHit = Marshal.ReadInt64(nativeint icSlowAccessorHitAddr)
        IcSlowMissing = Marshal.ReadInt64(nativeint icSlowMissingAddr)
        IcSlowNonOrdinary = Marshal.ReadInt64(nativeint icSlowNonOrdinaryAddr)
        DynMapGet = Marshal.ReadInt64(nativeint dynMapGetAddr)
        DynMapGetWithMap = Marshal.ReadInt64(nativeint dynMapGetWithMapAddr)
        DynMapGetNoMap = Marshal.ReadInt64(nativeint dynMapGetNoMapAddr)
        DynMapGetHit = Marshal.ReadInt64(nativeint dynMapGetHitAddr)
        DynMapGetProbes = Marshal.ReadInt64(nativeint dynMapGetProbesAddr)
        DynMapSet = Marshal.ReadInt64(nativeint dynMapSetAddr)
        DynMapSetCreated = Marshal.ReadInt64(nativeint dynMapSetCreatedAddr)
        DynMapSetUpdate = Marshal.ReadInt64(nativeint dynMapSetUpdateAddr)
        DynMapSetInsert = Marshal.ReadInt64(nativeint dynMapSetInsertAddr)
        DynMapSetGrow = Marshal.ReadInt64(nativeint dynMapSetGrowAddr)
        DynMapSetProbes = Marshal.ReadInt64(nativeint dynMapSetProbesAddr)
        DataViewGetUint8Fast = Marshal.ReadInt64(nativeint dataViewGetUint8FastAddr)
        DataViewGetUint8Slow = Marshal.ReadInt64(nativeint dataViewGetUint8SlowAddr)
        DataViewGetUint8MissThis = Marshal.ReadInt64(nativeint dataViewGetUint8MissThisAddr)
        DataViewGetUint8MissViewSlots = Marshal.ReadInt64(nativeint dataViewGetUint8MissViewSlotsAddr)
        DataViewGetUint8MissBuffer = Marshal.ReadInt64(nativeint dataViewGetUint8MissBufferAddr)
        DataViewGetUint8MissBufferSlots = Marshal.ReadInt64(nativeint dataViewGetUint8MissBufferSlotsAddr)
        DataViewGetUint8MissData = Marshal.ReadInt64(nativeint dataViewGetUint8MissDataAddr)
        DataViewGetUint8MissBounds = Marshal.ReadInt64(nativeint dataViewGetUint8MissBoundsAddr)
        DataViewGetUint8LastBase = Marshal.ReadInt64(nativeint dataViewGetUint8LastBaseAddr)
        DataViewGetUint8LastIndex = Marshal.ReadInt64(nativeint dataViewGetUint8LastIndexAddr)
        DataViewGetUint8LastByteIndex = Marshal.ReadInt64(nativeint dataViewGetUint8LastByteIndexAddr)
        DataViewGetUint8LastDataLength = Marshal.ReadInt64(nativeint dataViewGetUint8LastDataLengthAddr)
    }

// Shared property-name registry for hash-based call sites that need to recover
// the original static name without carrying a second semantic path.
let private propertyNameByHash = Dictionary<int64, string>()

let tryDecodeTaggedString (bits: int64) : string option =
    let v = int32 bits
    if not (isHeap v) || readHeapTagVal v <> HeapTag.String then
        None
    else
        let ptr = nativeint (heapAbsolute v)
        let header = Marshal.ReadInt32(ptr)
        let len = header >>> 8
        let chars = Array.zeroCreate<char> len
        for i = 0 to len - 1 do
            chars.[i] <- char (Marshal.ReadInt16(ptr + nativeint (4 + i * 2)))
        Some (System.String(chars))

// ============================================================================
// Compile-time helpers (F# code that runs during compilation, not runtime)
// These are acceptable because they run at compile time to set up IC data
// ============================================================================

/// Write a shape descriptor directly (compile-time only, single block)
/// Used during JS compilation to pre-register shapes for IC initialization
/// ObjectSize uses 32-bit layout: 4 + propCount * 4 (rounded up to 8)
/// Shape ID format: (counter << 8) | HeapTag, so table index is (shapeId >> 8)
/// For shapes with more than MaxPropsPerBlock properties, use the multi-block path in syncShapeTable.
let writeShapeDescriptor (shapeTableBase: int64) (shapeId: int64) (props: (int64 * int * int32 * int32) list) (flags: int32) (slotCount: int) =
    let tableIndex = shapeId >>> 8  // Extract counter from packed ID
    let descAddr = nativeint (shapeTableBase + tableIndex * int64 ShapeDescriptorSize)
    let propCount = List.length props
    let shapeHeaderSize = nativeint (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = Marshal.SizeOf<PropDescriptor>()
    let nameHashOffset = nativeint (int (Marshal.OffsetOf<PropDescriptor>("NameHash")))
    let slotIndexOffset = nativeint (int (Marshal.OffsetOf<PropDescriptor>("SlotIndex")))
    let nameStrOffset = nativeint (int (Marshal.OffsetOf<PropDescriptor>("NameStr")))
    let nameSymbolOffset = nativeint (int (Marshal.OffsetOf<PropDescriptor>("NameSymbol")))

    // Write header
    Marshal.WriteInt32(descAddr, propCount)
    // Object size includes the engine-private hidden-storage reference slot.
    let rawSize = Js.Object.JsObject.objectSize slotCount
    let objSize = (rawSize + 7) &&& ~~~7
    Marshal.WriteInt32(descAddr + 4n, objSize)
    Marshal.WriteInt32(descAddr + 8n, flags)     // Flags (bit 0 = HAS_PROTO)
    Marshal.WriteInt32(descAddr + 12n, 0)        // ValidityCellIdx (none initially)

    // Write property descriptors (hash, slotIndex in low 16 bits, nameStr tagged value)
    props |> List.iteri (fun i (nameHash, slotIndex, nameStr, nameSymbol) ->
        let propDescAddr = descAddr + shapeHeaderSize + nativeint (i * propDescSize)
        Marshal.WriteInt64(propDescAddr + nameHashOffset, nameHash)
        Marshal.WriteInt32(propDescAddr + slotIndexOffset, slotIndex)  // flags=0 in upper bits (default)
        Marshal.WriteInt32(propDescAddr + nameStrOffset, nameStr)
        Marshal.WriteInt32(propDescAddr + nameSymbolOffset, nameSymbol)
    )

/// Write IC data directly (compile-time only)
/// Used during JS compilation to initialize IC slots
/// ByteOffset: 8-byte header + slotIndex * 4 (32-bit slots)
let writeICData (icAddr: int64) (shapeId: int64) (slotIndex: int) =
    let addrPtr = nativeint icAddr
    Marshal.WriteInt64(addrPtr, shapeId)
    Marshal.WriteInt32(addrPtr + 8n, 8 + slotIndex * 4)  // 8-byte header, 32-bit slots

// ============================================================================
// IC Slow Path Builtin
// Defined as QuoteLang quotation, compiled to native code
// ============================================================================

/// Property name hash function (FNV-1a style)
let hashPropertyName (name: string) : int64 =
    let mutable hash = 0xcbf29ce484222325UL  // FNV offset basis
    for c in name do
        hash <- hash ^^^ uint64 c
        hash <- hash * 0x100000001b3UL  // FNV prime
    let hash = int64 hash
    propertyNameByHash.[hash] <- name
    hash

let tryGetPropertyNameByHash (hash: int64) : string option =
    match propertyNameByHash.TryGetValue hash with
    | true, name -> Some name
    | _ -> None

/// Forward stub: the per-object dynamic-map lookup. Declared here (before
/// ic_slow_get) so the named-read slow path can fall back to the dynamic map.
let objDynMapGet (obj: int64) (nameStr: int64) : int64 = builtinStub "objDynMapGet"
let objDynMapGetFlags (obj: int64) (nameStr: int64) : int64 = builtinStub "objDynMapGetFlags"
let objGetShapeOwn (startAbs: int64) (nameHash: int64) (receiver: int64) (nameStr: int64) : int64 = builtinStub "objGetShapeOwn"
let objSetNamedObjectProp (obj: int64) (nameStr: int64) (value: int64) : int64 = builtinStub "objSetNamedObjectProp"
let obj_create (proto: int64) : int64 = builtinStub "obj_create"
let obj_create_default (dummy: int64) : int64 = builtinStub "obj_create_default"

/// Create the IC slow path builtin using struct/array accessors
/// This scans shape descriptors to find property, updates IC, returns value
/// Parameters: obj, propHash, icDataAddr
/// ctxAddr is baked in as a constant
/// Object layout: [shape:4][slot0:4][slot1:4]... (32-bit compressed slots)
let createICSlowPathBuiltin (ctxAddr: int64) : Builtin =
    // Pre-compute field offsets for use in quotation
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let flagsOffset = int64 (Marshal.OffsetOf<ShapeHeader>("Flags"))
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let descNameSymbolOffset1 = int64 (Marshal.OffsetOf<PropDescriptor>("NameSymbol"))
    // ICDataAllocator uses PolyICData layout even for monomorphic IC
    // Entry0.ShapeId is at offset 8, Entry0.ByteOffset is at offset 16, Entry0.ProtoValidity is at offset 20
    let icShapeIdOffset = 8L  // PolyICData.Entry0.ShapeId
    let icByteOffsetOffset = 16L  // PolyICData.Entry0.ByteOffset
    let icProtoValidityOffset = 20L  // PolyICData.Entry0.ProtoValidity
    let icReceiverProtoOffset = 24L  // MonoIC inherited-hit receiver [[Prototype]] guard
    let icEntryCountOffset = 0L
    let icStateOffset = 4L
    let icEntry0Offset = 8L
    let icEntrySize = 16L
    let shapeDescSize = int64 ShapeDescriptorSize
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let validityCellIdxFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("ValidityCellIdx"))
    let validityCellBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ValidityCellBase"))
    let nextValidityCellOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NextValidityCell"))
    let propertyLookupFoundOffsetIC = int64 (Marshal.OffsetOf<RuntimeContext>("PropertyLookupFound"))
    let icDataBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ICDataBase"))
    let icSlotCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ICSlotCount"))
    let icDataSlotSize = int64 ICDataSlotSize

    let functionProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("FunctionProtoAddr"))
    let stringProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("StringProtoAddr"))
    let numberProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NumberProtoAddr"))
    let booleanProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("BooleanProtoAddr"))
    let arrayProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ArrayProtoAddr"))
    let regexpProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RegExpProtoAddr"))
    let lengthHash = hashPropertyName "length"
    let protoNameHash = hashPropertyName "__proto__"
    let prototypeHash = hashPropertyName "prototype"
    let nameHash = hashPropertyName "name"
    let objectProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ObjectProtoAddr"))
    let allocPtrOffset1 = 0L  // ContextOffsets.AllocPtr
    let protoBaseShapeId1 = int64 (Js.Object.Shape.registry.ProtoBaseShape.Id)
    let protoCtorShapeId1 = int64 (Js.Object.Shape.registry.ProtoCtorShape.Id)
    let funcProtoCompShapeId1 = int64 (Js.Object.Shape.registry.FuncProtoCompanionShape.Id)
    let companionSlots1 = int64 Js.Object.JsObject.MAX_SLOTS
    let companionObjSize1 = (8L + companionSlots1 * 4L + 7L) &&& ~~~7L
    let icSlowCounterAddr = builtinPerfAddr 0
    let perfEnabledAddr = builtinPerfEnabledAddr
    let icSlowOwnShapeHitCounterAddr = icSlowOwnShapeHitAddr
    let icSlowOwnDynHitCounterAddr = icSlowOwnDynHitAddr
    let icSlowProtoShapeHitCounterAddr = icSlowProtoShapeHitAddr
    let icSlowProtoDynHitCounterAddr = icSlowProtoDynHitAddr
    let icSlowAccessorHitCounterAddr = icSlowAccessorHitAddr
    let icSlowMissingCounterAddr = icSlowMissingAddr
    let icSlowNonOrdinaryCounterAddr = icSlowNonOrdinaryAddr
    let stringPrimitiveProtoGuardId = ICGuardSentinel.StringPrimitivePrototype
    let ownDynMapICGuardId = ICGuardSentinel.OwnDynMapEntry
    let functionPrototypeICGuardId = ICGuardSentinel.FunctionPrototype
    let dynMapGetLastPairIndexCounterAddr = dynMapGetLastPairIndexAddr
    let dynMapTag = Js.QuoteLang.TypedPtr.Offsets.DynMapTag

    let maxPB = int64 MaxPropsPerBlock  // max properties per block before link
    let accessorGetterFnOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorGetterFn"))
    let accessorThisObjOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorThisObj"))
    let proxyTargetOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ProxyTarget"))
    let proxyPropKeyOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ProxyPropKey"))
    let proxyReceiverOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ProxyReceiver"))
    let shapeCountOffset1 = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeCount"))
    let objectSizeFieldOffset1 = int64 (Marshal.OffsetOf<ShapeHeader>("ObjectSize"))
    let descNameStrOffset1 = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let icNameStrOffset = int64 ICDataNameStrOffset
    // Runtime transition-cache entries used to live in the tail of the 4KB shape block.
    // Now that descriptors can legitimately use the full block via overflow links, that
    // cache overlaps real property descriptors on large shapes and corrupts them. Disable
    // the runtime cache; shape sharing still works through the descriptor chain itself.
    let transitionAreaOffsetL1 = int64 (ShapeDescriptorSize - 16)
    let maxTransitionsL1 = 0L
    let maxPropsForTransCacheL1 = -1L

    let quot = <@
        fun (obj: int64) (propHash: int64) (icDataAddr: int64) ->
            if load64i perfEnabledAddr <> 0L then
                store64i icSlowCounterAddr (load64i icSlowCounterAddr + 1L) |> ignore
            let bumpCounter (counterAddr: int64) =
                if load64i perfEnabledAddr <> 0L then
                    store64i counterAddr (load64i counterAddr + 1L) |> ignore
            let objTag = obj &&& 7L
            let icDataBase = load64i(ctxAddr + icDataBaseOffset)
            let icSlotCount = load64i(ctxAddr + icSlotCountOffset)
            let icDataEnd = icDataBase + icSlotCount * icDataSlotSize
            let icAddrOk = if icDataAddr >= icDataBase && (icDataAddr + icDataSlotSize) <= icDataEnd then 1L else 0L

            let cacheOwnData (shapeId: int64) (byteOffset: int64) =
                if icAddrOk <> 0L then
                    let mutable entryCount = int64 (load32i(icDataAddr + icEntryCountOffset))
                    if entryCount < 0L || entryCount > 4L then entryCount <- 0L

                    let mutable foundIndex = -1L
                    let mutable scanIndex = 0L
                    while scanIndex < entryCount && foundIndex < 0L do
                        let scanAddr = icDataAddr + icEntry0Offset + scanIndex * icEntrySize
                        if load64i scanAddr = shapeId then
                            foundIndex <- scanIndex
                        scanIndex <- scanIndex + 1L

                    if foundIndex <> 0L then
                        let mutable shiftIndex =
                            if foundIndex > 0L then foundIndex
                            elif entryCount < 4L then entryCount
                            else 3L
                        while shiftIndex > 0L do
                            let dst = icDataAddr + icEntry0Offset + shiftIndex * icEntrySize
                            let src = icDataAddr + icEntry0Offset + (shiftIndex - 1L) * icEntrySize
                            store64i dst (load64i src) |> ignore
                            store32i(dst + 8L) (load32i(src + 8L)) |> ignore
                            store32i(dst + 12L) (load32i(src + 12L)) |> ignore
                            shiftIndex <- shiftIndex - 1L
                        if foundIndex < 0L && entryCount < 4L then
                            entryCount <- entryCount + 1L
                            store32i(icDataAddr + icEntryCountOffset) (int32 entryCount) |> ignore

                    let entry0 = icDataAddr + icEntry0Offset
                    store64i entry0 shapeId |> ignore
                    store32i(entry0 + 8L) (int32 byteOffset) |> ignore
                    store32i(entry0 + 12L) 0 |> ignore
                    let state =
                        if entryCount <= 0L then 0L
                        elif entryCount = 1L then 1L
                        elif entryCount < 4L then 2L
                        else 3L
                    store32i(icDataAddr + icStateOffset) (int32 state) |> ignore

            let canonicalizeOwnDynMapKey (objAbs: int64) (pairIndex: int64) (keyStr: int64) =
                if pairIndex >= 0L && keyStr <> 0L then
                    let objHdr = ptr<JsObjectHeader> objAbs
                    let mapRef = int64 ((JsObject.dynMapSlot objHdr .*-> fun s -> s.Value) |> deref)
                    if mapRef <> 0L && (mapRef &&& 7L) = 0L then
                        let mapHdr = heapPtr<JsDynMapHeader> mapRef
                        let mapTag = int64 (((mapHdr .*-> fun h -> h.Packed) |> deref) &&& 0xFFu)
                        if mapTag = dynMapTag then
                            let cap = (int64 ((mapHdr .*-> fun h -> h.CapacitySmi) |> deref)) >>> 3
                            if pairIndex < cap * 2L then
                                let buckets = Arr.open_ ((mapHdr .*-> fun h -> h.Buckets) |> deref)
                                writeBarrier (ptr<JsArrayHeader> buckets) keyStr
                                Arr.set buckets pairIndex (int32 keyStr)

            let cacheOwnDynMap (shapeId: int64) (pairIndex: int64) (keyStr: int64) =
                if icAddrOk <> 0L && pairIndex >= 0L && keyStr <> 0L then
                    let packedShapeId = (shapeId &&& 0xFFFFFFFFL) ||| ((keyStr &&& 0xFFFFFFFFL) <<< 32)
                    let mutable entryCount = int64 (load32i(icDataAddr + icEntryCountOffset))
                    if entryCount < 0L || entryCount > 4L then entryCount <- 0L

                    let mutable foundIndex = -1L
                    let mutable scanIndex = 0L
                    let cachedKey = packedShapeId >>> 32
                    while scanIndex < entryCount && foundIndex < 0L do
                        let scanAddr = icDataAddr + icEntry0Offset + scanIndex * icEntrySize
                        let scanPacked = load64i scanAddr
                        let scanPairIndex = int64 (load32i(scanAddr + 8L))
                        let scanProto = int64 (load32i(scanAddr + 12L))
                        if scanProto = ownDynMapICGuardId && (scanPacked >>> 32) = cachedKey && scanPairIndex = pairIndex then
                            foundIndex <- scanIndex
                        scanIndex <- scanIndex + 1L

                    if foundIndex <> 0L then
                        let mutable shiftIndex =
                            if foundIndex > 0L then foundIndex
                            elif entryCount < 4L then entryCount
                            else 3L
                        while shiftIndex > 0L do
                            let dst = icDataAddr + icEntry0Offset + shiftIndex * icEntrySize
                            let src = icDataAddr + icEntry0Offset + (shiftIndex - 1L) * icEntrySize
                            store64i dst (load64i src) |> ignore
                            store32i(dst + 8L) (load32i(src + 8L)) |> ignore
                            store32i(dst + 12L) (load32i(src + 12L)) |> ignore
                            shiftIndex <- shiftIndex - 1L
                        if foundIndex < 0L && entryCount < 4L then
                            entryCount <- entryCount + 1L
                            store32i(icDataAddr + icEntryCountOffset) (int32 entryCount) |> ignore

                    let entry0 = icDataAddr + icEntry0Offset
                    store64i entry0 packedShapeId |> ignore
                    store32i(entry0 + 8L) (int32 pairIndex) |> ignore
                    store32i(entry0 + 12L) (int32 ownDynMapICGuardId) |> ignore
                    let state =
                        if entryCount <= 0L then 0L
                        elif entryCount = 1L then 1L
                        elif entryCount < 4L then 2L
                        else 3L
                    store32i(icDataAddr + icStateOffset) (int32 state) |> ignore

            let cacheEntry0 (shapeId: int64) (byteOrValue: int64) (protoValidity: int64) (receiverProto: int64) =
                if icAddrOk <> 0L then
                    store32i(icDataAddr + icEntryCountOffset) 1 |> ignore
                    store32i(icDataAddr + icStateOffset) 1 |> ignore
                    store64i(icDataAddr + icShapeIdOffset) shapeId |> ignore
                    store32i(icDataAddr + icByteOffsetOffset) (int32 byteOrValue) |> ignore
                    store32i(icDataAddr + icProtoValidityOffset) (int32 protoValidity) |> ignore
                    store32i(icDataAddr + icReceiverProtoOffset) (int32 receiverProto) |> ignore

            // Phase 1: Determine prototype offset or early result
            // protoOff >= 0 means scan the prototype at that context offset
            // protoOff = -1 means use earlyResult directly
            // protoOff = -2 means fall through to own-property scan below
            let mutable protoOff = -2L
            let mutable protoCacheGuardId = 0L
            let mutable earlyResult = 3L

            if objTag <> 0L then
                bumpCounter icSlowNonOrdinaryCounterAddr
                // Non-heap value: dispatch to prototype by tag
                if objTag = 1L then protoOff <- numberProtoOffset      // Smi → Number
                elif objTag = 4L || objTag = 5L then protoOff <- booleanProtoOffset  // Bool
                else protoOff <- -1L  // null/undefined/symbol → undefined
            else
                // Convert offset to absolute address for heap access
                let mutable ptr = obj + QMarkers.heapBase()
                let mutable headerWord = int64 (load32i ptr)
                let mutable tag = headerWord &&& 0xFFL
                // Follow forwarding pointers (tag=7) for relocated arrays
                while tag = 7L do
                    let fwd = int64 (load32i(ptr + 4L))
                    ptr <- fwd + QMarkers.heapBase()
                    headerWord <- int64 (load32i ptr)
                    tag <- headerWord &&& 0xFFL
                if tag = 4L then
                    bumpCounter icSlowNonOrdinaryCounterAddr
                    // Array: check for .length intrinsic, then Array.prototype
                    if propHash = lengthHash then
                        // Array header is packed: [tag:16|length:16] at offset 0.
                        let arrLen = (int64 (load32i ptr)) >>> 16
                        earlyResult <- (arrLen <<< 3) ||| 1L    // encode as Smi
                        protoOff <- -1L
                    elif propHash = protoNameHash then
                        // __proto__ on array → return ArrayProtoAddr
                        earlyResult <- load64i(ctxAddr + arrayProtoOffset)
                        protoOff <- -1L
                    else
                        // Array expando companion lookup: companion object pointer at +4
                        let companionRaw = int64 (load32i(ptr + 4L))
                        let mutable found = 0L
                        if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then
                            let compAbs = companionRaw + QMarkers.heapBase()
                            let shapeId = int64 (load32i(compAbs + 4L))
                            let tableIdx = shapeId >>> 8
                            let shapeTableBase2 = load64i(ctxAddr + shapeTableOffset)
                            let descAddr = shapeTableBase2 + tableIdx * shapeDescSize
                            let propCount = int64 (load32i(descAddr + propCountOffset))
                            let mutable blk = descAddr
                            let mutable bj = 0L
                            let mutable ci = 0L
                            while ci < propCount && found = 0L do
                                if bj >= maxPB then
                                    blk <- load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                                    bj <- 0L
                                let d = blk + shapeHeaderSize + bj * propDescSize
                                if load64i(d + descNameHashOffset) = propHash then
                                    let si = (int64 (load32i(d + descSlotIndexOffset))) &&& 0xFFFFL
                                    let v = int64 (load32i(int64 (load32i(compAbs + 8L)) + QMarkers.heapBase() + 4L + si * 4L))
                                    earlyResult <- if v = 7L then 3L else v
                                    found <- 1L
                                else
                                    bj <- bj + 1L
                                    ci <- ci + 1L
                        if found = 1L then protoOff <- -1L else protoOff <- arrayProtoOffset
                elif tag = 3L then
                    bumpCounter icSlowNonOrdinaryCounterAddr
                    let propNameStr = int64 (load32i(icDataAddr + icNameStrOffset))
                    if propNameStr <> 0L then
                        earlyResult <- obj_get_by_name obj propNameStr
                        if icAddrOk <> 0L then
                            let heapBaseF = load64i(ctxAddr + heapBaseOffset)
                            let mutable fnAbs = obj + heapBaseF
                            let mutable fnTag = int64 (load32i fnAbs) &&& 0xFFL
                            while fnTag = 7L do
                                let fwd = int64 (load32i(fnAbs + 4L))
                                fnAbs <- fwd + heapBaseF
                                fnTag <- int64 (load32i fnAbs) &&& 0xFFL
                            if fnTag = 3L then
                                let mutable companionRaw = int64 (load32i(fnAbs + 8L))
                                let mutable hasHeapCompanion = 0L
                                if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then
                                    let mutable compAbs = companionRaw + heapBaseF
                                    let mutable compTag = int64 (load32i compAbs) &&& 0xFFL
                                    while compTag = 7L do
                                        companionRaw <- int64 (load32i(compAbs + 4L))
                                        store32i(fnAbs + 8L) (int32 companionRaw) |> ignore
                                        compAbs <- companionRaw + heapBaseF
                                        compTag <- int64 (load32i compAbs) &&& 0xFFL
                                    if compTag = 2L then
                                        hasHeapCompanion <- 1L
                                        let compShapeId = int64 (load32i(compAbs + 4L))
                                        let compTableIdx = compShapeId >>> 8
                                        let compShapeTable = load64i(ctxAddr + shapeTableOffset)
                                        let compDescAddr = compShapeTable + compTableIdx * shapeDescSize
                                        let compPropCount = int64 (load32i(compDescAddr + propCountOffset))
                                        let mutable compBlk = compDescAddr
                                        let mutable compBj = 0L
                                        let mutable compI = 0L
                                        let mutable cacheByteOff = -1L
                                        while compI < compPropCount && cacheByteOff < 0L do
                                            if compBj >= maxPB then
                                                compBlk <- load64i(compBlk + shapeHeaderSize + maxPB * propDescSize)
                                                compBj <- 0L
                                            let desc = compBlk + shapeHeaderSize + compBj * propDescSize
                                            if load64i(desc + descNameHashOffset) = propHash then
                                                let rawSI = int64 (load32i(desc + descSlotIndexOffset))
                                                let si = rawSI &&& 0xFFFFL
                                                let propFlags = (rawSI >>> 16) &&& 0xFFL
                                                let slotValue = int64 (load32i(int64 (load32i(compAbs + 8L)) + heapBaseF + 4L + si * 4L))
                                                if slotValue <> 7L && (propFlags &&& 8L) = 0L then
                                                    cacheByteOff <- 8L + si * 4L
                                            compBj <- compBj + 1L
                                            compI <- compI + 1L
                                        if cacheByteOff >= 0L then
                                            cacheEntry0 compShapeId cacheByteOff 0L 0L
                                if hasHeapCompanion = 0L
                                   && propHash <> prototypeHash
                                   && propHash <> protoNameHash
                                   && propHash <> nameHash
                                   && earlyResult <> 7L
                                   && load64i(ctxAddr + propertyLookupFoundOffsetIC) <> 0L then
                                    let fnProtoRaw = load64i(ctxAddr + functionProtoOffset)
                                    if fnProtoRaw <> 0L && (fnProtoRaw &&& 7L) = 0L then
                                        let mutable fnProtoAbs = fnProtoRaw + heapBaseF
                                        let mutable fnProtoTag = int64 (load32i fnProtoAbs) &&& 0xFFL
                                        while fnProtoTag = 7L do
                                            let fwd = int64 (load32i(fnProtoAbs + 4L))
                                            fnProtoAbs <- fwd + heapBaseF
                                            fnProtoTag <- int64 (load32i fnProtoAbs) &&& 0xFFL
                                        if fnProtoTag = 2L then
                                            let fnProtoShapeId = int64 (load32i(fnProtoAbs + 4L))
                                            let fnProtoDescAddr = load64i(ctxAddr + shapeTableOffset) + (fnProtoShapeId >>> 8) * shapeDescSize
                                            let protoOwn = objGetShapeOwn fnProtoAbs propHash obj propNameStr
                                            if load64i(ctxAddr + propertyLookupFoundOffsetIC) <> 0L
                                               && protoOwn <> 7L
                                               && protoOwn = earlyResult then
                                                let mutable cellIdx = int64 (load32i(fnProtoDescAddr + validityCellIdxFieldOffset))
                                                let vcBase = load64i(ctxAddr + validityCellBaseOffset)
                                                let cellVal =
                                                    if cellIdx > 0L then int64 (load32i(vcBase + cellIdx))
                                                    else 0L
                                                if cellVal <= 0L then
                                                    cellIdx <- load64i(ctxAddr + nextValidityCellOffset)
                                                    store64i(ctxAddr + nextValidityCellOffset) (cellIdx + 4L) |> ignore
                                                    store32i(vcBase + cellIdx) 1 |> ignore
                                                    store32i(fnProtoDescAddr + validityCellIdxFieldOffset) (int32 cellIdx) |> ignore
                                                bumpCounter icSlowProtoShapeHitCounterAddr
                                                cacheEntry0 functionPrototypeICGuardId protoOwn cellIdx 0L
                            protoOff <- -1L
                    else
                        protoOff <- functionProtoOffset
                elif tag = 1L then
                    bumpCounter icSlowNonOrdinaryCounterAddr
                    // String: check for .length intrinsic, then String.prototype
                    if propHash = lengthHash then
                        let strLen = headerWord >>> 8
                        earlyResult <- (strLen <<< 3) ||| 1L
                        protoOff <- -1L
                    else
                        protoCacheGuardId <- stringPrimitiveProtoGuardId
                        protoOff <- stringProtoOffset
                elif tag = 0L then
                    bumpCounter icSlowNonOrdinaryCounterAddr
                    protoOff <- numberProtoOffset  // HeapNumber
                elif tag = 6L then
                    bumpCounter icSlowNonOrdinaryCounterAddr
                    let propNameStr = int64 (load32i(icDataAddr + icNameStrOffset))
                    if propNameStr <> 0L then
                        earlyResult <- obj_get_by_name obj propNameStr
                        protoOff <- -1L
                    elif propHash = protoNameHash then
                        // __proto__ on RegExp -> return RegExpProto directly when
                        // the IC slot has no name string to delegate through.
                        earlyResult <- load64i(ctxAddr + regexpProtoOffset)
                        protoOff <- -1L
                    else
                        protoOff <- regexpProtoOffset  // RegExp

            // Phase 2: Scan prototype chain if needed (walks full chain)
            if protoOff >= 0L then
                let protoRaw = load64i(ctxAddr + protoOff)
                if protoRaw <> 0L then
                    let heapBaseP = load64i(ctxAddr + heapBaseOffset)
                    let stBaseP = load64i(ctxAddr + shapeTableOffset)
                    // Walk prototype chain iteratively
                    let mutable chainResult = 3L
                    let mutable chainFound = 0L
                    let mutable curProtoAbs = protoRaw + heapBaseP
                    let mutable chainWalking = 1L
                    while chainWalking > 0L do
                        // Follow forwarding pointers
                        let mutable curFwdH = int64 (load32i curProtoAbs) &&& 0xFFL
                        while curFwdH = 7L do
                            let curFwd = int64 (load32i(curProtoAbs + 4L))
                            curProtoAbs <- curFwd + heapBaseP
                            curFwdH <- int64 (load32i curProtoAbs) &&& 0xFFL
                        let curShapeId = int64 (load32i(curProtoAbs + 4L))
                        let curTableIdx = curShapeId >>> 8
                        let curDescAddr = stBaseP + curTableIdx * shapeDescSize
                        let curPropCount = int64 (load32i(curDescAddr + propCountOffset))
                        // Scan this proto's properties
                        let mutable pFound = -1L
                        let mutable pfIsGetter = 0L
                        let mutable pb = curDescAddr
                        let mutable pj = 0L
                        let mutable pi = 0L
                        while pi < curPropCount && pFound < 0L do
                            if pj >= maxPB then
                                pb <- load64i(pb + shapeHeaderSize + maxPB * propDescSize)
                                pj <- 0L
                            let d = pb + shapeHeaderSize + pj * propDescSize
                            if load64i(d + descNameHashOffset) = propHash then
                                let rawSI = int64 (load32i(d + descSlotIndexOffset))
                                let si = rawSI &&& 0xFFFFL
                                let pFlags = (rawSI >>> 16) &&& 0xFFL
                                pFound <- int64 (load32i(int64 (load32i(curProtoAbs + 8L)) + QMarkers.heapBase() + 4L + si * 4L))
                                if (pFlags &&& 8L) <> 0L then
                                    pfIsGetter <- 1L
                            else
                                pj <- pj + 1L
                                pi <- pi + 1L
                        if pFound >= 0L then
                            if pfIsGetter <> 0L then
                                bumpCounter icSlowAccessorHitCounterAddr
                                store64i(ctxAddr + accessorGetterFnOffset) pFound |> ignore
                                store64i(ctxAddr + accessorThisObjOffset) obj |> ignore
                                chainResult <- 0x7L
                                chainFound <- 1L
                            else
                                bumpCounter icSlowProtoShapeHitCounterAddr
                                chainResult <- pFound
                                chainFound <- 1L
                                if icAddrOk <> 0L && protoCacheGuardId <> 0L then
                                    let mutable cellIdx = int64 (load32i(curDescAddr + validityCellIdxFieldOffset))
                                    let vcBase = load64i(ctxAddr + validityCellBaseOffset)
                                    let cellVal =
                                        if cellIdx > 0L then int64 (load32i(vcBase + cellIdx))
                                        else 0L
                                    if cellVal <= 0L then
                                        cellIdx <- load64i(ctxAddr + nextValidityCellOffset)
                                        store64i(ctxAddr + nextValidityCellOffset) (cellIdx + 4L) |> ignore
                                        store32i(vcBase + cellIdx) 1 |> ignore
                                        store32i(curDescAddr + validityCellIdxFieldOffset) (int32 cellIdx) |> ignore
                                    cacheEntry0 protoCacheGuardId pFound cellIdx 0L
                            chainWalking <- 0L
                        else
                            // Check if this proto has __proto__ (HAS_PROTO flag)
                            let curFlags = int64 (load32i(curDescAddr + flagsOffset))
                            if (curFlags &&& 1L) <> 1L then
                                chainWalking <- 0L
                            else
                                let nextProtoRaw = int64 (load32i(int64 (load32i(curProtoAbs + 8L)) + QMarkers.heapBase() + 4L))
                                let signBit = nextProtoRaw &&& 0x80000000L
                                let nextPVal = if signBit > 0L then nextProtoRaw ||| 0xFFFFFFFF00000000L else nextProtoRaw
                                if (nextPVal &&& 7L) <> 0L || nextPVal = 0L then
                                    chainWalking <- 0L
                                else
                                    curProtoAbs <- nextPVal + heapBaseP
                    if chainFound = 0L then
                        bumpCounter icSlowMissingCounterAddr
                    chainResult
                else
                    bumpCounter icSlowMissingCounterAddr
                    3L
            elif protoOff = -1L then
                earlyResult
            else

            // Fallthrough: regular object (tag=2 Object, tag=4 Array, etc.) — own property scan
            let mutable ptr = obj + QMarkers.heapBase()
            // Follow forwarding pointers (tag=7) for relocated objects
            let mutable fwdHdr = int64 (load32i ptr) &&& 0xFFL
            while fwdHdr = 7L do
                let fwdAddr = int64 (load32i(ptr + 4L))
                ptr <- fwdAddr + QMarkers.heapBase()
                fwdHdr <- int64 (load32i ptr) &&& 0xFFL
            let shapeIdRaw = int64 (load32i(ptr + 4L))  // shapeId at offset 4 (after uniform header)

            // Shape table lookup
            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
            let tableIndex = shapeIdRaw >>> 8
            let shapeDescAddr = shapeTableBase + tableIndex * shapeDescSize

            // Intercept __proto__ GET: return slot 0 if HAS_PROTO
            let shapeFlags = int64 (load32i(shapeDescAddr + flagsOffset))
            let receiverProtoGuard =
                if (shapeFlags &&& 1L) = 1L then int64 (load32i(int64 (load32i(ptr + 8L)) + QMarkers.heapBase() + 4L)) else 0L
            if propHash = protoNameHash && (shapeFlags &&& 1L) = 1L then
                let protoVal = int64 (load32i(int64 (load32i(ptr + 8L)) + QMarkers.heapBase() + 4L))
                cacheOwnData shapeIdRaw 8L
                bumpCounter icSlowOwnShapeHitCounterAddr
                protoVal
            elif (shapeFlags &&& 2L) <> 0L then
                // PROXY object: dispatch to handler.get trap
                // Proxy slots: [0]=proto, [1]=target, [2]=handler, [3]=getTrap, [4]=setTrap, [5]=hasTrap
                let getTrap = int64 (load32i(ptr + 20L))  // slot 3
                if getTrap <> 3L && getTrap &&& 7L = 0L && getTrap <> 0L then
                    // getTrap is a function: store in context for trampoline
                    let target = int64 (load32i(ptr + 12L))  // slot 1
                    let handler = int64 (load32i(ptr + 16L))  // slot 2
                    // Read property name string from IC data at offset 72
                    let propNameStr = int64 (load32i(icDataAddr + icNameStrOffset))
                    store64i(ctxAddr + accessorGetterFnOffset) getTrap |> ignore
                    store64i(ctxAddr + accessorThisObjOffset) handler |> ignore
                    store64i(ctxAddr + proxyTargetOffset) target |> ignore
                    store64i(ctxAddr + proxyPropKeyOffset) propNameStr |> ignore
                    store64i(ctxAddr + proxyReceiverOffset) obj |> ignore
                    bumpCounter icSlowAccessorHitCounterAddr
                    0x7L  // accessor sentinel → triggers getter trampoline
                else
                    // No get trap: access property on target directly
                    bumpCounter icSlowMissingCounterAddr
                    3L  // undefined (simplified — full Reflect.get not implemented)
            else

            // Scan own property descriptors (iterative)
            let ownPropCount = int64 (load32i(shapeDescAddr + propCountOffset))
            let mutable ownFound = -1L
            let mutable ownByteOff = 0L
            let mutable ownIsGetter = 0L
            let mutable oblk = shapeDescAddr
            let mutable oIdx = 0L
            let mutable oJ = 0L
            while oIdx < ownPropCount && ownFound < 0L do
                if oJ >= maxPB then
                    oblk <- load64i(oblk + shapeHeaderSize + maxPB * propDescSize)
                    oJ <- 0L
                let da = oblk + shapeHeaderSize + oJ * propDescSize
                if load64i(da + descNameHashOffset) = propHash then
                    let rawSI = int64 (load32i(da + descSlotIndexOffset))
                    let si = rawSI &&& 0xFFFFL
                    let propFlags = (rawSI >>> 16) &&& 0xFFL
                    ownByteOff <- 8L + si * 4L
                    ownFound <- int64 (load32i(int64 (load32i(ptr + 8L)) + QMarkers.heapBase() + 4L + si * 4L))
                    if (propFlags &&& 8L) <> 0L then  // bit 3 = GETTER flag
                        ownIsGetter <- 1L
                else
                    oJ <- oJ + 1L
                    oIdx <- oIdx + 1L

            // Check for deleted property sentinel (tag 7 = Reserved2, used by delete operator)
            if ownFound = 7L && ownIsGetter = 0L then
                ownFound <- -1L  // treat deleted property as not found, fall through to prototype chain

            if ownFound >= 0L then
                if ownIsGetter <> 0L then
                    // Getter property: store fn+this in context, return sentinel
                    store64i(ctxAddr + accessorGetterFnOffset) ownFound |> ignore
                    store64i(ctxAddr + accessorThisObjOffset) obj |> ignore
                    // DON'T cache IC for getter properties
                    bumpCounter icSlowAccessorHitCounterAddr
                    0x7L  // accessor sentinel (tag 7, Reserved2)
                else
                    // Cache as own-property IC hit
                    cacheOwnData shapeIdRaw ownByteOff
                    bumpCounter icSlowOwnShapeHitCounterAddr
                    ownFound
            else
                // Own shape miss: named reads must also see the per-object dynamic
                // map (dynamic keys live there, not the shape). Not IC-cacheable.
                let icPropNameStr = int64 (load32i(icDataAddr + icNameStrOffset))
                let dynOwn = objDynMapGet obj icPropNameStr
                if load64i(ctxAddr + propertyLookupFoundOffsetIC) <> 0L then
                    let ownDynPairIndex = load64i dynMapGetLastPairIndexCounterAddr
                    canonicalizeOwnDynMapKey ptr ownDynPairIndex icPropNameStr
                    cacheOwnDynMap shapeIdRaw ownDynPairIndex icPropNameStr
                    bumpCounter icSlowOwnDynHitCounterAddr
                    dynOwn
                else
                // Walk prototype chain iteratively (N levels deep)
                let mutable protoResult = 3L  // undefined
                let mutable protoFound = 0L
                let mutable curDA = shapeDescAddr
                let mutable curAbs = ptr
                let mutable walking = 1L
                while walking > 0L do
                    let curFlags = int64 (load32i(curDA + flagsOffset))
                    if (curFlags &&& 1L) <> 1L then
                        walking <- 0L  // no HAS_PROTO
                    else
                        let rawP = int64 (load32i(int64 (load32i(curAbs + 8L)) + QMarkers.heapBase() + 4L))
                        let signBit = rawP &&& 0x80000000L
                        let pVal = if signBit > 0L then rawP ||| 0xFFFFFFFF00000000L else rawP
                        if (pVal &&& 7L) <> 0L || pVal = 0L then
                            walking <- 0L  // proto is null or not a heap pointer
                        else
                            let hb = load64i(ctxAddr + heapBaseOffset)
                            let mutable nextAbs = pVal + hb
                            // Follow forwarding pointers on prototype objects
                            let mutable prFwdH = int64 (load32i nextAbs) &&& 0xFFL
                            while prFwdH = 7L do
                                let prFwd = int64 (load32i(nextAbs + 4L))
                                nextAbs <- prFwd + hb
                                prFwdH <- int64 (load32i nextAbs) &&& 0xFFL
                            let nextSID = int64 (load32i(nextAbs + 4L))
                            let nextTI = nextSID >>> 8
                            let nextDescA = shapeTableBase + nextTI * shapeDescSize
                            let nextPC = int64 (load32i(nextDescA + propCountOffset))
                            // Scan this proto's properties (inner iterative loop)
                            let mutable pf = -1L
                            let mutable pfIsGetter = 0L
                            let mutable pb = nextDescA
                            let mutable pj = 0L
                            let mutable pi = 0L
                            while pi < nextPC && pf < 0L do
                                if pj >= maxPB then
                                    pb <- load64i(pb + shapeHeaderSize + maxPB * propDescSize)
                                    pj <- 0L
                                let pd = pb + shapeHeaderSize + pj * propDescSize
                                if load64i(pd + descNameHashOffset) = propHash then
                                    let rawSI2 = int64 (load32i(pd + descSlotIndexOffset))
                                    let si = rawSI2 &&& 0xFFFFL
                                    let pFlags = (rawSI2 >>> 16) &&& 0xFFL
                                    pf <- int64 (load32i(int64 (load32i(nextAbs + 8L)) + QMarkers.heapBase() + 4L + si * 4L))
                                    if (pFlags &&& 8L) <> 0L then  // bit 3 = GETTER flag
                                        pfIsGetter <- 1L
                                else
                                    pj <- pj + 1L
                                    pi <- pi + 1L
                            // Check for deleted property on prototype
                            if pf = 7L && pfIsGetter = 0L then
                                pf <- -1L  // treat as not found on this proto

                            if pf >= 0L then
                                if pfIsGetter <> 0L then
                                    // Getter on prototype: fn=pf, this=original obj
                                    store64i(ctxAddr + accessorGetterFnOffset) pf |> ignore
                                    store64i(ctxAddr + accessorThisObjOffset) obj |> ignore
                                    protoResult <- 0x7L  // accessor sentinel (tag 7, Reserved2)
                                    protoFound <- 1L
                                    bumpCounter icSlowAccessorHitCounterAddr
                                    walking <- 0L
                                else
                                    // Found on this proto — cache with validity cell
                                    let mutable cellIdx = int64 (load32i(nextDescA + validityCellIdxFieldOffset))
                                    let vcBase = load64i(ctxAddr + validityCellBaseOffset)
                                    let cellVal = int64 (load32i(vcBase + cellIdx))
                                    if cellVal <= 0L then
                                        cellIdx <- load64i(ctxAddr + nextValidityCellOffset)
                                        store64i(ctxAddr + nextValidityCellOffset) (cellIdx + 4L) |> ignore
                                        store32i(vcBase + cellIdx) 1 |> ignore
                                        store32i(nextDescA + validityCellIdxFieldOffset) (int32 cellIdx) |> ignore
                                    cacheEntry0 shapeIdRaw pf cellIdx receiverProtoGuard
                                    protoResult <- pf
                                    protoFound <- 1L
                                    bumpCounter icSlowProtoShapeHitCounterAddr
                                    walking <- 0L
                            else
                                // Not found in this proto's shape — check its dynamic map.
                                let dynP = objDynMapGet (nextAbs - hb) icPropNameStr
                                if load64i(ctxAddr + propertyLookupFoundOffsetIC) <> 0L then
                                    let mutable cellIdx = int64 (load32i(nextDescA + validityCellIdxFieldOffset))
                                    let vcBase = load64i(ctxAddr + validityCellBaseOffset)
                                    let cellVal =
                                        if cellIdx > 0L then int64 (load32i(vcBase + cellIdx))
                                        else 0L
                                    if cellVal <= 0L then
                                        cellIdx <- load64i(ctxAddr + nextValidityCellOffset)
                                        store64i(ctxAddr + nextValidityCellOffset) (cellIdx + 4L) |> ignore
                                        store32i(vcBase + cellIdx) 1 |> ignore
                                        store32i(nextDescA + validityCellIdxFieldOffset) (int32 cellIdx) |> ignore
                                    cacheEntry0 shapeIdRaw dynP cellIdx receiverProtoGuard
                                    protoResult <- dynP
                                    protoFound <- 1L
                                    bumpCounter icSlowProtoDynHitCounterAddr
                                    walking <- 0L
                                else
                                    // Advance to next proto level
                                    curAbs <- nextAbs
                                    curDA <- nextDescA
                if protoFound = 0L then
                    bumpCounter icSlowMissingCounterAddr
                protoResult
    @>
    defineBuiltin "ic_slow_get" quot.Raw

/// Populate a BaselineV4 named IC slot after the semantic setter path has run.
/// Only own, writable data properties are cacheable here; accessors, proxies,
/// inherited properties, and deleted slots remain on the semantic path.
let createICPopulateOwnDataBuiltin (ctxAddr: int64) : Builtin =
    let icDataSlotSize = int64 (Marshal.SizeOf<NamedICData>())
    let shapeDescSize = int64 ShapeDescriptorSize
    let maxPB = int64 MaxPropsPerBlock
    let proxyShapeFlag = 2L
    let accessorFlagsMask = 0x18L
    let flagsPresentMask = 0x80L
    let writableFlag = 0x1L
    let deletedSentinel = 7L
    let ownDynMapICGuardId = ICGuardSentinel.OwnDynMapEntry
    let dynMapTag = Js.QuoteLang.TypedPtr.Offsets.DynMapTag
    let quot = <@
        fun (obj: int64) (icDataAddr: int64) ->
            let ctx = ptr<RuntimeContext> ctxAddr
            let icDataBase = (ctx .*-> fun c -> c.ICDataBase) |> deref
            let icSlotCount = (ctx .*-> fun c -> c.ICSlotCount) |> deref
            let icDataEnd = icDataBase + icSlotCount * icDataSlotSize
            let icAddrOk =
                icDataBase <> 0L &&
                icDataAddr >= icDataBase &&
                icDataAddr + icDataSlotSize <= icDataEnd
            if not icAddrOk then
                0L
            else
                let normalizeHeapBits (bits: int64) =
                    if bits = 0L || (bits &&& 7L) <> 0L then bits
                    else
                        let mutable live = bits
                        let mutable hdr = heapPtr<JsObjectHeader> live
                        let mutable tag = int64 (JsObject.packed hdr &&& 0xFF)
                        while tag = 7L do
                            live <- int64 (JsObject.shapeId hdr)
                            hdr <- heapPtr<JsObjectHeader> live
                            tag <- int64 (JsObject.packed hdr &&& 0xFF)
                        live

                let liveObj = normalizeHeapBits obj
                if liveObj = 0L || (liveObj &&& 7L) <> 0L then
                    0L
                else
                    let objHdr = heapPtr<JsObjectHeader> liveObj
                    let objTag = int64 (JsObject.packed objHdr &&& 0xFF)
                    if objTag <> 2L then
                        0L
                    else
                        let shapeId = int64 (JsObject.shapeId objHdr)
                        let shapeTableBase = (ctx .*-> fun c -> c.ShapeTableBase) |> deref
                        let shapeHdr = Shape.header (shapeTableBase + (shapeId >>> 8) * shapeDescSize)
                        let shapeFlags = int64 ((Shape.flagsPtr shapeHdr) |> deref)
                        if (shapeFlags &&& proxyShapeFlag) <> 0L then
                            0L
                        else
                            let icData = ptr<NamedICData> icDataAddr
                            let propHash = (icData .*-> fun ic -> ic.PropHash) |> deref
                            let nameStr = int64 ((icData .*-> fun ic -> ic.NameStr) |> deref)
                            let propCount = int64 ((Shape.propCountPtr shapeHdr) |> deref)
                            let mutable blk = shapeHdr
                            let mutable bj = 0L
                            let mutable pi = 0L
                            let mutable found = 0L
                            let mutable cacheableSlot = -1L
                            while pi < propCount && found = 0L do
                                if bj >= maxPB then
                                    let nextBlk = (Shape.nextBlockPtr blk) |> deref
                                    if nextBlk = 0L then
                                        pi <- propCount
                                    else
                                        blk <- Shape.header nextBlk
                                        bj <- 0L
                                else
                                    let desc = Shape.propPtr blk bj
                                    if ((ShapeProp.nameHashPtr desc) |> deref) = propHash then
                                        found <- 1L
                                        let rawSlot = int64 ((ShapeProp.slotIndexPtr desc) |> deref)
                                        let slotIndex = rawSlot &&& 0xFFFFL
                                        let rawFlags = (rawSlot >>> 16) &&& 0xFFL
                                        let hasAccessor = (rawFlags &&& accessorFlagsMask) <> 0L
                                        let writable =
                                            (rawFlags &&& flagsPresentMask) = 0L ||
                                            (rawFlags &&& writableFlag) <> 0L
                                        let slot = JsObject.slotPtr objHdr slotIndex
                                        let slotValue = int64 (((slot .*-> fun s -> s.Value) |> deref))
                                        if slotValue <> deletedSentinel && not hasAccessor && writable then
                                            cacheableSlot <- slotIndex
                                    bj <- bj + 1L
                                    pi <- pi + 1L

                            let cacheOwnDynMapEntry () =
                                if nameStr = 0L then
                                    0L
                                else
                                    let mapRef = int64 ((JsObject.dynMapSlot objHdr .*-> fun s -> s.Value) |> deref)
                                    if mapRef = 0L || (mapRef &&& 7L) <> 0L then
                                        0L
                                    else
                                        let mapHdr = heapPtr<JsDynMapHeader> mapRef
                                        let mapTag = int64 (((mapHdr .*-> fun h -> h.Packed) |> deref) &&& 0xFFu)
                                        if mapTag <> dynMapTag then
                                            0L
                                        else
                                            let cap = (int64 ((mapHdr .*-> fun h -> h.CapacitySmi) |> deref)) >>> 3
                                            let bucketsAbs = Arr.open_ ((mapHdr .*-> fun h -> h.Buckets) |> deref)
                                            let s = Str.open_ (int32 nameStr)
                                            let n = Str.length s
                                            let mutable pairIndex = -1L
                                            let mutable bi = 0L
                                            while bi < cap && pairIndex < 0L do
                                                let candidatePair = bi * 2L
                                                let k = int64 (Arr.get bucketsAbs candidatePair)
                                                if k <> 0L then
                                                    let v = int64 (Arr.get bucketsAbs (candidatePair + 1L))
                                                    if v <> deletedSentinel then
                                                        let mutable eq = 0L
                                                        if k = nameStr then
                                                            eq <- 1L
                                                        elif (k &&& 7L) = 0L then
                                                            let sk = Str.open_ (int32 k)
                                                            if Str.length sk = n then
                                                                eq <- 1L
                                                                let mutable j = 0L
                                                                while j < n && eq = 1L do
                                                                    if Str.get sk j <> Str.get s j then eq <- 0L
                                                                    j <- j + 1L
                                                        if eq = 1L then
                                                            writeBarrier (ptr<JsArrayHeader> bucketsAbs) nameStr
                                                            Arr.set bucketsAbs candidatePair (int32 nameStr)
                                                            pairIndex <- candidatePair
                                                bi <- bi + 1L
                                            if pairIndex < 0L then
                                                0L
                                            else
                                                let mutable rawFlags = 7L
                                                let flagsRef = int64 ((mapHdr .*-> fun h -> h.Reserved1) |> deref)
                                                if flagsRef <> 0L && (flagsRef &&& 7L) = 0L then
                                                    let flagsAbs = Arr.open_ (int32 flagsRef)
                                                    let encoded = int64 (Arr.get flagsAbs (pairIndex / 2L))
                                                    if encoded <> 0L then
                                                        rawFlags <-
                                                            if (encoded &&& 7L) = 1L then (encoded >>> 3) &&& 0x7FL
                                                            else encoded &&& 0x7FL
                                                let flagsOk =
                                                    rawFlags = 7L ||
                                                    ((rawFlags &&& accessorFlagsMask) = 0L && (rawFlags &&& writableFlag) <> 0L)
                                                if not flagsOk then
                                                    0L
                                                else
                                                    let payload = icData .*-> fun ic -> ic.Payload
                                                    let entry0 = payload .*-> fun p -> p.Entry0
                                                    let packedShapeId = (shapeId &&& 0xFFFFFFFFL) ||| ((nameStr &&& 0xFFFFFFFFL) <<< 32)
                                                    (entry0 .*-> fun e -> e.ShapeId) *<- packedShapeId
                                                    (entry0 .*-> fun e -> e.ByteOffset) *<- int32 pairIndex
                                                    (entry0 .*-> fun e -> e.ProtoValidity) *<- int32 ownDynMapICGuardId
                                                    let receiverProtoGuard = (payload .*-> fun p -> p.Entry1) .*-> fun e -> e.ShapeId
                                                    receiverProtoGuard *<- 0L
                                                    1L

                            if cacheableSlot >= 0L then
                                let payload = icData .*-> fun ic -> ic.Payload
                                let entry0 = payload .*-> fun p -> p.Entry0
                                (entry0 .*-> fun e -> e.ShapeId) *<- shapeId
                                (entry0 .*-> fun e -> e.ByteOffset) *<- int32 (Offsets.ObjectSlots + cacheableSlot * Sizes.ObjectSlot)
                                (entry0 .*-> fun e -> e.ProtoValidity) *<- 0
                                let receiverProtoGuard = (payload .*-> fun p -> p.Entry1) .*-> fun e -> e.ShapeId
                                receiverProtoGuard *<- 0L
                                1L
                            elif found = 0L then
                                cacheOwnDynMapEntry()
                            else
                                0L
    @>
    defineLowLevelBuiltin "ic_populate_own_data" quot.Raw

/// Fast named-write IC hit for own dynamic-map data properties. The caller has
/// already selected an IC slot; this helper revalidates the receiver shape, map,
/// bucket key, and descriptor flags before storing.
let createICTrySetOwnDynMapBuiltin (ctxAddr: int64) : Builtin =
    let icDataSlotSize = int64 (Marshal.SizeOf<NamedICData>())
    let shapeDescSize = int64 ShapeDescriptorSize
    let proxyShapeFlag = 2L
    let accessorFlagsMask = 0x18L
    let writableFlag = 0x1L
    let deletedSentinel = 7L
    let ownDynMapICGuardId = ICGuardSentinel.OwnDynMapEntry
    let dynMapTag = Js.QuoteLang.TypedPtr.Offsets.DynMapTag
    let quot = <@
        fun (obj: int64) (icDataAddr: int64) (value: int64) ->
            let ctx = ptr<RuntimeContext> ctxAddr
            let icDataBase = (ctx .*-> fun c -> c.ICDataBase) |> deref
            let icSlotCount = (ctx .*-> fun c -> c.ICSlotCount) |> deref
            let icDataEnd = icDataBase + icSlotCount * icDataSlotSize
            let icAddrOk =
                icDataBase <> 0L &&
                icDataAddr >= icDataBase &&
                icDataAddr + icDataSlotSize <= icDataEnd
            if not icAddrOk then
                0L
            else
                let normalizeHeapBits (bits: int64) =
                    if bits = 0L || (bits &&& 7L) <> 0L then bits
                    else
                        let mutable live = bits
                        let mutable hdr = heapPtr<JsObjectHeader> live
                        let mutable tag = int64 (JsObject.packed hdr &&& 0xFF)
                        while tag = 7L do
                            live <- int64 (JsObject.shapeId hdr)
                            hdr <- heapPtr<JsObjectHeader> live
                            tag <- int64 (JsObject.packed hdr &&& 0xFF)
                        live

                let liveObj = normalizeHeapBits obj
                if liveObj = 0L || (liveObj &&& 7L) <> 0L then
                    0L
                else
                    let objHdr = heapPtr<JsObjectHeader> liveObj
                    let objTag = int64 (JsObject.packed objHdr &&& 0xFF)
                    if objTag <> 2L then
                        0L
                    else
                        let shapeId = int64 (JsObject.shapeId objHdr)
                        let shapeTableBase = (ctx .*-> fun c -> c.ShapeTableBase) |> deref
                        let shapeHdr = Shape.header (shapeTableBase + (shapeId >>> 8) * shapeDescSize)
                        let shapeFlags = int64 ((Shape.flagsPtr shapeHdr) |> deref)
                        if (shapeFlags &&& proxyShapeFlag) <> 0L then
                            0L
                        else
                            let icData = ptr<NamedICData> icDataAddr
                            let payload = icData .*-> fun ic -> ic.Payload
                            let entry0 = payload .*-> fun p -> p.Entry0
                            let entryProto = int64 ((entry0 .*-> fun e -> e.ProtoValidity) |> deref)
                            if entryProto <> ownDynMapICGuardId then
                                0L
                            else
                                let packedShapeId = (entry0 .*-> fun e -> e.ShapeId) |> deref
                                let cachedShapeId = packedShapeId &&& 0xFFFFFFFFL
                                let cachedKey = (packedShapeId >>> 32) &&& 0xFFFFFFFFL
                                if cachedKey = 0L || cachedShapeId <> (shapeId &&& 0xFFFFFFFFL) then
                                    0L
                                else
                                    let mapRef = int64 ((JsObject.dynMapSlot objHdr .*-> fun s -> s.Value) |> deref)
                                    if mapRef = 0L || (mapRef &&& 7L) <> 0L then
                                        0L
                                    else
                                        let mapHdr = heapPtr<JsDynMapHeader> mapRef
                                        let mapTag = int64 (((mapHdr .*-> fun h -> h.Packed) |> deref) &&& 0xFFu)
                                        if mapTag <> dynMapTag then
                                            0L
                                        else
                                            let cap = (int64 ((mapHdr .*-> fun h -> h.CapacitySmi) |> deref)) >>> 3
                                            let pairIndex = int64 ((entry0 .*-> fun e -> e.ByteOffset) |> deref)
                                            if pairIndex < 0L || pairIndex + 1L >= cap * 2L then
                                                0L
                                            else
                                                let bucketsAbs = Arr.open_ ((mapHdr .*-> fun h -> h.Buckets) |> deref)
                                                let bucketKey = int64 (Arr.get bucketsAbs pairIndex)
                                                let bucketValue = int64 (Arr.get bucketsAbs (pairIndex + 1L))
                                                if bucketKey <> cachedKey || bucketValue = deletedSentinel then
                                                    0L
                                                else
                                                    let mutable flagsOk = 1L
                                                    let flagsRef = int64 ((mapHdr .*-> fun h -> h.Reserved1) |> deref)
                                                    if flagsRef <> 0L && (flagsRef &&& 7L) = 0L then
                                                        let flagsAbs = Arr.open_ (int32 flagsRef)
                                                        let encoded = int64 (Arr.get flagsAbs (pairIndex / 2L))
                                                        if encoded <> 0L then
                                                            let rawFlags =
                                                                if (encoded &&& 7L) = 1L then (encoded >>> 3) &&& 0x7FL
                                                                else encoded &&& 0x7FL
                                                            if rawFlags <> 7L &&
                                                               ((rawFlags &&& accessorFlagsMask) <> 0L ||
                                                                (rawFlags &&& writableFlag) = 0L) then
                                                                flagsOk <- 0L
                                                    if flagsOk = 0L then
                                                        0L
                                                    else
                                                        writeBarrier (ptr<JsArrayHeader> bucketsAbs) value
                                                        Arr.set bucketsAbs (pairIndex + 1L) (int32 value)
                                                        1L
    @>
    defineLowLevelBuiltin "ic_try_set_own_dynmap" quot.Raw

/// Populate a computed-string write IC after the semantic setter has run.
/// Unlike named writes, a computed site can see different strings over time, so
/// this only caches own dynamic-map data entries and validates the runtime key
/// again on every hit.
let createICPopulateOwnDynMapKeyBuiltin (ctxAddr: int64) : Builtin =
    let icDataSlotSize = int64 (Marshal.SizeOf<NamedICData>())
    let shapeDescSize = int64 ShapeDescriptorSize
    let proxyShapeFlag = 2L
    let accessorFlagsMask = 0x18L
    let writableFlag = 0x1L
    let deletedSentinel = 7L
    let ownDynMapICGuardId = ICGuardSentinel.OwnDynMapEntry
    let dynMapTag = Js.QuoteLang.TypedPtr.Offsets.DynMapTag
    let quot = <@
        fun (obj: int64) (keyStr: int64) (icDataAddr: int64) ->
            let ctx = ptr<RuntimeContext> ctxAddr
            let icDataBase = (ctx .*-> fun c -> c.ICDataBase) |> deref
            let icSlotCount = (ctx .*-> fun c -> c.ICSlotCount) |> deref
            let icDataEnd = icDataBase + icSlotCount * icDataSlotSize
            let icAddrOk =
                icDataBase <> 0L &&
                icDataAddr >= icDataBase &&
                icDataAddr + icDataSlotSize <= icDataEnd
            if not icAddrOk then
                0L
            else
                let normalizeHeapBits (bits: int64) =
                    if bits = 0L || (bits &&& 7L) <> 0L then bits
                    else
                        let mutable live = bits
                        let mutable hdr = heapPtr<JsObjectHeader> live
                        let mutable tag = int64 (JsObject.packed hdr &&& 0xFF)
                        while tag = 7L do
                            live <- int64 (JsObject.shapeId hdr)
                            hdr <- heapPtr<JsObjectHeader> live
                            tag <- int64 (JsObject.packed hdr &&& 0xFF)
                        live

                let stringEquals (aBits: int64) (bBits: int64) =
                    let aLive = normalizeHeapBits aBits
                    let bLive = normalizeHeapBits bBits
                    if aLive = bLive then
                        true
                    elif aLive = 0L || bLive = 0L || (aLive &&& 7L) <> 0L || (bLive &&& 7L) <> 0L then
                        false
                    else
                        let aHdr = heapPtr<JsObjectHeader> aLive
                        let bHdr = heapPtr<JsObjectHeader> bLive
                        if int64 (JsObject.packed aHdr &&& 0xFF) <> 1L ||
                           int64 (JsObject.packed bHdr &&& 0xFF) <> 1L then
                            false
                        else
                            let a = Str.open_ (int32 aLive)
                            let b = Str.open_ (int32 bLive)
                            let len = Str.length a
                            if len <> Str.length b then
                                false
                            else
                                let mutable ok = true
                                let mutable i = 0L
                                while i < len && ok do
                                    if Str.get a i <> Str.get b i then ok <- false
                                    i <- i + 1L
                                ok

                let stringHash (bits: int64) =
                    let s = Str.open_ (int32 bits)
                    let len = Str.length s
                    let mutable i = 0L
                    let mutable h = ~~~0x340d631b7bdddcdaL
                    while i < len do
                        h <- (h ^^^ (Str.get s i)) * 0x100000001b3L
                        i <- i + 1L
                    h

                let liveKey = normalizeHeapBits keyStr
                if liveKey = 0L || (liveKey &&& 7L) <> 0L then
                    0L
                else
                    let keyHdr = heapPtr<JsObjectHeader> liveKey
                    if int64 (JsObject.packed keyHdr &&& 0xFF) <> 1L then
                        0L
                    else
                        let liveObj = normalizeHeapBits obj
                        if liveObj = 0L || (liveObj &&& 7L) <> 0L then
                            0L
                        else
                            let objHdr = heapPtr<JsObjectHeader> liveObj
                            let objTag = int64 (JsObject.packed objHdr &&& 0xFF)
                            if objTag <> 2L then
                                0L
                            else
                                let shapeId = int64 (JsObject.shapeId objHdr)
                                let shapeTableBase = (ctx .*-> fun c -> c.ShapeTableBase) |> deref
                                let shapeHdr = Shape.header (shapeTableBase + (shapeId >>> 8) * shapeDescSize)
                                let shapeFlags = int64 ((Shape.flagsPtr shapeHdr) |> deref)
                                if (shapeFlags &&& proxyShapeFlag) <> 0L then
                                    0L
                                else
                                    let mapRef = int64 ((JsObject.dynMapSlot objHdr .*-> fun s -> s.Value) |> deref)
                                    if mapRef = 0L || (mapRef &&& 7L) <> 0L then
                                        0L
                                    else
                                        let mapHdr = heapPtr<JsDynMapHeader> mapRef
                                        let mapTag = int64 (((mapHdr .*-> fun h -> h.Packed) |> deref) &&& 0xFFu)
                                        if mapTag <> dynMapTag then
                                            0L
                                        else
                                            let cap = (int64 ((mapHdr .*-> fun h -> h.CapacitySmi) |> deref)) >>> 3
                                            let bucketsAbs = Arr.open_ ((mapHdr .*-> fun h -> h.Buckets) |> deref)
                                            let mutable pairIndex = -1L
                                            if cap > 0L then
                                                let mask = cap - 1L
                                                let mutable idx = stringHash liveKey &&& mask
                                                let mutable probes = 0L
                                                let mutable searching = 1L
                                                while probes < cap && searching <> 0L && pairIndex < 0L do
                                                    let candidatePair = idx * 2L
                                                    let k = int64 (Arr.get bucketsAbs candidatePair)
                                                    if k = 0L then
                                                        searching <- 0L
                                                    else
                                                        let v = int64 (Arr.get bucketsAbs (candidatePair + 1L))
                                                        if v <> deletedSentinel && stringEquals liveKey k then
                                                            pairIndex <- candidatePair
                                                        idx <- (idx + 1L) &&& mask
                                                    probes <- probes + 1L

                                            if pairIndex < 0L then
                                                0L
                                            else
                                                let mutable rawFlags = 7L
                                                let flagsRef = int64 ((mapHdr .*-> fun h -> h.Reserved1) |> deref)
                                                if flagsRef <> 0L && (flagsRef &&& 7L) = 0L then
                                                    let flagsAbs = Arr.open_ (int32 flagsRef)
                                                    let encoded = int64 (Arr.get flagsAbs (pairIndex / 2L))
                                                    if encoded <> 0L then
                                                        rawFlags <-
                                                            if (encoded &&& 7L) = 1L then (encoded >>> 3) &&& 0x7FL
                                                            else encoded &&& 0x7FL
                                                let flagsOk =
                                                    rawFlags = 7L ||
                                                    ((rawFlags &&& accessorFlagsMask) = 0L && (rawFlags &&& writableFlag) <> 0L)
                                                if not flagsOk then
                                                    0L
                                                else
                                                    writeBarrier (ptr<JsArrayHeader> bucketsAbs) liveKey
                                                    Arr.set bucketsAbs pairIndex (int32 liveKey)
                                                    let icData = ptr<NamedICData> icDataAddr
                                                    let payload = icData .*-> fun ic -> ic.Payload
                                                    let entry0 = payload .*-> fun p -> p.Entry0
                                                    let packedShapeId = (shapeId &&& 0xFFFFFFFFL) ||| ((liveKey &&& 0xFFFFFFFFL) <<< 32)
                                                    (entry0 .*-> fun e -> e.ShapeId) *<- packedShapeId
                                                    (entry0 .*-> fun e -> e.ByteOffset) *<- int32 pairIndex
                                                    (entry0 .*-> fun e -> e.ProtoValidity) *<- int32 ownDynMapICGuardId
                                                    let receiverProtoGuard = (payload .*-> fun p -> p.Entry1) .*-> fun e -> e.ShapeId
                                                    receiverProtoGuard *<- 0L
                                                    1L
    @>
    defineLowLevelBuiltin "ic_populate_own_dynmap_key" quot.Raw

/// Fast computed-string write IC hit for own dynamic-map data properties. The
/// cached pair index is shape-local, but the current runtime key is always
/// checked against the bucket before the value store.
let createICTrySetOwnDynMapKeyBuiltin (ctxAddr: int64) : Builtin =
    let icDataSlotSize = int64 (Marshal.SizeOf<NamedICData>())
    let shapeDescSize = int64 ShapeDescriptorSize
    let proxyShapeFlag = 2L
    let accessorFlagsMask = 0x18L
    let writableFlag = 0x1L
    let deletedSentinel = 7L
    let ownDynMapICGuardId = ICGuardSentinel.OwnDynMapEntry
    let dynMapTag = Js.QuoteLang.TypedPtr.Offsets.DynMapTag
    let quot = <@
        fun (obj: int64) (keyStr: int64) (icDataAddr: int64) (value: int64) ->
            let ctx = ptr<RuntimeContext> ctxAddr
            let icDataBase = (ctx .*-> fun c -> c.ICDataBase) |> deref
            let icSlotCount = (ctx .*-> fun c -> c.ICSlotCount) |> deref
            let icDataEnd = icDataBase + icSlotCount * icDataSlotSize
            let icAddrOk =
                icDataBase <> 0L &&
                icDataAddr >= icDataBase &&
                icDataAddr + icDataSlotSize <= icDataEnd
            if not icAddrOk then
                0L
            else
                let normalizeHeapBits (bits: int64) =
                    if bits = 0L || (bits &&& 7L) <> 0L then bits
                    else
                        let mutable live = bits
                        let mutable hdr = heapPtr<JsObjectHeader> live
                        let mutable tag = int64 (JsObject.packed hdr &&& 0xFF)
                        while tag = 7L do
                            live <- int64 (JsObject.shapeId hdr)
                            hdr <- heapPtr<JsObjectHeader> live
                            tag <- int64 (JsObject.packed hdr &&& 0xFF)
                        live

                let stringEquals (aBits: int64) (bBits: int64) =
                    let aLive = normalizeHeapBits aBits
                    let bLive = normalizeHeapBits bBits
                    if aLive = bLive then
                        true
                    elif aLive = 0L || bLive = 0L || (aLive &&& 7L) <> 0L || (bLive &&& 7L) <> 0L then
                        false
                    else
                        let aHdr = heapPtr<JsObjectHeader> aLive
                        let bHdr = heapPtr<JsObjectHeader> bLive
                        if int64 (JsObject.packed aHdr &&& 0xFF) <> 1L ||
                           int64 (JsObject.packed bHdr &&& 0xFF) <> 1L then
                            false
                        else
                            let a = Str.open_ (int32 aLive)
                            let b = Str.open_ (int32 bLive)
                            let len = Str.length a
                            if len <> Str.length b then
                                false
                            else
                                let mutable ok = true
                                let mutable i = 0L
                                while i < len && ok do
                                    if Str.get a i <> Str.get b i then ok <- false
                                    i <- i + 1L
                                ok

                let liveKey = normalizeHeapBits keyStr
                if liveKey = 0L || (liveKey &&& 7L) <> 0L then
                    0L
                else
                    let keyHdr = heapPtr<JsObjectHeader> liveKey
                    if int64 (JsObject.packed keyHdr &&& 0xFF) <> 1L then
                        0L
                    else
                        let liveObj = normalizeHeapBits obj
                        if liveObj = 0L || (liveObj &&& 7L) <> 0L then
                            0L
                        else
                            let objHdr = heapPtr<JsObjectHeader> liveObj
                            let objTag = int64 (JsObject.packed objHdr &&& 0xFF)
                            if objTag <> 2L then
                                0L
                            else
                                let shapeId = int64 (JsObject.shapeId objHdr)
                                let shapeTableBase = (ctx .*-> fun c -> c.ShapeTableBase) |> deref
                                let shapeHdr = Shape.header (shapeTableBase + (shapeId >>> 8) * shapeDescSize)
                                let shapeFlags = int64 ((Shape.flagsPtr shapeHdr) |> deref)
                                if (shapeFlags &&& proxyShapeFlag) <> 0L then
                                    0L
                                else
                                    let icData = ptr<NamedICData> icDataAddr
                                    let payload = icData .*-> fun ic -> ic.Payload
                                    let entry0 = payload .*-> fun p -> p.Entry0
                                    let entryProto = int64 ((entry0 .*-> fun e -> e.ProtoValidity) |> deref)
                                    if entryProto <> ownDynMapICGuardId then
                                        0L
                                    else
                                        let packedShapeId = (entry0 .*-> fun e -> e.ShapeId) |> deref
                                        let cachedShapeId = packedShapeId &&& 0xFFFFFFFFL
                                        let cachedKey = (packedShapeId >>> 32) &&& 0xFFFFFFFFL
                                        if cachedShapeId <> (shapeId &&& 0xFFFFFFFFL) ||
                                           cachedKey = 0L ||
                                           not (stringEquals liveKey cachedKey) then
                                            0L
                                        else
                                            let mapRef = int64 ((JsObject.dynMapSlot objHdr .*-> fun s -> s.Value) |> deref)
                                            if mapRef = 0L || (mapRef &&& 7L) <> 0L then
                                                0L
                                            else
                                                let mapHdr = heapPtr<JsDynMapHeader> mapRef
                                                let mapTag = int64 (((mapHdr .*-> fun h -> h.Packed) |> deref) &&& 0xFFu)
                                                if mapTag <> dynMapTag then
                                                    0L
                                                else
                                                    let cap = (int64 ((mapHdr .*-> fun h -> h.CapacitySmi) |> deref)) >>> 3
                                                    let pairIndex = int64 ((entry0 .*-> fun e -> e.ByteOffset) |> deref)
                                                    if pairIndex < 0L || pairIndex + 1L >= cap * 2L then
                                                        0L
                                                    else
                                                        let bucketsAbs = Arr.open_ ((mapHdr .*-> fun h -> h.Buckets) |> deref)
                                                        let bucketKey = int64 (Arr.get bucketsAbs pairIndex)
                                                        let bucketValue = int64 (Arr.get bucketsAbs (pairIndex + 1L))
                                                        if bucketKey = 0L ||
                                                           bucketValue = deletedSentinel ||
                                                           not (stringEquals liveKey bucketKey) then
                                                            0L
                                                        else
                                                            let mutable flagsOk = 1L
                                                            let flagsRef = int64 ((mapHdr .*-> fun h -> h.Reserved1) |> deref)
                                                            if flagsRef <> 0L && (flagsRef &&& 7L) = 0L then
                                                                let flagsAbs = Arr.open_ (int32 flagsRef)
                                                                let encoded = int64 (Arr.get flagsAbs (pairIndex / 2L))
                                                                if encoded <> 0L then
                                                                    let rawFlags =
                                                                        if (encoded &&& 7L) = 1L then (encoded >>> 3) &&& 0x7FL
                                                                        else encoded &&& 0x7FL
                                                                    if rawFlags <> 7L &&
                                                                       ((rawFlags &&& accessorFlagsMask) <> 0L ||
                                                                        (rawFlags &&& writableFlag) = 0L) then
                                                                        flagsOk <- 0L
                                                            if flagsOk = 0L then
                                                                0L
                                                            else
                                                                writeBarrier (ptr<JsArrayHeader> bucketsAbs) value
                                                                Arr.set bucketsAbs (pairIndex + 1L) (int32 value)
                                                                1L
    @>
    defineLowLevelBuiltin "ic_try_set_own_dynmap_key" quot.Raw

/// Create the polymorphic IC slow path builtin
/// Supports multiple shape entries with FIFO eviction when full
/// Parameters: obj, propHash, icDataAddr
/// ctxAddr is baked in as a constant
let createPolyICSlowPathBuiltin (ctxAddr: int64) : Builtin =
    // Pre-compute field offsets
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let flagsOffset = int64 (Marshal.OffsetOf<ShapeHeader>("Flags"))
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let validityCellIdxFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("ValidityCellIdx"))
    let validityCellBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ValidityCellBase"))
    let nextValidityCellOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NextValidityCell"))

    // PolyICData offsets
    let entryCountOffset = int64 (Marshal.OffsetOf<PolyICData>("EntryCount"))
    let stateOffset = int64 (Marshal.OffsetOf<PolyICData>("State"))
    let entry0Offset = int64 (Marshal.OffsetOf<PolyICData>("Entry0"))
    let entrySize = int64 (Marshal.SizeOf<PolyICEntry>())  // 16 bytes

    // PolyICEntry offsets
    let entryShapeIdOffset = int64 (Marshal.OffsetOf<PolyICEntry>("ShapeId"))
    let entryByteOffsetOffset = int64 (Marshal.OffsetOf<PolyICEntry>("ByteOffset"))
    let entryProtoOffsetOffset = int64 (Marshal.OffsetOf<PolyICEntry>("ProtoValidity"))

    let functionProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("FunctionProtoAddr"))
    let stringProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("StringProtoAddr"))
    let numberProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NumberProtoAddr"))
    let booleanProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("BooleanProtoAddr"))
    let arrayProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ArrayProtoAddr"))
    let regexpProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RegExpProtoAddr"))
    let lengthHash = hashPropertyName "length"
    let protoNameHash = hashPropertyName "__proto__"
    let prototypeHash2 = hashPropertyName "prototype"
    let objectProtoOffset2 = int64 (Marshal.OffsetOf<RuntimeContext>("ObjectProtoAddr"))
    let prototypeRootOffset2 = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot4"))
    let allocPtrOffset2 = 0L
    let protoBaseShapeId2 = int64 (Js.Object.Shape.registry.ProtoBaseShape.Id)
    let protoCtorShapeId2 = int64 (Js.Object.Shape.registry.ProtoCtorShape.Id)
    let funcProtoCompShapeId2 = int64 (Js.Object.Shape.registry.FuncProtoCompanionShape.Id)
    let companionSlots2 = int64 Js.Object.JsObject.MAX_SLOTS
    let companionObjSize2 = (8L + companionSlots2 * 4L + 7L) &&& ~~~7L
    let icSlowCounterAddr = builtinPerfAddr 0
    let perfEnabledAddr = builtinPerfEnabledAddr
    let maxPB = int64 MaxPropsPerBlock
    let shapeCountOffset2 = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeCount"))
    let objectSizeFieldOffset2 = int64 (Marshal.OffsetOf<ShapeHeader>("ObjectSize"))
    let descNameStrOffset2 = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let descNameSymbolOffset2 = int64 (Marshal.OffsetOf<PropDescriptor>("NameSymbol"))
    let transitionAreaOffsetL2 = int64 (ShapeDescriptorSize - 16)
    let maxTransitionsL2 = 0L
    let maxPropsForTransCacheL2 = -1L

    let quot = <@
        fun (obj: int64) (propHash: int64) (icDataAddr: int64) ->
            if load64i perfEnabledAddr <> 0L then
                store64i icSlowCounterAddr (load64i icSlowCounterAddr + 1L) |> ignore
            let objTag = obj &&& 7L

            // Phase 1: Determine prototype offset or early result
            let mutable protoOff2 = -2L
            let mutable earlyResult2 = 3L

            if objTag <> 0L then
                if objTag = 1L then protoOff2 <- numberProtoOffset
                elif objTag = 4L || objTag = 5L then protoOff2 <- booleanProtoOffset
                else protoOff2 <- -1L
            else
                let mutable ptr2 = obj + QMarkers.heapBase()
                let mutable headerWord2 = int64 (load32i ptr2)
                let mutable tag2 = headerWord2 &&& 0xFFL
                // Follow forwarding pointers (tag=7) for relocated arrays
                while tag2 = 7L do
                    let fwd2 = int64 (load32i(ptr2 + 4L))
                    ptr2 <- fwd2 + QMarkers.heapBase()
                    headerWord2 <- int64 (load32i ptr2)
                    tag2 <- headerWord2 &&& 0xFFL
                if tag2 = 4L || tag2 = 5L then
                    // Array: .length intrinsic or Array.prototype
                    if propHash = lengthHash then
                        // Array header is packed: [tag:16|length:16] at offset 0.
                        let arrLen = (int64 (load32i ptr2)) >>> 16
                        earlyResult2 <- (arrLen <<< 3) ||| 1L
                        protoOff2 <- -1L
                    elif propHash = protoNameHash then
                        // __proto__ on array → return ArrayProtoAddr
                        earlyResult2 <- load64i(ctxAddr + arrayProtoOffset)
                        protoOff2 <- -1L
                    else
                        // Array expando companion lookup: companion object pointer at +4
                        let companionRaw = int64 (load32i(ptr2 + 4L))
                        let mutable found = 0L
                        if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then
                            let compAbs = companionRaw + QMarkers.heapBase()
                            let shapeId = int64 (load32i(compAbs + 4L))
                            let tableIdx = shapeId >>> 8
                            let shapeTableBase2 = load64i(ctxAddr + shapeTableOffset)
                            let descAddr = shapeTableBase2 + tableIdx * shapeDescSize
                            let propCount = int64 (load32i(descAddr + propCountOffset))
                            let mutable blk = descAddr
                            let mutable bj = 0L
                            let mutable ci = 0L
                            while ci < propCount && found = 0L do
                                if bj >= maxPB then
                                    blk <- load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                                    bj <- 0L
                                let d = blk + shapeHeaderSize + bj * propDescSize
                                if load64i(d + descNameHashOffset) = propHash then
                                    let si = (int64 (load32i(d + descSlotIndexOffset))) &&& 0xFFFFL
                                    let v = int64 (load32i(int64 (load32i(compAbs + 8L)) + QMarkers.heapBase() + 4L + si * 4L))
                                    earlyResult2 <- if v = 7L then 3L else v
                                    found <- 1L
                                else
                                    bj <- bj + 1L
                                    ci <- ci + 1L
                        if found = 1L then protoOff2 <- -1L else protoOff2 <- arrayProtoOffset
                elif tag2 = 3L then
                    // Function: length is call metadata; other static props live
                    // on the ordinary companion object, then Function.prototype.
                    let companionRaw = int64 (load32i(ptr2 + 8L))
                    let callMetaRaw =
                        if (headerWord2 >>> 16) >= 4L then int64 (load32i(ptr2 + 16L))
                        else 3L
                    let mutable hasExistingComp2 = 0L
                    let companionResult =
                        if propHash = lengthHash then
                            if (callMetaRaw &&& 7L) = 1L && callMetaRaw < 0L then
                                let payload = (callMetaRaw - 1L) / 8L
                                let metadata = -payload - 1L
                                ((metadata >>> 1) <<< 3) ||| 1L
                            elif (companionRaw &&& 7L) = 1L then
                                if companionRaw < 0L then
                                    let payload = (companionRaw - 1L) / 8L
                                    let metadata = -payload - 1L
                                    ((metadata >>> 1) <<< 3) ||| 1L
                                else
                                    companionRaw
                            else
                                -1L
                        elif (companionRaw &&& 7L) = 0L && companionRaw <> 0L then
                            hasExistingComp2 <- 1L
                            let heapBase0 = load64i(ctxAddr + heapBaseOffset)
                            let mutable compAbs = companionRaw + heapBase0
                            let mutable compTag = int64 (load32i compAbs) &&& 0xFFL
                            while compTag = 7L do
                                let fwd = int64 (load32i(compAbs + 4L))
                                compAbs <- fwd + heapBase0
                                compTag <- int64 (load32i compAbs) &&& 0xFFL
                            if compTag = 2L then
                                let compShapeId = int64 (load32i(compAbs + 4L))
                                let stBase0 = load64i(ctxAddr + shapeTableOffset)
                                let compTableIdx = compShapeId >>> 8
                                let compDescAddr = stBase0 + compTableIdx * shapeDescSize
                                let compPropCount = int64 (load32i(compDescAddr + propCountOffset))
                                let mutable compFound = -1L
                                let mutable compBlk = compDescAddr
                                let mutable compBj = 0L
                                let mutable compI = 0L
                                while compI < compPropCount && compFound < 0L do
                                    if compBj >= maxPB then
                                        compBlk <- load64i(compBlk + shapeHeaderSize + maxPB * propDescSize)
                                        compBj <- 0L
                                    let d = compBlk + shapeHeaderSize + compBj * propDescSize
                                    if load64i(d + descNameHashOffset) = propHash then
                                        let si = (int64 (load32i(d + descSlotIndexOffset))) &&& 0xFFFFL
                                        compFound <- int64 (load32i(int64 (load32i(compAbs + 8L)) + heapBase0 + 4L + si * 4L))
                                    else
                                        compBj <- compBj + 1L
                                        compI <- compI + 1L
                                compFound
                            else
                                -1L
                        else -1L
                    if companionResult >= 0L then
                        earlyResult2 <- companionResult
                        protoOff2 <- -1L
                    elif propHash = prototypeHash2 then
                        // Auto-create function.prototype lazily (with constructor)
                        let hb2 = load64i(ctxAddr + heapBaseOffset)
                        let pcap2 = 16L
                        let ppropsBytes2 = (4L + pcap2 * 4L + 7L) &&& ~~~7L
                        let protoTotal2 = 24L + ppropsBytes2
                        let protoAllocPtr2 = load64i(ctxAddr + allocPtrOffset2)
                        let protoPropsAddr2 = protoAllocPtr2 + 24L
                        store32i protoAllocPtr2 (int32 (2L ||| (0x42L <<< 8) ||| (4L <<< 16))) |> ignore   // gc=4
                        store32i (protoAllocPtr2 + 4L) (int32 protoCtorShapeId2) |> ignore
                        store32i (protoAllocPtr2 + 8L) (int32 (protoPropsAddr2 - hb2)) |> ignore           // Props
                        store32i (protoAllocPtr2 + 12L) 0 |> ignore                                       // DynMap
                        store32i (protoAllocPtr2 + 16L) 0 |> ignore                                       // Hidden
                        store32i protoPropsAddr2 (int32 (8L ||| (0x42L <<< 8) ||| (pcap2 <<< 16))) |> ignore
                        let mutable pzi2 = 4L
                        while pzi2 < 4L + pcap2 * 4L do
                            store32i (protoPropsAddr2 + pzi2) 0 |> ignore
                            pzi2 <- pzi2 + 4L
                        // props[0] = proto's [[Prototype]]
                        let objProtoVal2 = load64i(ctxAddr + objectProtoOffset2)
                        if objProtoVal2 <> 0L then
                            store32i (protoPropsAddr2 + 4L) (int32 objProtoVal2) |> ignore
                        else
                            store32i (protoPropsAddr2 + 4L) 2 |> ignore
                        store32i (protoPropsAddr2 + 8L) (int32 obj) |> ignore  // props[1] = constructor
                        let protoObjOff2 = protoAllocPtr2 - hb2
                        store64i(ctxAddr + prototypeRootOffset2) protoObjOff2 |> ignore
                        if hasExistingComp2 = 0L then
                            // No companion: allocate a normal new-layout object and install
                            // an own `prototype` data property through the shared writer.
                            store64i(ctxAddr + allocPtrOffset2) (protoAllocPtr2 + protoTotal2) |> ignore
                            let compOff2 = obj_create 2L
                            objSetNamedObjectProp compOff2 (int64 (Str.literal "prototype")) (load64i(ctxAddr + prototypeRootOffset2)) |> ignore
                            store32i (ptr2 + 8L) (int32 compOff2) |> ignore
                        else
                            // Companion exists: route the write through the shared writer so
                            // props-array growth and shape updates stay in one place.
                            store64i(ctxAddr + allocPtrOffset2) (protoAllocPtr2 + protoTotal2) |> ignore
                            objSetNamedObjectProp companionRaw (int64 (Str.literal "prototype")) (load64i(ctxAddr + prototypeRootOffset2)) |> ignore
                        earlyResult2 <- load64i(ctxAddr + prototypeRootOffset2)
                        store64i(ctxAddr + prototypeRootOffset2) 0L |> ignore
                        protoOff2 <- -1L
                    else
                        protoOff2 <- functionProtoOffset
                elif tag2 = 1L then
                    if propHash = lengthHash then
                        let strLen = headerWord2 >>> 8
                        earlyResult2 <- (strLen <<< 3) ||| 1L
                        protoOff2 <- -1L
                    else
                        protoOff2 <- stringProtoOffset
                elif tag2 = 0L then
                    protoOff2 <- numberProtoOffset
                elif tag2 = 6L then
                    if propHash = protoNameHash then
                        earlyResult2 <- load64i(ctxAddr + regexpProtoOffset)
                        protoOff2 <- -1L
                    else
                        protoOff2 <- regexpProtoOffset  // RegExp

            // Phase 2: Scan prototype chain if needed (walks full chain)
            if protoOff2 >= 0L then
                let protoRaw2 = load64i(ctxAddr + protoOff2)
                if protoRaw2 <> 0L then
                    let heapBaseP2 = load64i(ctxAddr + heapBaseOffset)
                    let stBaseP2 = load64i(ctxAddr + shapeTableOffset)
                    // Walk prototype chain iteratively
                    let mutable chainResult2 = 3L
                    let mutable curProtoAbs2 = protoRaw2 + heapBaseP2
                    let mutable chainWalking2 = 1L
                    while chainWalking2 > 0L do
                        let mutable curFwdH2 = int64 (load32i curProtoAbs2) &&& 0xFFL
                        while curFwdH2 = 7L do
                            let curFwd2 = int64 (load32i(curProtoAbs2 + 4L))
                            curProtoAbs2 <- curFwd2 + heapBaseP2
                            curFwdH2 <- int64 (load32i curProtoAbs2) &&& 0xFFL
                        let curShapeId2 = int64 (load32i(curProtoAbs2 + 4L))
                        let curTableIdx2 = curShapeId2 >>> 8
                        let curDescAddr2 = stBaseP2 + curTableIdx2 * shapeDescSize
                        let curPropCount2 = int64 (load32i(curDescAddr2 + propCountOffset))
                        let mutable pFound2 = -1L
                        let mutable pb2 = curDescAddr2
                        let mutable pj2 = 0L
                        let mutable pi2 = 0L
                        while pi2 < curPropCount2 && pFound2 < 0L do
                            if pj2 >= maxPB then
                                pb2 <- load64i(pb2 + shapeHeaderSize + maxPB * propDescSize)
                                pj2 <- 0L
                            let d = pb2 + shapeHeaderSize + pj2 * propDescSize
                            if load64i(d + descNameHashOffset) = propHash then
                                let si = (int64 (load32i(d + descSlotIndexOffset))) &&& 0xFFFFL
                                pFound2 <- int64 (load32i(int64 (load32i(curProtoAbs2 + 8L)) + QMarkers.heapBase() + 4L + si * 4L))
                            else
                                pj2 <- pj2 + 1L
                                pi2 <- pi2 + 1L
                        if pFound2 >= 0L then
                            chainResult2 <- pFound2
                            chainWalking2 <- 0L
                        else
                            let curFlags2 = int64 (load32i(curDescAddr2 + flagsOffset))
                            if (curFlags2 &&& 1L) <> 1L then
                                chainWalking2 <- 0L
                            else
                                let nextProtoRaw2 = int64 (load32i(int64 (load32i(curProtoAbs2 + 8L)) + QMarkers.heapBase() + 4L))
                                let signBit2 = nextProtoRaw2 &&& 0x80000000L
                                let nextPVal2 = if signBit2 > 0L then nextProtoRaw2 ||| 0xFFFFFFFF00000000L else nextProtoRaw2
                                if (nextPVal2 &&& 7L) <> 0L || nextPVal2 = 0L then
                                    chainWalking2 <- 0L
                                else
                                    curProtoAbs2 <- nextPVal2 + heapBaseP2
                    chainResult2
                else 3L
            elif protoOff2 = -1L then
                earlyResult2
            else

            // Fallthrough: regular object — own property scan + IC cache update
            let ptr = obj + QMarkers.heapBase()
            let shapeIdRaw = int64 (load32i(ptr + 4L))
            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
            let tableIndex = shapeIdRaw >>> 8
            let shapeDescAddr = shapeTableBase + tableIndex * shapeDescSize

            // Intercept __proto__ GET: return slot 0 if HAS_PROTO
            let shapeFlags2 = int64 (load32i(shapeDescAddr + flagsOffset))
            if propHash = protoNameHash && (shapeFlags2 &&& 1L) = 1L then
                let protoVal2 = int64 (load32i(int64 (load32i(ptr + 8L)) + QMarkers.heapBase() + 4L))
                // Inline IC cache for proto access (byte offset = 8, no proto validity)
                let ec = int64 (load32i(icDataAddr + entryCountOffset))
                if ec < 4L then
                    let ea = icDataAddr + entry0Offset + ec * entrySize
                    store64i(ea + entryShapeIdOffset) shapeIdRaw |> ignore
                    store32i(ea + entryByteOffsetOffset) 8 |> ignore
                    store32i(ea + entryProtoOffsetOffset) 0 |> ignore
                    store32i(icDataAddr + entryCountOffset) (int32 (ec + 1L)) |> ignore
                    ()
                protoVal2
            else

            let propCount = int64 (load32i(shapeDescAddr + propCountOffset))

            // Scan descriptors (chain-aware)
            let rec scanDescs (blk: int64) (j: int64) (i: int64) : int64 =
                if i < propCount then
                    if j >= maxPB then
                        let nb = load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                        scanDescs nb 0L i
                    else
                        let descAddr = blk + shapeHeaderSize + j * propDescSize
                        let descHash = load64i(descAddr + descNameHashOffset)
                        if descHash = propHash then
                            (int64 (load32i(descAddr + descSlotIndexOffset))) &&& 0xFFFFL
                        else scanDescs blk (j + 1L) (i + 1L)
                else -1L
            let foundSlot = scanDescs shapeDescAddr 0L 0L

            // Helper: add IC entry (own or proto) at given position
            let addEntry (entryAddr: int64) (shape: int64) (byteOff: int32) (validity: int32) =
                store64i(entryAddr + entryShapeIdOffset) shape |> ignore
                store32i(entryAddr + entryByteOffsetOffset) byteOff |> ignore
                store32i(entryAddr + entryProtoOffsetOffset) validity |> ignore

            // Helper: add IC cache entry with eviction handling
            let cacheEntry (shape: int64) (byteOff: int32) (validity: int32) =
                let entryCount = int64 (load32i(icDataAddr + entryCountOffset))
                if entryCount < 4L then
                    addEntry (icDataAddr + entry0Offset + entryCount * entrySize) shape byteOff validity
                    store32i(icDataAddr + entryCountOffset) (int32 (entryCount + 1L)) |> ignore
                    let state = int64 (load32i(icDataAddr + stateOffset))
                    if state < 2L then
                        store32i(icDataAddr + stateOffset) (int32 (state + 1L)) |> ignore
                        ()
                else
                    let e0 = icDataAddr + entry0Offset
                    let e1 = e0 + entrySize
                    let e2 = e0 + 2L * entrySize
                    let e3 = e0 + 3L * entrySize
                    store64i(e0 + entryShapeIdOffset) (load64i(e1 + entryShapeIdOffset)) |> ignore
                    store32i(e0 + entryByteOffsetOffset) (load32i(e1 + entryByteOffsetOffset)) |> ignore
                    store32i(e0 + entryProtoOffsetOffset) (load32i(e1 + entryProtoOffsetOffset)) |> ignore
                    store64i(e1 + entryShapeIdOffset) (load64i(e2 + entryShapeIdOffset)) |> ignore
                    store32i(e1 + entryByteOffsetOffset) (load32i(e2 + entryByteOffsetOffset)) |> ignore
                    store32i(e1 + entryProtoOffsetOffset) (load32i(e2 + entryProtoOffsetOffset)) |> ignore
                    store64i(e2 + entryShapeIdOffset) (load64i(e3 + entryShapeIdOffset)) |> ignore
                    store32i(e2 + entryByteOffsetOffset) (load32i(e3 + entryByteOffsetOffset)) |> ignore
                    store32i(e2 + entryProtoOffsetOffset) (load32i(e3 + entryProtoOffsetOffset)) |> ignore
                    addEntry e3 shape byteOff validity
                    store32i(icDataAddr + stateOffset) 3 |> ignore
                    ()

            if foundSlot >= 0L then
                let byteOffset = 8L + foundSlot * 4L
                cacheEntry shapeIdRaw (int32 byteOffset) 0
                int64 (load32i(ptr + byteOffset))
            else
                let flags = int64 (load32i(shapeDescAddr + flagsOffset))
                if (flags &&& 1L) = 1L then
                    let protoRaw = int64 (load32i(int64 (load32i(ptr + 8L)) + QMarkers.heapBase() + 4L))
                    let protoSignBit = protoRaw &&& 0x80000000L
                    let protoVal = if protoSignBit > 0L then protoRaw ||| 0xFFFFFFFF00000000L else protoRaw
                    if (protoVal &&& 7L) = 0L && protoVal <> 0L then
                        let heapBase = load64i(ctxAddr + heapBaseOffset)
                        let protoAbs = protoVal + heapBase
                        let protoShapeId = int64 (load32i(protoAbs + 4L))
                        let protoTableIdx = protoShapeId >>> 8
                        let protoDescAddr = shapeTableBase + protoTableIdx * shapeDescSize
                        let protoPropCount = int64 (load32i(protoDescAddr + propCountOffset))
                        let rec scanProto (blk: int64) (j: int64) (pi: int64) : int64 =
                            if pi < protoPropCount then
                                if j >= maxPB then
                                    let nb = load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                                    scanProto nb 0L pi
                                else
                                    let pd = blk + shapeHeaderSize + j * propDescSize
                                    let ph = load64i(pd + descNameHashOffset)
                                    if ph = propHash then
                                        let si = (int64 (load32i(pd + descSlotIndexOffset))) &&& 0xFFFFL
                                        let byteOff = 8L + si * 4L
                                        let cachedVal = load32i(protoAbs + byteOff)
                                        let existIdx1 = int64 (load32i(protoDescAddr + validityCellIdxFieldOffset))
                                        let vcBase1 = load64i(ctxAddr + validityCellBaseOffset)
                                        let cellVal1 = int64 (load32i(vcBase1 + existIdx1))
                                        let cellIdx =
                                            if cellVal1 > 0L then existIdx1
                                            else
                                                let newOff1 = load64i(ctxAddr + nextValidityCellOffset)
                                                store64i(ctxAddr + nextValidityCellOffset) (newOff1 + 4L) |> ignore
                                                store32i(vcBase1 + newOff1) 1 |> ignore
                                                store32i(protoDescAddr + validityCellIdxFieldOffset) (int32 newOff1) |> ignore
                                                newOff1
                                        cacheEntry shapeIdRaw cachedVal (int32 cellIdx)
                                        int64 cachedVal
                                    else scanProto blk (j + 1L) (pi + 1L)
                            else
                                let protoFlags = int64 (load32i(protoDescAddr + flagsOffset))
                                if (protoFlags &&& 1L) = 1L then
                                    let proto2Raw = int64 (load32i(int64 (load32i(protoAbs + 8L)) + QMarkers.heapBase() + 4L))
                                    let proto2SignBit = proto2Raw &&& 0x80000000L
                                    let proto2Val = if proto2SignBit > 0L then proto2Raw ||| 0xFFFFFFFF00000000L else proto2Raw
                                    if (proto2Val &&& 7L) = 0L && proto2Val <> 0L then
                                        let proto2Abs = proto2Val + heapBase
                                        let proto2ShapeId = int64 (load32i(proto2Abs + 4L))
                                        let proto2TableIdx = proto2ShapeId >>> 8
                                        let proto2DescAddr = shapeTableBase + proto2TableIdx * shapeDescSize
                                        let proto2PropCount = int64 (load32i(proto2DescAddr + propCountOffset))
                                        let rec scanProto2 (blk2: int64) (j2: int64) (pi2: int64) : int64 =
                                            if pi2 < proto2PropCount then
                                                if j2 >= maxPB then
                                                    let nb2 = load64i(blk2 + shapeHeaderSize + maxPB * propDescSize)
                                                    scanProto2 nb2 0L pi2
                                                else
                                                    let pd2 = blk2 + shapeHeaderSize + j2 * propDescSize
                                                    let ph2 = load64i(pd2 + descNameHashOffset)
                                                    if ph2 = propHash then
                                                        let si2 = (int64 (load32i(pd2 + descSlotIndexOffset))) &&& 0xFFFFL
                                                        let byteOff2 = 8L + si2 * 4L
                                                        let cachedVal2 = load32i(proto2Abs + byteOff2)
                                                        let existIdx2 = int64 (load32i(proto2DescAddr + validityCellIdxFieldOffset))
                                                        let vcBase2 = load64i(ctxAddr + validityCellBaseOffset)
                                                        let cellVal2 = int64 (load32i(vcBase2 + existIdx2))
                                                        let cellIdx2 =
                                                            if cellVal2 > 0L then existIdx2
                                                            else
                                                                let newOff2 = load64i(ctxAddr + nextValidityCellOffset)
                                                                store64i(ctxAddr + nextValidityCellOffset) (newOff2 + 4L) |> ignore
                                                                store32i(vcBase2 + newOff2) 1 |> ignore
                                                                store32i(proto2DescAddr + validityCellIdxFieldOffset) (int32 newOff2) |> ignore
                                                                newOff2
                                                        cacheEntry shapeIdRaw cachedVal2 (int32 cellIdx2)
                                                        int64 cachedVal2
                                                    else scanProto2 blk2 (j2 + 1L) (pi2 + 1L)
                                            else 3L
                                        scanProto2 proto2DescAddr 0L 0L
                                    else 3L
                                else 3L
                        scanProto protoDescAddr 0L 0L
                    else 3L
                else 3L
    @>
    defineBuiltin "poly_ic_slow_get" quot.Raw

/// Hash a tagged JS string value using the same FNV-1a-style property hash as shape descriptors.
/// Parameters: nameStr (tagged string)
/// Returns: int64 property hash, or 0 for non-string inputs.
let createStringHashValueBuiltin () : Builtin =
    let quot = <@
        fun (nameStr: int64) ->
            if (nameStr &&& 7L) = 0L && nameStr <> 0L then
                let absPtr = nameStr + QMarkers.heapBase()
                if load8i absPtr = 1L then
                    let s = Str.open_ (int32 nameStr)
                    let strLen = Str.length s
                    let mutable i = 0L
                    let mutable h = 0xcbf29ce484222325L
                    while i < strLen do
                        h <- (h ^^^ (Str.get s i)) * 0x100000001b3L
                        i <- i + 1L
                    h
                else
                    0L
            else
                0L
    @>
    defineBuiltin "string_hash_value" quot.Raw

// ============================================================================
// QuoteLang Builtins for Runtime Context Management
// ============================================================================

/// Exact generational minor collection.
/// Live young objects are promoted into old-gen; the next young from-space starts empty.
/// Parameters: stackTop, stackBottom.
let createGcCollectBuiltin (ctxAddr: int64) : Builtin =
    let allocPtrOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AllocPtr"))
    let allocEndOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AllocEnd"))
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let icDataBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ICDataBase"))
    let icSlotCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ICSlotCount"))
    let invalidICShapeId = 0xDEADBEEFL
    let youngFromBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("YoungFromBase"))
    let youngToBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("YoungToBase"))
    let youngSizeOffset = int64 (Marshal.OffsetOf<RuntimeContext>("YoungSize"))
    let oldGenBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("OldGenBase"))
    let oldAllocPtrOffset = int64 (Marshal.OffsetOf<RuntimeContext>("OldAllocPtr"))
    let oldGenEndOffset = int64 (Marshal.OffsetOf<RuntimeContext>("OldGenEnd"))
    let cardTableBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("CardTableBase"))
    let dirtyCardMinOffset = int64 (Marshal.OffsetOf<RuntimeContext>("DirtyCardMin"))
    let dirtyCardMaxOffset = int64 (Marshal.OffsetOf<RuntimeContext>("DirtyCardMax"))
    let gcRootSpillBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("GcRootSpillBase"))
    let gcRootSpillCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("GcRootSpillCount"))
    let microtaskQueueHeadOffset = int64 (Marshal.OffsetOf<RuntimeContext>("MicrotaskQueueHead"))
    let microtaskQueueTailOffset = int64 (Marshal.OffsetOf<RuntimeContext>("MicrotaskQueueTail"))
    let globalThisOffset = int64 (Marshal.OffsetOf<RuntimeContext>("GlobalThis"))
    let validityCellBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ValidityCellBase"))
    let functionProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("FunctionProtoAddr"))
    let stringProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("StringProtoAddr"))
    let numberProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NumberProtoAddr"))
    let booleanProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("BooleanProtoAddr"))
    let arrayProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ArrayProtoAddr"))
    let typeErrorNullOffset = int64 (Marshal.OffsetOf<RuntimeContext>("TypeErrorNullValue"))
    let typeErrorUndefinedOffset = int64 (Marshal.OffsetOf<RuntimeContext>("TypeErrorUndefinedValue"))
    let objectProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ObjectProtoAddr"))
    let accessorGetterFnOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorGetterFn"))
    let accessorThisObjOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorThisObj"))
    let regexpProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RegExpProtoAddr"))
    let accessorSetterFnOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterFn"))
    let accessorSetterThisObjOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterThisObj"))
    let accessorSetterValueOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterValue"))
    let proxyTargetOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ProxyTarget"))
    let proxyPropKeyOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ProxyPropKey"))
    let proxyReceiverOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ProxyReceiver"))
    let runtimeScratchRoot0Offset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot0"))
    let runtimeScratchRoot1Offset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot1"))
    let runtimeScratchRoot2Offset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot2"))
    let runtimeScratchRoot3Offset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot3"))
    let runtimeScratchRoot4Offset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot4"))
    let runtimeScratchRoot5Offset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot5"))
    let runtimeScratchRoot6Offset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot6"))
    let nativeRootTableBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NativeRootTableBase"))
    let nativeRootCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NativeRootCount"))
    let dynPropEntriesBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("DynPropEntriesBase"))
    let dynPropCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("DynPropCount"))
    let accessorSetterOverflowEntriesBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterOverflowEntriesBase"))
    let accessorSetterOverflowCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterOverflowCount"))
    let fetchResponseFactoryOffset = int64 (Marshal.OffsetOf<RuntimeContext>("FetchResponseFactory"))
    let fetchCompleteHandlerOffset = int64 (Marshal.OffsetOf<RuntimeContext>("FetchCompleteHandler"))
    let wsDispatchHandlerOffset = int64 (Marshal.OffsetOf<RuntimeContext>("WsDispatchHandler"))
    let typedArraySetFnOffset = int64 (Marshal.OffsetOf<RuntimeContext>("TypedArraySetFn"))
    let typedArraySubarrayFnOffset = int64 (Marshal.OffsetOf<RuntimeContext>("TypedArraySubarrayFn"))
    let typedArraySliceFnOffset = int64 (Marshal.OffsetOf<RuntimeContext>("TypedArraySliceFn"))
    let domNodeForHandleFunctionOffset = int64 (Marshal.OffsetOf<RuntimeContext>("DomNodeForHandleFunction"))
    let domHostHandleOfFunctionOffset = int64 (Marshal.OffsetOf<RuntimeContext>("DomHostHandleOfFunction"))
    let domScriptDidLoadHandlerOffset = int64 (Marshal.OffsetOf<RuntimeContext>("DomScriptDidLoadHandler"))
    let timerRunForFunctionOffset = int64 (Marshal.OffsetOf<RuntimeContext>("TimerRunForFunction"))
    let runtimeContextHeapSlotsBaseOffset = Js.IR.RuntimeContextLayout.RuntimeContextHeapSlotsBase
    let runtimeContextHeapSlotCount = Js.IR.RuntimeContextLayout.RuntimeContextHeapSlotCount
    let shapeTableBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let shapeCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeCount"))
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameStrOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let descSlotsPerShapeBlock = int64 (MaxPropsPerBlock + 1)
    let shapeDescSize = int64 ShapeDescriptorSize
    let forwardMarker = 7L
    // Array layout offsets derived from struct layout (no hand-maintained offsets).
    let largeArrayLengthOff = int64 (Marshal.OffsetOf<Js.QuoteLang.TypedPtr.JsLargeArrayHeader>("Length"))
    let largeArrayMapRefOff = int64 (Marshal.OffsetOf<Js.QuoteLang.TypedPtr.JsLargeArrayHeader>("MapRef"))
    let smallArrayCompanionOff = int64 (Marshal.OffsetOf<Js.QuoteLang.TypedPtr.JsArrayHeader>("Companion"))
    let dynMapTag = Js.QuoteLang.TypedPtr.Offsets.DynMapTag
    let dynMapSize = (Js.QuoteLang.TypedPtr.Offsets.DynMapSize + 7L) &&& ~~~7L
    let dynMapFlagsOff = Js.QuoteLang.TypedPtr.Offsets.DynMapFlags
    let quot = <@
        fun (_currentRbp: int64) (_currentRsp: int64) ->
            let youngFromBase = load64i (ctxAddr + youngFromBaseOffset)
            let youngToBase = load64i (ctxAddr + youngToBaseOffset)
            let youngSize = load64i (ctxAddr + youngSizeOffset)
            let youngFromEnd = youngFromBase + youngSize
            let youngToEnd = youngToBase + youngSize
            let heapBase = load64i (ctxAddr + heapBaseOffset)
            let oldGenBase = load64i (ctxAddr + oldGenBaseOffset)
            let oldGenEnd = load64i (ctxAddr + oldGenEndOffset)
            let oldAllocPtrAddr = ctxAddr + oldAllocPtrOffset
            let oldAllocStart = load64i oldAllocPtrAddr
            let cardTableBase = load64i (ctxAddr + cardTableBaseOffset)
            let dirtyCardMin = load64i (ctxAddr + dirtyCardMinOffset)
            let dirtyCardMax = load64i (ctxAddr + dirtyCardMaxOffset)
            let freePtrAddr = ctxAddr + allocPtrOffset
            store64i freePtrAddr (youngToBase + 8L) |> ignore

            let rec objectSizeAt (absPtr: int64) : int64 =
                let header = int64 (load32i absPtr)
                let tag = header &&& 0xFFL
                let slotCount = (header >>> 16) &&& 0xFFFFL
                let stringLen = header >>> 8
                if tag = 6L then
                    let bcLen = int64 (load32i (absPtr + 8L))
                    (16L + bcLen + 7L) &&& ~~~7L
                elif tag = 0L then 16L
                elif tag = 1L then (4L + stringLen * 2L + 7L) &&& ~~~7L
                elif tag = 4L then
                    let capOrCompanion = load32i (absPtr + 4L)
                    let capacity =
                        if (capOrCompanion &&& 7) = 1 then
                            let rawCapacity = int64 (decodeSmi capOrCompanion)
                            if rawCapacity > slotCount then rawCapacity else slotCount
                        else slotCount
                    (8L + capacity * 4L + 7L) &&& ~~~7L
                elif tag = 5L then 8L
                elif tag = dynMapTag then dynMapSize
                else (4L + slotCount * 4L + 7L) &&& ~~~7L

            let rec forwardVal (heapBase: int64) (youngFromBase: int64) (youngFromEnd: int64) (freePtrAddr: int64) (youngToEnd: int64) (oldAllocPtrAddr: int64) (oldGenEnd: int64) (oldVal: int64) : int64 =
                if oldVal = 0L || (oldVal &&& 7L) <> 0L then oldVal
                else
                    let absPtr = oldVal + heapBase
                    if absPtr < youngFromBase || absPtr >= youngFromEnd then oldVal
                    else
                        let header = int64 (load32i absPtr)
                        let htag = header &&& 0xFFL
                        if htag = forwardMarker then
                            let forwarded = int64 (load32i (absPtr + 4L))
                            let forwardedAbs = forwarded + heapBase
                            if forwarded <> oldVal && forwardedAbs >= youngFromBase && forwardedAbs < youngFromEnd then
                                forwardVal heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd forwarded
                            else
                                forwarded
                        else
                            let objSize = objectSizeAt absPtr
                            let oldDest = load64i oldAllocPtrAddr
                            let youngDest = load64i freePtrAddr
                            let canPromote = objSize > 0L && oldDest + objSize <= oldGenEnd
                            let canCopyYoung = objSize > 0L && youngDest + objSize <= youngToEnd
                            let newAbsPtr =
                                if canPromote then oldDest
                                elif canCopyYoung then youngDest
                                else 0L
                            if newAbsPtr = 0L then oldVal
                            else
                                let mutable i = 0L
                                while i < objSize do
                                    store8i (newAbsPtr + i) (load8i (absPtr + i)) |> ignore
                                    i <- i + 1L
                                let newFree = newAbsPtr + objSize
                                if canPromote then store64i oldAllocPtrAddr newFree |> ignore
                                else store64i freePtrAddr newFree |> ignore
                                store32i absPtr (int32 forwardMarker) |> ignore
                                let newCompressed = newAbsPtr - heapBase
                                store32i (absPtr + 4L) (int32 newCompressed) |> ignore
                                newCompressed

            let rec rewriteRoot32 (heapBase: int64) (youngFromBase: int64) (youngFromEnd: int64) (freePtrAddr: int64) (youngToEnd: int64) (oldAllocPtrAddr: int64) (oldGenEnd: int64) (slotAddr: int64) =
                let oldVal = int64 (load32i slotAddr)
                let newVal = forwardVal heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd oldVal
                if newVal <> oldVal then store32i slotAddr (int32 newVal) |> ignore

            let rec rewriteRoot64 (heapBase: int64) (youngFromBase: int64) (youngFromEnd: int64) (freePtrAddr: int64) (youngToEnd: int64) (oldAllocPtrAddr: int64) (oldGenEnd: int64) (slotAddr: int64) =
                let oldVal = load64i slotAddr
                let newVal = forwardVal heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd oldVal
                if newVal <> oldVal then store64i slotAddr newVal |> ignore

            let rec scanObject (heapBase: int64) (youngFromBase: int64) (youngFromEnd: int64) (freePtrAddr: int64) (youngToEnd: int64) (oldAllocPtrAddr: int64) (oldGenEnd: int64) (scanPtr: int64) =
                let header = int64 (load32i scanPtr)
                let tag = header &&& 0xFFL
                let magic = (header >>> 8) &&& 0xFFL
                let slotCount = (header >>> 16) &&& 0xFFFFL
                if tag = 6L then
                    rewriteRoot32 heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd (scanPtr + 12L)
                elif magic = 0x42L then
                    let mutable startOff = 0L
                    let mutable scanCount = 0L
                    if tag = 2L then
                        startOff <- 8L
                        // Object gcSlotCount includes the shape id plus value
                        // slots.  Starting at offset 8 skips the shape id, so
                        // scan valueSlotCount = slotCount - 1.  The final value
                        // slot is the engine-private hidden-storage reference
                        // and is included in that range.
                        scanCount <- if slotCount > 0L then slotCount - 1L else 0L
                    elif tag = 3L then
                        startOff <- 8L
                        scanCount <- if slotCount > 0L then slotCount - 1L else 0L
                    elif tag = 4L then
                        // Small array: length in header bits 16-31, scan companion(+4)
                        // + elements(+8). Large array (length bits == 0xFFFF sentinel):
                        // flat layout with raw length@+4 and capacity@+8 (not heap refs,
                        // skipped), elements@+12.
                        if slotCount = 0xFFFFL then
                            // Scan the dynamic-map ref slot then the elements (both heap refs).
                            startOff <- largeArrayMapRefOff
                            scanCount <- ((int64 (load32i (scanPtr + largeArrayLengthOff))) &&& 0x7FFFFFFFL) + 1L
                        else
                            startOff <- smallArrayCompanionOff
                            scanCount <- slotCount + 1L
                    elif tag = 5L then
                        startOff <- 4L
                        scanCount <- 1L
                    elif tag = 8L then
                        // Out-of-line props array: [packed:cap@16-31][slot0][slot1]...
                        // Scan all `capacity` value slots (prop values may be heap refs).
                        startOff <- 4L
                        scanCount <- slotCount
                    elif tag = dynMapTag then
                        // Scan optional flags array, count/capacity smis, and buckets ref.
                        startOff <- dynMapFlagsOff
                        scanCount <- 4L
                    let mutable i = 0L
                    while i < scanCount do
                        rewriteRoot32 heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd (scanPtr + startOff + i * 4L)
                        i <- i + 1L

            let rec cardIndexFor (heapBase: int64) (absPtr: int64) : int64 =
                (absPtr - heapBase) >>> 9

            let rec isCardDirty (cardTableBase: int64) (cardIdx: int64) : bool =
                load8i (cardTableBase + cardIdx) <> 0L

            let rec objectTouchesDirtyCard (heapBase: int64) (cardTableBase: int64) (objPtr: int64) (objSize: int64) : bool =
                let firstCard = cardIndexFor heapBase objPtr
                let lastCard = cardIndexFor heapBase (objPtr + objSize - 1L)
                let mutable ci = firstCard
                let mutable dirty = false
                while ci <= lastCard && not dirty do
                    if isCardDirty cardTableBase ci then dirty <- true
                    ci <- ci + 1L
                dirty

            rewriteRoot32 heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd (ctxAddr + globalThisOffset)
            rewriteRoot64 heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd (ctxAddr + microtaskQueueHeadOffset)
            rewriteRoot64 heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd (ctxAddr + microtaskQueueTailOffset)

            let mutable protoIdx = 0L
            while protoIdx < 11L do
                let off =
                    if protoIdx = 0L then functionProtoOffset
                    elif protoIdx = 1L then stringProtoOffset
                    elif protoIdx = 2L then numberProtoOffset
                    elif protoIdx = 3L then booleanProtoOffset
                    elif protoIdx = 4L then arrayProtoOffset
                    elif protoIdx = 5L then typeErrorNullOffset
                    elif protoIdx = 6L then typeErrorUndefinedOffset
                    elif protoIdx = 7L then objectProtoOffset
                    elif protoIdx = 8L then accessorGetterFnOffset
                    elif protoIdx = 9L then accessorThisObjOffset
                    else regexpProtoOffset
                rewriteRoot64 heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd (ctxAddr + off)
                protoIdx <- protoIdx + 1L

            let mutable accIdx = 0L
            while accIdx < 3L do
                let off =
                    if accIdx = 0L then accessorSetterFnOffset
                    elif accIdx = 1L then accessorSetterThisObjOffset
                    else accessorSetterValueOffset
                rewriteRoot64 heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd (ctxAddr + off)
                accIdx <- accIdx + 1L

            let mutable proxyIdx = 0L
            while proxyIdx < 3L do
                let off =
                    if proxyIdx = 0L then proxyTargetOffset
                    elif proxyIdx = 1L then proxyPropKeyOffset
                    else proxyReceiverOffset
                rewriteRoot64 heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd (ctxAddr + off)
                proxyIdx <- proxyIdx + 1L

            let mutable scratchIdx = 0L
            while scratchIdx < 7L do
                let off =
                    if scratchIdx = 0L then runtimeScratchRoot0Offset
                    elif scratchIdx = 1L then runtimeScratchRoot1Offset
                    elif scratchIdx = 2L then runtimeScratchRoot2Offset
                    elif scratchIdx = 3L then runtimeScratchRoot3Offset
                    elif scratchIdx = 4L then runtimeScratchRoot4Offset
                    elif scratchIdx = 5L then runtimeScratchRoot5Offset
                    else runtimeScratchRoot6Offset
                rewriteRoot64 heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd (ctxAddr + off)
                scratchIdx <- scratchIdx + 1L

            rewriteRoot64 heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd (ctxAddr + typedArraySetFnOffset)
            rewriteRoot64 heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd (ctxAddr + typedArraySubarrayFnOffset)
            rewriteRoot64 heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd (ctxAddr + typedArraySliceFnOffset)

            let mutable bridgeCallbackIdx = 0L
            while bridgeCallbackIdx < 7L do
                let off =
                    if bridgeCallbackIdx = 0L then fetchResponseFactoryOffset
                    elif bridgeCallbackIdx = 1L then fetchCompleteHandlerOffset
                    elif bridgeCallbackIdx = 2L then wsDispatchHandlerOffset
                    elif bridgeCallbackIdx = 3L then domNodeForHandleFunctionOffset
                    elif bridgeCallbackIdx = 4L then domHostHandleOfFunctionOffset
                    elif bridgeCallbackIdx = 5L then domScriptDidLoadHandlerOffset
                    else timerRunForFunctionOffset
                rewriteRoot64 heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd (ctxAddr + off)
                bridgeCallbackIdx <- bridgeCallbackIdx + 1L

            let mutable contextSlotIdx = 0L
            while contextSlotIdx < runtimeContextHeapSlotCount do
                rewriteRoot64
                    heapBase
                    youngFromBase
                    youngFromEnd
                    freePtrAddr
                    youngToEnd
                    oldAllocPtrAddr
                    oldGenEnd
                    (ctxAddr + runtimeContextHeapSlotsBaseOffset + contextSlotIdx * 8L)
                contextSlotIdx <- contextSlotIdx + 1L

            let nativeRootBase = load64i (ctxAddr + nativeRootTableBaseOffset)
            let nativeRootCount = load64i (ctxAddr + nativeRootCountOffset)
            let mutable nri = 0L
            while nri < nativeRootCount do
                rewriteRoot64 heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd (nativeRootBase + nri * 8L)
                nri <- nri + 1L

            let dynEntriesBase = load64i (ctxAddr + dynPropEntriesBaseOffset)
            let dynEntryCount = load64i (ctxAddr + dynPropCountOffset)
            let mutable dynIdx = 0L
            while dynIdx < dynEntryCount do
                let dynEntry = dynEntriesBase + dynIdx * int64 NativeDynamicPropEntrySize
                rewriteRoot64 heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd (dynEntry + 8L)
                rewriteRoot64 heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd (dynEntry + 16L)
                rewriteRoot64 heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd (dynEntry + 24L)
                dynIdx <- dynIdx + 1L

            let accessorSetterOverflowEntriesBase = load64i (ctxAddr + accessorSetterOverflowEntriesBaseOffset)
            let accessorSetterOverflowCount = load64i (ctxAddr + accessorSetterOverflowCountOffset)
            let mutable accessorSetterOverflowIdx = 0L
            while accessorSetterOverflowIdx < accessorSetterOverflowCount do
                let entry = accessorSetterOverflowEntriesBase + accessorSetterOverflowIdx * int64 NativeAccessorSetterOverflowEntrySize
                rewriteRoot64 heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd (entry + 8L)
                rewriteRoot64 heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd (entry + 16L)
                rewriteRoot64 heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd (entry + 24L)
                accessorSetterOverflowIdx <- accessorSetterOverflowIdx + 1L

            let mutable rootFrame = load64i (ctxAddr + gcRootSpillBaseOffset)
            while rootFrame <> 0L do
                let prevFrame = load64i rootFrame
                let rootCount = load64i (rootFrame + 8L)
                let mutable gri = 0L
                while gri < rootCount do
                    rewriteRoot64 heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd (rootFrame + 16L + gri * 8L)
                    gri <- gri + 1L
                rootFrame <- prevFrame

            let shapeTableBase = load64i (ctxAddr + shapeTableBaseOffset)
            let shapeCount = load64i (ctxAddr + shapeCountOffset)
            let mutable shapeIdx = 0L
            while shapeIdx < shapeCount do
                let blockBase = shapeTableBase + shapeIdx * shapeDescSize
                let mutable descIdx = 0L
                while descIdx < descSlotsPerShapeBlock do
                    rewriteRoot32 heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd (blockBase + shapeHeaderSize + descIdx * propDescSize + descNameStrOffset)
                    descIdx <- descIdx + 1L
                shapeIdx <- shapeIdx + 1L

            let mutable dirtyScanDone = false
            let mutable youngScanPtr = youngToBase + 8L
            let mutable oldScanPtr = oldAllocStart
            while (not dirtyScanDone) || youngScanPtr < load64i freePtrAddr || oldScanPtr < load64i oldAllocPtrAddr do
                while youngScanPtr < load64i freePtrAddr do
                    let objSize = objectSizeAt youngScanPtr
                    scanObject heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd youngScanPtr
                    youngScanPtr <- youngScanPtr + objSize
                while oldScanPtr < load64i oldAllocPtrAddr do
                    let objSize = objectSizeAt oldScanPtr
                    scanObject heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd oldScanPtr
                    oldScanPtr <- oldScanPtr + objSize
                if not dirtyScanDone then
                    if dirtyCardMin >= 0L && dirtyCardMax >= dirtyCardMin then
                        let dirtyAbsStart = heapBase + (dirtyCardMin <<< 9)
                        let dirtyAbsEnd = heapBase + ((dirtyCardMax + 1L) <<< 9)
                        let mutable oldPtr = oldGenBase
                        while oldPtr < oldAllocStart && oldPtr < dirtyAbsEnd do
                            let objSize = objectSizeAt oldPtr
                            let objEnd = oldPtr + objSize
                            if objSize > 0L && objEnd > dirtyAbsStart && objectTouchesDirtyCard heapBase cardTableBase oldPtr objSize then
                                scanObject heapBase youngFromBase youngFromEnd freePtrAddr youngToEnd oldAllocPtrAddr oldGenEnd oldPtr
                            oldPtr <- objEnd
                    dirtyScanDone <- true

            let icDataBase = load64i (ctxAddr + icDataBaseOffset)
            let icSlotCount = load64i (ctxAddr + icSlotCountOffset)
            let mutable ici = 0L
            while ici < icSlotCount do
                let icAddr = icDataBase + ici * int64 ICDataSlotSize
                let icData = ptr<NamedICData> icAddr
                let payload = icData .*-> fun ic -> ic.Payload
                (payload .*-> fun p -> p.EntryCount) *<- 0
                (payload .*-> fun p -> p.State) *<- 0
                let clearEntry (entry: Ptr<PolyICEntry>) =
                    (entry .*-> fun e -> e.ShapeId) *<- invalidICShapeId
                    (entry .*-> fun e -> e.ByteOffset) *<- 0
                    (entry .*-> fun e -> e.ProtoValidity) *<- 0
                clearEntry (payload .*-> fun p -> p.Entry0)
                clearEntry (payload .*-> fun p -> p.Entry1)
                clearEntry (payload .*-> fun p -> p.Entry2)
                clearEntry (payload .*-> fun p -> p.Entry3)
                ici <- ici + 1L

            let mutable clearCard = 0L
            let clearCardCount = ((oldGenEnd - heapBase) + 511L) >>> 9
            while clearCard < clearCardCount do
                store8i (cardTableBase + clearCard) 0L |> ignore
                clearCard <- clearCard + 1L
            store64i (ctxAddr + dirtyCardMinOffset) -1L |> ignore
            store64i (ctxAddr + dirtyCardMaxOffset) -1L |> ignore

            let freePtr = load64i freePtrAddr
            store64i freePtrAddr freePtr |> ignore
            store64i (ctxAddr + youngFromBaseOffset) youngToBase |> ignore
            store64i (ctxAddr + youngToBaseOffset) youngFromBase |> ignore
            store64i (ctxAddr + allocEndOffset) (youngToBase + youngSize) |> ignore
            freePtr - youngToBase
    @>
    defineBuiltin "gc_collect_minor" quot.Raw

/// Allocate a shape in the shape table
/// Parameters: ctxAddr, propCount
/// Returns: shapeId
/// ObjectSize uses 32-bit layout: 4 + propCount * 4 (rounded up to 8)
let createAllocateShapeBuiltin (ctxAddr: int64) : Builtin =
    let shapeCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeCount"))
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let objectSizeFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("ObjectSize"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeAllocBuiltinCounterAddr = shapeAllocBuiltinAddr

    let quot = <@
        fun (propCount: int64) ->
            // Read current shape count (this becomes the new shape ID)
            let shapeId = load64i(ctxAddr + shapeCountOffset)

            // Increment shape count
            store64i(ctxAddr + shapeCountOffset) (shapeId + 1L) |> ignore
            store64i shapeAllocBuiltinCounterAddr (load64i shapeAllocBuiltinCounterAddr + 1L) |> ignore

            // Get shape table base
            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)

            // Calculate shape descriptor address
            let shapeDescAddr = shapeTableBase + shapeId * shapeDescSize

            // Initialize header: PropCount
            store32i(shapeDescAddr + propCountFieldOffset) (int32 propCount) |> ignore

            // Initialize header: ObjectSize = 8 + propCount * 4 (4-byte header + 4-byte shapeId + 32-bit slots)
            // Round up to 8-byte alignment: (rawSize + 7) & ~7
            let rawSize = 8L + propCount * 4L
            let objSize = (rawSize + 7L) &&& ~~~7L
            store32i(shapeDescAddr + objectSizeFieldOffset) (int32 objSize) |> ignore

            shapeId
    @>
    defineBuiltin "allocate_shape" quot.Raw

/// Add a property descriptor to a shape
/// Parameters: shapeDescAddr, propIndex, nameHash, slotIndex
let createAddPropDescBuiltin () : Builtin =
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let nameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let slotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))

    let quot = <@
        fun (shapeDescAddr: int64) (propIndex: int64) (nameHash: int64) (slotIndex: int64) ->
            // Calculate descriptor address
            let descAddr = shapeDescAddr + shapeHeaderSize + propIndex * propDescSize

            // Write NameHash
            store64i(descAddr + nameHashOffset) nameHash |> ignore

            // Write SlotIndex
            store32i(descAddr + slotIndexOffset) (int32 slotIndex) |> ignore

            0L  // Return unit
    @>
    defineBuiltin "add_prop_desc" quot.Raw

// Dictionary-mode builtins. A "dict-mode" object is an ordinary heap object
// (tag 2) whose ShapeId field carries the dict marker bit (value 4) instead of
// a real shape index. Its named properties live in an inline open-addressing
// hash table backed by a GC-managed Arr buffer, so adding the Nth key is O(1)
// amortized instead of allocating an O(N)-copy shape. See createObjDict*Builtin.
let objDictInsert (obj: int64) (nameStr: int64) (value: int64) : int64 = builtinStub "objDictInsert"
let objDynMapSet (obj: int64) (nameStr: int64) (value: int64) : int64 = builtinStub "objDynMapSet"
let objDynMapSetFlags (obj: int64) (nameStr: int64) (flags: int64) : int64 = builtinStub "objDynMapSetFlags"
let objDynMapLiveCount (obj: int64) : int64 = builtinStub "objDynMapLiveCount"
let objDynMapEntryAt (obj: int64) (n: int64) (wantValue: int64) : int64 = builtinStub "objDynMapEntryAt"
let objSetComputedKey (obj: int64) (nameStr: int64) (value: int64) : int64 = builtinStub "objSetComputedKey"
// Declared here (before obj_set_prop) so obj_set_prop's tiered named tail can call it.
let objSetNamedObjectPropExisting (obj: int64) (nameStr: int64) (value: int64) : int64 = builtinStub "objSetNamedObjectPropExisting"
let name_symbol_try_find_by_string (nameStr: int64) : int64 = builtinStub "name_symbol_try_find_by_string"
let dyn_prop_get (obj: int64) (keyStr: int64) : int64 = builtinStub "dyn_prop_get"
let dyn_prop_set_direct (obj: int64) (keyStr: int64) (value: int64) : int64 = builtinStub "dyn_prop_set_direct"
let dyn_prop_set (obj: int64) (keyStr: int64) (value: int64) : int64 = builtinStub "dyn_prop_set"
let hidden_slot_get (obj: int64) (slotId: int64) : int64 = builtinStub "hidden_slot_get"
let hidden_slot_get_ic (obj: int64) (slotId: int64) (cacheIndex: int64) : int64 = builtinStub "hidden_slot_get_ic"
let hidden_slot_set (obj: int64) (slotId: int64) (value: int64) : int64 = builtinStub "hidden_slot_set"
let obj_get_accessor_setter (obj: int64) (nameStr: int64) : int64 = builtinStub "obj_get_accessor_setter"
let obj_set_accessor_setter (obj: int64) (nameStr: int64) (setter: int64) : int64 = builtinStub "obj_set_accessor_setter"
let obj_get_by_val (obj: int64) (key: int64) : int64 = builtinStub "obj_get_by_val"
let obj_set_by_val (obj: int64) (key: int64) (value: int64) : int64 = builtinStub "obj_set_by_val"
let obj_set_prop_flags (obj: int64) (nameStr: int64) (flags: int64) : int64 = builtinStub "obj_set_prop_flags"
let objDefineOwnPropertyByNameFlags (obj: int64) (nameStr: int64) (value: int64) (setter: int64) (flags: int64) : int64 = builtinStub "objDefineOwnPropertyByNameFlags"
let objDeleteOwnByNameFast (obj: int64) (nameStr: int64) : int64 = builtinStub "objDeleteOwnByNameFast"
let symbol_to_key (sym: int64) : int64 = builtinStub "symbol_to_key"
let obj_keys (obj: int64) : int64 = builtinStub "obj_keys"
let obj_keys_enum (obj: int64) : int64 = builtinStub "obj_keys_enum"
let obj_symbol_keys (obj: int64) : int64 = builtinStub "obj_symbol_keys"
let arr_is_array (obj: int64) : int64 = builtinStub "arr_is_array"
let proxy_get_target (obj: int64) : int64 = builtinStub "proxy_get_target"
let arr_len_smi (arr: int64) : int64 = builtinStub "arr_len_smi"
let arr_get (arr: int64) (idx: int64) : int64 = builtinStub "arr_get"
let arr_get_index (arr: int64) (idx: int64) : int64 = builtinStub "arr_get_index"
let arr_set (arr: int64) (idx: int64) (value: int64) : int64 = builtinStub "arr_set"
let method_arr_push (arr: int64) (value: int64) : int64 = builtinStub "method_arr_push"
let js_object_define_property (_this: int64) (obj: int64) (nameStr: int64) (desc: int64) : int64 = builtinStub "js_object_define_property"

/// Set a property on an object by string name at runtime
/// Hashes the string, creates a new shape with the property, writes value
/// Parameters: obj (heap offset), nameStr (tagged string ptr), value, slotIdx (which slot to use)
/// ctxAddr is baked in as a constant
/// Returns: the value
let createObjSetPropBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let shapeCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeCount"))
    let globalThisOffset = int64 (Marshal.OffsetOf<RuntimeContext>("GlobalThis"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let objectSizeFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("ObjectSize"))
    let flagsFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("Flags"))
    let validityCellIdxFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("ValidityCellIdx"))
    let validityCellBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ValidityCellBase"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let descNameStrOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let descNameSymbolOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameSymbol"))
    let descNameSymbolOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameSymbol"))
    let heapTagObject = 2L
    let maxPB = int64 MaxPropsPerBlock
    let companionSlots = int64 Js.Object.JsObject.MAX_SLOTS
    let protoNameHash = hashPropertyName "__proto__"
    let accessorSetterFnOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterFn"))
    let accessorSetterThisObjOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterThisObj"))
    let accessorSetterValueOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterValue"))
    let nameTableBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NameTableBase"))
    let nameTableCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NameTableCount"))
    let currentNameSymbolOffset = int64 (Marshal.OffsetOf<RuntimeContext>("CurrentNameSymbol"))
    let proxyTargetOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ProxyTarget"))
    let proxyPropKeyOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ProxyPropKey"))
    let proxyReceiverOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ProxyReceiver"))
    let propertyLookupFoundOffset = int64 (Marshal.OffsetOf<RuntimeContext>("PropertyLookupFound"))
    // Shape transition cache: stored in tail of each 32KB shape descriptor
    // Layout at offset 32256: [TransitionCount:i32][pad:i32][Entry0:16B][Entry1:16B]...
    // Each entry: [NameHash:i64][ChildShapeTableIdx:i64]
    let transitionAreaOffsetL = int64 (ShapeDescriptorSize - 16)
    let maxTransitionsL = 0L
    // Max propCount before property descriptors overlap the transition cache area
    // (transitionAreaOffset - headerSize) / propDescSize = (3584 - 16) / 16 = 223
    let maxPropsForTransCacheL = -1L

    let allocPtrOffset = 0L  // ContextOffsets.AllocPtr
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let cardTableBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("CardTableBase"))
    let youngFromBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("YoungFromBase"))
    let youngSizeOffset = int64 (Marshal.OffsetOf<RuntimeContext>("YoungSize"))
    let oldGenBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("OldGenBase"))
    let oldGenEndOffset = int64 (Marshal.OffsetOf<RuntimeContext>("OldGenEnd"))
    let dirtyCardMinOffset = int64 (Marshal.OffsetOf<RuntimeContext>("DirtyCardMin"))
    let dirtyCardMaxOffset = int64 (Marshal.OffsetOf<RuntimeContext>("DirtyCardMax"))
    let computedFlagAddr = computedKeyWriteFlagAddr
    let objSetPropCounterAddr = builtinPerfAddr 3
    let setLengthCounterAddr = builtinPerfAddr 5
    let setYtCounterAddr = builtinPerfAddr 7
    let setSchedulerCounterAddr = builtinPerfAddr 9
    let setInstanceCounterAddr = builtinPerfAddr 11
    let setInitializedCounterAddr = builtinPerfAddr 13
    let setNumericCounterAddr = builtinPerfAddr 15
    let perfEnabledAddr = builtinPerfEnabledAddr
    let objSetPropComputedCounterAddr = objSetPropComputedAddr
    let shapeAllocCompanionNewCounterAddr = shapeAllocCompanionNewAddr
    let shapeAllocCompanionOverflowCounterAddr = shapeAllocCompanionOverflowAddr
    let largeArrayLengthSentinel = Js.QuoteLang.TypedPtr.Offsets.LargeArrayLengthSentinel
    let largeArrayMapRefOffset = int64 (Marshal.OffsetOf<Js.QuoteLang.TypedPtr.JsLargeArrayHeader>("MapRef"))

    let quot = <@
        fun (obj: int64) (nameStr: int64) (value: int64) ->
            let perfEnabled = load64i perfEnabledAddr <> 0L
            if perfEnabled then
                store64i objSetPropCounterAddr (load64i objSetPropCounterAddr + 1L) |> ignore
            // Syntax-directed computed-vs-named signal: captured into a local at
            // entry (reentrancy-safe) and reset, so any reentrant write sets/reads
            // its own flag. 1 = computed o[expr] (prefer dynamic map for new keys),
            // 0 = named o.foo (prefer shape). Set by the BaselineV4 by-val word.
            let computedKeyWrite = load64i computedFlagAddr
            store64i computedFlagAddr 0L |> ignore
            if perfEnabled && computedKeyWrite <> 0L then
                store64i objSetPropComputedCounterAddr (load64i objSetPropComputedCounterAddr + 1L) |> ignore
            let mutable liveNameStr = nameStr
            let isHeapStringKey =
                if (nameStr &&& 7L) <> 0L || nameStr = 0L then
                    false
                else
                    let heapBaseK = load64i(ctxAddr + heapBaseOffset)
                    let allocPtrK = load64i(ctxAddr + allocPtrOffset)
                    let oldGenBaseK = load64i(ctxAddr + oldGenBaseOffset)
                    let oldGenEndK = load64i(ctxAddr + oldGenEndOffset)
                    let managedHeapSizeK = oldGenEndK - heapBaseK
                    let permanentSizeK =
                        let tenth = managedHeapSizeK / 10L
                        if tenth > 32768L then tenth else 32768L
                    let permanentEndK = oldGenEndK + permanentSizeK
                    let isValidStringCandidate candidateAbs =
                        (candidateAbs >= heapBaseK && candidateAbs + 8L <= allocPtrK) ||
                        (candidateAbs >= oldGenBaseK && candidateAbs + 8L <= oldGenEndK) ||
                        (candidateAbs >= oldGenEndK && candidateAbs + 8L <= permanentEndK)
                    let mutable nameAbs = nameStr + QMarkers.heapBase()
                    if not (isValidStringCandidate nameAbs) then
                        false
                    else
                        let mutable validName = 1L
                        let mutable nameHdr = int64 (load32i nameAbs) &&& 0xFFL
                        while nameHdr = 7L && validName = 1L do
                            let fwd = int64 (load32i(nameAbs + 4L))
                            let nextAbs = fwd + QMarkers.heapBase()
                            if not (isValidStringCandidate nextAbs) then
                                validName <- 0L
                            else
                                nameAbs <- nextAbs
                                liveNameStr <- fwd
                                nameHdr <- int64 (load32i nameAbs) &&& 0xFFL
                        validName = 1L && nameHdr = 1L
            if not isHeapStringKey then
                obj_set_by_val obj nameStr value
            else
            if perfEnabled then
                let perfName = Str.open_ (int32 liveNameStr)
                let perfLen = Str.length perfName
                if perfLen = 6L && Str.get perfName 0L = 108L && Str.get perfName 1L = 101L && Str.get perfName 2L = 110L && Str.get perfName 3L = 103L && Str.get perfName 4L = 116L && Str.get perfName 5L = 104L then
                    store64i setLengthCounterAddr (load64i setLengthCounterAddr + 1L) |> ignore
                elif perfLen = 2L && Str.get perfName 0L = 121L && Str.get perfName 1L = 116L then
                    store64i setYtCounterAddr (load64i setYtCounterAddr + 1L) |> ignore
                elif perfLen = 9L && Str.get perfName 0L = 115L && Str.get perfName 1L = 99L && Str.get perfName 2L = 104L && Str.get perfName 3L = 101L && Str.get perfName 4L = 100L && Str.get perfName 5L = 117L && Str.get perfName 6L = 108L && Str.get perfName 7L = 101L && Str.get perfName 8L = 114L then
                    store64i setSchedulerCounterAddr (load64i setSchedulerCounterAddr + 1L) |> ignore
                elif perfLen = 8L && Str.get perfName 0L = 105L && Str.get perfName 1L = 110L && Str.get perfName 2L = 115L && Str.get perfName 3L = 116L && Str.get perfName 4L = 97L && Str.get perfName 5L = 110L && Str.get perfName 6L = 99L && Str.get perfName 7L = 101L then
                    store64i setInstanceCounterAddr (load64i setInstanceCounterAddr + 1L) |> ignore
                elif perfLen = 11L && Str.get perfName 0L = 105L && Str.get perfName 1L = 110L && Str.get perfName 2L = 105L && Str.get perfName 3L = 116L && Str.get perfName 4L = 105L && Str.get perfName 5L = 97L && Str.get perfName 6L = 108L && Str.get perfName 7L = 105L && Str.get perfName 8L = 122L && Str.get perfName 9L = 101L && Str.get perfName 10L = 100L then
                    store64i setInitializedCounterAddr (load64i setInitializedCounterAddr + 1L) |> ignore
                let mutable perfAllDigits = if perfLen > 0L then 1L else 0L
                let mutable perfI = 0L
                while perfI < perfLen && perfAllDigits = 1L do
                    let ch = Str.get perfName perfI
                    if ch < 48L || ch > 57L then perfAllDigits <- 0L
                    perfI <- perfI + 1L
                if perfAllDigits = 1L then
                    store64i setNumericCounterAddr (load64i setNumericCounterAddr + 1L) |> ignore
            // Accessor/proxy dispatch scratch is per-operation state.
            // Start clean so a later sentinel can only observe data written
            // by this exact property set.
            store64i(ctxAddr + accessorSetterFnOffset) 0L |> ignore
            store64i(ctxAddr + accessorSetterThisObjOffset) 0L |> ignore
            store64i(ctxAddr + accessorSetterValueOffset) 0L |> ignore
            store64i(ctxAddr + proxyTargetOffset) 0L |> ignore
            store64i(ctxAddr + proxyPropKeyOffset) 0L |> ignore
            store64i(ctxAddr + proxyReceiverOffset) 0L |> ignore
            store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
            // Guard against non-heap receivers (undefined/null/booleans/smis).
            // Avoid crashing on invalid compressed pointers.
            if (obj &&& 7L) <> 0L || obj = 0L then
                value
            else
            let heapBase0 = load64i(ctxAddr + heapBaseOffset)
            let allocPtr0 = load64i(ctxAddr + allocPtrOffset)
            let oldGenBase0 = load64i(ctxAddr + oldGenBaseOffset)
            let oldGenEnd0 = load64i(ctxAddr + oldGenEndOffset)
            let rawAbsPtr0 = obj + heapBase0
            if (rawAbsPtr0 < heapBase0 || rawAbsPtr0 + 8L > allocPtr0) && (rawAbsPtr0 < oldGenBase0 || rawAbsPtr0 + 8L > oldGenEnd0) then
                value
            else
            // Follow forwarding pointers (tag=7) for relocated arrays/objects
            let mutable rawAbsPtr = rawAbsPtr0
            let mutable headerTag = int64 (load32i rawAbsPtr) &&& 0xFFL
            let mutable validObj = 1L
            while headerTag = 7L && validObj = 1L do
                let fwd = int64 (load32i(rawAbsPtr + 4L))
                let nextAbs = fwd + QMarkers.heapBase()
                if (nextAbs < heapBase0 || nextAbs + 8L > allocPtr0) && (nextAbs < oldGenBase0 || nextAbs + 8L > oldGenEnd0) then
                    validObj <- 0L
                else
                    rawAbsPtr <- nextAbs
                    headerTag <- int64 (load32i rawAbsPtr) &&& 0xFFL
            if validObj = 0L || (headerTag <> 2L && headerTag <> 3L && headerTag <> 4L && headerTag <> 6L) then
                value
            else
            let mutable liveObjOff = rawAbsPtr - QMarkers.heapBase()
            let rec maybeMarkWrite (targetAbsPtr: int64) (storedVal: int64) : int64 =
                if storedVal = 0L || (storedVal &&& 7L) <> 0L then 0L
                else
                    let oldGenBase = load64i(ctxAddr + oldGenBaseOffset)
                    let oldGenEnd = load64i(ctxAddr + oldGenEndOffset)
                    if targetAbsPtr < oldGenBase || targetAbsPtr >= oldGenEnd then 0L
                    else
                        let heapBase2 = load64i(ctxAddr + heapBaseOffset)
                        let childAbs = heapBase2 + storedVal
                        let youngFromBase = load64i(ctxAddr + youngFromBaseOffset)
                        let youngSize = load64i(ctxAddr + youngSizeOffset)
                        if childAbs < youngFromBase || childAbs >= youngFromBase + youngSize then 0L
                        else
                            let cardBase = load64i(ctxAddr + cardTableBaseOffset)
                            let cardIdx = (targetAbsPtr - heapBase2) >>> 9
                            store8i (cardBase + cardIdx) 1 |> ignore
                            let oldMin = load64i(ctxAddr + dirtyCardMinOffset)
                            if oldMin < 0L || cardIdx < oldMin then
                                store64i (ctxAddr + dirtyCardMinOffset) cardIdx |> ignore
                            let oldMax = load64i(ctxAddr + dirtyCardMaxOffset)
                            if oldMax < 0L || cardIdx > oldMax then
                                store64i (ctxAddr + dirtyCardMaxOffset) cardIdx |> ignore
                            0L
            let currentGlobalOff = int64 (load32i(ctxAddr + globalThisOffset))
            let mutable currentGlobalLiveOff = currentGlobalOff
            if currentGlobalLiveOff <> 0L && (currentGlobalLiveOff &&& 7L) = 0L then
                let mutable globalAbs = currentGlobalLiveOff + QMarkers.heapBase()
                let mutable globalTag = int64 (load32i globalAbs) &&& 0xFFL
                while globalTag = 7L do
                    currentGlobalLiveOff <- int64 (load32i(globalAbs + 4L))
                    globalAbs <- currentGlobalLiveOff + QMarkers.heapBase()
                    globalTag <- int64 (load32i globalAbs) &&& 0xFFL
                if currentGlobalLiveOff <> currentGlobalOff then
                    store32i(ctxAddr + globalThisOffset) (int32 currentGlobalLiveOff) |> ignore
            let isGlobalThis =
                currentGlobalLiveOff <> 0L &&
                (currentGlobalLiveOff &&& 7L) = 0L &&
                liveObjOff = currentGlobalLiveOff
            // Check if target is an array (tag=4) — handle numeric index and length
            if headerTag = 4L then
                let s = Str.open_ (int32 liveNameStr)
                let strLen = Str.length s
                // Check for "length" assignment
                if strLen = 6L && Str.get s 0L = 108L && Str.get s 1L = 101L && Str.get s 2L = 110L && Str.get s 3L = 103L && Str.get s 4L = 116L && Str.get s 5L = 104L then
                    // Set array length: decode numeric JS values and update packed header.
                    let newLen =
                        if value &&& 7L = 1L then value >>> 3  // Smi
                        elif value &&& 7L = 0L && value <> 0L then
                            let valueAbs = toAbsolute (int32 value)
                            if load8i valueAbs = 0L then
                                let bits = Num.bits valueAbs
                                let sign = (bits >>> 63) &&& 1L
                                let exp = (bits >>> 52) &&& 0x7FFL
                                let man = bits &&& 0x000FFFFFFFFFFFFFL
                                let intPart =
                                    if exp = 0x7FFL then 0L
                                    elif exp = 0L then 0L
                                    else
                                        let e = exp - 1023L
                                        if e < 0L || e > 62L then 0L
                                        else
                                            let mant = (1L <<< 52) ||| man
                                            if e >= 52L then mant <<< int (e - 52L)
                                            else mant >>> int (52L - e)
                                if sign = 1L then -intPart else intPart
                            else 0L
                        else 0L
                    let oldHeader = int64 (load32i rawAbsPtr)
                    // Large array (length-field sentinel set): length is the 32-bit
                    // field at +4. Small: packed bits 16-31.
                    if ((oldHeader >>> 16) &&& 0xFFFFL) = 0xFFFFL then
                        store32i (rawAbsPtr + 4L) (int32 newLen) |> ignore
                    else
                        store32i rawAbsPtr (int32 ((oldHeader &&& 0xFFFFL) ||| (newLen <<< 16))) |> ignore
                    value
                else
                // Parse numeric index
                let mutable idx = 0L
                let mutable valid = 1L
                let mutable pi = 0L
                if strLen = 0L then valid <- 0L
                while pi < strLen && valid = 1L do
                    let ch = Str.get s pi
                    if ch >= 48L && ch <= 57L then
                        idx <- idx * 10L + (ch - 48L)
                    else valid <- 0L
                    pi <- pi + 1L
                if valid = 1L then
                    if (((int64 (load32i rawAbsPtr)) >>> 16) &&& 0xFFFFL) = 0xFFFFL then
                        // Large flat layout (len32@+4, cap@+8, elems@+12). Mirrors the
                        // small path below but layout-aware, via the discriminating Arr.*.
                        let arrLenL = int64 (load32i (rawAbsPtr + 4L))
                        let curCapL = int64 (load32i (rawAbsPtr + 8L))
                        let newLenL = if idx + 1L > arrLenL then idx + 1L else arrLenL
                        if idx < arrLenL then
                            Arr.set rawAbsPtr idx (int32 value)
                        elif newLenL <= curCapL then
                            let mutable zi = arrLenL
                            while zi < idx do
                                Arr.set rawAbsPtr zi 7
                                zi <- zi + 1L
                            Arr.set rawAbsPtr idx (int32 value)
                            Arr.setLength rawAbsPtr newLenL
                        else
                            let dbl = arrLenL * 2L
                            let c0 = if dbl > newLenL then dbl else newLenL
                            let newCapL = if c0 < 16L then 16L else c0
                            let newArrL = Arr.create newCapL
                            let mutable ci = 0L
                            while ci < arrLenL do
                                Arr.set newArrL ci (Arr.get rawAbsPtr ci)
                                ci <- ci + 1L
                            store32i (newArrL + largeArrayMapRefOffset) (load32i(rawAbsPtr + largeArrayMapRefOffset)) |> ignore
                            while ci < idx do
                                Arr.set newArrL ci 7
                                ci <- ci + 1L
                            Arr.set newArrL idx (int32 value)
                            Arr.setLength newArrL newLenL
                            let newEndL = newArrL + 12L + newCapL * 4L
                            let newAlignedL = (newEndL + 7L) &&& -8L
                            store64i (ctxAddr + allocPtrOffset) newAlignedL |> ignore
                            store32i rawAbsPtr (int32 7L) |> ignore
                            store32i (rawAbsPtr + 4L) (int32 (newArrL - QMarkers.heapBase())) |> ignore
                        value
                    else
                    // Numeric index: write element
                    let arrLen = (int64 (load32i rawAbsPtr)) >>> 16
                    if idx < arrLen then
                        // In-bounds: write directly
                        maybeMarkWrite rawAbsPtr value |> ignore
                        store32i(rawAbsPtr + 8L + idx * 4L) (int32 value) |> ignore
                    else
                        // Extension write: guard against alloc frontier collisions.
                        // Check if array's current end is at the allocation frontier.
                        // If anything was allocated after the array, we must relocate.
                        let arrEnd = rawAbsPtr + 8L + arrLen * 4L
                        let arrEndAligned = (arrEnd + 7L) &&& ~~~7L
                        let cur = load64i(ctxAddr + allocPtrOffset)
                        if arrEndAligned < cur then
                            // Collision: relocate array to allocation frontier and forward old header.
                            let newLen = idx + 1L
                            let newCap = if newLen < 4L then 8L else newLen * 2L
                            let newArr = Arr.create newCap
                            let mutable ci = 0L
                            while ci < arrLen do
                                Arr.set newArr ci (load32i(rawAbsPtr + 8L + ci * 4L))
                                ci <- ci + 1L
                            // Fill gap between old length and new index with array holes.
                            while ci < idx do
                                Arr.set newArr ci 7
                                ci <- ci + 1L
                            // Preserve per-array companion pointer (+4 slot) on relocation.
                            store32i (newArr + 4L) (load32i(rawAbsPtr + 4L)) |> ignore
                            Arr.set newArr idx (int32 value)
                            Arr.setLength newArr newLen
                            let newEnd = newArr + 8L + newCap * 4L
                            let newAligned = (newEnd + 7L) &&& -8L
                            store64i(ctxAddr + allocPtrOffset) newAligned |> ignore
                            store32i rawAbsPtr (int32 7L) |> ignore
                            let newOffset = int32 (newArr - QMarkers.heapBase())
                            store32i (rawAbsPtr + 4L) newOffset |> ignore
                        else
                            // No collision: write in place and grow length.
                            // Fill gap between old length and new index with array holes.
                            let mutable fi = arrLen
                            while fi < idx do
                                store32i(rawAbsPtr + 8L + fi * 4L) 7 |> ignore
                                fi <- fi + 1L
                            maybeMarkWrite rawAbsPtr value |> ignore
                            store32i(rawAbsPtr + 8L + idx * 4L) (int32 value) |> ignore
                            let newLen = idx + 1L
                            let oldHeader = int64 (load32i rawAbsPtr)
                            let newHeader = (oldHeader &&& 0xFFFFL) ||| (newLen <<< 16)
                            store32i rawAbsPtr (int32 newHeader) |> ignore
                            let pastEnd = rawAbsPtr + 8L + newLen * 4L
                            let aligned = (pastEnd + 7L) &&& -8L
                            if aligned > cur then
                                store64i(ctxAddr + allocPtrOffset) aligned |> ignore
                    value
                else
                if (((int64 (load32i rawAbsPtr)) >>> 16) &&& 0xFFFFL) = largeArrayLengthSentinel then
                    // Large-array +4 is Length, not a companion object. Named
                    // expandos live in the per-object dynamic map at MapRef.
                    objDynMapSet liveObjOff liveNameStr value
                else
                    // Non-numeric key: store on per-array companion object at +4.
                    let companionRaw = int64 (load32i(rawAbsPtr + 4L))
                    let companionOff =
                        if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then companionRaw
                        else
                            let cOff = obj_create 2L
                            let arrHdr = ptr<JsArrayHeader> rawAbsPtr
                            writeBarrier arrHdr cOff
                            (arrHdr .*-> fun h -> h.Companion) *<- int32 cOff
                            cOff
                    // Hash property name
                    let s2 = Str.open_ (int32 liveNameStr)
                    let strLen2 = Str.length s2
                    let mutable hashI2 = 0L
                    let mutable hash2 = ~~~0x340d631b7bdddcdaL
                    while hashI2 < strLen2 do
                        hash2 <- (hash2 ^^^ (Str.get s2 hashI2)) * 0x100000001b3L
                        hashI2 <- hashI2 + 1L
                    let compAbs = companionOff + QMarkers.heapBase()
                    let shapeTableBase2 = load64i(ctxAddr + shapeTableOffset)
                    let compShapeId = int64 (load32i(compAbs + 4L))
                    let compTableIdx = compShapeId >>> 8
                    let compDescHdr = Shape.header (shapeTableBase2 + compTableIdx * shapeDescSize)
                    let compPropCount = int64 (Shape.propCountPtr compDescHdr |> deref)
                    let activeCompNameSymbol = load64i(ctxAddr + currentNameSymbolOffset)
                    let compNameTableBase = load64i(ctxAddr + nameTableBaseOffset)
                    let activeCompNameSymbolMatchesName =
                        activeCompNameSymbol > 0L &&
                        activeCompNameSymbol < load64i(ctxAddr + nameTableCountOffset) &&
                        compNameTableBase <> 0L &&
                        int64 (load32i(compNameTableBase + activeCompNameSymbol * 16L)) = liveNameStr
                    let rec scanCompA (blk: Ptr<NativeShapeHeader>) (bj: int64) (j: int64) : int64 =
                        if j < compPropCount then
                            if bj >= int64 Sizes.ShapePropsPerBlock then
                                let nextBlk = Shape.nextBlockPtr blk |> deref |> Shape.header
                                scanCompA nextBlk 0L j
                            else
                                let desc = Shape.propPtr blk bj
                                let descAddr = raw blk + shapeHeaderSize + bj * propDescSize
                                if ShapeProp.nameHashPtr desc |> deref = hash2 then
                                    let rawSI2 = int64 (ShapeProp.slotIndexPtr desc |> deref)
                                    let si = rawSI2 &&& 0xFFFFL
                                    let pFlags2 = (rawSI2 >>> 16) &&& 0xFFL
                                    if (pFlags2 &&& 16L) <> 0L then
                                        let setterFn2 = obj_get_accessor_setter (compAbs - QMarkers.heapBase()) liveNameStr
                                        store64i(ctxAddr + accessorSetterFnOffset) setterFn2 |> ignore
                                        store64i(ctxAddr + accessorSetterThisObjOffset) liveObjOff |> ignore
                                        store64i(ctxAddr + accessorSetterValueOffset) value |> ignore
                                        0x7L
                                    else
                                        let compSlotAddr = int64 (load32i(compAbs + 8L)) + QMarkers.heapBase() + 4L + si * 4L
                                        maybeMarkWrite compSlotAddr value |> ignore
                                        store32i compSlotAddr (int32 value) |> ignore
                                        value
                                else scanCompA blk (bj + 1L) (j + 1L)
                        else -1L
                    let existingComp = scanCompA compDescHdr 0L 0L
                    if existingComp >= 0L then existingComp
                    else
                        let cachedCompIdx = shape_transition_lookup compTableIdx hash2
                        if cachedCompIdx >= 0L then
                            let childShapeId3 = (cachedCompIdx <<< 8) ||| heapTagObject
                            store32i(compAbs + 4L) (int32 childShapeId3) |> ignore
                            let hasProtoSlot3c = int64 (Shape.flagsPtr compDescHdr |> deref) &&& 1L
                            let slotIdx3c = compPropCount + hasProtoSlot3c
                            let compSlotAddr3 = int64 (load32i(compAbs + 8L)) + QMarkers.heapBase() + 4L + slotIdx3c * 4L
                            maybeMarkWrite compSlotAddr3 value |> ignore
                            store32i compSlotAddr3 (int32 value) |> ignore
                            value
                        else
                            let newShapeCounter2 = load64i(ctxAddr + shapeCountOffset)
                            store64i(ctxAddr + shapeCountOffset) (newShapeCounter2 + 1L) |> ignore
                            store64i shapeAllocCompanionNewCounterAddr (load64i shapeAllocCompanionNewCounterAddr + 1L) |> ignore
                            let newShapeId2 = (newShapeCounter2 <<< 8) ||| heapTagObject
                            let newDescHdr2 = Shape.header (shapeTableBase2 + newShapeCounter2 * shapeDescSize)
                            let newPropCount2 = compPropCount + 1L
                            store (Shape.propCountPtr newDescHdr2) (int32 newPropCount2)
                            let hasProtoSlot2 = int64 (Shape.flagsPtr compDescHdr |> deref) &&& 1L
                            let rawSize2 = 8L + (newPropCount2 + hasProtoSlot2) * 4L
                            store (Shape.objectSizePtr newDescHdr2) (int32 ((rawSize2 + 7L) &&& ~~~7L))
                            let oldFlags2 = int64 (Shape.flagsPtr compDescHdr |> deref)
                            let newFlags2 = oldFlags2
                            store (Shape.flagsPtr newDescHdr2) (int32 newFlags2)
                            let oldCellIdx2 = int64 (Shape.validityCellIdxPtr compDescHdr |> deref)
                            if oldCellIdx2 > 0L then
                                store32i(load64i(ctxAddr + validityCellBaseOffset) + oldCellIdx2) 0 |> ignore
                                ()
                            store (Shape.validityCellIdxPtr newDescHdr2) 0
                            let mutable srcBlk2 = compDescHdr
                            let mutable srcJ2 = 0L
                            let mutable dstBlk2 = newDescHdr2
                            let mutable dstJ2 = 0L
                            let mutable ci2 = 0L
                            while ci2 < compPropCount do
                                if srcJ2 >= int64 Sizes.ShapePropsPerBlock then
                                    srcBlk2 <- Shape.nextBlockPtr srcBlk2 |> deref |> Shape.header
                                    srcJ2 <- 0L
                                if dstJ2 >= int64 Sizes.ShapePropsPerBlock then
                                    let ovIdx = load64i(ctxAddr + shapeCountOffset)
                                    store64i(ctxAddr + shapeCountOffset) (ovIdx + 1L) |> ignore
                                    store64i shapeAllocCompanionOverflowCounterAddr (load64i shapeAllocCompanionOverflowCounterAddr + 1L) |> ignore
                                    let ovAddr = load64i(ctxAddr + shapeTableOffset) + ovIdx * shapeDescSize
                                    store (Shape.nextBlockPtr dstBlk2) ovAddr
                                    dstBlk2 <- Shape.header ovAddr
                                    dstJ2 <- 0L
                                let srcDesc2 = Shape.propPtr srcBlk2 srcJ2
                                let dstDesc2 = Shape.propPtr dstBlk2 dstJ2
                                let srcDescAddr2 = raw srcBlk2 + shapeHeaderSize + srcJ2 * propDescSize
                                let dstDescAddr2 = raw dstBlk2 + shapeHeaderSize + dstJ2 * propDescSize
                                store (ShapeProp.nameHashPtr dstDesc2) (ShapeProp.nameHashPtr srcDesc2 |> deref)
                                store (ShapeProp.slotIndexPtr dstDesc2) (ShapeProp.slotIndexPtr srcDesc2 |> deref)
                                store (ShapeProp.nameStrPtr dstDesc2) (ShapeProp.nameStrPtr srcDesc2 |> deref)
                                store32i(dstDescAddr2 + descNameSymbolOffset) (load32i(srcDescAddr2 + descNameSymbolOffset)) |> ignore
                                srcJ2 <- srcJ2 + 1L
                                dstJ2 <- dstJ2 + 1L
                                ci2 <- ci2 + 1L
                            if dstJ2 >= int64 Sizes.ShapePropsPerBlock then
                                let ovIdx2 = load64i(ctxAddr + shapeCountOffset)
                                store64i(ctxAddr + shapeCountOffset) (ovIdx2 + 1L) |> ignore
                                store64i shapeAllocCompanionOverflowCounterAddr (load64i shapeAllocCompanionOverflowCounterAddr + 1L) |> ignore
                                let ovAddr2 = load64i(ctxAddr + shapeTableOffset) + ovIdx2 * shapeDescSize
                                store (Shape.nextBlockPtr dstBlk2) ovAddr2
                                dstBlk2 <- Shape.header ovAddr2
                                dstJ2 <- 0L
                            let newPropDesc2 = Shape.propPtr dstBlk2 dstJ2
                            let newPropDescAddr2 = raw dstBlk2 + shapeHeaderSize + dstJ2 * propDescSize
                            let newSlotIdx2 = compPropCount + hasProtoSlot2
                            store (ShapeProp.nameHashPtr newPropDesc2) hash2
                            store (ShapeProp.slotIndexPtr newPropDesc2) (int32 newSlotIdx2)
                            store (ShapeProp.nameStrPtr newPropDesc2) (int32 liveNameStr)
                            let activeNameSymbol = load64i(ctxAddr + currentNameSymbolOffset)
                            let mutable newNameSymbol = 0
                            if activeNameSymbol > 0L && activeNameSymbol < load64i(ctxAddr + nameTableCountOffset) then
                                let nameTableBase = load64i(ctxAddr + nameTableBaseOffset)
                                if nameTableBase <> 0L && int64 (load32i(nameTableBase + activeNameSymbol * 16L)) = liveNameStr then
                                    newNameSymbol <- int32 activeNameSymbol
                            store32i(newPropDescAddr2 + descNameSymbolOffset) newNameSymbol |> ignore
                            store32i(compAbs + 4L) (int32 newShapeId2) |> ignore
                            let compSlotAddr2 = int64 (load32i(compAbs + 8L)) + QMarkers.heapBase() + 4L + newSlotIdx2 * 4L
                            maybeMarkWrite compSlotAddr2 value |> ignore
                            store32i compSlotAddr2 (int32 value) |> ignore
                            shape_transition_record compTableIdx hash2 newShapeCounter2 |> ignore
                            value

            // Check if target is a function (tag=3) — redirect to companion object
            elif headerTag = 3L then
                // Route function static properties through a normal companion object so
                // construct identity stays on the function header rather than bespoke companion logic.
                store64i(ctxAddr + accessorSetterFnOffset) liveNameStr |> ignore
                store64i(ctxAddr + accessorSetterThisObjOffset) liveObjOff |> ignore
                store64i(ctxAddr + accessorSetterValueOffset) value |> ignore
                let companionRaw = int64 (load32i(rawAbsPtr + 8L))
                let companionOff =
                    if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then
                        let mutable compAbs = companionRaw + QMarkers.heapBase()
                        let mutable compTag = int64 (load32i compAbs) &&& 0xFFL
                        let mutable compOff = companionRaw
                        while compTag = 7L do
                            compOff <- int64 (load32i(compAbs + 4L))
                            compAbs <- compOff + QMarkers.heapBase()
                            compTag <- int64 (load32i compAbs) &&& 0xFFL
                        if compOff <> companionRaw then
                            store32i(rawAbsPtr + 8L) (int32 compOff) |> ignore
                        compOff
                    else
                        let companionObj = obj_create 2L
                        if (companionObj &&& 7L) = 0L && companionObj <> 0L then
                            let mutable liveAbsPtr = load64i(ctxAddr + accessorSetterThisObjOffset) + QMarkers.heapBase()
                            let mutable liveHeaderTag = int64 (load32i liveAbsPtr) &&& 0xFFL
                            while liveHeaderTag = 7L do
                                let fwd = int64 (load32i(liveAbsPtr + 4L))
                                liveAbsPtr <- fwd + QMarkers.heapBase()
                                liveHeaderTag <- int64 (load32i liveAbsPtr) &&& 0xFFL
                            let liveFnHdr = ptr<JsFunctionHeader> liveAbsPtr
                            writeBarrier liveFnHdr companionObj
                            (liveFnHdr .*-> fun f -> f.Companion) *<- int32 companionObj
                            companionObj
                        else
                            0L
                if companionOff <> 0L && (companionOff &&& 7L) = 0L then
                    let liveNameStr = load64i(ctxAddr + accessorSetterFnOffset)
                    let liveValue = load64i(ctxAddr + accessorSetterValueOffset)
                    let nameIsPrototype =
                        let protoName = Str.open_ (int32 liveNameStr)
                        let protoLen = Str.length protoName
                        protoLen = 9L &&
                        Str.get protoName 0L = 112L &&
                        Str.get protoName 1L = 114L &&
                        Str.get protoName 2L = 111L &&
                        Str.get protoName 3L = 116L &&
                        Str.get protoName 4L = 111L &&
                        Str.get protoName 5L = 116L &&
                        Str.get protoName 6L = 121L &&
                        Str.get protoName 7L = 112L &&
                        Str.get protoName 8L = 101L
                    if computedKeyWrite <> 0L && not nameIsPrototype then
                        objSetComputedKey companionOff liveNameStr liveValue
                    else
                        objSetNamedObjectProp companionOff liveNameStr liveValue
                else
                    value
            else

            // Strings (tag=1) and Numbers (tag=0) are immutable primitives — ignore property sets
            if headerTag = 1L || headerTag = 0L then
                value
            else

            // RegExp (tag=6): handle lastIndex directly, keep all expando/custom
            // prototype properties in the side table so the native RegExp layout is
            // never treated as an ordinary shaped object.
            if headerTag = 6L then
                let sr = Str.open_ (int32 liveNameStr)
                let srLen = Str.length sr
                // Check for "lastIndex" (9 chars)
                if srLen = 9L && Str.get sr 0L = 108L && Str.get sr 1L = 97L && Str.get sr 2L = 115L && Str.get sr 3L = 116L && Str.get sr 4L = 73L && Str.get sr 5L = 110L && Str.get sr 6L = 100L && Str.get sr 7L = 101L && Str.get sr 8L = 120L then
                    // Store lastIndex: untag SMI value and write to offset 4
                    let idx = if value &&& 7L = 1L then value >>> 3 else 0L
                    store32i (rawAbsPtr + 4L) (int32 idx) |> ignore
                    value
                else
                    dyn_prop_set_direct liveObjOff liveNameStr value
            else

            // Tiered shape/dynamic-map routing for plain objects (tag 2). The
            // computed-vs-named decision is SYNTAX-DIRECTED: `computedKeyWrite` is set
            // by the codegen at the computed-write (o[expr]) site, never inferred from
            // the key value. A key lives in the shape XOR the dynamic map; both setters
            // check BOTH tiers for an existing key and differ only in where a BRAND-NEW
            // key goes — computed -> map (kills dynamic-key shape churn), named -> shape.
            if headerTag = 2L && computedKeyWrite <> 0L then
                objSetComputedKey liveObjOff liveNameStr value
            elif headerTag = 2L then
                let existingN = objSetNamedObjectPropExisting liveObjOff liveNameStr value
                if existingN >= 0L then existingN
                else
                    // Cross-tier check: if the key already lives in the dynamic map
                    // (e.g. it was first written via o[expr]), update it there instead
                    // of creating a duplicate shape property.
                    let hasDynMap =
                        let liveObjHdr = ptr<JsObjectHeader> rawAbsPtr
                        let dynSlot = JsObject.dynMapSlot liveObjHdr
                        let dynRef = int64 ((dynSlot .*-> fun s -> s.Value) |> deref)
                        dynRef <> 0L && (dynRef &&& 7L) = 0L
                    if hasDynMap then
                        let _mapProbe = objDynMapGet liveObjOff liveNameStr
                        if load64i(ctxAddr + propertyLookupFoundOffset) <> 0L then
                            objDynMapSet liveObjOff liveNameStr value
                        else
                            objSetNamedObjectProp liveObjOff liveNameStr value
                    else
                        objSetNamedObjectProp liveObjOff liveNameStr value
            else
                objSetNamedObjectProp liveObjOff liveNameStr value
    @>
    defineBuiltin "obj_set_prop" quot.Raw

/// Marker for shared object/prototype-chain named lookup.
let objGetShapeChain (startAbs: int64) (nameHash: int64) (receiver: int64) (nameStr: int64) : int64 = builtinStub "objGetShapeChain"
let objGetProtoByName (protoObj: int64) (receiver: int64) (nameStr: int64) : int64 = builtinStub "objGetProtoByName"
let objGetArrayByName (obj: int64) (nameStr: int64) : int64 = builtinStub "objGetArrayByName"
let objGetFunctionPrototype (obj: int64) : int64 = builtinStub "objGetFunctionPrototype"
let objGetFunctionFallbackByHash (obj: int64) (nameHash: int64) (nameStr: int64) : int64 = builtinStub "objGetFunctionFallbackByHash"
let objGetFunctionCompanionByHash (obj: int64) (nameHash: int64) (nameStr: int64) : int64 = builtinStub "objGetFunctionCompanionByHash"
let objGetFunctionByName (obj: int64) (nameStr: int64) : int64 = builtinStub "objGetFunctionByName"
let obj_get_by_hash (obj: int64) (nameHash: int64) : int64 = builtinStub "obj_get_by_hash"
let objSetNamedObjectPropFront (obj: int64) (nameStr: int64) (value: int64) : int64 = builtinStub "objSetNamedObjectPropFront"
let objSetNamedObjectPropProtoWrite (obj: int64) (nameStr: int64) (value: int64) : int64 = builtinStub "objSetNamedObjectPropProtoWrite"
let objSetNamedObjectPropProtoSetter (obj: int64) (nameStr: int64) (value: int64) : int64 = builtinStub "objSetNamedObjectPropProtoSetter"
let objSetNamedObjectPropCachedChild (obj: int64) (nameStr: int64) (value: int64) : int64 = builtinStub "objSetNamedObjectPropCachedChild"
let objSetNamedObjectPropCommit (value: int64) (obj: int64) (liveObjOff: int64) (newShapeId: int64) (newSlotIdx: int64) : int64 = builtinStub "objSetNamedObjectPropCommit"
let objSetNamedObjectPropFillNewShape (curDescAddr: int64) (newDescAddr: int64) (curPropCount: int64) (hash: int64) (nameStr: int64) : int64 = builtinStub "objSetNamedObjectPropFillNewShape"
let objSetNamedObjectPropRecordTransition (curDescAddr: int64) (transCount: int64) (curPropCount: int64) (hash: int64) (newShapeCounter: int64) : int64 = builtinStub "objSetNamedObjectPropRecordTransition"
let objSetNamedObjectPropEnsureCapacity (obj: int64) (absPtr: int64) (liveObjOff: int64) (newSlotIdx: int64) (isGlobalThis: int64) (relocate2: int64) : int64 = builtinStub "objSetNamedObjectPropEnsureCapacity"
let objSetNamedObjectPropInitNewShape (curDescAddr: int64) (newDescAddr: int64) (curPropCount: int64) : int64 = builtinStub "objSetNamedObjectPropInitNewShape"
let objSetNamedObjectPropInitNewShapeHeader (curDescAddr: int64) (newDescAddr: int64) (curPropCount: int64) : int64 = builtinStub "objSetNamedObjectPropInitNewShapeHeader"
let objSetNamedObjectPropInitPropCount (newDescAddr: int64) (curPropCount: int64) : int64 = builtinStub "objSetNamedObjectPropInitPropCount"
let objSetNamedObjectPropInitObjectSize (curDescAddr: int64) (newDescAddr: int64) (curPropCount: int64) : int64 = builtinStub "objSetNamedObjectPropInitObjectSize"
let objSetNamedObjectPropInitFlags (curDescAddr: int64) (newDescAddr: int64) : int64 = builtinStub "objSetNamedObjectPropInitFlags"
let objSetNamedObjectPropInvalidateShapeCell (curDescAddr: int64) (newDescAddr: int64) : int64 = builtinStub "objSetNamedObjectPropInvalidateShapeCell"
let objSetNamedObjectPropNewShape (obj: int64) (nameStr: int64) (value: int64) : int64 = builtinStub "objSetNamedObjectPropNewShape"
let objSetNamedObjectPropStructNewShape (obj: int64) (nameStr: int64) (value: int64) : int64 = builtinStub "objSetNamedObjectPropStructNewShape"
let objSetNamedObjectPropStruct (obj: int64) (nameStr: int64) (value: int64) : int64 = builtinStub "objSetNamedObjectPropStruct"
let js_throw_range_error () : int64 = builtinStub "js_throw_range_error"
let registerObjGetByNameMarkers () =
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ obj_get_by_name @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ shape_transition_lookup @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ shape_transition_record @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ name_symbol_try_find_by_string @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ dyn_prop_get @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ dyn_prop_set_direct @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ dyn_prop_set @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ hidden_slot_get @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ hidden_slot_get_ic @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ hidden_slot_set @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ obj_get_accessor_setter @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ obj_set_accessor_setter @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ obj_get_by_val @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ obj_set_by_val @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ obj_set_prop_flags @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objDefineOwnPropertyByNameFlags @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objDeleteOwnByNameFast @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ obj_keys @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ obj_keys_enum @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ obj_symbol_keys @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ arr_is_array @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ proxy_get_target @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ arr_len_smi @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ arr_get @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ arr_get_index @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ arr_set @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ method_arr_push @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ obj_create @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ obj_create_default @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ js_object_define_property @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objGetShapeChain @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objGetShapeOwn @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objGetProtoByName @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objGetArrayByName @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objGetFunctionPrototype @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objGetFunctionFallbackByHash @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objGetFunctionCompanionByHash @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objGetFunctionByName @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ obj_get_by_hash @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objSetNamedObjectPropFront @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objSetNamedObjectPropProtoWrite @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objSetNamedObjectPropExisting @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objSetNamedObjectPropProtoSetter @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objSetNamedObjectPropCachedChild @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objSetNamedObjectPropCommit @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objSetNamedObjectPropFillNewShape @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objSetNamedObjectPropRecordTransition @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objSetNamedObjectPropEnsureCapacity @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objSetNamedObjectPropInitNewShape @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objSetNamedObjectPropInitNewShapeHeader @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objSetNamedObjectPropInitPropCount @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objSetNamedObjectPropInitObjectSize @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objSetNamedObjectPropInitFlags @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objSetNamedObjectPropInvalidateShapeCell @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objSetNamedObjectPropNewShape @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objSetNamedObjectPropStructNewShape @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objSetNamedObjectPropStruct @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ js_throw_range_error @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objSetNamedObjectProp @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objDictInsert @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objDynMapGet @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objDynMapSet @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objDynMapGetFlags @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objDynMapSetFlags @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objDynMapLiveCount @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objDynMapEntryAt @>)
    QLang.registerBuiltinMethod (Js.Runtime.BuiltinRegistry.getMethodInfo <@ objSetComputedKey @>)

let createShapeTransitionLookupBuiltin (ctxAddr: int64) : Builtin =
    let bucketBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTransitionBucketsBase"))
    let bucketCapacityOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTransitionBucketCapacity"))
    let entriesBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTransitionEntriesBase"))
    let entrySize = int64 NativeShapeTransitionEntrySize
    let quot = <@
        fun (parentShapeIdx: int64) (nameHash: int64) ->
            let bucketsBase = load64i(ctxAddr + bucketBaseOffset)
            let bucketCapacity = load64i(ctxAddr + bucketCapacityOffset)
            let entriesBase = load64i(ctxAddr + entriesBaseOffset)
            if bucketsBase = 0L || entriesBase = 0L || bucketCapacity <= 0L then
                -1L
            else
                let mixed =
                    ((parentShapeIdx * 1099511628211L) ^^^ nameHash) ^^^ ((nameHash >>> 32) * 16777619L)
                let bucket = mixed &&& (bucketCapacity - 1L)
                let mutable entryIdx = load64i(bucketsBase + bucket * 8L)
                let mutable found = -1L
                while entryIdx > 0L && found < 0L do
                    let entryAddr = entriesBase + (entryIdx - 1L) * entrySize
                    if load64i(entryAddr) = parentShapeIdx && load64i(entryAddr + 8L) = nameHash then
                        found <- load64i(entryAddr + 16L)
                    else
                        entryIdx <- load64i(entryAddr + 24L)
                found
    @>
    defineBuiltin "shape_transition_lookup" quot.Raw

let createShapeTransitionRecordBuiltin (ctxAddr: int64) : Builtin =
    let bucketBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTransitionBucketsBase"))
    let bucketCapacityOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTransitionBucketCapacity"))
    let entriesBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTransitionEntriesBase"))
    let entryCapacityOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTransitionEntryCapacity"))
    let countOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTransitionCount"))
    let entrySize = int64 NativeShapeTransitionEntrySize
    let quot = <@
        fun (parentShapeIdx: int64) (nameHash: int64) (childShapeIdx: int64) ->
            let bucketsBase = load64i(ctxAddr + bucketBaseOffset)
            let bucketCapacity = load64i(ctxAddr + bucketCapacityOffset)
            let entriesBase = load64i(ctxAddr + entriesBaseOffset)
            let entryCapacity = load64i(ctxAddr + entryCapacityOffset)
            if bucketsBase = 0L || entriesBase = 0L || bucketCapacity <= 0L || entryCapacity <= 0L || childShapeIdx < 0L then
                0L
            else
                let mixed =
                    ((parentShapeIdx * 1099511628211L) ^^^ nameHash) ^^^ ((nameHash >>> 32) * 16777619L)
                let bucket = mixed &&& (bucketCapacity - 1L)
                let bucketAddr = bucketsBase + bucket * 8L
                let mutable entryIdx = load64i bucketAddr
                let mutable found = 0L
                while entryIdx > 0L && found = 0L do
                    let entryAddr = entriesBase + (entryIdx - 1L) * entrySize
                    if load64i(entryAddr) = parentShapeIdx && load64i(entryAddr + 8L) = nameHash then
                        store64i(entryAddr + 16L) childShapeIdx |> ignore
                        found <- 1L
                    else
                        entryIdx <- load64i(entryAddr + 24L)
                if found = 0L then
                    let count = load64i(ctxAddr + countOffset)
                    if count < entryCapacity then
                        let oldHead = load64i bucketAddr
                        let entryAddr = entriesBase + count * entrySize
                        store64i entryAddr parentShapeIdx |> ignore
                        store64i(entryAddr + 8L) nameHash |> ignore
                        store64i(entryAddr + 16L) childShapeIdx |> ignore
                        store64i(entryAddr + 24L) oldHead |> ignore
                        store64i bucketAddr (count + 1L) |> ignore
                        store64i(ctxAddr + countOffset) (count + 1L) |> ignore
                0L
    @>
    defineBuiltin "shape_transition_record" quot.Raw

let createObjGetShapeChainBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameStrOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let descNameSymbolOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameSymbol"))
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let nameTableBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NameTableBase"))
    let nameTableCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NameTableCount"))
    let currentNameSymbolOffset = int64 (Marshal.OffsetOf<RuntimeContext>("CurrentNameSymbol"))
    let nameEntrySize = int64 NameSymbols.EntrySize
    let nameEntryHashOffset = int64 NameSymbols.HashOffset
    let nameEntryStringBitsOffset = int64 NameSymbols.StringBitsOffset
    let maxPB = int64 MaxPropsPerBlock
    let accessorGetterFnOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorGetterFn"))
    let accessorThisObjOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorThisObj"))
    let propertyLookupFoundOffset = int64 (Marshal.OffsetOf<RuntimeContext>("PropertyLookupFound"))
    let protoHash = hashPropertyName "__proto__"
    let dataDescriptorShapeId = int64 Js.Object.Shape.registry.DataDescriptorShape.Id
    let enumerableHash = hashPropertyName "enumerable"
    let configurableHash = hashPropertyName "configurable"
    let valueHash = hashPropertyName "value"
    let writableHash = hashPropertyName "writable"

    let quot = <@
        fun (startAbs: int64) (nameHash: int64) (receiver: int64) (nameStr: int64) ->
            store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
            let normalizeHeapBits (bits: int64) =
                if bits = 0L || (bits &&& 7L) <> 0L then bits
                else
                    let mutable abs = toAbsolute (int32 bits)
                    let mutable tag = int64 (load32i abs) &&& 0xFFL
                    let mutable live = bits
                    while tag = 7L do
                        live <- int64 (load32i(abs + 4L))
                        abs <- toAbsolute (int32 live)
                        tag <- int64 (load32i abs) &&& 0xFFL
                    live
            let stringEquals (aBits: int64) (bBits: int64) =
                let aLive = normalizeHeapBits aBits
                let bLive = normalizeHeapBits bBits
                if aLive = bLive then
                    true
                elif aLive = 0L || bLive = 0L || (aLive &&& 7L) <> 0L || (bLive &&& 7L) <> 0L then
                    false
                else
                    let aAbs = toAbsolute (int32 aLive)
                    let bAbs = toAbsolute (int32 bLive)
                    let aTag = int64 (load32i aAbs) &&& 0xFFL
                    let bTag = int64 (load32i bAbs) &&& 0xFFL
                    if aTag <> 1L || bTag <> 1L then
                        false
                    else
                        let a = Str.open_ (int32 aLive)
                        let b = Str.open_ (int32 bLive)
                        let len = Str.length a
                        if len <> Str.length b then
                            false
                        else
                            let mutable i = 0L
                            let mutable ok = true
                            while i < len && ok do
                                if Str.get a i <> Str.get b i then ok <- false
                                i <- i + 1L
                            ok
            let hb = load64i(ctxAddr + heapBaseOffset)
            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
            let nameTableBase = load64i(ctxAddr + nameTableBaseOffset)
            let activeNameSymbol = load64i(ctxAddr + currentNameSymbolOffset)
            let activeNameStr = normalizeHeapBits nameStr
            let activeNameSymbolMatchesHash =
                activeNameSymbol > 0L &&
                activeNameSymbol < load64i(ctxAddr + nameTableCountOffset) &&
                nameTableBase <> 0L &&
                load64i(nameTableBase + activeNameSymbol * nameEntrySize + nameEntryHashOffset) = nameHash &&
                (activeNameStr = 0L ||
                 stringEquals activeNameStr (int64 (load32i(nameTableBase + activeNameSymbol * nameEntrySize + nameEntryStringBitsOffset)))
                )
            let mutable curAbs = startAbs
            let mutable result = 3L
            let mutable lookupFound = 0L
            let mutable isGetter = 0L
            let mutable walking = 1L
            let mutable guard = 0L
            while walking > 0L && guard < 1024L do
                guard <- guard + 1L
                let mutable curTag = int64 (load32i curAbs) &&& 0xFFL
                while curTag = 7L do
                    let fwd = int64 (load32i(curAbs + 4L))
                    curAbs <- fwd + hb
                    curTag <- int64 (load32i curAbs) &&& 0xFFL
                let shapeId = int64 (load32i(curAbs + 4L))
                if shapeId = dataDescriptorShapeId then
                    let descObjHdr = JsObject.header curAbs
                    let descPropsRef = int64 (JsObject.propsRef descObjHdr)
                    if descPropsRef <> 0L && (descPropsRef &&& 7L) = 0L then
                        if nameHash = enumerableHash then
                            let slot = JsObject.slotPtr descObjHdr 1L
                            result <- int64 ((slot .*-> fun s -> s.Value) |> deref)
                        elif nameHash = configurableHash then
                            let slot = JsObject.slotPtr descObjHdr 2L
                            result <- int64 ((slot .*-> fun s -> s.Value) |> deref)
                        elif nameHash = valueHash then
                            let slot = JsObject.slotPtr descObjHdr 3L
                            result <- int64 ((slot .*-> fun s -> s.Value) |> deref)
                        elif nameHash = writableHash then
                            let slot = JsObject.slotPtr descObjHdr 4L
                            result <- int64 ((slot .*-> fun s -> s.Value) |> deref)
                        else
                            result <- 3L
                    else
                        result <- 3L
                    if nameHash = enumerableHash || nameHash = configurableHash || nameHash = valueHash || nameHash = writableHash then
                        lookupFound <- 1L
                    walking <- 0L
                else
                    let descHdr = shapeTableBase + (shapeId >>> 8) * shapeDescSize
                    let propCount = int64 (load32i descHdr)
                    let mutable found = -1L
                    let mutable blk = descHdr
                    let mutable bj = 0L
                    let mutable pi = 0L
                    while pi < propCount && found < 0L do
                        if bj >= maxPB then
                            blk <- load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                            bj <- 0L
                        let pd = blk + shapeHeaderSize + bj * propDescSize
                        let descNameSymbol = int64 (load32i(pd + descNameSymbolOffset))
                        let hashMatches = load64i pd = nameHash
                        let nameStringMatches =
                            if not hashMatches then
                                false
                            elif activeNameStr = 0L then
                                true
                            else
                                let descNameStr = normalizeHeapBits (int64 (load32i(pd + descNameStrOffset)))
                                if descNameStr = 0L then
                                    true
                                elif (descNameStr &&& 7L) <> 0L then
                                    true
                                else
                                    let descNameAbs = toAbsolute (int32 descNameStr)
                                    let descNameTag = int64 (load32i descNameAbs) &&& 0xFFL
                                    descNameTag <> 1L || stringEquals activeNameStr descNameStr
                        let descriptorMatches =
                            nameStringMatches ||
                            (hashMatches && activeNameSymbolMatchesHash && descNameSymbol <> 0L && descNameSymbol = activeNameSymbol)
                        if descriptorMatches then
                            let rawSI = int64 (load32i(pd + 8L))
                            let si = rawSI &&& 0xFFFFL
                            let propFlags = (rawSI >>> 16) &&& 0xFFL
                            let sv = int64 (load32i(int64 (load32i(curAbs + 8L)) + QMarkers.heapBase() + 4L + si * 4L))
                            if sv = 7L && (propFlags &&& 8L) = 0L then
                                pi <- propCount
                            else
                                found <- sv
                                lookupFound <- 1L
                                if (propFlags &&& 8L) <> 0L then
                                    isGetter <- 1L
                        else
                            bj <- bj + 1L
                            pi <- pi + 1L
                    if lookupFound <> 0L then
                        result <- found
                        walking <- 0L
                    else
                        // Own shape miss: check this object's per-object dynamic map
                        // before descending to the prototype (own props shadow proto).
                        let hasDynMap =
                            if curTag = 2L then
                                let curObjHdr = ptr<JsObjectHeader> curAbs
                                let dynSlot = JsObject.dynMapSlot curObjHdr
                                let dynRef = int64 ((dynSlot .*-> fun s -> s.Value) |> deref)
                                dynRef <> 0L && (dynRef &&& 7L) = 0L
                            else
                                true
                        if hasDynMap then
                            let dynV = objDynMapGet (curAbs - hb) activeNameStr
                            if load64i(ctxAddr + propertyLookupFoundOffset) <> 0L then
                              result <- dynV
                              lookupFound <- 1L
                              walking <- 0L
                        if lookupFound = 0L then
                            let curFlags = int64 (load32i(descHdr + 8L))
                            if (curFlags &&& 1L) <> 1L then
                                walking <- 0L
                            else
                                let mutable foundProtoProp = 3L
                                let mutable foundProtoPropFlag = 0L
                                let mutable pblk = descHdr
                                let mutable pbj = 0L
                                let mutable ppi = 0L
                                while ppi < propCount && foundProtoPropFlag = 0L do
                                    if pbj >= maxPB then
                                        pblk <- load64i(pblk + shapeHeaderSize + maxPB * propDescSize)
                                        pbj <- 0L
                                    let ppd = pblk + shapeHeaderSize + pbj * propDescSize
                                    let protoNameHash = load64i ppd
                                    if protoNameHash = protoHash then
                                        let rawPSI = int64 (load32i(ppd + 8L))
                                        let psi = rawPSI &&& 0xFFFFL
                                        foundProtoProp <- int64 (load32i(int64 (load32i(curAbs + 8L)) + QMarkers.heapBase() + 4L + psi * 4L))
                                        foundProtoPropFlag <- 1L
                                    pbj <- pbj + 1L
                                    ppi <- ppi + 1L
                                let rawP =
                                    if foundProtoPropFlag <> 0L then foundProtoProp
                                    else int64 (load32i(int64 (load32i(curAbs + 8L)) + QMarkers.heapBase() + 4L))
                                let signBit = rawP &&& 0x80000000L
                                let pVal = if signBit > 0L then rawP ||| 0xFFFFFFFF00000000L else rawP
                                if (pVal &&& 7L) <> 0L || pVal = 0L then
                                    walking <- 0L
                                else
                                    curAbs <- pVal + hb
            if isGetter <> 0L then
                store64i(ctxAddr + accessorGetterFnOffset) result |> ignore
                store64i(ctxAddr + accessorThisObjOffset) receiver |> ignore
                store64i(ctxAddr + propertyLookupFoundOffset) lookupFound |> ignore
                0x7L
            else
                store64i(ctxAddr + propertyLookupFoundOffset) lookupFound |> ignore
                result
    @>
    defineBuiltin "objGetShapeChain" quot.Raw

let createObjGetShapeOwnBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameStrOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let descNameSymbolOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameSymbol"))
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let nameTableBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NameTableBase"))
    let nameTableCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NameTableCount"))
    let currentNameSymbolOffset = int64 (Marshal.OffsetOf<RuntimeContext>("CurrentNameSymbol"))
    let nameEntrySize = int64 NameSymbols.EntrySize
    let nameEntryHashOffset = int64 NameSymbols.HashOffset
    let nameEntryStringBitsOffset = int64 NameSymbols.StringBitsOffset
    let maxPB = int64 MaxPropsPerBlock
    let accessorGetterFnOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorGetterFn"))
    let accessorThisObjOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorThisObj"))
    let propertyLookupFoundOffset = int64 (Marshal.OffsetOf<RuntimeContext>("PropertyLookupFound"))

    let quot = <@
        fun (startAbs: int64) (nameHash: int64) (receiver: int64) (nameStr: int64) ->
            store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
            let normalizeHeapBits (bits: int64) =
                if bits = 0L || (bits &&& 7L) <> 0L then bits
                else
                    let mutable abs = toAbsolute (int32 bits)
                    let mutable tag = int64 (load32i abs) &&& 0xFFL
                    let mutable live = bits
                    while tag = 7L do
                        live <- int64 (load32i(abs + 4L))
                        abs <- toAbsolute (int32 live)
                        tag <- int64 (load32i abs) &&& 0xFFL
                    live
            let stringEquals (aBits: int64) (bBits: int64) =
                let aLive = normalizeHeapBits aBits
                let bLive = normalizeHeapBits bBits
                if aLive = bLive then
                    true
                elif aLive = 0L || bLive = 0L || (aLive &&& 7L) <> 0L || (bLive &&& 7L) <> 0L then
                    false
                else
                    let aAbs = toAbsolute (int32 aLive)
                    let bAbs = toAbsolute (int32 bLive)
                    let aTag = int64 (load32i aAbs) &&& 0xFFL
                    let bTag = int64 (load32i bAbs) &&& 0xFFL
                    if aTag <> 1L || bTag <> 1L then
                        false
                    else
                        let a = Str.open_ (int32 aLive)
                        let b = Str.open_ (int32 bLive)
                        let len = Str.length a
                        if len <> Str.length b then
                            false
                        else
                            let mutable i = 0L
                            let mutable ok = true
                            while i < len && ok do
                                if Str.get a i <> Str.get b i then ok <- false
                                i <- i + 1L
                            ok
            let hb = load64i(ctxAddr + heapBaseOffset)
            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
            let nameTableBase = load64i(ctxAddr + nameTableBaseOffset)
            let activeNameSymbol = load64i(ctxAddr + currentNameSymbolOffset)
            let activeNameStr = normalizeHeapBits nameStr
            let activeNameSymbolMatchesHash =
                activeNameSymbol > 0L &&
                activeNameSymbol < load64i(ctxAddr + nameTableCountOffset) &&
                nameTableBase <> 0L &&
                load64i(nameTableBase + activeNameSymbol * nameEntrySize + nameEntryHashOffset) = nameHash &&
                (activeNameStr = 0L ||
                 stringEquals activeNameStr (int64 (load32i(nameTableBase + activeNameSymbol * nameEntrySize + nameEntryStringBitsOffset)))
                )
            let mutable curAbs = startAbs
            let mutable curTag = int64 (load32i curAbs) &&& 0xFFL
            while curTag = 7L do
                let fwd = int64 (load32i(curAbs + 4L))
                curAbs <- fwd + hb
                curTag <- int64 (load32i curAbs) &&& 0xFFL
            if curTag <> 2L && curTag <> 5L then
                store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
                3L
            else
                let shapeId = int64 (load32i(curAbs + 4L))
                let descHdr = shapeTableBase + (shapeId >>> 8) * shapeDescSize
                let propCount = int64 (load32i descHdr)
                let mutable found = 3L
                let mutable foundFlag = 0L
                let mutable isGetter = 0L
                let mutable blk = descHdr
                let mutable bj = 0L
                let mutable pi = 0L
                while pi < propCount && foundFlag = 0L do
                    if bj >= maxPB then
                        blk <- load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                        bj <- 0L
                    let pd = blk + shapeHeaderSize + bj * propDescSize
                    let descNameSymbol = int64 (load32i(pd + descNameSymbolOffset))
                    let hashMatches = load64i pd = nameHash
                    let nameStringMatches =
                        if not hashMatches then
                            false
                        elif activeNameStr = 0L then
                            true
                        else
                            let descNameStr = normalizeHeapBits (int64 (load32i(pd + descNameStrOffset)))
                            if descNameStr = 0L then
                                true
                            elif (descNameStr &&& 7L) <> 0L then
                                true
                            else
                                let descNameAbs = toAbsolute (int32 descNameStr)
                                let descNameTag = int64 (load32i descNameAbs) &&& 0xFFL
                                descNameTag <> 1L || stringEquals activeNameStr descNameStr
                    let descriptorMatches =
                        nameStringMatches ||
                        (hashMatches && activeNameSymbolMatchesHash && descNameSymbol <> 0L && descNameSymbol = activeNameSymbol)
                    if descriptorMatches then
                        let rawSI = int64 (load32i(pd + 8L))
                        let si = rawSI &&& 0xFFFFL
                        let propFlags = (rawSI >>> 16) &&& 0xFFL
                        let sv = int64 (load32i(int64 (load32i(curAbs + 8L)) + QMarkers.heapBase() + 4L + si * 4L))
                        if sv = 7L && (propFlags &&& 8L) = 0L then
                            pi <- propCount
                        else
                            found <- sv
                            foundFlag <- 1L
                            if (propFlags &&& 8L) <> 0L then
                                isGetter <- 1L
                    else
                        bj <- bj + 1L
                        pi <- pi + 1L
                if foundFlag <> 0L then
                    if isGetter <> 0L then
                        store64i(ctxAddr + accessorGetterFnOffset) found |> ignore
                        store64i(ctxAddr + accessorThisObjOffset) receiver |> ignore
                        store64i(ctxAddr + propertyLookupFoundOffset) 1L |> ignore
                        0x7L
                    else
                        store64i(ctxAddr + propertyLookupFoundOffset) 1L |> ignore
                        found
                else
                    store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
                    3L
    @>
    defineBuiltin "objGetShapeOwn" quot.Raw

let createObjGetProtoByNameBuiltin (_ctxAddr: int64) : Builtin =
    let quot = <@
        fun (protoObj: int64) (receiver: int64) (nameStr: int64) ->
            if protoObj <> 0L && (protoObj &&& 7L) = 0L then
                let s = Str.open_ (int32 nameStr)
                let strLen = Str.length s
                let mutable hashI = 0L
                let mutable hash = ~~~0x340d631b7bdddcdaL
                while hashI < strLen do
                    hash <- (hash ^^^ (Str.get s hashI)) * 0x100000001b3L
                    hashI <- hashI + 1L
                objGetShapeChain (protoObj + QMarkers.heapBase()) hash receiver nameStr
            else
                3L
    @>
    defineBuiltin "objGetProtoByName" quot.Raw

let createObjGetArrayByNameBuiltin (ctxAddr: int64) : Builtin =
    let arrayProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ArrayProtoAddr"))
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let propertyLookupFoundOffset = int64 (Marshal.OffsetOf<RuntimeContext>("PropertyLookupFound"))
    let protoNameHash = hashPropertyName "__proto__"
    let quot = <@
        fun (obj: int64) (nameStr: int64) ->
            store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
            let mutable absPtr = obj + QMarkers.heapBase()
            let mutable heapTag = load8i absPtr
            while heapTag = 7L do
                let fwd = int64 (load32i(absPtr + 4L))
                absPtr <- fwd + QMarkers.heapBase()
                heapTag <- load8i absPtr
            let liveObj = absPtr - QMarkers.heapBase()
            if heapTag <> 4L then
                3L
            else
            let arrObj = Arr.open_ (int32 liveObj)
            let arrLen = Arr.length arrObj
            let s = Str.open_ (int32 nameStr)
            let strLen = Str.length s
            if strLen = 6L && Str.get s 0L = 108L && Str.get s 1L = 101L && Str.get s 2L = 110L && Str.get s 3L = 103L && Str.get s 4L = 116L && Str.get s 5L = 104L then
                store64i(ctxAddr + propertyLookupFoundOffset) 1L |> ignore
                int64 (mkSmi (int32 arrLen))
            else
                let mutable idx = 0L
                let mutable valid = 1L
                let mutable pi = 0L
                if strLen = 0L then valid <- 0L
                while pi < strLen && valid = 1L do
                    let ch = Str.get s pi
                    if ch >= 48L && ch <= 57L then
                        idx <- idx * 10L + (ch - 48L)
                    else valid <- 0L
                    pi <- pi + 1L
                if valid = 1L && idx < arrLen then
                    store64i(ctxAddr + propertyLookupFoundOffset) 1L |> ignore
                    let mutable elemVal = int64 (Arr.get arrObj idx)
                    if elemVal = 7L then 3L
                    else
                        if (elemVal &&& 7L) = 0L && elemVal <> 0L then
                            let mutable elemAbs = toAbsolute (int32 elemVal)
                            let mutable elemTag = load8i elemAbs
                            while elemTag = 7L do
                                elemVal <- int64 (load32i (elemAbs + 4L))
                                elemAbs <- toAbsolute (int32 elemVal)
                                elemTag <- load8i elemAbs
                        elemVal
                else
                    let mutable hashI2 = 0L
                    let mutable hash2 = ~~~0x340d631b7bdddcdaL
                    while hashI2 < strLen do
                        hash2 <- (hash2 ^^^ (Str.get s hashI2)) * 0x100000001b3L
                        hashI2 <- hashI2 + 1L
                    if hash2 = protoNameHash then
                        store64i(ctxAddr + propertyLookupFoundOffset) 1L |> ignore
                        load64i(ctxAddr + arrayProtoOffset)
                    else
                        let expVal =
                            if (((int64 (load32i absPtr)) >>> 16) &&& 0xFFFFL) = 0xFFFFL then
                                // Large array: +4 is the Length field, not a companion.
                                // Expandos live in the per-object dynamic map.
                                objDynMapGet liveObj nameStr
                            else
                                let companionRaw = int64 (load32i(absPtr + 4L))
                                if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then
                                    let compAbs = companionRaw + QMarkers.heapBase()
                                    let compTag = load8i compAbs
                                    if compTag = 2L then
                                        objGetShapeChain compAbs hash2 liveObj nameStr
                                    else
                                        3L
                                else
                                    3L
                        if load64i(ctxAddr + propertyLookupFoundOffset) <> 0L then expVal
                        else
                            let arrProtoOff = load64i(ctxAddr + arrayProtoOffset)
                            if arrProtoOff <> 0L && (arrProtoOff &&& 7L) = 0L then
                                objGetProtoByName arrProtoOff liveObj nameStr
                            else 3L
    @>
    defineBuiltin "objGetArrayByName" quot.Raw

let createObjGetFunctionPrototypeBuiltin (ctxAddr: int64) : Builtin =
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let objectProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ObjectProtoAddr"))
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let shapeCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeCount"))
    let propertyLookupFoundOffset = int64 (Marshal.OffsetOf<RuntimeContext>("PropertyLookupFound"))
    let prototypeRootOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot4"))
    let propCountOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let flagsOffset = int64 (Marshal.OffsetOf<ShapeHeader>("Flags"))
    let maxPB = int64 MaxPropsPerBlock
    let allocPtrOffset = 0L
    let protoCtorShapeId = int64 (Js.Object.Shape.registry.ProtoCtorShape.Id)
    let funcProtoCompShapeId = int64 (Js.Object.Shape.registry.FuncProtoCompanionShape.Id)
    let companionSlots = int64 Js.Object.JsObject.MAX_SLOTS
    let companionObjSize = (8L + companionSlots * 4L + 7L) &&& ~~~7L
    let prototypeHash = hashPropertyName "prototype"
    let shapeAllocFunctionPrototypeCounterAddr = shapeAllocFunctionPrototypeAddr
    let quot = <@
        fun (obj: int64) ->
            let extend32 (raw: int64) =
                if (raw &&& 0x80000000L) <> 0L then raw ||| 0xFFFFFFFF00000000L else raw

            let prototypeName = int64 (Str.literal "prototype")

            let getOwnObjectPropByHash (objAbs: int64) (propHash: int64) =
                let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                let shapeId = int64 (load32i(objAbs + 4L))
                let descHdr = shapeTableBase + (shapeId >>> 8) * shapeDescSize
                let propCount = int64 (load32i(descHdr + propCountOffset))
                let mutable found = 0L
                let mutable value = int64 jsUndefined
                let mutable blk = descHdr
                let mutable bj = 0L
                let mutable pi = 0L
                while pi < propCount && found = 0L do
                    if bj >= maxPB then
                        blk <- load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                        bj <- 0L
                    let pd = blk + shapeHeaderSize + bj * propDescSize
                    if load64i(pd + descNameHashOffset) = propHash then
                        let si = (int64 (load32i(pd + descSlotIndexOffset))) &&& 0xFFFFL
                        value <- extend32 (int64 (load32i(int64 (load32i(objAbs + 8L)) + QMarkers.heapBase() + 4L + si * 4L)))
                        found <- 1L
                    bj <- bj + 1L
                    pi <- pi + 1L
                if found = 0L && propHash = prototypeHash then
                    let mapValue = objDynMapGet (objAbs - QMarkers.heapBase()) prototypeName
                    if load64i(ctxAddr + propertyLookupFoundOffset) <> 0L then
                        value <- mapValue
                        found <- 1L
                store64i(ctxAddr + propertyLookupFoundOffset) found |> ignore
                value

            let hb = load64i(ctxAddr + heapBaseOffset)
            let mutable absPtr = obj + hb
            let mutable heapTag = int64 (load32i absPtr) &&& 0xFFL
            while heapTag = 7L do
                let fwd = int64 (load32i(absPtr + 4L))
                absPtr <- fwd + hb
                heapTag <- int64 (load32i absPtr) &&& 0xFFL
            let companionRaw0 = int64 (load32i(absPtr + 8L))
            let mutable companionRaw = companionRaw0
            let mutable companionAbs = 0L
            let mutable companionTag = -1L
            if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then
                companionAbs <- companionRaw + hb
                companionTag <- int64 (load32i companionAbs) &&& 0xFFL
                while companionTag = 7L do
                    companionRaw <- int64 (load32i(companionAbs + 4L))
                    store32i(absPtr + 8L) (int32 companionRaw) |> ignore
                    companionAbs <- companionRaw + hb
                    companionTag <- int64 (load32i companionAbs) &&& 0xFFL
            let existingProto =
                if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then
                    if companionTag = 2L then
                        // Function constructors have an own `prototype` property.
                        // Static constructor inheritance should not make an
                        // inherited prototype suppress lazy creation here.
                        getOwnObjectPropByHash companionAbs prototypeHash
                    else
                        store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
                        3L
                else
                    store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
                    3L
            if load64i(ctxAddr + propertyLookupFoundOffset) <> 0L && existingProto <> 0L then
                let mutable existingProtoLive = existingProto
                if (existingProtoLive &&& 7L) = 0L then
                    let mutable existingProtoAbs0 = existingProtoLive + hb
                    let mutable existingProtoTag0 = int64 (load32i existingProtoAbs0) &&& 0xFFL
                    while existingProtoTag0 = 7L do
                        existingProtoLive <- int64 (load32i(existingProtoAbs0 + 4L))
                        existingProtoAbs0 <- existingProtoLive + hb
                        existingProtoTag0 <- int64 (load32i existingProtoAbs0) &&& 0xFFL
                let existingProtoIsSelfNameString =
                    if (existingProtoLive &&& 7L) = 0L then
                        let existingProtoAbs = existingProtoLive + hb
                        if (int64 (load32i existingProtoAbs) &&& 0xFFL) = 1L then
                            let ps = Str.open_ (int32 existingProtoLive)
                            Str.length ps = 9L &&
                            Str.get ps 0L = 0x70L &&
                            Str.get ps 1L = 0x72L &&
                            Str.get ps 2L = 0x6FL &&
                            Str.get ps 3L = 0x74L &&
                            Str.get ps 4L = 0x6FL &&
                            Str.get ps 5L = 0x74L &&
                            Str.get ps 6L = 0x79L &&
                            Str.get ps 7L = 0x70L &&
                            Str.get ps 8L = 0x65L
                        else
                            false
                    else
                        false
                if existingProtoIsSelfNameString then
                    let objProtoVal = load64i(ctxAddr + objectProtoOffset)
                    let mutable ctorAbs = obj + hb
                    let mutable ctorTag = int64 (load32i ctorAbs) &&& 0xFFL
                    while ctorTag = 7L do
                        let fwd = int64 (load32i(ctorAbs + 4L))
                        ctorAbs <- fwd + hb
                        ctorTag <- int64 (load32i ctorAbs) &&& 0xFFL
                    let ctorObj = ctorAbs - hb
                    let pcap = 16L
                    let ppropsBytes = (4L + pcap * 4L + 7L) &&& ~~~7L
                    let protoTotal = 24L + ppropsBytes
                    let protoAllocPtr = load64i(ctxAddr + allocPtrOffset)
                    let protoPropsAddr = protoAllocPtr + 24L
                    store32i protoAllocPtr (int32 (2L ||| (0x42L <<< 8) ||| (4L <<< 16))) |> ignore
                    store32i (protoAllocPtr + 4L) (int32 protoCtorShapeId) |> ignore
                    store32i (protoAllocPtr + 8L) (int32 (protoPropsAddr - hb)) |> ignore
                    store32i (protoAllocPtr + 12L) 0 |> ignore
                    store32i (protoAllocPtr + 16L) 0 |> ignore
                    store32i protoPropsAddr (int32 (8L ||| (0x42L <<< 8) ||| (pcap <<< 16))) |> ignore
                    let mutable pzi = 4L
                    while pzi < 4L + pcap * 4L do
                        store32i (protoPropsAddr + pzi) 0 |> ignore
                        pzi <- pzi + 4L
                    if objProtoVal <> 0L && (objProtoVal &&& 7L) = 0L then
                        store32i (protoPropsAddr + 4L) (int32 objProtoVal) |> ignore
                    else
                        store32i (protoPropsAddr + 4L) 2 |> ignore
                    store32i (protoPropsAddr + 8L) (int32 ctorObj) |> ignore  // props[1] = constructor
                    store64i(ctxAddr + allocPtrOffset) (protoAllocPtr + protoTotal) |> ignore
                    let protoObj = protoAllocPtr - hb
                    store64i(ctxAddr + prototypeRootOffset) protoObj |> ignore
                    let liveProtoObj = load64i(ctxAddr + prototypeRootOffset)
                    let mutable companionLive = companionRaw
                    let mutable companionLiveAbs = companionLive + hb
                    let mutable companionLiveTag = int64 (load32i companionLiveAbs) &&& 0xFFL
                    while companionLiveTag = 7L do
                        companionLive <- int64 (load32i(companionLiveAbs + 4L))
                        store32i(ctorAbs + 8L) (int32 companionLive) |> ignore
                        companionLiveAbs <- companionLive + hb
                        companionLiveTag <- int64 (load32i companionLiveAbs) &&& 0xFFL
                    if companionLiveTag = 2L then
                        let shapeTableBase2 = load64i(ctxAddr + shapeTableOffset)
                        let companionShapeId = int64 (load32i(companionLiveAbs + 4L))
                        let companionDescHdr = shapeTableBase2 + (companionShapeId >>> 8) * shapeDescSize
                        let companionPropCount = int64 (load32i(companionDescHdr + propCountOffset))
                        let mutable pblk = companionDescHdr
                        let mutable pbj = 0L
                        let mutable pi = 0L
                        let mutable patchedPrototype = 0L
                        while pi < companionPropCount && patchedPrototype = 0L do
                            if pbj >= maxPB then
                                pblk <- load64i(pblk + shapeHeaderSize + maxPB * propDescSize)
                                pbj <- 0L
                            let pd = pblk + shapeHeaderSize + pbj * propDescSize
                            if load64i(pd + descNameHashOffset) = prototypeHash then
                                let psi = (int64 (load32i(pd + descSlotIndexOffset))) &&& 0xFFFFL
                                store32i(int64 (load32i(companionLiveAbs + 8L)) + hb + 4L + psi * 4L) (int32 liveProtoObj) |> ignore
                                patchedPrototype <- 1L
                            pbj <- pbj + 1L
                            pi <- pi + 1L
                        if patchedPrototype = 0L then
                            objDynMapSet companionLive prototypeName liveProtoObj |> ignore
                    store64i(ctxAddr + prototypeRootOffset) 0L |> ignore
                    liveProtoObj
                else
                    existingProtoLive
            else
                let objProtoVal = load64i(ctxAddr + objectProtoOffset)
                let mutable ctorAbs = obj + hb
                let mutable ctorTag = int64 (load32i ctorAbs) &&& 0xFFL
                while ctorTag = 7L do
                    let fwd = int64 (load32i(ctorAbs + 4L))
                    ctorAbs <- fwd + hb
                    ctorTag <- int64 (load32i ctorAbs) &&& 0xFFL
                let ctorObj = ctorAbs - hb
                let pcap = 16L
                let ppropsBytes = (4L + pcap * 4L + 7L) &&& ~~~7L
                let protoTotal = 24L + ppropsBytes
                let protoAllocPtr = load64i(ctxAddr + allocPtrOffset)
                let protoPropsAddr = protoAllocPtr + 24L
                store32i protoAllocPtr (int32 (2L ||| (0x42L <<< 8) ||| (4L <<< 16))) |> ignore
                store32i (protoAllocPtr + 4L) (int32 protoCtorShapeId) |> ignore
                store32i (protoAllocPtr + 8L) (int32 (protoPropsAddr - hb)) |> ignore
                store32i (protoAllocPtr + 12L) 0 |> ignore
                store32i (protoAllocPtr + 16L) 0 |> ignore
                store32i protoPropsAddr (int32 (8L ||| (0x42L <<< 8) ||| (pcap <<< 16))) |> ignore
                let mutable pzi = 4L
                while pzi < 4L + pcap * 4L do
                    store32i (protoPropsAddr + pzi) 0 |> ignore
                    pzi <- pzi + 4L
                if objProtoVal <> 0L && (objProtoVal &&& 7L) = 0L then
                    store32i (protoPropsAddr + 4L) (int32 objProtoVal) |> ignore
                else
                    store32i (protoPropsAddr + 4L) 2 |> ignore
                store32i (protoPropsAddr + 8L) (int32 ctorObj) |> ignore  // props[1] = constructor
                let protoObj = protoAllocPtr - hb
                let mutable resultProtoObj = protoObj
                let companionObj =
                    let existingCompanion = companionRaw
                    if (existingCompanion &&& 7L) = 0L && existingCompanion <> 0L then
                        store64i(ctxAddr + allocPtrOffset) (protoAllocPtr + protoTotal) |> ignore
                        existingCompanion
                    else
                        store64i(ctxAddr + allocPtrOffset) (protoAllocPtr + protoTotal) |> ignore
                        let ccap = 16L
                        let cpropsBytes = (4L + ccap * 4L + 7L) &&& ~~~7L
                        let compAllocPtr = load64i(ctxAddr + allocPtrOffset)
                        let compPropsAddr = compAllocPtr + 24L
                        store32i compAllocPtr (int32 (2L ||| (0x42L <<< 8) ||| (4L <<< 16))) |> ignore
                        store32i (compAllocPtr + 4L) (int32 funcProtoCompShapeId) |> ignore
                        store32i (compAllocPtr + 8L) (int32 (compPropsAddr - hb)) |> ignore
                        store32i (compAllocPtr + 12L) 0 |> ignore
                        store32i (compAllocPtr + 16L) 0 |> ignore
                        store32i compPropsAddr (int32 (8L ||| (0x42L <<< 8) ||| (ccap <<< 16))) |> ignore
                        let mutable czi = 4L
                        while czi < 4L + ccap * 4L do
                            store32i (compPropsAddr + czi) 0 |> ignore
                            czi <- czi + 4L
                        store32i (compPropsAddr + 4L) (int32 protoObj) |> ignore
                        store64i(ctxAddr + allocPtrOffset) (compAllocPtr + 24L + cpropsBytes) |> ignore
                        let compObj = compAllocPtr - hb
                        store32i(ctorAbs + 8L) (int32 compObj) |> ignore
                        compObj
                if companionObj <> 0L && (companionObj &&& 7L) = 0L && companionObj = int64 (load32i(ctorAbs + 8L)) && companionObj <> companionRaw0 then
                    ()
                elif companionObj <> 0L && (companionObj &&& 7L) = 0L then
                    store64i(ctxAddr + prototypeRootOffset) protoObj |> ignore
                    let mutable companionLive = companionObj
                    let mutable companionLiveAbs = companionLive + hb
                    let mutable companionLiveTag = int64 (load32i companionLiveAbs) &&& 0xFFL
                    while companionLiveTag = 7L do
                        companionLive <- int64 (load32i(companionLiveAbs + 4L))
                        store32i(ctorAbs + 8L) (int32 companionLive) |> ignore
                        companionLiveAbs <- companionLive + hb
                        companionLiveTag <- int64 (load32i companionLiveAbs) &&& 0xFFL
                    if companionLiveTag = 2L then
                        let shapeTableBase2 = load64i(ctxAddr + shapeTableOffset)
                        let companionShapeId = int64 (load32i(companionLiveAbs + 4L))
                        let companionDescHdr = shapeTableBase2 + (companionShapeId >>> 8) * shapeDescSize
                        let companionPropCount = int64 (load32i(companionDescHdr + propCountOffset))
                        let newShapeCounter = load64i(ctxAddr + shapeCountOffset)
                        store64i(ctxAddr + shapeCountOffset) (newShapeCounter + 1L) |> ignore
                        store64i shapeAllocFunctionPrototypeCounterAddr (load64i shapeAllocFunctionPrototypeCounterAddr + 1L) |> ignore
                        let newShapeId = (newShapeCounter <<< 8) ||| 2L
                        let newDescAddr = shapeTableBase2 + newShapeCounter * shapeDescSize
                        objSetNamedObjectPropInitNewShape companionDescHdr newDescAddr companionPropCount |> ignore
                        let newSlotIdx =
                            objSetNamedObjectPropFillNewShape
                                companionDescHdr
                                newDescAddr
                                companionPropCount
                                prototypeHash
                                prototypeName
                        companionLive <- objSetNamedObjectPropEnsureCapacity companionLive companionLiveAbs companionLive newSlotIdx 0L 0L
                        if companionLive <> companionObj then
                            store32i(ctorAbs + 8L) (int32 companionLive) |> ignore
                        let liveProtoObj = load64i(ctxAddr + prototypeRootOffset)
                        objSetNamedObjectPropCommit liveProtoObj companionLive companionLive newShapeId newSlotIdx |> ignore
                        objSetNamedObjectPropRecordTransition companionDescHdr 0L companionPropCount prototypeHash newShapeCounter |> ignore
                        resultProtoObj <- liveProtoObj
                    store64i(ctxAddr + prototypeRootOffset) 0L |> ignore
                store64i(ctxAddr + propertyLookupFoundOffset) 1L |> ignore
                resultProtoObj
    @>
    defineBuiltin "objGetFunctionPrototype" quot.Raw

let createObjGetFunctionFallbackByHashBuiltin (ctxAddr: int64) : Builtin =
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let functionProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("FunctionProtoAddr"))
    let objectProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ObjectProtoAddr"))
    let propertyLookupFoundOffset = int64 (Marshal.OffsetOf<RuntimeContext>("PropertyLookupFound"))
    let protoNameHash = hashPropertyName "__proto__"
    let quot = <@
        fun (obj: int64) (nameHash: int64) (nameStr: int64) ->
            let hb = load64i(ctxAddr + heapBaseOffset)
            let mutable rawAbsPtr = obj + hb
            let mutable headerTag = int64 (load32i rawAbsPtr) &&& 0xFFL
            while headerTag = 7L do
                let fwd = int64 (load32i(rawAbsPtr + 4L))
                rawAbsPtr <- fwd + hb
                headerTag <- int64 (load32i rawAbsPtr) &&& 0xFFL
            let mutable directFound = 0L
            let mutable directRes = 3L
            let mutable currentFn = obj
            let mutable walkingFunctionChain = 1L
            let mutable guard = 0L
            while walkingFunctionChain <> 0L && directFound = 0L && guard < 1024L do
                guard <- guard + 1L
                let mutable currentAbs = currentFn + hb
                let mutable currentTag = int64 (load32i currentAbs) &&& 0xFFL
                while currentTag = 7L do
                    currentFn <- int64 (load32i(currentAbs + 4L))
                    currentAbs <- currentFn + hb
                    currentTag <- int64 (load32i currentAbs) &&& 0xFFL
                if currentTag <> 3L then
                    walkingFunctionChain <- 0L
                else
                    let companionRaw = int64 (load32i(currentAbs + 8L))
                    if (companionRaw &&& 7L) <> 0L || companionRaw = 0L then
                        walkingFunctionChain <- 0L
                    else
                        let mutable companionAbs = companionRaw + hb
                        let mutable companionTag = int64 (load32i companionAbs) &&& 0xFFL
                        while companionTag = 7L do
                            let fwd = int64 (load32i(companionAbs + 4L))
                            companionAbs <- fwd + hb
                            companionTag <- int64 (load32i companionAbs) &&& 0xFFL
                        if companionTag <> 2L then
                            walkingFunctionChain <- 0L
                        else
                            let liveCompanion = companionAbs - hb
                            let r = objGetShapeOwn companionAbs nameHash obj nameStr
                            if load64i(ctxAddr + propertyLookupFoundOffset) <> 0L then
                                directFound <- 1L
                                directRes <- r
                            else
                                let mapResult = objDynMapGet liveCompanion nameStr
                                if load64i(ctxAddr + propertyLookupFoundOffset) <> 0L then
                                    directFound <- 1L
                                    directRes <- mapResult
                                else
                                    let companionRes = objGetShapeOwn companionAbs protoNameHash obj (int64 (Str.literal "__proto__"))
                                    let companionFound = load64i(ctxAddr + propertyLookupFoundOffset)
                                    if companionFound = 0L || companionRes = 0L || (companionRes &&& 7L) <> 0L then
                                        walkingFunctionChain <- 0L
                                    else
                                        let mutable protoAbs = companionRes + hb
                                        let mutable protoTag = int64 (load32i protoAbs) &&& 0xFFL
                                        while protoTag = 7L do
                                            currentFn <- int64 (load32i(protoAbs + 4L))
                                            protoAbs <- currentFn + hb
                                            protoTag <- int64 (load32i protoAbs) &&& 0xFFL
                                        if protoTag = 3L then
                                            currentFn <- protoAbs - hb
                                        else
                                            let protoResult = objGetShapeChain protoAbs nameHash obj nameStr
                                            if load64i(ctxAddr + propertyLookupFoundOffset) <> 0L then
                                                directFound <- 1L
                                                directRes <- protoResult
                                            walkingFunctionChain <- 0L
            if directFound <> 0L then
                store64i(ctxAddr + propertyLookupFoundOffset) 1L |> ignore
                directRes
            else
                let fnProtoRaw = load64i(ctxAddr + functionProtoOffset)
                if fnProtoRaw = 0L || (fnProtoRaw &&& 7L) <> 0L then
                    store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
                    3L
                else
                    let fnRes = objGetShapeChain (fnProtoRaw + hb) nameHash obj nameStr
                    if load64i(ctxAddr + propertyLookupFoundOffset) <> 0L then fnRes
                    else
                        let objProtoRaw = load64i(ctxAddr + objectProtoOffset)
                        if objProtoRaw = 0L || (objProtoRaw &&& 7L) <> 0L then
                            store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
                            3L
                        else objGetShapeChain (objProtoRaw + hb) nameHash obj nameStr
    @>
    defineBuiltin "objGetFunctionFallbackByHash" quot.Raw

let createObjGetFunctionCompanionByHashBuiltin (ctxAddr: int64) : Builtin =
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let propertyLookupFoundOffset = int64 (Marshal.OffsetOf<RuntimeContext>("PropertyLookupFound"))
    let quot = <@
        fun (obj: int64) (nameHash: int64) (nameStr: int64) ->
            let hb = load64i(ctxAddr + heapBaseOffset)
            let mutable rawAbsPtr = obj + hb
            let mutable headerTag = int64 (load32i rawAbsPtr) &&& 0xFFL
            while headerTag = 7L do
                let fwd = int64 (load32i(rawAbsPtr + 4L))
                rawAbsPtr <- fwd + hb
                headerTag <- int64 (load32i rawAbsPtr) &&& 0xFFL
            let companionRaw = int64 (load32i(rawAbsPtr + 8L))
            if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then
                let mutable compAbsPtr = companionRaw + hb
                let mutable compTag = int64 (load32i compAbsPtr) &&& 0xFFL
                while compTag = 7L do
                    let fwd = int64 (load32i(compAbsPtr + 4L))
                    compAbsPtr <- fwd + hb
                    compTag <- int64 (load32i compAbsPtr) &&& 0xFFL
                if compTag = 2L then
                    objGetShapeOwn compAbsPtr nameHash obj nameStr
                else
                    store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
                    3L
            else
                store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
                3L
    @>
    defineBuiltin "objGetFunctionCompanionByHash" quot.Raw

let createObjGetFunctionByNameBuiltin (ctxAddr: int64) : Builtin =
    let prototypeHash = hashPropertyName "prototype"
    let protoNameHash = hashPropertyName "__proto__"
    let callHash = hashPropertyName "call"
    let nameHash = hashPropertyName "name"
    let promiseHash = hashPropertyName "Promise"
    let resolveHash = hashPropertyName "resolve"
    let rejectHash = hashPropertyName "reject"
    let allHash = hashPropertyName "all"
    let raceHash = hashPropertyName "race"
    let allSettledHash = hashPropertyName "allSettled"
    let anyHash = hashPropertyName "any"
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let functionProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("FunctionProtoAddr"))
    let globalThisOffset = int64 (Marshal.OffsetOf<RuntimeContext>("GlobalThis"))
    let propertyLookupFoundOffset = int64 (Marshal.OffsetOf<RuntimeContext>("PropertyLookupFound"))
    let quot = <@
        fun (obj: int64) (nameStr: int64) ->
            let s = Str.open_ (int32 nameStr)
            let strLen = Str.length s
            let mutable hashI3 = 0L
            let mutable hash3 = ~~~0x340d631b7bdddcdaL
            while hashI3 < strLen do
                hash3 <- (hash3 ^^^ (Str.get s hashI3)) * 0x100000001b3L
                hashI3 <- hashI3 + 1L
            let isPromiseStaticHash =
                hash3 = resolveHash
                || hash3 = rejectHash
                || hash3 = allHash
                || hash3 = raceHash
                || hash3 = allSettledHash
                || hash3 = anyHash
            if hash3 = prototypeHash then
                let proto = objGetFunctionPrototype obj
                store64i(ctxAddr + propertyLookupFoundOffset) 1L |> ignore
                proto
            elif hash3 = protoNameHash then
                let chainResult = objGetFunctionCompanionByHash obj hash3 nameStr
                if load64i(ctxAddr + propertyLookupFoundOffset) <> 0L then
                    chainResult
                else
                    store64i(ctxAddr + propertyLookupFoundOffset) 1L |> ignore
                    load64i(ctxAddr + functionProtoOffset)
            elif hash3 = nameHash then
                let hb = load64i(ctxAddr + heapBaseOffset)
                let mutable rawAbsPtr = obj + hb
                let mutable headerTag = int64 (load32i rawAbsPtr) &&& 0xFFL
                while headerTag = 7L do
                    let fwd = int64 (load32i(rawAbsPtr + 4L))
                    rawAbsPtr <- fwd + hb
                    headerTag <- int64 (load32i rawAbsPtr) &&& 0xFFL
                if headerTag = 3L then
                    store64i(ctxAddr + propertyLookupFoundOffset) 1L |> ignore
                    int64 (load32i(rawAbsPtr + 12L))
                else
                    store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
                    3L
            elif hash3 = callHash then
                objGetFunctionFallbackByHash obj hash3 nameStr
            else
                let chainResult = objGetFunctionCompanionByHash obj hash3 nameStr
                if load64i(ctxAddr + propertyLookupFoundOffset) <> 0L then
                    chainResult
                else
                    let fallback = objGetFunctionFallbackByHash obj hash3 nameStr
                    if load64i(ctxAddr + propertyLookupFoundOffset) <> 0L then
                        fallback
                    elif isPromiseStaticHash then
                        let gtBits = int64 (load32i(ctxAddr + globalThisOffset))
                        if gtBits <> 0L && (gtBits &&& 7L) = 0L then
                            let hb = load64i(ctxAddr + heapBaseOffset)
                            let gtAbs = gtBits + hb
                            let livePromiseBits = objGetShapeChain gtAbs promiseHash gtBits 0L
                            if load64i(ctxAddr + propertyLookupFoundOffset) <> 0L
                               && obj = livePromiseBits then
                                let hiddenComp = objGetFunctionCompanionByHash livePromiseBits hash3 nameStr
                                if load64i(ctxAddr + propertyLookupFoundOffset) <> 0L then
                                    hiddenComp
                                else
                                    objGetFunctionFallbackByHash livePromiseBits hash3 nameStr
                            else
                                store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
                                3L
                        else
                            store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
                            3L
                    else
                        store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
                        3L
    @>
    defineBuiltin "objGetFunctionByName" quot.Raw

let createObjGetByHashBuiltin (ctxAddr: int64) : Builtin =
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let arrayProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ArrayProtoAddr"))
    let functionProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("FunctionProtoAddr"))
    let regexpProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RegExpProtoAddr"))
    let stringProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("StringProtoAddr"))
    let numberProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NumberProtoAddr"))
    let booleanProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("BooleanProtoAddr"))
    let globalThisOffset = int64 (Marshal.OffsetOf<RuntimeContext>("GlobalThis"))
    let accessorGetterFnOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorGetterFn"))
    let accessorThisObjOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorThisObj"))
    let proxyTargetOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ProxyTarget"))
    let proxyPropKeyOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ProxyPropKey"))
    let proxyReceiverOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ProxyReceiver"))
    let propertyLookupFoundOffset = int64 (Marshal.OffsetOf<RuntimeContext>("PropertyLookupFound"))
    let lengthHash = hashPropertyName "length"
    let protoHash = hashPropertyName "__proto__"
    let prototypeHash = hashPropertyName "prototype"
    let nameHashConst = hashPropertyName "name"
    let sourceHash = hashPropertyName "source"
    let flagsHash = hashPropertyName "flags"
    let lastIndexHash = hashPropertyName "lastIndex"
    let promiseHash = hashPropertyName "Promise"
    let resolveHash = hashPropertyName "resolve"
    let rejectHash = hashPropertyName "reject"
    let allHash = hashPropertyName "all"
    let raceHash = hashPropertyName "race"
    let allSettledHash = hashPropertyName "allSettled"
    let anyHash = hashPropertyName "any"
    let quot = <@
        fun (obj: int64) (nameHash: int64) ->
            store64i(ctxAddr + accessorGetterFnOffset) 0L |> ignore
            store64i(ctxAddr + accessorThisObjOffset) 0L |> ignore
            store64i(ctxAddr + proxyTargetOffset) 0L |> ignore
            store64i(ctxAddr + proxyPropKeyOffset) 0L |> ignore
            store64i(ctxAddr + proxyReceiverOffset) 0L |> ignore
            store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
            let hb = load64i(ctxAddr + heapBaseOffset)
            let lookupProtoByOffset (protoOffset: int64) (receiver: int64) =
                let protoRaw = load64i(ctxAddr + protoOffset)
                if protoRaw <> 0L && (protoRaw &&& 7L) = 0L then
                    objGetShapeChain (protoRaw + hb) nameHash receiver 0L
                else
                    3L
            let tag = obj &&& 7L
            if tag = 1L then
                lookupProtoByOffset numberProtoOffset obj
            elif tag = 4L || tag = 5L then
                lookupProtoByOffset booleanProtoOffset obj
            elif tag = 0L && obj <> 0L then
                let mutable absPtr = obj + hb
                let mutable heapTag = int64 (load32i absPtr) &&& 0xFFL
                while heapTag = 7L do
                    let fwd = int64 (load32i(absPtr + 4L))
                    absPtr <- fwd + hb
                    heapTag <- int64 (load32i absPtr) &&& 0xFFL
                let liveObj = absPtr - hb
                if heapTag = 1L then
                    if nameHash = lengthHash then
                        let sLen = (int64 (load32i absPtr)) >>> 8
                        int64 (mkSmi (int32 sLen))
                    else
                        lookupProtoByOffset stringProtoOffset liveObj
                elif heapTag = 0L then
                    lookupProtoByOffset numberProtoOffset liveObj
                elif heapTag = 4L then
                    if nameHash = lengthHash then
                        let arrLen = (int64 (load32i absPtr)) >>> 16
                        int64 (mkSmi (int32 arrLen))
                    elif nameHash = protoHash then
                        load64i(ctxAddr + arrayProtoOffset)
                    else
                        let companionRaw = int64 (load32i(absPtr + 4L))
                        let expVal =
                            if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then
                                let compAbs = companionRaw + hb
                                if (int64 (load32i compAbs) &&& 0xFFL) = 2L then
                                    objGetShapeChain compAbs nameHash liveObj 0L
                                else
                                    3L
                            else
                                3L
                        if load64i(ctxAddr + propertyLookupFoundOffset) <> 0L then expVal else lookupProtoByOffset arrayProtoOffset liveObj
                elif heapTag = 6L then
                    if nameHash = sourceHash then
                        int64 (load32i(absPtr + 12L))
                    elif nameHash = flagsHash then
                        let flags = load8i(absPtr + 1L)
                        let mutable count = 0L
                        if flags &&& 1L <> 0L then count <- count + 1L
                        if flags &&& 2L <> 0L then count <- count + 1L
                        if flags &&& 4L <> 0L then count <- count + 1L
                        if flags &&& 8L <> 0L then count <- count + 1L
                        let out = Str.create count
                        let mutable wi = 0L
                        if flags &&& 1L <> 0L then
                            Str.set out wi 103L
                            wi <- wi + 1L
                        if flags &&& 2L <> 0L then
                            Str.set out wi 105L
                            wi <- wi + 1L
                        if flags &&& 4L <> 0L then
                            Str.set out wi 109L
                            wi <- wi + 1L
                        if flags &&& 8L <> 0L then
                            Str.set out wi 115L
                        Str.finish out
                    elif nameHash = lastIndexHash then
                        mkSmi (load32i(absPtr + 4L))
                    else
                        lookupProtoByOffset regexpProtoOffset liveObj
                elif heapTag = 2L || heapTag = 5L then
                    let result = objGetShapeChain absPtr nameHash liveObj 0L
                    let mutable currentGlobalLiveOff = int64 (load32i(ctxAddr + globalThisOffset))
                    if currentGlobalLiveOff <> 0L && (currentGlobalLiveOff &&& 7L) = 0L then
                        let mutable globalAbs = currentGlobalLiveOff + hb
                        let mutable globalTag = int64 (load32i globalAbs) &&& 0xFFL
                        while globalTag = 7L do
                            currentGlobalLiveOff <- int64 (load32i(globalAbs + 4L))
                            globalAbs <- currentGlobalLiveOff + hb
                            globalTag <- int64 (load32i globalAbs) &&& 0xFFL
                        store32i(ctxAddr + globalThisOffset) (int32 currentGlobalLiveOff) |> ignore
                    result
                elif heapTag = 3L then
                    if nameHash = prototypeHash then
                        objGetFunctionPrototype liveObj
                    elif nameHash = nameHashConst then
                        int64 (load32i(absPtr + 12L))
                    else
                        let chainResult = objGetFunctionCompanionByHash liveObj nameHash 0L
                        if load64i(ctxAddr + propertyLookupFoundOffset) <> 0L then
                            chainResult
                        else
                            let fallback = objGetFunctionFallbackByHash liveObj nameHash 0L
                            if load64i(ctxAddr + propertyLookupFoundOffset) <> 0L then
                                fallback
                            elif nameHash = resolveHash
                                 || nameHash = rejectHash
                                 || nameHash = allHash
                                 || nameHash = raceHash
                                 || nameHash = allSettledHash
                                 || nameHash = anyHash then
                                let gtBits = int64 (load32i(ctxAddr + globalThisOffset))
                                if gtBits <> 0L && (gtBits &&& 7L) = 0L then
                                    let gtAbs = gtBits + hb
                                    let livePromiseBits = objGetShapeChain gtAbs promiseHash gtBits 0L
                                    if load64i(ctxAddr + propertyLookupFoundOffset) <> 0L && livePromiseBits = liveObj then
                                        let hiddenComp = objGetFunctionCompanionByHash livePromiseBits nameHash 0L
                                        if load64i(ctxAddr + propertyLookupFoundOffset) <> 0L then hiddenComp else objGetFunctionFallbackByHash livePromiseBits nameHash 0L
                                    else
                                        store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
                                        3L
                                else
                                    store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
                                    3L
                            else
                                store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
                                3L
                else
                    3L
            else
                3L
    @>
    defineBuiltin "obj_get_by_hash" quot.Raw

let createObjSetNamedObjectPropExistingBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let shapeCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeCount"))
    let validityCellBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ValidityCellBase"))
    let accessorSetterFnOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterFn"))
    let accessorSetterThisObjOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterThisObj"))
    let accessorSetterValueOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterValue"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameSymbolOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameSymbol"))
    let nameTableBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NameTableBase"))
    let nameTableCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NameTableCount"))
    let currentNameSymbolOffset = int64 (Marshal.OffsetOf<RuntimeContext>("CurrentNameSymbol"))
    let nameEntrySize = int64 NameSymbols.EntrySize
    let nameEntryStringBitsOffset = int64 NameSymbols.StringBitsOffset
    let quot = <@
        fun (obj: int64) (nameStr: int64) (value: int64) ->
            let liveValue = value
            let mutable rawAbsPtr = obj + QMarkers.heapBase()
            let mutable headerTag = int64 (load32i rawAbsPtr) &&& 0xFFL
            while headerTag = 7L do
                let fwd = int64 (load32i(rawAbsPtr + 4L))
                rawAbsPtr <- fwd + QMarkers.heapBase()
                headerTag <- int64 (load32i rawAbsPtr) &&& 0xFFL
            let liveObjOff = rawAbsPtr - QMarkers.heapBase()
            let s = Str.open_ (int32 nameStr)
            let strLen = Str.length s
            let mutable hashI = 0L
            let mutable hash = ~~~0x340d631b7bdddcdaL
            while hashI < strLen do
                hash <- (hash ^^^ (Str.get s hashI)) * 0x100000001b3L
                hashI <- hashI + 1L
            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
            let nameTableBase = load64i(ctxAddr + nameTableBaseOffset)
            let activeNameSymbol = load64i(ctxAddr + currentNameSymbolOffset)
            let activeNameSymbolMatchesName =
                activeNameSymbol > 0L &&
                activeNameSymbol < load64i(ctxAddr + nameTableCountOffset) &&
                nameTableBase <> 0L &&
                int64 (load32i(nameTableBase + activeNameSymbol * nameEntrySize + nameEntryStringBitsOffset)) = nameStr
            let curShapeId = int64 (load32i(rawAbsPtr + 4L))
            let shapeCount = load64i(ctxAddr + shapeCountOffset)
            let curShapeIdx = curShapeId >>> 8
            if curShapeIdx < 0L then
                -1L
            else
            let curDescAddr = shapeTableBase + (curShapeIdx * shapeDescSize)
            let curDescHdr = Shape.header curDescAddr
            let curPropCount = int64 (load32i curDescAddr)
            let rec scanExisting (blk: Ptr<NativeShapeHeader>) (bj: int64) (j: int64) : int64 =
                if j < curPropCount then
                    if bj >= int64 Sizes.ShapePropsPerBlock then
                        let nextBlk = Shape.nextBlockPtr blk |> deref |> Shape.header
                        scanExisting nextBlk 0L j
                    else
                        let desc = Shape.propPtr blk bj
                        let h = ShapeProp.nameHashPtr desc |> deref
                        let descAddr = raw blk + shapeHeaderSize + bj * propDescSize
                        if h = hash then
                            let rawSI = int64 (ShapeProp.slotIndexPtr desc |> deref)
                            let si = rawSI &&& 0xFFFFL
                            let propFlags = (rawSI >>> 16) &&& 0xFFL
                            if (propFlags &&& 24L) <> 0L then
                                if (propFlags &&& 16L) <> 0L then
                                    let setterFn = obj_get_accessor_setter liveObjOff nameStr
                                    store64i(ctxAddr + accessorSetterFnOffset) setterFn |> ignore
                                    store64i(ctxAddr + accessorSetterThisObjOffset) liveObjOff |> ignore
                                    store64i(ctxAddr + accessorSetterValueOffset) value |> ignore
                                    0x7L
                                else value
                            else
                                if (propFlags &&& 0x80L) <> 0L && (propFlags &&& 1L) = 0L then value
                                else
                                    let slotAddr = int64 (load32i(rawAbsPtr + 8L)) + QMarkers.heapBase() + 4L + si * 4L
                                    store32i slotAddr (int32 value) |> ignore
                                    let cellIdx = int64 (Shape.validityCellIdxPtr curDescHdr |> deref)
                                    if cellIdx > 0L then
                                        let vcBase = load64i(ctxAddr + validityCellBaseOffset)
                                        store32i(vcBase + cellIdx) 0 |> ignore
                                    value
                        else scanExisting blk (bj + 1L) (j + 1L)
                else -1L
            scanExisting curDescHdr 0L 0L
    @>
    defineBuiltin "objSetNamedObjectPropExisting" quot.Raw

let createObjSetNamedObjectPropProtoSetterBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let shapeCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeCount"))
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let accessorSetterFnOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterFn"))
    let accessorSetterThisObjOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterThisObj"))
    let accessorSetterValueOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterValue"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let heapTagObject = 2L
    let protoNameHash = hashPropertyName "__proto__"
    let quot = <@
        fun (obj: int64) (nameStr: int64) (value: int64) ->
            let liveValue = value
            let mutable rawAbsPtr = obj + QMarkers.heapBase()
            let mutable headerTag = int64 (load32i rawAbsPtr) &&& 0xFFL
            while headerTag = 7L do
                let fwd = int64 (load32i(rawAbsPtr + 4L))
                rawAbsPtr <- fwd + QMarkers.heapBase()
                headerTag <- int64 (load32i rawAbsPtr) &&& 0xFFL
            let liveObjOff = rawAbsPtr - QMarkers.heapBase()
            let s = Str.open_ (int32 nameStr)
            let strLen = Str.length s
            let mutable hashI = 0L
            let mutable hash = ~~~0x340d631b7bdddcdaL
            while hashI < strLen do
                hash <- (hash ^^^ (Str.get s hashI)) * 0x100000001b3L
                hashI <- hashI + 1L
            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
            let curShapeId = int64 (load32i(rawAbsPtr + 4L))
            let shapeCount = load64i(ctxAddr + shapeCountOffset)
            let curShapeIdx = curShapeId >>> 8
            if curShapeIdx < 0L then
                -1L
            else
            let curDescAddr = shapeTableBase + (curShapeIdx * shapeDescSize)
            let curDescHdr = Shape.header curDescAddr
            let mutable setterFound = 0L
            let mutable protoDA = curDescHdr
            let mutable protoAbs = rawAbsPtr
            let mutable protoWalking = 1L
            while protoWalking > 0L && setterFound = 0L do
                let protoFlags = int64 (Shape.flagsPtr protoDA |> deref)
                if (protoFlags &&& 1L) <> 1L then
                    protoWalking <- 0L
                else
                    let protoPC2 = int64 (Shape.propCountPtr protoDA |> deref)
                    let mutable foundProtoProp = 3L
                    let mutable foundProtoPropFlag = 0L
                    let mutable pblk = protoDA
                    let mutable pbj = 0L
                    let mutable ppi = 0L
                    while ppi < protoPC2 && foundProtoPropFlag = 0L do
                        if pbj >= int64 Sizes.ShapePropsPerBlock then
                            pblk <- Shape.nextBlockPtr pblk |> deref |> Shape.header
                            pbj <- 0L
                        let ppd = Shape.propPtr pblk pbj
                        let protoHash = ShapeProp.nameHashPtr ppd |> deref
                        if protoHash = protoNameHash then
                            let rawPSI = int64 (ShapeProp.slotIndexPtr ppd |> deref)
                            let psi = rawPSI &&& 0xFFFFL
                            foundProtoProp <- int64 (load32i(int64 (load32i(protoAbs + 8L)) + QMarkers.heapBase() + 4L + psi * 4L))
                            foundProtoPropFlag <- 1L
                        pbj <- pbj + 1L
                        ppi <- ppi + 1L
                    let rawP =
                        if foundProtoPropFlag <> 0L then foundProtoProp
                        else int64 (load32i(int64 (load32i(protoAbs + 8L)) + QMarkers.heapBase() + 4L))
                    if (rawP &&& 7L) <> 0L || rawP = 0L then
                        protoWalking <- 0L
                    else
                        let hb = load64i(ctxAddr + heapBaseOffset)
                        let mutable nextAbs = rawP + hb
                        let mutable nextHT = load8i nextAbs
                        while nextHT = 7L do
                            let fwd = int64 (load32i(nextAbs + 4L))
                            nextAbs <- fwd + hb
                            nextHT <- load8i nextAbs
                        if nextHT <> heapTagObject then
                            protoWalking <- 0L
                        else
                            let nextSID = int64 (load32i(nextAbs + 4L))
                            let nextDescA = Shape.header (shapeTableBase + ((nextSID >>> 8) * shapeDescSize))
                            let nextPC = int64 (Shape.propCountPtr nextDescA |> deref)
                            let mutable pb = nextDescA
                            let mutable pj = 0L
                            let mutable pi = 0L
                            while pi < nextPC && setterFound = 0L do
                                if pj >= int64 Sizes.ShapePropsPerBlock then
                                    pb <- Shape.nextBlockPtr pb |> deref |> Shape.header
                                    pj <- 0L
                                let pd = Shape.propPtr pb pj
                                if ShapeProp.nameHashPtr pd |> deref = hash then
                                    let rawSI3 = int64 (ShapeProp.slotIndexPtr pd |> deref)
                                    let pf3 = (rawSI3 >>> 16) &&& 0xFFL
                                    if (pf3 &&& 16L) <> 0L then
                                        let setterFn3 = obj_get_accessor_setter (nextAbs - hb) nameStr
                                        store64i(ctxAddr + accessorSetterFnOffset) setterFn3 |> ignore
                                        store64i(ctxAddr + accessorSetterThisObjOffset) liveObjOff |> ignore
                                        store64i(ctxAddr + accessorSetterValueOffset) value |> ignore
                                        setterFound <- 0x7L
                                pj <- pj + 1L
                                pi <- pi + 1L
                            if setterFound = 0L then
                                let protoObj = nextAbs - hb
                                let dynFlags = objDynMapGetFlags protoObj nameStr
                                if dynFlags >= 0L && (dynFlags &&& 16L) <> 0L then
                                    let setterFn = obj_get_accessor_setter protoObj nameStr
                                    store64i(ctxAddr + accessorSetterFnOffset) setterFn |> ignore
                                    store64i(ctxAddr + accessorSetterThisObjOffset) liveObjOff |> ignore
                                    store64i(ctxAddr + accessorSetterValueOffset) value |> ignore
                                    setterFound <- 0x7L
                            if setterFound = 0L then
                                protoAbs <- nextAbs
                                protoDA <- nextDescA
            if setterFound <> 0L then setterFound else -1L
    @>
    defineBuiltin "objSetNamedObjectPropProtoSetter" quot.Raw

let createObjSetNamedObjectPropProtoWriteBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let validityCellBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ValidityCellBase"))
    let validityCellIdxFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("ValidityCellIdx"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let protoNameHash = hashPropertyName "__proto__"
    let quot = <@
        fun (obj: int64) (nameStr: int64) (value: int64) ->
            let mutable rawAbsPtr = obj + QMarkers.heapBase()
            let mutable headerTag = int64 (load32i rawAbsPtr) &&& 0xFFL
            while headerTag = 7L do
                let fwd = int64 (JsForwarding.forwarded (JsForwarding.header rawAbsPtr))
                rawAbsPtr <- fwd + QMarkers.heapBase()
                headerTag <- int64 (load32i rawAbsPtr) &&& 0xFFL
            let s = Str.open_ (int32 nameStr)
            let strLen = Str.length s
            let mutable hashI = 0L
            let mutable hash = ~~~0x340d631b7bdddcdaL
            while hashI < strLen do
                hash <- (hash ^^^ (Str.get s hashI)) * 0x100000001b3L
                hashI <- hashI + 1L
            if hash <> protoNameHash then
                -1L
            else
                let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                let objHdr = JsObject.header rawAbsPtr
                let curShapeId = int64 (JsObject.shapeId objHdr)
                let curDescAddr = shapeTableBase + ((curShapeId >>> 8) * shapeDescSize)
                let curDescHdr = Shape.header curDescAddr
                let curFlags = int64 (Shape.flagsPtr curDescHdr |> deref)
                if (curFlags &&& 1L) <> 1L then
                    -1L
                else
                    let propsRef = int64 (JsObject.propsRef objHdr)
                    if propsRef <> 0L && (propsRef &&& 7L) = 0L then
                        let protoSlot = JsObject.slotPtr objHdr 0L
                        writeBarrier protoSlot value
                        (protoSlot .*-> fun s -> s.Value) *<- int32 value
                    let cellIdx = int64 (load32i(curDescAddr + validityCellIdxFieldOffset))
                    if cellIdx > 0L then
                        let vcBase = load64i(ctxAddr + validityCellBaseOffset)
                        store32i(vcBase + cellIdx) 0 |> ignore
                    value
    @>
    defineBuiltin "objSetNamedObjectPropProtoWrite" quot.Raw

let createObjSetNamedObjectPropFrontBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let globalThisOffset = int64 (Marshal.OffsetOf<RuntimeContext>("GlobalThis"))
    let flagsFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("Flags"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let accessorSetterFnOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterFn"))
    let accessorSetterThisObjOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterThisObj"))
    let accessorSetterValueOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterValue"))
    let proxyTargetOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ProxyTarget"))
    let proxyPropKeyOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ProxyPropKey"))
    let proxyReceiverOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ProxyReceiver"))
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let quot = <@
        fun (obj: int64) (nameStr: int64) (value: int64) ->
            if (obj &&& 7L) <> 0L || obj = 0L then
                value
            else
            let mutable rawAbsPtr = obj + QMarkers.heapBase()
            let mutable headerTag = int64 (load32i rawAbsPtr) &&& 0xFFL
            while headerTag = 7L do
                let fwd = int64 (load32i(rawAbsPtr + 4L))
                rawAbsPtr <- fwd + QMarkers.heapBase()
                headerTag <- int64 (load32i rawAbsPtr) &&& 0xFFL
            let liveObjOff = rawAbsPtr - QMarkers.heapBase()
            let currentGlobalOff = int64 (load32i(ctxAddr + globalThisOffset))
            let mutable currentGlobalLiveOff = currentGlobalOff
            if currentGlobalLiveOff <> 0L && (currentGlobalLiveOff &&& 7L) = 0L then
                let mutable globalAbs = currentGlobalLiveOff + QMarkers.heapBase()
                let mutable globalTag = int64 (load32i globalAbs) &&& 0xFFL
                while globalTag = 7L do
                    currentGlobalLiveOff <- int64 (load32i(globalAbs + 4L))
                    globalAbs <- currentGlobalLiveOff + QMarkers.heapBase()
                    globalTag <- int64 (load32i globalAbs) &&& 0xFFL
                if currentGlobalLiveOff <> currentGlobalOff then
                    store32i(ctxAddr + globalThisOffset) (int32 currentGlobalLiveOff) |> ignore
            let _isGlobalThis =
                currentGlobalLiveOff <> 0L &&
                (currentGlobalLiveOff &&& 7L) = 0L &&
                liveObjOff = currentGlobalLiveOff
            let s = Str.open_ (int32 nameStr)
            let strLen = Str.length s
            let mutable hashI = 0L
            let mutable hash = ~~~0x340d631b7bdddcdaL
            while hashI < strLen do
                hash <- (hash ^^^ (Str.get s hashI)) * 0x100000001b3L
                hashI <- hashI + 1L
            let absPtr = rawAbsPtr
            let protoWrite = objSetNamedObjectPropProtoWrite liveObjOff nameStr value
            if protoWrite >= 0L then protoWrite
            else
            let curFlags2 =
                let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                let curShapeId = int64 (load32i(absPtr + 4L))
                let curDescAddr = shapeTableBase + ((curShapeId >>> 8) * shapeDescSize)
                int64 (load32i(curDescAddr + flagsFieldOffset))
            if (curFlags2 &&& 2L) <> 0L then
                let setTrap = int64 (load32i(absPtr + 24L))
                if setTrap <> 3L && setTrap &&& 7L = 0L && setTrap <> 0L then
                    let target = int64 (load32i(absPtr + 12L))
                    let handler = int64 (load32i(absPtr + 16L))
                    store64i(ctxAddr + accessorSetterFnOffset) setTrap |> ignore
                    store64i(ctxAddr + accessorSetterThisObjOffset) handler |> ignore
                    store64i(ctxAddr + accessorSetterValueOffset) value |> ignore
                    store64i(ctxAddr + proxyTargetOffset) target |> ignore
                    store64i(ctxAddr + proxyPropKeyOffset) nameStr |> ignore
                    store64i(ctxAddr + proxyReceiverOffset) liveObjOff |> ignore
                    0x7L
                else 3L
            else
            let existing = objSetNamedObjectPropExisting liveObjOff nameStr value
            if existing >= 0L then existing
            else
                let dynFlags = objDynMapGetFlags liveObjOff nameStr
                if dynFlags >= 0L then
                    if (dynFlags &&& 24L) <> 0L then
                        if (dynFlags &&& 16L) <> 0L then
                            let setterFn = obj_get_accessor_setter liveObjOff nameStr
                            store64i(ctxAddr + accessorSetterFnOffset) setterFn |> ignore
                            store64i(ctxAddr + accessorSetterThisObjOffset) liveObjOff |> ignore
                            store64i(ctxAddr + accessorSetterValueOffset) value |> ignore
                            0x7L
                        else
                            value
                    elif (dynFlags &&& 1L) <> 0L then
                        objDynMapSet liveObjOff nameStr value
                    else
                        value
                else
                    objSetNamedObjectPropProtoSetter liveObjOff nameStr value
    @>
    defineBuiltin "objSetNamedObjectPropFront" quot.Raw

let createObjSetNamedObjectPropCachedChildBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let shapeCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeCount"))
    let globalThisOffset = int64 (Marshal.OffsetOf<RuntimeContext>("GlobalThis"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let flagsFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("Flags"))
    let validityCellIdxFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("ValidityCellIdx"))
    let validityCellBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ValidityCellBase"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameStrOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let descNameSymbolOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameSymbol"))
    let nameTableBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NameTableBase"))
    let nameTableCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NameTableCount"))
    let currentNameSymbolOffset = int64 (Marshal.OffsetOf<RuntimeContext>("CurrentNameSymbol"))
    let nameEntrySize = int64 NameSymbols.EntrySize
    let nameEntryHashOffset = int64 NameSymbols.HashOffset
    let nameEntryStringBitsOffset = int64 NameSymbols.StringBitsOffset
    let maxPB = int64 MaxPropsPerBlock
    let maxTransitionsL = 0L
    let maxPropsForTransCacheL = -1L
    let allocPtrOffset = 0L
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let youngFromBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("YoungFromBase"))
    let youngSizeOffset = int64 (Marshal.OffsetOf<RuntimeContext>("YoungSize"))
    let oldGenBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("OldGenBase"))
    let oldAllocPtrOffset = int64 (Marshal.OffsetOf<RuntimeContext>("OldAllocPtr"))
    let oldGenEndOffset = int64 (Marshal.OffsetOf<RuntimeContext>("OldGenEnd"))
    let cardTableBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("CardTableBase"))
    let dirtyCardMinOffset = int64 (Marshal.OffsetOf<RuntimeContext>("DirtyCardMin"))
    let dirtyCardMaxOffset = int64 (Marshal.OffsetOf<RuntimeContext>("DirtyCardMax"))
    let prototypeHash = hashPropertyName "prototype"
    let protoNameHash = hashPropertyName "__proto__"
    let heapTagObject = 2L
    let shapeAllocCatchupCounterAddr = shapeAllocCatchupAddr
    let quot = <@
        fun (obj: int64) (nameStr: int64) (value: int64) ->
            let mutable rawAbsPtr = obj + QMarkers.heapBase()
            let mutable headerTag = int64 (load32i rawAbsPtr) &&& 0xFFL
            while headerTag = 7L do
                let fwd = int64 (load32i(rawAbsPtr + 4L))
                rawAbsPtr <- fwd + QMarkers.heapBase()
                headerTag <- int64 (load32i rawAbsPtr) &&& 0xFFL
            let mutable liveObjOff = rawAbsPtr - QMarkers.heapBase()
            let currentGlobalOff = int64 (load32i(ctxAddr + globalThisOffset))
            let mutable currentGlobalLiveOff = currentGlobalOff
            if currentGlobalLiveOff <> 0L && (currentGlobalLiveOff &&& 7L) = 0L then
                let mutable globalAbs = currentGlobalLiveOff + QMarkers.heapBase()
                let mutable globalTag = int64 (load32i globalAbs) &&& 0xFFL
                while globalTag = 7L do
                    currentGlobalLiveOff <- int64 (load32i(globalAbs + 4L))
                    globalAbs <- currentGlobalLiveOff + QMarkers.heapBase()
                    globalTag <- int64 (load32i globalAbs) &&& 0xFFL
                if currentGlobalLiveOff <> currentGlobalOff then
                    store32i(ctxAddr + globalThisOffset) (int32 currentGlobalLiveOff) |> ignore
            let isGlobalThis =
                currentGlobalLiveOff <> 0L &&
                (currentGlobalLiveOff &&& 7L) = 0L &&
                liveObjOff = currentGlobalLiveOff
            let s = Str.open_ (int32 nameStr)
            let strLen = Str.length s
            let mutable hashI = 0L
            let mutable hash = ~~~0x340d631b7bdddcdaL
            while hashI < strLen do
                hash <- (hash ^^^ (Str.get s hashI)) * 0x100000001b3L
                hashI <- hashI + 1L
            let hasDynamicMapEntries =
                not isGlobalThis &&
                hash <> prototypeHash &&
                hash <> protoNameHash &&
                objDynMapLiveCount liveObjOff > 0L
            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
            let mutable absPtr = rawAbsPtr
            let curShapeId = int64 (load32i(absPtr + 4L))
            let shapeCountRaw = load64i(ctxAddr + shapeCountOffset)
            let curTableIdxRaw = curShapeId >>> 8
            let shapeCount =
                if curTableIdxRaw >= shapeCountRaw then
                    let bumped = curTableIdxRaw + 1L
                    store64i(ctxAddr + shapeCountOffset) bumped |> ignore
                    store64i shapeAllocCatchupCounterAddr (load64i shapeAllocCatchupCounterAddr + bumped - shapeCountRaw) |> ignore
                    bumped
                else shapeCountRaw
            let curTableIdx = if curTableIdxRaw >= 0L then curTableIdxRaw else 0L
            let curDescAddr = shapeTableBase + curTableIdx * shapeDescSize
            let curHdr = Shape.header curDescAddr
            let curPropCount = int64 (load32i curDescAddr)
            let cachedChildIdx = shape_transition_lookup curTableIdx hash
            if hasDynamicMapEntries || cachedChildIdx < 0L || cachedChildIdx >= shapeCount then
                -1L
            else
                let hasProtoSlotC = int64 (load32i(curDescAddr + flagsFieldOffset)) &&& 1L
                let slotIdxC = curPropCount + hasProtoSlotC
                let normalizeHeapBits (bits: int64) =
                    if bits = 0L || (bits &&& 7L) <> 0L then bits
                    else
                        let mutable abs = bits + QMarkers.heapBase()
                        let mutable tag = int64 (load32i abs) &&& 0xFFL
                        let mutable live = bits
                        while tag = 7L do
                            live <- int64 (load32i(abs + 4L))
                            abs <- live + QMarkers.heapBase()
                            tag <- int64 (load32i abs) &&& 0xFFL
                        live
                let stringEquals (aBits: int64) (bBits: int64) =
                    let aLive = normalizeHeapBits aBits
                    let bLive = normalizeHeapBits bBits
                    if aLive = bLive then
                        true
                    elif aLive = 0L || bLive = 0L || (aLive &&& 7L) <> 0L || (bLive &&& 7L) <> 0L then
                        false
                    else
                        let aAbs = aLive + QMarkers.heapBase()
                        let bAbs = bLive + QMarkers.heapBase()
                        let aTag = int64 (load32i aAbs) &&& 0xFFL
                        let bTag = int64 (load32i bAbs) &&& 0xFFL
                        if aTag <> 1L || bTag <> 1L then
                            false
                        else
                            let a = Str.open_ (int32 aLive)
                            let b = Str.open_ (int32 bLive)
                            let len = Str.length a
                            if len <> Str.length b then
                                false
                            else
                                let mutable i = 0L
                                let mutable ok = true
                                while i < len && ok do
                                    if Str.get a i <> Str.get b i then ok <- false
                                    i <- i + 1L
                                ok
                let childDescAddr = shapeTableBase + cachedChildIdx * shapeDescSize
                let childPropCount = int64 (load32i childDescAddr)
                let activeNameStr = normalizeHeapBits nameStr
                let activeNameSymbol = load64i(ctxAddr + currentNameSymbolOffset)
                let nameTableBase = load64i(ctxAddr + nameTableBaseOffset)
                let activeNameSymbolMatchesHash =
                    activeNameSymbol > 0L &&
                    activeNameSymbol < load64i(ctxAddr + nameTableCountOffset) &&
                    nameTableBase <> 0L &&
                    load64i(nameTableBase + activeNameSymbol * nameEntrySize + nameEntryHashOffset) = hash &&
                    (activeNameStr = 0L ||
                     stringEquals activeNameStr (int64 (load32i(nameTableBase + activeNameSymbol * nameEntrySize + nameEntryStringBitsOffset))))
                let mutable validatedChild = 0L
                let mutable vblk = childDescAddr
                let mutable vbj = 0L
                let mutable vpi = 0L
                while vpi < childPropCount && validatedChild = 0L do
                    if vbj >= maxPB then
                        vblk <- load64i(vblk + shapeHeaderSize + maxPB * propDescSize)
                        vbj <- 0L
                    let pd = vblk + shapeHeaderSize + vbj * propDescSize
                    let rawSI = int64 (load32i(pd + 8L))
                    let si = rawSI &&& 0xFFFFL
                    let descNameSymbol = int64 (load32i(pd + descNameSymbolOffset))
                    let hashMatches = load64i pd = hash
                    let nameStringMatches =
                        if not hashMatches then
                            false
                        elif activeNameStr = 0L then
                            true
                        else
                            let descNameStr = normalizeHeapBits (int64 (load32i(pd + descNameStrOffset)))
                            if descNameStr = 0L then
                                true
                            elif (descNameStr &&& 7L) <> 0L then
                                true
                            else
                                let descNameAbs = descNameStr + QMarkers.heapBase()
                                let descNameTag = int64 (load32i descNameAbs) &&& 0xFFL
                                descNameTag <> 1L || stringEquals activeNameStr descNameStr
                    let descriptorMatches =
                        nameStringMatches ||
                        (hashMatches && activeNameSymbolMatchesHash && descNameSymbol <> 0L && descNameSymbol = activeNameSymbol)
                    if si = slotIdxC && descriptorMatches then
                        validatedChild <- 1L
                    vbj <- vbj + 1L
                    vpi <- vpi + 1L
                if validatedChild = 0L then
                    -1L
                else
                    let childShapeId = (cachedChildIdx <<< 8) ||| heapTagObject
                    let oldCellIdxC = int64 (load32i(curDescAddr + validityCellIdxFieldOffset))
                    if oldCellIdxC > 0L then
                        store32i(load64i(ctxAddr + validityCellBaseOffset) + oldCellIdxC) 0 |> ignore
                    // New layout: grow the out-of-line props array (object stays put).
                    let hbC = load64i(ctxAddr + heapBaseOffset)
                    let propsOffC = int64 (load32i(absPtr + 8L))
                    let propsAbsC0 = propsOffC + hbC
                    let curCapC = if propsOffC = 0L || (propsOffC &&& 7L) <> 0L then 0L else (int64 (load32i propsAbsC0) >>> 16) &&& 0xFFFFL
                    if slotIdxC >= curCapC then
                        let newCapC = if curCapC * 2L > slotIdxC + 1L then curCapC * 2L else slotIdxC + 17L
                        let newPropsBytesC = (4L + newCapC * 4L + 7L) &&& ~~~7L
                        let newPropsAbsC = load64i(ctxAddr + allocPtrOffset)
                        store32i newPropsAbsC (int32 (8L ||| (0x42L <<< 8) ||| (newCapC <<< 16))) |> ignore
                        let mutable rci = 0L
                        while rci < curCapC do
                            store32i(newPropsAbsC + 4L + rci * 4L) (load32i(propsAbsC0 + 4L + rci * 4L)) |> ignore
                            rci <- rci + 1L
                        while rci < newCapC do
                            store32i(newPropsAbsC + 4L + rci * 4L) 0 |> ignore
                            rci <- rci + 1L
                        store64i(ctxAddr + allocPtrOffset) (newPropsAbsC + newPropsBytesC) |> ignore
                        let objHdrC = JsObject.header absPtr
                        writeBarrier objHdrC (newPropsAbsC - hbC)
                        JsObject.propsRefPtr objHdrC *<- int32 (newPropsAbsC - hbC)
                    let heapBaseC = load64i(ctxAddr + heapBaseOffset)
                    let youngFromBaseC = load64i(ctxAddr + youngFromBaseOffset)
                    let heapAllocEndC = load64i(ctxAddr + allocPtrOffset)
                    let oldGenBaseC = load64i(ctxAddr + oldGenBaseOffset)
                    let oldAllocPtrC = load64i(ctxAddr + oldAllocPtrOffset)
                    let isWritableObjectAbsC (candidate: int64) =
                        (candidate >= youngFromBaseC && candidate < heapAllocEndC) ||
                        (candidate >= oldGenBaseC && candidate < oldAllocPtrC)
                    let maybeMarkWriteC (targetAbsPtr: int64) (storedVal: int64) =
                        if storedVal <> 0L && (storedVal &&& 7L) = 0L then
                            let oldGenEndC = load64i(ctxAddr + oldGenEndOffset)
                            if targetAbsPtr >= oldGenBaseC && targetAbsPtr < oldGenEndC then
                                let childAbs = heapBaseC + storedVal
                                let youngSizeC = load64i(ctxAddr + youngSizeOffset)
                                if childAbs >= youngFromBaseC && childAbs < youngFromBaseC + youngSizeC then
                                    let cardBaseC = load64i(ctxAddr + cardTableBaseOffset)
                                    let cardIdxC = (targetAbsPtr - heapBaseC) >>> 9
                                    store8i (cardBaseC + cardIdxC) 1 |> ignore
                                    let oldMinC = load64i(ctxAddr + dirtyCardMinOffset)
                                    if oldMinC < 0L || cardIdxC < oldMinC then
                                        store64i(ctxAddr + dirtyCardMinOffset) cardIdxC |> ignore
                                    let oldMaxC = load64i(ctxAddr + dirtyCardMaxOffset)
                                    if oldMaxC < 0L || cardIdxC > oldMaxC then
                                        store64i(ctxAddr + dirtyCardMaxOffset) cardIdxC |> ignore
                    let mutable absPtrWriteC = liveObjOff + heapBaseC
                    if not (isWritableObjectAbsC absPtrWriteC) then
                        let mutable retryAbsC = obj + heapBaseC
                        let mutable retryTagC = int64 (load32i retryAbsC) &&& 0xFFL
                        while retryTagC = 7L do
                            let fwdC = int64 (load32i(retryAbsC + 4L))
                            retryAbsC <- fwdC + heapBaseC
                            retryTagC <- int64 (load32i retryAbsC) &&& 0xFFL
                        liveObjOff <- retryAbsC - heapBaseC
                        absPtrWriteC <- retryAbsC
                    absPtr <- absPtrWriteC
                    if isWritableObjectAbsC absPtrWriteC then
                        store32i(absPtrWriteC + 4L) (int32 childShapeId) |> ignore
                        let slotAddrC = int64 (load32i(absPtrWriteC + 8L)) + QMarkers.heapBase() + 4L + slotIdxC * 4L
                        maybeMarkWriteC slotAddrC value
                        store32i slotAddrC (int32 value) |> ignore
                    value
    @>
    defineBuiltin "objSetNamedObjectPropCachedChild" quot.Raw

let createObjSetNamedObjectPropNewShapeBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let shapeCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeCount"))
    let globalThisOffset = int64 (Marshal.OffsetOf<RuntimeContext>("GlobalThis"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let objectSizeFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("ObjectSize"))
    let flagsFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("Flags"))
    let validityCellIdxFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("ValidityCellIdx"))
    let validityCellBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ValidityCellBase"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let descNameStrOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let descNameSymbolOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameSymbol"))
    let maxPB = int64 MaxPropsPerBlock
    let allocPtrOffset = 0L
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let oldGenEndOffset = int64 (Marshal.OffsetOf<RuntimeContext>("OldGenEnd"))
    let maxTransitionsL = 0L
    let maxPropsForTransCacheL = -1L
    let namedShapeMapThreshold = 64L
    let namedShapeParentFanoutThreshold = 32L
    let namedShapeParentFanoutBase = int64 namedShapeParentFanoutBuf
    let namedShapeParentFanoutCapacityL = int64 namedShapeParentFanoutCapacity
    let namedShapeParentFanoutProbeLimit = 64L
    let prototypeHash = hashPropertyName "prototype"
    let protoNameHash = hashPropertyName "__proto__"
    let shapeAllocCatchupCounterAddr = shapeAllocCatchupAddr
    let shapeAllocNamedNewCounterAddr = shapeAllocNamedNewAddr
    let quot = <@
        fun (obj: int64) (nameStr: int64) (value: int64) ->
            let liveValue = value
            let namedParentFanoutEntries =
                arr<NamedShapeParentFanoutEntry> namedShapeParentFanoutBase namedShapeParentFanoutCapacityL
            let namedParentFanoutSlot (parentShapeIdx: int64) =
                ((parentShapeIdx * 1099511628211L) ^^^ (parentShapeIdx >>> 23)) &&& (namedShapeParentFanoutCapacityL - 1L)
            let namedParentFanoutCount (parentShapeIdx: int64) =
                let mutable slot = namedParentFanoutSlot parentShapeIdx
                let mutable probes = 0L
                let mutable countOut = 0L
                let mutable keepGoing = true
                while keepGoing && probes < namedShapeParentFanoutProbeLimit do
                    let entry = namedParentFanoutEntries .@. slot
                    let count = (entry .*-> fun e -> e.TransitionCount) |> deref
                    if count = 0L then
                        keepGoing <- false
                    elif ((entry .*-> fun e -> e.ParentShapeIdx) |> deref) = parentShapeIdx then
                        countOut <- count
                        keepGoing <- false
                    else
                        slot <- (slot + 1L) &&& (namedShapeParentFanoutCapacityL - 1L)
                        probes <- probes + 1L
                countOut
            let namedParentFanoutRecord (parentShapeIdx: int64) =
                let mutable slot = namedParentFanoutSlot parentShapeIdx
                let mutable probes = 0L
                let mutable keepGoing = true
                while keepGoing && probes < namedShapeParentFanoutProbeLimit do
                    let entry = namedParentFanoutEntries .@. slot
                    let count = (entry .*-> fun e -> e.TransitionCount) |> deref
                    if count = 0L then
                        (entry .*-> fun e -> e.ParentShapeIdx) *<- parentShapeIdx
                        (entry .*-> fun e -> e.TransitionCount) *<- 1L
                        keepGoing <- false
                    elif ((entry .*-> fun e -> e.ParentShapeIdx) |> deref) = parentShapeIdx then
                        if count < 0x3FFFFFFFL then
                            (entry .*-> fun e -> e.TransitionCount) *<- (count + 1L)
                        keepGoing <- false
                    else
                        slot <- (slot + 1L) &&& (namedShapeParentFanoutCapacityL - 1L)
                        probes <- probes + 1L
                0L
            let mutable rawAbsPtr = obj + QMarkers.heapBase()
            let mutable headerTag = int64 (load32i rawAbsPtr) &&& 0xFFL
            while headerTag = 7L do
                let fwd = int64 (load32i(rawAbsPtr + 4L))
                rawAbsPtr <- fwd + QMarkers.heapBase()
                headerTag <- int64 (load32i rawAbsPtr) &&& 0xFFL
            let mutable liveObjOff = rawAbsPtr - QMarkers.heapBase()
            let currentGlobalOff = int64 (load32i(ctxAddr + globalThisOffset))
            let mutable currentGlobalLiveOff = currentGlobalOff
            if currentGlobalLiveOff <> 0L && (currentGlobalLiveOff &&& 7L) = 0L then
                let mutable globalAbs = currentGlobalLiveOff + QMarkers.heapBase()
                let mutable globalTag = int64 (load32i globalAbs) &&& 0xFFL
                while globalTag = 7L do
                    currentGlobalLiveOff <- int64 (load32i(globalAbs + 4L))
                    globalAbs <- currentGlobalLiveOff + QMarkers.heapBase()
                    globalTag <- int64 (load32i globalAbs) &&& 0xFFL
                if currentGlobalLiveOff <> currentGlobalOff then
                    store32i(ctxAddr + globalThisOffset) (int32 currentGlobalLiveOff) |> ignore
            let isGlobalThis =
                currentGlobalLiveOff <> 0L &&
                (currentGlobalLiveOff &&& 7L) = 0L &&
                liveObjOff = currentGlobalLiveOff
            let s = Str.open_ (int32 nameStr)
            let strLen = Str.length s
            let mutable hashI = 0L
            let mutable hash = ~~~0x340d631b7bdddcdaL
            while hashI < strLen do
                hash <- (hash ^^^ (Str.get s hashI)) * 0x100000001b3L
                hashI <- hashI + 1L
            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
            let mutable absPtr = rawAbsPtr
            let curShapeId = int64 (load32i(absPtr + 4L))
            let shapeCountRaw = load64i(ctxAddr + shapeCountOffset)
            let curTableIdxRaw = curShapeId >>> 8
            let shapeCount =
                if curTableIdxRaw >= shapeCountRaw then
                    let bumped = curTableIdxRaw + 1L
                    store64i(ctxAddr + shapeCountOffset) bumped |> ignore
                    store64i shapeAllocCatchupCounterAddr (load64i shapeAllocCatchupCounterAddr + bumped - shapeCountRaw) |> ignore
                    bumped
                else shapeCountRaw
            let curTableIdx = if curTableIdxRaw >= 0L then curTableIdxRaw else 0L
            let curDescAddr = shapeTableBase + curTableIdx * shapeDescSize
            let curHdr = Shape.header curDescAddr
            let curPropCount = int64 (Shape.propCountPtr curHdr |> deref)
            // This is the authoritative fallback after the cached-child fast
            // path declined. Do not trust a raw transition-cache hit here:
            // cache entries are hints and must not suppress property creation
            // after descriptor validation has rejected them.
            // Very wide objects are dictionary-like for this runtime. So are
            // objects that already have dynamic-map entries: keep existing shape
            // fields fast, but route brand-new named fields to the map once the
            // object has crossed into dictionary storage.
            let hasDynamicMapEntries =
                not isGlobalThis &&
                hash <> prototypeHash &&
                hash <> protoNameHash &&
                objDynMapLiveCount liveObjOff > 0L
            let useMapForNewNamedShape =
                hasDynamicMapEntries ||
                curPropCount >= namedShapeMapThreshold ||
                (not isGlobalThis &&
                 hash <> prototypeHash &&
                 hash <> protoNameHash &&
                 namedParentFanoutCount curTableIdx >= namedShapeParentFanoutThreshold)
            if useMapForNewNamedShape then
                objDynMapSet liveObjOff nameStr liveValue
            else
                let newShapeCounter = load64i(ctxAddr + shapeCountOffset)
                store64i(ctxAddr + shapeCountOffset) (newShapeCounter + 1L) |> ignore
                store64i shapeAllocNamedNewCounterAddr (load64i shapeAllocNamedNewCounterAddr + 1L) |> ignore
                let newShapeId = (newShapeCounter <<< 8) ||| 2L
                let newDescAddr = shapeTableBase + newShapeCounter * shapeDescSize
                objSetNamedObjectPropInitNewShape (raw curHdr) newDescAddr curPropCount |> ignore
                let newSlotIdx = objSetNamedObjectPropFillNewShape curDescAddr newDescAddr curPropCount hash nameStr
                liveObjOff <- objSetNamedObjectPropEnsureCapacity liveObjOff absPtr liveObjOff newSlotIdx (if isGlobalThis then 1L else 0L) 1L
                objSetNamedObjectPropCommit liveValue liveObjOff liveObjOff newShapeId newSlotIdx |> ignore
                objSetNamedObjectPropRecordTransition (raw curHdr) 0L curPropCount hash newShapeCounter |> ignore
                namedParentFanoutRecord curTableIdx |> ignore
                liveValue
    @>
    defineBuiltin "objSetNamedObjectPropNewShape" quot.Raw

let createObjSetNamedObjectPropStructNewShapeBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let shapeCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeCount"))
    let globalThisOffset = int64 (Marshal.OffsetOf<RuntimeContext>("GlobalThis"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeAllocCatchupCounterAddr = shapeAllocCatchupAddr
    let shapeAllocNamedNewCounterAddr = shapeAllocNamedNewAddr
    let quot = <@
        fun (obj: int64) (nameStr: int64) (value: int64) ->
            let liveValue = value
            if obj = 0L || (obj &&& 7L) <> 0L || nameStr = 0L || (nameStr &&& 7L) <> 0L then
                liveValue
            else
                let mutable rawAbsPtr = obj + QMarkers.heapBase()
                let mutable headerTag = int64 (load32i rawAbsPtr) &&& 0xFFL
                while headerTag = 7L do
                    let fwd = int64 (load32i(rawAbsPtr + 4L))
                    rawAbsPtr <- fwd + QMarkers.heapBase()
                    headerTag <- int64 (load32i rawAbsPtr) &&& 0xFFL
                if headerTag <> 2L then
                    liveValue
                else
                    let mutable liveObjOff = rawAbsPtr - QMarkers.heapBase()
                    let currentGlobalOff = int64 (load32i(ctxAddr + globalThisOffset))
                    let mutable currentGlobalLiveOff = currentGlobalOff
                    if currentGlobalLiveOff <> 0L && (currentGlobalLiveOff &&& 7L) = 0L then
                        let mutable globalAbs = currentGlobalLiveOff + QMarkers.heapBase()
                        let mutable globalTag = int64 (load32i globalAbs) &&& 0xFFL
                        while globalTag = 7L do
                            currentGlobalLiveOff <- int64 (load32i(globalAbs + 4L))
                            globalAbs <- currentGlobalLiveOff + QMarkers.heapBase()
                            globalTag <- int64 (load32i globalAbs) &&& 0xFFL
                        if currentGlobalLiveOff <> currentGlobalOff then
                            store32i(ctxAddr + globalThisOffset) (int32 currentGlobalLiveOff) |> ignore
                    let isGlobalThis =
                        currentGlobalLiveOff <> 0L &&
                        (currentGlobalLiveOff &&& 7L) = 0L &&
                        liveObjOff = currentGlobalLiveOff
                    let s = Str.open_ (int32 nameStr)
                    let strLen = Str.length s
                    let mutable hashI = 0L
                    let mutable hash = ~~~0x340d631b7bdddcdaL
                    while hashI < strLen do
                        hash <- (hash ^^^ (Str.get s hashI)) * 0x100000001b3L
                        hashI <- hashI + 1L
                    let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                    let curShapeId = int64 (load32i(rawAbsPtr + 4L))
                    let shapeCountRaw = load64i(ctxAddr + shapeCountOffset)
                    let curTableIdxRaw = curShapeId >>> 8
                    let shapeCount =
                        if curTableIdxRaw >= shapeCountRaw then
                            let bumped = curTableIdxRaw + 1L
                            store64i(ctxAddr + shapeCountOffset) bumped |> ignore
                            store64i shapeAllocCatchupCounterAddr (load64i shapeAllocCatchupCounterAddr + bumped - shapeCountRaw) |> ignore
                            bumped
                        else
                            shapeCountRaw
                    let curTableIdx = if curTableIdxRaw >= 0L then curTableIdxRaw else 0L
                    let curDescAddr = shapeTableBase + curTableIdx * shapeDescSize
                    let curHdr = Shape.header curDescAddr
                    let curPropCount = int64 (Shape.propCountPtr curHdr |> deref)
                    let newShapeCounter = load64i(ctxAddr + shapeCountOffset)
                    store64i(ctxAddr + shapeCountOffset) (newShapeCounter + 1L) |> ignore
                    store64i shapeAllocNamedNewCounterAddr (load64i shapeAllocNamedNewCounterAddr + 1L) |> ignore
                    let newShapeId = (newShapeCounter <<< 8) ||| 2L
                    let newDescAddr = shapeTableBase + newShapeCounter * shapeDescSize
                    objSetNamedObjectPropInitNewShape (raw curHdr) newDescAddr curPropCount |> ignore
                    let newSlotIdx = objSetNamedObjectPropFillNewShape curDescAddr newDescAddr curPropCount hash nameStr
                    liveObjOff <- objSetNamedObjectPropEnsureCapacity liveObjOff rawAbsPtr liveObjOff newSlotIdx (if isGlobalThis then 1L else 0L) 1L
                    objSetNamedObjectPropCommit liveValue liveObjOff liveObjOff newShapeId newSlotIdx |> ignore
                    objSetNamedObjectPropRecordTransition (raw curHdr) 0L curPropCount hash newShapeCounter |> ignore
                    liveValue
    @>
    defineBuiltin "objSetNamedObjectPropStructNewShape" quot.Raw

let createObjSetNamedObjectPropStructBuiltin (_ctxAddr: int64) : Builtin =
    let quot = <@
        fun (obj: int64) (nameStr: int64) (value: int64) ->
            let frontResult = objSetNamedObjectPropFront obj nameStr value
            if frontResult <> -1L then
                frontResult
            else
                let cachedWrite = objSetNamedObjectPropCachedChild obj nameStr value
                if cachedWrite >= 0L then
                    cachedWrite
                else
                    objSetNamedObjectPropStructNewShape obj nameStr value
    @>
    defineBuiltin "objSetNamedObjectPropStruct" quot.Raw

let createObjSetNamedObjectPropCommitBuiltin (ctxAddr: int64) : Builtin =
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let allocPtrOffset = 0L
    let youngFromBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("YoungFromBase"))
    let youngSizeOffset = int64 (Marshal.OffsetOf<RuntimeContext>("YoungSize"))
    let oldGenBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("OldGenBase"))
    let oldAllocPtrOffset = int64 (Marshal.OffsetOf<RuntimeContext>("OldAllocPtr"))
    let oldGenEndOffset = int64 (Marshal.OffsetOf<RuntimeContext>("OldGenEnd"))
    let cardTableBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("CardTableBase"))
    let dirtyCardMinOffset = int64 (Marshal.OffsetOf<RuntimeContext>("DirtyCardMin"))
    let dirtyCardMaxOffset = int64 (Marshal.OffsetOf<RuntimeContext>("DirtyCardMax"))
    let quot = <@
        fun (value: int64) (obj: int64) (liveObjOff: int64) (newShapeId: int64) (newSlotIdx: int64) ->
            let liveValue = value
            let heapBaseN = load64i(ctxAddr + heapBaseOffset)
            let allocPtrN = load64i(ctxAddr + allocPtrOffset)
            let youngFromBaseN = load64i(ctxAddr + youngFromBaseOffset)
            let oldGenBaseN = load64i(ctxAddr + oldGenBaseOffset)
            let oldAllocPtrN = load64i(ctxAddr + oldAllocPtrOffset)
            let isWritableObjectAbsN (candidate: int64) =
                (candidate >= youngFromBaseN && candidate < allocPtrN) ||
                (candidate >= oldGenBaseN && candidate < oldAllocPtrN)
            let maybeMarkWriteN (targetAbsPtr: int64) (storedVal: int64) =
                if storedVal <> 0L && (storedVal &&& 7L) = 0L then
                    let oldGenEndN = load64i(ctxAddr + oldGenEndOffset)
                    if targetAbsPtr >= oldGenBaseN && targetAbsPtr < oldGenEndN then
                        let childAbs = heapBaseN + storedVal
                        let youngSizeN = load64i(ctxAddr + youngSizeOffset)
                        if childAbs >= youngFromBaseN && childAbs < youngFromBaseN + youngSizeN then
                            let cardBaseN = load64i(ctxAddr + cardTableBaseOffset)
                            let cardIdxN = (targetAbsPtr - heapBaseN) >>> 9
                            store8i (cardBaseN + cardIdxN) 1 |> ignore
                            let oldMinN = load64i(ctxAddr + dirtyCardMinOffset)
                            if oldMinN < 0L || cardIdxN < oldMinN then
                                store64i(ctxAddr + dirtyCardMinOffset) cardIdxN |> ignore
                            let oldMaxN = load64i(ctxAddr + dirtyCardMaxOffset)
                            if oldMaxN < 0L || cardIdxN > oldMaxN then
                                store64i(ctxAddr + dirtyCardMaxOffset) cardIdxN |> ignore
            let mutable absPtrWriteN = liveObjOff + heapBaseN
            if not (isWritableObjectAbsN absPtrWriteN) then
                let mutable retryAbsN = obj + heapBaseN
                let mutable retryTagN = int64 (load32i retryAbsN) &&& 0xFFL
                while retryTagN = 7L do
                    let fwdN = int64 (load32i(retryAbsN + 4L))
                    retryAbsN <- fwdN + heapBaseN
                    retryTagN <- int64 (load32i retryAbsN) &&& 0xFFL
                absPtrWriteN <- retryAbsN
            if isWritableObjectAbsN absPtrWriteN then
                store32i(absPtrWriteN + 4L) (int32 newShapeId) |> ignore
                let slotAddr = int64 (load32i(absPtrWriteN + 8L)) + heapBaseN + 4L + newSlotIdx * 4L
                maybeMarkWriteN slotAddr liveValue
                store32i slotAddr (int32 liveValue) |> ignore
            liveValue
    @>
    defineBuiltin "objSetNamedObjectPropCommit" quot.Raw

let createObjSetNamedObjectPropFillNewShapeBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let shapeCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeCount"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let maxPB = int64 MaxPropsPerBlock
    let flagsFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("Flags"))
    let descNameSymbolOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameSymbol"))
    let nameTableBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NameTableBase"))
    let nameTableCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NameTableCount"))
    let currentNameSymbolOffset = int64 (Marshal.OffsetOf<RuntimeContext>("CurrentNameSymbol"))
    let tailSharedClaimedFlag = 8L
    let shapeAllocNamedOverflowCounterAddr = shapeAllocNamedOverflowAddr
    let quot = <@
        fun (curDescAddr: int64) (newDescAddr: int64) (curPropCount: int64) (hash: int64) (nameStr: int64) ->
            let hasProtoSlot =
                int64 (load32i(curDescAddr + 8L)) &&& 1L
            let curFlags = int64 (load32i(curDescAddr + flagsFieldOffset))
            // Do not share overflow descriptor tails between runtime-created
            // shapes. Extending a child shape appends into the selected tail;
            // when that tail is shared with a long-lived ancestor, later
            // global hoist pressure can corrupt old descriptor chains and
            // make core bindings such as Promise disappear.
            let canShareTail = false
            let mutable dstBlk = newDescAddr
            let mutable dstJ = 0L
            if canShareTail then
                store32i(curDescAddr + flagsFieldOffset) (int32 (curFlags ||| tailSharedClaimedFlag)) |> ignore
                store32i(newDescAddr + flagsFieldOffset) (int32 (curFlags &&& (~~~tailSharedClaimedFlag))) |> ignore
                let mutable copyOff = shapeHeaderSize
                while copyOff < shapeDescSize do
                    store64i(newDescAddr + copyOff) (load64i(curDescAddr + copyOff)) |> ignore
                    copyOff <- copyOff + 8L
                let mutable remaining = curPropCount
                while remaining >= maxPB do
                    let linkAddr = dstBlk + shapeHeaderSize + maxPB * propDescSize
                    let mutable nextBlk = load64i linkAddr
                    if nextBlk = 0L then
                        let ovIdx = load64i(ctxAddr + shapeCountOffset)
                        store64i(ctxAddr + shapeCountOffset) (ovIdx + 1L) |> ignore
                        store64i shapeAllocNamedOverflowCounterAddr (load64i shapeAllocNamedOverflowCounterAddr + 1L) |> ignore
                        nextBlk <- load64i(ctxAddr + shapeTableOffset) + ovIdx * shapeDescSize
                        store64i linkAddr nextBlk |> ignore
                        store32i nextBlk 0 |> ignore
                        store32i(nextBlk + 4L) 0 |> ignore
                        store32i(nextBlk + 8L) 0 |> ignore
                        store32i(nextBlk + 12L) 0 |> ignore
                    dstBlk <- nextBlk
                    remaining <- remaining - maxPB
                dstJ <- remaining
            else
                let mutable srcBlk = curDescAddr
                let mutable srcJ = 0L
                let mutable ci = 0L
                while ci < curPropCount do
                    if srcJ >= maxPB then
                        srcBlk <- load64i(srcBlk + shapeHeaderSize + maxPB * propDescSize)
                        srcJ <- 0L
                    if dstJ >= maxPB then
                        let ovIdx = load64i(ctxAddr + shapeCountOffset)
                        store64i(ctxAddr + shapeCountOffset) (ovIdx + 1L) |> ignore
                        store64i shapeAllocNamedOverflowCounterAddr (load64i shapeAllocNamedOverflowCounterAddr + 1L) |> ignore
                        let ovAddr = load64i(ctxAddr + shapeTableOffset) + ovIdx * shapeDescSize
                        store64i(dstBlk + shapeHeaderSize + maxPB * propDescSize) ovAddr |> ignore
                        store32i ovAddr 0 |> ignore
                        store32i(ovAddr + 4L) 0 |> ignore
                        store32i(ovAddr + 8L) 0 |> ignore
                        store32i(ovAddr + 12L) 0 |> ignore
                        dstBlk <- ovAddr
                        dstJ <- 0L
                    let srcDesc = srcBlk + shapeHeaderSize + srcJ * propDescSize
                    let dstDesc = dstBlk + shapeHeaderSize + dstJ * propDescSize
                    store64i dstDesc (load64i srcDesc) |> ignore
                    store32i(dstDesc + 8L) (load32i(srcDesc + 8L)) |> ignore
                    store32i(dstDesc + 12L) (load32i(srcDesc + 12L)) |> ignore
                    store32i(dstDesc + descNameSymbolOffset) (load32i(srcDesc + descNameSymbolOffset)) |> ignore
                    srcJ <- srcJ + 1L
                    dstJ <- dstJ + 1L
                    ci <- ci + 1L
                if dstJ >= maxPB then
                    let ovIdx2 = load64i(ctxAddr + shapeCountOffset)
                    store64i(ctxAddr + shapeCountOffset) (ovIdx2 + 1L) |> ignore
                    store64i shapeAllocNamedOverflowCounterAddr (load64i shapeAllocNamedOverflowCounterAddr + 1L) |> ignore
                    let ovAddr2 = load64i(ctxAddr + shapeTableOffset) + ovIdx2 * shapeDescSize
                    store64i(dstBlk + shapeHeaderSize + maxPB * propDescSize) ovAddr2 |> ignore
                    store32i ovAddr2 0 |> ignore
                    store32i(ovAddr2 + 4L) 0 |> ignore
                    store32i(ovAddr2 + 8L) 0 |> ignore
                    store32i(ovAddr2 + 12L) 0 |> ignore
                    dstBlk <- ovAddr2
                    dstJ <- 0L
            let newPropDesc = dstBlk + shapeHeaderSize + dstJ * propDescSize
            let newSlotIdx = curPropCount + hasProtoSlot
            store64i newPropDesc hash |> ignore
            store32i(newPropDesc + 8L) (int32 newSlotIdx) |> ignore
            store32i(newPropDesc + 12L) (int32 nameStr) |> ignore
            let activeNameSymbol = load64i(ctxAddr + currentNameSymbolOffset)
            let mutable newNameSymbol = 0
            if activeNameSymbol > 0L && activeNameSymbol < load64i(ctxAddr + nameTableCountOffset) then
                let nameTableBase = load64i(ctxAddr + nameTableBaseOffset)
                if nameTableBase <> 0L && int64 (load32i(nameTableBase + activeNameSymbol * 16L)) = nameStr then
                    newNameSymbol <- int32 activeNameSymbol
            store32i(newPropDesc + descNameSymbolOffset) newNameSymbol |> ignore
            newSlotIdx
    @>
    defineBuiltin "objSetNamedObjectPropFillNewShape" quot.Raw

let createObjSetNamedObjectPropRecordTransitionBuiltin (ctxAddr: int64) : Builtin =
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let maxPB = int64 MaxPropsPerBlock
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let quot = <@
        fun (curDescAddr: int64) (transCount: int64) (curPropCount: int64) (hash: int64) (newShapeCounter: int64) ->
            let _ = transCount + curPropCount
            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
            if shapeTableBase <> 0L && curDescAddr >= shapeTableBase then
                let parentShapeIdx = (curDescAddr - shapeTableBase) / shapeDescSize
                shape_transition_record parentShapeIdx hash newShapeCounter |> ignore
            0L
    @>
    defineBuiltin "objSetNamedObjectPropRecordTransition" quot.Raw

let createObjSetNamedObjectPropEnsureCapacityBuiltin (ctxAddr: int64) : Builtin =
    let globalThisOffset = int64 (Marshal.OffsetOf<RuntimeContext>("GlobalThis"))
    let allocPtrOffset = 0L
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let quot = <@
        fun (obj: int64) (absPtr: int64) (liveObjOff: int64) (newSlotIdx: int64) (isGlobalThis: int64) (relocate2: int64) ->
            // New layout: the OBJECT never moves. Ensure its out-of-line props array
            // (at absPtr+8) has room for slot newSlotIdx; if not, allocate a bigger
            // props array, copy slots, and repoint obj.Props. (Lazy: Props=0 -> alloc.)
            let hb = load64i(ctxAddr + heapBaseOffset)
            let propsOff = int64 (load32i(absPtr + 8L))
            let propsAbs = propsOff + hb
            let curCap = if propsOff = 0L || (propsOff &&& 7L) <> 0L then 0L else (int64 (load32i propsAbs) >>> 16) &&& 0xFFFFL
            if newSlotIdx >= curCap then
                let newCap = if curCap * 2L > newSlotIdx + 1L then curCap * 2L else newSlotIdx + 17L
                let newPropsBytes = (4L + newCap * 4L + 7L) &&& ~~~7L
                let newPropsAbs = load64i(ctxAddr + allocPtrOffset)
                store32i newPropsAbs (int32 (8L ||| (0x42L <<< 8) ||| (newCap <<< 16))) |> ignore
                let mutable i = 0L
                while i < curCap do
                    store32i(newPropsAbs + 4L + i * 4L) (load32i(propsAbs + 4L + i * 4L)) |> ignore
                    i <- i + 1L
                while i < newCap do
                    store32i(newPropsAbs + 4L + i * 4L) 0 |> ignore
                    i <- i + 1L
                store64i(ctxAddr + allocPtrOffset) (newPropsAbs + newPropsBytes) |> ignore
                let objHdr = JsObject.header absPtr
                writeBarrier objHdr (newPropsAbs - hb)
                JsObject.propsRefPtr objHdr *<- int32 (newPropsAbs - hb)
            liveObjOff
    @>
    defineBuiltin "objSetNamedObjectPropEnsureCapacity" quot.Raw

let createObjSetNamedObjectPropInitNewShapeBuiltin (ctxAddr: int64) : Builtin =
    let quot = <@
        fun (curDescAddr: int64) (newDescAddr: int64) (curPropCount: int64) ->
            let hasProtoSlot = objSetNamedObjectPropInitNewShapeHeader curDescAddr newDescAddr curPropCount
            objSetNamedObjectPropInvalidateShapeCell curDescAddr newDescAddr |> ignore
            hasProtoSlot
    @>
    defineBuiltin "objSetNamedObjectPropInitNewShape" quot.Raw

let createObjSetNamedObjectPropInitNewShapeHeaderBuiltin (_ctxAddr: int64) : Builtin =
    let quot = <@
        fun (curDescAddr: int64) (newDescAddr: int64) (curPropCount: int64) ->
            objSetNamedObjectPropInitPropCount newDescAddr curPropCount |> ignore
            let hasProtoSlot = objSetNamedObjectPropInitObjectSize curDescAddr newDescAddr curPropCount
            objSetNamedObjectPropInitFlags curDescAddr newDescAddr |> ignore
            hasProtoSlot
    @>
    defineBuiltin "objSetNamedObjectPropInitNewShapeHeader" quot.Raw

let createObjSetNamedObjectPropInitPropCountBuiltin (_ctxAddr: int64) : Builtin =
    let quot = <@
        fun (newDescAddr: int64) (curPropCount: int64) ->
            let newPropCount = curPropCount + 1L
            store32i newDescAddr (int32 newPropCount) |> ignore
            0L
    @>
    defineBuiltin "objSetNamedObjectPropInitPropCount" quot.Raw

let createObjSetNamedObjectPropInitObjectSizeBuiltin (_ctxAddr: int64) : Builtin =
    let quot = <@
        fun (curDescAddr: int64) (newDescAddr: int64) (curPropCount: int64) ->
            let newPropCount = curPropCount + 1L
            let hasProtoSlot = int64 (load32i(curDescAddr + 8L)) &&& 1L
            let rawSize = 8L + (newPropCount + hasProtoSlot) * 4L
            let objSize = (rawSize + 7L) &&& ~~~7L
            store32i(newDescAddr + 4L) (int32 objSize) |> ignore
            hasProtoSlot
    @>
    defineBuiltin "objSetNamedObjectPropInitObjectSize" quot.Raw

let createObjSetNamedObjectPropInitFlagsBuiltin (_ctxAddr: int64) : Builtin =
    let tailSharedClaimedFlag = 8L
    let quot = <@
        fun (curDescAddr: int64) (newDescAddr: int64) ->
            let oldFlags = int64 (load32i(curDescAddr + 8L))
            store32i(newDescAddr + 8L) (int32 (oldFlags &&& (~~~tailSharedClaimedFlag))) |> ignore
            0L
    @>
    defineBuiltin "objSetNamedObjectPropInitFlags" quot.Raw

let createObjSetNamedObjectPropInvalidateShapeCellBuiltin (ctxAddr: int64) : Builtin =
    let validityCellBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ValidityCellBase"))
    let quot = <@
        fun (curDescAddr: int64) (newDescAddr: int64) ->
            let oldCellIdx = int64 (load32i(curDescAddr + 12L))
            if oldCellIdx > 0L then
                let vcBase = load64i(ctxAddr + validityCellBaseOffset)
                store32i(vcBase + oldCellIdx) 0 |> ignore
            store32i(newDescAddr + 12L) 0 |> ignore
            0L
    @>
    defineBuiltin "objSetNamedObjectPropInvalidateShapeCell" quot.Raw

// ============================================================================
// Dictionary-structured store (backs the per-object dynamic map)
// ----------------------------------------------------------------------------
// objDictInsert operates on JsDynMapHeader (heap tag 9), whose Buckets field
// points at a GC-managed Arr buffer of 2*capacity tagged key/value slots
// (key 0 = empty). Open addressing, linear probe — O(1) amortized. The old
// whole-object "dictionary mode" (shapeId marker bit) has been removed in favor
// of the tiered shape + dynamic map.
// ============================================================================

let createObjDictInsertBuiltin (ctxAddr: int64) : Builtin =
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let currentNameSymbolOffset = int64 (Marshal.OffsetOf<RuntimeContext>("CurrentNameSymbol"))
    let nameTableBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NameTableBase"))
    let nameTableCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NameTableCount"))
    let nameEntrySize = int64 NameSymbols.EntrySize
    let nameEntryStringBitsOffset = int64 NameSymbols.StringBitsOffset
    let nameEntryHashOffset = int64 NameSymbols.HashOffset
    let allocPtrOffset = 0L
    let dynMapTag = Js.QuoteLang.TypedPtr.Offsets.DynMapTag
    // Bucket buffers are arrays; their offsets derive from the array struct layout.
    let smallBucketDataOff = int64 (Marshal.SizeOf<Js.QuoteLang.TypedPtr.JsArrayHeader>())
    let smallBucketCompanionOff = int64 (Marshal.OffsetOf<Js.QuoteLang.TypedPtr.JsArrayHeader>("Companion"))
    let largeBucketDataOff = int64 (Marshal.SizeOf<Js.QuoteLang.TypedPtr.JsLargeArrayHeader>())
    let largeBucketLengthOff = int64 (Marshal.OffsetOf<Js.QuoteLang.TypedPtr.JsLargeArrayHeader>("Length"))
    let largeBucketCapacityOff = int64 (Marshal.OffsetOf<Js.QuoteLang.TypedPtr.JsLargeArrayHeader>("Capacity"))
    let largeBucketMapRefOff = int64 (Marshal.OffsetOf<Js.QuoteLang.TypedPtr.JsLargeArrayHeader>("MapRef"))
    let perfEnabledAddr = builtinPerfEnabledAddr
    let dynMapSetUpdateCounterAddr = dynMapSetUpdateAddr
    let dynMapSetInsertCounterAddr = dynMapSetInsertAddr
    let dynMapSetGrowCounterAddr = dynMapSetGrowAddr
    let dynMapSetProbesCounterAddr = dynMapSetProbesAddr
    let quot = <@
        fun (obj: int64) (nameStr: int64) (value: int64) ->
            let perfEnabled = load64i perfEnabledAddr <> 0L
            let hb = load64i(ctxAddr + heapBaseOffset)
            let mutable dictRef = obj
            let mutable dictHdr = heapPtr<JsDynMapHeader> dictRef
            let mutable td = int64 (((dictHdr .*-> fun h -> h.Packed) |> deref) &&& 0xFFu)
            while td = 7L do
                let fwdHdr = heapPtr<JsForwardingHeader> dictRef
                dictRef <- int64 (JsForwarding.forwarded fwdHdr)
                dictHdr <- heapPtr<JsDynMapHeader> dictRef
                td <- int64 (((dictHdr .*-> fun h -> h.Packed) |> deref) &&& 0xFFu)
            if td <> dynMapTag then
                value
            else
                let mutable cap = (int64 ((dictHdr .*-> fun h -> h.CapacitySmi) |> deref)) >>> 3
                let count = (int64 ((dictHdr .*-> fun h -> h.CountSmi) |> deref)) >>> 3
                let mutable liveCount = (int64 ((dictHdr .*-> fun h -> h.Reserved0) |> deref)) >>> 3
                let mutable flagsRef = int64 ((dictHdr .*-> fun h -> h.Reserved1) |> deref)
                let mutable bucketsAbs = Arr.open_ ((dictHdr .*-> fun h -> h.Buckets) |> deref)
                let s = Str.open_ (int32 nameStr)
                let n = Str.length s
                let activeNameSymbol = load64i(ctxAddr + currentNameSymbolOffset)
                let nameTableBase = load64i(ctxAddr + nameTableBaseOffset)
                let nameTableCount = load64i(ctxAddr + nameTableCountOffset)
                let activeNameSymbolMatches =
                    activeNameSymbol > 0L &&
                    activeNameSymbol < nameTableCount &&
                    nameTableBase <> 0L &&
                    int64 (load32i(nameTableBase + activeNameSymbol * nameEntrySize + nameEntryStringBitsOffset)) = nameStr
                let mutable h =
                    if activeNameSymbolMatches then
                        load64i(nameTableBase + activeNameSymbol * nameEntrySize + nameEntryHashOffset)
                    else
                        ~~~0x340d631b7bdddcdaL
                if not activeNameSymbolMatches then
                    let mutable hi = 0L
                    while hi < n do
                        h <- (h ^^^ (Str.get s hi)) * 0x100000001b3L
                        hi <- hi + 1L
                // First probe: if the key already exists, update it in place.
                let mutable mask = cap - 1L
                let mutable idx = h &&& mask
                let mutable phase = 0L     // 0 = probing, 1 = updated existing, 2 = found empty
                let mutable probeCount = 0L
                while phase = 0L do
                    probeCount <- probeCount + 1L
                    let k = int64 (Arr.get bucketsAbs (idx * 2L))
                    if k = 0L then
                        phase <- 2L
                    else
                        let mutable eq = 0L
                        if k = nameStr then
                            eq <- 1L
                        else
                            let sk = Str.open_ (int32 k)
                            if Str.length sk = n then
                                eq <- 1L
                                let mutable j = 0L
                                while j < n && eq = 1L do
                                    if Str.get sk j <> Str.get s j then eq <- 0L
                                    j <- j + 1L
                        if eq = 1L then
                            let valueSlot = idx * 2L + 1L
                            let oldValue = int64 (Arr.get bucketsAbs valueSlot)
                            writeBarrier (ptr<JsArrayHeader> bucketsAbs) value
                            Arr.set bucketsAbs valueSlot (int32 value)
                            if oldValue = 7L && value <> 7L then
                                liveCount <- liveCount + 1L
                                (dictHdr .*-> fun h -> h.Reserved0) *<- int32 ((liveCount <<< 3) ||| 1L)
                            elif oldValue <> 7L && value = 7L then
                                liveCount <- if liveCount > 0L then liveCount - 1L else 0L
                                (dictHdr .*-> fun h -> h.Reserved0) *<- int32 ((liveCount <<< 3) ||| 1L)
                            phase <- 1L
                        else
                            idx <- (idx + 1L) &&& mask
                if phase = 1L then
                    if perfEnabled then
                        store64i dynMapSetUpdateCounterAddr (load64i dynMapSetUpdateCounterAddr + 1L) |> ignore
                        store64i dynMapSetProbesCounterAddr (load64i dynMapSetProbesCounterAddr + probeCount) |> ignore
                    value
                else
                    let mutable vCur = value
                    let mutable nameCur = nameStr
                    // Grow when the load factor would exceed 0.5. Raw-bump the new
                    // bucket buffer (no GC, so dictAbs/value/nameStr stay valid).
                    if (count + 1L) * 2L > cap then
                        if perfEnabled then
                            store64i dynMapSetGrowCounterAddr (load64i dynMapSetGrowCounterAddr + 1L) |> ignore
                        let newCap = cap * 2L
                        let nnb = newCap * 2L
                        let newBucketsAbs = load64i(ctxAddr + allocPtrOffset)
                        let ndataOff =
                            if nnb <= 65534L then
                                store32i newBucketsAbs (int32 (4L ||| (0x42L <<< 8) ||| (nnb <<< 16))) |> ignore
                                store32i (newBucketsAbs + smallBucketCompanionOff) (int32 ((nnb <<< 3) ||| 1L)) |> ignore
                                smallBucketDataOff
                            else
                                store32i newBucketsAbs (int32 (4L ||| (0x42L <<< 8) ||| (0xFFFFL <<< 16))) |> ignore
                                store32i (newBucketsAbs + largeBucketLengthOff) (int32 nnb) |> ignore
                                store32i (newBucketsAbs + largeBucketCapacityOff) (int32 nnb) |> ignore
                                store32i (newBucketsAbs + largeBucketMapRefOff) 0 |> ignore
                                largeBucketDataOff
                        let mutable zi = 0L
                        while zi < nnb do
                            store32i (newBucketsAbs + ndataOff + zi * 4L) 0 |> ignore
                            zi <- zi + 1L
                        let nend = newBucketsAbs + ndataOff + nnb * 4L
                        store64i(ctxAddr + allocPtrOffset) ((nend + 7L) &&& -8L) |> ignore
                        let newMask = newCap - 1L
                        let oldFlagsAbs =
                            if flagsRef <> 0L && (flagsRef &&& 7L) = 0L then
                                Arr.open_ (int32 flagsRef)
                            else
                                0L
                        let newFlagsRef =
                            if oldFlagsAbs <> 0L then
                                let flagsAbs = load64i(ctxAddr + allocPtrOffset)
                                let flagsDataOff =
                                    if newCap <= 65534L then
                                        store32i flagsAbs (int32 (4L ||| (0x42L <<< 8) ||| (newCap <<< 16))) |> ignore
                                        store32i (flagsAbs + smallBucketCompanionOff) (int32 ((newCap <<< 3) ||| 1L)) |> ignore
                                        smallBucketDataOff
                                    else
                                        store32i flagsAbs (int32 (4L ||| (0x42L <<< 8) ||| (0xFFFFL <<< 16))) |> ignore
                                        store32i (flagsAbs + largeBucketLengthOff) (int32 newCap) |> ignore
                                        store32i (flagsAbs + largeBucketCapacityOff) (int32 newCap) |> ignore
                                        store32i (flagsAbs + largeBucketMapRefOff) 0 |> ignore
                                        largeBucketDataOff
                                let mutable fi = 0L
                                while fi < newCap do
                                    store32i (flagsAbs + flagsDataOff + fi * 4L) 0 |> ignore
                                    fi <- fi + 1L
                                let flagsEnd = flagsAbs + flagsDataOff + newCap * 4L
                                store64i(ctxAddr + allocPtrOffset) ((flagsEnd + 7L) &&& -8L) |> ignore
                                flagsAbs - hb
                            else
                                0L
                        let newFlagsAbs =
                            if newFlagsRef <> 0L then Arr.open_ (int32 newFlagsRef) else 0L
                        let mutable bi = 0L
                        while bi < cap do
                            let k = int64 (Arr.get bucketsAbs (bi * 2L))
                            if k <> 0L then
                                let v = int64 (Arr.get bucketsAbs (bi * 2L + 1L))
                                let flagValue =
                                    if oldFlagsAbs <> 0L then Arr.get oldFlagsAbs bi else 0
                                let ks = Str.open_ (int32 k)
                                let kn = Str.length ks
                                let mutable kh = ~~~0x340d631b7bdddcdaL
                                let mutable khi = 0L
                                while khi < kn do
                                    kh <- (kh ^^^ (Str.get ks khi)) * 0x100000001b3L
                                    khi <- khi + 1L
                                let mutable kidx = kh &&& newMask
                                let mutable placingR = 1L
                                while placingR = 1L do
                                    if int64 (Arr.get newBucketsAbs (kidx * 2L)) = 0L then
                                        Arr.set newBucketsAbs (kidx * 2L) (int32 k)
                                        Arr.set newBucketsAbs (kidx * 2L + 1L) (int32 v)
                                        if newFlagsAbs <> 0L then
                                            Arr.set newFlagsAbs kidx flagValue
                                        placingR <- 0L
                                    else
                                        kidx <- (kidx + 1L) &&& newMask
                            bi <- bi + 1L
                        writeBarrier dictHdr (newBucketsAbs - hb)
                        (dictHdr .*-> fun h -> h.Buckets) *<- int32 (newBucketsAbs - hb)
                        if newFlagsRef <> 0L then
                            writeBarrier dictHdr newFlagsRef
                            (dictHdr .*-> fun h -> h.Reserved1) *<- int32 newFlagsRef
                            flagsRef <- newFlagsRef
                        (dictHdr .*-> fun h -> h.CapacitySmi) *<- int32 ((newCap <<< 3) ||| 1L)
                        bucketsAbs <- newBucketsAbs
                        cap <- newCap
                        mask <- newMask
                    // Probe for an empty slot (using possibly relocated buckets) and insert.
                    let mutable idx2 = h &&& mask
                    let mutable placing = 1L
                    while placing = 1L do
                        probeCount <- probeCount + 1L
                        if int64 (Arr.get bucketsAbs (idx2 * 2L)) = 0L then
                            writeBarrier (ptr<JsArrayHeader> bucketsAbs) nameCur
                            writeBarrier (ptr<JsArrayHeader> bucketsAbs) vCur
                            Arr.set bucketsAbs (idx2 * 2L) (int32 nameCur)
                            Arr.set bucketsAbs (idx2 * 2L + 1L) (int32 vCur)
                            placing <- 0L
                        else
                            idx2 <- (idx2 + 1L) &&& mask
                    (dictHdr .*-> fun h -> h.CountSmi) *<- int32 (((count + 1L) <<< 3) ||| 1L)
                    if vCur <> 7L then
                        liveCount <- liveCount + 1L
                        (dictHdr .*-> fun h -> h.Reserved0) *<- int32 ((liveCount <<< 3) ||| 1L)
                    if perfEnabled then
                        store64i dynMapSetInsertCounterAddr (load64i dynMapSetInsertCounterAddr + 1L) |> ignore
                        store64i dynMapSetProbesCounterAddr (load64i dynMapSetProbesCounterAddr + probeCount) |> ignore
                    vCur
    @>
    defineBuiltin "objDictInsert" quot.Raw

// --- Tiered per-object dynamic map ------------------------------------------
// The map ref lives in the fixed object DynMap field, or in large-array MapRef.
// The ref value IS the marker: a valid JsDynMap heap ref means a map exists;
// undefined/smi/0 means none (no shapeId bit is used; shapeId is a real shape index).
// The side map is a JsDynMapHeader plus bucket array (see objDictInsert): runtime dynamic
// (non-interned) keys are stored here instead of allocating per-key shapes.

let createObjDynMapGetBuiltin (ctxAddr: int64) : Builtin =
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let propertyLookupFoundOffset = int64 (Marshal.OffsetOf<RuntimeContext>("PropertyLookupFound"))
    let currentNameSymbolOffset = int64 (Marshal.OffsetOf<RuntimeContext>("CurrentNameSymbol"))
    let nameTableBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NameTableBase"))
    let nameTableCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NameTableCount"))
    let nameEntrySize = int64 NameSymbols.EntrySize
    let nameEntryStringBitsOffset = int64 NameSymbols.StringBitsOffset
    let nameEntryHashOffset = int64 NameSymbols.HashOffset
    let dynMapTag = Js.QuoteLang.TypedPtr.Offsets.DynMapTag
    let perfEnabledAddr = builtinPerfEnabledAddr
    let dynMapGetCounterAddr = dynMapGetAddr
    let dynMapGetWithMapCounterAddr = dynMapGetWithMapAddr
    let dynMapGetNoMapCounterAddr = dynMapGetNoMapAddr
    let dynMapGetHitCounterAddr = dynMapGetHitAddr
    let dynMapGetProbesCounterAddr = dynMapGetProbesAddr
    let dynMapGetLastPairIndexCounterAddr = dynMapGetLastPairIndexAddr
    let dynMapGetLastKeyStrCounterAddr = dynMapGetLastKeyStrAddr
    let quot = <@
        fun (obj: int64) (nameStr: int64) ->
            let perfEnabled = load64i perfEnabledAddr <> 0L
            store64i dynMapGetLastPairIndexCounterAddr -1L |> ignore
            store64i dynMapGetLastKeyStrCounterAddr 0L |> ignore
            if perfEnabled then
                store64i dynMapGetCounterAddr (load64i dynMapGetCounterAddr + 1L) |> ignore
            let hb = load64i(ctxAddr + heapBaseOffset)
            let mutable abs = obj + hb
            let mutable t = int64 (load32i abs) &&& 0xFFL
            while t = 7L do
                abs <- (int64 (load32i(abs + 4L))) + hb
                t <- int64 (load32i abs) &&& 0xFFL
            let gc = (int64 (load32i abs) >>> 16) &&& 0xFFFFL
            let mutable mapRef = 0L
            let mutable hasDynSlot = 0L
            if t = 2L then
                let objHdr = ptr<JsObjectHeader> abs
                let slot = JsObject.dynMapSlot objHdr
                mapRef <- int64 ((slot .*-> fun s -> s.Value) |> deref)
                hasDynSlot <- 1L
            elif t = 4L && gc = 0xFFFFL then
                let arrHdr = ptr<JsLargeArrayHeader> abs
                mapRef <- int64 ((arrHdr .*-> fun h -> h.MapRef) |> deref)
                hasDynSlot <- 1L
            if (obj &&& 7L) <> 0L || obj = 0L || hasDynSlot = 0L then
                store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
                if perfEnabled then
                    store64i dynMapGetNoMapCounterAddr (load64i dynMapGetNoMapCounterAddr + 1L) |> ignore
                3L
            else
                if (mapRef &&& 7L) <> 0L || mapRef = 0L then
                    store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
                    if perfEnabled then
                        store64i dynMapGetNoMapCounterAddr (load64i dynMapGetNoMapCounterAddr + 1L) |> ignore
                    3L
                else
                    let mapHdr = heapPtr<JsDynMapHeader> mapRef
                    let mapTag = int64 (((mapHdr .*-> fun h -> h.Packed) |> deref) &&& 0xFFu)
                    if mapTag <> dynMapTag then
                        store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
                        if perfEnabled then
                            store64i dynMapGetNoMapCounterAddr (load64i dynMapGetNoMapCounterAddr + 1L) |> ignore
                        3L
                    else
                        if perfEnabled then
                            store64i dynMapGetWithMapCounterAddr (load64i dynMapGetWithMapCounterAddr + 1L) |> ignore
                        let cap = (int64 ((mapHdr .*-> fun h -> h.CapacitySmi) |> deref)) >>> 3
                        let bucketsAbs = Arr.open_ ((mapHdr .*-> fun h -> h.Buckets) |> deref)
                        let s = Str.open_ (int32 nameStr)
                        let n = Str.length s
                        let activeNameSymbol = load64i(ctxAddr + currentNameSymbolOffset)
                        let nameTableBase = load64i(ctxAddr + nameTableBaseOffset)
                        let nameTableCount = load64i(ctxAddr + nameTableCountOffset)
                        let activeNameSymbolMatches =
                            activeNameSymbol > 0L &&
                            activeNameSymbol < nameTableCount &&
                            nameTableBase <> 0L &&
                            int64 (load32i(nameTableBase + activeNameSymbol * nameEntrySize + nameEntryStringBitsOffset)) = nameStr
                        let mutable h =
                            if activeNameSymbolMatches then
                                load64i(nameTableBase + activeNameSymbol * nameEntrySize + nameEntryHashOffset)
                            else
                                ~~~0x340d631b7bdddcdaL
                        if not activeNameSymbolMatches then
                            let mutable hi = 0L
                            while hi < n do
                                h <- (h ^^^ (Str.get s hi)) * 0x100000001b3L
                                hi <- hi + 1L
                        let mask = cap - 1L
                        let mutable idx = h &&& mask
                        let mutable result = 3L
                        let mutable searching = 1L
                        let mutable probeCount = 0L
                        let mutable found = 0L
                        store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
                        while searching = 1L do
                            probeCount <- probeCount + 1L
                            let k = int64 (Arr.get bucketsAbs (idx * 2L))
                            if k = 0L then
                                searching <- 0L
                            else
                                let mutable eq = 0L
                                if k = nameStr then
                                    eq <- 1L
                                else
                                    let sk = Str.open_ (int32 k)
                                    if Str.length sk = n then
                                        eq <- 1L
                                        let mutable j = 0L
                                        while j < n && eq = 1L do
                                            if Str.get sk j <> Str.get s j then eq <- 0L
                                            j <- j + 1L
                                if eq = 1L then
                                    let vv = int64 (Arr.get bucketsAbs (idx * 2L + 1L))
                                    if vv = 7L then
                                        searching <- 0L   // deleted sentinel: absent
                                    else
                                        result <- vv
                                        found <- 1L
                                        store64i dynMapGetLastPairIndexCounterAddr (idx * 2L) |> ignore
                                        store64i dynMapGetLastKeyStrCounterAddr k |> ignore
                                        store64i(ctxAddr + propertyLookupFoundOffset) 1L |> ignore
                                        searching <- 0L
                                else
                                    idx <- (idx + 1L) &&& mask
                        if perfEnabled then
                            if found <> 0L then
                                store64i dynMapGetHitCounterAddr (load64i dynMapGetHitCounterAddr + 1L) |> ignore
                            store64i dynMapGetProbesCounterAddr (load64i dynMapGetProbesCounterAddr + probeCount) |> ignore
                        result
    @>
    defineBuiltin "objDynMapGet" quot.Raw

/// Computed string reads (`obj[key]` where key is a runtime string) cannot use
/// normal named shape IC entries because one call site can see many different
/// keys. Cache only own dynamic-map hits, where the runtime key is validated
/// against the cached bucket key before returning.
let createComputedStringDynMapGetICBuiltin (ctxAddr: int64) : Builtin =
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let flagsOffset = int64 (Marshal.OffsetOf<ShapeHeader>("Flags"))
    let propertyLookupFoundOffset = int64 (Marshal.OffsetOf<RuntimeContext>("PropertyLookupFound"))
    let currentNameSymbolOffset = int64 (Marshal.OffsetOf<RuntimeContext>("CurrentNameSymbol"))
    let icDataBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ICDataBase"))
    let icSlotCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ICSlotCount"))
    let icDataSlotSize = int64 ICDataSlotSize
    let icEntryCountOffset = 0L
    let icStateOffset = 4L
    let icEntry0Offset = 8L
    let icEntrySize = 16L
    let icEntryShapeIdOffset = 0L
    let icEntryPairIndexOffset = 8L
    let icEntryProtoOffset = 12L
    let icNameStrOffset = int64 ICDataNameStrOffset
    let icNameMagicOffset = int64 ICDataNameMagicOffset
    let icPropHashOffset = int64 ICDataPropHashOffset
    let ownDynMapICGuardId = ICGuardSentinel.OwnDynMapEntry
    let dynMapTag = Js.QuoteLang.TypedPtr.Offsets.DynMapTag
    let dynMapGetLastPairIndexCounterAddr = dynMapGetLastPairIndexAddr
    let protoHash = hashPropertyName "__proto__"

    let quot = <@
        fun (obj: int64) (keyStr: int64) (icDataAddr: int64) ->
            let normalizeHeapBits (bits: int64) =
                if bits = 0L || (bits &&& 7L) <> 0L then bits
                else
                    let hb = load64i(ctxAddr + heapBaseOffset)
                    let mutable live = bits
                    let mutable abs = live + hb
                    let mutable tag = int64 (load32i abs) &&& 0xFFL
                    while tag = 7L do
                        live <- int64 (load32i(abs + 4L))
                        abs <- live + hb
                        tag <- int64 (load32i abs) &&& 0xFFL
                    live

            let stringHash (bits: int64) =
                let s = Str.open_ (int32 bits)
                let len = Str.length s
                let mutable i = 0L
                let mutable h = ~~~0x340d631b7bdddcdaL
                while i < len do
                    h <- (h ^^^ (Str.get s i)) * 0x100000001b3L
                    i <- i + 1L
                h

            let stringEquals (aBits: int64) (bBits: int64) =
                let aLive = normalizeHeapBits aBits
                let bLive = normalizeHeapBits bBits
                if aLive = bLive then
                    true
                elif aLive = 0L || bLive = 0L || (aLive &&& 7L) <> 0L || (bLive &&& 7L) <> 0L then
                    false
                else
                    let hb = load64i(ctxAddr + heapBaseOffset)
                    let aAbs = aLive + hb
                    let bAbs = bLive + hb
                    let aTag = int64 (load32i aAbs) &&& 0xFFL
                    let bTag = int64 (load32i bAbs) &&& 0xFFL
                    if aTag <> 1L || bTag <> 1L then
                        false
                    else
                        let a = Str.open_ (int32 aLive)
                        let b = Str.open_ (int32 bLive)
                        let len = Str.length a
                        if len <> Str.length b then
                            false
                        else
                            let mutable i = 0L
                            let mutable ok = true
                            while i < len && ok do
                                if Str.get a i <> Str.get b i then ok <- false
                                i <- i + 1L
                            ok

            let isLengthString (bits: int64) =
                let s = Str.open_ (int32 bits)
                let len = Str.length s
                len = 6L
                && Str.get s 0L = 108L
                && Str.get s 1L = 101L
                && Str.get s 2L = 110L
                && Str.get s 3L = 103L
                && Str.get s 4L = 116L
                && Str.get s 5L = 104L

            let liveKey = normalizeHeapBits keyStr
            if liveKey = 0L || (liveKey &&& 7L) <> 0L then
                obj_get_by_name obj keyStr
            else
                let hb = load64i(ctxAddr + heapBaseOffset)
                let keyAbs = liveKey + hb
                if (int64 (load32i keyAbs) &&& 0xFFL) <> 1L then
                    obj_get_by_name obj liveKey
                else
                    let propHash = stringHash liveKey
                    let icDataBase = load64i(ctxAddr + icDataBaseOffset)
                    let icSlotCount = load64i(ctxAddr + icSlotCountOffset)
                    let icDataEnd = icDataBase + icSlotCount * icDataSlotSize
                    let icAddrOk =
                        if icDataAddr >= icDataBase && (icDataAddr + icDataSlotSize) <= icDataEnd then 1L else 0L
                    if icAddrOk <> 0L then
                        store32i(icDataAddr + icNameStrOffset) (int32 liveKey) |> ignore
                        store32i(icDataAddr + icNameMagicOffset) 0x344E4943 |> ignore
                        store64i(icDataAddr + icPropHashOffset) propHash |> ignore

                    store64i(ctxAddr + currentNameSymbolOffset) (name_symbol_try_find_by_string liveKey) |> ignore

                    let liveObj = normalizeHeapBits obj
                    if liveObj = 0L || (liveObj &&& 7L) <> 0L then
                        obj_get_by_name obj liveKey
                    else
                        let objAbs = liveObj + hb
                        let objTag = int64 (load32i objAbs) &&& 0xFFL
                        let keyIsLength = isLengthString liveKey
                        if keyIsLength && objTag = 4L then
                            store64i(ctxAddr + propertyLookupFoundOffset) 1L |> ignore
                            arr_len_smi liveObj
                        elif keyIsLength && objTag = 1L then
                            let str = Str.open_ (int32 liveObj)
                            store64i(ctxAddr + propertyLookupFoundOffset) 1L |> ignore
                            int64 (mkSmi (int32 (Str.length str)))
                        elif objTag <> 2L || propHash = protoHash then
                            obj_get_by_name liveObj liveKey
                        else
                            let shapeId = int64 (load32i(objAbs + 4L))
                            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                            let descHdr = shapeTableBase + (shapeId >>> 8) * shapeDescSize
                            let shapeFlags = int64 (load32i(descHdr + flagsOffset))
                            if (shapeFlags &&& 2L) <> 0L then
                                obj_get_by_name liveObj liveKey
                            else
                                let objHdr = ptr<JsObjectHeader> objAbs
                                let tryCachedDynMap () =
                                    let mutable found = 0L
                                    let mutable result = 3L
                                    if icAddrOk <> 0L then
                                        let mutable entryCount = int64 (load32i(icDataAddr + icEntryCountOffset))
                                        if entryCount < 0L || entryCount > 4L then entryCount <- 0L
                                        let mapRef = int64 ((JsObject.dynMapSlot objHdr .*-> fun s -> s.Value) |> deref)
                                        if mapRef <> 0L && (mapRef &&& 7L) = 0L then
                                            let mapHdr = heapPtr<JsDynMapHeader> mapRef
                                            let mapTag = int64 (((mapHdr .*-> fun h -> h.Packed) |> deref) &&& 0xFFu)
                                            if mapTag = dynMapTag then
                                                let cap = (int64 ((mapHdr .*-> fun h -> h.CapacitySmi) |> deref)) >>> 3
                                                let buckets = Arr.open_ ((mapHdr .*-> fun h -> h.Buckets) |> deref)
                                                let mutable i = 0L
                                                while i < entryCount && found = 0L do
                                                    let entry = icDataAddr + icEntry0Offset + i * icEntrySize
                                                    let entryProto = int64 (load32i(entry + icEntryProtoOffset))
                                                    let entryShape = load64i(entry + icEntryShapeIdOffset) &&& 0xFFFFFFFFL
                                                    if entryProto = ownDynMapICGuardId && entryShape = (shapeId &&& 0xFFFFFFFFL) then
                                                        let pairIndex = int64 (load32i(entry + icEntryPairIndexOffset))
                                                        if pairIndex >= 0L && pairIndex + 1L < cap * 2L then
                                                            let bucketKey = int64 (Arr.get buckets pairIndex)
                                                            if bucketKey <> 0L && stringEquals liveKey bucketKey then
                                                                let bucketValue = int64 (Arr.get buckets (pairIndex + 1L))
                                                                if bucketValue <> 7L then
                                                                    store64i(ctxAddr + propertyLookupFoundOffset) 1L |> ignore
                                                                    result <- normalizeHeapBits bucketValue
                                                                    found <- 1L
                                                    i <- i + 1L
                                    if found <> 0L then result else 0x7L

                                let cacheOwnDynMap (pairIndex: int64) =
                                    if icAddrOk <> 0L && pairIndex >= 0L then
                                        let mapRef = int64 ((JsObject.dynMapSlot objHdr .*-> fun s -> s.Value) |> deref)
                                        if mapRef <> 0L && (mapRef &&& 7L) = 0L then
                                            let mapHdr = heapPtr<JsDynMapHeader> mapRef
                                            let mapTag = int64 (((mapHdr .*-> fun h -> h.Packed) |> deref) &&& 0xFFu)
                                            if mapTag = dynMapTag then
                                                let cap = (int64 ((mapHdr .*-> fun h -> h.CapacitySmi) |> deref)) >>> 3
                                                if pairIndex + 1L < cap * 2L then
                                                    let buckets = Arr.open_ ((mapHdr .*-> fun h -> h.Buckets) |> deref)
                                                    writeBarrier (ptr<JsArrayHeader> buckets) liveKey
                                                    Arr.set buckets pairIndex (int32 liveKey)

                                                    let packedShapeId =
                                                        (shapeId &&& 0xFFFFFFFFL) ||| ((liveKey &&& 0xFFFFFFFFL) <<< 32)
                                                    let mutable entryCount = int64 (load32i(icDataAddr + icEntryCountOffset))
                                                    if entryCount < 0L || entryCount > 4L then entryCount <- 0L
                                                    let mutable foundIndex = -1L
                                                    let mutable scanIndex = 0L
                                                    while scanIndex < entryCount && foundIndex < 0L do
                                                        let scan = icDataAddr + icEntry0Offset + scanIndex * icEntrySize
                                                        let scanPacked = load64i(scan + icEntryShapeIdOffset)
                                                        let scanPair = int64 (load32i(scan + icEntryPairIndexOffset))
                                                        let scanProto = int64 (load32i(scan + icEntryProtoOffset))
                                                        if scanProto = ownDynMapICGuardId
                                                           && (scanPacked &&& 0xFFFFFFFFL) = (shapeId &&& 0xFFFFFFFFL)
                                                           && scanPair = pairIndex then
                                                            foundIndex <- scanIndex
                                                        scanIndex <- scanIndex + 1L

                                                    if foundIndex <> 0L then
                                                        let mutable shiftIndex =
                                                            if foundIndex > 0L then foundIndex
                                                            elif entryCount < 4L then entryCount
                                                            else 3L
                                                        while shiftIndex > 0L do
                                                            let dst = icDataAddr + icEntry0Offset + shiftIndex * icEntrySize
                                                            let src = icDataAddr + icEntry0Offset + (shiftIndex - 1L) * icEntrySize
                                                            store64i dst (load64i src) |> ignore
                                                            store32i(dst + 8L) (load32i(src + 8L)) |> ignore
                                                            store32i(dst + 12L) (load32i(src + 12L)) |> ignore
                                                            shiftIndex <- shiftIndex - 1L
                                                        if foundIndex < 0L && entryCount < 4L then
                                                            entryCount <- entryCount + 1L
                                                            store32i(icDataAddr + icEntryCountOffset) (int32 entryCount) |> ignore

                                                    let entry0 = icDataAddr + icEntry0Offset
                                                    store64i entry0 packedShapeId |> ignore
                                                    store32i(entry0 + 8L) (int32 pairIndex) |> ignore
                                                    store32i(entry0 + 12L) (int32 ownDynMapICGuardId) |> ignore
                                                    let state =
                                                        if entryCount <= 0L then 0L
                                                        elif entryCount = 1L then 1L
                                                        elif entryCount < 4L then 2L
                                                        else 3L
                                                    store32i(icDataAddr + icStateOffset) (int32 state) |> ignore

                                let cached = tryCachedDynMap()
                                if cached <> 0x7L then
                                    cached
                                else
                                    let ownShape = objGetShapeOwn objAbs propHash liveObj liveKey
                                    if load64i(ctxAddr + propertyLookupFoundOffset) <> 0L then
                                        ownShape
                                    else
                                        let ownDyn = objDynMapGet liveObj liveKey
                                        if load64i(ctxAddr + propertyLookupFoundOffset) <> 0L then
                                            cacheOwnDynMap (load64i dynMapGetLastPairIndexCounterAddr)
                                            ownDyn
                                        else
                                            obj_get_by_name liveObj liveKey
    @>
    defineBuiltin "computed_string_dynmap_get_ic" quot.Raw

let createObjDynMapSetBuiltin (ctxAddr: int64) : Builtin =
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let validityCellBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ValidityCellBase"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let allocPtrOffset = 0L
    let dynMapTag = Js.QuoteLang.TypedPtr.Offsets.DynMapTag
    let dynMapSize = (Js.QuoteLang.TypedPtr.Offsets.DynMapSize + 7L) &&& ~~~7L
    let perfEnabledAddr = builtinPerfEnabledAddr
    let dynMapSetCounterAddr = dynMapSetAddr
    let dynMapSetCreatedCounterAddr = dynMapSetCreatedAddr
    let quot = <@
        fun (obj: int64) (nameStr: int64) (value: int64) ->
            let perfEnabled = load64i perfEnabledAddr <> 0L
            if perfEnabled then
                store64i dynMapSetCounterAddr (load64i dynMapSetCounterAddr + 1L) |> ignore
            let hb = load64i(ctxAddr + heapBaseOffset)
            let mutable abs = obj + hb
            let mutable t = int64 (load32i abs) &&& 0xFFL
            while t = 7L do
                abs <- (int64 (load32i(abs + 4L))) + hb
                t <- int64 (load32i abs) &&& 0xFFL
            let gc = (int64 (load32i abs) >>> 16) &&& 0xFFFFL
            let mutable mapRef0 = 0L
            let mutable hasDynSlot = 0L
            if t = 2L then
                let objHdr = ptr<JsObjectHeader> abs
                let slot = JsObject.dynMapSlot objHdr
                mapRef0 <- int64 ((slot .*-> fun s -> s.Value) |> deref)
                hasDynSlot <- 1L
            elif t = 4L && gc = 0xFFFFL then
                let arrHdr = ptr<JsLargeArrayHeader> abs
                mapRef0 <- int64 ((arrHdr .*-> fun h -> h.MapRef) |> deref)
                hasDynSlot <- 1L
            if (obj &&& 7L) <> 0L || obj = 0L || hasDynSlot = 0L then value
            else
                if t = 2L then
                    let objHdr = ptr<JsObjectHeader> abs
                    let shapeId = int64 (JsObject.shapeId objHdr)
                    let shapeHdr = Shape.header (load64i(ctxAddr + shapeTableOffset) + (shapeId >>> 8) * shapeDescSize)
                    let cellIdx = int64 (Shape.validityCellIdxPtr shapeHdr |> deref)
                    if cellIdx > 0L then
                        store32i(load64i(ctxAddr + validityCellBaseOffset) + cellIdx) 0 |> ignore
                let mapRef =
                    if (mapRef0 &&& 7L) <> 0L || mapRef0 = 0L then
                        if perfEnabled then
                            store64i dynMapSetCreatedCounterAddr (load64i dynMapSetCreatedCounterAddr + 1L) |> ignore
                        let cap = 16L
                        let nb = cap * 2L
                        let bAbs = load64i(ctxAddr + allocPtrOffset)
                        let bHdr = ptr<JsArrayHeader> bAbs
                        (bHdr .*-> fun h -> h.Packed) *<- uint32 (4L ||| (0x42L <<< 8) ||| (nb <<< 16))
                        (bHdr .*-> fun h -> h.Companion) *<- int32 ((nb <<< 3) ||| 1L)
                        let bElems = tailArr<JsArrayHeader, JsArrayElem> bHdr nb
                        let mutable zi = 0L
                        while zi < nb do
                            ((bElems .@. zi) .*-> fun e -> e.Value) *<- 0
                            zi <- zi + 1L
                        let bEnd = bAbs + 8L + nb * 4L
                        store64i(ctxAddr + allocPtrOffset) ((bEnd + 7L) &&& -8L) |> ignore
                        let mAbs = load64i(ctxAddr + allocPtrOffset)
                        let mHdr = ptr<JsDynMapHeader> mAbs
                        (mHdr .*-> fun h -> h.Packed) *<- uint32 (dynMapTag ||| (0x42L <<< 8))
                        (mHdr .*-> fun h -> h.Reserved0) *<- int32 1L
                        (mHdr .*-> fun h -> h.Reserved1) *<- 0
                        (mHdr .*-> fun h -> h.CountSmi) *<- int32 1L
                        (mHdr .*-> fun h -> h.CapacitySmi) *<- int32 ((cap <<< 3) ||| 1L)
                        (mHdr .*-> fun h -> h.Buckets) *<- int32 (bAbs - hb)
                        store64i(ctxAddr + allocPtrOffset) (mAbs + dynMapSize) |> ignore
                        let newRef = mAbs - hb
                        if t = 2L then
                            let objHdrNow = ptr<JsObjectHeader> abs
                            let slotNow = JsObject.dynMapSlot objHdrNow
                            writeBarrier objHdrNow newRef
                            (slotNow .*-> fun s -> s.Value) *<- int32 newRef
                        else
                            let arrHdrNow = ptr<JsLargeArrayHeader> abs
                            writeBarrier arrHdrNow newRef
                            (arrHdrNow .*-> fun h -> h.MapRef) *<- int32 newRef
                        newRef
                    else
                        let mapHdr0 = heapPtr<JsDynMapHeader> mapRef0
                        let mapTag0 = int64 (((mapHdr0 .*-> fun h -> h.Packed) |> deref) &&& 0xFFu)
                        if mapTag0 = dynMapTag then mapRef0 else 0L
                if mapRef = 0L then value
                else
                    objDictInsert mapRef nameStr value
    @>
    defineBuiltin "objDynMapSet" quot.Raw

let createObjDynMapGetFlagsBuiltin (ctxAddr: int64) : Builtin =
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let propertyLookupFoundOffset = int64 (Marshal.OffsetOf<RuntimeContext>("PropertyLookupFound"))
    let dynMapTag = Js.QuoteLang.TypedPtr.Offsets.DynMapTag
    let dynMapGetLastPairIndexCounterAddr = dynMapGetLastPairIndexAddr
    let quot = <@
        fun (obj: int64) (nameStr: int64) ->
            objDynMapGet obj nameStr |> ignore
            if load64i(ctxAddr + propertyLookupFoundOffset) = 0L then
                -1L
            else
                let hb = load64i(ctxAddr + heapBaseOffset)
                let mutable abs = obj + hb
                let mutable t = int64 (load32i abs) &&& 0xFFL
                while t = 7L do
                    abs <- int64 (load32i(abs + 4L)) + hb
                    t <- int64 (load32i abs) &&& 0xFFL
                let gc = (int64 (load32i abs) >>> 16) &&& 0xFFFFL
                let mutable mapRef = 0L
                if t = 2L then
                    let objHdr = ptr<JsObjectHeader> abs
                    mapRef <- int64 ((JsObject.dynMapSlot objHdr .*-> fun s -> s.Value) |> deref)
                elif t = 4L && gc = 0xFFFFL then
                    let arrHdr = ptr<JsLargeArrayHeader> abs
                    mapRef <- int64 ((arrHdr .*-> fun h -> h.MapRef) |> deref)
                if mapRef = 0L || (mapRef &&& 7L) <> 0L then
                    7L
                else
                    let mapHdr = heapPtr<JsDynMapHeader> mapRef
                    let mapTag = int64 (((mapHdr .*-> fun h -> h.Packed) |> deref) &&& 0xFFu)
                    if mapTag <> dynMapTag then
                        7L
                    else
                        let flagsRef = int64 ((mapHdr .*-> fun h -> h.Reserved1) |> deref)
                        let pairIndex = load64i dynMapGetLastPairIndexCounterAddr
                        let cap = (int64 ((mapHdr .*-> fun h -> h.CapacitySmi) |> deref)) >>> 3
                        if flagsRef = 0L || (flagsRef &&& 7L) <> 0L || pairIndex < 0L || pairIndex >= cap * 2L then
                            7L
                        else
                            let flagsAbs = Arr.open_ (int32 flagsRef)
                            let encoded = int64 (Arr.get flagsAbs (pairIndex / 2L))
                            if encoded = 0L then
                                7L
                            elif (encoded &&& 7L) = 1L then
                                (encoded >>> 3) &&& 0x7FL
                            else
                                encoded &&& 0x7FL
    @>
    defineBuiltin "objDynMapGetFlags" quot.Raw

let createObjDynMapSetFlagsBuiltin (ctxAddr: int64) : Builtin =
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let validityCellBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ValidityCellBase"))
    let allocPtrOffset = 0L
    let propertyLookupFoundOffset = int64 (Marshal.OffsetOf<RuntimeContext>("PropertyLookupFound"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let dynMapTag = Js.QuoteLang.TypedPtr.Offsets.DynMapTag
    let dynMapGetLastPairIndexCounterAddr = dynMapGetLastPairIndexAddr
    let smallArrayDataOff = int64 (Marshal.SizeOf<Js.QuoteLang.TypedPtr.JsArrayHeader>())
    let smallArrayCompanionOff = int64 (Marshal.OffsetOf<Js.QuoteLang.TypedPtr.JsArrayHeader>("Companion"))
    let largeArrayDataOff = int64 (Marshal.SizeOf<Js.QuoteLang.TypedPtr.JsLargeArrayHeader>())
    let largeArrayLengthOff = int64 (Marshal.OffsetOf<Js.QuoteLang.TypedPtr.JsLargeArrayHeader>("Length"))
    let largeArrayCapacityOff = int64 (Marshal.OffsetOf<Js.QuoteLang.TypedPtr.JsLargeArrayHeader>("Capacity"))
    let largeArrayMapRefOff = int64 (Marshal.OffsetOf<Js.QuoteLang.TypedPtr.JsLargeArrayHeader>("MapRef"))
    let quot = <@
        fun (obj: int64) (nameStr: int64) (flags: int64) ->
            let rawFlagsArg =
                if (flags &&& 7L) = 1L then flags >>> 3
                else flags
            let desiredFlags = rawFlagsArg &&& 0x7FL
            objDynMapGet obj nameStr |> ignore
            if load64i(ctxAddr + propertyLookupFoundOffset) = 0L then
                0L
            else
                let hb = load64i(ctxAddr + heapBaseOffset)
                let mutable abs = obj + hb
                let mutable t = int64 (load32i abs) &&& 0xFFL
                while t = 7L do
                    abs <- int64 (load32i(abs + 4L)) + hb
                    t <- int64 (load32i abs) &&& 0xFFL
                let gc = (int64 (load32i abs) >>> 16) &&& 0xFFFFL
                let mutable mapRef = 0L
                if t = 2L then
                    let objHdr = ptr<JsObjectHeader> abs
                    mapRef <- int64 ((JsObject.dynMapSlot objHdr .*-> fun s -> s.Value) |> deref)
                elif t = 4L && gc = 0xFFFFL then
                    let arrHdr = ptr<JsLargeArrayHeader> abs
                    mapRef <- int64 ((arrHdr .*-> fun h -> h.MapRef) |> deref)
                if mapRef = 0L || (mapRef &&& 7L) <> 0L then
                    0L
                else
                    if t = 2L then
                        let objHdr = ptr<JsObjectHeader> abs
                        let shapeId = int64 (JsObject.shapeId objHdr)
                        let shapeHdr = Shape.header (load64i(ctxAddr + shapeTableOffset) + (shapeId >>> 8) * shapeDescSize)
                        let cellIdx = int64 (Shape.validityCellIdxPtr shapeHdr |> deref)
                        if cellIdx > 0L then
                            store32i(load64i(ctxAddr + validityCellBaseOffset) + cellIdx) 0 |> ignore
                    let mapHdr = heapPtr<JsDynMapHeader> mapRef
                    let mapTag = int64 (((mapHdr .*-> fun h -> h.Packed) |> deref) &&& 0xFFu)
                    if mapTag <> dynMapTag then
                        0L
                    else
                        let pairIndex = load64i dynMapGetLastPairIndexCounterAddr
                        let cap = (int64 ((mapHdr .*-> fun h -> h.CapacitySmi) |> deref)) >>> 3
                        if pairIndex < 0L || pairIndex >= cap * 2L then
                            0L
                        else
                            let mutable flagsRef = int64 ((mapHdr .*-> fun h -> h.Reserved1) |> deref)
                            if desiredFlags <> 7L && (flagsRef = 0L || (flagsRef &&& 7L) <> 0L) then
                                let flagsAbs = load64i(ctxAddr + allocPtrOffset)
                                let flagsDataOff =
                                    if cap <= 65534L then
                                        store32i flagsAbs (int32 (4L ||| (0x42L <<< 8) ||| (cap <<< 16))) |> ignore
                                        store32i (flagsAbs + smallArrayCompanionOff) (int32 ((cap <<< 3) ||| 1L)) |> ignore
                                        smallArrayDataOff
                                    else
                                        store32i flagsAbs (int32 (4L ||| (0x42L <<< 8) ||| (0xFFFFL <<< 16))) |> ignore
                                        store32i (flagsAbs + largeArrayLengthOff) (int32 cap) |> ignore
                                        store32i (flagsAbs + largeArrayCapacityOff) (int32 cap) |> ignore
                                        store32i (flagsAbs + largeArrayMapRefOff) 0 |> ignore
                                        largeArrayDataOff
                                let mutable zi = 0L
                                while zi < cap do
                                    store32i (flagsAbs + flagsDataOff + zi * 4L) 0 |> ignore
                                    zi <- zi + 1L
                                let flagsEnd = flagsAbs + flagsDataOff + cap * 4L
                                store64i(ctxAddr + allocPtrOffset) ((flagsEnd + 7L) &&& -8L) |> ignore
                                flagsRef <- flagsAbs - hb
                                writeBarrier mapHdr flagsRef
                                (mapHdr .*-> fun h -> h.Reserved1) *<- int32 flagsRef
                            if flagsRef <> 0L && (flagsRef &&& 7L) = 0L then
                                let flagsAbs = Arr.open_ (int32 flagsRef)
                                let encoded =
                                    if desiredFlags = 7L then 0
                                    else int32 ((desiredFlags <<< 3) ||| 1L)
                                Arr.set flagsAbs (pairIndex / 2L) encoded
                            1L
    @>
    defineBuiltin "objDynMapSetFlags" quot.Raw

// Number of live (non-deleted) keys in the object's per-object dynamic map (0 if none).
// Shared by the enumeration/query builtins so they can size result arrays.
let createObjDynMapLiveCountBuiltin (ctxAddr: int64) : Builtin =
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let dynMapTag = Js.QuoteLang.TypedPtr.Offsets.DynMapTag
    let quot = <@
        fun (obj: int64) ->
            let hb = load64i(ctxAddr + heapBaseOffset)
            let mutable abs = obj + hb
            let mutable t = int64 (load32i abs) &&& 0xFFL
            while t = 7L do
                abs <- (int64 (load32i(abs + 4L))) + hb
                t <- int64 (load32i abs) &&& 0xFFL
            let gc = (int64 (load32i abs) >>> 16) &&& 0xFFFFL
            let mutable mapRef = 0L
            let mutable hasDynSlot = 0L
            if t = 2L then
                let objHdr = ptr<JsObjectHeader> abs
                let slot = JsObject.dynMapSlot objHdr
                mapRef <- int64 ((slot .*-> fun s -> s.Value) |> deref)
                hasDynSlot <- 1L
            elif t = 4L && gc = 0xFFFFL then
                let arrHdr = ptr<JsLargeArrayHeader> abs
                mapRef <- int64 ((arrHdr .*-> fun h -> h.MapRef) |> deref)
                hasDynSlot <- 1L
            if (obj &&& 7L) <> 0L || obj = 0L || hasDynSlot = 0L then 0L
            else
                if (mapRef &&& 7L) <> 0L || mapRef = 0L then 0L
                else
                    let mapHdr = heapPtr<JsDynMapHeader> mapRef
                    let mapTag = int64 (((mapHdr .*-> fun h -> h.Packed) |> deref) &&& 0xFFu)
                    if mapTag <> dynMapTag then 0L
                    else
                        (int64 ((mapHdr .*-> fun h -> h.Reserved0) |> deref)) >>> 3
    @>
    defineBuiltin "objDynMapLiveCount" quot.Raw

// Return the n-th live entry of the object's dynamic map: the key string bits when
// wantValue=0, the value when wantValue=1, and raw descriptor flags when wantValue=2.
// Bucket (hash) order — shape-then-map v1.
// Returns 0 if n is out of range / no map.
let createObjDynMapEntryAtBuiltin (ctxAddr: int64) : Builtin =
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let dynMapTag = Js.QuoteLang.TypedPtr.Offsets.DynMapTag
    let quot = <@
        fun (obj: int64) (n: int64) (wantValue: int64) ->
            let hb = load64i(ctxAddr + heapBaseOffset)
            let mutable abs = obj + hb
            let mutable t = int64 (load32i abs) &&& 0xFFL
            while t = 7L do
                abs <- (int64 (load32i(abs + 4L))) + hb
                t <- int64 (load32i abs) &&& 0xFFL
            let gc = (int64 (load32i abs) >>> 16) &&& 0xFFFFL
            let mutable mapRef = 0L
            let mutable hasDynSlot = 0L
            if t = 2L then
                let objHdr = ptr<JsObjectHeader> abs
                let slot = JsObject.dynMapSlot objHdr
                mapRef <- int64 ((slot .*-> fun s -> s.Value) |> deref)
                hasDynSlot <- 1L
            elif t = 4L && gc = 0xFFFFL then
                let arrHdr = ptr<JsLargeArrayHeader> abs
                mapRef <- int64 ((arrHdr .*-> fun h -> h.MapRef) |> deref)
                hasDynSlot <- 1L
            if (obj &&& 7L) <> 0L || obj = 0L || hasDynSlot = 0L then 0L
            else
                if (mapRef &&& 7L) <> 0L || mapRef = 0L then 0L
                else
                    let mapHdr = heapPtr<JsDynMapHeader> mapRef
                    let mapTag = int64 (((mapHdr .*-> fun h -> h.Packed) |> deref) &&& 0xFFu)
                    if mapTag <> dynMapTag then 0L
                    else
                        let cap = (int64 ((mapHdr .*-> fun h -> h.CapacitySmi) |> deref)) >>> 3
                        let bucketsAbs = Arr.open_ ((mapHdr .*-> fun h -> h.Buckets) |> deref)
                        let flagsRef = int64 ((mapHdr .*-> fun h -> h.Reserved1) |> deref)
                        let flagsAbs =
                            if flagsRef <> 0L && (flagsRef &&& 7L) = 0L then Arr.open_ (int32 flagsRef) else 0L
                        let mutable idx = 0L
                        let mutable live = 0L
                        let mutable result = 0L
                        let mutable searching = 1L
                        while searching = 1L && idx < cap do
                            let k = int64 (Arr.get bucketsAbs (idx * 2L))
                            let v = int64 (Arr.get bucketsAbs (idx * 2L + 1L))
                            if k <> 0L && v <> 7L then
                                if live = n then
                                    if wantValue = 2L then
                                        let encoded =
                                            if flagsAbs <> 0L then int64 (Arr.get flagsAbs idx) else 0L
                                        result <-
                                            if encoded = 0L then 7L
                                            elif (encoded &&& 7L) = 1L then (encoded >>> 3) &&& 0x7FL
                                            else encoded &&& 0x7FL
                                    else
                                        result <- (if wantValue <> 0L then v else k)
                                    searching <- 0L
                                else
                                    live <- live + 1L
                            idx <- idx + 1L
                        result
    @>
    defineBuiltin "objDynMapEntryAt" quot.Raw

let createObjSetComputedKeyBuiltin (_ctxAddr: int64) : Builtin =
    let quot = <@
        fun (obj: int64) (nameStr: int64) (value: int64) ->
            // Computed write: run the semantic front half first so own accessors,
            // proxies, inherited setters, and __proto__ are honored. If that
            // declines, this is an ordinary new own data property and it belongs in
            // the object's dynamic map instead of a new shape.
            let front = objSetNamedObjectPropFront obj nameStr value
            if front <> -1L then front
            else objDynMapSet obj nameStr value
    @>
    defineBuiltin "objSetComputedKey" quot.Raw

let createObjSetNamedObjectPropBuiltin (ctxAddr: int64) : Builtin =
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let globalThisOffset = int64 (Marshal.OffsetOf<RuntimeContext>("GlobalThis"))
    let accessorSetterThisObjOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterThisObj"))
    let allocPtrOffset = 0L
    let funcProtoCompShapeId = int64 Js.Object.Shape.registry.FuncProtoCompanionShape.Id
    let companionSlots = int64 Js.Object.JsObject.MAX_SLOTS
    let companionObjSize = (8L + companionSlots * 4L + 7L) &&& ~~~7L
    let prototypeHash = hashPropertyName "prototype"
    let quot = <@
        fun (obj: int64) (nameStr: int64) (value: int64) ->
            let hb = load64i(ctxAddr + heapBaseOffset)
            let mutable absPtr = obj + hb
            let mutable headerTag = if obj <> 0L && (obj &&& 7L) = 0L then int64 (load32i absPtr) &&& 0xFFL else -1L
            while headerTag = 7L do
                let fwd = int64 (load32i(absPtr + 4L))
                absPtr <- fwd + hb
                headerTag <- int64 (load32i absPtr) &&& 0xFFL
            let liveObjOff = absPtr - hb
            let mutable currentGlobalLiveOff = int64 (load32i(ctxAddr + globalThisOffset))
            if currentGlobalLiveOff <> 0L && (currentGlobalLiveOff &&& 7L) = 0L then
                let mutable globalAbs = currentGlobalLiveOff + hb
                let mutable globalTag = int64 (load32i globalAbs) &&& 0xFFL
                while globalTag = 7L do
                    currentGlobalLiveOff <- int64 (load32i(globalAbs + 4L))
                    globalAbs <- currentGlobalLiveOff + hb
                    globalTag <- int64 (load32i globalAbs) &&& 0xFFL
                store32i(ctxAddr + globalThisOffset) (int32 currentGlobalLiveOff) |> ignore
            let isGlobalThis =
                currentGlobalLiveOff <> 0L &&
                (currentGlobalLiveOff &&& 7L) = 0L &&
                liveObjOff = currentGlobalLiveOff
            if headerTag = 6L then
                let sReSet = Str.open_ (int32 nameStr)
                let nReSet = Str.length sReSet
                if nReSet = 9L
                   && Str.get sReSet 0L = 108L
                   && Str.get sReSet 1L = 97L
                   && Str.get sReSet 2L = 115L
                   && Str.get sReSet 3L = 116L
                   && Str.get sReSet 4L = 73L
                   && Str.get sReSet 5L = 110L
                   && Str.get sReSet 6L = 100L
                   && Str.get sReSet 7L = 101L
                   && Str.get sReSet 8L = 120L then
                    let idx = if value &&& 7L = 1L then value >>> 3 else 0L
                    store32i(absPtr + 4L) (int32 idx) |> ignore
                    value
                else
                    dyn_prop_set_direct liveObjOff nameStr value
            elif headerTag = 3L then
                let mutable companionRaw = int64 (load32i(absPtr + 8L))
                if companionRaw <> 0L && (companionRaw &&& 7L) = 0L then
                    let mutable companionAbs = companionRaw + hb
                    let mutable companionTag = int64 (load32i companionAbs) &&& 0xFFL
                    while companionTag = 7L do
                        companionRaw <- int64 (load32i(companionAbs + 4L))
                        store32i(absPtr + 8L) (int32 companionRaw) |> ignore
                        companionAbs <- companionRaw + hb
                        companionTag <- int64 (load32i companionAbs) &&& 0xFFL
                    if companionTag <> 2L then
                        companionRaw <- 0L
                let isPrototypeName =
                    if (nameStr &&& 7L) = 0L && nameStr <> 0L then
                        let s = Str.open_ (int32 nameStr)
                        let strLen = Str.length s
                        let mutable hashI = 0L
                        let mutable hash = ~~~0x340d631b7bdddcdaL
                        while hashI < strLen do
                            hash <- (hash ^^^ (Str.get s hashI)) * 0x100000001b3L
                            hashI <- hashI + 1L
                        hash = prototypeHash
                    else
                        false
                if not isPrototypeName then
                    objGetFunctionPrototype (absPtr - hb) |> ignore
                    companionRaw <- int64 (load32i(absPtr + 8L))
                    if companionRaw <> 0L && (companionRaw &&& 7L) = 0L then
                        let mutable companionAbs = companionRaw + hb
                        let mutable companionTag = int64 (load32i companionAbs) &&& 0xFFL
                        while companionTag = 7L do
                            companionRaw <- int64 (load32i(companionAbs + 4L))
                            store32i(absPtr + 8L) (int32 companionRaw) |> ignore
                            companionAbs <- companionRaw + hb
                            companionTag <- int64 (load32i companionAbs) &&& 0xFFL
                        if companionTag <> 2L then
                            companionRaw <- 0L
                let companionOff =
                    if companionRaw <> 0L && (companionRaw &&& 7L) = 0L then
                        companionRaw
                    elif isPrototypeName then
                        let liveFn = absPtr - hb
                        let compOff = obj_create 2L
                        store32i(liveFn + hb + 8L) (int32 compOff) |> ignore
                        compOff
                    else
                        store64i(ctxAddr + accessorSetterThisObjOffset) (absPtr - hb) |> ignore
                        let companionObj = obj_create 2L
                        let liveFn = load64i(ctxAddr + accessorSetterThisObjOffset)
                        if companionObj <> 0L && (companionObj &&& 7L) = 0L then
                            store32i(liveFn + hb + 8L) (int32 companionObj) |> ignore
                        companionObj
                if companionOff <> 0L && (companionOff &&& 7L) = 0L then
                    let compFront = objSetNamedObjectPropFront companionOff nameStr value
                    if compFront <> -1L then
                        compFront
                    else
                        let compCached = objSetNamedObjectPropCachedChild companionOff nameStr value
                        if compCached >= 0L then
                            compCached
                        else
                            objSetNamedObjectPropNewShape companionOff nameStr value
                else
                    value
            else
                let frontResult = objSetNamedObjectPropFront liveObjOff nameStr value
                let written =
                    if frontResult <> -1L then
                        frontResult
                    else
                        let cachedWrite = objSetNamedObjectPropCachedChild liveObjOff nameStr value
                        if cachedWrite >= 0L then
                            cachedWrite
                        else
                            objSetNamedObjectPropNewShape liveObjOff nameStr value
                written
    @>
    defineBuiltin "objSetNamedObjectProp" quot.Raw

/// Object property get by string name
/// Parameters: obj (heap offset), nameStr (tagged string)
/// Returns: property value (tagged), or undefined if not found
let createObjGetByNameBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let arrayProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ArrayProtoAddr"))
    let functionProtoOffset3 = int64 (Marshal.OffsetOf<RuntimeContext>("FunctionProtoAddr"))
    let regexpProtoOffset3 = int64 (Marshal.OffsetOf<RuntimeContext>("RegExpProtoAddr"))
    let stringProtoOffset3 = int64 (Marshal.OffsetOf<RuntimeContext>("StringProtoAddr"))
    let numberProtoOffset3 = int64 (Marshal.OffsetOf<RuntimeContext>("NumberProtoAddr"))
    let booleanProtoOffset3 = int64 (Marshal.OffsetOf<RuntimeContext>("BooleanProtoAddr"))
    let globalThisOffset3 = int64 (Marshal.OffsetOf<RuntimeContext>("GlobalThis"))
    let prototypeHash3 = hashPropertyName "prototype"
    let protoHash3 = hashPropertyName "__proto__"
    let objectProtoOffset3 = int64 (Marshal.OffsetOf<RuntimeContext>("ObjectProtoAddr"))
    let allocPtrOffset3 = 0L
    let protoBaseShapeId3 = int64 (Js.Object.Shape.registry.ProtoBaseShape.Id)
    let protoCtorShapeId3 = int64 (Js.Object.Shape.registry.ProtoCtorShape.Id)
    let funcProtoCompShapeId3 = int64 (Js.Object.Shape.registry.FuncProtoCompanionShape.Id)
    let companionSlots3 = int64 Js.Object.JsObject.MAX_SLOTS
    let companionObjSize3 = (8L + companionSlots3 * 4L + 7L) &&& ~~~7L
    let maxPB = int64 MaxPropsPerBlock
    let accessorGetterFnOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorGetterFn"))
    let accessorThisObjOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorThisObj"))
    let proxyTargetOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ProxyTarget"))
    let proxyPropKeyOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ProxyPropKey"))
    let proxyReceiverOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ProxyReceiver"))
    let shapeCountOffset3 = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeCount"))
    let objectSizeFieldOffset3 = int64 (Marshal.OffsetOf<ShapeHeader>("ObjectSize"))
    let flagsFieldOffset3 = int64 (Marshal.OffsetOf<ShapeHeader>("Flags"))
    let descNameStrOffset3 = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let nameEntrySize3 = int64 NameSymbols.EntrySize
    let nameEntryStringBitsOffset3 = int64 NameSymbols.StringBitsOffset
    let propertyLookupFoundOffset3 = int64 (Marshal.OffsetOf<RuntimeContext>("PropertyLookupFound"))
    let validityCellIdxFieldOffset3 = int64 (Marshal.OffsetOf<ShapeHeader>("ValidityCellIdx"))
    let transitionAreaOffsetL3 = int64 (ShapeDescriptorSize - 16)
    let maxTransitionsL3 = 0L
    let maxPropsForTransCacheL3 = -1L
    let objGetByNameCounterAddr = builtinPerfAddr 1
    let getLengthCounterAddr = builtinPerfAddr 4
    let getYtCounterAddr = builtinPerfAddr 6
    let getSchedulerCounterAddr = builtinPerfAddr 8
    let getInstanceCounterAddr = builtinPerfAddr 10
    let getInitializedCounterAddr = builtinPerfAddr 12
    let getNumericCounterAddr = builtinPerfAddr 14
    let getReflectCounterAddr = builtinPerfAddr 16
    let getConstructCounterAddr = builtinPerfAddr 17
    let getPrototypeCounterAddr = builtinPerfAddr 18
    let getCallCounterAddr = builtinPerfAddr 19
    let getApplyCounterAddr = builtinPerfAddr 20
    let getSetPrototypeOfCounterAddr = builtinPerfAddr 21
    let getCreateCounterAddr = builtinPerfAddr 22
    let getDefinePropertyCounterAddr = builtinPerfAddr 23
    let getDefinePropertiesCounterAddr = builtinPerfAddr 24
    let getAssignCounterAddr = builtinPerfAddr 25
    let getNextCounterAddr = builtinPerfAddr 26
    let getValueCounterAddr = builtinPerfAddr 27
    let hotName0BitsAddr = builtinPerfAddr 28
    let hotName0CountAddr = builtinPerfAddr 29
    let hotName1BitsAddr = builtinPerfAddr 30
    let hotName1CountAddr = builtinPerfAddr 31
    let hotName2BitsAddr = builtinPerfAddr 32
    let hotName2CountAddr = builtinPerfAddr 33
    let hotName3BitsAddr = builtinPerfAddr 34
    let hotName3CountAddr = builtinPerfAddr 35
    let perfEnabledAddr = builtinPerfEnabledAddr

    let quot = <@
        fun (obj: int64) (nameStr: int64) ->
            let perfEnabled = load64i perfEnabledAddr <> 0L
            if perfEnabled then
                store64i objGetByNameCounterAddr (load64i objGetByNameCounterAddr + 1L) |> ignore
            let mutable liveNameStr = nameStr
            if (nameStr &&& 7L) = 0L && nameStr <> 0L then
                let mutable nameAbs = nameStr + QMarkers.heapBase()
                let mutable nameTag = int64 (load32i nameAbs) &&& 0xFFL
                while nameTag = 7L do
                    liveNameStr <- int64 (load32i(nameAbs + 4L))
                    nameAbs <- liveNameStr + QMarkers.heapBase()
                    nameTag <- int64 (load32i nameAbs) &&& 0xFFL
            if perfEnabled then
                let perfName = Str.open_ (int32 liveNameStr)
                let perfLen = Str.length perfName
                if perfLen = 6L && Str.get perfName 0L = 108L && Str.get perfName 1L = 101L && Str.get perfName 2L = 110L && Str.get perfName 3L = 103L && Str.get perfName 4L = 116L && Str.get perfName 5L = 104L then
                    store64i getLengthCounterAddr (load64i getLengthCounterAddr + 1L) |> ignore
                elif perfLen = 7L && Str.get perfName 0L = 82L && Str.get perfName 1L = 101L && Str.get perfName 2L = 102L && Str.get perfName 3L = 108L && Str.get perfName 4L = 101L && Str.get perfName 5L = 99L && Str.get perfName 6L = 116L then
                    store64i getReflectCounterAddr (load64i getReflectCounterAddr + 1L) |> ignore
                elif perfLen = 9L && Str.get perfName 0L = 99L && Str.get perfName 1L = 111L && Str.get perfName 2L = 110L && Str.get perfName 3L = 115L && Str.get perfName 4L = 116L && Str.get perfName 5L = 114L && Str.get perfName 6L = 117L && Str.get perfName 7L = 99L && Str.get perfName 8L = 116L then
                    store64i getConstructCounterAddr (load64i getConstructCounterAddr + 1L) |> ignore
                elif perfLen = 9L && Str.get perfName 0L = 112L && Str.get perfName 1L = 114L && Str.get perfName 2L = 111L && Str.get perfName 3L = 116L && Str.get perfName 4L = 111L && Str.get perfName 5L = 116L && Str.get perfName 6L = 121L && Str.get perfName 7L = 112L && Str.get perfName 8L = 101L then
                    store64i getPrototypeCounterAddr (load64i getPrototypeCounterAddr + 1L) |> ignore
                elif perfLen = 4L && Str.get perfName 0L = 99L && Str.get perfName 1L = 97L && Str.get perfName 2L = 108L && Str.get perfName 3L = 108L then
                    store64i getCallCounterAddr (load64i getCallCounterAddr + 1L) |> ignore
                elif perfLen = 5L && Str.get perfName 0L = 97L && Str.get perfName 1L = 112L && Str.get perfName 2L = 112L && Str.get perfName 3L = 108L && Str.get perfName 4L = 121L then
                    store64i getApplyCounterAddr (load64i getApplyCounterAddr + 1L) |> ignore
                elif perfLen = 14L && Str.get perfName 0L = 115L && Str.get perfName 1L = 101L && Str.get perfName 2L = 116L && Str.get perfName 3L = 80L && Str.get perfName 4L = 114L && Str.get perfName 5L = 111L && Str.get perfName 6L = 116L && Str.get perfName 7L = 111L && Str.get perfName 8L = 116L && Str.get perfName 9L = 121L && Str.get perfName 10L = 112L && Str.get perfName 11L = 101L && Str.get perfName 12L = 79L && Str.get perfName 13L = 102L then
                    store64i getSetPrototypeOfCounterAddr (load64i getSetPrototypeOfCounterAddr + 1L) |> ignore
                elif perfLen = 6L && Str.get perfName 0L = 99L && Str.get perfName 1L = 114L && Str.get perfName 2L = 101L && Str.get perfName 3L = 97L && Str.get perfName 4L = 116L && Str.get perfName 5L = 101L then
                    store64i getCreateCounterAddr (load64i getCreateCounterAddr + 1L) |> ignore
                elif perfLen = 14L && Str.get perfName 0L = 100L && Str.get perfName 1L = 101L && Str.get perfName 2L = 102L && Str.get perfName 3L = 105L && Str.get perfName 4L = 110L && Str.get perfName 5L = 101L && Str.get perfName 6L = 80L && Str.get perfName 7L = 114L && Str.get perfName 8L = 111L && Str.get perfName 9L = 112L && Str.get perfName 10L = 101L && Str.get perfName 11L = 114L && Str.get perfName 12L = 116L && Str.get perfName 13L = 121L then
                    store64i getDefinePropertyCounterAddr (load64i getDefinePropertyCounterAddr + 1L) |> ignore
                elif perfLen = 16L && Str.get perfName 0L = 100L && Str.get perfName 1L = 101L && Str.get perfName 2L = 102L && Str.get perfName 3L = 105L && Str.get perfName 4L = 110L && Str.get perfName 5L = 101L && Str.get perfName 6L = 80L && Str.get perfName 7L = 114L && Str.get perfName 8L = 111L && Str.get perfName 9L = 112L && Str.get perfName 10L = 101L && Str.get perfName 11L = 114L && Str.get perfName 12L = 116L && Str.get perfName 13L = 105L && Str.get perfName 14L = 101L && Str.get perfName 15L = 115L then
                    store64i getDefinePropertiesCounterAddr (load64i getDefinePropertiesCounterAddr + 1L) |> ignore
                elif perfLen = 6L && Str.get perfName 0L = 97L && Str.get perfName 1L = 115L && Str.get perfName 2L = 115L && Str.get perfName 3L = 105L && Str.get perfName 4L = 103L && Str.get perfName 5L = 110L then
                    store64i getAssignCounterAddr (load64i getAssignCounterAddr + 1L) |> ignore
                elif perfLen = 4L && Str.get perfName 0L = 110L && Str.get perfName 1L = 101L && Str.get perfName 2L = 120L && Str.get perfName 3L = 116L then
                    store64i getNextCounterAddr (load64i getNextCounterAddr + 1L) |> ignore
                elif perfLen = 5L && Str.get perfName 0L = 118L && Str.get perfName 1L = 97L && Str.get perfName 2L = 108L && Str.get perfName 3L = 117L && Str.get perfName 4L = 101L then
                    store64i getValueCounterAddr (load64i getValueCounterAddr + 1L) |> ignore
                elif perfLen = 2L && Str.get perfName 0L = 121L && Str.get perfName 1L = 116L then
                    store64i getYtCounterAddr (load64i getYtCounterAddr + 1L) |> ignore
                elif perfLen = 9L && Str.get perfName 0L = 115L && Str.get perfName 1L = 99L && Str.get perfName 2L = 104L && Str.get perfName 3L = 101L && Str.get perfName 4L = 100L && Str.get perfName 5L = 117L && Str.get perfName 6L = 108L && Str.get perfName 7L = 101L && Str.get perfName 8L = 114L then
                    store64i getSchedulerCounterAddr (load64i getSchedulerCounterAddr + 1L) |> ignore
                elif perfLen = 8L && Str.get perfName 0L = 105L && Str.get perfName 1L = 110L && Str.get perfName 2L = 115L && Str.get perfName 3L = 116L && Str.get perfName 4L = 97L && Str.get perfName 5L = 110L && Str.get perfName 6L = 99L && Str.get perfName 7L = 101L then
                    store64i getInstanceCounterAddr (load64i getInstanceCounterAddr + 1L) |> ignore
                elif perfLen = 11L && Str.get perfName 0L = 105L && Str.get perfName 1L = 110L && Str.get perfName 2L = 105L && Str.get perfName 3L = 116L && Str.get perfName 4L = 105L && Str.get perfName 5L = 97L && Str.get perfName 6L = 108L && Str.get perfName 7L = 105L && Str.get perfName 8L = 122L && Str.get perfName 9L = 101L && Str.get perfName 10L = 100L then
                    store64i getInitializedCounterAddr (load64i getInitializedCounterAddr + 1L) |> ignore
                let mutable perfAllDigits = if perfLen > 0L then 1L else 0L
                let mutable perfI = 0L
                while perfI < perfLen && perfAllDigits = 1L do
                    let ch = Str.get perfName perfI
                    if ch < 48L || ch > 57L then perfAllDigits <- 0L
                    perfI <- perfI + 1L
                if perfAllDigits = 1L then
                    store64i getNumericCounterAddr (load64i getNumericCounterAddr + 1L) |> ignore
                let hot0 = load64i hotName0BitsAddr
                let hot0c = load64i hotName0CountAddr
                let hot1 = load64i hotName1BitsAddr
                let hot1c = load64i hotName1CountAddr
                let hot2 = load64i hotName2BitsAddr
                let hot2c = load64i hotName2CountAddr
                let hot3 = load64i hotName3BitsAddr
                let hot3c = load64i hotName3CountAddr
                if hot0 = liveNameStr then
                    store64i hotName0CountAddr (hot0c + 1L) |> ignore
                elif hot1 = liveNameStr then
                    store64i hotName1CountAddr (hot1c + 1L) |> ignore
                elif hot2 = liveNameStr then
                    store64i hotName2CountAddr (hot2c + 1L) |> ignore
                elif hot3 = liveNameStr then
                    store64i hotName3CountAddr (hot3c + 1L) |> ignore
                elif hot0c = 0L then
                    store64i hotName0BitsAddr liveNameStr |> ignore
                    store64i hotName0CountAddr 1L |> ignore
                elif hot1c = 0L then
                    store64i hotName1BitsAddr liveNameStr |> ignore
                    store64i hotName1CountAddr 1L |> ignore
                elif hot2c = 0L then
                    store64i hotName2BitsAddr liveNameStr |> ignore
                    store64i hotName2CountAddr 1L |> ignore
                elif hot3c = 0L then
                    store64i hotName3BitsAddr liveNameStr |> ignore
                    store64i hotName3CountAddr 1L |> ignore
                else
                    let dec c = if c > 0L then c - 1L else 0L
                    let next0 = dec hot0c
                    let next1 = dec hot1c
                    let next2 = dec hot2c
                    let next3 = dec hot3c
                    store64i hotName0CountAddr next0 |> ignore
                    store64i hotName1CountAddr next1 |> ignore
                    store64i hotName2CountAddr next2 |> ignore
                    store64i hotName3CountAddr next3 |> ignore
                    if next0 = 0L then store64i hotName0BitsAddr 0L |> ignore
                    if next1 = 0L then store64i hotName1BitsAddr 0L |> ignore
                    if next2 = 0L then store64i hotName2BitsAddr 0L |> ignore
                    if next3 = 0L then store64i hotName3BitsAddr 0L |> ignore
            // Accessor/proxy dispatch scratch is per-operation state.
            // Start clean so any accessor sentinel returned from this lookup
            // always pairs with live getter/proxy context from this exact get.
            store64i(ctxAddr + accessorGetterFnOffset) 0L |> ignore
            store64i(ctxAddr + accessorThisObjOffset) 0L |> ignore
            store64i(ctxAddr + proxyTargetOffset) 0L |> ignore
            store64i(ctxAddr + proxyPropKeyOffset) 0L |> ignore
            store64i(ctxAddr + proxyReceiverOffset) 0L |> ignore
            store64i(ctxAddr + propertyLookupFoundOffset3) 0L |> ignore
            let ctx = ptr<RuntimeContext> ctxAddr
            let currentNameSymbolPtr = ctx .*-> fun c -> c.CurrentNameSymbol
            let activeNameSymbol = currentNameSymbolPtr |> deref
            let nameTableBase = (ctx .*-> fun c -> c.NameTableBase) |> deref
            let nameTableCount = (ctx .*-> fun c -> c.NameTableCount) |> deref
            let activeNameSymbolMatches =
                activeNameSymbol > 0L &&
                activeNameSymbol < nameTableCount &&
                nameTableBase <> 0L &&
                int64 (load32i(nameTableBase + activeNameSymbol * nameEntrySize3 + nameEntryStringBitsOffset3)) = liveNameStr
            if not activeNameSymbolMatches then
                currentNameSymbolPtr *<- name_symbol_try_find_by_string liveNameStr
            let mutable currentGlobalLiveOff = int64 (load32i(ctxAddr + globalThisOffset3))
            if currentGlobalLiveOff <> 0L && (currentGlobalLiveOff &&& 7L) = 0L then
                let mutable globalAbs = currentGlobalLiveOff + QMarkers.heapBase()
                let mutable globalTag = int64 (load32i globalAbs) &&& 0xFFL
                while globalTag = 7L do
                    currentGlobalLiveOff <- int64 (load32i(globalAbs + 4L))
                    globalAbs <- currentGlobalLiveOff + QMarkers.heapBase()
                    globalTag <- int64 (load32i globalAbs) &&& 0xFFL
                store32i(ctxAddr + globalThisOffset3) (int32 currentGlobalLiveOff) |> ignore
            let tag = obj &&& 7L
            if tag = 1L then
                let numProtoOff = load64i(ctxAddr + numberProtoOffset3)
                objGetProtoByName numProtoOff obj liveNameStr
            elif tag = 4L || tag = 5L then
                let boolProtoOff = load64i(ctxAddr + booleanProtoOffset3)
                objGetProtoByName boolProtoOff obj liveNameStr
            elif tag = 0L && obj <> 0L then
                // Follow forwarding pointers (tag=7) for relocated arrays
                let mutable absPtr = obj + QMarkers.heapBase()
                let mutable heapTag = load8i absPtr
                while heapTag = 7L do
                    let fwd = int64 (load32i(absPtr + 4L))
                    absPtr <- fwd + QMarkers.heapBase()
                    heapTag <- load8i absPtr
                let liveObj = absPtr - QMarkers.heapBase()
                if heapTag = 3L then
                    let sFn = Str.open_ (int32 liveNameStr)
                    let nFn = Str.length sFn
                    if nFn = 9L
                       && Str.get sFn 0L = 112L
                       && Str.get sFn 1L = 114L
                       && Str.get sFn 2L = 111L
                       && Str.get sFn 3L = 116L
                       && Str.get sFn 4L = 111L
                       && Str.get sFn 5L = 116L
                       && Str.get sFn 6L = 121L
                       && Str.get sFn 7L = 112L
                       && Str.get sFn 8L = 101L then
                        store64i(ctxAddr + propertyLookupFoundOffset3) 1L |> ignore
                        objGetFunctionPrototype liveObj
                    else
                        objGetFunctionByName liveObj liveNameStr
                elif heapTag = 1L then
                    // String: check for "length" or numeric index
                    let s = Str.open_ (int32 liveNameStr)
                    let strLen = Str.length s
                    let sLen = (int64 (load32i absPtr)) >>> 8
                    if strLen = 6L && Str.get s 0L = 108L && Str.get s 1L = 101L && Str.get s 2L = 110L && Str.get s 3L = 103L && Str.get s 4L = 116L && Str.get s 5L = 104L then
                        store64i(ctxAddr + propertyLookupFoundOffset3) 1L |> ignore
                        int64 (mkSmi (int32 sLen))
                    else
                        let mutable idx = 0L
                        let mutable valid = 1L
                        let mutable pi = 0L
                        if strLen = 0L then valid <- 0L
                        while pi < strLen && valid = 1L do
                            let ch = Str.get s pi
                            if ch >= 48L && ch <= 57L then
                                idx <- idx * 10L + (ch - 48L)
                            else valid <- 0L
                            pi <- pi + 1L
                        if valid = 1L && idx < sLen then
                            // Return single-char string (UTF-16: 2 bytes per code unit)
                            store64i(ctxAddr + propertyLookupFoundOffset3) 1L |> ignore
                            int64 (Str.char (load16i(absPtr + 4L + idx * 2L)))
                        else
                            let strProtoOff = load64i(ctxAddr + stringProtoOffset3)
                            objGetProtoByName strProtoOff obj liveNameStr
                elif heapTag = 0L then
                    let numProtoOff = load64i(ctxAddr + numberProtoOffset3)
                    objGetProtoByName numProtoOff obj liveNameStr
                elif heapTag = 4L then
                    objGetArrayByName liveObj liveNameStr
                elif heapTag = 6L then
                    let sRe = Str.open_ (int32 liveNameStr)
                    let nRe = Str.length sRe
                    if nRe = 6L
                       && Str.get sRe 0L = 115L
                       && Str.get sRe 1L = 111L
                       && Str.get sRe 2L = 117L
                       && Str.get sRe 3L = 114L
                       && Str.get sRe 4L = 99L
                       && Str.get sRe 5L = 101L then
                        store64i(ctxAddr + propertyLookupFoundOffset3) 1L |> ignore
                        int64 (load32i(absPtr + 12L))
                    elif nRe = 5L
                         && Str.get sRe 0L = 102L
                         && Str.get sRe 1L = 108L
                         && Str.get sRe 2L = 97L
                         && Str.get sRe 3L = 103L
                         && Str.get sRe 4L = 115L then
                        store64i(ctxAddr + propertyLookupFoundOffset3) 1L |> ignore
                        let flags = load8i(absPtr + 1L)
                        let mutable count = 0L
                        if flags &&& 1L <> 0L then count <- count + 1L
                        if flags &&& 2L <> 0L then count <- count + 1L
                        if flags &&& 4L <> 0L then count <- count + 1L
                        if flags &&& 8L <> 0L then count <- count + 1L
                        let out = Str.create count
                        let mutable wi = 0L
                        if flags &&& 1L <> 0L then
                            Str.set out wi 103L
                            wi <- wi + 1L
                        if flags &&& 2L <> 0L then
                            Str.set out wi 105L
                            wi <- wi + 1L
                        if flags &&& 4L <> 0L then
                            Str.set out wi 109L
                            wi <- wi + 1L
                        if flags &&& 8L <> 0L then
                            Str.set out wi 115L
                        Str.finish out
                    elif nRe = 9L
                         && Str.get sRe 0L = 108L
                         && Str.get sRe 1L = 97L
                         && Str.get sRe 2L = 115L
                         && Str.get sRe 3L = 116L
                         && Str.get sRe 4L = 73L
                         && Str.get sRe 5L = 110L
                         && Str.get sRe 6L = 100L
                         && Str.get sRe 7L = 101L
                         && Str.get sRe 8L = 120L then
                        store64i(ctxAddr + propertyLookupFoundOffset3) 1L |> ignore
                        mkSmi (load32i(absPtr + 4L))
                    else
                        let isProtoName =
                            nRe = 9L
                            && Str.get sRe 0L = 95L
                            && Str.get sRe 1L = 95L
                            && Str.get sRe 2L = 112L
                            && Str.get sRe 3L = 114L
                            && Str.get sRe 4L = 111L
                            && Str.get sRe 5L = 116L
                            && Str.get sRe 6L = 111L
                            && Str.get sRe 7L = 95L
                            && Str.get sRe 8L = 95L
                        let reDyn = dyn_prop_get liveObj liveNameStr
                        if load64i(ctxAddr + propertyLookupFoundOffset3) <> 0L then
                            reDyn
                        elif isProtoName then
                            store64i(ctxAddr + propertyLookupFoundOffset3) 1L |> ignore
                            load64i(ctxAddr + regexpProtoOffset3)
                        else
                            let protoName = int64 (Str.literal "__proto__")
                            let customProto = dyn_prop_get liveObj protoName
                            if load64i(ctxAddr + propertyLookupFoundOffset3) <> 0L && customProto <> 0L && (customProto &&& 7L) = 0L then
                                let customResult = objGetProtoByName customProto obj liveNameStr
                                if load64i(ctxAddr + propertyLookupFoundOffset3) <> 0L then
                                    customResult
                                else
                                    let reProtoOff = load64i(ctxAddr + regexpProtoOffset3)
                                    objGetProtoByName reProtoOff obj liveNameStr
                            else
                                let reProtoOff = load64i(ctxAddr + regexpProtoOffset3)
                                objGetProtoByName reProtoOff obj liveNameStr
                elif heapTag = 2L || heapTag = 5L then
                    // Plain object / companion object / heap-symbol path.
                    let sObj = Str.open_ (int32 liveNameStr)
                    let nObj = Str.length sObj
                    let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                    let shapeId = int64 (load32i(absPtr + 4L))
                    let descHdr = shapeTableBase + (shapeId >>> 8) * shapeDescSize
                    let curFlags = int64 (load32i(descHdr + flagsFieldOffset3))
                    if (curFlags &&& 2L) <> 0L then
                        let getTrap = int64 (load32i(absPtr + 20L))
                        if getTrap <> 3L && getTrap &&& 7L = 0L && getTrap <> 0L then
                            let target = int64 (load32i(absPtr + 12L))
                            let handler = int64 (load32i(absPtr + 16L))
                            store64i(ctxAddr + accessorGetterFnOffset) getTrap |> ignore
                            store64i(ctxAddr + accessorThisObjOffset) handler |> ignore
                            store64i(ctxAddr + proxyTargetOffset) target |> ignore
                            store64i(ctxAddr + proxyPropKeyOffset) liveNameStr |> ignore
                            store64i(ctxAddr + proxyReceiverOffset) liveObj |> ignore
                            store64i(ctxAddr + propertyLookupFoundOffset3) 1L |> ignore
                            0x7L
                        else
                            store64i(ctxAddr + propertyLookupFoundOffset3) 0L |> ignore
                            3L
                    elif nObj = 9L && Str.get sObj 0L = 95L && Str.get sObj 1L = 95L && Str.get sObj 2L = 112L && Str.get sObj 3L = 114L && Str.get sObj 4L = 111L && Str.get sObj 5L = 116L && Str.get sObj 6L = 111L && Str.get sObj 7L = 95L && Str.get sObj 8L = 95L then
                        if (curFlags &&& 1L) <> 0L then
                            store64i(ctxAddr + propertyLookupFoundOffset3) 1L |> ignore
                            int64 (load32i(int64 (load32i(absPtr + 8L)) + QMarkers.heapBase() + 4L))
                        else
                            store64i(ctxAddr + propertyLookupFoundOffset3) 0L |> ignore
                            3L
                    else
                        let result = objGetProtoByName liveObj liveObj liveNameStr
                        if currentGlobalLiveOff <> 0L && liveObj = currentGlobalLiveOff then
                            if load64i(ctxAddr + propertyLookupFoundOffset3) = 0L then
                                dyn_prop_get liveObj liveNameStr
                            else
                                result
                        else
                            result
                else
                    let shapeIdMaybe = int64 (load32i(absPtr + 4L))
                    let isWeirdGlobalObject =
                        liveObj = currentGlobalLiveOff && currentGlobalLiveOff <> 0L && (shapeIdMaybe &&& 0xFFL) = 2L
                    if isWeirdGlobalObject then
                        let sObj = Str.open_ (int32 liveNameStr)
                        let nObj = Str.length sObj
                        if nObj = 9L && Str.get sObj 0L = 95L && Str.get sObj 1L = 95L && Str.get sObj 2L = 112L && Str.get sObj 3L = 114L && Str.get sObj 4L = 111L && Str.get sObj 5L = 116L && Str.get sObj 6L = 111L && Str.get sObj 7L = 95L && Str.get sObj 8L = 95L then
                            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                            let descHdr = shapeTableBase + (shapeIdMaybe >>> 8) * shapeDescSize
                            let curFlags = int64 (load32i(descHdr + flagsFieldOffset3))
                            if (curFlags &&& 1L) <> 0L then
                                store64i(ctxAddr + propertyLookupFoundOffset3) 1L |> ignore
                                int64 (load32i(int64 (load32i(absPtr + 8L)) + QMarkers.heapBase() + 4L))
                            else
                                store64i(ctxAddr + propertyLookupFoundOffset3) 0L |> ignore
                                3L
                        else
                            let mutable hashI = 0L
                            let mutable nameHash = ~~~0x340d631b7bdddcdaL
                            while hashI < nObj do
                                nameHash <- (nameHash ^^^ (Str.get sObj hashI)) * 0x100000001b3L
                                hashI <- hashI + 1L
                            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                            let descHdr = shapeTableBase + (shapeIdMaybe >>> 8) * shapeDescSize
                            let propCount = int64 (load32i descHdr)
                            let mutable found = -1L
                            let mutable foundFlag = 0L
                            let mutable blk = descHdr
                            let mutable bj = 0L
                            let mutable pi = 0L
                            while pi < propCount && foundFlag = 0L do
                                if bj >= maxPB then
                                    blk <- load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                                    bj <- 0L
                                let pd = blk + shapeHeaderSize + bj * propDescSize
                                if load64i pd = nameHash then
                                    let rawSI = int64 (load32i(pd + 8L))
                                    let si = rawSI &&& 0xFFFFL
                                    let propFlags = (rawSI >>> 16) &&& 0xFFL
                                    let hasAccessor = (propFlags &&& 8L) <> 0L
                                    let sv = int64 (load32i(int64 (load32i(absPtr + 8L)) + QMarkers.heapBase() + 4L + si * 4L))
                                    if sv <> 7L || hasAccessor then
                                        found <- sv
                                        foundFlag <- 1L
                                    else
                                        pi <- propCount
                                else
                                    bj <- bj + 1L
                                    pi <- pi + 1L
                            if foundFlag <> 0L then
                                store64i(ctxAddr + propertyLookupFoundOffset3) 1L |> ignore
                                found
                            else dyn_prop_get liveObj liveNameStr
                    elif heapTag = 3L then
                        objGetFunctionByName obj liveNameStr
                    else 3L  // not object/function/array
            else 3L  // not heap pointer
    @>
    defineBuiltin "obj_get_by_name" quot.Raw

let createNameSymbolTryFindByStringBuiltin (ctxAddr: int64) : Builtin =
    let nameTableBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NameTableBase"))
    let nameMapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NameMapBase"))
    let nameMapCapacityOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NameMapCapacity"))
    let nameEntrySize = int64 NameSymbols.EntrySize
    let nameEntryStringBitsOffset = int64 NameSymbols.StringBitsOffset
    let mapEntrySize = int64 NameSymbols.MapEntrySize
    let mapHashOffset = int64 NameSymbols.MapHashOffset
    let mapSymbolOffset = int64 NameSymbols.MapSymbolOffset
    let quot = <@
        fun (nameStr: int64) ->
            let normalizeHeapBits (bits: int64) =
                if bits = 0L || (bits &&& 7L) <> 0L then bits
                else
                    let mutable abs = toAbsolute (int32 bits)
                    let mutable tag = int64 (load32i abs) &&& 0xFFL
                    let mutable live = bits
                    while tag = 7L do
                        live <- int64 (load32i (abs + 4L))
                        abs <- toAbsolute (int32 live)
                        tag <- int64 (load32i abs) &&& 0xFFL
                    live
            let stringHash (bits: int64) =
                let s = Str.open_ (int32 bits)
                let len = Str.length s
                let mutable i = 0L
                let mutable h = ~~~0x340d631b7bdddcdaL
                while i < len do
                    h <- (h ^^^ (Str.get s i)) * 0x100000001b3L
                    i <- i + 1L
                h
            let stringEquals (aBits: int64) (bBits: int64) =
                if aBits = bBits then
                    true
                elif aBits = 0L || bBits = 0L then
                    false
                else
                    let a = Str.open_ (int32 aBits)
                    let b = Str.open_ (int32 bBits)
                    let len = Str.length a
                    if len <> Str.length b then
                        false
                    else
                        let mutable i = 0L
                        let mutable ok = true
                        while i < len && ok do
                            if Str.get a i <> Str.get b i then ok <- false
                            i <- i + 1L
                        ok
            let liveNameStr = normalizeHeapBits nameStr
            if liveNameStr = 0L || (liveNameStr &&& 7L) <> 0L then
                0L
            else
                let nameAbs = toAbsolute (int32 liveNameStr)
                let nameTag = int64 (load32i nameAbs) &&& 0xFFL
                if nameTag <> 1L then
                    0L
                else
                    let mapBase = load64i(ctxAddr + nameMapBaseOffset)
                    let mapCap = load64i(ctxAddr + nameMapCapacityOffset)
                    let tableBase = load64i(ctxAddr + nameTableBaseOffset)
                    if mapBase = 0L || mapCap <= 0L || tableBase = 0L then
                        0L
                    else
                        let hash = stringHash liveNameStr
                        let mask = mapCap - 1L
                        let mutable slot = (hash &&& 0x7FFFFFFFFFFFFFFFL) &&& mask
                        let mutable probes = 0L
                        let mutable result = 0L
                        let mutable keepGoing = true
                        while keepGoing && probes < mapCap do
                            let entry = mapBase + slot * mapEntrySize
                            let symbol = int64 (load32i(entry + mapSymbolOffset))
                            if symbol = 0L then
                                keepGoing <- false
                            else
                                let entryHash = load64i(entry + mapHashOffset)
                                if entryHash = hash then
                                    let symbolNameStr = int64 (load32i(tableBase + symbol * nameEntrySize + nameEntryStringBitsOffset))
                                    if stringEquals liveNameStr symbolNameStr then
                                        result <- symbol
                                        keepGoing <- false
                                slot <- (slot + 1L) &&& mask
                                probes <- probes + 1L
                        result
    @>
    defineBuiltin "name_symbol_try_find_by_string" quot.Raw

let createDynPropGetBuiltin (ctxAddr: int64) : Builtin =
    let dynPropBucketsBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("DynPropBucketsBase"))
    let dynPropBucketCapacityOffset = int64 (Marshal.OffsetOf<RuntimeContext>("DynPropBucketCapacity"))
    let dynPropEntriesBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("DynPropEntriesBase"))
    let propertyLookupFoundOffset = int64 (Marshal.OffsetOf<RuntimeContext>("PropertyLookupFound"))
    let dynEntrySize = int64 NativeDynamicPropEntrySize
    let quot = <@
        fun (obj: int64) (keyStr: int64) ->
            store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
            let normalizeHeapBits (bits: int64) =
                if bits = 0L || (bits &&& 7L) <> 0L then bits
                else
                    let mutable abs = toAbsolute (int32 bits)
                    let mutable tag = int64 (load32i abs) &&& 0xFFL
                    let mutable live = bits
                    while tag = 7L do
                        live <- int64 (load32i (abs + 4L))
                        abs <- toAbsolute (int32 live)
                        tag <- int64 (load32i abs) &&& 0xFFL
                    live
            let stringHash (bits: int64) =
                let s = Str.open_ (int32 bits)
                let len = Str.length s
                let mutable i = 0L
                let mutable h = ~~~0x340d631b7bdddcdaL
                while i < len do
                    h <- (h ^^^ (Str.get s i)) * 0x100000001b3L
                    i <- i + 1L
                h
            let stringEquals (aBits: int64) (bBits: int64) =
                if aBits = bBits then
                    true
                elif aBits = 0L || bBits = 0L then
                    false
                else
                    let a = Str.open_ (int32 aBits)
                    let b = Str.open_ (int32 bBits)
                    let len = Str.length a
                    if len <> Str.length b then
                        false
                    else
                        let mutable i = 0L
                        let mutable ok = true
                        while i < len && ok do
                            if Str.get a i <> Str.get b i then ok <- false
                            i <- i + 1L
                        ok
            let liveObj = normalizeHeapBits obj
            let liveKey = normalizeHeapBits keyStr
            if liveObj = 0L || (liveObj &&& 7L) <> 0L || liveKey = 0L || (liveKey &&& 7L) <> 0L then
                3L
            else
                let keyAbs = toAbsolute (int32 liveKey)
                if (int64 (load32i keyAbs) &&& 0xFFL) <> 1L then
                    3L
                else
                    let buckets = load64i(ctxAddr + dynPropBucketsBaseOffset)
                    let bucketCap = load64i(ctxAddr + dynPropBucketCapacityOffset)
                    let entries = load64i(ctxAddr + dynPropEntriesBaseOffset)
                    if buckets = 0L || bucketCap <= 0L || entries = 0L then
                        3L
                    else
                        let hash = stringHash liveKey
                        let bucketAddr = buckets + ((hash &&& 0x7FFFFFFFFFFFFFFFL) &&& (bucketCap - 1L)) * 8L
                        let mutable idx1 = load64i bucketAddr
                        let mutable result = 3L
                        let mutable keepGoing = true
                        while idx1 <> 0L && keepGoing do
                            let entry = entries + (idx1 - 1L) * dynEntrySize
                            if load64i entry = hash then
                                let storedObj0 = load64i(entry + 8L)
                                let storedObj = normalizeHeapBits storedObj0
                                if storedObj <> storedObj0 then store64i(entry + 8L) storedObj |> ignore
                                if storedObj = liveObj then
                                    let storedKey0 = load64i(entry + 16L)
                                    let storedKey = normalizeHeapBits storedKey0
                                    if storedKey <> storedKey0 then store64i(entry + 16L) storedKey |> ignore
                                    if stringEquals liveKey storedKey then
                                        let value0 = load64i(entry + 24L)
                                        let value = normalizeHeapBits value0
                                        if value <> value0 then store64i(entry + 24L) value |> ignore
                                        if value <> 7L then
                                            result <- value
                                            store64i(ctxAddr + propertyLookupFoundOffset) 1L |> ignore
                                        keepGoing <- false
                            if keepGoing then idx1 <- load64i(entry + 32L)
                        result
    @>
    defineBuiltin "dyn_prop_get" quot.Raw

let createDynPropSetDirectBuiltin (ctxAddr: int64) : Builtin =
    let dynPropBucketsBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("DynPropBucketsBase"))
    let dynPropBucketCapacityOffset = int64 (Marshal.OffsetOf<RuntimeContext>("DynPropBucketCapacity"))
    let dynPropEntriesBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("DynPropEntriesBase"))
    let dynPropEntryCapacityOffset = int64 (Marshal.OffsetOf<RuntimeContext>("DynPropEntryCapacity"))
    let dynPropCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("DynPropCount"))
    let dynEntrySize = int64 NativeDynamicPropEntrySize
    let quot = <@
        fun (obj: int64) (keyStr: int64) (value: int64) ->
            let normalizeHeapBits (bits: int64) =
                if bits = 0L || (bits &&& 7L) <> 0L then bits
                else
                    let mutable abs = toAbsolute (int32 bits)
                    let mutable tag = int64 (load32i abs) &&& 0xFFL
                    let mutable live = bits
                    while tag = 7L do
                        live <- int64 (load32i (abs + 4L))
                        abs <- toAbsolute (int32 live)
                        tag <- int64 (load32i abs) &&& 0xFFL
                    live
            let stringHash (bits: int64) =
                let s = Str.open_ (int32 bits)
                let len = Str.length s
                let mutable i = 0L
                let mutable h = ~~~0x340d631b7bdddcdaL
                while i < len do
                    h <- (h ^^^ (Str.get s i)) * 0x100000001b3L
                    i <- i + 1L
                h
            let stringEquals (aBits: int64) (bBits: int64) =
                if aBits = bBits then
                    true
                elif aBits = 0L || bBits = 0L then
                    false
                else
                    let a = Str.open_ (int32 aBits)
                    let b = Str.open_ (int32 bBits)
                    let len = Str.length a
                    if len <> Str.length b then
                        false
                    else
                        let mutable i = 0L
                        let mutable ok = true
                        while i < len && ok do
                            if Str.get a i <> Str.get b i then ok <- false
                            i <- i + 1L
                        ok
            let liveObj = normalizeHeapBits obj
            let liveKey = normalizeHeapBits keyStr
            let liveValue = normalizeHeapBits value
            if liveObj = 0L || (liveObj &&& 7L) <> 0L || liveKey = 0L || (liveKey &&& 7L) <> 0L then
                liveValue
            else
                let keyAbs = toAbsolute (int32 liveKey)
                if (int64 (load32i keyAbs) &&& 0xFFL) <> 1L then
                    liveValue
                else
                    let buckets = load64i(ctxAddr + dynPropBucketsBaseOffset)
                    let bucketCap = load64i(ctxAddr + dynPropBucketCapacityOffset)
                    let entries = load64i(ctxAddr + dynPropEntriesBaseOffset)
                    let entryCap = load64i(ctxAddr + dynPropEntryCapacityOffset)
                    if buckets = 0L || bucketCap <= 0L || entries = 0L then
                        liveValue
                    else
                        let hash = stringHash liveKey
                        let bucketAddr = buckets + ((hash &&& 0x7FFFFFFFFFFFFFFFL) &&& (bucketCap - 1L)) * 8L
                        let mutable idx1 = load64i bucketAddr
                        let mutable found = 0L
                        let mutable keepGoing = true
                        while idx1 <> 0L && keepGoing do
                            let entry = entries + (idx1 - 1L) * dynEntrySize
                            if load64i entry = hash then
                                let storedObj0 = load64i(entry + 8L)
                                let storedObj = normalizeHeapBits storedObj0
                                if storedObj <> storedObj0 then store64i(entry + 8L) storedObj |> ignore
                                if storedObj = liveObj then
                                    let storedKey0 = load64i(entry + 16L)
                                    let storedKey = normalizeHeapBits storedKey0
                                    if storedKey <> storedKey0 then store64i(entry + 16L) storedKey |> ignore
                                    if stringEquals liveKey storedKey then
                                        store64i(entry + 24L) liveValue |> ignore
                                        found <- 1L
                                        keepGoing <- false
                            if keepGoing then idx1 <- load64i(entry + 32L)
                        if found = 1L then
                            liveValue
                        else
                            let count = load64i(ctxAddr + dynPropCountOffset)
                            if count >= entryCap then
                                liveValue
                            else
                                let entry = entries + count * dynEntrySize
                                let oldHead = load64i bucketAddr
                                store64i entry hash |> ignore
                                store64i(entry + 8L) liveObj |> ignore
                                store64i(entry + 16L) liveKey |> ignore
                                store64i(entry + 24L) liveValue |> ignore
                                store64i(entry + 32L) oldHead |> ignore
                                store64i bucketAddr (count + 1L) |> ignore
                                store64i(ctxAddr + dynPropCountOffset) (count + 1L) |> ignore
                                liveValue
    @>
    defineBuiltin "dyn_prop_set_direct" quot.Raw

let createDynPropSetBuiltin (ctxAddr: int64) : Builtin =
    let dynPropBucketsBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("DynPropBucketsBase"))
    let dynPropBucketCapacityOffset = int64 (Marshal.OffsetOf<RuntimeContext>("DynPropBucketCapacity"))
    let dynPropEntriesBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("DynPropEntriesBase"))
    let dynPropEntryCapacityOffset = int64 (Marshal.OffsetOf<RuntimeContext>("DynPropEntryCapacity"))
    let dynPropCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("DynPropCount"))
    let dynEntrySize = int64 NativeDynamicPropEntrySize
    let quot = <@
        fun (obj: int64) (keyStr: int64) (value: int64) ->
            let normalizeHeapBits (bits: int64) =
                if bits = 0L || (bits &&& 7L) <> 0L then bits
                else
                    let mutable abs = toAbsolute (int32 bits)
                    let mutable tag = int64 (load32i abs) &&& 0xFFL
                    let mutable live = bits
                    while tag = 7L do
                        live <- int64 (load32i (abs + 4L))
                        abs <- toAbsolute (int32 live)
                        tag <- int64 (load32i abs) &&& 0xFFL
                    live
            let stringHash (bits: int64) =
                let s = Str.open_ (int32 bits)
                let len = Str.length s
                let mutable i = 0L
                let mutable h = ~~~0x340d631b7bdddcdaL
                while i < len do
                    h <- (h ^^^ (Str.get s i)) * 0x100000001b3L
                    i <- i + 1L
                h
            let stringEquals (aBits: int64) (bBits: int64) =
                if aBits = bBits then
                    true
                elif aBits = 0L || bBits = 0L then
                    false
                else
                    let a = Str.open_ (int32 aBits)
                    let b = Str.open_ (int32 bBits)
                    let len = Str.length a
                    if len <> Str.length b then
                        false
                    else
                        let mutable i = 0L
                        let mutable ok = true
                        while i < len && ok do
                            if Str.get a i <> Str.get b i then ok <- false
                            i <- i + 1L
                        ok
            let liveObj = normalizeHeapBits obj
            let liveKey = normalizeHeapBits keyStr
            let liveValue = normalizeHeapBits value
            if liveObj = 0L || (liveObj &&& 7L) <> 0L || liveKey = 0L || (liveKey &&& 7L) <> 0L then
                liveValue
            else
                let keyAbs = toAbsolute (int32 liveKey)
                if (int64 (load32i keyAbs) &&& 0xFFL) <> 1L then
                    liveValue
                else
                    let buckets = load64i(ctxAddr + dynPropBucketsBaseOffset)
                    let bucketCap = load64i(ctxAddr + dynPropBucketCapacityOffset)
                    let entries = load64i(ctxAddr + dynPropEntriesBaseOffset)
                    let entryCap = load64i(ctxAddr + dynPropEntryCapacityOffset)
                    if buckets = 0L || bucketCap <= 0L || entries = 0L then
                        objSetNamedObjectProp liveObj liveKey liveValue
                    else
                        let hash = stringHash liveKey
                        let bucketAddr = buckets + ((hash &&& 0x7FFFFFFFFFFFFFFFL) &&& (bucketCap - 1L)) * 8L
                        let mutable idx1 = load64i bucketAddr
                        let mutable found = 0L
                        let mutable keepGoing = true
                        while idx1 <> 0L && keepGoing do
                            let entry = entries + (idx1 - 1L) * dynEntrySize
                            if load64i entry = hash then
                                let storedObj0 = load64i(entry + 8L)
                                let storedObj = normalizeHeapBits storedObj0
                                if storedObj <> storedObj0 then store64i(entry + 8L) storedObj |> ignore
                                if storedObj = liveObj then
                                    let storedKey0 = load64i(entry + 16L)
                                    let storedKey = normalizeHeapBits storedKey0
                                    if storedKey <> storedKey0 then store64i(entry + 16L) storedKey |> ignore
                                    if stringEquals liveKey storedKey then
                                        store64i(entry + 24L) liveValue |> ignore
                                        found <- 1L
                                        keepGoing <- false
                            if keepGoing then idx1 <- load64i(entry + 32L)
                        if found = 1L then
                            liveValue
                        else
                            let count = load64i(ctxAddr + dynPropCountOffset)
                            if count >= entryCap then
                                objSetNamedObjectProp liveObj liveKey liveValue
                            else
                                let entry = entries + count * dynEntrySize
                                let oldHead = load64i bucketAddr
                                store64i entry hash |> ignore
                                store64i(entry + 8L) liveObj |> ignore
                                store64i(entry + 16L) liveKey |> ignore
                                store64i(entry + 24L) liveValue |> ignore
                                store64i(entry + 32L) oldHead |> ignore
                                store64i bucketAddr (count + 1L) |> ignore
                                store64i(ctxAddr + dynPropCountOffset) (count + 1L) |> ignore
                                liveValue
    @>
    defineBuiltin "dyn_prop_set" quot.Raw

let createHiddenSlotGetBuiltin (ctxAddr: int64) : Builtin =
    let _ = ctxAddr
    let quot = <@
        fun (obj: int64) (slotId: int64) ->
            let normalizeHeapBits (bits: int64) =
                if bits = 0L || (bits &&& 7L) <> 0L then bits
                else
                    let mutable live = bits
                    let mutable hdr = heapPtr<JsObjectHeader> live
                    let mutable tag = int64 (JsObject.packed hdr &&& 0xFF)
                    while tag = 7L do
                        live <- int64 (JsObject.shapeId hdr)
                        hdr <- heapPtr<JsObjectHeader> live
                        tag <- int64 (JsObject.packed hdr &&& 0xFF)
                    live
            let hiddenSlotObject (bits: int64) =
                if bits = 0L || (bits &&& 7L) <> 0L then
                    0L
                else
                    let hdr = heapPtr<JsObjectHeader> bits
                    let tag = int64 (JsObject.packed hdr &&& 0xFF)
                    if tag = 2L then
                        bits
                    elif tag = 3L then
                        let fnHdr = heapPtr<JsFunctionHeader> bits
                        let companionSlot = fnHdr .*-> fun f -> f.Companion
                        let companion0 = int64 (companionSlot |> deref)
                        let companion = normalizeHeapBits companion0
                        if companion <> companion0 then
                            companionSlot *<- int32 companion
                        if companion = 0L || (companion &&& 7L) <> 0L then
                            0L
                        else
                            let companionHdr = heapPtr<JsObjectHeader> companion
                            let companionTag = int64 (JsObject.packed companionHdr &&& 0xFF)
                            if companionTag = 2L then companion else 0L
                    else
                        0L
            let hiddenShapeSlotIndex (shapeId: int64) (targetSlotId: int64) =
                let shapeCount = hiddenShapeCountPtr() |> deref
                let mutable cur = shapeId
                let mutable found = -1L
                while found < 0L && cur <> 0L && cur <> HiddenShapeLayout.EmptyShapeId && ((cur >>> 8) < shapeCount) do
                    let entry = hiddenShapeEntry cur
                    let entrySlot = (entry .*-> fun e -> e.SlotId) |> deref
                    if entrySlot = targetSlotId then
                        found <- (entry .*-> fun e -> e.DenseIndex) |> deref
                    else
                        cur <- (entry .*-> fun e -> e.ParentShapeId) |> deref
                found
            let liveObj = hiddenSlotObject (normalizeHeapBits obj)
            if slotId <= 0L || liveObj = 0L then
                3L
            else
                let objHdr = heapPtr<JsObjectHeader> liveObj
                let hiddenRefSlot = JsObject.hiddenStorageSlot objHdr
                let hiddenRef0 = int64 ((hiddenRefSlot .*-> fun slot -> slot.Value) |> deref)
                let hiddenRef = normalizeHeapBits hiddenRef0
                if hiddenRef <> hiddenRef0 then
                    (hiddenRefSlot .*-> fun slot -> slot.Value) *<- int32 hiddenRef
                if hiddenRef = 0L || (hiddenRef &&& 7L) <> 0L then
                    3L
                else
                    let storageHdr = heapPtr<JsObjectHeader> hiddenRef
                    let storageTag = int64 (JsObject.packed storageHdr &&& 0xFF)
                    if storageTag <> 2L then
                        3L
                    else
                        let denseIndex = hiddenShapeSlotIndex (int64 (JsObject.shapeId storageHdr)) slotId
                        if denseIndex < 0L || denseIndex >= JsObject.publicSlotCapacity storageHdr then
                            3L
                        else
                            let valueSlot = JsObject.slotPtr storageHdr denseIndex
                            let value0 = int64 ((valueSlot .*-> fun slot -> slot.Value) |> deref)
                            let value = normalizeHeapBits value0
                            if value <> value0 then
                                (valueSlot .*-> fun slot -> slot.Value) *<- int32 value
                            value
    @>
    defineLowLevelBuiltin "hidden_slot_get" quot.Raw

let createHiddenSlotGetIcBuiltin (ctxAddr: int64) : Builtin =
    let _ = ctxAddr
    let quot = <@
        fun (obj: int64) (slotId: int64) (cacheIndex: int64) ->
            let normalizeHeapBits (bits: int64) =
                if bits = 0L || (bits &&& 7L) <> 0L then bits
                else
                    let mutable live = bits
                    let mutable hdr = heapPtr<JsObjectHeader> live
                    let mutable tag = int64 (JsObject.packed hdr &&& 0xFF)
                    while tag = 7L do
                        live <- int64 (JsObject.shapeId hdr)
                        hdr <- heapPtr<JsObjectHeader> live
                        tag <- int64 (JsObject.packed hdr &&& 0xFF)
                    live
            let hiddenSlotObject (bits: int64) =
                if bits = 0L || (bits &&& 7L) <> 0L then
                    0L
                else
                    let hdr = heapPtr<JsObjectHeader> bits
                    let tag = int64 (JsObject.packed hdr &&& 0xFF)
                    if tag = 2L then
                        bits
                    elif tag = 3L then
                        let fnHdr = heapPtr<JsFunctionHeader> bits
                        let companionSlot = fnHdr .*-> fun f -> f.Companion
                        let companion0 = int64 (companionSlot |> deref)
                        let companion = normalizeHeapBits companion0
                        if companion <> companion0 then
                            companionSlot *<- int32 companion
                        if companion = 0L || (companion &&& 7L) <> 0L then
                            0L
                        else
                            let companionHdr = heapPtr<JsObjectHeader> companion
                            let companionTag = int64 (JsObject.packed companionHdr &&& 0xFF)
                            if companionTag = 2L then companion else 0L
                    else
                        0L
            let hiddenShapeSlotIndex (shapeId: int64) (targetSlotId: int64) =
                let shapeCount = hiddenShapeCountPtr() |> deref
                let mutable cur = shapeId
                let mutable found = -1L
                while found < 0L && cur <> 0L && cur <> HiddenShapeLayout.EmptyShapeId && ((cur >>> 8) < shapeCount) do
                    let entry = hiddenShapeEntry cur
                    let entrySlot = (entry .*-> fun e -> e.SlotId) |> deref
                    if entrySlot = targetSlotId then
                        found <- (entry .*-> fun e -> e.DenseIndex) |> deref
                    else
                        cur <- (entry .*-> fun e -> e.ParentShapeId) |> deref
                found
            let readHiddenValue (storageHdr: Ptr<JsObjectHeader>) (denseIndex: int64) =
                if denseIndex < 0L || denseIndex >= JsObject.publicSlotCapacity storageHdr then
                    3L
                else
                    let valueSlot = JsObject.slotPtr storageHdr denseIndex
                    let value0 = int64 ((valueSlot .*-> fun slot -> slot.Value) |> deref)
                    let value = normalizeHeapBits value0
                    if value <> value0 then
                        (valueSlot .*-> fun slot -> slot.Value) *<- int32 value
                    value
            let readByShape (storageHdr: Ptr<JsObjectHeader>) (shapeId: int64) =
                readHiddenValue storageHdr (hiddenShapeSlotIndex shapeId slotId)
            let liveObj = hiddenSlotObject (normalizeHeapBits obj)
            if slotId <= 0L || liveObj = 0L then
                3L
            else
                let objHdr = heapPtr<JsObjectHeader> liveObj
                let hiddenRefSlot = JsObject.hiddenStorageSlot objHdr
                let hiddenRef0 = int64 ((hiddenRefSlot .*-> fun slot -> slot.Value) |> deref)
                let hiddenRef = normalizeHeapBits hiddenRef0
                if hiddenRef <> hiddenRef0 then
                    (hiddenRefSlot .*-> fun slot -> slot.Value) *<- int32 hiddenRef
                if hiddenRef = 0L || (hiddenRef &&& 7L) <> 0L then
                    3L
                else
                    let storageHdr = heapPtr<JsObjectHeader> hiddenRef
                    let storageTag = int64 (JsObject.packed storageHdr &&& 0xFF)
                    if storageTag <> 2L then
                        3L
                    else
                        let shapeId = int64 (JsObject.shapeId storageHdr)
                        if cacheIndex < 0L || cacheIndex >= hiddenSlotICEntryCapacity() then
                            readByShape storageHdr shapeId
                        else
                            let cacheEntry = hiddenSlotICEntry cacheIndex
                            let cachedShapeId = (cacheEntry .*-> fun e -> e.CachedShapeId) |> deref
                            let cachedSlotId = (cacheEntry .*-> fun e -> e.SlotId) |> deref
                            if cachedShapeId = shapeId && cachedSlotId = slotId then
                                readHiddenValue storageHdr ((cacheEntry .*-> fun e -> e.DenseIndex) |> deref)
                            else
                                let denseIndex = hiddenShapeSlotIndex shapeId slotId
                                if denseIndex < 0L || denseIndex >= JsObject.publicSlotCapacity storageHdr then
                                    3L
                                else
                                    (cacheEntry .*-> fun e -> e.SlotId) *<- slotId
                                    (cacheEntry .*-> fun e -> e.DenseIndex) *<- denseIndex
                                    (cacheEntry .*-> fun e -> e.CachedShapeId) *<- shapeId
                                    readHiddenValue storageHdr denseIndex
    @>
    defineLowLevelBuiltin "hidden_slot_get_ic" quot.Raw

let createHiddenSlotSetBuiltin (ctxAddr: int64) : Builtin =
    let _ = ctxAddr
    let quot = <@
        fun (obj: int64) (slotId: int64) (value: int64) ->
            let normalizeHeapBits (bits: int64) =
                if bits = 0L || (bits &&& 7L) <> 0L then bits
                else
                    let mutable live = bits
                    let mutable hdr = heapPtr<JsObjectHeader> live
                    let mutable tag = int64 (JsObject.packed hdr &&& 0xFF)
                    while tag = 7L do
                        live <- int64 (JsObject.shapeId hdr)
                        hdr <- heapPtr<JsObjectHeader> live
                        tag <- int64 (JsObject.packed hdr &&& 0xFF)
                    live
            let hiddenSlotSetObject (bits: int64) =
                if bits = 0L || (bits &&& 7L) <> 0L then
                    0L
                else
                    let hdr = heapPtr<JsObjectHeader> bits
                    let tag = int64 (JsObject.packed hdr &&& 0xFF)
                    if tag = 2L then
                        bits
                    elif tag = 3L then
                        let fnHdr = heapPtr<JsFunctionHeader> bits
                        let companionSlot = fnHdr .*-> fun f -> f.Companion
                        let companion0 = int64 (companionSlot |> deref)
                        let companion = normalizeHeapBits companion0
                        if companion <> companion0 then
                            companionSlot *<- int32 companion
                        let companionOk =
                            if companion = 0L || (companion &&& 7L) <> 0L then
                                false
                            else
                                let companionHdr = heapPtr<JsObjectHeader> companion
                                let companionTag = int64 (JsObject.packed companionHdr &&& 0xFF)
                                companionTag = 2L
                        if companionOk then
                            companion
                        else
                            let created0 = obj_create 2L
                            let created = normalizeHeapBits created0
                            if created = 0L || (created &&& 7L) <> 0L then
                                0L
                            else
                                let liveFn = normalizeHeapBits bits
                                let fnHdrNow = heapPtr<JsFunctionHeader> liveFn
                                let companionSlotNow = fnHdrNow .*-> fun f -> f.Companion
                                writeBarrier fnHdrNow created
                                companionSlotNow *<- int32 created
                                created
                    else
                        0L
            let hiddenShapeSlotIndex (shapeId: int64) (targetSlotId: int64) =
                let shapeCount = hiddenShapeCountPtr() |> deref
                let mutable cur = shapeId
                let mutable found = -1L
                while found < 0L && cur <> 0L && cur <> HiddenShapeLayout.EmptyShapeId && ((cur >>> 8) < shapeCount) do
                    let entry = hiddenShapeEntry cur
                    let entrySlot = (entry .*-> fun e -> e.SlotId) |> deref
                    if entrySlot = targetSlotId then
                        found <- (entry .*-> fun e -> e.DenseIndex) |> deref
                    else
                        cur <- (entry .*-> fun e -> e.ParentShapeId) |> deref
                found
            let hiddenShapeSlotCount (shapeId: int64) =
                if shapeId = 0L || shapeId = HiddenShapeLayout.EmptyShapeId then
                    0L
                else
                    let shapeCount = hiddenShapeCountPtr() |> deref
                    if (shapeId >>> 8) >= shapeCount then
                        0L
                    else
                        let entry = hiddenShapeEntry shapeId
                        (entry .*-> fun e -> e.SlotCount) |> deref
            let hiddenShapeTransition (parentShapeId: int64) (targetSlotId: int64) =
                let shapeCountPtr = hiddenShapeCountPtr()
                let transitionCountPtr = hiddenShapeTransitionCountPtr()
                let shapeCount = shapeCountPtr |> deref
                let parentKnown =
                    parentShapeId = HiddenShapeLayout.EmptyShapeId
                    || (parentShapeId <> 0L && ((parentShapeId >>> 8) < shapeCount))
                if not parentKnown then
                    0L
                else
                    let hash =
                        ((parentShapeId >>> 8) * 1099511628211L)
                        ^^^ (targetSlotId * 1402946736689701973L)
                    let bucket = hiddenShapeTransitionBucket hash
                    let mutable transitionIndex = (bucket .*-> fun b -> b.Head) |> deref
                    let mutable foundChild = 0L
                    while foundChild = 0L && transitionIndex <> 0L do
                        let transition = hiddenShapeTransitionEntry (transitionIndex - 1L)
                        let entryHash = (transition .*-> fun t -> t.Hash) |> deref
                        let entryParent = (transition .*-> fun t -> t.ParentShapeId) |> deref
                        let entrySlot = (transition .*-> fun t -> t.SlotId) |> deref
                        if entryHash = hash && entryParent = parentShapeId && entrySlot = targetSlotId then
                            foundChild <- (transition .*-> fun t -> t.ChildShapeId) |> deref
                        else
                            transitionIndex <- (transition .*-> fun t -> t.Next) |> deref
                    if foundChild <> 0L then
                        foundChild
                    else
                        let transitionCount = transitionCountPtr |> deref
                        if shapeCount >= hiddenShapeEntryCapacity()
                           || transitionCount >= hiddenShapeTransitionEntryCapacity() then
                            0L
                        else
                            let parentSlotCount = hiddenShapeSlotCount parentShapeId
                            let childShapeId =
                                (shapeCount <<< HiddenShapeLayout.ShapeIdShift)
                                ||| HiddenShapeLayout.ShapeIdTag
                            let shapeEntry = hiddenShapeEntry childShapeId
                            (shapeEntry .*-> fun e -> e.ParentShapeId) *<- parentShapeId
                            (shapeEntry .*-> fun e -> e.SlotId) *<- targetSlotId
                            (shapeEntry .*-> fun e -> e.DenseIndex) *<- parentSlotCount
                            (shapeEntry .*-> fun e -> e.SlotCount) *<- (parentSlotCount + 1L)
                            shapeCountPtr *<- (shapeCount + 1L)

                            let oldHead = (bucket .*-> fun b -> b.Head) |> deref
                            let transition = hiddenShapeTransitionEntry transitionCount
                            (transition .*-> fun t -> t.Hash) *<- hash
                            (transition .*-> fun t -> t.ParentShapeId) *<- parentShapeId
                            (transition .*-> fun t -> t.SlotId) *<- targetSlotId
                            (transition .*-> fun t -> t.ChildShapeId) *<- childShapeId
                            (transition .*-> fun t -> t.Next) *<- oldHead
                            transitionCountPtr *<- (transitionCount + 1L)
                            (bucket .*-> fun b -> b.Head) *<- (transitionCount + 1L)
                            childShapeId
            let liveValue = normalizeHeapBits value
            let liveObj = hiddenSlotSetObject (normalizeHeapBits obj)
            if slotId <= 0L || liveObj = 0L then
                liveValue
            else
                let objHdr = heapPtr<JsObjectHeader> liveObj
                let hiddenRefSlot = JsObject.hiddenStorageSlot objHdr
                let hiddenRef0 = int64 ((hiddenRefSlot .*-> fun slot -> slot.Value) |> deref)
                let hiddenRefLive = normalizeHeapBits hiddenRef0
                let mutable hiddenRef = hiddenRefLive
                if hiddenRef <> hiddenRef0 then
                    (hiddenRefSlot .*-> fun slot -> slot.Value) *<- int32 hiddenRef
                let needsStorage =
                    if hiddenRef = 0L || (hiddenRef &&& 7L) <> 0L then
                        true
                    else
                        let storageHdr = heapPtr<JsObjectHeader> hiddenRef
                        let storageTag = int64 (JsObject.packed storageHdr &&& 0xFF)
                        storageTag <> 2L
                if needsStorage then
                    hiddenRef <- obj_create 2L
                    let hiddenRefNow = normalizeHeapBits hiddenRef
                    writeBarrier objHdr hiddenRefNow
                    (hiddenRefSlot .*-> fun slot -> slot.Value) *<- int32 hiddenRefNow
                    hiddenRef <- hiddenRefNow
                let storageHdr = heapPtr<JsObjectHeader> hiddenRef
                if int64 (JsObject.packed storageHdr &&& 0xFF) = 2L then
                    let mutable shapeId = int64 (JsObject.shapeId storageHdr)
                    if needsStorage then
                        shapeId <- HiddenShapeLayout.EmptyShapeId
                        (storageHdr .*-> fun h -> h.ShapeId) *<- int32 HiddenShapeLayout.EmptyShapeId
                    let mutable denseIndex = hiddenShapeSlotIndex shapeId slotId
                    if denseIndex < 0L then
                        let slotCount = hiddenShapeSlotCount shapeId
                        if slotCount < JsObject.publicSlotCapacity storageHdr then
                            let childShapeId = hiddenShapeTransition shapeId slotId
                            if childShapeId <> 0L then
                                let childEntry = hiddenShapeEntry childShapeId
                                denseIndex <- (childEntry .*-> fun e -> e.DenseIndex) |> deref
                                (storageHdr .*-> fun h -> h.ShapeId) *<- int32 childShapeId
                    if denseIndex >= 0L && denseIndex < JsObject.publicSlotCapacity storageHdr then
                        let valueSlot = JsObject.slotPtr storageHdr denseIndex
                        writeBarrier storageHdr liveValue
                        (valueSlot .*-> fun slot -> slot.Value) *<- int32 liveValue
                    liveValue
                else
                    liveValue
    @>
    defineBuiltin "hidden_slot_set" quot.Raw

let createPromiseGetStateAnyBuiltin () : Builtin =
    let promiseStateSlot = Js.QuoteLang.JsHeap.HiddenSlot.promiseState
    let quot = <@
        fun (promise: int64) ->
            let normalizeHeapBits (bits: int64) =
                if bits = 0L || (bits &&& 7L) <> 0L then bits
                else
                    let mutable live = bits
                    let mutable hdr = heapPtr<JsObjectHeader> live
                    let mutable tag = int64 (JsObject.packed hdr &&& 0xFF)
                    while tag = 7L do
                        live <- int64 (JsObject.shapeId hdr)
                        hdr <- heapPtr<JsObjectHeader> live
                        tag <- int64 (JsObject.packed hdr &&& 0xFF)
                    live
            let livePromise = normalizeHeapBits promise
            let rawState =
                if (livePromise &&& 7L) = 0L && livePromise <> 0L then
                    let promiseHdr = heapPtr<JsObjectHeader> livePromise
                    let packed = int64 (JsObject.packed promiseHdr)
                    let heapTag = packed &&& 0xFFL
                    let slotCount = packed >>> 16
                    let markerSlot = JsObject.slotPtr promiseHdr 6L
                    let marker = int64 ((markerSlot .*-> fun slot -> slot.Value) |> deref)
                    if heapTag = 2L && slotCount >= 8L && marker = int64 Js.Runtime.Promise.PromiseMarkerVal then
                        let stateSlot = JsObject.slotPtr promiseHdr 0L
                        let state = int64 ((stateSlot .*-> fun slot -> slot.Value) |> deref)
                        if (state &&& 7L) = 1L then state >>> 3 else state
                    else
                        -1L
                else
                    -1L
            let result =
                if rawState >= 0L then
                    rawState
                else
                    let hiddenState = hidden_slot_get livePromise promiseStateSlot
                    if (hiddenState &&& 7L) = 1L then
                        let browserState = hiddenState >>> 3
                        if browserState = 0L then int64 Js.Runtime.Promise.StatePending
                        elif browserState = 1L then int64 Js.Runtime.Promise.StateResolved
                        elif browserState = 2L then int64 Js.Runtime.Promise.StateRejected
                        else int64 Js.Runtime.Promise.StateResolved
                    else
                        int64 Js.Runtime.Promise.StateResolved
            result
    @>
    defineLowLevelBuiltin "promise_get_state_any" quot.Raw

let createPromiseGetValueAnyBuiltin () : Builtin =
    let promiseValueSlot = Js.QuoteLang.JsHeap.HiddenSlot.promiseValue
    let quot = <@
        fun (promise: int64) ->
            let normalizeHeapBits (bits: int64) =
                if bits = 0L || (bits &&& 7L) <> 0L then bits
                else
                    let mutable live = bits
                    let mutable hdr = heapPtr<JsObjectHeader> live
                    let mutable tag = int64 (JsObject.packed hdr &&& 0xFF)
                    while tag = 7L do
                        live <- int64 (JsObject.shapeId hdr)
                        hdr <- heapPtr<JsObjectHeader> live
                        tag <- int64 (JsObject.packed hdr &&& 0xFF)
                    live
            let livePromise = normalizeHeapBits promise
            let result =
                if (livePromise &&& 7L) = 0L && livePromise <> 0L then
                    let promiseHdr = heapPtr<JsObjectHeader> livePromise
                    let packed = int64 (JsObject.packed promiseHdr)
                    let heapTag = packed &&& 0xFFL
                    let slotCount = packed >>> 16
                    let markerSlot = JsObject.slotPtr promiseHdr 6L
                    let marker = int64 ((markerSlot .*-> fun slot -> slot.Value) |> deref)
                    if heapTag = 2L && slotCount >= 8L && marker = int64 Js.Runtime.Promise.PromiseMarkerVal then
                        let valueSlot = JsObject.slotPtr promiseHdr 1L
                        int64 ((valueSlot .*-> fun slot -> slot.Value) |> deref)
                    else
                        let hiddenValue = hidden_slot_get livePromise promiseValueSlot
                        if hiddenValue <> int64 jsUndefined then hiddenValue else promise
                else
                    promise
            result
    @>
    defineLowLevelBuiltin "promise_get_value_any" quot.Raw

let createPromiseSettleAnyBuiltin (ctxAddr: int64) (builtinName: string) (rawState: int64) (browserState: int64) : Builtin =
    let promiseStateSlot = Js.QuoteLang.JsHeap.HiddenSlot.promiseState
    let promiseValueSlot = Js.QuoteLang.JsHeap.HiddenSlot.promiseValue
    let promiseHandlersSlot = Js.QuoteLang.JsHeap.HiddenSlot.promiseHandlers
    let reactionQueueContextOffset =
        Js.IR.RuntimeContextLayout.RuntimeContextHeapSlotsBase
        + Js.QuoteLang.JsHeap.RuntimeContextSlot.promiseReactionQueue * 8L
    let reactionDrainContextOffset =
        Js.IR.RuntimeContextLayout.RuntimeContextHeapSlotsBase
        + Js.QuoteLang.JsHeap.RuntimeContextSlot.promiseReactionDrain * 8L
    let globalThisOffset = int64 (Marshal.OffsetOf<RuntimeContext>("GlobalThis"))
    let promiseRootOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot0"))
    let valueRootOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot1"))
    let handlersRootOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot2"))
    let queueRootOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot3"))
    let reactionRootOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot4"))
    let drainRootOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot5"))
    let quot = <@
        fun (promise: int64) (value: int64) ->
            let normalizeHeapBits (bits: int64) =
                if bits = 0L || (bits &&& 7L) <> 0L then bits
                else
                    let mutable live = bits
                    let mutable hdr = heapPtr<JsObjectHeader> live
                    let mutable tag = int64 (JsObject.packed hdr &&& 0xFF)
                    while tag = 7L do
                        live <- int64 (JsObject.shapeId hdr)
                        hdr <- heapPtr<JsObjectHeader> live
                        tag <- int64 (JsObject.packed hdr &&& 0xFF)
                    live

            let promiseRoot = ctxAddr + promiseRootOffset
            let valueRoot = ctxAddr + valueRootOffset
            let handlersRoot = ctxAddr + handlersRootOffset
            let queueRoot = ctxAddr + queueRootOffset
            let reactionRoot = ctxAddr + reactionRootOffset
            let drainRoot = ctxAddr + drainRootOffset
            store64i promiseRoot (normalizeHeapBits promise) |> ignore
            store64i valueRoot (normalizeHeapBits value) |> ignore
            store64i handlersRoot 0L |> ignore
            store64i queueRoot 0L |> ignore
            store64i reactionRoot 0L |> ignore
            store64i drainRoot 0L |> ignore

            let enqueueClosure (closure: int64) =
                let nodeAbs = Arr.create NodeSlots.Count
                Arr.set nodeAbs NodeSlots.Callback (int32 closure)
                Arr.set nodeAbs NodeSlots.Args 0
                Arr.set nodeAbs NodeSlots.Next 0
                let node = Arr.finish nodeAbs
                let ctx = contextBase()
                let tailNode = load64i (ctx + QueueOffsets.Tail)
                if tailNode = 0L then
                    store64i (ctx + QueueOffsets.Head) (int64 node) |> ignore
                    store64i (ctx + QueueOffsets.Tail) (int64 node) |> ignore
                else
                    Arr.set (Arr.open_ (int32 tailNode)) NodeSlots.Next node
                    store64i (ctx + QueueOffsets.Tail) (int64 node) |> ignore

            let enqueueContinuation (state: int64) (settledValue: int64) =
                let argsAbs = Arr.create 2L
                Arr.set argsAbs 0L (mkSmi (int32 state))
                Arr.set argsAbs 1L (int32 settledValue)
                let argsArray = int64 (Arr.finish argsAbs)
                let livePromise = load64i promiseRoot
                let promiseHdr = heapPtr<JsObjectHeader> livePromise
                let contSlot = JsObject.slotPtr promiseHdr 2L
                let cont = int64 ((contSlot .*-> fun slot -> slot.Value) |> deref)
                let nodeAbs = Arr.create NodeSlots.Count
                Arr.set nodeAbs NodeSlots.Callback (int32 cont)
                Arr.set nodeAbs NodeSlots.Args (int32 argsArray)
                Arr.set nodeAbs NodeSlots.Next 0
                let node = Arr.finish nodeAbs
                let ctx = contextBase()
                let tailNode = load64i (ctx + QueueOffsets.Tail)
                if tailNode = 0L then
                    store64i (ctx + QueueOffsets.Head) (int64 node) |> ignore
                    store64i (ctx + QueueOffsets.Tail) (int64 node) |> ignore
                else
                    Arr.set (Arr.open_ (int32 tailNode)) NodeSlots.Next node
                    store64i (ctx + QueueOffsets.Tail) (int64 node) |> ignore

            let liveGlobalThis () =
                let mutable globalThis = int64 (load32i(ctxAddr + globalThisOffset))
                if globalThis <> 0L && (globalThis &&& 7L) = 0L then
                    let hb = QMarkers.heapBase()
                    let mutable globalAbs = globalThis + hb
                    let mutable globalTag = int64 (load32i globalAbs) &&& 0xFFL
                    while globalTag = 7L do
                        globalThis <- int64 (load32i(globalAbs + 4L))
                        globalAbs <- globalThis + hb
                        globalTag <- int64 (load32i globalAbs) &&& 0xFFL
                    store32i(ctxAddr + globalThisOffset) (int32 globalThis) |> ignore
                globalThis

            let debugSet (name: int64) (debugValue: int64) =
                let globalThis = liveGlobalThis()
                if globalThis <> 0L && (globalThis &&& 7L) = 0L then
                    objSetNamedObjectProp globalThis name (int64 (mkSmi (int32 debugValue))) |> ignore

            let debugBump (name: int64) =
                debugSet name 1L

            let queueBrowserReactions (globalThis: int64) (handlers: int64) =
                store64i handlersRoot handlers |> ignore
                let emptyHandlersAbs = Arr.create 0L
                let emptyHandlers = int64 (Arr.finish emptyHandlersAbs)
                hidden_slot_set (load64i promiseRoot) promiseHandlersSlot emptyHandlers |> ignore
                let queueSlotAddr = ctxAddr + reactionQueueContextOffset
                let mutable queue = load64i queueSlotAddr
                if queue = int64 jsUndefined || queue = 0L || (queue &&& 7L) <> 0L then
                    let queueAbs = Arr.create 0L
                    queue <- int64 (Arr.finish queueAbs)
                    store64i queueRoot queue |> ignore
                    store64i queueSlotAddr (load64i queueRoot) |> ignore
                    queue <- load64i queueRoot
                else
                    store64i queueRoot queue |> ignore
                let lenSmi = arr_len_smi (load64i handlersRoot)
                let len = if (lenSmi &&& 7L) = 1L then lenSmi >>> 3 else 0L
                debugSet (int64 (Str.literal "__promiseDebugLowSettleHandlersLen")) len
                let mutable i = 0L
                while i < len do
                    let reaction = arr_get_index (load64i handlersRoot) i
                    if reaction <> int64 jsUndefined && reaction <> 0L && (reaction &&& 7L) = 0L then
                        store64i reactionRoot reaction |> ignore
                        objSetNamedObjectProp (load64i reactionRoot) (int64 (Str.literal "state")) (int64 (mkSmi (int32 browserState))) |> ignore
                        objSetNamedObjectProp (load64i reactionRoot) (int64 (Str.literal "value")) (load64i valueRoot) |> ignore
                        method_arr_push (load64i queueRoot) (load64i reactionRoot) |> ignore
                    i <- i + 1L
                if len > 0L then
                    let drain = load64i (ctxAddr + reactionDrainContextOffset)
                    if drain <> int64 jsUndefined && drain <> 0L && (drain &&& 7L) = 0L then
                        store64i drainRoot drain |> ignore
                        enqueueClosure (load64i drainRoot)
                        debugBump (int64 (Str.literal "__promiseDebugLowSettleDrainQueued"))
                    else
                        debugBump (int64 (Str.literal "__promiseDebugLowSettleDrainMissing"))

            let mutable settled = 0L
            debugBump (int64 (Str.literal "__promiseDebugLowSettleAny"))
            let livePromise = load64i promiseRoot
            if (livePromise &&& 7L) = 0L && livePromise <> 0L then
                let promiseHdr = heapPtr<JsObjectHeader> livePromise
                let packed = int64 (JsObject.packed promiseHdr)
                let heapTag = packed &&& 0xFFL
                let slotCount = packed >>> 16
                let markerSlot = JsObject.slotPtr promiseHdr 6L
                let marker = int64 ((markerSlot .*-> fun slot -> slot.Value) |> deref)
                if heapTag = 2L && slotCount >= 8L && marker = int64 Js.Runtime.Promise.PromiseMarkerVal then
                    let stateSlot = JsObject.slotPtr promiseHdr 0L
                    let storedState = int64 ((stateSlot .*-> fun slot -> slot.Value) |> deref)
                    let state = if (storedState &&& 7L) = 1L then storedState >>> 3 else storedState
                    if state = int64 Js.Runtime.Promise.StatePending then
                        debugBump (int64 (Str.literal "__promiseDebugLowSettleRaw"))
                        let liveValue = load64i valueRoot
                        writeBarrier promiseHdr liveValue
                        (stateSlot .*-> fun slot -> slot.Value) *<- int32 rawState
                        let valueSlot = JsObject.slotPtr promiseHdr 1L
                        (valueSlot .*-> fun slot -> slot.Value) *<- int32 liveValue
                        let contSlot = JsObject.slotPtr promiseHdr 2L
                        let cont = int64 ((contSlot .*-> fun slot -> slot.Value) |> deref)
                        if cont <> 0L then
                            (contSlot .*-> fun slot -> slot.Value) *<- 0
                            enqueueContinuation rawState liveValue
                        settled <- 1L

            if settled = 0L then
                let livePromise = load64i promiseRoot
                let hiddenState = hidden_slot_get livePromise promiseStateSlot
                if (hiddenState &&& 7L) = 1L then
                    debugSet (int64 (Str.literal "__promiseDebugLowSettleHiddenState")) (hiddenState >>> 3)
                else
                    debugBump (int64 (Str.literal "__promiseDebugLowSettleHiddenStateMissing"))
                if (hiddenState &&& 7L) = 1L && (hiddenState >>> 3) = 0L then
                    debugBump (int64 (Str.literal "__promiseDebugLowSettleHidden"))
                    hidden_slot_set livePromise promiseStateSlot (int64 (mkSmi (int32 browserState))) |> ignore
                    hidden_slot_set livePromise promiseValueSlot (load64i valueRoot) |> ignore
                    let handlers = hidden_slot_get livePromise promiseHandlersSlot
                    if handlers <> int64 jsUndefined && handlers <> 0L && (handlers &&& 7L) = 0L then
                        let globalThis = liveGlobalThis()
                        if globalThis <> 0L && (globalThis &&& 7L) = 0L then
                            queueBrowserReactions globalThis handlers
                    else
                        debugBump (int64 (Str.literal "__promiseDebugLowSettleHandlersMissing"))
                    settled <- 1L

            if settled = 0L then
                debugBump (int64 (Str.literal "__promiseDebugLowSettleMiss"))

            store64i promiseRoot 0L |> ignore
            store64i valueRoot 0L |> ignore
            store64i handlersRoot 0L |> ignore
            store64i queueRoot 0L |> ignore
            store64i reactionRoot 0L |> ignore
            store64i drainRoot 0L |> ignore
            int64 jsUndefined
    @>
    defineBuiltin builtinName quot.Raw

let createPromiseSetContinuationAnyBuiltin (ctxAddr: int64) : Builtin =
    let promiseStateSlot = Js.QuoteLang.JsHeap.HiddenSlot.promiseState
    let promiseValueSlot = Js.QuoteLang.JsHeap.HiddenSlot.promiseValue
    let promiseHandlersSlot = Js.QuoteLang.JsHeap.HiddenSlot.promiseHandlers
    let promiseHandledSlot = Js.QuoteLang.JsHeap.HiddenSlot.promiseHandled
    let globalThisOffset = int64 (Marshal.OffsetOf<RuntimeContext>("GlobalThis"))
    let promiseRootOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot0"))
    let contRootOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot1"))
    let handlersRootOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot2"))
    let reactionRootOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot3"))
    let quot = <@
        fun (promise: int64) (cont: int64) ->
            let normalizeHeapBits (bits: int64) =
                if bits = 0L || (bits &&& 7L) <> 0L then bits
                else
                    let mutable live = bits
                    let mutable hdr = heapPtr<JsObjectHeader> live
                    let mutable tag = int64 (JsObject.packed hdr &&& 0xFF)
                    while tag = 7L do
                        live <- int64 (JsObject.shapeId hdr)
                        hdr <- heapPtr<JsObjectHeader> live
                        tag <- int64 (JsObject.packed hdr &&& 0xFF)
                    live

            let promiseRoot = ctxAddr + promiseRootOffset
            let contRoot = ctxAddr + contRootOffset
            let handlersRoot = ctxAddr + handlersRootOffset
            let reactionRoot = ctxAddr + reactionRootOffset
            let livePromise = normalizeHeapBits promise
            store64i promiseRoot livePromise |> ignore
            store64i contRoot cont |> ignore
            store64i handlersRoot 0L |> ignore
            store64i reactionRoot 0L |> ignore
            let liveGlobalThis () =
                let mutable globalThis = int64 (load32i(ctxAddr + globalThisOffset))
                if globalThis <> 0L && (globalThis &&& 7L) = 0L then
                    let hb = QMarkers.heapBase()
                    let mutable globalAbs = globalThis + hb
                    let mutable globalTag = int64 (load32i globalAbs) &&& 0xFFL
                    while globalTag = 7L do
                        globalThis <- int64 (load32i(globalAbs + 4L))
                        globalAbs <- globalThis + hb
                        globalTag <- int64 (load32i globalAbs) &&& 0xFFL
                    store32i(ctxAddr + globalThisOffset) (int32 globalThis) |> ignore
                globalThis
            let debugSet (name: int64) (value: int64) =
                let globalThis = liveGlobalThis()
                if globalThis <> 0L && (globalThis &&& 7L) = 0L then
                    objSetNamedObjectProp globalThis name (int64 (mkSmi (int32 value))) |> ignore
            let debugBump (name: int64) =
                debugSet name 1L
            let enqueueContinuation (state: int64) (value: int64) =
                let argsAbs = Arr.create 2L
                Arr.set argsAbs 0L (mkSmi (int32 state))
                Arr.set argsAbs 1L (int32 value)
                let argsArray = int64 (Arr.finish argsAbs)
                let nodeAbs = Arr.create NodeSlots.Count
                Arr.set nodeAbs NodeSlots.Callback (int32 (load64i contRoot))
                Arr.set nodeAbs NodeSlots.Args (int32 argsArray)
                Arr.set nodeAbs NodeSlots.Next 0
                let node = Arr.finish nodeAbs
                let ctx = contextBase()
                let tailNode = load64i (ctx + QueueOffsets.Tail)
                if tailNode = 0L then
                    store64i (ctx + QueueOffsets.Head) (int64 node) |> ignore
                    store64i (ctx + QueueOffsets.Tail) (int64 node) |> ignore
                else
                    Arr.set (Arr.open_ (int32 tailNode)) NodeSlots.Next node
                    store64i (ctx + QueueOffsets.Tail) (int64 node) |> ignore
            let mutable attached = 0L
            debugBump (int64 (Str.literal "__promiseDebugLowSetContinuationAny"))
            if (livePromise &&& 7L) = 0L && livePromise <> 0L then
                let promiseHdr = heapPtr<JsObjectHeader> livePromise
                let packed = int64 (JsObject.packed promiseHdr)
                let heapTag = packed &&& 0xFFL
                let slotCount = packed >>> 16
                let markerSlot = JsObject.slotPtr promiseHdr 6L
                let marker = int64 ((markerSlot .*-> fun slot -> slot.Value) |> deref)
                if heapTag = 2L && slotCount >= 8L && marker = int64 Js.Runtime.Promise.PromiseMarkerVal then
                    let stateSlot = JsObject.slotPtr promiseHdr 0L
                    let rawState = int64 ((stateSlot .*-> fun slot -> slot.Value) |> deref)
                    let state = if (rawState &&& 7L) = 1L then rawState >>> 3 else rawState
                    if state = int64 Js.Runtime.Promise.StatePending then
                        debugBump (int64 (Str.literal "__promiseDebugLowFastPending"))
                        let contSlot = JsObject.slotPtr promiseHdr 2L
                        (contSlot .*-> fun slot -> slot.Value) *<- int32 cont
                        attached <- 1L
                    elif state = int64 Js.Runtime.Promise.StateResolved || state = int64 Js.Runtime.Promise.StateRejected then
                        debugBump (int64 (Str.literal "__promiseDebugLowFastSettled"))
                        let valueSlot = JsObject.slotPtr promiseHdr 1L
                        let value = int64 ((valueSlot .*-> fun slot -> slot.Value) |> deref)
                        enqueueContinuation state value
                        attached <- 1L

            if attached = 0L then
                let livePromise = load64i promiseRoot
                let hiddenState = hidden_slot_get livePromise promiseStateSlot
                if (hiddenState &&& 7L) = 1L then
                    let browserState = hiddenState >>> 3
                    debugSet (int64 (Str.literal "__promiseDebugLowHiddenState")) browserState
                    if browserState = 0L then
                        debugBump (int64 (Str.literal "__promiseDebugLowHiddenPending"))
                        let handlers = hidden_slot_get livePromise promiseHandlersSlot
                        if (handlers &&& 7L) = 0L && handlers <> 0L then
                            debugBump (int64 (Str.literal "__promiseDebugLowHiddenHandlers"))
                            let lenBefore = arr_len_smi handlers
                            if (lenBefore &&& 7L) = 1L then
                                debugSet (int64 (Str.literal "__promiseDebugLowHiddenHandlersLenBefore")) (lenBefore >>> 3)
                            store64i handlersRoot handlers |> ignore
                            let reaction = obj_create_default 0L
                            store64i reactionRoot reaction |> ignore
                            objSetNamedObjectProp (load64i reactionRoot) (int64 (Str.literal "onFulfilled")) (load64i contRoot) |> ignore
                            objSetNamedObjectProp (load64i reactionRoot) (int64 (Str.literal "onRejected")) (load64i contRoot) |> ignore
                            objSetNamedObjectProp (load64i reactionRoot) (int64 (Str.literal "child")) (int64 jsUndefined) |> ignore
                            objSetNamedObjectProp (load64i reactionRoot) (int64 (Str.literal "__awaitedPromise")) (load64i promiseRoot) |> ignore
                            method_arr_push (load64i handlersRoot) (load64i reactionRoot) |> ignore
                            let lenAfter = arr_len_smi (load64i handlersRoot)
                            if (lenAfter &&& 7L) = 1L then
                                debugSet (int64 (Str.literal "__promiseDebugLowHiddenHandlersLenAfter")) (lenAfter >>> 3)
                            hidden_slot_set (load64i promiseRoot) promiseHandledSlot (int64 jsTrue) |> ignore
                            attached <- 1L
                        else
                            debugBump (int64 (Str.literal "__promiseDebugLowHiddenHandlersMissing"))
                    elif browserState = 1L || browserState = 2L then
                        debugBump (int64 (Str.literal "__promiseDebugLowHiddenSettled"))
                        let resumeState =
                            if browserState = 1L then int64 Js.Runtime.Promise.StateResolved
                            else int64 Js.Runtime.Promise.StateRejected
                        let value = hidden_slot_get livePromise promiseValueSlot
                        hidden_slot_set livePromise promiseHandledSlot (int64 jsTrue) |> ignore
                        enqueueContinuation resumeState value
                        attached <- 1L
                else
                    debugBump (int64 (Str.literal "__promiseDebugLowHiddenStateMissing"))
            if attached = 0L then
                // `await` always resumes asynchronously, even for plain values.
                // Treat non-promise inputs as an already-fulfilled awaitable and
                // queue the resume closure instead of letting callers continue
                // inline.
                debugBump (int64 (Str.literal "__promiseDebugLowAttachValue"))
                enqueueContinuation (int64 Js.Runtime.Promise.StateResolved) (load64i promiseRoot)
                attached <- 1L
            store64i promiseRoot 0L |> ignore
            store64i contRoot 0L |> ignore
            store64i handlersRoot 0L |> ignore
            store64i reactionRoot 0L |> ignore
            attached
    @>
    defineBuiltin "promise_set_continuation_any" quot.Raw

let createObjGetAccessorSetterBuiltin (ctxAddr: int64) : Builtin =
    let overflowBucketsBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterOverflowBucketsBase"))
    let overflowBucketCapacityOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterOverflowBucketCapacity"))
    let overflowEntriesBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterOverflowEntriesBase"))
    let overflowEntrySize = int64 NativeAccessorSetterOverflowEntrySize
    let quot = <@
        fun (obj: int64) (nameStr: int64) ->
            let normalizeHeapBits (bits: int64) =
                if bits = 0L || (bits &&& 7L) <> 0L then bits
                else
                    let mutable abs = toAbsolute (int32 bits)
                    let mutable tag = int64 (load32i abs) &&& 0xFFL
                    let mutable live = bits
                    while tag = 7L do
                        live <- int64 (load32i (abs + 4L))
                        abs <- toAbsolute (int32 live)
                        tag <- int64 (load32i abs) &&& 0xFFL
                    live
            let stringHash (bits: int64) =
                let s = Str.open_ (int32 bits)
                let len = Str.length s
                let mutable i = 0L
                let mutable h = ~~~0x340d631b7bdddcdaL
                while i < len do
                    h <- (h ^^^ (Str.get s i)) * 0x100000001b3L
                    i <- i + 1L
                h
            let stringEquals (aBits: int64) (bBits: int64) =
                if aBits = bBits then
                    true
                elif aBits = 0L || bBits = 0L then
                    false
                else
                    let a = Str.open_ (int32 aBits)
                    let b = Str.open_ (int32 bBits)
                    let len = Str.length a
                    if len <> Str.length b then
                        false
                    else
                        let mutable i = 0L
                        let mutable ok = true
                        while i < len && ok do
                            if Str.get a i <> Str.get b i then ok <- false
                            i <- i + 1L
                        ok
            if obj = 0L || (obj &&& 7L) <> 0L || nameStr = 0L || (nameStr &&& 7L) <> 0L then
                int64 jsUndefined
            else
                let mutable targetObj = obj
                let mutable targetAbs = targetObj + QMarkers.heapBase()
                let mutable targetTag = int64 (load32i targetAbs) &&& 0xFFL
                while targetTag = 7L do
                    targetObj <- int64 (load32i(targetAbs + 4L))
                    targetAbs <- targetObj + QMarkers.heapBase()
                    targetTag <- int64 (load32i targetAbs) &&& 0xFFL
                if targetTag = 3L then
                    let mutable companionRaw = int64 (load32i(targetAbs + 8L))
                    if companionRaw <> 0L && (companionRaw &&& 7L) = 0L then
                        let mutable companionAbs = companionRaw + QMarkers.heapBase()
                        let mutable companionTag = int64 (load32i companionAbs) &&& 0xFFL
                        while companionTag = 7L do
                            companionRaw <- int64 (load32i(companionAbs + 4L))
                            store32i(targetAbs + 8L) (int32 companionRaw) |> ignore
                            companionAbs <- companionRaw + QMarkers.heapBase()
                            companionTag <- int64 (load32i companionAbs) &&& 0xFFL
                        if companionTag = 2L then
                            targetObj <- companionRaw
                let str = Str.open_ (int32 nameStr)
                let strLen = Str.length str
                let mutable hashI = 0L
                let mutable hash = ~~~0x340d631b7bdddcdaL
                while hashI < strLen do
                    hash <- (hash ^^^ (Str.get str hashI)) * 0x100000001b3L
                    hashI <- hashI + 1L
                let slotId = (hash &&& 0x0000FFFFFFFFFFFFL) ||| 0x1000000000000L
                let hiddenSetter = hidden_slot_get targetObj slotId
                if hiddenSetter <> int64 jsUndefined then
                    hiddenSetter
                else
                    let buckets = load64i(ctxAddr + overflowBucketsBaseOffset)
                    let bucketCap = load64i(ctxAddr + overflowBucketCapacityOffset)
                    let entries = load64i(ctxAddr + overflowEntriesBaseOffset)
                    if buckets = 0L || bucketCap <= 0L || entries = 0L then
                        int64 jsUndefined
                    else
                        let bucketAddr = buckets + ((hash &&& 0x7FFFFFFFFFFFFFFFL) &&& (bucketCap - 1L)) * 8L
                        let mutable idx1 = load64i bucketAddr
                        let mutable result = int64 jsUndefined
                        let mutable keepGoing = true
                        while idx1 <> 0L && keepGoing do
                            let entry = entries + (idx1 - 1L) * overflowEntrySize
                            if load64i entry = hash then
                                let storedObj0 = load64i(entry + 8L)
                                let storedObj = normalizeHeapBits storedObj0
                                if storedObj <> storedObj0 then store64i(entry + 8L) storedObj |> ignore
                                if storedObj = targetObj then
                                    let storedKey0 = load64i(entry + 16L)
                                    let storedKey = normalizeHeapBits storedKey0
                                    if storedKey <> storedKey0 then store64i(entry + 16L) storedKey |> ignore
                                    if stringEquals nameStr storedKey then
                                        let value0 = load64i(entry + 24L)
                                        let value = normalizeHeapBits value0
                                        if value <> value0 then store64i(entry + 24L) value |> ignore
                                        if value <> 7L then result <- value
                                        keepGoing <- false
                            if keepGoing then idx1 <- load64i(entry + 32L)
                        result
    @>
    defineBuiltin "obj_get_accessor_setter" quot.Raw

let createObjSetAccessorSetterBuiltin (ctxAddr: int64) : Builtin =
    let targetRootOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot4"))
    let nameRootOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot5"))
    let setterRootOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot6"))
    let overflowBucketsBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterOverflowBucketsBase"))
    let overflowBucketCapacityOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterOverflowBucketCapacity"))
    let overflowEntriesBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterOverflowEntriesBase"))
    let overflowEntryCapacityOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterOverflowEntryCapacity"))
    let overflowCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterOverflowCount"))
    let overflowEntrySize = int64 NativeAccessorSetterOverflowEntrySize
    let quot = <@
        fun (obj: int64) (nameStr: int64) (setter: int64) ->
            let normalizeHeapBits (bits: int64) =
                if bits = 0L || (bits &&& 7L) <> 0L then bits
                else
                    let mutable abs = toAbsolute (int32 bits)
                    let mutable tag = int64 (load32i abs) &&& 0xFFL
                    let mutable live = bits
                    while tag = 7L do
                        live <- int64 (load32i (abs + 4L))
                        abs <- toAbsolute (int32 live)
                        tag <- int64 (load32i abs) &&& 0xFFL
                    live
            let stringEquals (aBits: int64) (bBits: int64) =
                if aBits = bBits then
                    true
                elif aBits = 0L || bBits = 0L then
                    false
                else
                    let a = Str.open_ (int32 aBits)
                    let b = Str.open_ (int32 bBits)
                    let len = Str.length a
                    if len <> Str.length b then
                        false
                    else
                        let mutable i = 0L
                        let mutable ok = true
                        while i < len && ok do
                            if Str.get a i <> Str.get b i then ok <- false
                            i <- i + 1L
                        ok
            if obj = 0L || (obj &&& 7L) <> 0L || nameStr = 0L || (nameStr &&& 7L) <> 0L then
                setter
            else
                store64i(ctxAddr + targetRootOffset) obj |> ignore
                store64i(ctxAddr + nameRootOffset) nameStr |> ignore
                store64i(ctxAddr + setterRootOffset) setter |> ignore
                let mutable targetObj = load64i(ctxAddr + targetRootOffset)
                let mutable targetAbs = targetObj + QMarkers.heapBase()
                let mutable targetTag = int64 (load32i targetAbs) &&& 0xFFL
                while targetTag = 7L do
                    targetObj <- int64 (load32i(targetAbs + 4L))
                    targetAbs <- targetObj + QMarkers.heapBase()
                    targetTag <- int64 (load32i targetAbs) &&& 0xFFL
                if targetTag = 3L then
                    let mutable companionRaw = int64 (load32i(targetAbs + 8L))
                    if companionRaw <> 0L && (companionRaw &&& 7L) = 0L then
                        let mutable companionAbs = companionRaw + QMarkers.heapBase()
                        let mutable companionTag = int64 (load32i companionAbs) &&& 0xFFL
                        while companionTag = 7L do
                            companionRaw <- int64 (load32i(companionAbs + 4L))
                            store32i(targetAbs + 8L) (int32 companionRaw) |> ignore
                            companionAbs <- companionRaw + QMarkers.heapBase()
                            companionTag <- int64 (load32i companionAbs) &&& 0xFFL
                        if companionTag = 2L then
                            store64i(ctxAddr + targetRootOffset) companionRaw |> ignore
                let name = Str.open_ (int32 (load64i(ctxAddr + nameRootOffset)))
                let nameLen = Str.length name
                let mutable hashI = 0L
                let mutable hash = ~~~0x340d631b7bdddcdaL
                while hashI < nameLen do
                    hash <- (hash ^^^ (Str.get name hashI)) * 0x100000001b3L
                    hashI <- hashI + 1L
                let slotId = (hash &&& 0x0000FFFFFFFFFFFFL) ||| 0x1000000000000L
                hidden_slot_set
                    (load64i(ctxAddr + targetRootOffset))
                    slotId
                    (load64i(ctxAddr + setterRootOffset))
                |> ignore
                let buckets = load64i(ctxAddr + overflowBucketsBaseOffset)
                let bucketCap = load64i(ctxAddr + overflowBucketCapacityOffset)
                let entries = load64i(ctxAddr + overflowEntriesBaseOffset)
                let entryCap = load64i(ctxAddr + overflowEntryCapacityOffset)
                if buckets <> 0L && bucketCap > 0L && entries <> 0L then
                    let bucketAddr = buckets + ((hash &&& 0x7FFFFFFFFFFFFFFFL) &&& (bucketCap - 1L)) * 8L
                    let mutable idx1 = load64i bucketAddr
                    let mutable found = 0L
                    let mutable keepGoing = true
                    while idx1 <> 0L && keepGoing do
                        let entry = entries + (idx1 - 1L) * overflowEntrySize
                        if load64i entry = hash then
                            let storedObj0 = load64i(entry + 8L)
                            let storedObj = normalizeHeapBits storedObj0
                            if storedObj <> storedObj0 then store64i(entry + 8L) storedObj |> ignore
                            if storedObj = load64i(ctxAddr + targetRootOffset) then
                                let storedKey0 = load64i(entry + 16L)
                                let storedKey = normalizeHeapBits storedKey0
                                if storedKey <> storedKey0 then store64i(entry + 16L) storedKey |> ignore
                                if stringEquals (load64i(ctxAddr + nameRootOffset)) storedKey then
                                    store64i(entry + 24L) (load64i(ctxAddr + setterRootOffset)) |> ignore
                                    found <- 1L
                                    keepGoing <- false
                        if keepGoing then idx1 <- load64i(entry + 32L)
                    if found = 0L then
                        let count = load64i(ctxAddr + overflowCountOffset)
                        if count < entryCap then
                            let entry = entries + count * overflowEntrySize
                            let oldHead = load64i bucketAddr
                            store64i entry hash |> ignore
                            store64i(entry + 8L) (load64i(ctxAddr + targetRootOffset)) |> ignore
                            store64i(entry + 16L) (load64i(ctxAddr + nameRootOffset)) |> ignore
                            store64i(entry + 24L) (load64i(ctxAddr + setterRootOffset)) |> ignore
                            store64i(entry + 32L) oldHead |> ignore
                            store64i bucketAddr (count + 1L) |> ignore
                            store64i(ctxAddr + overflowCountOffset) (count + 1L) |> ignore
                let result = load64i(ctxAddr + setterRootOffset)
                store64i(ctxAddr + targetRootOffset) 0L |> ignore
                store64i(ctxAddr + nameRootOffset) 0L |> ignore
                store64i(ctxAddr + setterRootOffset) 0L |> ignore
                result
    @>
    defineBuiltin "obj_set_accessor_setter" quot.Raw

let createObjGetByValBuiltin (ctxAddr: int64) : Builtin =
    let nativeRootTableBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NativeRootTableBase"))
    let currentNameSymbolOffset = int64 (Marshal.OffsetOf<RuntimeContext>("CurrentNameSymbol"))
    let propertyLookupFoundOffset = int64 (Marshal.OffsetOf<RuntimeContext>("PropertyLookupFound"))
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let quot = <@
        fun (obj: int64) (key: int64) ->
            let nativeScratchRootAddr (slot: int64) =
                load64i (ctxAddr + nativeRootTableBaseOffset) + slot * 8L
            let normalizeHeapBits (bits: int64) =
                if bits = 0L || (bits &&& 7L) <> 0L then bits
                else
                    let mutable abs = toAbsolute (int32 bits)
                    let mutable tag = int64 (load32i abs) &&& 0xFFL
                    let mutable live = bits
                    while tag = 7L do
                        live <- int64 (load32i (abs + 4L))
                        abs <- toAbsolute (int32 live)
                        tag <- int64 (load32i abs) &&& 0xFFL
                    live
            let symbolKeyToString (sym: int64) =
                let tag = sym &&& 7L
                if tag = 6L then
                    let id = sym >>> 3
                    if id = 1L then int64 (Str.literal "@@1")
                    elif id = 2L then int64 (Str.literal "@@2")
                    elif id = 3L then int64 (Str.literal "@@3")
                    elif id = 4L then int64 (Str.literal "@@4")
                    else int64 (Str.literal "@@0")
                else
                    let mutable n = sym
                    if n < 0L then n <- -n
                    let mutable digitCount = 0L
                    let mutable tmp = n
                    if tmp = 0L then digitCount <- 1L
                    else
                        while tmp > 0L do
                            digitCount <- digitCount + 1L
                            tmp <- tmp / 10L
                    let newStr = Str.create (3L + digitCount)
                    Str.set newStr 0L 64L
                    Str.set newStr 1L 64L
                    Str.set newStr 2L 115L
                    let mutable pos = 3L + digitCount - 1L
                    if n = 0L then
                        Str.set newStr 3L 48L
                    else
                        while n > 0L do
                            Str.set newStr pos (n % 10L + 48L)
                            n <- n / 10L
                            pos <- pos - 1L
                    int64 (Str.finish newStr)
            let intKeyToString (value: int64) =
                let mutable n = value
                if n < 0L then n <- 0L
                let mutable digitCount = 1L
                let mutable tmp = n
                while tmp >= 10L do
                    digitCount <- digitCount + 1L
                    tmp <- tmp / 10L
                let newStr = Str.create digitCount
                if n = 0L then
                    Str.set newStr 0L 48L
                else
                    let mutable pos = digitCount - 1L
                    while n > 0L do
                        Str.set newStr pos (n % 10L + 48L)
                        n <- n / 10L
                        pos <- pos - 1L
                int64 (Str.finish newStr)
            let objectHeapTag (bits: int64) =
                if (bits &&& 7L) <> 0L || bits = 0L then
                    -1L
                else
                    let mutable abs = toAbsolute (int32 bits)
                    let mutable tag = int64 (load32i abs) &&& 0xFFL
                    while tag = 7L do
                        let fwd = int64 (load32i (abs + 4L))
                        abs <- toAbsolute (int32 fwd)
                        tag <- int64 (load32i abs) &&& 0xFFL
                    tag
            let extend32 (raw: int64) =
                if (raw &&& 0x80000000L) <> 0L then raw ||| 0xFFFFFFFF00000000L else raw
            let isNumericDescriptorName (bits: int64) =
                let live = normalizeHeapBits bits
                if live = 0L || (live &&& 7L) <> 0L then
                    1L
                else
                    let abs = toAbsolute (int32 live)
                    if (int64 (load32i abs) &&& 0xFFL) <> 1L then
                        1L
                    else
                        let s = Str.open_ (int32 live)
                        let len = Str.length s
                        let mutable i = 0L
                        let mutable numeric = if len > 0L then 1L else 0L
                        while i < len && numeric <> 0L do
                            let ch = Str.get s i
                            if ch < 48L || ch > 57L then numeric <- 0L
                            i <- i + 1L
                        numeric
            let isTypedArrayMetadataDescriptorName (bits: int64) =
                let live = normalizeHeapBits bits
                if live = 0L || (live &&& 7L) <> 0L then
                    0L
                else
                    let abs = toAbsolute (int32 live)
                    if (int64 (load32i abs) &&& 0xFFL) <> 1L then
                        0L
                    else
                        let s = Str.open_ (int32 live)
                        if Str.length s = 27L &&
                           Str.get s 0L = 95L &&
                           Str.get s 1L = 95L &&
                           Str.get s 2L = 116L &&
                           Str.get s 3L = 121L &&
                           Str.get s 4L = 112L &&
                           Str.get s 5L = 101L &&
                           Str.get s 6L = 100L &&
                           Str.get s 7L = 65L &&
                           Str.get s 8L = 114L &&
                           Str.get s 9L = 114L &&
                           Str.get s 10L = 97L &&
                           Str.get s 11L = 121L &&
                           Str.get s 12L = 66L &&
                           Str.get s 13L = 121L &&
                           Str.get s 14L = 116L &&
                           Str.get s 15L = 101L &&
                           Str.get s 16L = 115L &&
                           Str.get s 17L = 80L &&
                           Str.get s 18L = 101L &&
                           Str.get s 19L = 114L &&
                           Str.get s 20L = 69L &&
                           Str.get s 21L = 108L &&
                           Str.get s 22L = 101L &&
                           Str.get s 23L = 109L &&
                           Str.get s 24L = 101L &&
                           Str.get s 25L = 110L &&
                           Str.get s 26L = 116L then 1L else 0L
            let shapeHasNumericDescriptor (shapeId: int64) =
                let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                if shapeTableBase = 0L then
                    1L
                else
                    let mutable blk = Shape.header (shapeTableBase + (shapeId >>> 8) * shapeDescSize)
                    let propCount = int64 (Shape.propCountPtr blk |> deref)
                    let mutable j = 0L
                    let mutable bj = 0L
                    let mutable hasNumeric = 0L
                    while j < propCount && hasNumeric = 0L do
                        if bj >= int64 Sizes.ShapePropsPerBlock then
                            let nextBlk = Shape.nextBlockPtr blk |> deref
                            if nextBlk = 0L then
                                hasNumeric <- 1L
                            else
                                blk <- Shape.header nextBlk
                                bj <- 0L
                        else
                            let desc = Shape.propPtr blk bj
                            let nameBits = extend32 (int64 (ShapeProp.nameStrPtr desc |> deref))
                            if isNumericDescriptorName nameBits <> 0L || isTypedArrayMetadataDescriptorName nameBits <> 0L then hasNumeric <- 1L
                            bj <- bj + 1L
                            j <- j + 1L
                    hasNumeric
            let ordinaryNumericMissCanSkipNamedLookup (objBits: int64) =
                if (objBits &&& 7L) <> 0L || objBits = 0L then
                    0L
                else
                    let mutable cur = objBits
                    let mutable safe = 1L
                    let mutable doneWalking = 0L
                    let mutable guard = 0L
                    while safe <> 0L && doneWalking = 0L && guard < 256L do
                        guard <- guard + 1L
                        if (cur &&& 7L) <> 0L || cur = 0L then
                            doneWalking <- 1L
                        else
                            let mutable curAbs = toAbsolute (int32 cur)
                            let mutable tag = int64 (load32i curAbs) &&& 0xFFL
                            while tag = 7L do
                                cur <- int64 (load32i (curAbs + 4L))
                                curAbs <- toAbsolute (int32 cur)
                                tag <- int64 (load32i curAbs) &&& 0xFFL
                            if tag <> 2L then
                                safe <- 0L
                            else
                                let hdr = JsObject.header curAbs
                                let dynRaw = extend32 (int64 (((JsObject.dynMapSlot hdr) .*-> fun s -> s.Value) |> deref))
                                if dynRaw <> 0L then
                                    safe <- 0L
                                else
                                    let shapeId = int64 (JsObject.shapeId hdr)
                                    if shapeHasNumericDescriptor shapeId <> 0L then
                                        safe <- 0L
                                    else
                                        let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                                        let shapeHdr = Shape.header (shapeTableBase + (shapeId >>> 8) * shapeDescSize)
                                        let shapeFlags = int64 (Shape.flagsPtr shapeHdr |> deref)
                                        if (shapeFlags &&& 1L) = 0L then
                                            doneWalking <- 1L
                                        elif JsObject.publicSlotCapacity hdr <= 0L then
                                            doneWalking <- 1L
                                        else
                                            let protoBits = extend32 (int64 (((JsObject.slotPtr hdr 0L) .*-> fun s -> s.Value) |> deref))
                                            if (protoBits &&& 7L) <> 0L || protoBits = 0L then
                                                doneWalking <- 1L
                                            else
                                                cur <- protoBits
                    if safe <> 0L && guard < 256L then 1L else 0L
            let isLengthString (bits: int64) =
                let s = Str.open_ (int32 bits)
                Str.length s = 6L &&
                Str.get s 0L = 108L &&
                Str.get s 1L = 101L &&
                Str.get s 2L = 110L &&
                Str.get s 3L = 103L &&
                Str.get s 4L = 116L &&
                Str.get s 5L = 104L
            let parseArrayIndexString (bits: int64) =
                let s = Str.open_ (int32 bits)
                let len = Str.length s
                let mutable idx = 0L
                let mutable valid = if len > 0L then 1L else 0L
                let mutable i = 0L
                while i < len && valid = 1L do
                    let ch = Str.get s i
                    if ch >= 48L && ch <= 57L then
                        idx <- idx * 10L + (ch - 48L)
                    else
                        valid <- 0L
                    i <- i + 1L
                if valid = 1L && idx <= 0x0FFFFFFFL then idx else -1L
            let tryTypedArrayElement (objBits: int64) (idx: int64) (allowOrdinaryMissSkip: int64) =
                store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
                if idx < 0L then
                    3L
                else
                    let tryFast () =
                        if (objBits &&& 7L) <> 0L || objBits = 0L then
                            3L
                        else
                            let mutable objAbs = toAbsolute (int32 objBits)
                            let mutable objTag = int64 (load32i objAbs) &&& 0xFFL
                            while objTag = 7L do
                                let fwd = int64 (load32i (objAbs + 4L))
                                objAbs <- toAbsolute (int32 fwd)
                                objTag <- int64 (load32i objAbs) &&& 0xFFL
                            if objTag <> 2L then
                                3L
                            else
                                let objHdr = JsObject.header objAbs
                                let readObjectSlot hdr slotIndex =
                                    extend32 (int64 (((JsObject.slotPtr hdr slotIndex) .*-> fun s -> s.Value) |> deref))
                                let typedArrayLengthSlot = 1L
                                let typedArrayByteOffsetSlot = 3L
                                let typedArrayBufferSlot = 4L
                                let typedArrayElementBytesSlot = 5L
                                let arrayBufferDataSlot = 2L
                                if JsObject.publicSlotCapacity objHdr <= typedArrayElementBytesSlot then
                                    3L
                                else
                                    let elemBytesBits = readObjectSlot objHdr typedArrayElementBytesSlot
                                    let elemBytes = if (elemBytesBits &&& 7L) = 1L then elemBytesBits >>> 3 else 0L
                                    if elemBytes <> 1L && elemBytes <> 2L && elemBytes <> 4L && elemBytes <> 8L then
                                        3L
                                    else
                                        let lengthBits = readObjectSlot objHdr typedArrayLengthSlot
                                        let length = if (lengthBits &&& 7L) = 1L then lengthBits >>> 3 else 0L
                                        let byteOffsetBits = readObjectSlot objHdr typedArrayByteOffsetSlot
                                        let byteOffset = if (byteOffsetBits &&& 7L) = 1L then byteOffsetBits >>> 3 else 0L
                                        let bufferBits = normalizeHeapBits (readObjectSlot objHdr typedArrayBufferSlot)
                                        if (bufferBits &&& 7L) <> 0L || bufferBits = 0L then
                                            store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
                                            3L
                                        else
                                            let mutable bufferAbs = toAbsolute (int32 bufferBits)
                                            let mutable bufferTag = int64 (load32i bufferAbs) &&& 0xFFL
                                            while bufferTag = 7L do
                                                let fwd = int64 (load32i (bufferAbs + 4L))
                                                bufferAbs <- toAbsolute (int32 fwd)
                                                bufferTag <- int64 (load32i bufferAbs) &&& 0xFFL
                                            let bufferHdr = JsObject.header bufferAbs
                                            if bufferTag <> 2L || JsObject.publicSlotCapacity bufferHdr <= arrayBufferDataSlot then
                                                store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
                                                3L
                                            else
                                                let dataBits = normalizeHeapBits (readObjectSlot bufferHdr arrayBufferDataSlot)
                                                if objectHeapTag dataBits <> 4L then
                                                    store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
                                                    3L
                                                else
                                                    store64i(ctxAddr + propertyLookupFoundOffset) 1L |> ignore
                                                    if idx >= length then
                                                        3L
                                                    else
                                                        let byteIndex = byteOffset + idx * elemBytes
                                                        let dataArr = Arr.open_ (int32 dataBits)
                                                        let readByte (off: int64) =
                                                            let raw = int64 (Arr.get dataArr off)
                                                            if (raw &&& 7L) = 1L then (raw >>> 3) &&& 0xFFL else 0L
                                                        let value =
                                                            if elemBytes = 1L then
                                                                readByte byteIndex
                                                            elif elemBytes = 2L then
                                                                readByte byteIndex ||| (readByte (byteIndex + 1L) <<< 8)
                                                            elif elemBytes = 4L then
                                                                readByte byteIndex ||| (readByte (byteIndex + 1L) <<< 8) ||| (readByte (byteIndex + 2L) <<< 16) ||| (readByte (byteIndex + 3L) <<< 24)
                                                            else
                                                                readByte byteIndex
                                                        if value <= 268435455L then int64 (mkSmi (int32 value)) else int64 (Num.create (FloatI.fromInt value))
                    let fastResult = tryFast ()
                    if load64i(ctxAddr + propertyLookupFoundOffset) <> 0L then
                        fastResult
                    elif allowOrdinaryMissSkip <> 0L && ordinaryNumericMissCanSkipNamedLookup objBits <> 0L then
                        store64i(ctxAddr + propertyLookupFoundOffset) 2L |> ignore
                        3L
                    else
                        let tryMetadata () =
                            let elemBytesBits = obj_get_by_name objBits (int64 (Str.literal "__typedArrayBytesPerElement"))
                            let elemFound = load64i(ctxAddr + propertyLookupFoundOffset)
                            let elemBytes = if elemFound <> 0L && (elemBytesBits &&& 7L) = 1L then elemBytesBits >>> 3 else 0L
                            if elemBytes <> 1L && elemBytes <> 2L && elemBytes <> 4L && elemBytes <> 8L then
                                store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
                                3L
                            else
                                let lengthBits = obj_get_by_name objBits (int64 (Str.literal "length"))
                                let lengthFound = load64i(ctxAddr + propertyLookupFoundOffset)
                                let byteOffsetBits = obj_get_by_name objBits (int64 (Str.literal "byteOffset"))
                                let byteOffsetFound = load64i(ctxAddr + propertyLookupFoundOffset)
                                let bufferBits = normalizeHeapBits (obj_get_by_name objBits (int64 (Str.literal "buffer")))
                                let bufferFound = load64i(ctxAddr + propertyLookupFoundOffset)
                                if lengthFound = 0L || byteOffsetFound = 0L || bufferFound = 0L || (lengthBits &&& 7L) <> 1L || (byteOffsetBits &&& 7L) <> 1L || (bufferBits &&& 7L) <> 0L || bufferBits = 0L then
                                    store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
                                    3L
                                else
                                    let dataBits = normalizeHeapBits (obj_get_by_name bufferBits (int64 (Str.literal "__arrayBufferData")))
                                    if load64i(ctxAddr + propertyLookupFoundOffset) = 0L || objectHeapTag dataBits <> 4L then
                                        store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
                                        3L
                                    else
                                        store64i(ctxAddr + propertyLookupFoundOffset) 1L |> ignore
                                        let length = lengthBits >>> 3
                                        if idx >= length then
                                            3L
                                        else
                                            let byteOffset = byteOffsetBits >>> 3
                                            let byteIndex = byteOffset + idx * elemBytes
                                            let dataArr = Arr.open_ (int32 dataBits)
                                            let readByte (off: int64) =
                                                let raw = int64 (Arr.get dataArr off)
                                                if (raw &&& 7L) = 1L then (raw >>> 3) &&& 0xFFL else 0L
                                            let value =
                                                if elemBytes = 1L then
                                                    readByte byteIndex
                                                elif elemBytes = 2L then
                                                    readByte byteIndex ||| (readByte (byteIndex + 1L) <<< 8)
                                                elif elemBytes = 4L then
                                                    readByte byteIndex ||| (readByte (byteIndex + 1L) <<< 8) ||| (readByte (byteIndex + 2L) <<< 16) ||| (readByte (byteIndex + 3L) <<< 24)
                                                else
                                                    readByte byteIndex
                                            if value <= 268435455L then int64 (mkSmi (int32 value)) else int64 (Num.create (FloatI.fromInt value))
                        tryMetadata ()
            let immediatePrimitiveKeyName (bits: int64) =
                if bits = int64 jsUndefined then int64 (Str.literal "undefined")
                elif bits = int64 jsNull then int64 (Str.literal "null")
                elif bits = int64 jsTrue then int64 (Str.literal "true")
                elif bits = int64 jsFalse then int64 (Str.literal "false")
                else 0L
            let getNamedKey (objBits: int64) (keyName: int64) =
                let sym = name_symbol_try_find_by_string keyName
                store64i (ctxAddr + currentNameSymbolOffset) sym |> ignore
                let named = obj_get_by_name objBits keyName
                if load64i(ctxAddr + propertyLookupFoundOffset) = 0L then
                    objDynMapGet objBits keyName
                else
                    named
            let keyTag = key &&& 7L
            if keyTag = 1L then
                let objTag = objectHeapTag obj
                if objTag = 4L then
                    arr_get obj key
                else
                    let typedResult = tryTypedArrayElement obj (key >>> 3) 1L
                    let typedFound = load64i(ctxAddr + propertyLookupFoundOffset)
                    if typedFound = 1L then
                        typedResult
                    elif typedFound = 2L then
                        store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
                        3L
                    else
                        let rootObj = nativeScratchRootAddr 0L
                        let rootKey = nativeScratchRootAddr 1L
                        store64i rootObj obj |> ignore
                        let keyName = intKeyToString (key >>> 3)
                        store64i rootKey keyName |> ignore
                        let sym = name_symbol_try_find_by_string (load64i rootKey)
                        let result =
                            store64i (ctxAddr + currentNameSymbolOffset) sym |> ignore
                            let named = obj_get_by_name (load64i rootObj) (load64i rootKey)
                            if load64i(ctxAddr + propertyLookupFoundOffset) = 0L then
                                objDynMapGet (load64i rootObj) (load64i rootKey)
                            else
                                named
                        let result =
                            if load64i(ctxAddr + propertyLookupFoundOffset) = 0L then
                                tryTypedArrayElement (load64i rootObj) (key >>> 3) 0L
                            else
                                result
                        store64i rootObj 0L |> ignore
                        store64i rootKey 0L |> ignore
                        result
            elif keyTag = 6L then
                let keyName = symbolKeyToString key
                store64i (ctxAddr + currentNameSymbolOffset) 0L |> ignore
                obj_get_by_name obj keyName
            elif keyTag = 0L && key <> 0L then
                let mutable keyAbs = toAbsolute (int32 key)
                let mutable keyHeapTag = load8i keyAbs
                while keyHeapTag = 7L do
                    let fwd = int64 (load32i (keyAbs + 4L))
                    keyAbs <- toAbsolute (int32 fwd)
                    keyHeapTag <- load8i keyAbs
                if keyHeapTag = 1L then
                    let liveKey = normalizeHeapBits (keyAbs - QMarkers.heapBase())
                    let objTag = objectHeapTag obj
                    if objTag = 4L && isLengthString liveKey then
                        arr_len_smi obj
                    elif objTag = 4L then
                        let idx = parseArrayIndexString liveKey
                        if idx >= 0L then
                            arr_get obj (int64 (mkSmi (int32 idx)))
                        else
                            let sym = name_symbol_try_find_by_string liveKey
                            store64i (ctxAddr + currentNameSymbolOffset) sym |> ignore
                            let named = obj_get_by_name obj liveKey
                            if load64i(ctxAddr + propertyLookupFoundOffset) = 0L then
                                objDynMapGet obj liveKey
                            else
                                named
                    else
                        let idx = parseArrayIndexString liveKey
                        let sym = name_symbol_try_find_by_string liveKey
                        store64i (ctxAddr + currentNameSymbolOffset) sym |> ignore
                        let named = obj_get_by_name obj liveKey
                        let result =
                            if load64i(ctxAddr + propertyLookupFoundOffset) = 0L then
                                objDynMapGet obj liveKey
                            else
                                named
                        if load64i(ctxAddr + propertyLookupFoundOffset) = 0L && idx >= 0L then
                            tryTypedArrayElement obj idx 0L
                        else
                            result
                elif keyHeapTag = 5L then
                    let liveKey = normalizeHeapBits (keyAbs - QMarkers.heapBase())
                    let keyName = symbolKeyToString liveKey
                    store64i (ctxAddr + currentNameSymbolOffset) 0L |> ignore
                    obj_get_by_name obj keyName
                elif keyHeapTag = 0L then
                    let bits = Num.bits keyAbs
                    let sign = (bits >>> 63) &&& 1L
                    let exp = (bits >>> 52) &&& 0x7FFL
                    let man = bits &&& 0x000FFFFFFFFFFFFFL
                    if exp = 0x7FFL then
                        3L
                    else
                        let intPart =
                            if exp = 0L then 0L
                            else
                                let e = exp - 1023L
                                if e < 0L || e > 30L then 0L
                                else
                                    let mant = (1L <<< 52) ||| man
                                    if e >= 52L then mant <<< int (e - 52L)
                                    else mant >>> int (52L - e)
                        let signedInt = if sign = 1L then -intPart else intPart
                        let keySmi = int64 (mkSmi (int32 signedInt))
                        let objTag = objectHeapTag obj
                        if objTag = 4L then
                            arr_get obj keySmi
                        elif ordinaryNumericMissCanSkipNamedLookup obj <> 0L then
                            3L
                        else
                            let rootObj = nativeScratchRootAddr 0L
                            let rootKey = nativeScratchRootAddr 1L
                            store64i rootObj obj |> ignore
                            let keyName = intKeyToString signedInt
                            store64i rootKey keyName |> ignore
                            let sym = name_symbol_try_find_by_string (load64i rootKey)
                            let result =
                                store64i (ctxAddr + currentNameSymbolOffset) sym |> ignore
                                let named = obj_get_by_name (load64i rootObj) (load64i rootKey)
                                if load64i(ctxAddr + propertyLookupFoundOffset) = 0L then
                                    dyn_prop_get (load64i rootObj) (load64i rootKey)
                                else
                                    named
                            let result =
                                if load64i(ctxAddr + propertyLookupFoundOffset) = 0L then
                                    tryTypedArrayElement (load64i rootObj) signedInt 0L
                                else
                                    result
                            store64i rootObj 0L |> ignore
                            store64i rootKey 0L |> ignore
                            result
                else
                    3L
            else
                let keyName = immediatePrimitiveKeyName key
                if keyName <> 0L then getNamedKey obj keyName else 3L
    @>
    defineBuiltin "obj_get_by_val" quot.Raw

let createObjSetByValBuiltin (ctxAddr: int64) : Builtin =
    let nativeRootTableBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NativeRootTableBase"))
    let currentNameSymbolOffset = int64 (Marshal.OffsetOf<RuntimeContext>("CurrentNameSymbol"))
    let propertyLookupFoundOffset = int64 (Marshal.OffsetOf<RuntimeContext>("PropertyLookupFound"))
    let companionSlots = int64 Js.Object.JsObject.MAX_SLOTS
    let quot = <@
        fun (obj: int64) (key: int64) (value: int64) ->
            let nativeScratchRootAddr (slot: int64) =
                load64i (ctxAddr + nativeRootTableBaseOffset) + slot * 8L
            let normalizeHeapBits (bits: int64) =
                if bits = 0L || (bits &&& 7L) <> 0L then bits
                else
                    let mutable abs = toAbsolute (int32 bits)
                    let mutable tag = int64 (load32i abs) &&& 0xFFL
                    let mutable live = bits
                    while tag = 7L do
                        live <- int64 (load32i (abs + 4L))
                        abs <- toAbsolute (int32 live)
                        tag <- int64 (load32i abs) &&& 0xFFL
                    live
            let symbolKeyToString (sym: int64) =
                let tag = sym &&& 7L
                if tag = 6L then
                    let id = sym >>> 3
                    if id = 1L then int64 (Str.literal "@@1")
                    elif id = 2L then int64 (Str.literal "@@2")
                    elif id = 3L then int64 (Str.literal "@@3")
                    elif id = 4L then int64 (Str.literal "@@4")
                    else int64 (Str.literal "@@0")
                else
                    let mutable n = sym
                    if n < 0L then n <- -n
                    let mutable digitCount = 0L
                    let mutable tmp = n
                    if tmp = 0L then digitCount <- 1L
                    else
                        while tmp > 0L do
                            digitCount <- digitCount + 1L
                            tmp <- tmp / 10L
                    let newStr = Str.create (3L + digitCount)
                    Str.set newStr 0L 64L
                    Str.set newStr 1L 64L
                    Str.set newStr 2L 115L
                    let mutable pos = 3L + digitCount - 1L
                    if n = 0L then
                        Str.set newStr 3L 48L
                    else
                        while n > 0L do
                            Str.set newStr pos (n % 10L + 48L)
                            n <- n / 10L
                            pos <- pos - 1L
                    int64 (Str.finish newStr)
            let intKeyToString (value: int64) =
                let mutable n = value
                let neg = n < 0L
                if neg then n <- -n
                let mutable digitCount = 0L
                let mutable tmp = n
                if tmp = 0L then digitCount <- 1L
                else
                    while tmp > 0L do
                        digitCount <- digitCount + 1L
                        tmp <- tmp / 10L
                let prefix = if neg then 1L else 0L
                let newStr = Str.create (prefix + digitCount)
                if neg then Str.set newStr 0L 45L
                let mutable pos = prefix + digitCount - 1L
                if n = 0L then
                    Str.set newStr prefix 48L
                else
                    while n > 0L do
                        Str.set newStr pos (n % 10L + 48L)
                        n <- n / 10L
                        pos <- pos - 1L
                int64 (Str.finish newStr)
            let objectHeapTag (bits: int64) =
                if (bits &&& 7L) <> 0L || bits = 0L then
                    -1L
                else
                    let mutable abs = toAbsolute (int32 bits)
                    let mutable tag = int64 (load32i abs) &&& 0xFFL
                    while tag = 7L do
                        let fwd = int64 (load32i (abs + 4L))
                        abs <- toAbsolute (int32 fwd)
                        tag <- int64 (load32i abs) &&& 0xFFL
                    tag
            let extend32 (raw: int64) =
                if (raw &&& 0x80000000L) <> 0L then raw ||| 0xFFFFFFFF00000000L else raw
            let hasObjectShapeId (bits: int64) =
                if (bits &&& 7L) <> 0L || bits = 0L then
                    0L
                else
                    let mutable abs = toAbsolute (int32 bits)
                    let mutable tag = int64 (load32i abs) &&& 0xFFL
                    while tag = 7L do
                        let fwd = int64 (load32i (abs + 4L))
                        abs <- toAbsolute (int32 fwd)
                        tag <- int64 (load32i abs) &&& 0xFFL
                    if (int64 (load32i (abs + 4L)) &&& 0xFFL) = 2L then 1L else 0L
            let isLengthString (bits: int64) =
                let s = Str.open_ (int32 bits)
                Str.length s = 6L &&
                Str.get s 0L = 108L &&
                Str.get s 1L = 101L &&
                Str.get s 2L = 110L &&
                Str.get s 3L = 103L &&
                Str.get s 4L = 116L &&
                Str.get s 5L = 104L
            let parseArrayIndexString (bits: int64) =
                let s = Str.open_ (int32 bits)
                let len = Str.length s
                let mutable idx = 0L
                let mutable valid = if len > 0L then 1L else 0L
                let mutable i = 0L
                while i < len && valid = 1L do
                    let ch = Str.get s i
                    if ch >= 48L && ch <= 57L then
                        idx <- idx * 10L + (ch - 48L)
                    else
                        valid <- 0L
                    i <- i + 1L
                if valid = 1L && idx <= 0x0FFFFFFFL then idx else -1L
            let tryTypedArraySetElement (objBits: int64) (idx: int64) (newValue: int64) =
                if idx < 0L then
                    0L
                else
                    let valueToInt (bits: int64) =
                        if (bits &&& 7L) = 1L then
                            bits >>> 3
                        elif (bits &&& 7L) = 0L && bits <> 0L then
                            let abs = toAbsolute (int32 bits)
                            if load8i abs = 0L then FloatI.toInt (Num.bits abs) else 0L
                        elif bits = int64 jsTrue then 1L
                        else 0L
                    let tryFast () =
                        if (objBits &&& 7L) <> 0L || objBits = 0L then
                            0L
                        else
                            let mutable objAbs = toAbsolute (int32 objBits)
                            let mutable objTag = int64 (load32i objAbs) &&& 0xFFL
                            while objTag = 7L do
                                let fwd = int64 (load32i (objAbs + 4L))
                                objAbs <- toAbsolute (int32 fwd)
                                objTag <- int64 (load32i objAbs) &&& 0xFFL
                            if objTag <> 2L then
                                0L
                            else
                                let objHdr = JsObject.header objAbs
                                let readObjectSlot hdr slotIndex =
                                    extend32 (int64 (((JsObject.slotPtr hdr slotIndex) .*-> fun s -> s.Value) |> deref))
                                let typedArrayLengthSlot = 1L
                                let typedArrayByteOffsetSlot = 3L
                                let typedArrayBufferSlot = 4L
                                let typedArrayElementBytesSlot = 5L
                                let arrayBufferDataSlot = 2L
                                if JsObject.publicSlotCapacity objHdr <= typedArrayElementBytesSlot then
                                    0L
                                else
                                    let elemBytesBits = readObjectSlot objHdr typedArrayElementBytesSlot
                                    let elemBytes = if (elemBytesBits &&& 7L) = 1L then elemBytesBits >>> 3 else 0L
                                    if elemBytes <> 1L && elemBytes <> 2L && elemBytes <> 4L && elemBytes <> 8L then
                                        0L
                                    else
                                        let lengthBits = readObjectSlot objHdr typedArrayLengthSlot
                                        let length = if (lengthBits &&& 7L) = 1L then lengthBits >>> 3 else 0L
                                        let byteOffsetBits = readObjectSlot objHdr typedArrayByteOffsetSlot
                                        let byteOffset = if (byteOffsetBits &&& 7L) = 1L then byteOffsetBits >>> 3 else 0L
                                        let bufferBits = normalizeHeapBits (readObjectSlot objHdr typedArrayBufferSlot)
                                        if (bufferBits &&& 7L) <> 0L || bufferBits = 0L then
                                            0L
                                        else
                                            let mutable bufferAbs = toAbsolute (int32 bufferBits)
                                            let mutable bufferTag = int64 (load32i bufferAbs) &&& 0xFFL
                                            while bufferTag = 7L do
                                                let fwd = int64 (load32i (bufferAbs + 4L))
                                                bufferAbs <- toAbsolute (int32 fwd)
                                                bufferTag <- int64 (load32i bufferAbs) &&& 0xFFL
                                            let bufferHdr = JsObject.header bufferAbs
                                            if bufferTag <> 2L || JsObject.publicSlotCapacity bufferHdr <= arrayBufferDataSlot then
                                                0L
                                            else
                                                let dataBits = normalizeHeapBits (readObjectSlot bufferHdr arrayBufferDataSlot)
                                                if objectHeapTag dataBits <> 4L then
                                                    0L
                                                else
                                                    if idx >= length then
                                                        1L
                                                    else
                                                        let dataArr = Arr.open_ (int32 dataBits)
                                                        let writeByte (off: int64) (b: int64) =
                                                            Arr.set dataArr off (mkSmi (int32 (b &&& 0xFFL)))
                                                        let byteIndex = byteOffset + idx * elemBytes
                                                        let v = valueToInt newValue
                                                        if elemBytes = 1L then
                                                            writeByte byteIndex v
                                                        elif elemBytes = 2L then
                                                            writeByte byteIndex v
                                                            writeByte (byteIndex + 1L) (v >>> 8)
                                                        elif elemBytes = 4L then
                                                            writeByte byteIndex v
                                                            writeByte (byteIndex + 1L) (v >>> 8)
                                                            writeByte (byteIndex + 2L) (v >>> 16)
                                                            writeByte (byteIndex + 3L) (v >>> 24)
                                                        else
                                                            writeByte byteIndex v
                                                        1L
                    let fastFound = tryFast ()
                    if fastFound <> 0L then
                        1L
                    else
                        let tryMetadata () =
                            let elemBytesBits = obj_get_by_name objBits (int64 (Str.literal "__typedArrayBytesPerElement"))
                            let elemFound = load64i(ctxAddr + propertyLookupFoundOffset)
                            let elemBytes = if elemFound <> 0L && (elemBytesBits &&& 7L) = 1L then elemBytesBits >>> 3 else 0L
                            if elemBytes <> 1L && elemBytes <> 2L && elemBytes <> 4L && elemBytes <> 8L then
                                0L
                            else
                                let lengthBits = obj_get_by_name objBits (int64 (Str.literal "length"))
                                let lengthFound = load64i(ctxAddr + propertyLookupFoundOffset)
                                let byteOffsetBits = obj_get_by_name objBits (int64 (Str.literal "byteOffset"))
                                let byteOffsetFound = load64i(ctxAddr + propertyLookupFoundOffset)
                                let bufferBits = normalizeHeapBits (obj_get_by_name objBits (int64 (Str.literal "buffer")))
                                let bufferFound = load64i(ctxAddr + propertyLookupFoundOffset)
                                if lengthFound = 0L || byteOffsetFound = 0L || bufferFound = 0L || (lengthBits &&& 7L) <> 1L || (byteOffsetBits &&& 7L) <> 1L || (bufferBits &&& 7L) <> 0L || bufferBits = 0L then
                                    0L
                                else
                                    let dataBits = normalizeHeapBits (obj_get_by_name bufferBits (int64 (Str.literal "__arrayBufferData")))
                                    if load64i(ctxAddr + propertyLookupFoundOffset) = 0L || objectHeapTag dataBits <> 4L then
                                        0L
                                    else
                                        let length = lengthBits >>> 3
                                        if idx >= length then
                                            1L
                                        else
                                            let byteOffset = byteOffsetBits >>> 3
                                            let dataArr = Arr.open_ (int32 dataBits)
                                            let writeByte (off: int64) (b: int64) =
                                                Arr.set dataArr off (mkSmi (int32 (b &&& 0xFFL)))
                                            let byteIndex = byteOffset + idx * elemBytes
                                            let v = valueToInt newValue
                                            if elemBytes = 1L then
                                                writeByte byteIndex v
                                            elif elemBytes = 2L then
                                                writeByte byteIndex v
                                                writeByte (byteIndex + 1L) (v >>> 8)
                                            elif elemBytes = 4L then
                                                writeByte byteIndex v
                                                writeByte (byteIndex + 1L) (v >>> 8)
                                                writeByte (byteIndex + 2L) (v >>> 16)
                                                writeByte (byteIndex + 3L) (v >>> 24)
                                            else
                                                writeByte byteIndex v
                                            1L
                        tryMetadata ()
            let setArrayLength (objBits: int64) (newValue: int64) =
                let newLen =
                    if newValue &&& 7L = 1L then newValue >>> 3
                    elif newValue &&& 7L = 0L && newValue <> 0L then
                        let valueAbs = toAbsolute (int32 newValue)
                        if load8i valueAbs = 0L then
                            let bits = Num.bits valueAbs
                            let sign = (bits >>> 63) &&& 1L
                            let exp = (bits >>> 52) &&& 0x7FFL
                            let man = bits &&& 0x000FFFFFFFFFFFFFL
                            let intPart =
                                if exp = 0x7FFL then 0L
                                elif exp = 0L then 0L
                                else
                                    let e = exp - 1023L
                                    if e < 0L || e > 62L then 0L
                                    else
                                        let mant = (1L <<< 52) ||| man
                                        if e >= 52L then mant <<< int (e - 52L)
                                        else mant >>> int (52L - e)
                            if sign = 1L then -intPart else intPart
                        else 0L
                    else 0L
                let arrAbs = Arr.open_ (int32 objBits)
                let oldHeader = int64 (load32i arrAbs)
                // Large array (length-field sentinel): length is the 32-bit field @+4.
                if ((oldHeader >>> 16) &&& 0xFFFFL) = 0xFFFFL then
                    store32i (arrAbs + 4L) (int32 newLen) |> ignore
                else
                    store32i arrAbs (int32 ((oldHeader &&& 0xFFFFL) ||| (newLen <<< 16))) |> ignore
                newValue
            let setArrayNamedProperty (objBits: int64) (nameBits: int64) (newValue: int64) =
                let mutable arrAbs = toAbsolute (int32 objBits)
                let mutable arrTag = int64 (load32i arrAbs) &&& 0xFFL
                while arrTag = 7L do
                    let fwd = int64 (load32i (arrAbs + 4L))
                    arrAbs <- toAbsolute (int32 fwd)
                    arrTag <- int64 (load32i arrAbs) &&& 0xFFL
                if arrTag <> 4L then
                    newValue
                elif (((int64 (load32i arrAbs)) >>> 16) &&& 0xFFFFL) = 0xFFFFL then
                    // Large arrays carry a per-object dynamic-map ref in their header
                    // (JsLargeArrayHeader.MapRef), so expando named properties go to
                    // the same per-object map as ordinary objects — no global table.
                    objDynMapSet objBits nameBits newValue |> ignore
                    newValue
                else
                    let companionRaw = int64 (load32i(arrAbs + 4L))
                    let companionOff =
                        if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then
                            companionRaw
                        else
                            let cOff = obj_create 2L
                            store32i(arrAbs + 4L) (int32 cOff) |> ignore
                            cOff
                    objSetNamedObjectProp companionOff nameBits newValue
            let immediatePrimitiveKeyName (bits: int64) =
                if bits = int64 jsUndefined then int64 (Str.literal "undefined")
                elif bits = int64 jsNull then int64 (Str.literal "null")
                elif bits = int64 jsTrue then int64 (Str.literal "true")
                elif bits = int64 jsFalse then int64 (Str.literal "false")
                else 0L
            let setNamedKey (objBits: int64) (keyName: int64) (newValue: int64) =
                let objTag = objectHeapTag objBits
                let sym = name_symbol_try_find_by_string keyName
                store64i (ctxAddr + currentNameSymbolOffset) sym |> ignore
                if objTag = 4L then
                    setArrayNamedProperty objBits keyName newValue
                else
                    objSetNamedObjectProp objBits keyName newValue
            let keyTag = key &&& 7L
            if keyTag = 1L then
                if arr_is_array obj = int64 jsTrue then
                    arr_set obj key value
                else
                    let typedFound = tryTypedArraySetElement obj (key >>> 3) value
                    if typedFound <> 0L then
                        value
                    else
                        let rootObj = nativeScratchRootAddr 0L
                        let rootKey = nativeScratchRootAddr 1L
                        let rootValue = nativeScratchRootAddr 2L
                        store64i rootObj obj |> ignore
                        store64i rootValue value |> ignore
                        let keyName = intKeyToString (key >>> 3)
                        store64i rootKey keyName |> ignore
                        let sym = name_symbol_try_find_by_string (load64i rootKey)
                        let result =
                            if sym <> 0L then
                                store64i (ctxAddr + currentNameSymbolOffset) sym |> ignore
                                objSetNamedObjectProp (load64i rootObj) (load64i rootKey) (load64i rootValue)
                            else
                                store64i (ctxAddr + currentNameSymbolOffset) 0L |> ignore
                                objSetNamedObjectProp (load64i rootObj) (load64i rootKey) (load64i rootValue)
                        store64i rootObj 0L |> ignore
                        store64i rootKey 0L |> ignore
                        store64i rootValue 0L |> ignore
                        result
            elif keyTag = 6L then
                let keyName = symbolKeyToString key
                store64i (ctxAddr + currentNameSymbolOffset) 0L |> ignore
                objSetNamedObjectProp obj keyName value
            elif keyTag = 0L && key <> 0L then
                let mutable keyAbs = toAbsolute (int32 key)
                let mutable keyHeapTag = load8i keyAbs
                while keyHeapTag = 7L do
                    let fwd = int64 (load32i (keyAbs + 4L))
                    keyAbs <- toAbsolute (int32 fwd)
                    keyHeapTag <- load8i keyAbs
                if keyHeapTag = 1L then
                    let liveKey = normalizeHeapBits (keyAbs - QMarkers.heapBase())
                    let objTag = objectHeapTag obj
                    if objTag = 4L && isLengthString liveKey then
                        setArrayLength obj value
                    elif objTag = 4L then
                        let idx = parseArrayIndexString liveKey
                        if idx >= 0L then
                            arr_set obj (int64 (mkSmi (int32 idx))) value
                        else
                            let sym = name_symbol_try_find_by_string liveKey
                            if sym <> 0L then
                                store64i (ctxAddr + currentNameSymbolOffset) sym |> ignore
                                setArrayNamedProperty obj liveKey value
                            else
                                store64i (ctxAddr + currentNameSymbolOffset) 0L |> ignore
                                setArrayNamedProperty obj liveKey value
                    else
                        let idx = parseArrayIndexString liveKey
                        let typedFound = if idx >= 0L then tryTypedArraySetElement obj idx value else 0L
                        if typedFound <> 0L then
                            value
                        else
                            let sym = name_symbol_try_find_by_string liveKey
                            store64i (ctxAddr + currentNameSymbolOffset) sym |> ignore
                            // This path is syntactically by-value (`obj[key] = value`).
                            // The key may be an interned/permanent string, but that is
                            // still a computed write; only named syntax should create a
                            // new shape transition for a missing ordinary-object field.
                            if objectHeapTag obj = 2L then
                                objSetComputedKey obj liveKey value
                            else objSetNamedObjectProp obj liveKey value
                elif keyHeapTag = 5L then
                    let liveKey = normalizeHeapBits (keyAbs - QMarkers.heapBase())
                    let keyName = symbolKeyToString liveKey
                    store64i (ctxAddr + currentNameSymbolOffset) 0L |> ignore
                    objSetNamedObjectProp obj keyName value
                elif keyHeapTag = 0L then
                    let bits = Num.bits keyAbs
                    let sign = (bits >>> 63) &&& 1L
                    let exp = (bits >>> 52) &&& 0x7FFL
                    let man = bits &&& 0x000FFFFFFFFFFFFFL
                    if exp = 0x7FFL then
                        value
                    else
                        let intPart =
                            if exp = 0L then 0L
                            else
                                let e = exp - 1023L
                                if e < 0L || e > 30L then 0L
                                else
                                    let mant = (1L <<< 52) ||| man
                                    if e >= 52L then mant <<< int (e - 52L)
                                    else mant >>> int (52L - e)
                        let signedInt = if sign = 1L then -intPart else intPart
                        let keySmi = int64 (mkSmi (int32 signedInt))
                        if objectHeapTag obj = 4L then
                            arr_set obj keySmi value
                        else
                            let typedFound = tryTypedArraySetElement obj signedInt value
                            if typedFound <> 0L then
                                value
                            else
                                let rootObj = nativeScratchRootAddr 0L
                                let rootKey = nativeScratchRootAddr 1L
                                let rootValue = nativeScratchRootAddr 2L
                                store64i rootObj obj |> ignore
                                store64i rootValue value |> ignore
                                let keyName = intKeyToString signedInt
                                store64i rootKey keyName |> ignore
                                let sym = name_symbol_try_find_by_string (load64i rootKey)
                                let result =
                                    if sym <> 0L then
                                        store64i (ctxAddr + currentNameSymbolOffset) sym |> ignore
                                        objSetNamedObjectProp (load64i rootObj) (load64i rootKey) (load64i rootValue)
                                    else
                                        store64i (ctxAddr + currentNameSymbolOffset) 0L |> ignore
                                        objSetNamedObjectProp (load64i rootObj) (load64i rootKey) (load64i rootValue)
                                store64i rootObj 0L |> ignore
                                store64i rootKey 0L |> ignore
                                store64i rootValue 0L |> ignore
                                result
                else
                    value
            else
                let keyName = immediatePrimitiveKeyName key
                if keyName <> 0L then setNamedKey obj keyName value else value
    @>
    defineBuiltin "obj_set_by_val" quot.Raw

/// JS `typeof` operator: returns an interned string for the type name.
/// Output strings are allocated via Str.literal at compile time (interned).
let createJsTypeofBuiltin () : Builtin =
    let quot = <@
        fun (value: int64) ->
            let tag = value &&& 7L
            if tag = 1L then
                Str.literal "number"
            elif tag = 2L then
                Str.literal "object"          // null
            elif tag = 3L then
                Str.literal "undefined"
            elif tag = 4L || tag = 5L then
                Str.literal "boolean"
            elif tag = 6L then
                Str.literal "symbol"
            elif tag = 0L && value <> 0L then
                let mutable abs = toAbsolute (int32 value)
                let mutable heapTag = load8i abs
                while heapTag = 7L do
                    let fwd = int64 (load32i (abs + 4L))
                    abs <- toAbsolute (int32 fwd)
                    heapTag <- load8i abs
                if heapTag = 0L then Str.literal "number"
                elif heapTag = 1L then Str.literal "string"
                elif heapTag = 3L then Str.literal "function"
                elif heapTag = 5L then Str.literal "symbol"
                else Str.literal "object"
            else
                Str.literal "undefined"
    @>
    defineBuiltin "js_typeof" quot.Raw

let createBaselineNamedAccessBuiltins
    (objGetByNameAddr: int64)
    (objSetPropAddr: int64)
    (proxyPrepareGetCallAddr: int64)
    (proxyPrepareSetCallAddr: int64)
    (fnApplyAddr: int64)
    (invokeAccessorGetterAddr: int64)
    (invokeAccessorSetterAddr: int64)
    : Builtin list =
    defineBuiltins <@
        let baseline_named_get (receiver: int64) (nameStr: int64) =
            let proxyCall = callIndirect2 proxyPrepareGetCallAddr receiver nameStr
            if proxyCall <> 3L then
                let pkgAbs = proxyCall + QMarkers.heapBase()
                let fn = int64 (load32i(pkgAbs + 8L))
                let thisArg = int64 (load32i(pkgAbs + 12L))
                let args = int64 (load32i(pkgAbs + 16L))
                callIndirect3 fnApplyAddr fn thisArg args
            else
                let value = callIndirect2 objGetByNameAddr receiver nameStr
                if value = 7L then callIndirect1 invokeAccessorGetterAddr value else value

        let baseline_named_set (receiver: int64) (nameStr: int64) (value: int64) =
            let proxyCall = callIndirect3 proxyPrepareSetCallAddr receiver nameStr value
            if proxyCall <> 3L then
                let pkgAbs = proxyCall + QMarkers.heapBase()
                let fn = int64 (load32i(pkgAbs + 8L))
                let thisArg = int64 (load32i(pkgAbs + 12L))
                let args = int64 (load32i(pkgAbs + 16L))
                callIndirect3 fnApplyAddr fn thisArg args |> ignore
                value
            else
                let result = callIndirect3 objSetPropAddr receiver nameStr value
                if result = 7L then callIndirect1 invokeAccessorSetterAddr result |> ignore
                value

        0L
    @>

/// ToPrimitive-string: look up toString on an object and call it.
/// Returns a tagged JS string value, or falls back to "[object Object]".
/// obj must be a tagged heap object (heap tag 2 = Object).
let createToPrimitiveStringBuiltin (ctxAddr: int64) : Builtin =
    let quot = <@
        fun (obj: int64) ->
            let tag = obj &&& 7L
            if tag = 0L && obj <> 0L then
                let candidate = obj_get_by_name obj (int64 (Str.literal "toString"))
                if candidate > 0L && (candidate &&& 7L) = 0L then
                    let mutable funcAbs = candidate + QMarkers.heapBase()
                    let mutable funcTag = load8i funcAbs
                    while funcTag = 7L do
                        let fwd = int64 (load32i(funcAbs + 4L))
                        funcAbs <- fwd + QMarkers.heapBase()
                        funcTag <- load8i funcAbs
                    if funcTag = 3L then candidate else 0L
                else
                    0L
            else
                0L
    @>
    defineBuiltin "to_primitive_string" quot.Raw

/// ToPrimitive-number: look up valueOf on an object and return the closure.
/// Returns the valueOf closure heap offset if found, or 0 if not found.
/// obj must be a tagged heap object (heap tag 2 = Object).
let createToPrimitiveNumberBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let flagsFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("Flags"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let maxPB = int64 MaxPropsPerBlock
    let valueOfHash = hashPropertyName "valueOf"

    let quot = <@
        fun (obj: int64) ->
            let tag = obj &&& 7L
            if tag = 0L && obj <> 0L then
                let mutable absPtr = obj + QMarkers.heapBase()
                let mutable heapTag = load8i absPtr
                while heapTag = 7L do
                    let fwd = int64 (load32i(absPtr + 4L))
                    absPtr <- fwd + QMarkers.heapBase()
                    heapTag <- load8i absPtr
                if heapTag = 2L then
                    let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                    let mutable found = 0L
                    let mutable curAbs = absPtr
                    let mutable walking = 1L
                    while walking = 1L && found = 0L do
                        let shapeId = int64 (load32i(curAbs + 4L))
                        let tableIndex = shapeId >>> 8
                        let descAddr = shapeTableBase + tableIndex * shapeDescSize
                        let propCount = int64 (load32i(descAddr + propCountFieldOffset))
                        let mutable blk = descAddr
                        let mutable bj = 0L
                        let mutable ci = 0L
                        while ci < propCount && found = 0L do
                            if bj >= maxPB then
                                blk <- load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                                bj <- 0L
                            let pd = blk + shapeHeaderSize + bj * propDescSize
                            let h = load64i(pd + descNameHashOffset)
                            if h = valueOfHash then
                                let si = (int64 (load32i(pd + descSlotIndexOffset))) &&& 0xFFFFL
                                let slotVal = int64 (load32i(int64 (load32i(curAbs + 8L)) + QMarkers.heapBase() + 4L + si * 4L))
                                if slotVal > 0L && (slotVal &&& 7L) = 0L then
                                    let funcAbs = slotVal + QMarkers.heapBase()
                                    let funcHT = load8i funcAbs
                                    if funcHT = 3L then
                                        found <- slotVal
                            bj <- bj + 1L
                            ci <- ci + 1L
                        if found = 0L then
                            let flags = int64 (load32i(descAddr + flagsFieldOffset))
                            if (flags &&& 1L) = 1L then
                                let protoOff = int64 (load32i(int64 (load32i(curAbs + 8L)) + QMarkers.heapBase() + 4L))
                                if protoOff > 0L && (protoOff &&& 7L) = 0L then
                                    let mutable protoAbs = protoOff + QMarkers.heapBase()
                                    let mutable protoHT = load8i protoAbs
                                    while protoHT = 7L do
                                        let fwd2 = int64 (load32i(protoAbs + 4L))
                                        protoAbs <- fwd2 + QMarkers.heapBase()
                                        protoHT <- load8i protoAbs
                                    if protoHT = 2L then
                                        curAbs <- protoAbs
                                    else
                                        walking <- 0L
                                else
                                    walking <- 0L
                            else
                                walking <- 0L
                    found
                else
                    0L
            else
                0L
    @>
    defineBuiltin "to_primitive_number" quot.Raw

/// JS `+` slow path with JIT-side ToPrimitive before the primitive
/// add/stringification builtin. Baseline-v4 reaches this directly for any
/// non-Smi operand.
let createJsAddSlowRuntimeBuiltin (fnApplyAddr: int64) (jsAddSlowAddr: int64) : Builtin =
    let quot = <@
        fun (a: int64) (b: int64) ->
            let normalizeHeapBits (bits: int64) =
                if bits = 0L || (bits &&& 7L) <> 0L then bits
                else
                    let mutable live = bits
                    let mutable abs = toAbsolute (int32 live)
                    let mutable tag = int64 (JsString.tag (JsString.header abs))
                    while tag = 7L do
                        let fwd = JsForwarding.forwarded (JsForwarding.header abs)
                        live <- int64 fwd
                        abs <- toAbsolute fwd
                        tag <- int64 (JsString.tag (JsString.header abs))
                    live

            let heapTagOf (bits: int64) =
                let live = normalizeHeapBits bits
                if live = 0L || (live &&& 7L) <> 0L then
                    -1L
                else
                    int64 (JsString.tag (JsString.header (toAbsolute (int32 live))))

            let isCallable (value: int64) =
                let live = normalizeHeapBits value
                live <> 0L && (live &&& 7L) = 0L && heapTagOf live = 3L

            let isPrimitive (value: int64) =
                let tag = value &&& 7L
                if value = 0L || tag <> 0L then
                    true
                else
                    let ht = heapTagOf value
                    ht = 0L || ht = 1L || ht = 5L

            let isObjectLike (value: int64) =
                let ht = heapTagOf value
                ht = 2L || ht = 3L || ht = 4L || ht = 6L

            let callMethod0 (target: int64) (methodName: int64) =
                let fn = obj_get_by_name target methodName
                if isCallable fn then
                    let result = callIndirect3 fnApplyAddr (normalizeHeapBits fn) target (int64 jsUndefined)
                    if isPrimitive result then result else target
                else
                    target

            let toPrimitiveDefault (value: int64) =
                if isObjectLike value then
                    let afterValueOf = callMethod0 value (int64 (Str.literal "valueOf"))
                    if isPrimitive afterValueOf then
                        afterValueOf
                    else
                        callMethod0 value (int64 (Str.literal "toString"))
                else
                    value

            let liveA = normalizeHeapBits a
            let liveB = normalizeHeapBits b
            if liveA <> 0L && (liveA &&& 7L) = 0L && liveB <> 0L && (liveB &&& 7L) = 0L then
                let absA = toAbsolute (int32 liveA)
                let absB = toAbsolute (int32 liveB)
                let hdrA = JsString.header absA
                let hdrB = JsString.header absB
                if int64 (JsString.tag hdrA) = 1L && int64 (JsString.tag hdrB) = 1L then
                    let lenA = int64 (JsString.length hdrA)
                    let lenB = int64 (JsString.length hdrB)
                    let newStr = Str.create (lenA + lenB)
                    Str.copy newStr 0L absA 0L lenA
                    Str.copy newStr lenA absB 0L lenB
                    int64 (Str.finish newStr)
                else
                    callIndirect2 jsAddSlowAddr (toPrimitiveDefault a) (toPrimitiveDefault b)
            else
                callIndirect2 jsAddSlowAddr (toPrimitiveDefault a) (toPrimitiveDefault b)
    @>
    defineBuiltin "js_add_slow_runtime" quot.Raw

let createJsToNumberRuntimeBuiltin (fnApplyAddr: int64) (toNumberAddr: int64) : Builtin =
    let quot = <@
        fun (value: int64) ->
            let normalizeHeapBits (bits: int64) =
                if bits = 0L || (bits &&& 7L) <> 0L then bits
                else
                    let mutable live = bits
                    let mutable abs = live + QMarkers.heapBase()
                    let mutable tag = int64 (load8i abs)
                    while tag = 7L do
                        live <- int64 (load32i(abs + 4L))
                        abs <- live + QMarkers.heapBase()
                        tag <- int64 (load8i abs)
                    live

            let heapTagOf (bits: int64) =
                let live = normalizeHeapBits bits
                if live = 0L || (live &&& 7L) <> 0L then
                    -1L
                else
                    int64 (load8i(live + QMarkers.heapBase()))

            let isCallable (candidate: int64) =
                let live = normalizeHeapBits candidate
                live <> 0L && (live &&& 7L) = 0L && heapTagOf live = 3L

            let isPrimitive (candidate: int64) =
                let tag = candidate &&& 7L
                if candidate = 0L || tag <> 0L then
                    true
                else
                    let ht = heapTagOf candidate
                    ht = 0L || ht = 1L || ht = 5L

            let isObjectLike (candidate: int64) =
                let ht = heapTagOf candidate
                ht = 2L || ht = 3L || ht = 4L || ht = 6L

            let callMethod0 (target: int64) (methodName: int64) =
                let fn = obj_get_by_name target methodName
                if isCallable fn then
                    let result = callIndirect3 fnApplyAddr (normalizeHeapBits fn) target (int64 jsUndefined)
                    if isPrimitive result then result else target
                else
                    target

            let toPrimitiveNumber (candidate: int64) =
                if isObjectLike candidate then
                    let afterValueOf = callMethod0 candidate (int64 (Str.literal "valueOf"))
                    if isPrimitive afterValueOf then
                        afterValueOf
                    else
                        callMethod0 candidate (int64 (Str.literal "toString"))
                else
                    candidate

            callIndirect1 toNumberAddr (toPrimitiveNumber value)
    @>
    defineBuiltin "to_number_runtime" quot.Raw

let createJsNumericSlowRuntimeBuiltin (name: string) (fnApplyAddr: int64) (slowAddr: int64) : Builtin =
    let quot = <@
        fun (a: int64) (b: int64) ->
            let normalizeHeapBits (bits: int64) =
                if bits = 0L || (bits &&& 7L) <> 0L then bits
                else
                    let mutable live = bits
                    let mutable abs = live + QMarkers.heapBase()
                    let mutable tag = int64 (load8i abs)
                    while tag = 7L do
                        live <- int64 (load32i(abs + 4L))
                        abs <- live + QMarkers.heapBase()
                        tag <- int64 (load8i abs)
                    live

            let heapTagOf (bits: int64) =
                let live = normalizeHeapBits bits
                if live = 0L || (live &&& 7L) <> 0L then
                    -1L
                else
                    int64 (load8i(live + QMarkers.heapBase()))

            let isCallable (candidate: int64) =
                let live = normalizeHeapBits candidate
                live <> 0L && (live &&& 7L) = 0L && heapTagOf live = 3L

            let isPrimitive (candidate: int64) =
                let tag = candidate &&& 7L
                if candidate = 0L || tag <> 0L then
                    true
                else
                    let ht = heapTagOf candidate
                    ht = 0L || ht = 1L || ht = 5L

            let isObjectLike (candidate: int64) =
                let ht = heapTagOf candidate
                ht = 2L || ht = 3L || ht = 4L || ht = 6L

            let callMethod0 (target: int64) (methodName: int64) =
                let fn = obj_get_by_name target methodName
                if isCallable fn then
                    let result = callIndirect3 fnApplyAddr (normalizeHeapBits fn) target (int64 jsUndefined)
                    if isPrimitive result then result else target
                else
                    target

            let toPrimitiveNumber (candidate: int64) =
                if isObjectLike candidate then
                    let afterValueOf = callMethod0 candidate (int64 (Str.literal "valueOf"))
                    if isPrimitive afterValueOf then
                        afterValueOf
                    else
                        callMethod0 candidate (int64 (Str.literal "toString"))
                else
                    candidate

            callIndirect2 slowAddr (toPrimitiveNumber a) (toPrimitiveNumber b)
    @>
    defineBuiltin name quot.Raw


/// Object.keys: return array of own property name strings
/// Parameters: obj (heap offset)
/// Returns: array of strings (heap offset)
let createObjKeysBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let descNameStrOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let maxPB = int64 MaxPropsPerBlock

    let quot = <@
        fun (obj: int64) ->
            let isSymbolName (nameStr: int32) =
                let nameBits = int64 nameStr
                if (nameBits &&& 7L) <> 0L || nameBits = 0L then
                    false
                else
                    let s = Str.open_ nameStr
                    let slen = Str.length s
                    let isWellKnownSymbolKey =
                        slen = 3L &&
                        Str.get s 0L = 0x40L &&
                        Str.get s 1L = 0x40L &&
                        Str.get s 2L >= 0x31L &&
                        Str.get s 2L <= 0x34L
                    let mutable isInternalSymbolKey =
                        slen > 3L &&
                        Str.get s 0L = 0x40L &&
                        Str.get s 1L = 0x40L &&
                        Str.get s 2L = 0x73L
                    let mutable symOffset = 0L
                    let mutable i = 3L
                    while isInternalSymbolKey && i < slen do
                        let ch = Str.get s i
                        if ch < 0x30L || ch > 0x39L then isInternalSymbolKey <- false
                        else
                            let digit = ch - 0x30L
                            if symOffset > (9223372036854775807L - digit) / 10L then isInternalSymbolKey <- false
                            else symOffset <- symOffset * 10L + digit
                        i <- i + 1L
                    if isInternalSymbolKey then
                        if symOffset = 0L || (symOffset &&& 7L) <> 0L then
                            isInternalSymbolKey <- false
                        else
                            let heapBase = QMarkers.heapBase()
                            let allocPtr = load64i(ctxAddr + 0L)
                            let mutable symAbs = symOffset + heapBase
                            if symAbs < heapBase || symAbs + 8L > allocPtr then
                                isInternalSymbolKey <- false
                            else
                                let mutable symTag = load8i symAbs
                                while isInternalSymbolKey && symTag = 7L do
                                    symOffset <- int64 (load32i(symAbs + 4L))
                                    symAbs <- symOffset + heapBase
                                    if symAbs < heapBase || symAbs + 8L > allocPtr then
                                        isInternalSymbolKey <- false
                                    else
                                        symTag <- load8i symAbs
                                if isInternalSymbolKey && symTag <> 5L then isInternalSymbolKey <- false
                    isWellKnownSymbolKey || isInternalSymbolKey

            let isHiddenAccessorName (nameStr: int32) =
                let nameBits = int64 nameStr
                if (nameBits &&& 7L) <> 0L || nameBits = 0L then
                    false
                else
                    let s = Str.open_ nameStr
                    let slen = Str.length s
                    slen >= 6L &&
                    Str.get s 0L = 0x5FL &&
                    Str.get s 1L = 0x5FL &&
                        Str.get s 5L = 0x5FL &&
                        ((Str.get s 2L = 0x67L && Str.get s 3L = 0x65L && Str.get s 4L = 0x74L) ||
                         (Str.get s 2L = 0x73L && Str.get s 3L = 0x65L && Str.get s 4L = 0x74L))

            let isFunctionInternalProtoName (nameStr: int32) =
                let mutable nameBits = int64 nameStr
                if (nameBits &&& 7L) <> 0L || nameBits = 0L then
                    false
                else
                    let mutable abs = nameBits + QMarkers.heapBase()
                    let mutable heapTag = load8i abs
                    while heapTag = 7L do
                        nameBits <- int64 (load32i(abs + 4L))
                        abs <- nameBits + QMarkers.heapBase()
                        heapTag <- load8i abs
                    if heapTag <> 1L then
                        false
                    else
                        let s = Str.open_ (int32 nameBits)
                        Str.length s = 9L &&
                        Str.get s 0L = 0x5FL &&
                        Str.get s 1L = 0x5FL &&
                        Str.get s 2L = 0x70L &&
                        Str.get s 3L = 0x72L &&
                        Str.get s 4L = 0x6FL &&
                        Str.get s 5L = 0x74L &&
                        Str.get s 6L = 0x6FL &&
                        Str.get s 7L = 0x5FL &&
                        Str.get s 8L = 0x5FL

            let isFunctionPrototypeName (nameStr: int32) =
                let mutable nameBits = int64 nameStr
                if (nameBits &&& 7L) <> 0L || nameBits = 0L then
                    false
                else
                    let mutable abs = nameBits + QMarkers.heapBase()
                    let mutable heapTag = load8i abs
                    while heapTag = 7L do
                        nameBits <- int64 (load32i(abs + 4L))
                        abs <- nameBits + QMarkers.heapBase()
                        heapTag <- load8i abs
                    if heapTag <> 1L then
                        false
                    else
                        let s = Str.open_ (int32 nameBits)
                        Str.length s = 9L &&
                        Str.get s 0L = 0x70L &&
                        Str.get s 1L = 0x72L &&
                        Str.get s 2L = 0x6FL &&
                        Str.get s 3L = 0x74L &&
                        Str.get s 4L = 0x6FL &&
                        Str.get s 5L = 0x74L &&
                        Str.get s 6L = 0x79L &&
                        Str.get s 7L = 0x70L &&
                        Str.get s 8L = 0x65L

            let tag = obj &&& 7L
            if tag = 0L && obj <> 0L then
                let mutable absPtr = obj + QMarkers.heapBase()
                // Follow forwarding pointers
                let mutable fwdTagK = int64 (load32i absPtr) &&& 0xFFL
                while fwdTagK = 7L do
                    let fwdK = int64 (load32i(absPtr + 4L))
                    absPtr <- fwdK + QMarkers.heapBase()
                    fwdTagK <- int64 (load32i absPtr) &&& 0xFFL
                let heapTag = load8i absPtr
                let fromFunction = heapTag = 3L
                // For functions (tag=3), redirect to companion object
                let actualObj =
                    if heapTag = 3L then
                        let companionRaw = int64 (load32i(absPtr + 8L))
                        if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then companionRaw
                        else 0L  // no companion, return empty
                    else obj
                if actualObj <> 0L then
                    let mutable actualAbsPtr = actualObj + QMarkers.heapBase()
                    // Follow forwarding pointers on actual object
                    let mutable fwdTagA = int64 (load32i actualAbsPtr) &&& 0xFFL
                    while fwdTagA = 7L do
                        let fwdA = int64 (load32i(actualAbsPtr + 4L))
                        actualAbsPtr <- fwdA + QMarkers.heapBase()
                        fwdTagA <- int64 (load32i actualAbsPtr) &&& 0xFFL
                    let actualHeapTag = load8i actualAbsPtr
                    if actualHeapTag = 2L then
                        let shapeId = int64 (load32i(actualAbsPtr + 4L))
                        let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                        let descHdr = shapeTableBase + (shapeId >>> 8) * shapeDescSize
                        let propCount = int64 (load32i(descHdr + propCountOffset))
                        // First pass: count non-symbol properties
                        let mutable blk0 = descHdr
                        let mutable j0 = 0L
                        let mutable i0 = 0L
                        let mutable keyCount = 0L
                        let mutable shapeHasFunctionPrototype = 0L
                        let mutable shapeFunctionPrototypeKey = 0
                        while i0 < propCount do
                            if j0 >= maxPB then
                                blk0 <- load64i(blk0 + shapeHeaderSize + maxPB * propDescSize)
                                j0 <- 0L
                            let pd0 = blk0 + shapeHeaderSize + j0 * propDescSize
                            let rawSI0 = int64 (load32i(pd0 + descSlotIndexOffset))
                            let si0 = rawSI0 &&& 0xFFFFL
                            let slotVal0 = int64 (load32i(int64 (load32i(actualAbsPtr + 8L)) + QMarkers.heapBase() + 4L + si0 * 4L))
                            let rawFlags0 = (rawSI0 >>> 16) &&& 0xFFL
                            let effFlags0 =
                                if (rawFlags0 &&& 0x80L) <> 0L then rawFlags0 &&& 0x7FL
                                else 7L
                            let hasAccessor0 = (effFlags0 &&& 0x18L) <> 0L
                            let ns0 = load32i(pd0 + descNameStrOffset)
                            if (slotVal0 <> 7L || hasAccessor0) &&
                               not (isSymbolName ns0) &&
                               not (isHiddenAccessorName ns0) &&
                               not (fromFunction && isFunctionInternalProtoName ns0) then
                                if fromFunction && isFunctionPrototypeName ns0 then
                                    shapeHasFunctionPrototype <- 1L
                                    shapeFunctionPrototypeKey <- ns0
                                keyCount <- keyCount + 1L
                            j0 <- j0 + 1L
                            i0 <- i0 + 1L
                        // Dynamic-map keys, including function companions. Appended
                        // after shape props (shape-then-map).
                        let mapCount =
                            if heapTag = 2L || fromFunction then objDynMapLiveCount actualObj else 0L
                        let mutable functionPrototypeFirst = shapeHasFunctionPrototype
                        let mutable functionPrototypeKey = shapeFunctionPrototypeKey
                        if fromFunction && functionPrototypeFirst = 0L then
                            let mutable scanMi = 0L
                            while scanMi < mapCount && functionPrototypeFirst = 0L do
                                let mk = int32 (objDynMapEntryAt actualObj scanMi 0L)
                                if isFunctionPrototypeName mk then
                                    functionPrototypeFirst <- 1L
                                    functionPrototypeKey <- mk
                                scanMi <- scanMi + 1L
                        let arr = Arr.create (keyCount + mapCount)
                        let arrVal = Arr.finish arr
                        // Second pass: collect non-symbol property names
                        let mutable blk = descHdr
                        let mutable j = 0L
                        let mutable i = 0L
                        let mutable ki = 0L
                        if functionPrototypeFirst <> 0L then
                            Arr.set arr ki functionPrototypeKey
                            ki <- ki + 1L
                        while i < propCount do
                            if j >= maxPB then
                                blk <- load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                                j <- 0L
                            let pd = blk + shapeHeaderSize + j * propDescSize
                            let rawSI = int64 (load32i(pd + descSlotIndexOffset))
                            let si = rawSI &&& 0xFFFFL
                            let slotVal = int64 (load32i(int64 (load32i(actualAbsPtr + 8L)) + QMarkers.heapBase() + 4L + si * 4L))
                            let rawFlags = (rawSI >>> 16) &&& 0xFFL
                            let effFlags =
                                if (rawFlags &&& 0x80L) <> 0L then rawFlags &&& 0x7FL
                                else 7L
                            let hasAccessor = (effFlags &&& 0x18L) <> 0L
                            let nameStr = load32i(pd + descNameStrOffset)
                            if (slotVal <> 7L || hasAccessor) &&
                               not (isSymbolName nameStr) &&
                               not (isHiddenAccessorName nameStr) &&
                               not (fromFunction && isFunctionInternalProtoName nameStr) &&
                               not (functionPrototypeFirst <> 0L && isFunctionPrototypeName nameStr) then
                                Arr.set arr ki nameStr
                                ki <- ki + 1L
                            j <- j + 1L
                            i <- i + 1L
                        // Append dynamic-map keys.
                        let mutable mi = 0L
                        while mi < mapCount do
                            let mapKey = int32 (objDynMapEntryAt actualObj mi 0L)
                            if not (functionPrototypeFirst <> 0L && isFunctionPrototypeName mapKey) then
                                Arr.set arr ki mapKey
                                ki <- ki + 1L
                            mi <- mi + 1L
                        Arr.setLength arr ki
                        int64 arrVal
                    else int64 (Arr.finish (Arr.create 0L))
                else int64 (Arr.finish (Arr.create 0L))
            else int64 (Arr.finish (Arr.create 0L))
    @>
    defineBuiltin "obj_keys" quot.Raw

/// Object.getOwnPropertySymbols: return array of own symbol property keys for an object.
/// Parameters: obj (heap offset)
/// Returns: array containing heap Symbol values and encoded well-known symbol immediates.
let createObjSymbolKeysBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let descNameStrOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let maxPB = int64 MaxPropsPerBlock

    let quot = <@
        fun (obj: int64) ->
            let resolveOrdinaryObject (bits: int64) =
                let tag = bits &&& 7L
                if tag = 0L && bits <> 0L then
                    let mutable absPtr = bits + QMarkers.heapBase()
                    let mutable heapTag = load8i absPtr
                    while heapTag = 7L do
                        let fwdOff = int64 (load32i (absPtr + 4L))
                        absPtr <- fwdOff + QMarkers.heapBase()
                        heapTag <- load8i absPtr
                    if heapTag = 3L then
                        let companionRaw = int64 (load32i(absPtr + 8L))
                        if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then
                            let mutable actualAbsPtr = companionRaw + QMarkers.heapBase()
                            let mutable actualHeapTag = load8i actualAbsPtr
                            while actualHeapTag = 7L do
                                let fwdOff = int64 (load32i (actualAbsPtr + 4L))
                                actualAbsPtr <- fwdOff + QMarkers.heapBase()
                                actualHeapTag <- load8i actualAbsPtr
                            if actualHeapTag = 2L then actualAbsPtr else 0L
                        else 0L
                    elif heapTag = 2L then absPtr
                    else 0L
                else 0L

            let isSymbolName (nameStr: int32) =
                let mutable nameBits = int64 nameStr
                if (nameBits &&& 7L) <> 0L || nameBits = 0L then
                    false
                else
                    let mutable abs = nameBits + QMarkers.heapBase()
                    let mutable heapTag = load8i abs
                    while heapTag = 7L do
                        nameBits <- int64 (load32i(abs + 4L))
                        abs <- nameBits + QMarkers.heapBase()
                        heapTag <- load8i abs
                    if heapTag = 5L then
                        true
                    elif heapTag = 1L then
                        let s = Str.open_ (int32 nameBits)
                        let slen = Str.length s
                        let isWellKnownSymbolKey =
                            slen = 3L &&
                            Str.get s 0L = 0x40L &&
                            Str.get s 1L = 0x40L &&
                            Str.get s 2L >= 0x31L &&
                            Str.get s 2L <= 0x34L
                        let mutable isInternalSymbolKey =
                            slen > 3L &&
                            Str.get s 0L = 0x40L &&
                            Str.get s 1L = 0x40L &&
                            Str.get s 2L = 0x73L
                        let mutable symOffset = 0L
                        let mutable i = 3L
                        while isInternalSymbolKey && i < slen do
                            let ch = Str.get s i
                            if ch < 0x30L || ch > 0x39L then isInternalSymbolKey <- false
                            else
                                let digit = ch - 0x30L
                                if symOffset > (9223372036854775807L - digit) / 10L then isInternalSymbolKey <- false
                                else symOffset <- symOffset * 10L + digit
                            i <- i + 1L
                        if isInternalSymbolKey then
                            if symOffset = 0L || (symOffset &&& 7L) <> 0L then
                                isInternalSymbolKey <- false
                            else
                                let heapBase = QMarkers.heapBase()
                                let allocPtr = load64i(ctxAddr + 0L)
                                let mutable symAbs = symOffset + heapBase
                                if symAbs < heapBase || symAbs + 8L > allocPtr then
                                    isInternalSymbolKey <- false
                                else
                                    let mutable symTag = load8i symAbs
                                    while isInternalSymbolKey && symTag = 7L do
                                        symOffset <- int64 (load32i(symAbs + 4L))
                                        symAbs <- symOffset + heapBase
                                        if symAbs < heapBase || symAbs + 8L > allocPtr then
                                            isInternalSymbolKey <- false
                                        else
                                            symTag <- load8i symAbs
                                    if isInternalSymbolKey && symTag <> 5L then isInternalSymbolKey <- false
                        isWellKnownSymbolKey || isInternalSymbolKey
                    else
                        false

            let absPtr = resolveOrdinaryObject obj
            if absPtr <> 0L then
                    let shapeId = int64 (load32i(absPtr + 4L))
                    let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                    let descHdr = shapeTableBase + (shapeId >>> 8) * shapeDescSize
                    let propCount = int64 (load32i(descHdr + propCountOffset))
                    // First pass: count present own symbol properties.
                    let mutable blk0 = descHdr
                    let mutable j0 = 0L
                    let mutable i0 = 0L
                    let mutable keyCount = 0L
                    while i0 < propCount do
                        if j0 >= maxPB then
                            blk0 <- load64i(blk0 + shapeHeaderSize + maxPB * propDescSize)
                            j0 <- 0L
                        let pd0 = blk0 + shapeHeaderSize + j0 * propDescSize
                        let rawSI0 = int64 (load32i(pd0 + descSlotIndexOffset))
                        let si0 = rawSI0 &&& 0xFFFFL
                        let slotVal0 = int64 (load32i(int64 (load32i(absPtr + 8L)) + QMarkers.heapBase() + 4L + si0 * 4L))
                        let rawFlags0 = (rawSI0 >>> 16) &&& 0xFFL
                        let effFlags0 =
                            if (rawFlags0 &&& 0x80L) <> 0L then rawFlags0 &&& 0x7FL
                            else 7L
                        let hasAccessor0 = (effFlags0 &&& 0x18L) <> 0L
                        let nameStr0 = load32i(pd0 + descNameStrOffset)
                        if (slotVal0 <> 7L || hasAccessor0) && isSymbolName nameStr0 then
                            keyCount <- keyCount + 1L
                        j0 <- j0 + 1L
                        i0 <- i0 + 1L
                    let arr = Arr.create keyCount
                    // Second pass: collect symbol property key strings
                    let mutable blk = descHdr
                    let mutable j = 0L
                    let mutable i = 0L
                    let mutable ki = 0L
                    while i < propCount do
                        if j >= maxPB then
                            blk <- load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                            j <- 0L
                        let pd = blk + shapeHeaderSize + j * propDescSize
                        let rawSI = int64 (load32i(pd + descSlotIndexOffset))
                        let si = rawSI &&& 0xFFFFL
                        let slotVal = int64 (load32i(int64 (load32i(absPtr + 8L)) + QMarkers.heapBase() + 4L + si * 4L))
                        let rawFlags = (rawSI >>> 16) &&& 0xFFL
                        let effFlags =
                            if (rawFlags &&& 0x80L) <> 0L then rawFlags &&& 0x7FL
                            else 7L
                        let hasAccessor = (effFlags &&& 0x18L) <> 0L
                        let nameStr = load32i(pd + descNameStrOffset)
                        if (slotVal <> 7L || hasAccessor) && isSymbolName nameStr then
                            Arr.set arr ki nameStr
                            ki <- ki + 1L
                        j <- j + 1L
                        i <- i + 1L
                    int64 (Arr.finish arr)
            else int64 (Arr.finish (Arr.create 0L))
    @>
    defineBuiltin "obj_symbol_keys" quot.Raw

/// Object.values: return array of own property values
/// Parameters: obj (heap offset)
/// Returns: array of values (heap offset)
let createObjValuesBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let maxPB = int64 MaxPropsPerBlock

    let quot = <@
        fun (obj: int64) ->
            let tag = obj &&& 7L
            if tag = 0L && obj <> 0L then
                let mutable absPtr = obj + QMarkers.heapBase()
                // Follow forwarding pointers
                let mutable fwdTagV = int64 (load32i absPtr) &&& 0xFFL
                while fwdTagV = 7L do
                    let fwdV = int64 (load32i(absPtr + 4L))
                    absPtr <- fwdV + QMarkers.heapBase()
                    fwdTagV <- int64 (load32i absPtr) &&& 0xFFL
                let heapTag = load8i absPtr
                if heapTag = 2L then
                    let shapeId = int64 (load32i(absPtr + 4L))
                    let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                    let descHdr = shapeTableBase + (shapeId >>> 8) * shapeDescSize
                    let propCount = int64 (load32i(descHdr + propCountOffset))
                    let mapCount = objDynMapLiveCount obj
                    let arr = Arr.create (propCount + mapCount)
                    let arrVal = Arr.finish arr
                    let mutable blk = descHdr
                    let mutable bj = 0L
                    let mutable i = 0L
                    let mutable vi = 0L
                    while i < propCount do
                        if bj >= maxPB then
                            blk <- load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                            bj <- 0L
                        let pd = blk + shapeHeaderSize + bj * propDescSize
                        let rawSI = int64 (load32i(pd + descSlotIndexOffset))
                        let slotIdx = rawSI &&& 0xFFFFL
                        let rawFlags = (rawSI >>> 16) &&& 0xFFL
                        let isEnum =
                            if (rawFlags &&& 0x80L) <> 0L then (rawFlags &&& 0x2L) <> 0L
                            else true
                        if isEnum then
                            let value = load32i(int64 (load32i(absPtr + 8L)) + QMarkers.heapBase() + 4L + slotIdx * 4L)
                            let arrNow = Arr.open_ arrVal
                            Arr.set arrNow vi value
                            vi <- vi + 1L
                        bj <- bj + 1L
                        i <- i + 1L
                    let mutable mvi = 0L
                    while mvi < mapCount do
                        let rawFlags = objDynMapEntryAt obj mvi 2L
                        if (rawFlags &&& 0x2L) <> 0L then
                            let arrNow = Arr.open_ arrVal
                            Arr.set arrNow vi (int32 (objDynMapEntryAt obj mvi 1L))
                            vi <- vi + 1L
                        mvi <- mvi + 1L
                    let arrNow = Arr.open_ arrVal
                    Arr.setLength arrNow vi
                    int64 arrVal
                else int64 (Arr.finish (Arr.create 0L))
            else int64 (Arr.finish (Arr.create 0L))
    @>
    defineBuiltin "obj_values" quot.Raw

/// Object.entries: return array of [key, value] pairs
/// Parameters: obj (heap offset)
/// Returns: array of 2-element arrays (heap offset)
let createObjEntriesBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let shapeDescSize = int64 ShapeDescriptorSize

    let quot = <@
        fun (obj: int64) ->
            let tag = obj &&& 7L
            if tag = 0L && obj <> 0L then
                let mutable absPtr = obj + QMarkers.heapBase()
                // Follow forwarding pointers
                let mutable fwdTagE = int64 (load32i absPtr) &&& 0xFFL
                while fwdTagE = 7L do
                    let fwdE = int64 (load32i(absPtr + 4L))
                    absPtr <- fwdE + QMarkers.heapBase()
                    fwdTagE <- int64 (load32i absPtr) &&& 0xFFL
                let heapTag = load8i absPtr
                if heapTag = 2L then
                    let shapeId = int64 (load32i(absPtr + 4L))
                    let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                    let descHdr = Shape.header (shapeTableBase + (shapeId >>> 8) * shapeDescSize)
                    let propCount = int64 (Shape.propCountPtr descHdr |> deref)
                    let mapCount = objDynMapLiveCount obj
                    let outer = Arr.create (propCount + mapCount)
                    let outerVal = Arr.finish outer
                    let mutable blk = descHdr
                    let mutable bj = 0L
                    let mutable i = 0L
                    let mutable oi = 0L
                    while i < propCount do
                        if bj >= int64 Sizes.ShapePropsPerBlock then
                            blk <- Shape.nextBlockPtr blk |> deref |> Shape.header
                            bj <- 0L
                        let pd = Shape.propPtr blk bj
                        let rawSI = int64 (ShapeProp.slotIndexPtr pd |> deref)
                        let slotIdx = rawSI &&& 0xFFFFL
                        let rawFlags = (rawSI >>> 16) &&& 0xFFL
                        let isEnum =
                            if (rawFlags &&& 0x80L) <> 0L then (rawFlags &&& 0x2L) <> 0L
                            else true
                        if isEnum then
                            let nameStr = ShapeProp.nameStrPtr pd |> deref
                            let value = load32i(int64 (load32i(absPtr + 8L)) + QMarkers.heapBase() + 4L + slotIdx * 4L)
                            let pair = Arr.create 2L
                            Arr.set pair 0L nameStr
                            Arr.set pair 1L value
                            Arr.setLength pair 2L
                            let pairVal = Arr.finish pair
                            let outerNow = Arr.open_ outerVal
                            Arr.set outerNow oi pairVal
                            oi <- oi + 1L
                        bj <- bj + 1L
                        i <- i + 1L
                    let mutable mei = 0L
                    while mei < mapCount do
                        let rawFlags = objDynMapEntryAt obj mei 2L
                        if (rawFlags &&& 0x2L) <> 0L then
                            let mk = int32 (objDynMapEntryAt obj mei 0L)
                            let mv = int32 (objDynMapEntryAt obj mei 1L)
                            let pair = Arr.create 2L
                            Arr.set pair 0L mk
                            Arr.set pair 1L mv
                            Arr.setLength pair 2L
                            let pairVal = Arr.finish pair
                            let outerNow = Arr.open_ outerVal
                            Arr.set outerNow oi pairVal
                            oi <- oi + 1L
                        mei <- mei + 1L
                    let outerNow = Arr.open_ outerVal
                    Arr.setLength outerNow oi
                    int64 outerVal
                else int64 (Arr.finish (Arr.create 0L))
            else int64 (Arr.finish (Arr.create 0L))
    @>
    defineBuiltin "obj_entries" quot.Raw

/// Object.assign: copy properties from source to target
/// Parameters: target (heap offset), source (heap offset)
/// Returns: target (heap offset)
/// Uses callIndirect to call __obj_set_prop for each property
let createObjAssignBuiltin (ctxAddr: int64) (objGetByNameAddr: int64) (objSetPropAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let computedFlagAddr = computedKeyWriteFlagAddr

    let quot = <@
        fun (target: int64) (source: int64) ->
            let tag = source &&& 7L
            if tag = 0L && source <> 0L then
                let mutable absPtr = source + QMarkers.heapBase()
                // Follow forwarding pointers
                let mutable fwdTagAs = int64 (load32i absPtr) &&& 0xFFL
                while fwdTagAs = 7L do
                    let fwdAs = int64 (load32i(absPtr + 4L))
                    absPtr <- fwdAs + QMarkers.heapBase()
                    fwdTagAs <- int64 (load32i absPtr) &&& 0xFFL
                let heapTag = load8i absPtr
                if heapTag = 2L then
                    let shapeId = int64 (load32i(absPtr + 4L))
                    let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                    let descHdr = Shape.header (shapeTableBase + (shapeId >>> 8) * shapeDescSize)
                    let propCount = int64 (Shape.propCountPtr descHdr |> deref)
                    let mutable blk = descHdr
                    let mutable bj = 0L
                    let mutable i = 0L
                    while i < propCount do
                        if bj >= int64 Sizes.ShapePropsPerBlock then
                            blk <- Shape.nextBlockPtr blk |> deref |> Shape.header
                            bj <- 0L
                        let pd = Shape.propPtr blk bj
                        let rawSI = int64 (ShapeProp.slotIndexPtr pd |> deref)
                        let rawFlags = (rawSI >>> 16) &&& 0xFFL
                        let isEnum =
                            if (rawFlags &&& 0x80L) <> 0L then (rawFlags &&& 0x2L) <> 0L
                            else true
                        if isEnum then
                            let nameStr = int64 (ShapeProp.nameStrPtr pd |> deref)
                            let value = callIndirect2 objGetByNameAddr source nameStr
                            store64i computedFlagAddr 1L |> ignore
                            callIndirect3 objSetPropAddr target nameStr value |> ignore
                        bj <- bj + 1L
                        i <- i + 1L
                    let mapCount = objDynMapLiveCount source
                    let mutable mi = 0L
                    while mi < mapCount do
                        let rawFlags = objDynMapEntryAt source mi 2L
                        if (rawFlags &&& 0x2L) <> 0L then
                            let nameStr = objDynMapEntryAt source mi 0L
                            let value = objDynMapEntryAt source mi 1L
                            store64i computedFlagAddr 1L |> ignore
                            callIndirect3 objSetPropAddr target nameStr value |> ignore
                        mi <- mi + 1L
                target
            else target
    @>
    defineBuiltin "obj_assign" quot.Raw

/// Set property flags for defineProperty
/// Parameters: obj (heap offset), nameStr (tagged string), flags (Smi-encoded: bit0=writable, bit1=enumerable, bit2=configurable)
/// Returns: 0 (success)
let createObjSetPropFlagsBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let objectSizeFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("ObjectSize"))
    let flagsFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("Flags"))
    let validityCellIdxFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("ValidityCellIdx"))
    let shapeCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeCount"))
    let validityCellBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ValidityCellBase"))
    let currentBaselineFtIdxOffset = int64 (Marshal.OffsetOf<RuntimeContext>("CurrentBaselineFtIdx"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let descNameStrOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let descNameSymbolOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameSymbol"))
    let maxPB = int64 MaxPropsPerBlock
    let shapeAllocPropFlagsCounterAddr = shapeAllocPropFlagsAddr
    let perfEnabledAddr = builtinPerfEnabledAddr
    let flagHotName0BitsCounterAddr = flagHotName0BitsAddr
    let flagHotName0CountCounterAddr = flagHotName0CountAddr
    let flagHotName1BitsCounterAddr = flagHotName1BitsAddr
    let flagHotName1CountCounterAddr = flagHotName1CountAddr
    let flagHotName2BitsCounterAddr = flagHotName2BitsAddr
    let flagHotName2CountCounterAddr = flagHotName2CountAddr
    let flagHotName3BitsCounterAddr = flagHotName3BitsAddr
    let flagHotName3CountCounterAddr = flagHotName3CountAddr
    let flagHotName0FtIdxCounterAddr = flagHotName0FtIdxAddr
    let flagHotName1FtIdxCounterAddr = flagHotName1FtIdxAddr
    let flagHotName2FtIdxCounterAddr = flagHotName2FtIdxAddr
    let flagHotName3FtIdxCounterAddr = flagHotName3FtIdxAddr

    let quot = <@
        fun (obj: int64) (nameStr: int64) (flags: int64) ->
            let normalizeHeapBits (bits: int64) =
                if bits = 0L || (bits &&& 7L) <> 0L then bits
                else
                    let mutable live = bits
                    let mutable abs = live + QMarkers.heapBase()
                    let mutable heapTag = int64 (load32i abs) &&& 0xFFL
                    while heapTag = 7L do
                        live <- int64 (load32i(abs + 4L))
                        abs <- live + QMarkers.heapBase()
                        heapTag <- int64 (load32i abs) &&& 0xFFL
                    live
            let stringEquals (leftBits: int64) (rightBits: int64) =
                let leftLive = normalizeHeapBits leftBits
                let rightLive = normalizeHeapBits rightBits
                if leftLive = rightLive then
                    true
                elif leftLive = 0L || rightLive = 0L || (leftLive &&& 7L) <> 0L || (rightLive &&& 7L) <> 0L then
                    false
                else
                    let leftAbs = leftLive + QMarkers.heapBase()
                    let rightAbs = rightLive + QMarkers.heapBase()
                    let leftTag = int64 (load32i leftAbs) &&& 0xFFL
                    let rightTag = int64 (load32i rightAbs) &&& 0xFFL
                    if leftTag <> 1L || rightTag <> 1L then
                        false
                    else
                        let left = Str.open_ (int32 leftLive)
                        let right = Str.open_ (int32 rightLive)
                        let len = Str.length left
                        if len <> Str.length right then
                            false
                        else
                            let mutable matches = true
                            let mutable k = 0L
                            while k < len && matches do
                                if Str.get left k <> Str.get right k then
                                    matches <- false
                                k <- k + 1L
                            matches
            let liveNameStr = normalizeHeapBits nameStr
            let s = Str.open_ (int32 liveNameStr)
            let strLen = Str.length s
            let rawFlagsArg =
                if (flags &&& 7L) = 1L then flags >>> 3
                else flags
            let desiredFlags = rawFlagsArg &&& 0x7FL
            let mutable hashI = 0L
            let mutable hash = ~~~0x340d631b7bdddcdaL
            while hashI < strLen do
                hash <- (hash ^^^ (Str.get s hashI)) * 0x100000001b3L
                hashI <- hashI + 1L

            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
            // Follow forwarding pointers (tag=7) for relocated objects
            let mutable rawAbsPtr = obj + QMarkers.heapBase()
            let mutable headerTag0 = int64 (load32i rawAbsPtr) &&& 0xFFL
            while headerTag0 = 7L do
                let fwd0 = int64 (load32i(rawAbsPtr + 4L))
                rawAbsPtr <- fwd0 + QMarkers.heapBase()
                headerTag0 <- int64 (load32i rawAbsPtr) &&& 0xFFL
            // For functions (tag=3), redirect to companion object
            let absPtr =
                if headerTag0 = 3L then
                    let mutable liveCompanionRaw = int64 (load32i(rawAbsPtr + 8L))
                    if (liveCompanionRaw &&& 7L) = 0L && liveCompanionRaw <> 0L then
                        let mutable companionAbs = liveCompanionRaw + QMarkers.heapBase()
                        let mutable companionTag = int64 (load32i companionAbs) &&& 0xFFL
                        while companionTag = 7L do
                            liveCompanionRaw <- int64 (load32i(companionAbs + 4L))
                            store32i(rawAbsPtr + 8L) (int32 liveCompanionRaw) |> ignore
                            companionAbs <- liveCompanionRaw + QMarkers.heapBase()
                            companionTag <- int64 (load32i companionAbs) &&& 0xFFL
                        if companionTag = 2L then companionAbs else rawAbsPtr
                    else rawAbsPtr
                else rawAbsPtr
            let curShapeId = int64 (load32i(absPtr + 4L))
            let curTableIdx = curShapeId >>> 8
            let curDescAddr = shapeTableBase + curTableIdx * shapeDescSize
            let curHdr = Shape.header curDescAddr
            let curPropCount = int64 (Shape.propCountPtr curHdr |> deref)

            // Check if property exists on this shape.
            let mutable found = 0L
            let mutable foundEffectiveFlags = -1L
            let mutable srcBlk0 = curHdr
            let mutable srcJ0 = 0L
            let mutable i0 = 0L
            while i0 < curPropCount && found = 0L do
                if srcJ0 >= maxPB then
                    srcBlk0 <- Shape.nextBlockPtr srcBlk0 |> deref |> Shape.header
                    srcJ0 <- 0L
                let srcDesc0 = Shape.propPtr srcBlk0 srcJ0
                let descName0 = int64 (ShapeProp.nameStrPtr srcDesc0 |> deref)
                if (ShapeProp.nameHashPtr srcDesc0 |> deref = hash) || stringEquals descName0 liveNameStr then
                    found <- 1L
                    let rawSlotIndex0 = int64 (ShapeProp.slotIndexPtr srcDesc0 |> deref)
                    let rawFlags0 = (rawSlotIndex0 >>> 16) &&& 0xFFL
                    foundEffectiveFlags <-
                        if (rawFlags0 &&& 0x80L) <> 0L then rawFlags0 &&& 0x7FL
                        else 7L
                srcJ0 <- srcJ0 + 1L
                i0 <- i0 + 1L

            if found = 0L then
                objDynMapSetFlags (absPtr - QMarkers.heapBase()) liveNameStr desiredFlags |> ignore
                3L
            elif foundEffectiveFlags = desiredFlags then
                3L
            else
                // Clone the shape and patch only this property's descriptor flags.
                // Flags are shape-level metadata, so mutating in-place contaminates
                // other objects sharing the same shape.
                let cloneBlockCount = 1L + ((curPropCount - 1L) / maxPB)
                if load64i perfEnabledAddr <> 0L then
                    let currentFtIdx = load64i (ctxAddr + currentBaselineFtIdxOffset)
                    let hot0 = load64i flagHotName0BitsCounterAddr
                    let hot0c = load64i flagHotName0CountCounterAddr
                    let hot1 = load64i flagHotName1BitsCounterAddr
                    let hot1c = load64i flagHotName1CountCounterAddr
                    let hot2 = load64i flagHotName2BitsCounterAddr
                    let hot2c = load64i flagHotName2CountCounterAddr
                    let hot3 = load64i flagHotName3BitsCounterAddr
                    let hot3c = load64i flagHotName3CountCounterAddr
                    if hot0 = liveNameStr then
                        store64i flagHotName0CountCounterAddr (hot0c + cloneBlockCount) |> ignore
                        store64i flagHotName0FtIdxCounterAddr currentFtIdx |> ignore
                    elif hot1 = liveNameStr then
                        store64i flagHotName1CountCounterAddr (hot1c + cloneBlockCount) |> ignore
                        store64i flagHotName1FtIdxCounterAddr currentFtIdx |> ignore
                    elif hot2 = liveNameStr then
                        store64i flagHotName2CountCounterAddr (hot2c + cloneBlockCount) |> ignore
                        store64i flagHotName2FtIdxCounterAddr currentFtIdx |> ignore
                    elif hot3 = liveNameStr then
                        store64i flagHotName3CountCounterAddr (hot3c + cloneBlockCount) |> ignore
                        store64i flagHotName3FtIdxCounterAddr currentFtIdx |> ignore
                    elif hot0c = 0L then
                        store64i flagHotName0BitsCounterAddr liveNameStr |> ignore
                        store64i flagHotName0CountCounterAddr cloneBlockCount |> ignore
                        store64i flagHotName0FtIdxCounterAddr currentFtIdx |> ignore
                    elif hot1c = 0L then
                        store64i flagHotName1BitsCounterAddr liveNameStr |> ignore
                        store64i flagHotName1CountCounterAddr cloneBlockCount |> ignore
                        store64i flagHotName1FtIdxCounterAddr currentFtIdx |> ignore
                    elif hot2c = 0L then
                        store64i flagHotName2BitsCounterAddr liveNameStr |> ignore
                        store64i flagHotName2CountCounterAddr cloneBlockCount |> ignore
                        store64i flagHotName2FtIdxCounterAddr currentFtIdx |> ignore
                    elif hot3c = 0L then
                        store64i flagHotName3BitsCounterAddr liveNameStr |> ignore
                        store64i flagHotName3CountCounterAddr cloneBlockCount |> ignore
                        store64i flagHotName3FtIdxCounterAddr currentFtIdx |> ignore
                    else
                        let dec c = if c > cloneBlockCount then c - cloneBlockCount else 0L
                        let next0 = dec hot0c
                        let next1 = dec hot1c
                        let next2 = dec hot2c
                        let next3 = dec hot3c
                        store64i flagHotName0CountCounterAddr next0 |> ignore
                        store64i flagHotName1CountCounterAddr next1 |> ignore
                        store64i flagHotName2CountCounterAddr next2 |> ignore
                        store64i flagHotName3CountCounterAddr next3 |> ignore
                        if next0 = 0L then store64i flagHotName0BitsCounterAddr 0L |> ignore
                        if next1 = 0L then store64i flagHotName1BitsCounterAddr 0L |> ignore
                        if next2 = 0L then store64i flagHotName2BitsCounterAddr 0L |> ignore
                        if next3 = 0L then store64i flagHotName3BitsCounterAddr 0L |> ignore
                let newShapeCounter = load64i(ctxAddr + shapeCountOffset)
                store64i(ctxAddr + shapeCountOffset) (newShapeCounter + 1L) |> ignore
                store64i shapeAllocPropFlagsCounterAddr (load64i shapeAllocPropFlagsCounterAddr + 1L) |> ignore
                let newShapeId = (newShapeCounter <<< 8) ||| 2L
                let newDescAddr = shapeTableBase + newShapeCounter * shapeDescSize
                let newHdr = Shape.header newDescAddr

                Shape.propCountPtr newHdr *<- (Shape.propCountPtr curHdr |> deref)
                Shape.objectSizePtr newHdr *<- (Shape.objectSizePtr curHdr |> deref)
                Shape.flagsPtr newHdr *<- (Shape.flagsPtr curHdr |> deref)
                Shape.validityCellIdxPtr newHdr *<- 0

                let oldCellIdx = int64 (Shape.validityCellIdxPtr curHdr |> deref)
                if oldCellIdx > 0L then
                    let vcBase = load64i(ctxAddr + validityCellBaseOffset)
                    store32i(vcBase + oldCellIdx) 0 |> ignore
                    ()

                let mutable srcBlk = curHdr
                let mutable srcJ = 0L
                let mutable dstBlk = newHdr
                let mutable dstJ = 0L
                let mutable i = 0L
                while i < curPropCount do
                    if srcJ >= maxPB then
                        srcBlk <- Shape.nextBlockPtr srcBlk |> deref |> Shape.header
                        srcJ <- 0L
                    if dstJ >= maxPB then
                        let ovIdx = load64i(ctxAddr + shapeCountOffset)
                        store64i(ctxAddr + shapeCountOffset) (ovIdx + 1L) |> ignore
                        store64i shapeAllocPropFlagsCounterAddr (load64i shapeAllocPropFlagsCounterAddr + 1L) |> ignore
                        let ovAddr = load64i(ctxAddr + shapeTableOffset) + ovIdx * shapeDescSize
                        Shape.nextBlockPtr dstBlk *<- ovAddr
                        dstBlk <- Shape.header ovAddr
                        dstJ <- 0L
                    let srcDesc = Shape.propPtr srcBlk srcJ
                    let dstDesc = Shape.propPtr dstBlk dstJ
                    let h = ShapeProp.nameHashPtr srcDesc |> deref
                    let descName = int64 (ShapeProp.nameStrPtr srcDesc |> deref)
                    let rawSI = int64 (ShapeProp.slotIndexPtr srcDesc |> deref)
                    let newSI =
                        if h = hash || stringEquals descName liveNameStr then
                            let slotIdx = rawSI &&& 0xFFFFL
                            let rawFlags = desiredFlags ||| 0x80L
                            slotIdx ||| (rawFlags <<< 16)
                        else rawSI
                    ShapeProp.nameHashPtr dstDesc *<- h
                    ShapeProp.slotIndexPtr dstDesc *<- int32 newSI
                    ShapeProp.nameStrPtr dstDesc *<- (ShapeProp.nameStrPtr srcDesc |> deref)
                    ShapeProp.nameSymbolPtr dstDesc *<- (ShapeProp.nameSymbolPtr srcDesc |> deref)
                    srcJ <- srcJ + 1L
                    dstJ <- dstJ + 1L
                    i <- i + 1L

                store32i(absPtr + 4L) (int32 newShapeId) |> ignore
                3L
    @>
    defineBuiltin "obj_set_prop_flags" quot.Raw

let createObjDefineOwnPropertyByNameFlagsBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let shapeCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeCount"))
    let globalThisOffset = int64 (Marshal.OffsetOf<RuntimeContext>("GlobalThis"))
    let propertyLookupFoundOffset = int64 (Marshal.OffsetOf<RuntimeContext>("PropertyLookupFound"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let maxPB = int64 MaxPropsPerBlock
    let shapeAllocCatchupCounterAddr = shapeAllocCatchupAddr
    let shapeAllocDefinePropertyFlagsCounterAddr = shapeAllocDefinePropertyFlagsAddr
    let quot = <@
        fun (obj: int64) (nameStr: int64) (value: int64) (setter: int64) (flags: int64) ->
            if obj = 0L || (obj &&& 7L) <> 0L || nameStr = 0L || (nameStr &&& 7L) <> 0L then
                int64 jsFalse
            else
                let rawFlagsArg =
                    if (flags &&& 7L) = 1L then flags >>> 3
                    else flags
                let descriptorFlags = rawFlagsArg &&& 0x7FL
                let mutable liveNameStr = nameStr
                let mutable nameAbs = liveNameStr + QMarkers.heapBase()
                let mutable nameTag = int64 (load32i nameAbs) &&& 0xFFL
                while nameTag = 7L do
                    liveNameStr <- int64 (load32i(nameAbs + 4L))
                    nameAbs <- liveNameStr + QMarkers.heapBase()
                    nameTag <- int64 (load32i nameAbs) &&& 0xFFL
                if nameTag <> 1L then
                    int64 jsFalse
                else
                    let mutable rawAbsPtr = obj + QMarkers.heapBase()
                    let mutable headerTag = int64 (load32i rawAbsPtr) &&& 0xFFL
                    while headerTag = 7L do
                        let fwd = int64 (load32i(rawAbsPtr + 4L))
                        rawAbsPtr <- fwd + QMarkers.heapBase()
                        headerTag <- int64 (load32i rawAbsPtr) &&& 0xFFL
                    if headerTag = 3L then
                        let fnHdr = heapPtr<JsFunctionHeader> (rawAbsPtr - QMarkers.heapBase())
                        let companionSlot = fnHdr .*-> fun f -> f.Companion
                        let mutable companionRaw = int64 (companionSlot |> deref)
                        let mutable companionOff = 0L
                        if companionRaw <> 0L && (companionRaw &&& 7L) = 0L then
                            let mutable companionAbs = companionRaw + QMarkers.heapBase()
                            let mutable companionTag = int64 (load32i companionAbs) &&& 0xFFL
                            while companionTag = 7L do
                                companionRaw <- int64 (load32i(companionAbs + 4L))
                                companionAbs <- companionRaw + QMarkers.heapBase()
                                companionTag <- int64 (load32i companionAbs) &&& 0xFFL
                            if companionTag = 2L then
                                companionOff <- companionRaw
                                companionSlot *<- int32 companionRaw
                        if companionOff = 0L then
                            let companionObj = obj_create 2L
                            if companionObj <> 0L && (companionObj &&& 7L) = 0L then
                                let mutable liveFnOff = obj
                                let mutable liveFnAbs = liveFnOff + QMarkers.heapBase()
                                let mutable liveFnTag = int64 (load32i liveFnAbs) &&& 0xFFL
                                while liveFnTag = 7L do
                                    liveFnOff <- int64 (load32i(liveFnAbs + 4L))
                                    liveFnAbs <- liveFnOff + QMarkers.heapBase()
                                    liveFnTag <- int64 (load32i liveFnAbs) &&& 0xFFL
                                if liveFnTag = 3L then
                                    let liveFnHdr = heapPtr<JsFunctionHeader> liveFnOff
                                    let liveCompanionSlot = liveFnHdr .*-> fun f -> f.Companion
                                    writeBarrier liveFnHdr companionObj
                                    liveCompanionSlot *<- int32 companionObj
                                    companionOff <- companionObj
                        if companionOff <> 0L then
                            rawAbsPtr <- companionOff + QMarkers.heapBase()
                            headerTag <- int64 (load32i rawAbsPtr) &&& 0xFFL
                            while headerTag = 7L do
                                let fwd = int64 (load32i(rawAbsPtr + 4L))
                                rawAbsPtr <- fwd + QMarkers.heapBase()
                                headerTag <- int64 (load32i rawAbsPtr) &&& 0xFFL
                    if headerTag <> 2L then
                        int64 jsFalse
                    else
                        let liveObjOff = rawAbsPtr - QMarkers.heapBase()
                        let s = Str.open_ (int32 liveNameStr)
                        let strLen = Str.length s
                        let mutable hashI = 0L
                        let mutable hash = ~~~0x340d631b7bdddcdaL
                        while hashI < strLen do
                            hash <- (hash ^^^ (Str.get s hashI)) * 0x100000001b3L
                            hashI <- hashI + 1L

                        let _dynProbe = objDynMapGet liveObjOff liveNameStr
                        if load64i(ctxAddr + propertyLookupFoundOffset) <> 0L then
                            if (descriptorFlags &&& 0x18L) = 0L then
                                objDynMapSet liveObjOff liveNameStr value |> ignore
                                objDynMapSetFlags liveObjOff liveNameStr descriptorFlags |> ignore
                                int64 jsTrue
                            else
                                int64 jsFalse
                        else
                            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                            let curShapeId = int64 (load32i(rawAbsPtr + 4L))
                            let curTableIdxRaw = curShapeId >>> 8
                            let shapeCountRaw = load64i(ctxAddr + shapeCountOffset)
                            let shapeCount =
                                if curTableIdxRaw >= shapeCountRaw then
                                    let bumped = curTableIdxRaw + 1L
                                    store64i(ctxAddr + shapeCountOffset) bumped |> ignore
                                    store64i shapeAllocCatchupCounterAddr (load64i shapeAllocCatchupCounterAddr + bumped - shapeCountRaw) |> ignore
                                    bumped
                                else shapeCountRaw
                            let _ = shapeCount
                            let curDescAddr = shapeTableBase + curTableIdxRaw * shapeDescSize
                            let curHdr = Shape.header curDescAddr
                            let curPropCount = int64 (Shape.propCountPtr curHdr |> deref)
                            let mutable found = 0L
                            let mutable scanBlk = curHdr
                            let mutable scanJ = 0L
                            let mutable scanI = 0L
                            while scanI < curPropCount && found = 0L do
                                if scanJ >= maxPB then
                                    scanBlk <- Shape.nextBlockPtr scanBlk |> deref |> Shape.header
                                    scanJ <- 0L
                                let desc = Shape.propPtr scanBlk scanJ
                                if (ShapeProp.nameHashPtr desc |> deref) = hash then
                                    found <- 1L
                                scanJ <- scanJ + 1L
                                scanI <- scanI + 1L
                            if found <> 0L then
                                int64 jsFalse
                            else
                            if (descriptorFlags &&& 0x18L) = 0L && objDynMapLiveCount liveObjOff > 0L then
                                objDynMapSet liveObjOff liveNameStr value |> ignore
                                objDynMapSetFlags liveObjOff liveNameStr descriptorFlags |> ignore
                                int64 jsTrue
                            else
                                let mutable currentGlobalLiveOff = int64 (load32i(ctxAddr + globalThisOffset))
                                if currentGlobalLiveOff <> 0L && (currentGlobalLiveOff &&& 7L) = 0L then
                                    let mutable globalAbs = currentGlobalLiveOff + QMarkers.heapBase()
                                    let mutable globalTag = int64 (load32i globalAbs) &&& 0xFFL
                                    while globalTag = 7L do
                                        currentGlobalLiveOff <- int64 (load32i(globalAbs + 4L))
                                        globalAbs <- currentGlobalLiveOff + QMarkers.heapBase()
                                        globalTag <- int64 (load32i globalAbs) &&& 0xFFL
                                    store32i(ctxAddr + globalThisOffset) (int32 currentGlobalLiveOff) |> ignore
                                let isGlobalThis =
                                    currentGlobalLiveOff <> 0L &&
                                    (currentGlobalLiveOff &&& 7L) = 0L &&
                                    liveObjOff = currentGlobalLiveOff

                                let descriptorTransitionHash =
                                    if descriptorFlags = 7L then
                                        hash
                                    else
                                        hash ^^^ ((descriptorFlags + 1L) * 1099511628211L) ^^^ 0x51D7348D2B3BL
                                let hasProtoSlot = int64 (Shape.flagsPtr curHdr |> deref) &&& 1L
                                let expectedSlotIdx = curPropCount + hasProtoSlot
                                let cachedChildIdx = shape_transition_lookup curTableIdxRaw descriptorTransitionHash
                                let mutable cachedLiveForWrite = 0L
                                if cachedChildIdx >= 0L && cachedChildIdx < shapeCount then
                                    let childHdr = Shape.header (shapeTableBase + cachedChildIdx * shapeDescSize)
                                    let childPropCount = int64 (Shape.propCountPtr childHdr |> deref)
                                    if childPropCount = curPropCount + 1L then
                                        let mutable childBlk = childHdr
                                        let mutable childJ = curPropCount
                                        while childJ >= maxPB do
                                            childBlk <- Shape.nextBlockPtr childBlk |> deref |> Shape.header
                                            childJ <- childJ - maxPB
                                        let childDesc = Shape.propPtr childBlk childJ
                                        let childRawSlotIndex = int64 (ShapeProp.slotIndexPtr childDesc |> deref)
                                        let childSlotIdx = childRawSlotIndex &&& 0xFFFFL
                                        let childRawFlags = (childRawSlotIndex >>> 16) &&& 0xFFL
                                        let childEffectiveFlags =
                                            if (childRawFlags &&& 0x80L) <> 0L then childRawFlags &&& 0x7FL
                                            else 7L
                                        if (ShapeProp.nameHashPtr childDesc |> deref) = hash
                                           && childSlotIdx = expectedSlotIdx
                                           && childEffectiveFlags = descriptorFlags then
                                            let childShapeId = (cachedChildIdx <<< 8) ||| 2L
                                            let liveForWrite =
                                                objSetNamedObjectPropEnsureCapacity
                                                    liveObjOff
                                                    rawAbsPtr
                                                    liveObjOff
                                                    childSlotIdx
                                                    (if isGlobalThis then 1L else 0L)
                                                    1L
                                            objSetNamedObjectPropCommit value liveForWrite liveForWrite childShapeId childSlotIdx |> ignore
                                            cachedLiveForWrite <- liveForWrite
                                if cachedLiveForWrite <> 0L then
                                    if (descriptorFlags &&& 0x10L) <> 0L then
                                        obj_set_accessor_setter cachedLiveForWrite liveNameStr setter |> ignore
                                    int64 jsTrue
                                else
                                    let newShapeCounter = load64i(ctxAddr + shapeCountOffset)
                                    store64i(ctxAddr + shapeCountOffset) (newShapeCounter + 1L) |> ignore
                                    store64i shapeAllocDefinePropertyFlagsCounterAddr (load64i shapeAllocDefinePropertyFlagsCounterAddr + 1L) |> ignore
                                    let newShapeId = (newShapeCounter <<< 8) ||| 2L
                                    let newDescAddr = shapeTableBase + newShapeCounter * shapeDescSize
                                    objSetNamedObjectPropInitNewShape (raw curHdr) newDescAddr curPropCount |> ignore
                                    let newSlotIdx = objSetNamedObjectPropFillNewShape curDescAddr newDescAddr curPropCount hash liveNameStr

                                    let mutable flagBlk = Shape.header newDescAddr
                                    let mutable flagJ = curPropCount
                                    while flagJ >= maxPB do
                                        flagBlk <- Shape.nextBlockPtr flagBlk |> deref |> Shape.header
                                        flagJ <- flagJ - maxPB
                                    let newDesc = Shape.propPtr flagBlk flagJ
                                    let rawSlotIndex = int64 (ShapeProp.slotIndexPtr newDesc |> deref)
                                    let slotIndex = rawSlotIndex &&& 0xFFFFL
                                    let rawFlags = descriptorFlags ||| 0x80L
                                    ShapeProp.slotIndexPtr newDesc *<- int32 (slotIndex ||| (rawFlags <<< 16))

                                    let liveForWrite =
                                        objSetNamedObjectPropEnsureCapacity
                                            liveObjOff
                                            rawAbsPtr
                                            liveObjOff
                                            newSlotIdx
                                            (if isGlobalThis then 1L else 0L)
                                            1L
                                    objSetNamedObjectPropCommit value liveForWrite liveForWrite newShapeId newSlotIdx |> ignore
                                    objSetNamedObjectPropRecordTransition (raw curHdr) 0L curPropCount descriptorTransitionHash newShapeCounter |> ignore
                                    if (descriptorFlags &&& 0x10L) <> 0L then
                                        obj_set_accessor_setter liveForWrite liveNameStr setter |> ignore
                                    int64 jsTrue
    @>
    defineBuiltin "objDefineOwnPropertyByNameFlags" quot.Raw

let createObjDeleteOwnByNameFastBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let validityCellBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ValidityCellBase"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let maxPB = int64 MaxPropsPerBlock
    let deletedSentinel = 7L
    let quot = <@
        fun (obj: int64) (nameStr: int64) ->
            let notHandled = 0L
            let normalizeHeapBits (bits: int64) =
                if bits = 0L || (bits &&& 7L) <> 0L then bits
                else
                    let mutable live = bits
                    let mutable abs = live + QMarkers.heapBase()
                    let mutable heapTag = int64 (load32i abs) &&& 0xFFL
                    while heapTag = 7L do
                        live <- int64 (load32i(abs + 4L))
                        abs <- live + QMarkers.heapBase()
                        heapTag <- int64 (load32i abs) &&& 0xFFL
                    live
            let stringEquals (leftBits: int64) (rightBits: int64) =
                let leftLive = normalizeHeapBits leftBits
                let rightLive = normalizeHeapBits rightBits
                if leftLive = rightLive then
                    true
                elif leftLive = 0L || rightLive = 0L || (leftLive &&& 7L) <> 0L || (rightLive &&& 7L) <> 0L then
                    false
                else
                    let leftAbs = leftLive + QMarkers.heapBase()
                    let rightAbs = rightLive + QMarkers.heapBase()
                    let leftTag = int64 (load32i leftAbs) &&& 0xFFL
                    let rightTag = int64 (load32i rightAbs) &&& 0xFFL
                    if leftTag <> 1L || rightTag <> 1L then
                        false
                    else
                        let left = Str.open_ (int32 leftLive)
                        let right = Str.open_ (int32 rightLive)
                        let len = Str.length left
                        if len <> Str.length right then
                            false
                        else
                            let mutable matches = true
                            let mutable k = 0L
                            while k < len && matches do
                                if Str.get left k <> Str.get right k then
                                    matches <- false
                                k <- k + 1L
                            matches
            if obj = 0L || (obj &&& 7L) <> 0L || nameStr = 0L || (nameStr &&& 7L) <> 0L then
                notHandled
            else
                let liveNameStr = normalizeHeapBits nameStr
                if liveNameStr = 0L || (liveNameStr &&& 7L) <> 0L then
                    notHandled
                else
                    let nameAbs = liveNameStr + QMarkers.heapBase()
                    if (int64 (load32i nameAbs) &&& 0xFFL) <> 1L then
                        notHandled
                    else
                        let s = Str.open_ (int32 liveNameStr)
                        let strLen = Str.length s
                        let mutable hashI = 0L
                        let mutable hash = ~~~0x340d631b7bdddcdaL
                        while hashI < strLen do
                            hash <- (hash ^^^ (Str.get s hashI)) * 0x100000001b3L
                            hashI <- hashI + 1L
                        let mutable targetAbs = obj + QMarkers.heapBase()
                        let mutable targetTag = int64 (load32i targetAbs) &&& 0xFFL
                        while targetTag = 7L do
                            targetAbs <- int64 (load32i(targetAbs + 4L)) + QMarkers.heapBase()
                            targetTag <- int64 (load32i targetAbs) &&& 0xFFL
                        if targetTag = 3L then
                            let mutable companionRaw = int64 (load32i(targetAbs + 8L))
                            if companionRaw <> 0L && (companionRaw &&& 7L) = 0L then
                                let mutable companionAbs = companionRaw + QMarkers.heapBase()
                                let mutable companionTag = int64 (load32i companionAbs) &&& 0xFFL
                                while companionTag = 7L do
                                    companionRaw <- int64 (load32i(companionAbs + 4L))
                                    store32i(targetAbs + 8L) (int32 companionRaw) |> ignore
                                    companionAbs <- companionRaw + QMarkers.heapBase()
                                    companionTag <- int64 (load32i companionAbs) &&& 0xFFL
                                if companionTag = 2L then
                                    targetAbs <- companionAbs
                                    targetTag <- companionTag
                        if targetTag <> 2L then
                            notHandled
                        else
                            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                            let curShapeId = int64 (load32i(targetAbs + 4L))
                            let curDescAddr = shapeTableBase + (curShapeId >>> 8) * shapeDescSize
                            let curHdr = Shape.header curDescAddr
                            let curPropCount = int64 (Shape.propCountPtr curHdr |> deref)
                            let mutable result = int64 jsTrue
                            let mutable doneScan = false
                            let mutable blk = curHdr
                            let mutable bj = 0L
                            let mutable i = 0L
                            while i < curPropCount && not doneScan do
                                if bj >= maxPB then
                                    let nextBlk = Shape.nextBlockPtr blk |> deref
                                    if nextBlk = 0L then
                                        i <- curPropCount
                                    else
                                        blk <- Shape.header nextBlk
                                        bj <- 0L
                                else
                                    let desc = Shape.propPtr blk bj
                                    let h = ShapeProp.nameHashPtr desc |> deref
                                    let descName = int64 (ShapeProp.nameStrPtr desc |> deref)
                                    if h = hash && stringEquals descName liveNameStr then
                                        let rawSlotIndex = int64 (ShapeProp.slotIndexPtr desc |> deref)
                                        let slotIndex = rawSlotIndex &&& 0xFFFFL
                                        let rawFlags = (rawSlotIndex >>> 16) &&& 0xFFL
                                        let propFlags =
                                            if (rawFlags &&& 0x80L) <> 0L then rawFlags &&& 0x7FL
                                            else 7L
                                        if (propFlags &&& 0x18L) <> 0L then
                                            result <- notHandled
                                        else
                                            let propsOff = int64 (load32i(targetAbs + 8L))
                                            if propsOff = 0L || (propsOff &&& 7L) <> 0L then
                                                result <- int64 jsTrue
                                            else
                                                let slotAddr = propsOff + QMarkers.heapBase() + 4L + slotIndex * 4L
                                                let slotValue = int64 (load32i slotAddr)
                                                if slotValue = deletedSentinel then
                                                    result <- int64 jsTrue
                                                elif (propFlags &&& 4L) = 0L then
                                                    result <- int64 jsFalse
                                                else
                                                    store32i slotAddr (int32 deletedSentinel) |> ignore
                                                    let cellIdx = int64 (Shape.validityCellIdxPtr curHdr |> deref)
                                                    if cellIdx > 0L then
                                                        let vcBase = load64i(ctxAddr + validityCellBaseOffset)
                                                        store32i(vcBase + cellIdx) 0 |> ignore
                                                    result <- int64 jsTrue
                                        doneScan <- true
                                    bj <- bj + 1L
                                    i <- i + 1L
                            result
    @>
    defineBuiltin "objDeleteOwnByNameFast" quot.Raw

/// Get property flags for getOwnPropertyDescriptor
/// Parameters: obj (heap offset), nameStr (tagged string)
/// Returns: Smi-encoded flags (bit0=writable, bit1=enumerable, bit2=configurable)
///          Returns Smi(7) if no explicit flags set (default: all true)
///          Returns Smi(-1) if property not found
let createObjGetPropFlagsBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let maxPB = int64 MaxPropsPerBlock
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let descNameStrOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let propertyLookupFoundOffset = int64 (Marshal.OffsetOf<RuntimeContext>("PropertyLookupFound"))
    let objGetPropFlagsCounterAddr = builtinPerfAddr 2
    let perfEnabledAddr = builtinPerfEnabledAddr

    let quot = <@
        fun (obj: int64) (nameStr: int64) ->
            let normalizeHeapBits (bits: int64) =
                if bits = 0L || (bits &&& 7L) <> 0L then bits
                else
                    let mutable live = bits
                    let mutable abs = live + QMarkers.heapBase()
                    let mutable heapTag = int64 (load32i abs) &&& 0xFFL
                    while heapTag = 7L do
                        live <- int64 (load32i(abs + 4L))
                        abs <- live + QMarkers.heapBase()
                        heapTag <- int64 (load32i abs) &&& 0xFFL
                    live
            let stringEquals (leftBits: int64) (rightBits: int64) =
                let leftLive = normalizeHeapBits leftBits
                let rightLive = normalizeHeapBits rightBits
                if leftLive = rightLive then
                    true
                elif leftLive = 0L || rightLive = 0L || (leftLive &&& 7L) <> 0L || (rightLive &&& 7L) <> 0L then
                    false
                else
                    let leftAbs = leftLive + QMarkers.heapBase()
                    let rightAbs = rightLive + QMarkers.heapBase()
                    let leftTag = int64 (load32i leftAbs) &&& 0xFFL
                    let rightTag = int64 (load32i rightAbs) &&& 0xFFL
                    if leftTag <> 1L || rightTag <> 1L then
                        false
                    else
                        let left = Str.open_ (int32 leftLive)
                        let right = Str.open_ (int32 rightLive)
                        let len = Str.length left
                        if len <> Str.length right then
                            false
                        else
                            let mutable matches = true
                            let mutable k = 0L
                            while k < len && matches do
                                if Str.get left k <> Str.get right k then
                                    matches <- false
                                k <- k + 1L
                            matches
            if load64i perfEnabledAddr <> 0L then
                store64i objGetPropFlagsCounterAddr (load64i objGetPropFlagsCounterAddr + 1L) |> ignore
            let tag = obj &&& 7L
            let liveNameStr = normalizeHeapBits nameStr
            let validName =
                if liveNameStr = 0L || (liveNameStr &&& 7L) <> 0L then
                    false
                else
                    let nameAbs = liveNameStr + QMarkers.heapBase()
                    (int64 (load32i nameAbs) &&& 0xFFL) = 1L
            if tag = 0L && obj <> 0L && validName then
                let s = Str.open_ (int32 liveNameStr)
                let strLen = Str.length s
                let isFunctionInternalProtoName =
                    strLen = 9L &&
                    Str.get s 0L = 0x5FL &&
                    Str.get s 1L = 0x5FL &&
                    Str.get s 2L = 0x70L &&
                    Str.get s 3L = 0x72L &&
                    Str.get s 4L = 0x6FL &&
                    Str.get s 5L = 0x74L &&
                    Str.get s 6L = 0x6FL &&
                    Str.get s 7L = 0x5FL &&
                    Str.get s 8L = 0x5FL
                let mutable hashI = 0L
                let mutable hash = ~~~0x340d631b7bdddcdaL
                while hashI < strLen do
                    hash <- (hash ^^^ (Str.get s hashI)) * 0x100000001b3L
                    hashI <- hashI + 1L
                let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                // Follow forwarding pointers (tag=7) for relocated objects
                let mutable rawAbsPtr = obj + QMarkers.heapBase()
                let mutable hdrTag = int64 (load32i rawAbsPtr) &&& 0xFFL
                while hdrTag = 7L do
                    let fwd = int64 (load32i(rawAbsPtr + 4L))
                    rawAbsPtr <- fwd + QMarkers.heapBase()
                    hdrTag <- int64 (load32i rawAbsPtr) &&& 0xFFL
                let absPtr =
                    if hdrTag = 3L then
                        if isFunctionInternalProtoName then
                            0L
                        else
                            let mutable companionRaw = int64 (load32i(rawAbsPtr + 8L))
                            if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then
                                let mutable companionAbs = companionRaw + QMarkers.heapBase()
                                let mutable companionTag = int64 (load32i companionAbs) &&& 0xFFL
                                while companionTag = 7L do
                                    companionRaw <- int64 (load32i(companionAbs + 4L))
                                    companionAbs <- companionRaw + QMarkers.heapBase()
                                    companionTag <- int64 (load32i companionAbs) &&& 0xFFL
                                if companionTag = 2L then companionAbs else 0L
                            else
                                0L
                    elif hdrTag = 2L then rawAbsPtr
                    else 0L
                if absPtr <> 0L then
                    let curShapeId = int64 (load32i(absPtr + 4L))
                    let curTableIdx = curShapeId >>> 8
                    let curBlk0 = shapeTableBase + curTableIdx * shapeDescSize
                    let curPropCount = int64 (load32i(curBlk0 + propCountFieldOffset))
                    // Read flags from SlotIndex upper bits (chain-aware)
                    // Check slot value for deleted sentinel (tag 7 = 0b111)
                    let rec scanProps (blk: int64) (bj: int64) (j: int64) : int64 =
                        if j < curPropCount then
                            if bj >= maxPB then
                                let nb = load64i(blk + shapeHeaderSize + int64 MaxPropsPerBlock * propDescSize)
                                scanProps nb 0L j
                            else
                                let desc = blk + shapeHeaderSize + bj * propDescSize
                                let h = load64i(desc + descNameHashOffset)
                                let descName = int64 (load32i(desc + descNameStrOffset))
                                if h = hash || stringEquals descName liveNameStr then
                                    // Check if slot value is deleted sentinel
                                    let rawSI = int64 (load32i(desc + descSlotIndexOffset))
                                    let si = rawSI &&& 0xFFFFL
                                    let slotVal = int64 (load32i(int64 (load32i(absPtr + 8L)) + QMarkers.heapBase() + 4L + si * 4L))
                                    let rawFlags = (rawSI >>> 16) &&& 0xFFL
                                    let hasAccessor =
                                        (rawFlags &&& 0x80L) <> 0L && (rawFlags &&& 0x18L) <> 0L
                                    if slotVal = 7L && not hasAccessor then
                                        // Deleted — treat as not found
                                        int64 (mkSmi (-1))
                                    else
                                        if (rawFlags &&& 0x80L) <> 0L then
                                            int64 (mkSmi (int32 (rawFlags &&& 0x7FL)))
                                        else
                                            int64 (mkSmi 7)
                                else scanProps blk (bj + 1L) (j + 1L)
                        else
                            // Shape miss: a computed o[expr] key may live in the
                            // per-object dynamic map. Make hasOwnProperty / `in` see it.
                            let mapFlags = objDynMapGetFlags obj liveNameStr
                            if mapFlags >= 0L then int64 (mkSmi (int32 mapFlags))
                            else int64 (mkSmi (-1))
                    scanProps curBlk0 0L 0L
                else
                    int64 (mkSmi (-1))
            else
                int64 (mkSmi (-1))
    @>
    defineBuiltin "obj_get_prop_flags" quot.Raw

/// Object.getOwnPropertyDescriptor for ordinary data properties.
/// Returns undefined for missing/non-object keys.
/// Accessor properties currently return only enumerable/configurable fields.
let createJsObjectGetOwnPropertyDescriptorBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let shapeCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeCount"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let objectSizeFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("ObjectSize"))
    let flagsFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("Flags"))
    let validityCellIdxFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("ValidityCellIdx"))
    let validityCellBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ValidityCellBase"))
    let allocPtrOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AllocPtr"))
    let allocEndOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AllocEnd"))
    let objectProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ObjectProtoAddr"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let descNameStrOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let descNameSymbolOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameSymbol"))
    let propertyLookupFoundOffset = int64 (Marshal.OffsetOf<RuntimeContext>("PropertyLookupFound"))
    let maxPB = int64 MaxPropsPerBlock
    let dynMapTag = Js.QuoteLang.TypedPtr.Offsets.DynMapTag
    let dynMapGetLastPairIndexCounterAddr = dynMapGetLastPairIndexAddr
    let protoBaseShapeId = int32 (Js.Object.Shape.registry.ProtoBaseShape.Id)
    let enumerableHash = hashPropertyName "enumerable"
    let configurableHash = hashPropertyName "configurable"
    let valueHash = hashPropertyName "value"
    let writableHash = hashPropertyName "writable"
    let dataDescriptorShapeId = int32 Js.Object.Shape.registry.DataDescriptorShape.Id
    let accessorDescriptorShapeId = int32 Js.Object.Shape.registry.AccessorDescriptorShape.Id
    let descriptorPropsCap = 5L
    let descriptorObjectBytes = int64 (Js.Object.JsObject.alignedObjectSize 0)
    let descriptorPropsBytes = int64 (Js.Object.JsObject.alignedPropsArrayBytes (int descriptorPropsCap))

    let quot = <@
        fun (_this: int64) (obj: int64) (nameStr: int64) ->
            let normalizeHeapBits (bits: int64) =
                if bits = 0L || (bits &&& 7L) <> 0L then bits
                else
                    let mutable live = bits
                    let mutable abs = toAbsolute (int32 live)
                    let mutable heapTag = int64 (JsString.tag (JsString.header abs))
                    while heapTag = 7L do
                        let fwd = JsForwarding.forwarded (JsForwarding.header abs)
                        live <- int64 fwd
                        abs <- toAbsolute fwd
                        heapTag <- int64 (JsString.tag (JsString.header abs))
                    live
            let stringEquals (leftBits: int64) (rightBits: int64) =
                let leftLive = normalizeHeapBits leftBits
                let rightLive = normalizeHeapBits rightBits
                if leftLive = rightLive then
                    true
                elif leftLive = 0L || rightLive = 0L || (leftLive &&& 7L) <> 0L || (rightLive &&& 7L) <> 0L then
                    false
                else
                    let leftAbs = toAbsolute (int32 leftLive)
                    let rightAbs = toAbsolute (int32 rightLive)
                    let leftTag = int64 (JsString.tag (JsString.header leftAbs))
                    let rightTag = int64 (JsString.tag (JsString.header rightAbs))
                    if leftTag <> 1L || rightTag <> 1L then
                        false
                    else
                        let left = Str.open_ (int32 leftLive)
                        let right = Str.open_ (int32 rightLive)
                        let len = Str.length left
                        if len <> Str.length right then
                            false
                        else
                            let mutable matches = true
                            let mutable k = 0L
                            while k < len && matches do
                                if Str.get left k <> Str.get right k then
                                    matches <- false
                                k <- k + 1L
                            matches
            let objTag = obj &&& 7L
            let liveNameStr = normalizeHeapBits nameStr
            let keyTag = liveNameStr &&& 7L
            if objTag = 0L && obj <> 0L && keyTag = 0L && liveNameStr <> 0L then
                let s = Str.open_ (int32 liveNameStr)
                let strLen = Str.length s
                let isFunctionInternalProtoName =
                    strLen = 9L &&
                    Str.get s 0L = 0x5FL &&
                    Str.get s 1L = 0x5FL &&
                    Str.get s 2L = 0x70L &&
                    Str.get s 3L = 0x72L &&
                    Str.get s 4L = 0x6FL &&
                    Str.get s 5L = 0x74L &&
                    Str.get s 6L = 0x6FL &&
                    Str.get s 7L = 0x5FL &&
                    Str.get s 8L = 0x5FL
                let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                let mutable targetObj = obj
                let mutable absPtr = toAbsolute (int32 targetObj)
                let mutable hdrTag = int64 (JsString.tag (JsString.header absPtr))
                while hdrTag = 7L do
                    let fwd = int64 (JsForwarding.forwarded (JsForwarding.header absPtr))
                    targetObj <- fwd
                    absPtr <- toAbsolute (int32 fwd)
                    hdrTag <- int64 (JsString.tag (JsString.header absPtr))
                let hideFunctionInternalProto = hdrTag = 3L && isFunctionInternalProtoName
                if hdrTag = 3L then
                    objGetFunctionPrototype targetObj |> ignore
                    let fnHdr = JsFunction.header absPtr
                    let companionRaw = int64 ((fnHdr .*-> fun h -> h.Companion) |> deref)
                    if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then
                        targetObj <- companionRaw
                        absPtr <- toAbsolute (int32 companionRaw)
                        hdrTag <- int64 (JsString.tag (JsString.header absPtr))
                        while hdrTag = 7L do
                            let fwd = int64 (JsForwarding.forwarded (JsForwarding.header absPtr))
                            targetObj <- fwd
                            absPtr <- toAbsolute (int32 fwd)
                            hdrTag <- int64 (JsString.tag (JsString.header absPtr))
                let targetHdr = JsObject.header absPtr
                let curShapeId = int64 (JsObject.shapeId targetHdr)
                let curTableIdx = curShapeId >>> 8
                let curBlk0 = shapeTableBase + curTableIdx * shapeDescSize
                let curPropCount = int64 (Shape.propCountPtr (Shape.header curBlk0) |> deref)

                let mutable foundFlags = -1L
                let mutable foundValue = 3L
                let mutable blk = Shape.header curBlk0
                let mutable bj = 0L
                let mutable j = 0L
                while j < curPropCount && foundFlags = -1L && not hideFunctionInternalProto do
                    if bj >= maxPB then
                        blk <- Shape.nextBlockPtr blk |> deref |> Shape.header
                        bj <- 0L
                    let desc = Shape.propPtr blk bj
                    let descName = int64 (ShapeProp.nameStrPtr desc |> deref)
                    if stringEquals descName liveNameStr then
                        let rawSI = int64 (ShapeProp.slotIndexPtr desc |> deref)
                        let si = rawSI &&& 0xFFFFL
                        let slotVal = int64 ((JsObject.slotPtr targetHdr si .*-> fun s -> s.Value) |> deref)
                        let rawFlags = (rawSI >>> 16) &&& 0xFFL
                        let effFlags =
                            if (rawFlags &&& 0x80L) <> 0L then rawFlags &&& 0x7FL else 7L
                        let hasAccessor = (effFlags &&& 0x18L) <> 0L
                        if slotVal <> 7L || hasAccessor then
                            foundFlags <- effFlags
                            foundValue <- slotVal
                    bj <- bj + 1L
                    j <- j + 1L

                if foundFlags = -1L then
                    let mapValue = objDynMapGet targetObj liveNameStr
                    if load64i(ctxAddr + propertyLookupFoundOffset) <> 0L then
                        let pairIndex = load64i dynMapGetLastPairIndexCounterAddr
                        let mutable mapFlags = 7L
                        let mapRef = int64 ((JsObject.dynMapSlot targetHdr .*-> fun s -> s.Value) |> deref)
                        if mapRef <> 0L && (mapRef &&& 7L) = 0L then
                            let mapHdr = heapPtr<JsDynMapHeader> mapRef
                            let mapTag = int64 (((mapHdr .*-> fun h -> h.Packed) |> deref) &&& 0xFFu)
                            if mapTag = dynMapTag then
                                let cap = (int64 ((mapHdr .*-> fun h -> h.CapacitySmi) |> deref)) >>> 3
                                let flagsRef = int64 ((mapHdr .*-> fun h -> h.Reserved1) |> deref)
                                if flagsRef <> 0L && (flagsRef &&& 7L) = 0L && pairIndex >= 0L && pairIndex < cap * 2L then
                                    let flagsAbs = Arr.open_ (int32 flagsRef)
                                    let encoded = int64 (Arr.get flagsAbs (pairIndex / 2L))
                                    if encoded <> 0L then
                                        mapFlags <-
                                            if (encoded &&& 7L) = 1L then (encoded >>> 3) &&& 0x7FL
                                            else encoded &&& 0x7FL
                        foundFlags <- mapFlags
                        foundValue <- mapValue
                    else
                        ()

                if foundFlags = -1L then
                    3L
                else
                    let hasGetter = (foundFlags &&& 8L) <> 0L
                    let hasSetter = (foundFlags &&& 16L) <> 0L
                    let hasAccessor = hasGetter || hasSetter
                    let heapBase = QMarkers.heapBase()
                    let rawAlloc = QMarkers.allocPtr()
                    let objMinEnd = heapBase + targetObj + 512L
                    let objAddr0 =
                        if rawAlloc <= heapBase || rawAlloc < objMinEnd then objMinEnd
                        else rawAlloc
                    let objAddr = objAddr0
                    let propsAddr = objAddr + descriptorObjectBytes
                    let objEnd = propsAddr + descriptorPropsBytes
                    let objHdr = JsObject.header objAddr
                    (objHdr .*-> fun h -> h.Packed) *<- int32 (2L ||| (0x42L <<< 8) ||| (4L <<< 16))
                    if hasAccessor then
                        (objHdr .*-> fun h -> h.ShapeId) *<- accessorDescriptorShapeId
                    else
                        (objHdr .*-> fun h -> h.ShapeId) *<- dataDescriptorShapeId
                    JsObject.propsRefPtr objHdr *<- int32 (toOffset propsAddr)
                    (JsObject.dynMapSlot objHdr .*-> fun s -> s.Value) *<- 0
                    (JsObject.hiddenStorageSlot objHdr .*-> fun s -> s.Value) *<- 0
                    let propsHdr = JsPropsArray.header propsAddr
                    (propsHdr .*-> fun h -> h.Packed) *<- uint32 (8L ||| (0x42L <<< 8) ||| (descriptorPropsCap <<< 16))
                    let mutable zi = 0L
                    while zi < descriptorPropsCap do
                        let slot = JsPropsArray.slotPtr propsHdr zi
                        (slot .*-> fun s -> s.Value) *<- 3
                        zi <- zi + 1L
                    let objProto = load64i(ctxAddr + objectProtoOffset)
                    let protoSlot = JsPropsArray.slotPtr propsHdr 0L
                    if objProto <> 0L then
                        writeBarrier propsHdr objProto
                        (protoSlot .*-> fun s -> s.Value) *<- int32 objProto
                    else
                        (protoSlot .*-> fun s -> s.Value) *<- 2
                    QMarkers.allocPtrSet objEnd |> ignore
                    let enumerableVal = if (foundFlags &&& 2L) <> 0L then 5L else 4L
                    let configurableVal = if (foundFlags &&& 4L) <> 0L then 5L else 4L
                    let enumerableSlot = JsPropsArray.slotPtr propsHdr 1L
                    let configurableSlot = JsPropsArray.slotPtr propsHdr 2L
                    (enumerableSlot .*-> fun s -> s.Value) *<- int32 enumerableVal
                    (configurableSlot .*-> fun s -> s.Value) *<- int32 configurableVal
                    if hasAccessor then
                        let undefinedVal = int64 jsUndefined
                        let getterVal =
                            if hasGetter then foundValue else undefinedVal
                        let setterVal =
                            if hasSetter then obj_get_accessor_setter targetObj liveNameStr else undefinedVal
                        let getterSlot = JsPropsArray.slotPtr propsHdr 3L
                        let setterSlot = JsPropsArray.slotPtr propsHdr 4L
                        writeBarrier propsHdr getterVal
                        writeBarrier propsHdr setterVal
                        (getterSlot .*-> fun s -> s.Value) *<- int32 getterVal
                        (setterSlot .*-> fun s -> s.Value) *<- int32 setterVal
                    else
                        let writableVal = if (foundFlags &&& 1L) <> 0L then 5L else 4L
                        let valueSlot = JsPropsArray.slotPtr propsHdr 3L
                        let writableSlot = JsPropsArray.slotPtr propsHdr 4L
                        writeBarrier propsHdr foundValue
                        (valueSlot .*-> fun s -> s.Value) *<- int32 foundValue
                        (writableSlot .*-> fun s -> s.Value) *<- int32 writableVal
                    objAddr - heapBase
            else
                3L
    @>
    defineBuiltin "js_object_get_own_property_descriptor" quot.Raw

let createJsObjectDefinePropertyBuiltin
    (ctxAddr: int64)
    (objGetByNameAddr: int64)
    (objSetPropFlagsAddr: int64)
    (objGetPropFlagsAddr: int64)
    : Builtin =
    let targetRootOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot0"))
    let nameRootOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot1"))
    let descRootOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot2"))
    let valueRootOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot3"))
    let setterRootOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot4"))
    let quot = <@
        fun (_this: int64) (obj: int64) (nameStr: int64) (desc: int64) ->
            let objTag = obj &&& 7L
            let keyTag = nameStr &&& 7L
            let descTag = desc &&& 7L
            if objTag = 0L && obj <> 0L && keyTag = 0L && nameStr <> 0L && descTag = 0L && desc <> 0L then
                store64i (ctxAddr + targetRootOffset) obj |> ignore
                store64i (ctxAddr + nameRootOffset) nameStr |> ignore
                store64i (ctxAddr + descRootOffset) desc |> ignore
                store64i (ctxAddr + valueRootOffset) 0L |> ignore
                store64i (ctxAddr + setterRootOffset) 0L |> ignore
                let missingFlags = int64 (mkSmi (-1))
                let undefinedVal = int64 jsUndefined

                let getterFlags =
                    callIndirect2 objGetPropFlagsAddr (load64i (ctxAddr + descRootOffset)) (int64 (Str.literal "get"))
                let setterFlags =
                    callIndirect2 objGetPropFlagsAddr (load64i (ctxAddr + descRootOffset)) (int64 (Str.literal "set"))
                let hasGetter = getterFlags <> missingFlags
                let hasSetter = setterFlags <> missingFlags
                let hasAccessor = hasGetter || hasSetter
                let existingFlagsTagged =
                    callIndirect2
                        objGetPropFlagsAddr
                        (load64i (ctxAddr + targetRootOffset))
                        (load64i (ctxAddr + nameRootOffset))
                let existingFlags =
                    if existingFlagsTagged = missingFlags then -1L
                    elif (existingFlagsTagged &&& 7L) = 1L then existingFlagsTagged >>> 3
                    else existingFlagsTagged
                let existingHasGetter = existingFlags >= 0L && (existingFlags &&& 8L) <> 0L
                let existingHasSetter = existingFlags >= 0L && (existingFlags &&& 16L) <> 0L
                if hasAccessor then
                    let enumerableFlags =
                        callIndirect2 objGetPropFlagsAddr (load64i (ctxAddr + descRootOffset)) (int64 (Str.literal "enumerable"))
                    let configurableFlags =
                        callIndirect2 objGetPropFlagsAddr (load64i (ctxAddr + descRootOffset)) (int64 (Str.literal "configurable"))
                    let enumerableVal =
                        if enumerableFlags <> missingFlags then
                            callIndirect2 objGetByNameAddr (load64i (ctxAddr + descRootOffset)) (int64 (Str.literal "enumerable"))
                        elif existingFlags >= 0L && (existingFlags &&& 2L) <> 0L then
                            int64 jsTrue
                        else
                            undefinedVal
                    let configurableVal =
                        if configurableFlags <> missingFlags then
                            callIndirect2 objGetByNameAddr (load64i (ctxAddr + descRootOffset)) (int64 (Str.literal "configurable"))
                        elif existingFlags >= 0L && (existingFlags &&& 4L) <> 0L then
                            int64 jsTrue
                        else
                            undefinedVal
                    let mutable flags = 0L
                    if enumerableVal = 5L then flags <- flags + 2L
                    if configurableVal = 5L then flags <- flags + 4L
                    let getterValue =
                        if hasGetter then
                            callIndirect2 objGetByNameAddr (load64i (ctxAddr + descRootOffset)) (int64 (Str.literal "get"))
                        else
                            undefinedVal
                    if hasGetter then
                        flags <- flags + 8L
                    elif existingHasGetter then
                        flags <- flags + 8L
                    let setterValue =
                        if hasSetter then
                            callIndirect2 objGetByNameAddr (load64i (ctxAddr + descRootOffset)) (int64 (Str.literal "set"))
                        else
                            undefinedVal
                    if hasSetter then
                        flags <- flags + 16L
                    elif existingHasSetter then
                        flags <- flags + 16L
                    store64i (ctxAddr + valueRootOffset) getterValue |> ignore
                    store64i (ctxAddr + setterRootOffset) setterValue |> ignore
                    let fusedNew =
                        if existingFlags < 0L then
                            objDefineOwnPropertyByNameFlags
                                (load64i (ctxAddr + targetRootOffset))
                                (load64i (ctxAddr + nameRootOffset))
                                (load64i (ctxAddr + valueRootOffset))
                                (load64i (ctxAddr + setterRootOffset))
                                ((flags <<< 3) ||| 1L)
                        else
                            int64 jsFalse
                    if fusedNew <> int64 jsTrue then
                        if hasGetter then
                            store64i (ctxAddr + valueRootOffset) getterValue |> ignore
                            callIndirect3
                                objSetPropFlagsAddr
                                (load64i (ctxAddr + targetRootOffset))
                                (load64i (ctxAddr + nameRootOffset))
                                7L
                            |> ignore
                            objSetNamedObjectProp
                                (load64i (ctxAddr + targetRootOffset))
                                (load64i (ctxAddr + nameRootOffset))
                                (load64i (ctxAddr + valueRootOffset))
                            |> ignore
                        elif existingHasGetter then
                            ()
                        else
                            store64i (ctxAddr + valueRootOffset) undefinedVal |> ignore
                            callIndirect3
                                objSetPropFlagsAddr
                                (load64i (ctxAddr + targetRootOffset))
                                (load64i (ctxAddr + nameRootOffset))
                                7L
                            |> ignore
                            objSetNamedObjectProp
                                (load64i (ctxAddr + targetRootOffset))
                                (load64i (ctxAddr + nameRootOffset))
                                (load64i (ctxAddr + valueRootOffset))
                            |> ignore
                        if hasSetter then
                            store64i (ctxAddr + valueRootOffset) setterValue |> ignore
                            obj_set_accessor_setter
                                (load64i (ctxAddr + targetRootOffset))
                                (load64i (ctxAddr + nameRootOffset))
                                (load64i (ctxAddr + valueRootOffset))
                            |> ignore
                        callIndirect3
                            objSetPropFlagsAddr
                            (load64i (ctxAddr + targetRootOffset))
                            (load64i (ctxAddr + nameRootOffset))
                            flags
                        |> ignore
                    let resultObj = load64i (ctxAddr + targetRootOffset)
                    store64i (ctxAddr + targetRootOffset) 0L |> ignore
                    store64i (ctxAddr + nameRootOffset) 0L |> ignore
                    store64i (ctxAddr + descRootOffset) 0L |> ignore
                    store64i (ctxAddr + valueRootOffset) 0L |> ignore
                    store64i (ctxAddr + setterRootOffset) 0L |> ignore
                    resultObj
                else
                    let valueFlags =
                        callIndirect2 objGetPropFlagsAddr (load64i (ctxAddr + descRootOffset)) (int64 (Str.literal "value"))
                    let writableFlags =
                        callIndirect2 objGetPropFlagsAddr (load64i (ctxAddr + descRootOffset)) (int64 (Str.literal "writable"))
                    let writableVal =
                        if writableFlags <> missingFlags then
                            callIndirect2 objGetByNameAddr (load64i (ctxAddr + descRootOffset)) (int64 (Str.literal "writable"))
                        elif existingFlags >= 0L && (existingFlags &&& 1L) <> 0L then
                            int64 jsTrue
                        else
                            undefinedVal
                    let enumerableFlags =
                        callIndirect2 objGetPropFlagsAddr (load64i (ctxAddr + descRootOffset)) (int64 (Str.literal "enumerable"))
                    let enumerableVal =
                        if enumerableFlags <> missingFlags then
                            callIndirect2 objGetByNameAddr (load64i (ctxAddr + descRootOffset)) (int64 (Str.literal "enumerable"))
                        elif existingFlags >= 0L && (existingFlags &&& 2L) <> 0L then
                            int64 jsTrue
                        else
                            undefinedVal
                    let configurableFlags =
                        callIndirect2 objGetPropFlagsAddr (load64i (ctxAddr + descRootOffset)) (int64 (Str.literal "configurable"))
                    let configurableVal =
                        if configurableFlags <> missingFlags then
                            callIndirect2 objGetByNameAddr (load64i (ctxAddr + descRootOffset)) (int64 (Str.literal "configurable"))
                        elif existingFlags >= 0L && (existingFlags &&& 4L) <> 0L then
                            int64 jsTrue
                        else
                            undefinedVal
                    if writableFlags <> missingFlags || enumerableFlags <> missingFlags || configurableFlags <> missingFlags || valueFlags <> missingFlags then
                        let targetNow = load64i (ctxAddr + targetRootOffset)
                        let nameNow = load64i (ctxAddr + nameRootOffset)
                        let descNow = load64i (ctxAddr + descRootOffset)
                        let existingData =
                            existingFlags >= 0L && (existingFlags &&& 0x18L) = 0L
                        let existingDataValue =
                            if existingData then
                                callIndirect2 objGetByNameAddr targetNow nameNow
                            else
                                undefinedVal
                        let value =
                            if valueFlags <> missingFlags then
                                callIndirect2 objGetByNameAddr descNow (int64 (Str.literal "value"))
                            else
                                existingDataValue
                        store64i (ctxAddr + valueRootOffset) value |> ignore
                        let mutable flags = 0L
                        if writableVal = 5L then flags <- flags + 1L
                        if enumerableVal = 5L then flags <- flags + 2L
                        if configurableVal = 5L then flags <- flags + 4L
                        let sameDataDescriptor = existingData && flags = existingFlags
                        let sameDataValue = valueFlags = missingFlags || value = existingDataValue
                        if sameDataDescriptor && sameDataValue then
                            ()
                        else
                            let fusedNew =
                                if existingFlags < 0L then
                                    objDefineOwnPropertyByNameFlags
                                        targetNow
                                        nameNow
                                        (load64i (ctxAddr + valueRootOffset))
                                        undefinedVal
                                        ((flags <<< 3) ||| 1L)
                                else
                                    int64 jsFalse
                            if fusedNew <> int64 jsTrue then
                                if sameDataDescriptor && (existingFlags &&& 1L) <> 0L then
                                    objSetNamedObjectProp
                                        targetNow
                                        nameNow
                                        (load64i (ctxAddr + valueRootOffset))
                                    |> ignore
                                else
                                    callIndirect3
                                        objSetPropFlagsAddr
                                        targetNow
                                        nameNow
                                        (flags ||| 1L)
                                    |> ignore
                                    objSetNamedObjectProp
                                        targetNow
                                        nameNow
                                        (load64i (ctxAddr + valueRootOffset))
                                    |> ignore
                                    callIndirect3
                                        objSetPropFlagsAddr
                                        targetNow
                                        nameNow
                                        flags
                                    |> ignore
                    let resultObj = load64i (ctxAddr + targetRootOffset)
                    store64i (ctxAddr + targetRootOffset) 0L |> ignore
                    store64i (ctxAddr + nameRootOffset) 0L |> ignore
                    store64i (ctxAddr + descRootOffset) 0L |> ignore
                    store64i (ctxAddr + valueRootOffset) 0L |> ignore
                    store64i (ctxAddr + setterRootOffset) 0L |> ignore
                    resultObj
            else
                obj
    @>
    defineBuiltin "js_object_define_property" quot.Raw

let createJsObjectDescriptorBuiltins
    (ctxAddr: int64)
    (objGetByNameAddr: int64)
    (objSetPropAddr: int64)
    (objSetPropFlagsAddr: int64)
    (objGetPropFlagsAddr: int64)
    : Builtin list =
    let targetRootOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot0"))
    let nameRootOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot1"))
    let descRootOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot2"))
    let valueRootOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot3"))
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let shapeCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeCount"))
    let propertyLookupFoundOffset = int64 (Marshal.OffsetOf<RuntimeContext>("PropertyLookupFound"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let objectSizeFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("ObjectSize"))
    let flagsFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("Flags"))
    let validityCellIdxFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("ValidityCellIdx"))
    let validityCellBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ValidityCellBase"))
    let allocPtrOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AllocPtr"))
    let allocEndOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AllocEnd"))
    let objectProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ObjectProtoAddr"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let descNameStrOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let descNameSymbolOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameSymbol"))
    let maxPB = int64 MaxPropsPerBlock
    let protoBaseShapeId = int32 (Js.Object.Shape.registry.ProtoBaseShape.Id)
    let dataDescriptorShapeId = int32 Js.Object.Shape.registry.DataDescriptorShape.Id
    let accessorDescriptorShapeId = int32 Js.Object.Shape.registry.AccessorDescriptorShape.Id
    let descriptorPropsCap = 5L
    let descriptorObjectBytes = int64 (Js.Object.JsObject.alignedObjectSize 0)
    let descriptorPropsBytes = int64 (Js.Object.JsObject.alignedPropsArrayBytes (int descriptorPropsCap))
    let shapeAllocDefinePropertyFlagsCounterAddr = shapeAllocDefinePropertyFlagsAddr

    defineBuiltins <@
        let normalizeHeapBits (bits: int64) =
            if bits = 0L || (bits &&& 7L) <> 0L then bits
            else
                let mutable live = bits
                let mutable abs = live + QMarkers.heapBase()
                let mutable heapTag = int64 (load32i abs) &&& 0xFFL
                while heapTag = 7L do
                    live <- int64 (load32i(abs + 4L))
                    abs <- live + QMarkers.heapBase()
                    heapTag <- int64 (load32i abs) &&& 0xFFL
                live

        let hashNameValue (nameStr: int64) =
            let liveNameStr = normalizeHeapBits nameStr
            let keyTag = liveNameStr &&& 7L
            if keyTag = 0L && liveNameStr <> 0L then
                let s = Str.open_ (int32 liveNameStr)
                let strLen = Str.length s
                let mutable hashI = 0L
                let mutable hash = ~~~0x340d631b7bdddcdaL
                while hashI < strLen do
                    hash <- (hash ^^^ (Str.get s hashI)) * 0x100000001b3L
                    hashI <- hashI + 1L
                hash
            else
                -1L

        let readOwnRawSlotValue (targetObj: int64) (lookupName: int64) =
            let missingSlot = -0x4000000000000000L
            let lookupHash = hashNameValue lookupName
            if lookupHash = -1L then
                missingSlot
            else
                let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                let mutable rawAbsPtr = targetObj + QMarkers.heapBase()
                let mutable headerTag0 = int64 (load32i rawAbsPtr) &&& 0xFFL
                while headerTag0 = 7L do
                    let fwd0 = int64 (load32i(rawAbsPtr + 4L))
                    rawAbsPtr <- fwd0 + QMarkers.heapBase()
                    headerTag0 <- int64 (load32i rawAbsPtr) &&& 0xFFL

                let absPtr =
                    if headerTag0 = 3L then
                        let mutable liveCompanionRaw = int64 (load32i(rawAbsPtr + 8L))
                        if (liveCompanionRaw &&& 7L) = 0L && liveCompanionRaw <> 0L then
                            let mutable companionAbs = liveCompanionRaw + QMarkers.heapBase()
                            let mutable companionTag = int64 (load32i companionAbs) &&& 0xFFL
                            while companionTag = 7L do
                                liveCompanionRaw <- int64 (load32i(companionAbs + 4L))
                                store32i(rawAbsPtr + 8L) (int32 liveCompanionRaw) |> ignore
                                companionAbs <- liveCompanionRaw + QMarkers.heapBase()
                                companionTag <- int64 (load32i companionAbs) &&& 0xFFL
                            if companionTag = 2L then companionAbs else rawAbsPtr
                        else
                            rawAbsPtr
                    else
                        rawAbsPtr

                let curShapeId = int64 (load32i(absPtr + 4L))
                let curTableIdx = curShapeId >>> 8
                let curBlk0 = shapeTableBase + curTableIdx * shapeDescSize
                let curPropCount = int64 (load32i(curBlk0 + propCountFieldOffset))
                let mutable foundValue = missingSlot
                let mutable found = 0L
                let mutable blk = curBlk0
                let mutable bj = 0L
                let mutable j = 0L
                while j < curPropCount && found = 0L do
                    if bj >= maxPB then
                        blk <- load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                        bj <- 0L
                    let desc = blk + shapeHeaderSize + bj * propDescSize
                    let h = load64i(desc + descNameHashOffset)
                    let descName = int64 (load32i(desc + descNameStrOffset))
                    let mutable nameMatches = h = lookupHash
                    if not nameMatches
                       && (descName &&& 7L) = 0L
                       && descName <> 0L
                       && (lookupName &&& 7L) = 0L
                       && lookupName <> 0L then
                        let left = Str.open_ (int32 descName)
                        let right = Str.open_ (int32 lookupName)
                        let len = Str.length left
                        if len = Str.length right then
                            nameMatches <- true
                            let mutable k = 0L
                            while k < len && nameMatches do
                                if Str.get left k <> Str.get right k then
                                    nameMatches <- false
                                k <- k + 1L
                    if nameMatches then
                        let rawSI = int64 (load32i(desc + descSlotIndexOffset))
                        let si = rawSI &&& 0xFFFFL
                        let rawFlags = (rawSI >>> 16) &&& 0xFFL
                        let hasAccessor =
                            (rawFlags &&& 0x80L) <> 0L && (rawFlags &&& 0x18L) <> 0L
                        let slotVal = int64 (load32i(int64 (load32i(absPtr + 8L)) + QMarkers.heapBase() + 4L + si * 4L))
                        if slotVal <> 7L || hasAccessor then
                            foundValue <- slotVal
                            found <- 1L
                    bj <- bj + 1L
                    j <- j + 1L
                if found = 0L then
                    let mapValue = objDynMapGet (absPtr - QMarkers.heapBase()) lookupName
                    if load64i(ctxAddr + propertyLookupFoundOffset) <> 0L then
                        foundValue <- mapValue
                foundValue

        let readOwnPropertyFlagsRaw (targetObj: int64) (lookupName: int64) =
            let lookupHash = hashNameValue lookupName
            if lookupHash = -1L then
                -1L
            else
                let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                let mutable rawAbsPtr = targetObj + QMarkers.heapBase()
                let mutable headerTag0 = int64 (load32i rawAbsPtr) &&& 0xFFL
                while headerTag0 = 7L do
                    let fwd0 = int64 (load32i(rawAbsPtr + 4L))
                    rawAbsPtr <- fwd0 + QMarkers.heapBase()
                    headerTag0 <- int64 (load32i rawAbsPtr) &&& 0xFFL

                let absPtr =
                    if headerTag0 = 3L then
                        let mutable liveCompanionRaw = int64 (load32i(rawAbsPtr + 8L))
                        if (liveCompanionRaw &&& 7L) = 0L && liveCompanionRaw <> 0L then
                            let mutable companionAbs = liveCompanionRaw + QMarkers.heapBase()
                            let mutable companionTag = int64 (load32i companionAbs) &&& 0xFFL
                            while companionTag = 7L do
                                liveCompanionRaw <- int64 (load32i(companionAbs + 4L))
                                store32i(rawAbsPtr + 8L) (int32 liveCompanionRaw) |> ignore
                                companionAbs <- liveCompanionRaw + QMarkers.heapBase()
                                companionTag <- int64 (load32i companionAbs) &&& 0xFFL
                            if companionTag = 2L then companionAbs else rawAbsPtr
                        else
                            rawAbsPtr
                    else
                        rawAbsPtr

                let curShapeId = int64 (load32i(absPtr + 4L))
                let curTableIdx = curShapeId >>> 8
                let curBlk0 = shapeTableBase + curTableIdx * shapeDescSize
                let curPropCount = int64 (load32i(curBlk0 + propCountFieldOffset))
                let mutable foundFlags = -1L
                let mutable found = 0L
                let mutable blk = curBlk0
                let mutable bj = 0L
                let mutable j = 0L
                while j < curPropCount && found = 0L do
                    if bj >= maxPB then
                        blk <- load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                        bj <- 0L
                    let desc = blk + shapeHeaderSize + bj * propDescSize
                    let h = load64i(desc + descNameHashOffset)
                    let descName = int64 (load32i(desc + descNameStrOffset))
                    let mutable nameMatches = h = lookupHash
                    if not nameMatches
                       && (descName &&& 7L) = 0L
                       && descName <> 0L
                       && (lookupName &&& 7L) = 0L
                       && lookupName <> 0L then
                        let left = Str.open_ (int32 descName)
                        let right = Str.open_ (int32 lookupName)
                        let len = Str.length left
                        if len = Str.length right then
                            nameMatches <- true
                            let mutable k = 0L
                            while k < len && nameMatches do
                                if Str.get left k <> Str.get right k then
                                    nameMatches <- false
                                k <- k + 1L
                    if nameMatches then
                        let rawSI = int64 (load32i(desc + descSlotIndexOffset))
                        let si = rawSI &&& 0xFFFFL
                        let slotVal = int64 (load32i(int64 (load32i(absPtr + 8L)) + QMarkers.heapBase() + 4L + si * 4L))
                        let rawFlags = (rawSI >>> 16) &&& 0xFFL
                        let effectiveFlags =
                            if (rawFlags &&& 0x80L) <> 0L then rawFlags &&& 0x7FL
                            else 7L
                        let hasAccessor = (effectiveFlags &&& 0x18L) <> 0L
                        if slotVal <> 7L || hasAccessor then
                            foundFlags <- effectiveFlags
                            found <- 1L
                    bj <- bj + 1L
                    j <- j + 1L
                if found = 0L then
                    let mapFlags = objDynMapGetFlags (absPtr - QMarkers.heapBase()) lookupName
                    if mapFlags >= 0L then
                        foundFlags <- mapFlags
                foundFlags

        let setOwnPropertyFlagsRaw (targetObj: int64) (lookupName: int64) (flags: int64) =
            let lookupHash = hashNameValue lookupName
            if lookupHash <> -1L then
                let rawFlagsArg =
                    if (flags &&& 7L) = 1L then flags >>> 3
                    else flags
                let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                let mutable rawAbsPtr = targetObj + QMarkers.heapBase()
                let mutable headerTag0 = int64 (load32i rawAbsPtr) &&& 0xFFL
                while headerTag0 = 7L do
                    let fwd0 = int64 (load32i(rawAbsPtr + 4L))
                    rawAbsPtr <- fwd0 + QMarkers.heapBase()
                    headerTag0 <- int64 (load32i rawAbsPtr) &&& 0xFFL

                let absPtr =
                    if headerTag0 = 3L then
                        let mutable liveCompanionRaw = int64 (load32i(rawAbsPtr + 8L))
                        if (liveCompanionRaw &&& 7L) = 0L && liveCompanionRaw <> 0L then
                            let mutable companionAbs = liveCompanionRaw + QMarkers.heapBase()
                            let mutable companionTag = int64 (load32i companionAbs) &&& 0xFFL
                            while companionTag = 7L do
                                liveCompanionRaw <- int64 (load32i(companionAbs + 4L))
                                store32i(rawAbsPtr + 8L) (int32 liveCompanionRaw) |> ignore
                                companionAbs <- liveCompanionRaw + QMarkers.heapBase()
                                companionTag <- int64 (load32i companionAbs) &&& 0xFFL
                            if companionTag = 2L then companionAbs else rawAbsPtr
                        else rawAbsPtr
                    else rawAbsPtr

                let curShapeId = int64 (load32i(absPtr + 4L))
                let curTableIdx = curShapeId >>> 8
                let curDescAddr = shapeTableBase + curTableIdx * shapeDescSize
                let curPropCount = int64 (load32i(curDescAddr + propCountFieldOffset))
                let mutable hasProp = false
                let mutable scanBlk = curDescAddr
                let mutable scanBj = 0L
                let mutable scanJ = 0L
                while scanJ < curPropCount && not hasProp do
                    if scanBj >= maxPB then
                        scanBlk <- load64i(scanBlk + shapeHeaderSize + maxPB * propDescSize)
                        scanBj <- 0L
                    let desc = scanBlk + shapeHeaderSize + scanBj * propDescSize
                    let h = load64i(desc + descNameHashOffset)
                    let descName = int64 (load32i(desc + descNameStrOffset))
                    let mutable nameMatches = h = lookupHash
                    if not nameMatches
                       && (descName &&& 7L) = 0L
                       && descName <> 0L
                       && (lookupName &&& 7L) = 0L
                       && lookupName <> 0L then
                        let left = Str.open_ (int32 descName)
                        let right = Str.open_ (int32 lookupName)
                        let len = Str.length left
                        if len = Str.length right then
                            nameMatches <- true
                            let mutable k = 0L
                            while k < len && nameMatches do
                                if Str.get left k <> Str.get right k then
                                    nameMatches <- false
                                k <- k + 1L
                    if nameMatches then hasProp <- true
                    scanBj <- scanBj + 1L
                    scanJ <- scanJ + 1L

                if hasProp then
                    let newShapeCounter = load64i(ctxAddr + shapeCountOffset)
                    store64i(ctxAddr + shapeCountOffset) (newShapeCounter + 1L) |> ignore
                    store64i shapeAllocDefinePropertyFlagsCounterAddr (load64i shapeAllocDefinePropertyFlagsCounterAddr + 1L) |> ignore
                    let newShapeId = (newShapeCounter <<< 8) ||| 2L
                    let newDescAddr = shapeTableBase + newShapeCounter * shapeDescSize
                    store32i(newDescAddr + propCountFieldOffset) (load32i(curDescAddr + propCountFieldOffset)) |> ignore
                    store32i(newDescAddr + objectSizeFieldOffset) (load32i(curDescAddr + objectSizeFieldOffset)) |> ignore
                    store32i(newDescAddr + flagsFieldOffset) (load32i(curDescAddr + flagsFieldOffset)) |> ignore
                    store32i(newDescAddr + validityCellIdxFieldOffset) 0 |> ignore
                    let oldCellIdx = int64 (load32i(curDescAddr + validityCellIdxFieldOffset))
                    if oldCellIdx > 0L then
                        store32i(load64i(ctxAddr + validityCellBaseOffset) + oldCellIdx) 0 |> ignore

                    let mutable srcBlk = curDescAddr
                    let mutable srcBj = 0L
                    let mutable dstBlk = newDescAddr
                    let mutable dstBj = 0L
                    let mutable copyJ = 0L
                    while copyJ < curPropCount do
                        if srcBj >= maxPB then
                            srcBlk <- load64i(srcBlk + shapeHeaderSize + maxPB * propDescSize)
                            srcBj <- 0L
                        if dstBj >= maxPB then
                            let ovIdx = load64i(ctxAddr + shapeCountOffset)
                            store64i(ctxAddr + shapeCountOffset) (ovIdx + 1L) |> ignore
                            store64i shapeAllocDefinePropertyFlagsCounterAddr (load64i shapeAllocDefinePropertyFlagsCounterAddr + 1L) |> ignore
                            let ovAddr = shapeTableBase + ovIdx * shapeDescSize
                            store64i(dstBlk + shapeHeaderSize + maxPB * propDescSize) ovAddr |> ignore
                            store32i ovAddr 0 |> ignore
                            store32i(ovAddr + 4L) 0 |> ignore
                            store32i(ovAddr + 8L) 0 |> ignore
                            store32i(ovAddr + 12L) 0 |> ignore
                            dstBlk <- ovAddr
                            dstBj <- 0L
                        let srcDesc = srcBlk + shapeHeaderSize + srcBj * propDescSize
                        let dstDesc = dstBlk + shapeHeaderSize + dstBj * propDescSize
                        let h = load64i(srcDesc + descNameHashOffset)
                        let descName = int64 (load32i(srcDesc + descNameStrOffset))
                        let rawSI = int64 (load32i(srcDesc + descSlotIndexOffset))
                        let mutable nameMatches = h = lookupHash
                        if not nameMatches
                           && (descName &&& 7L) = 0L
                           && descName <> 0L
                           && (lookupName &&& 7L) = 0L
                           && lookupName <> 0L then
                            let left = Str.open_ (int32 descName)
                            let right = Str.open_ (int32 lookupName)
                            let len = Str.length left
                            if len = Str.length right then
                                nameMatches <- true
                                let mutable k = 0L
                                while k < len && nameMatches do
                                    if Str.get left k <> Str.get right k then
                                        nameMatches <- false
                                    k <- k + 1L
                        let newSI =
                            if nameMatches then
                                let slotIdx = rawSI &&& 0xFFFFL
                                let rawFlags = (rawFlagsArg &&& 0x7FL) ||| 0x80L
                                slotIdx ||| (rawFlags <<< 16)
                            else rawSI
                        store64i dstDesc h |> ignore
                        store32i(dstDesc + descSlotIndexOffset) (int32 newSI) |> ignore
                        store32i(dstDesc + descNameStrOffset) (load32i(srcDesc + descNameStrOffset)) |> ignore
                        store32i(dstDesc + descNameSymbolOffset) (load32i(srcDesc + descNameSymbolOffset)) |> ignore
                        copyJ <- copyJ + 1L
                        srcBj <- srcBj + 1L
                        dstBj <- dstBj + 1L
                    store32i(absPtr + 4L) (int32 newShapeId) |> ignore
                else
                    objDynMapSetFlags (absPtr - QMarkers.heapBase()) lookupName rawFlagsArg |> ignore
            targetObj

        let patchLastPropertyFlagsRaw (targetObj: int64) (flags: int64) =
            let rawFlagsArg =
                if (flags &&& 7L) = 1L then flags >>> 3
                else flags
            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
            let mutable rawAbsPtr = targetObj + QMarkers.heapBase()
            let mutable headerTag0 = int64 (load32i rawAbsPtr) &&& 0xFFL
            while headerTag0 = 7L do
                let fwd0 = int64 (load32i(rawAbsPtr + 4L))
                rawAbsPtr <- fwd0 + QMarkers.heapBase()
                headerTag0 <- int64 (load32i rawAbsPtr) &&& 0xFFL
            let absPtr =
                if headerTag0 = 3L then
                    let companionRaw = int64 (load32i(rawAbsPtr + 8L))
                    if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then
                        let mutable companionAbs = companionRaw + QMarkers.heapBase()
                        let mutable companionTag = int64 (load32i companionAbs) &&& 0xFFL
                        while companionTag = 7L do
                            let fwd = int64 (load32i(companionAbs + 4L))
                            companionAbs <- fwd + QMarkers.heapBase()
                            companionTag <- int64 (load32i companionAbs) &&& 0xFFL
                        if companionTag = 2L then companionAbs else rawAbsPtr
                    else rawAbsPtr
                else rawAbsPtr
            let curShapeId = int64 (load32i(absPtr + 4L))
            let curDescAddr = shapeTableBase + (curShapeId >>> 8) * shapeDescSize
            let propCount = int64 (load32i(curDescAddr + propCountFieldOffset))
            if propCount > 0L then
                let targetIndex = propCount - 1L
                let mutable blk = curDescAddr
                let mutable idx = targetIndex
                while idx >= maxPB do
                    blk <- load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                    idx <- idx - maxPB
                let desc = blk + shapeHeaderSize + idx * propDescSize
                let rawSI = int64 (load32i(desc + descSlotIndexOffset))
                let slotIdx = rawSI &&& 0xFFFFL
                let rawFlags = (rawFlagsArg &&& 0x7FL) ||| 0x80L
                store32i(desc + descSlotIndexOffset) (int32 (slotIdx ||| (rawFlags <<< 16))) |> ignore
            targetObj

        let js_object_get_own_property_descriptor (_this: int64) (obj: int64) (nameStr: int64) =
            let mutable thisHeapTag = -1L
            if (_this &&& 7L) = 0L && _this <> 0L then
                let mutable thisAbs = _this + QMarkers.heapBase()
                thisHeapTag <- int64 (load32i thisAbs) &&& 0xFFL
                while thisHeapTag = 7L do
                    let fwd = int64 (load32i(thisAbs + 4L))
                    thisAbs <- fwd + QMarkers.heapBase()
                    thisHeapTag <- int64 (load32i thisAbs) &&& 0xFFL
            let mutable objHeapTag = -1L
            if (obj &&& 7L) = 0L && obj <> 0L then
                let mutable objAbs = obj + QMarkers.heapBase()
                objHeapTag <- int64 (load32i objAbs) &&& 0xFFL
                while objHeapTag = 7L do
                    let fwd = int64 (load32i(objAbs + 4L))
                    objAbs <- fwd + QMarkers.heapBase()
                    objHeapTag <- int64 (load32i objAbs) &&& 0xFFL
            let mutable nameHeapTag = -1L
            if (nameStr &&& 7L) = 0L && nameStr <> 0L then
                let mutable nameAbs = nameStr + QMarkers.heapBase()
                nameHeapTag <- int64 (load32i nameAbs) &&& 0xFFL
                while nameHeapTag = 7L do
                    let fwd = int64 (load32i(nameAbs + 4L))
                    nameAbs <- fwd + QMarkers.heapBase()
                    nameHeapTag <- int64 (load32i nameAbs) &&& 0xFFL
            let mutable targetObj = obj
            let mutable targetName = nameStr
            if nameHeapTag <> 1L then
                if (objHeapTag = 2L || objHeapTag = 3L || objHeapTag = 4L) && thisHeapTag = 1L then
                    targetName <- _this
                elif (thisHeapTag = 2L || thisHeapTag = 3L || thisHeapTag = 4L) && objHeapTag = 1L then
                    targetObj <- _this
                    targetName <- obj
            let mutable hideFunctionInternalProto = false
            if (targetObj &&& 7L) = 0L && targetObj <> 0L then
                let mutable rawAbsPtr = targetObj + QMarkers.heapBase()
                let mutable hdrTag = int64 (load32i rawAbsPtr) &&& 0xFFL
                while hdrTag = 7L do
                    let fwd = int64 (load32i(rawAbsPtr + 4L))
                    rawAbsPtr <- fwd + QMarkers.heapBase()
                    hdrTag <- int64 (load32i rawAbsPtr) &&& 0xFFL
                if hdrTag = 3L then
                    let mutable protoNameBits = targetName
                    if protoNameBits <> 0L && (protoNameBits &&& 7L) = 0L then
                        let mutable protoNameAbs = protoNameBits + QMarkers.heapBase()
                        let mutable protoNameTag = int64 (load32i protoNameAbs) &&& 0xFFL
                        while protoNameTag = 7L do
                            protoNameBits <- int64 (load32i(protoNameAbs + 4L))
                            protoNameAbs <- protoNameBits + QMarkers.heapBase()
                            protoNameTag <- int64 (load32i protoNameAbs) &&& 0xFFL
                        if protoNameTag = 1L then
                            let protoName = Str.open_ (int32 protoNameBits)
                            hideFunctionInternalProto <-
                                Str.length protoName = 9L &&
                                Str.get protoName 0L = 0x5FL &&
                                Str.get protoName 1L = 0x5FL &&
                                Str.get protoName 2L = 0x70L &&
                                Str.get protoName 3L = 0x72L &&
                                Str.get protoName 4L = 0x6FL &&
                                Str.get protoName 5L = 0x74L &&
                                Str.get protoName 6L = 0x6FL &&
                                Str.get protoName 7L = 0x5FL &&
                                Str.get protoName 8L = 0x5FL
                    objGetFunctionPrototype targetObj |> ignore
                    let companionRaw = int64 (load32i(rawAbsPtr + 8L))
                    if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then
                        targetObj <- companionRaw
            let objTag = targetObj &&& 7L
            let keyTag = targetName &&& 7L
            if objTag = 0L && targetObj <> 0L && keyTag = 0L && targetName <> 0L then
                let rawFlagsTagged =
                    if hideFunctionInternalProto then
                        int64 (mkSmi (-1))
                    else
                        callIndirect2 objGetPropFlagsAddr targetObj targetName
                let missingFlags = int64 (mkSmi (-1))
                let rawFlags =
                    if rawFlagsTagged = missingFlags then
                        -1L
                    elif (rawFlagsTagged &&& 7L) = 1L then
                        rawFlagsTagged >>> 3
                    else
                        rawFlagsTagged
                if rawFlags < 0L then
                    3L
                else
                    let foundFlags = rawFlags
                    let hasGetter = (foundFlags &&& 8L) <> 0L
                    let hasSetter = (foundFlags &&& 16L) <> 0L
                    let hasAccessor = hasGetter || hasSetter

                    let heapBase = QMarkers.heapBase()
                    let rawAlloc = QMarkers.allocPtr()
                    let objMinEnd = heapBase + targetObj + 512L
                    let objAddr0 =
                        if rawAlloc <= heapBase || rawAlloc < objMinEnd then objMinEnd
                        else rawAlloc
                    let objAddr = objAddr0
                    let propsAddr = objAddr + descriptorObjectBytes
                    let objEnd = propsAddr + descriptorPropsBytes
                    let objHdr = JsObject.header objAddr
                    (objHdr .*-> fun h -> h.Packed) *<- int32 (2L ||| (0x42L <<< 8) ||| (4L <<< 16))
                    if hasAccessor then
                        (objHdr .*-> fun h -> h.ShapeId) *<- accessorDescriptorShapeId
                    else
                        (objHdr .*-> fun h -> h.ShapeId) *<- dataDescriptorShapeId
                    JsObject.propsRefPtr objHdr *<- int32 (toOffset propsAddr)
                    (JsObject.dynMapSlot objHdr .*-> fun s -> s.Value) *<- 0
                    (JsObject.hiddenStorageSlot objHdr .*-> fun s -> s.Value) *<- 0
                    let propsHdr = JsPropsArray.header propsAddr
                    (propsHdr .*-> fun h -> h.Packed) *<- uint32 (8L ||| (0x42L <<< 8) ||| (descriptorPropsCap <<< 16))
                    let mutable zi = 0L
                    while zi < descriptorPropsCap do
                        let slot = JsPropsArray.slotPtr propsHdr zi
                        (slot .*-> fun s -> s.Value) *<- 3
                        zi <- zi + 1L
                    let objProto = load64i(ctxAddr + objectProtoOffset)
                    let protoSlot = JsPropsArray.slotPtr propsHdr 0L
                    if objProto <> 0L then
                        writeBarrier propsHdr objProto
                        (protoSlot .*-> fun s -> s.Value) *<- int32 objProto
                    else
                        (protoSlot .*-> fun s -> s.Value) *<- 2
                    QMarkers.allocPtrSet objEnd |> ignore
                    let enumerableVal = if (foundFlags &&& 2L) <> 0L then 5L else 4L
                    let configurableVal = if (foundFlags &&& 4L) <> 0L then 5L else 4L
                    let enumerableSlot = JsPropsArray.slotPtr propsHdr 1L
                    let configurableSlot = JsPropsArray.slotPtr propsHdr 2L
                    (enumerableSlot .*-> fun s -> s.Value) *<- int32 enumerableVal
                    (configurableSlot .*-> fun s -> s.Value) *<- int32 configurableVal
                    if hasAccessor then
                        let undefinedVal = int64 jsUndefined
                        let getterVal =
                            if hasGetter then
                                let missingSlot = -0x4000000000000000L
                                let mainGetter = readOwnRawSlotValue targetObj targetName
                                if mainGetter <> missingSlot then mainGetter else undefinedVal
                            else
                                undefinedVal
                        let setterVal =
                            if hasSetter then obj_get_accessor_setter targetObj targetName else undefinedVal
                        let getterSlot = JsPropsArray.slotPtr propsHdr 3L
                        let setterSlot = JsPropsArray.slotPtr propsHdr 4L
                        writeBarrier propsHdr getterVal
                        writeBarrier propsHdr setterVal
                        (getterSlot .*-> fun s -> s.Value) *<- int32 getterVal
                        (setterSlot .*-> fun s -> s.Value) *<- int32 setterVal
                    else
                        let missingSlot = -0x4000000000000000L
                        let rawValue = readOwnRawSlotValue targetObj targetName
                        let foundValue =
                            if rawValue <> missingSlot then rawValue else int64 jsUndefined
                        let writableVal = if (foundFlags &&& 1L) <> 0L then 5L else 4L
                        let valueSlot = JsPropsArray.slotPtr propsHdr 3L
                        let writableSlot = JsPropsArray.slotPtr propsHdr 4L
                        writeBarrier propsHdr foundValue
                        (valueSlot .*-> fun s -> s.Value) *<- int32 foundValue
                        (writableSlot .*-> fun s -> s.Value) *<- int32 writableVal
                    objAddr - heapBase
            else
                3L

        let js_object_define_property (_this: int64) (obj: int64) (nameStr: int64) (desc: int64) =
            let objTag = obj &&& 7L
            let keyTag = nameStr &&& 7L
            let descTag = desc &&& 7L
            if objTag = 0L && obj <> 0L && keyTag = 0L && nameStr <> 0L && descTag = 0L && desc <> 0L then
                store64i (ctxAddr + targetRootOffset) obj |> ignore
                store64i (ctxAddr + nameRootOffset) nameStr |> ignore
                store64i (ctxAddr + descRootOffset) desc |> ignore
                store64i (ctxAddr + valueRootOffset) 0L |> ignore
                let mutable rawAbsPtr = obj + QMarkers.heapBase()
                let mutable hdrTag = int64 (load32i rawAbsPtr) &&& 0xFFL
                while hdrTag = 7L do
                    let fwd = int64 (load32i(rawAbsPtr + 4L))
                    rawAbsPtr <- fwd + QMarkers.heapBase()
                    hdrTag <- int64 (load32i rawAbsPtr) &&& 0xFFL
                let targetObj =
                    if hdrTag = 3L then
                        let mutable companionRaw = int64 (load32i(rawAbsPtr + 8L))
                        if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then
                            let mutable companionAbs = companionRaw + QMarkers.heapBase()
                            let mutable companionTag = int64 (load32i companionAbs) &&& 0xFFL
                            while companionTag = 7L do
                                companionRaw <- int64 (load32i(companionAbs + 4L))
                                store32i(rawAbsPtr + 8L) (int32 companionRaw) |> ignore
                                companionAbs <- companionRaw + QMarkers.heapBase()
                                companionTag <- int64 (load32i companionAbs) &&& 0xFFL
                            if companionTag = 2L then companionRaw else obj
                        else
                            obj
                    else
                        obj
                store64i (ctxAddr + targetRootOffset) targetObj |> ignore
                let missingFlags = int64 (mkSmi (-1))
                let undefinedVal = int64 jsUndefined
                let valueName = int64 (Str.literal "value")
                let writableName = int64 (Str.literal "writable")
                let enumerableName = int64 (Str.literal "enumerable")
                let configurableName = int64 (Str.literal "configurable")
                let getName = int64 (Str.literal "get")
                let setName = int64 (Str.literal "set")

                let getterFlags =
                    callIndirect2 objGetPropFlagsAddr (load64i (ctxAddr + descRootOffset)) (int64 (Str.literal "get"))
                let setterFlags =
                    callIndirect2 objGetPropFlagsAddr (load64i (ctxAddr + descRootOffset)) (int64 (Str.literal "set"))
                let hasGetter = getterFlags <> missingFlags
                let hasSetter = setterFlags <> missingFlags
                let hasAccessor = hasGetter || hasSetter
                let existingFlagsTagged =
                    callIndirect2
                        objGetPropFlagsAddr
                        (load64i (ctxAddr + targetRootOffset))
                        (load64i (ctxAddr + nameRootOffset))
                let existingFlags =
                    if existingFlagsTagged = missingFlags then -1L
                    elif (existingFlagsTagged &&& 7L) = 1L then existingFlagsTagged >>> 3
                    else existingFlagsTagged
                let existingHasGetter = existingFlags >= 0L && (existingFlags &&& 8L) <> 0L
                let existingHasSetter = existingFlags >= 0L && (existingFlags &&& 16L) <> 0L
                if hasAccessor then
                    let enumerableFlags =
                        callIndirect2 objGetPropFlagsAddr (load64i (ctxAddr + descRootOffset)) (int64 (Str.literal "enumerable"))
                    let configurableFlags =
                        callIndirect2 objGetPropFlagsAddr (load64i (ctxAddr + descRootOffset)) (int64 (Str.literal "configurable"))
                    let enumerableVal =
                        if enumerableFlags <> missingFlags then
                            callIndirect2 objGetByNameAddr (load64i (ctxAddr + descRootOffset)) (int64 (Str.literal "enumerable"))
                        elif existingFlags >= 0L && (existingFlags &&& 2L) <> 0L then
                            int64 jsTrue
                        else undefinedVal
                    let configurableVal =
                        if configurableFlags <> missingFlags then
                            callIndirect2 objGetByNameAddr (load64i (ctxAddr + descRootOffset)) (int64 (Str.literal "configurable"))
                        elif existingFlags >= 0L && (existingFlags &&& 4L) <> 0L then
                            int64 jsTrue
                        else undefinedVal
                    let mutable flags = 0L
                    if enumerableVal = 5L then flags <- flags + 2L
                    if configurableVal = 5L then flags <- flags + 4L
                    if hasGetter then
                        let getter =
                            callIndirect2 objGetByNameAddr (load64i (ctxAddr + descRootOffset)) (int64 (Str.literal "get"))
                        store64i (ctxAddr + valueRootOffset) getter |> ignore
                        setOwnPropertyFlagsRaw
                            (load64i (ctxAddr + targetRootOffset))
                            (load64i (ctxAddr + nameRootOffset))
                            7L
                        |> ignore
                        objSetNamedObjectProp
                            (load64i (ctxAddr + targetRootOffset))
                            (load64i (ctxAddr + nameRootOffset))
                            (load64i (ctxAddr + valueRootOffset))
                        |> ignore
                        flags <- flags + 8L
                    elif existingHasGetter then
                        flags <- flags + 8L
                    else
                        store64i (ctxAddr + valueRootOffset) undefinedVal |> ignore
                        setOwnPropertyFlagsRaw
                            (load64i (ctxAddr + targetRootOffset))
                            (load64i (ctxAddr + nameRootOffset))
                            7L
                        |> ignore
                        objSetNamedObjectProp
                            (load64i (ctxAddr + targetRootOffset))
                            (load64i (ctxAddr + nameRootOffset))
                            (load64i (ctxAddr + valueRootOffset))
                        |> ignore
                    if hasSetter then
                        let setter =
                            callIndirect2 objGetByNameAddr (load64i (ctxAddr + descRootOffset)) (int64 (Str.literal "set"))
                        store64i (ctxAddr + valueRootOffset) setter |> ignore
                        obj_set_accessor_setter
                            (load64i (ctxAddr + targetRootOffset))
                            (load64i (ctxAddr + nameRootOffset))
                            (load64i (ctxAddr + valueRootOffset))
                        |> ignore
                        flags <- flags + 16L
                    elif existingHasSetter then
                        flags <- flags + 16L
                    setOwnPropertyFlagsRaw
                        (load64i (ctxAddr + targetRootOffset))
                        (load64i (ctxAddr + nameRootOffset))
                        flags
                    |> ignore
                    let resultObj = load64i (ctxAddr + targetRootOffset)
                    store64i (ctxAddr + targetRootOffset) 0L |> ignore
                    store64i (ctxAddr + nameRootOffset) 0L |> ignore
                    store64i (ctxAddr + descRootOffset) 0L |> ignore
                    store64i (ctxAddr + valueRootOffset) 0L |> ignore
                    resultObj
                else
                    let valueFlags =
                        callIndirect2 objGetPropFlagsAddr (load64i (ctxAddr + descRootOffset)) (int64 (Str.literal "value"))
                    let writableFlags =
                        callIndirect2 objGetPropFlagsAddr (load64i (ctxAddr + descRootOffset)) (int64 (Str.literal "writable"))
                    let writableVal =
                        if writableFlags <> missingFlags then
                            callIndirect2 objGetByNameAddr (load64i (ctxAddr + descRootOffset)) (int64 (Str.literal "writable"))
                        else undefinedVal
                    let enumerableFlags =
                        callIndirect2 objGetPropFlagsAddr (load64i (ctxAddr + descRootOffset)) (int64 (Str.literal "enumerable"))
                    let enumerableVal =
                        if enumerableFlags <> missingFlags then
                            callIndirect2 objGetByNameAddr (load64i (ctxAddr + descRootOffset)) (int64 (Str.literal "enumerable"))
                        else undefinedVal
                    let configurableFlags =
                        callIndirect2 objGetPropFlagsAddr (load64i (ctxAddr + descRootOffset)) (int64 (Str.literal "configurable"))
                    let configurableVal =
                        if configurableFlags <> missingFlags then
                            callIndirect2 objGetByNameAddr (load64i (ctxAddr + descRootOffset)) (int64 (Str.literal "configurable"))
                        else undefinedVal
                    if writableFlags <> missingFlags || enumerableFlags <> missingFlags || configurableFlags <> missingFlags || valueFlags <> missingFlags then
                        let existingValue =
                            readOwnRawSlotValue
                                (load64i (ctxAddr + targetRootOffset))
                                (load64i (ctxAddr + nameRootOffset))
                        let value =
                            if valueFlags <> missingFlags then
                                callIndirect2 objGetByNameAddr (load64i (ctxAddr + descRootOffset)) (int64 (Str.literal "value"))
                            elif existingValue <> -0x4000000000000000L then
                                existingValue
                            else
                                undefinedVal
                        store64i (ctxAddr + valueRootOffset) value |> ignore
                        let mutable flags = 0L
                        if writableVal = 5L then flags <- flags + 1L
                        if enumerableVal = 5L then flags <- flags + 2L
                        if configurableVal = 5L then flags <- flags + 4L
                        setOwnPropertyFlagsRaw
                            (load64i (ctxAddr + targetRootOffset))
                            (load64i (ctxAddr + nameRootOffset))
                            (flags ||| 1L)
                        |> ignore
                        objSetNamedObjectProp
                            (load64i (ctxAddr + targetRootOffset))
                            (load64i (ctxAddr + nameRootOffset))
                            (load64i (ctxAddr + valueRootOffset))
                        |> ignore
                        setOwnPropertyFlagsRaw
                            (load64i (ctxAddr + targetRootOffset))
                            (load64i (ctxAddr + nameRootOffset))
                            flags
                        |> ignore
                    let resultObj = load64i (ctxAddr + targetRootOffset)
                    store64i (ctxAddr + targetRootOffset) 0L |> ignore
                    store64i (ctxAddr + nameRootOffset) 0L |> ignore
                    store64i (ctxAddr + descRootOffset) 0L |> ignore
                    store64i (ctxAddr + valueRootOffset) 0L |> ignore
                    resultObj
            else
                obj

        let js_object_define_properties (_this: int64) (obj: int64) (props: int64) =
            if props <> int64 jsUndefined && props <> int64 jsNull then
                let keys = obj_keys props
                let lenSmi = arr_len_smi keys
                let len =
                    if (lenSmi &&& 7L) = 1L then lenSmi >>> 3
                    else 0L
                let mutable i = 0L
                while i < len do
                    let key = arr_get_index keys i
                    let desc = obj_get_by_name props key
                    js_object_define_property (int64 jsUndefined) obj key desc |> ignore
                    i <- i + 1L
            obj

        let js_object_create (_this: int64) (proto: int64) (props: int64) =
            let obj = obj_create proto
            if props <> int64 jsUndefined then
                let keys = obj_keys props
                let lenSmi = arr_len_smi keys
                let len =
                    if (lenSmi &&& 7L) = 1L then lenSmi >>> 3
                    else 0L
                let mutable i = 0L
                while i < len do
                    let key = arr_get_index keys i
                    let desc = obj_get_by_name props key
                    js_object_define_property (int64 jsUndefined) obj key desc |> ignore
                    i <- i + 1L
            obj

        let js_object_create_static (proto: int64) (props: int64) =
            let obj = obj_create proto
            if props <> int64 jsUndefined then
                let keys = obj_keys props
                let lenSmi = arr_len_smi keys
                let len =
                    if (lenSmi &&& 7L) = 1L then lenSmi >>> 3
                    else 0L
                let mutable i = 0L
                while i < len do
                    let key = arr_get_index keys i
                    let desc = obj_get_by_name props key
                    js_object_define_property (int64 jsUndefined) obj key desc |> ignore
                    i <- i + 1L
            obj

        js_object_create
    @>

let createJsArrayIndexOfBuiltin
    (methodArrIndexOfAddr: int64)
    (methodArrIndexOfFromAddr: int64)
    : Builtin =
    let quot = <@
        fun (arr: int64) (elem: int64) (fromIdx: int64) ->
            if fromIdx = int64 jsUndefined then
                callIndirect2 methodArrIndexOfAddr arr elem
            else
                let tag = fromIdx &&& 7L
                if tag = 1L then
                    callIndirect3 methodArrIndexOfFromAddr arr elem fromIdx
                else
                    callIndirect2 methodArrIndexOfAddr arr elem
    @>
    defineBuiltin "js_array_index_of" quot.Raw

let createJsArrayFromBuiltin
    (fnApplyAddr: int64)
    (methodArrPushAddr: int64)
    : Builtin =
    let quot = <@
        fun (_this: int64) (arr: int64) (mapFn: int64) (thisArg: int64) ->
            let iteratorName = int64 (Str.literal "@@1")
            let nextName = int64 (Str.literal "next")
            let doneName = int64 (Str.literal "done")
            let valueName = int64 (Str.literal "value")
            let lengthName = int64 (Str.literal "length")
            let resultAbs = Arr.create 4L
            Arr.setLength resultAbs 0L
            let result = int64 (Arr.finish resultAbs)

            let mutable hasMapper = 1L
            if mapFn = int64 jsUndefined then hasMapper <- 0L
            if mapFn = int64 jsNull then hasMapper <- 0L
            if mapFn = int64 jsFalse then hasMapper <- 0L
            if mapFn = int64 (mkSmi 0) then hasMapper <- 0L

            let iterFn = obj_get_by_name arr iteratorName
            let mutable hasIter = 1L
            if iterFn = int64 jsUndefined then hasIter <- 0L
            if iterFn = int64 jsNull then hasIter <- 0L
            if hasIter = 1L then
                let noArgsAbs = Arr.create 1L
                Arr.setLength noArgsAbs 0L
                let noArgs = int64 (Arr.finish noArgsAbs)
                let iter = callIndirect3 fnApplyAddr iterFn arr noArgs
                let mutable idx = 0L
                let mutable done_ = 0L
                while done_ = 0L do
                    let nextFn = obj_get_by_name iter nextName
                    let step = callIndirect3 fnApplyAddr nextFn iter noArgs
                    let isDone = obj_get_by_name step doneName
                    if isDone = int64 jsTrue then
                        done_ <- 1L
                    else
                        let value = obj_get_by_name step valueName
                        if hasMapper = 1L then
                            let argsAbs = Arr.create 2L
                            Arr.set argsAbs 0L (int32 value)
                            Arr.set argsAbs 1L (mkSmi (int32 idx))
                            let argsVal = int64 (Arr.finish argsAbs)
                            let mapped = callIndirect3 fnApplyAddr mapFn thisArg argsVal
                            callIndirect2 methodArrPushAddr result mapped |> ignore
                        else
                            callIndirect2 methodArrPushAddr result value |> ignore
                        idx <- idx + 1L
            else
                let lenVal = obj_get_by_name arr lengthName
                let len =
                    if (lenVal &&& 7L) = 1L then lenVal >>> 3
                    else 0L
                let mutable j = 0L
                while j < len do
                    let mutable temp1 = j
                    let mutable digs = 1L
                    while temp1 >= 10L do
                        digs <- digs + 1L
                        temp1 <- temp1 / 10L
                    let s = Str.create digs
                    if j = 0L then
                        Str.set s 0L 48L
                    else
                        let mutable temp2 = j
                        let mutable pos = digs - 1L
                        while temp2 > 0L do
                            Str.set s pos (temp2 % 10L + 48L)
                            temp2 <- temp2 / 10L
                            pos <- pos - 1L
                    let key = int64 (Str.finish s)
                    let value = obj_get_by_name arr key
                    if hasMapper = 1L then
                        let argsAbs = Arr.create 2L
                        Arr.set argsAbs 0L (int32 value)
                        Arr.set argsAbs 1L (mkSmi (int32 j))
                        let argsVal = int64 (Arr.finish argsAbs)
                        let mapped = callIndirect3 fnApplyAddr mapFn thisArg argsVal
                        callIndirect2 methodArrPushAddr result mapped |> ignore
                    else
                        callIndirect2 methodArrPushAddr result value |> ignore
                    j <- j + 1L

            result
    @>
    defineBuiltin "js_array_from" quot.Raw

let createJsArrayFromBuiltins
    (fnApplyAddr: int64)
    (methodArrPushAddr: int64)
    : Builtin list =
    let spreadTargetRootOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot4"))
    let spreadSourceRootOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot5"))
    defineBuiltins <@
        let hasMapper (mapFn: int64) =
            let mutable hasMapper = 1L
            if mapFn = int64 jsUndefined then hasMapper <- 0L
            if mapFn = int64 jsNull then hasMapper <- 0L
            if mapFn = int64 jsFalse then hasMapper <- 0L
            if mapFn = int64 (mkSmi 0) then hasMapper <- 0L
            hasMapper

        let decimalKey (idx: int64) =
            let mutable temp1 = idx
            let mutable digs = 1L
            while temp1 >= 10L do
                digs <- digs + 1L
                temp1 <- temp1 / 10L
            let s = Str.create digs
            if idx = 0L then
                Str.set s 0L 48L
            else
                let mutable temp2 = idx
                let mutable pos = digs - 1L
                while temp2 > 0L do
                    Str.set s pos (temp2 % 10L + 48L)
                    temp2 <- temp2 / 10L
                    pos <- pos - 1L
            int64 (Str.finish s)

        let mapValue (fnApplyAddrV: int64) (mapFn: int64) (thisArg: int64) (value: int64) (idx: int64) =
            let argsAbs = Arr.create 2L
            Arr.set argsAbs 0L (int32 value)
            Arr.set argsAbs 1L (mkSmi (int32 idx))
            let argsVal = int64 (Arr.finish argsAbs)
            callIndirect3 fnApplyAddrV mapFn thisArg argsVal

        let pushMappedOrValue (pushAddrV: int64) (fnApplyAddrV: int64) (result: int64) (mapFn: int64) (thisArg: int64) (hasMapperV: int64) (value: int64) (idx: int64) =
            if hasMapperV = 1L then
                let mapped = mapValue fnApplyAddrV mapFn thisArg value idx
                callIndirect2 pushAddrV result mapped |> ignore
            else
                callIndirect2 pushAddrV result value |> ignore

        let array_spread_append (result: int64) (source: int64) =
            let ctx = contextBase()
            store64i (ctx + spreadTargetRootOffset) result |> ignore
            store64i (ctx + spreadSourceRootOffset) source |> ignore
            let mutable appendedFast = 0L
            let sourceLive = load64i (ctx + spreadSourceRootOffset)
            if (sourceLive &&& 7L) = 0L && sourceLive <> 0L then
                let sourceAbs = Arr.open_ (int32 sourceLive)
                if load8i sourceAbs = 4L then
                    let len = Arr.length sourceAbs
                    let mutable i = 0L
                    while i < len do
                        let value = int64 (Arr.get sourceAbs i)
                        callIndirect2 methodArrPushAddr (load64i (ctx + spreadTargetRootOffset)) value |> ignore
                        i <- i + 1L
                    appendedFast <- 1L
            let iteratorName = int64 (Str.literal "@@1")
            let nextName = int64 (Str.literal "next")
            let doneName = int64 (Str.literal "done")
            let valueName = int64 (Str.literal "value")
            let lengthName = int64 (Str.literal "length")
            if appendedFast = 0L then
                let iterFn = obj_get_by_name (load64i (ctx + spreadSourceRootOffset)) iteratorName
                let mutable hasIter = 1L
                if iterFn = int64 jsUndefined then hasIter <- 0L
                if iterFn = int64 jsNull then hasIter <- 0L
                if hasIter = 1L then
                    let noArgsAbs = Arr.create 1L
                    Arr.setLength noArgsAbs 0L
                    let noArgs = int64 (Arr.finish noArgsAbs)
                    let iter = callIndirect3 fnApplyAddr iterFn (load64i (ctx + spreadSourceRootOffset)) noArgs
                    let mutable done_ = 0L
                    while done_ = 0L do
                        let nextFn = obj_get_by_name iter nextName
                        let step = callIndirect3 fnApplyAddr nextFn iter noArgs
                        let isDone = obj_get_by_name step doneName
                        if isDone = int64 jsTrue then
                            done_ <- 1L
                        else
                            let value = obj_get_by_name step valueName
                            callIndirect2 methodArrPushAddr (load64i (ctx + spreadTargetRootOffset)) value |> ignore
                else
                    let lenVal = obj_get_by_name (load64i (ctx + spreadSourceRootOffset)) lengthName
                    let len =
                        if (lenVal &&& 7L) = 1L then lenVal >>> 3
                        else 0L
                    let mutable j = 0L
                    while j < len do
                        let key = decimalKey j
                        let value = obj_get_by_name (load64i (ctx + spreadSourceRootOffset)) key
                        callIndirect2 methodArrPushAddr (load64i (ctx + spreadTargetRootOffset)) value |> ignore
                        j <- j + 1L
            let target = load64i (ctx + spreadTargetRootOffset)
            store64i (ctx + spreadTargetRootOffset) 0L |> ignore
            store64i (ctx + spreadSourceRootOffset) 0L |> ignore
            target

        let js_array_from (_this: int64) (arr: int64) (mapFn: int64) (thisArg: int64) =
            let iteratorName = int64 (Str.literal "@@1")
            let nextName = int64 (Str.literal "next")
            let doneName = int64 (Str.literal "done")
            let valueName = int64 (Str.literal "value")
            let lengthName = int64 (Str.literal "length")
            let resultAbs = Arr.create 4L
            Arr.setLength resultAbs 0L
            let result = int64 (Arr.finish resultAbs)
            let hasMapperV = hasMapper mapFn

            let iterFn = obj_get_by_name arr iteratorName
            let mutable hasIter = 1L
            if iterFn = int64 jsUndefined then hasIter <- 0L
            if iterFn = int64 jsNull then hasIter <- 0L
            if hasIter = 1L then
                let noArgsAbs = Arr.create 1L
                Arr.setLength noArgsAbs 0L
                let noArgs = int64 (Arr.finish noArgsAbs)
                let iter = callIndirect3 fnApplyAddr iterFn arr noArgs
                let mutable idx = 0L
                let mutable done_ = 0L
                while done_ = 0L do
                    let nextFn = obj_get_by_name iter nextName
                    let step = callIndirect3 fnApplyAddr nextFn iter noArgs
                    let isDone = obj_get_by_name step doneName
                    if isDone = int64 jsTrue then
                        done_ <- 1L
                    else
                        let value = obj_get_by_name step valueName
                        pushMappedOrValue methodArrPushAddr fnApplyAddr result mapFn thisArg hasMapperV value idx
                        idx <- idx + 1L
            else
                let lenVal = obj_get_by_name arr lengthName
                let len =
                    if (lenVal &&& 7L) = 1L then lenVal >>> 3
                    else 0L
                let mutable j = 0L
                while j < len do
                    let key = decimalKey j
                    let value = obj_get_by_name arr key
                    pushMappedOrValue methodArrPushAddr fnApplyAddr result mapFn thisArg hasMapperV value j
                    j <- j + 1L

            result

        let js_array_from_static (arr: int64) (mapFn: int64) (thisArg: int64) =
            js_array_from (int64 jsUndefined) arr mapFn thisArg

        js_array_from
    @>

let createJsObjectDefinePropertiesBuiltin () : Builtin =
    let quot = <@
        fun (_this: int64) (obj: int64) (props: int64) ->
            if props <> int64 jsUndefined && props <> int64 jsNull then
                let keys = obj_keys props
                let lenSmi = arr_len_smi keys
                let len =
                    if (lenSmi &&& 7L) = 1L then lenSmi >>> 3
                    else 0L
                let mutable i = 0L
                while i < len do
                    let key = arr_get_index keys i
                    let desc = obj_get_by_name props key
                    js_object_define_property (int64 jsUndefined) obj key desc |> ignore
                    i <- i + 1L
            obj
    @>
    defineBuiltin "js_object_define_properties" quot.Raw

let createJsObjectDefinePropertiesStaticBuiltin () : Builtin =
    let quot = <@
        fun (obj: int64) (props: int64) ->
            if props <> int64 jsUndefined && props <> int64 jsNull then
                let keys = obj_keys props
                let lenSmi = arr_len_smi keys
                let len =
                    if (lenSmi &&& 7L) = 1L then lenSmi >>> 3
                    else 0L
                let mutable i = 0L
                while i < len do
                    let key = arr_get_index keys i
                    let desc = obj_get_by_name props key
                    js_object_define_property (int64 jsUndefined) obj key desc |> ignore
                    i <- i + 1L
            obj
    @>
    defineBuiltin "js_object_define_properties_static" quot.Raw

let createJsObjectConstructorBuiltin () : Builtin =
    let quot = <@
        fun (value: int64) ->
            if value = int64 jsUndefined || value = int64 jsNull then
                obj_create_default 0L
            else
                value
    @>
    defineBuiltin "js_object_constructor" quot.Raw

let createJsArrayConstructorBootstrapBuiltin () : Builtin =
    let quot = <@
        fun (argc: int64) (value: int64) ->
            let makeArray (length: int64) =
                let arrAbs = Arr.create length
                let mutable i = 0L
                while i < length do
                    Arr.set arrAbs i 7
                    i <- i + 1L
                int64 (Arr.finish arrAbs)

            if argc <= 0L then
                makeArray 0L
            elif argc = 1L then
                let tag = value &&& 7L
                if tag = 1L then
                    let length = int64 (decodeSmi (int32 value))
                    if length >= 0L then
                        makeArray length
                    else
                        let arrAbs = Arr.create 1L
                        Arr.set arrAbs 0L (int32 value)
                        int64 (Arr.finish arrAbs)
                else
                    let arrAbs = Arr.create 1L
                    Arr.set arrAbs 0L (int32 value)
                    int64 (Arr.finish arrAbs)
            else
                let arrAbs = Arr.create 1L
                Arr.set arrAbs 0L (int32 value)
                int64 (Arr.finish arrAbs)
    @>
    defineBuiltin "js_array_constructor_bootstrap" quot.Raw

let createJsNumberConstructorBootstrapBuiltin () : Builtin =
    let quot = <@
        fun (argc: int64) (value: int64) ->
            if argc <= 0L then
                int64 (mkSmi 0)
            else
                let tag = value &&& 7L
                if tag = 1L then
                    value
                elif tag = 0L && value <> 0L then
                    let abs = toAbsolute (int32 value)
                    if int64 (load8i abs) = 0L then
                        value
                    else
                        int64 (Num.create 0x7FF8000000000000L)
                elif value = int64 jsTrue then
                    int64 (mkSmi 1)
                elif value = int64 jsFalse || value = int64 jsNull then
                    int64 (mkSmi 0)
                else
                    int64 (Num.create 0x7FF8000000000000L)
    @>
    defineBuiltin "js_number_constructor_bootstrap" quot.Raw

let createJsTypedArrayConstructorBootstrapBuiltin (ctxAddr: int64) (ctorName: string) (builtinName: string) (elementBytes: int64) : Builtin =
    let typedArraySetFnOffset = int64 (Marshal.OffsetOf<RuntimeContext>("TypedArraySetFn"))
    let typedArraySubarrayFnOffset = int64 (Marshal.OffsetOf<RuntimeContext>("TypedArraySubarrayFn"))
    let typedArraySliceFnOffset = int64 (Marshal.OffsetOf<RuntimeContext>("TypedArraySliceFn"))
    let globalThisOffset = int64 (Marshal.OffsetOf<RuntimeContext>("GlobalThis"))
    let propertyLookupFoundOffset = int64 (Marshal.OffsetOf<RuntimeContext>("PropertyLookupFound"))
    let ctorNameText = ctorName
    let toStringTagText = "[object " + ctorName + "]"
    let elementBytesBits = int64 (mkSmi (int32 elementBytes))
    let quot = <@
        fun (value: int64) (byteOffsetArg: int64) (lengthArg: int64) ->
            let ctorNameBits = int64 (Str.literal ctorNameText)
            let toStringTagBits = int64 (Str.literal toStringTagText)
            let valueToLength (bits: int64) =
                let tag = bits &&& 7L
                if tag = 1L then
                    int64 (decodeSmi (int32 bits))
                elif tag = 0L && bits <> 0L then
                    let abs = toAbsolute (int32 bits)
                    if int64 (load8i abs) = 0L then FloatI.toInt (Num.bits abs) else 0L
                else
                    0L
            let getGlobalPrototype (ctorName: int64) =
                let mutable globalThis = int64 (load32i(ctxAddr + globalThisOffset))
                if globalThis = 0L then
                    int64 jsUndefined
                else
                    let mutable globalAbs = globalThis + QMarkers.heapBase()
                    let mutable globalTag = int64 (load32i globalAbs) &&& 0xFFL
                    while globalTag = 7L do
                        globalThis <- int64 (load32i(globalAbs + 4L))
                        globalAbs <- globalThis + QMarkers.heapBase()
                        globalTag <- int64 (load32i globalAbs) &&& 0xFFL
                    store32i(ctxAddr + globalThisOffset) (int32 globalThis) |> ignore
                    let ctor = obj_get_by_name globalThis ctorName
                    if ctor <> 0L && (ctor &&& 7L) = 0L then
                        obj_get_by_name ctor (int64 (Str.literal "prototype"))
                    else
                        int64 jsUndefined
            let allocBackingArray (byteLength: int64) =
                let data = Arr.create byteLength
                store32i (data + 4L) (mkSmi (int32 byteLength)) |> ignore
                let mutable i = 0L
                while i < byteLength do
                    Arr.set data i 7
                    i <- i + 1L
                int64 (Arr.finish data)
            let createArrayBuffer (byteLength: int64) =
                let bufferBits = obj_create_default 0L
                objSetNamedObjectPropStruct bufferBits (int64 (Str.literal "byteLength")) (int64 (mkSmi (int32 byteLength))) |> ignore
                let dataName = int64 (Str.literal "__arrayBufferData")
                objSetNamedObjectPropStruct bufferBits dataName (allocBackingArray byteLength) |> ignore
                obj_set_prop_flags bufferBits dataName (int64 (mkSmi 5)) |> ignore
                let tagName = int64 (Str.literal "__arrayBufferToStringTag")
                objSetNamedObjectPropStruct bufferBits tagName (int64 (Str.literal "[object ArrayBuffer]")) |> ignore
                obj_set_prop_flags bufferBits tagName (int64 (mkSmi 5)) |> ignore
                let proto = getGlobalPrototype (int64 (Str.literal "ArrayBuffer"))
                if proto <> int64 jsUndefined then
                    objSetNamedObjectProp bufferBits (int64 (Str.literal "__proto__")) proto |> ignore
                bufferBits
            let mutable length = 0L
            let mutable byteOffset = 0L
            let mutable sourceBuffer = 0L
            let mutable copySource = 0L
            if value <> int64 jsUndefined then
                if value <> 0L && (value &&& 7L) = 0L then
                    let sourceElemBytesBits = obj_get_by_name value (int64 (Str.literal "__typedArrayBytesPerElement"))
                    let sourceIsTypedArray = load64i(ctxAddr + propertyLookupFoundOffset) <> 0L && (sourceElemBytesBits &&& 7L) = 1L
                    if sourceIsTypedArray then
                        let lengthBits = obj_get_by_name value (int64 (Str.literal "length"))
                        length <- if (lengthBits &&& 7L) = 1L then lengthBits >>> 3 else 0L
                        copySource <- value
                    else
                        let dataBits = obj_get_by_name value (int64 (Str.literal "__arrayBufferData"))
                        let hasBacking = load64i(ctxAddr + propertyLookupFoundOffset) <> 0L && dataBits <> int64 jsUndefined
                        let byteLengthBits = obj_get_by_name value (int64 (Str.literal "byteLength"))
                        let byteLengthFound = load64i(ctxAddr + propertyLookupFoundOffset)
                        let hostChainBits = obj_get_by_name value (int64 (Str.literal "__arrayBufferHostChainId"))
                        let hasHostChain =
                            load64i(ctxAddr + propertyLookupFoundOffset) <> 0L
                            && (hostChainBits &&& 7L) = 1L
                            && (hostChainBits >>> 3) > 0L
                        if (hasBacking || hasHostChain) && byteLengthFound <> 0L && (byteLengthBits &&& 7L) = 1L then
                            let sourceByteLength = byteLengthBits >>> 3
                            sourceBuffer <- value
                            byteOffset <- valueToLength byteOffsetArg
                            if byteOffset < 0L then byteOffset <- 0L
                            if byteOffset > sourceByteLength then byteOffset <- sourceByteLength
                            if lengthArg <> int64 jsUndefined then
                                length <- valueToLength lengthArg
                                if length < 0L then length <- 0L
                                let maxLength = (sourceByteLength - byteOffset) / (elementBytesBits >>> 3)
                                if length > maxLength then length <- maxLength
                            else
                                length <- (sourceByteLength - byteOffset) / (elementBytesBits >>> 3)
                        else
                            let lengthBits = obj_get_by_name value (int64 (Str.literal "length"))
                            if load64i(ctxAddr + propertyLookupFoundOffset) <> 0L && (lengthBits &&& 7L) = 1L then
                                length <- lengthBits >>> 3
                                copySource <- value
                            else
                                length <- valueToLength value
                else
                    length <- valueToLength value
            if length < 0L then
                length <- 0L

            let byteLength = length * (elementBytesBits >>> 3)
            if sourceBuffer = 0L then
                sourceBuffer <- createArrayBuffer byteLength
            let viewBits = obj_create_default 0L
            objSetNamedObjectPropStruct viewBits (int64 (Str.literal "length")) (int64 (mkSmi (int32 length))) |> ignore
            objSetNamedObjectPropStruct viewBits (int64 (Str.literal "byteLength")) (int64 (mkSmi (int32 byteLength))) |> ignore
            objSetNamedObjectPropStruct viewBits (int64 (Str.literal "byteOffset")) (int64 (mkSmi (int32 byteOffset))) |> ignore
            objSetNamedObjectPropStruct viewBits (int64 (Str.literal "buffer")) sourceBuffer |> ignore
            let elemBytesName = int64 (Str.literal "__typedArrayBytesPerElement")
            objSetNamedObjectPropStruct viewBits elemBytesName elementBytesBits |> ignore
            obj_set_prop_flags viewBits elemBytesName (int64 (mkSmi 5)) |> ignore
            let ctorNameProp = int64 (Str.literal "__typedArrayCtorName")
            objSetNamedObjectPropStruct viewBits ctorNameProp ctorNameBits |> ignore
            obj_set_prop_flags viewBits ctorNameProp (int64 (mkSmi 5)) |> ignore
            let toStringTagProp = int64 (Str.literal "__typedArrayToStringTag")
            objSetNamedObjectPropStruct viewBits toStringTagProp toStringTagBits |> ignore
            obj_set_prop_flags viewBits toStringTagProp (int64 (mkSmi 5)) |> ignore
            let proto = getGlobalPrototype ctorNameBits
            if proto <> int64 jsUndefined then
                objSetNamedObjectProp viewBits (int64 (Str.literal "__proto__")) proto |> ignore
            let subarrayFn = load64i(ctxAddr + typedArraySubarrayFnOffset)
            if subarrayFn <> 0L && subarrayFn <> int64 jsUndefined then
                let subarrayName = int64 (Str.literal "subarray")
                objSetNamedObjectProp viewBits subarrayName subarrayFn |> ignore
                obj_set_prop_flags viewBits subarrayName (int64 (mkSmi 5)) |> ignore
            let sliceFn = load64i(ctxAddr + typedArraySliceFnOffset)
            if sliceFn <> 0L && sliceFn <> int64 jsUndefined then
                let sliceName = int64 (Str.literal "slice")
                objSetNamedObjectProp viewBits sliceName sliceFn |> ignore
                obj_set_prop_flags viewBits sliceName (int64 (mkSmi 5)) |> ignore
            let setFn = load64i(ctxAddr + typedArraySetFnOffset)
            if setFn <> 0L && setFn <> int64 jsUndefined then
                let setName = int64 (Str.literal "set")
                objSetNamedObjectProp viewBits setName setFn |> ignore
                obj_set_prop_flags viewBits setName (int64 (mkSmi 5)) |> ignore
            if copySource <> 0L then
                let mutable i = 0L
                while i < length do
                    obj_set_by_val viewBits (int64 (mkSmi (int32 i))) (obj_get_by_val copySource (int64 (mkSmi (int32 i)))) |> ignore
                    i <- i + 1L
            viewBits
    @>
    defineBuiltin builtinName quot.Raw

let createJsArrayBufferConstructorBuiltin (ctxAddr: int64) : Builtin =
    let globalThisOffset = int64 (Marshal.OffsetOf<RuntimeContext>("GlobalThis"))
    let quot = <@
        fun (lengthValue: int64) ->
            let valueToLength (bits: int64) =
                let tag = bits &&& 7L
                if tag = 1L then
                    int64 (decodeSmi (int32 bits))
                elif tag = 0L && bits <> 0L then
                    let abs = toAbsolute (int32 bits)
                    if int64 (load8i abs) = 0L then FloatI.toInt (Num.bits abs) else 0L
                else
                    0L
            let allocBackingArray (byteLength: int64) =
                let data = Arr.create byteLength
                store32i (data + 4L) (mkSmi (int32 byteLength)) |> ignore
                let mutable i = 0L
                while i < byteLength do
                    Arr.set data i 7
                    i <- i + 1L
                int64 (Arr.finish data)
            let mutable length = valueToLength lengthValue
            if length < 0L then length <- 0L
            let bufferBits = obj_create_default 0L
            objSetNamedObjectPropStruct bufferBits (int64 (Str.literal "byteLength")) (int64 (mkSmi (int32 length))) |> ignore
            let dataName = int64 (Str.literal "__arrayBufferData")
            objSetNamedObjectPropStruct bufferBits dataName (allocBackingArray length) |> ignore
            obj_set_prop_flags bufferBits dataName (int64 (mkSmi 5)) |> ignore
            let tagName = int64 (Str.literal "__arrayBufferToStringTag")
            objSetNamedObjectPropStruct bufferBits tagName (int64 (Str.literal "[object ArrayBuffer]")) |> ignore
            obj_set_prop_flags bufferBits tagName (int64 (mkSmi 5)) |> ignore
            let mutable globalThis = int64 (load32i(ctxAddr + globalThisOffset))
            if globalThis <> 0L then
                let ctor = obj_get_by_name globalThis (int64 (Str.literal "ArrayBuffer"))
                if ctor <> 0L && (ctor &&& 7L) = 0L then
                    let proto = obj_get_by_name ctor (int64 (Str.literal "prototype"))
                    if proto <> int64 jsUndefined then
                        objSetNamedObjectProp bufferBits (int64 (Str.literal "__proto__")) proto |> ignore
            bufferBits
    @>
    defineBuiltin "js_array_buffer_constructor" quot.Raw

let createJsArrayBufferIsViewBuiltin () : Builtin =
    let quot = <@
        fun (value: int64) ->
            if value <> 0L && (value &&& 7L) = 0L then
                let byteLengthBits = obj_get_by_name value (int64 (Str.literal "byteLength"))
                let bufferBits = obj_get_by_name value (int64 (Str.literal "buffer"))
                if (byteLengthBits &&& 7L) = 1L && bufferBits <> int64 jsUndefined then int64 jsTrue else int64 jsFalse
            else
                int64 jsFalse
    @>
    defineBuiltin "js_array_buffer_is_view" quot.Raw

let createJsDataViewConstructorBuiltin (ctxAddr: int64) : Builtin =
    let globalThisOffset = int64 (Marshal.OffsetOf<RuntimeContext>("GlobalThis"))
    let quot = <@
        fun (bufferValue: int64) (byteOffsetValue: int64) (byteLengthValue: int64) ->
            let valueToLength (bits: int64) =
                let tag = bits &&& 7L
                if tag = 1L then
                    int64 (decodeSmi (int32 bits))
                elif tag = 0L && bits <> 0L then
                    let abs = toAbsolute (int32 bits)
                    if int64 (load8i abs) = 0L then FloatI.toInt (Num.bits abs) else 0L
                else
                    0L
            let mutable sourceLength = 0L
            if bufferValue <> 0L && (bufferValue &&& 7L) = 0L then
                let byteLengthBits = obj_get_by_name bufferValue (int64 (Str.literal "byteLength"))
                if (byteLengthBits &&& 7L) = 1L then sourceLength <- byteLengthBits >>> 3
            let mutable byteOffset = valueToLength byteOffsetValue
            let mutable invalidRange = byteOffset < 0L || byteOffset > sourceLength
            let mutable byteLength =
                if byteLengthValue <> int64 jsUndefined then valueToLength byteLengthValue
                else sourceLength - byteOffset
            if byteLength < 0L || byteOffset + byteLength > sourceLength then invalidRange <- true
            if invalidRange then
                js_throw_range_error () |> ignore
            let viewBits = obj_create_default 0L
            objSetNamedObjectPropStruct viewBits (int64 (Str.literal "buffer")) bufferValue |> ignore
            objSetNamedObjectPropStruct viewBits (int64 (Str.literal "byteOffset")) (int64 (mkSmi (int32 byteOffset))) |> ignore
            objSetNamedObjectPropStruct viewBits (int64 (Str.literal "byteLength")) (int64 (mkSmi (int32 byteLength))) |> ignore
            let tagName = int64 (Str.literal "__dataViewToStringTag")
            objSetNamedObjectPropStruct viewBits tagName (int64 (Str.literal "[object DataView]")) |> ignore
            obj_set_prop_flags viewBits tagName (int64 (mkSmi 5)) |> ignore
            let mutable globalThis = int64 (load32i(ctxAddr + globalThisOffset))
            if globalThis <> 0L then
                let ctor = obj_get_by_name globalThis (int64 (Str.literal "DataView"))
                if ctor <> 0L && (ctor &&& 7L) = 0L then
                    let proto = obj_get_by_name ctor (int64 (Str.literal "prototype"))
                    if proto <> int64 jsUndefined then
                        objSetNamedObjectProp viewBits (int64 (Str.literal "__proto__")) proto |> ignore
            viewBits
    @>
    defineBuiltin "js_dataview_constructor" quot.Raw

let createJsDataViewGetUint8Builtin () : Builtin =
    let perfEnabledAddr = builtinPerfEnabledAddr
    let fastCounterAddr = dataViewGetUint8FastAddr
    let slowCounterAddr = dataViewGetUint8SlowAddr
    let missThisCounterAddr = dataViewGetUint8MissThisAddr
    let missViewSlotsCounterAddr = dataViewGetUint8MissViewSlotsAddr
    let missBufferCounterAddr = dataViewGetUint8MissBufferAddr
    let missBufferSlotsCounterAddr = dataViewGetUint8MissBufferSlotsAddr
    let missDataCounterAddr = dataViewGetUint8MissDataAddr
    let missBoundsCounterAddr = dataViewGetUint8MissBoundsAddr
    let lastBaseAddr = dataViewGetUint8LastBaseAddr
    let lastIndexAddr = dataViewGetUint8LastIndexAddr
    let lastByteIndexAddr = dataViewGetUint8LastByteIndexAddr
    let lastDataLengthAddr = dataViewGetUint8LastDataLengthAddr
    let largeArrayLengthSentinel = Js.QuoteLang.TypedPtr.Offsets.LargeArrayLengthSentinel
    let quot = <@
        fun (thisArg: int64) (offsetValue: int64) ->
            let perfEnabled = load64i perfEnabledAddr <> 0L
            let offsetLow0 = offsetValue &&& 0xFFFFFFFFL
            let offsetBits =
                if (offsetLow0 &&& 0x80000000L) <> 0L then offsetLow0 ||| ~~~0xFFFFFFFFL else offsetLow0
            let mutable idx = 0L
            if (offsetBits &&& 7L) = 1L then
                idx <- offsetBits >>> 3
            elif offsetBits <> 0L && (offsetBits &&& 7L) = 0L then
                let mutable offLive = offsetBits
                let mutable offAbs = toAbsolute (int32 offLive)
                let mutable offTag = int64 (JsString.tag (JsString.header offAbs))
                while offTag = 7L do
                    offLive <- int64 (JsForwarding.forwarded (JsForwarding.header offAbs))
                    offAbs <- toAbsolute (int32 offLive)
                    offTag <- int64 (JsString.tag (JsString.header offAbs))
                if offTag = 0L then
                    idx <- FloatI.toInt (Num.bits offAbs)

            let thisLow0 = thisArg &&& 0xFFFFFFFFL
            let mutable thisLive =
                if (thisLow0 &&& 0x80000000L) <> 0L then thisLow0 ||| ~~~0xFFFFFFFFL else thisLow0
            let mutable thisAbs = 0L
            let mutable thisTag = -1L
            if thisLive <> 0L && (thisLive &&& 7L) = 0L then
                thisAbs <- toAbsolute (int32 thisLive)
                thisTag <- int64 (JsString.tag (JsString.header thisAbs))
                while thisTag = 7L do
                    thisLive <- int64 (JsForwarding.forwarded (JsForwarding.header thisAbs))
                    thisAbs <- toAbsolute (int32 thisLive)
                    thisTag <- int64 (JsString.tag (JsString.header thisAbs))

            let mutable value = -1L
            let mutable missCounter = 0L
            if thisTag <> 2L then
                missCounter <- missThisCounterAddr
            else
                let viewHdr = JsObject.header thisAbs
                let viewCap = JsObject.publicSlotCapacity viewHdr
                let dataSlot = 2L
                if viewCap <= 3L then
                    missCounter <- missViewSlotsCounterAddr
                else
                    let bufferSlot = JsObject.slotPtr viewHdr 1L
                    let baseSlot = JsObject.slotPtr viewHdr 2L
                    let byteLengthSlot = JsObject.slotPtr viewHdr 3L
                    let rawBuffer0 = int64 (((bufferSlot .*-> fun s -> s.Value) |> deref))
                    let baseBits = int64 (((baseSlot .*-> fun s -> s.Value) |> deref))
                    let byteLengthBits = int64 (((byteLengthSlot .*-> fun s -> s.Value) |> deref))
                    let baseOff = if (baseBits &&& 7L) = 1L then baseBits >>> 3 else 0L
                    let viewByteLength = if (byteLengthBits &&& 7L) = 1L then byteLengthBits >>> 3 else -1L
                    if idx < 0L || (viewByteLength >= 0L && idx >= viewByteLength) then
                        if perfEnabled then
                            store64i lastBaseAddr baseOff |> ignore
                            store64i lastIndexAddr idx |> ignore
                            store64i lastByteIndexAddr (baseOff + idx) |> ignore
                            store64i lastDataLengthAddr viewByteLength |> ignore
                        missCounter <- missBoundsCounterAddr
                    let readIdx = if missCounter = missBoundsCounterAddr then -1L else idx
                    let rawBufferLow = rawBuffer0 &&& 0xFFFFFFFFL
                    let mutable bufferBits =
                        if (rawBufferLow &&& 0x80000000L) <> 0L then rawBufferLow ||| ~~~0xFFFFFFFFL else rawBufferLow
                    let mutable bufferAbs = 0L
                    let mutable bufferTag = -1L
                    if bufferBits <> 0L && (bufferBits &&& 7L) = 0L then
                        bufferAbs <- toAbsolute (int32 bufferBits)
                        bufferTag <- int64 (JsString.tag (JsString.header bufferAbs))
                        while bufferTag = 7L do
                            bufferBits <- int64 (JsForwarding.forwarded (JsForwarding.header bufferAbs))
                            bufferAbs <- toAbsolute (int32 bufferBits)
                            bufferTag <- int64 (JsString.tag (JsString.header bufferAbs))
                    if bufferTag = 2L then
                        let bufferHdr = JsObject.header bufferAbs
                        let byteIndex = baseOff + readIdx
                        if JsObject.publicSlotCapacity bufferHdr <= dataSlot then
                            missCounter <- missBufferSlotsCounterAddr
                        else
                            let dataSlotPtr = JsObject.slotPtr bufferHdr dataSlot
                            let rawData0 = int64 (((dataSlotPtr .*-> fun s -> s.Value) |> deref))
                            let dataLow = rawData0 &&& 0xFFFFFFFFL
                            let mutable dataBits =
                                if (dataLow &&& 0x80000000L) <> 0L then dataLow ||| ~~~0xFFFFFFFFL else dataLow
                            let mutable dataAbs = 0L
                            let mutable dataTag = -1L
                            if dataBits <> 0L && (dataBits &&& 7L) = 0L then
                                dataAbs <- toAbsolute (int32 dataBits)
                                dataTag <- int64 (JsString.tag (JsString.header dataAbs))
                                while dataTag = 7L do
                                    dataBits <- int64 (JsForwarding.forwarded (JsForwarding.header dataAbs))
                                    dataAbs <- toAbsolute (int32 dataBits)
                                    dataTag <- int64 (JsString.tag (JsString.header dataAbs))
                            let mutable dataLen = -1L
                            if dataTag = 4L then
                                let dataHdr = JsArray.header dataAbs
                                let smallLen = int64 (JsArray.length dataHdr)
                                if smallLen = largeArrayLengthSentinel then
                                    let largeHdr = ptr<JsLargeArrayHeader> dataAbs
                                    dataLen <- int64 (((largeHdr .*-> fun h -> h.Length) |> deref))
                                    if byteIndex >= 0L && byteIndex < dataLen then
                                        let elems = tailArr<JsLargeArrayHeader, JsArrayElem> largeHdr dataLen
                                        let raw = int64 (((elems .@. byteIndex) .*-> fun e -> e.Value) |> deref)
                                        if (raw &&& 7L) = 1L then value <- (raw >>> 3) &&& 0xFFL else value <- 0L
                                else
                                    dataLen <- smallLen
                                    if byteIndex >= 0L && byteIndex < dataLen then
                                        let elems = JsArray.elemsN dataHdr dataLen
                                        let raw = int64 (((elems .@. byteIndex) .*-> fun e -> e.Value) |> deref)
                                        if (raw &&& 7L) = 1L then value <- (raw >>> 3) &&& 0xFFL else value <- 0L
                            if value < 0L then
                                if dataTag <> 4L then
                                    missCounter <- missDataCounterAddr
                                else
                                    if perfEnabled then
                                        store64i lastBaseAddr baseOff |> ignore
                                        store64i lastIndexAddr idx |> ignore
                                        store64i lastByteIndexAddr byteIndex |> ignore
                                        store64i lastDataLengthAddr dataLen |> ignore
                                    missCounter <- missBoundsCounterAddr
                    else
                        missCounter <- missBufferCounterAddr

                if value < 0L && missCounter = missBufferCounterAddr && viewCap > 5L then
                    let elemBytesSlot = JsObject.slotPtr viewHdr 5L
                    let elemBytesBits = int64 (((elemBytesSlot .*-> fun s -> s.Value) |> deref))
                    let elemBytes = if (elemBytesBits &&& 7L) = 1L then elemBytesBits >>> 3 else 0L
                    if elemBytes = 1L || elemBytes = 2L || elemBytes = 4L || elemBytes = 8L then
                        let bufferSlot = JsObject.slotPtr viewHdr 4L
                        let baseSlot = JsObject.slotPtr viewHdr 3L
                        let rawBuffer0 = int64 (((bufferSlot .*-> fun s -> s.Value) |> deref))
                        let baseBits = int64 (((baseSlot .*-> fun s -> s.Value) |> deref))
                        let baseOff = if (baseBits &&& 7L) = 1L then baseBits >>> 3 else 0L
                        let rawBufferLow = rawBuffer0 &&& 0xFFFFFFFFL
                        let mutable bufferBits =
                            if (rawBufferLow &&& 0x80000000L) <> 0L then rawBufferLow ||| ~~~0xFFFFFFFFL else rawBufferLow
                        let mutable bufferAbs = 0L
                        let mutable bufferTag = -1L
                        if bufferBits <> 0L && (bufferBits &&& 7L) = 0L then
                            bufferAbs <- toAbsolute (int32 bufferBits)
                            bufferTag <- int64 (JsString.tag (JsString.header bufferAbs))
                            while bufferTag = 7L do
                                bufferBits <- int64 (JsForwarding.forwarded (JsForwarding.header bufferAbs))
                                bufferAbs <- toAbsolute (int32 bufferBits)
                                bufferTag <- int64 (JsString.tag (JsString.header bufferAbs))
                        if bufferTag = 2L then
                            let bufferHdr = JsObject.header bufferAbs
                            let byteIndex = baseOff + idx
                            if JsObject.publicSlotCapacity bufferHdr <= dataSlot then
                                missCounter <- missBufferSlotsCounterAddr
                            else
                                let dataSlotPtr = JsObject.slotPtr bufferHdr dataSlot
                                let rawData0 = int64 (((dataSlotPtr .*-> fun s -> s.Value) |> deref))
                                let dataLow = rawData0 &&& 0xFFFFFFFFL
                                let mutable dataBits =
                                    if (dataLow &&& 0x80000000L) <> 0L then dataLow ||| ~~~0xFFFFFFFFL else dataLow
                                let mutable dataAbs = 0L
                                let mutable dataTag = -1L
                                if dataBits <> 0L && (dataBits &&& 7L) = 0L then
                                    dataAbs <- toAbsolute (int32 dataBits)
                                    dataTag <- int64 (JsString.tag (JsString.header dataAbs))
                                    while dataTag = 7L do
                                        dataBits <- int64 (JsForwarding.forwarded (JsForwarding.header dataAbs))
                                        dataAbs <- toAbsolute (int32 dataBits)
                                        dataTag <- int64 (JsString.tag (JsString.header dataAbs))
                                let mutable dataLen = -1L
                                if dataTag = 4L then
                                    let dataHdr = JsArray.header dataAbs
                                    let smallLen = int64 (JsArray.length dataHdr)
                                    if smallLen = largeArrayLengthSentinel then
                                        let largeHdr = ptr<JsLargeArrayHeader> dataAbs
                                        dataLen <- int64 (((largeHdr .*-> fun h -> h.Length) |> deref))
                                        if byteIndex >= 0L && byteIndex < dataLen then
                                            let elems = tailArr<JsLargeArrayHeader, JsArrayElem> largeHdr dataLen
                                            let raw = int64 (((elems .@. byteIndex) .*-> fun e -> e.Value) |> deref)
                                            if (raw &&& 7L) = 1L then value <- (raw >>> 3) &&& 0xFFL else value <- 0L
                                    else
                                        dataLen <- smallLen
                                        if byteIndex >= 0L && byteIndex < dataLen then
                                            let elems = JsArray.elemsN dataHdr dataLen
                                            let raw = int64 (((elems .@. byteIndex) .*-> fun e -> e.Value) |> deref)
                                            if (raw &&& 7L) = 1L then value <- (raw >>> 3) &&& 0xFFL else value <- 0L
                                if value >= 0L then
                                    missCounter <- 0L
                                elif dataTag <> 4L then
                                    missCounter <- missDataCounterAddr
                                else
                                    if perfEnabled then
                                        store64i lastBaseAddr baseOff |> ignore
                                        store64i lastIndexAddr idx |> ignore
                                        store64i lastByteIndexAddr byteIndex |> ignore
                                        store64i lastDataLengthAddr dataLen |> ignore
                                    missCounter <- missBoundsCounterAddr
                        else
                            missCounter <- missBufferCounterAddr

            if perfEnabled then
                if value >= 0L then
                    store64i fastCounterAddr (load64i fastCounterAddr + 1L) |> ignore
                elif missCounter <> 0L then
                    store64i missCounter (load64i missCounter + 1L) |> ignore

            if value < 0L then
                if missCounter = missBoundsCounterAddr then
                    js_throw_range_error () |> ignore
                if perfEnabled then
                    store64i slowCounterAddr (load64i slowCounterAddr + 1L) |> ignore
                let slowThis = if thisTag >= 0L then thisLive else thisArg
                let bufferBitsSlow = obj_get_by_name slowThis (int64 (Str.literal "buffer"))
                let baseBitsSlow = obj_get_by_name slowThis (int64 (Str.literal "byteOffset"))
                let baseOffSlow = if (baseBitsSlow &&& 7L) = 1L then baseBitsSlow >>> 3 else 0L
                let dataBitsSlow = obj_get_by_name bufferBitsSlow (int64 (Str.literal "__arrayBufferData"))
                let byteIndex = baseOffSlow + idx
                let dataLow = dataBitsSlow &&& 0xFFFFFFFFL
                let mutable dataBits =
                    if (dataLow &&& 0x80000000L) <> 0L then dataLow ||| ~~~0xFFFFFFFFL else dataLow
                let mutable dataAbs = 0L
                let mutable dataTag = -1L
                if dataBits <> 0L && (dataBits &&& 7L) = 0L then
                    dataAbs <- toAbsolute (int32 dataBits)
                    dataTag <- int64 (JsString.tag (JsString.header dataAbs))
                    while dataTag = 7L do
                        dataBits <- int64 (JsForwarding.forwarded (JsForwarding.header dataAbs))
                        dataAbs <- toAbsolute (int32 dataBits)
                        dataTag <- int64 (JsString.tag (JsString.header dataAbs))
                if dataTag = 4L then
                    let dataHdr = JsArray.header dataAbs
                    let smallLen = int64 (JsArray.length dataHdr)
                    if smallLen = largeArrayLengthSentinel then
                        let largeHdr = ptr<JsLargeArrayHeader> dataAbs
                        let dataLen = int64 (((largeHdr .*-> fun h -> h.Length) |> deref))
                        if byteIndex >= 0L && byteIndex < dataLen then
                            let elems = tailArr<JsLargeArrayHeader, JsArrayElem> largeHdr dataLen
                            let raw = int64 (((elems .@. byteIndex) .*-> fun e -> e.Value) |> deref)
                            if (raw &&& 7L) = 1L then value <- (raw >>> 3) &&& 0xFFL else value <- 0L
                    else
                        let dataLen = smallLen
                        if byteIndex >= 0L && byteIndex < dataLen then
                            let elems = JsArray.elemsN dataHdr dataLen
                            let raw = int64 (((elems .@. byteIndex) .*-> fun e -> e.Value) |> deref)
                            if (raw &&& 7L) = 1L then value <- (raw >>> 3) &&& 0xFFL else value <- 0L
                if value < 0L then
                    value <- 0L
            int64 (mkSmi (int32 value))
    @>
    defineBuiltin "js_dataview_get_uint8" quot.Raw

let createJsDataViewGetInt8Builtin () : Builtin =
    let quot = <@
        fun (thisArg: int64) (offsetValue: int64) ->
            let valueToIndex (bits: int64) =
                let tag = bits &&& 7L
                if tag = 1L then int64 (decodeSmi (int32 bits))
                elif tag = 0L && bits <> 0L then
                    let numHdr = heapPtr<JsNumberHeader> bits
                    if int64 ((numHdr .*-> fun h -> h.Tag) |> deref) = 0L then FloatI.toInt (JsNumber.bits numHdr) else 0L
                else 0L
            let bufferBits = obj_get_by_name thisArg (int64 (Str.literal "buffer"))
            let baseBits = obj_get_by_name thisArg (int64 (Str.literal "byteOffset"))
            let baseOff = if (baseBits &&& 7L) = 1L then int64 (decodeSmi (int32 baseBits)) else 0L
            let dataBits = obj_get_by_name bufferBits (int64 (Str.literal "__arrayBufferData"))
            let dataArr = Arr.open_ (int32 dataBits)
            let raw = int64 (Arr.get dataArr (baseOff + valueToIndex offsetValue))
            let b = if (raw &&& 7L) = 1L then (int64 (decodeSmi (int32 raw))) &&& 0xFFL else 0L
            let signed = if b >= 0x80L then b - 0x100L else b
            int64 (mkSmi (int32 signed))
    @>
    defineBuiltin "js_dataview_get_int8" quot.Raw

let createJsDataViewSetUint8Builtin () : Builtin =
    let quot = <@
        fun (thisArg: int64) (offsetValue: int64) (value: int64) ->
            let valueToIndex (bits: int64) =
                let tag = bits &&& 7L
                if tag = 1L then bits >>> 3
                elif tag = 0L && bits <> 0L then
                    let abs = toAbsolute (int32 bits)
                    if int64 (load8i abs) = 0L then FloatI.toInt (Num.bits abs) else 0L
                else 0L
            let bufferBits = obj_get_by_name thisArg (int64 (Str.literal "buffer"))
            let baseBits = obj_get_by_name thisArg (int64 (Str.literal "byteOffset"))
            let baseOff = if (baseBits &&& 7L) = 1L then baseBits >>> 3 else 0L
            let dataBits = obj_get_by_name bufferBits (int64 (Str.literal "__arrayBufferData"))
            obj_set_by_val dataBits (int64 (mkSmi (int32 (baseOff + valueToIndex offsetValue)))) (int64 (mkSmi (int32 (valueToIndex value &&& 0xFFL)))) |> ignore
            int64 jsUndefined
    @>
    defineBuiltin "js_dataview_set_uint8" quot.Raw

let createJsDataViewSetInt8Builtin () : Builtin =
    let quot = <@
        fun (thisArg: int64) (offsetValue: int64) (value: int64) ->
            let valueToInt (bits: int64) =
                if (bits &&& 7L) = 1L then int64 (decodeSmi (int32 bits))
                elif (bits &&& 7L) = 0L && bits <> 0L then
                    let numHdr = heapPtr<JsNumberHeader> bits
                    if int64 ((numHdr .*-> fun h -> h.Tag) |> deref) = 0L then FloatI.toInt (JsNumber.bits numHdr) else 0L
                elif bits = int64 jsTrue then 1L
                else 0L
            let bufferBits = obj_get_by_name thisArg (int64 (Str.literal "buffer"))
            let baseBits = obj_get_by_name thisArg (int64 (Str.literal "byteOffset"))
            let baseOff = if (baseBits &&& 7L) = 1L then int64 (decodeSmi (int32 baseBits)) else 0L
            let dataBits = obj_get_by_name bufferBits (int64 (Str.literal "__arrayBufferData"))
            let dataArr = Arr.open_ (int32 dataBits)
            Arr.set dataArr (baseOff + valueToInt offsetValue) (int32 (mkSmi (int32 (valueToInt value &&& 0xFFL))))
            int64 jsUndefined
    @>
    defineBuiltin "js_dataview_set_int8" quot.Raw

let createJsDataViewGetUint16Builtin () : Builtin =
    let quot = <@
        fun (thisArg: int64) (offsetValue: int64) (littleEndian: int64) ->
            let valueToIndex (bits: int64) =
                if (bits &&& 7L) = 1L then bits >>> 3
                elif (bits &&& 7L) = 0L && bits <> 0L then
                    let abs = toAbsolute (int32 bits)
                    if int64 (load8i abs) = 0L then FloatI.toInt (Num.bits abs) else 0L
                else 0L
            let readByte (idx: int64) =
                let bufferBits = obj_get_by_name thisArg (int64 (Str.literal "buffer"))
                let baseBits = obj_get_by_name thisArg (int64 (Str.literal "byteOffset"))
                let baseOff = if (baseBits &&& 7L) = 1L then baseBits >>> 3 else 0L
                let dataBits = obj_get_by_name bufferBits (int64 (Str.literal "__arrayBufferData"))
                let raw = obj_get_by_val dataBits (int64 (mkSmi (int32 (baseOff + idx))))
                if (raw &&& 7L) = 1L then (raw >>> 3) &&& 0xFFL else 0L
            let idx = valueToIndex offsetValue
            let b0 = readByte idx
            let b1 = readByte (idx + 1L)
            let v = if littleEndian = int64 jsTrue then b0 ||| (b1 <<< 8) else (b0 <<< 8) ||| b1
            int64 (mkSmi (int32 v))
    @>
    defineBuiltin "js_dataview_get_uint16" quot.Raw

let createJsDataViewGetInt16Builtin () : Builtin =
    let quot = <@
        fun (thisArg: int64) (offsetValue: int64) (littleEndian: int64) ->
            let valueToIndex (bits: int64) =
                if (bits &&& 7L) = 1L then int64 (decodeSmi (int32 bits))
                elif (bits &&& 7L) = 0L && bits <> 0L then
                    let numHdr = heapPtr<JsNumberHeader> bits
                    if int64 ((numHdr .*-> fun h -> h.Tag) |> deref) = 0L then FloatI.toInt (JsNumber.bits numHdr) else 0L
                else 0L
            let bufferBits = obj_get_by_name thisArg (int64 (Str.literal "buffer"))
            let baseBits = obj_get_by_name thisArg (int64 (Str.literal "byteOffset"))
            let baseOff = if (baseBits &&& 7L) = 1L then int64 (decodeSmi (int32 baseBits)) else 0L
            let dataBits = obj_get_by_name bufferBits (int64 (Str.literal "__arrayBufferData"))
            let dataArr = Arr.open_ (int32 dataBits)
            let readByte (idx: int64) =
                let raw = int64 (Arr.get dataArr (baseOff + idx))
                if (raw &&& 7L) = 1L then (int64 (decodeSmi (int32 raw))) &&& 0xFFL else 0L
            let idx = valueToIndex offsetValue
            let b0 = readByte idx
            let b1 = readByte (idx + 1L)
            let v = if littleEndian = int64 jsTrue then b0 ||| (b1 <<< 8) else (b0 <<< 8) ||| b1
            let signed = if v >= 0x8000L then v - 0x10000L else v
            int64 (mkSmi (int32 signed))
    @>
    defineBuiltin "js_dataview_get_int16" quot.Raw

let createJsDataViewGetUint32Builtin () : Builtin =
    let quot = <@
        fun (thisArg: int64) (offsetValue: int64) (littleEndian: int64) ->
            let valueToIndex (bits: int64) =
                if (bits &&& 7L) = 1L then bits >>> 3
                elif (bits &&& 7L) = 0L && bits <> 0L then
                    let abs = toAbsolute (int32 bits)
                    if int64 (load8i abs) = 0L then FloatI.toInt (Num.bits abs) else 0L
                else 0L
            let readByte (idx: int64) =
                let bufferBits = obj_get_by_name thisArg (int64 (Str.literal "buffer"))
                let baseBits = obj_get_by_name thisArg (int64 (Str.literal "byteOffset"))
                let baseOff = if (baseBits &&& 7L) = 1L then baseBits >>> 3 else 0L
                let dataBits = obj_get_by_name bufferBits (int64 (Str.literal "__arrayBufferData"))
                let raw = obj_get_by_val dataBits (int64 (mkSmi (int32 (baseOff + idx))))
                if (raw &&& 7L) = 1L then (raw >>> 3) &&& 0xFFL else 0L
            let idx = valueToIndex offsetValue
            let b0 = readByte idx
            let b1 = readByte (idx + 1L)
            let b2 = readByte (idx + 2L)
            let b3 = readByte (idx + 3L)
            let v =
                if littleEndian = int64 jsTrue then
                    b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)
                else
                    (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3
            if v <= 268435455L then int64 (mkSmi (int32 v)) else int64 (Num.create (FloatI.fromInt v))
    @>
    defineBuiltin "js_dataview_get_uint32" quot.Raw

let createJsDataViewGetInt32Builtin () : Builtin =
    let quot = <@
        fun (thisArg: int64) (offsetValue: int64) (littleEndian: int64) ->
            let valueToIndex (bits: int64) =
                if (bits &&& 7L) = 1L then int64 (decodeSmi (int32 bits))
                elif (bits &&& 7L) = 0L && bits <> 0L then
                    let numHdr = heapPtr<JsNumberHeader> bits
                    if int64 ((numHdr .*-> fun h -> h.Tag) |> deref) = 0L then FloatI.toInt (JsNumber.bits numHdr) else 0L
                else 0L
            let bufferBits = obj_get_by_name thisArg (int64 (Str.literal "buffer"))
            let baseBits = obj_get_by_name thisArg (int64 (Str.literal "byteOffset"))
            let baseOff = if (baseBits &&& 7L) = 1L then int64 (decodeSmi (int32 baseBits)) else 0L
            let dataBits = obj_get_by_name bufferBits (int64 (Str.literal "__arrayBufferData"))
            let dataArr = Arr.open_ (int32 dataBits)
            let readByte (idx: int64) =
                let raw = int64 (Arr.get dataArr (baseOff + idx))
                if (raw &&& 7L) = 1L then (int64 (decodeSmi (int32 raw))) &&& 0xFFL else 0L
            let idx = valueToIndex offsetValue
            let b0 = readByte idx
            let b1 = readByte (idx + 1L)
            let b2 = readByte (idx + 2L)
            let b3 = readByte (idx + 3L)
            let v =
                if littleEndian = int64 jsTrue then
                    b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)
                else
                    (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3
            let signed = if v >= 0x80000000L then v - 0x100000000L else v
            if signed >= -268435456L && signed <= 268435455L then
                int64 (mkSmi (int32 signed))
            else
                int64 (Num.create (FloatI.fromInt signed))
    @>
    defineBuiltin "js_dataview_get_int32" quot.Raw

let createJsDataViewGetFloat64Builtin () : Builtin =
    let quot = <@
        fun (thisArg: int64) (offsetValue: int64) (littleEndian: int64) ->
            let valueToIndex (bits: int64) =
                if (bits &&& 7L) = 1L then int64 (decodeSmi (int32 bits))
                elif (bits &&& 7L) = 0L && bits <> 0L then
                    let numHdr = heapPtr<JsNumberHeader> bits
                    if int64 ((numHdr .*-> fun h -> h.Tag) |> deref) = 0L then FloatI.toInt (JsNumber.bits numHdr) else 0L
                else 0L
            let bufferBits = obj_get_by_name thisArg (int64 (Str.literal "buffer"))
            let baseBits = obj_get_by_name thisArg (int64 (Str.literal "byteOffset"))
            let baseOff = if (baseBits &&& 7L) = 1L then int64 (decodeSmi (int32 baseBits)) else 0L
            let dataBits = obj_get_by_name bufferBits (int64 (Str.literal "__arrayBufferData"))
            let dataArr = Arr.open_ (int32 dataBits)
            let readByte (idx: int64) =
                let raw = int64 (Arr.get dataArr (baseOff + idx))
                if (raw &&& 7L) = 1L then (int64 (decodeSmi (int32 raw))) &&& 0xFFL else 0L
            let idx = valueToIndex offsetValue
            let mutable bits = 0L
            let mutable i = 0L
            while i < 8L do
                let shift = if littleEndian = int64 jsTrue then i * 8L else (7L - i) * 8L
                bits <- bits ||| (readByte (idx + i) <<< int shift)
                i <- i + 1L
            int64 (Num.create bits)
    @>
    defineBuiltin "js_dataview_get_float64" quot.Raw

let createJsDataViewGetFloat32Builtin () : Builtin =
    let quot = <@
        fun (thisArg: int64) (offsetValue: int64) (littleEndian: int64) ->
            let valueToIndex (bits: int64) =
                if (bits &&& 7L) = 1L then int64 (decodeSmi (int32 bits))
                elif (bits &&& 7L) = 0L && bits <> 0L then
                    let numHdr = heapPtr<JsNumberHeader> bits
                    if int64 ((numHdr .*-> fun h -> h.Tag) |> deref) = 0L then FloatI.toInt (JsNumber.bits numHdr) else 0L
                else 0L
            let floatBitsToDoubleBits (bits32: int64) =
                let sign = (bits32 >>> 31) &&& 1L
                let exp = (bits32 >>> 23) &&& 0xFFL
                let frac = bits32 &&& 0x7FFFFFL
                if exp = 0L && frac = 0L then
                    sign <<< 63
                elif exp = 0xFFL then
                    (sign <<< 63) ||| (0x7FFL <<< 52) ||| (if frac = 0L then 0L else frac <<< 29)
                elif exp = 0L then
                    let mutable mant = frac
                    let mutable exponent = -126L
                    while (mant &&& 0x800000L) = 0L do
                        mant <- mant <<< 1
                        exponent <- exponent - 1L
                    mant <- mant &&& 0x7FFFFFL
                    (sign <<< 63) ||| ((exponent + 1023L) <<< 52) ||| (mant <<< 29)
                else
                    (sign <<< 63) ||| ((exp - 127L + 1023L) <<< 52) ||| (frac <<< 29)
            let bufferBits = obj_get_by_name thisArg (int64 (Str.literal "buffer"))
            let baseBits = obj_get_by_name thisArg (int64 (Str.literal "byteOffset"))
            let baseOff = if (baseBits &&& 7L) = 1L then int64 (decodeSmi (int32 baseBits)) else 0L
            let dataBits = obj_get_by_name bufferBits (int64 (Str.literal "__arrayBufferData"))
            let dataArr = Arr.open_ (int32 dataBits)
            let readByte (idx: int64) =
                let raw = int64 (Arr.get dataArr (baseOff + idx))
                if (raw &&& 7L) = 1L then (int64 (decodeSmi (int32 raw))) &&& 0xFFL else 0L
            let idx = valueToIndex offsetValue
            let b0 = readByte idx
            let b1 = readByte (idx + 1L)
            let b2 = readByte (idx + 2L)
            let b3 = readByte (idx + 3L)
            let bits32 =
                if littleEndian = int64 jsTrue then
                    b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)
                else
                    (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3
            int64 (Num.create (floatBitsToDoubleBits bits32))
    @>
    defineBuiltin "js_dataview_get_float32" quot.Raw

let createJsDataViewSetUint32Builtin () : Builtin =
    let quot = <@
        fun (thisArg: int64) (offsetValue: int64) (value: int64) (littleEndian: int64) ->
            let valueToInt (bits: int64) =
                if (bits &&& 7L) = 1L then bits >>> 3
                elif (bits &&& 7L) = 0L && bits <> 0L then
                    let abs = toAbsolute (int32 bits)
                    if int64 (load8i abs) = 0L then FloatI.toInt (Num.bits abs) else 0L
                else 0L
            let writeByte (idx: int64) (b: int64) =
                let bufferBits = obj_get_by_name thisArg (int64 (Str.literal "buffer"))
                let baseBits = obj_get_by_name thisArg (int64 (Str.literal "byteOffset"))
                let baseOff = if (baseBits &&& 7L) = 1L then baseBits >>> 3 else 0L
                let dataBits = obj_get_by_name bufferBits (int64 (Str.literal "__arrayBufferData"))
                obj_set_by_val dataBits (int64 (mkSmi (int32 (baseOff + idx)))) (int64 (mkSmi (int32 (b &&& 0xFFL)))) |> ignore
            let idx = valueToInt offsetValue
            let v = valueToInt value &&& 0xFFFFFFFFL
            if littleEndian = int64 jsTrue then
                writeByte idx v
                writeByte (idx + 1L) (v >>> 8)
                writeByte (idx + 2L) (v >>> 16)
                writeByte (idx + 3L) (v >>> 24)
            else
                writeByte idx (v >>> 24)
                writeByte (idx + 1L) (v >>> 16)
                writeByte (idx + 2L) (v >>> 8)
                writeByte (idx + 3L) v
            int64 jsUndefined
    @>
    defineBuiltin "js_dataview_set_uint32" quot.Raw

let createJsDataViewSetUint16Builtin () : Builtin =
    let quot = <@
        fun (thisArg: int64) (offsetValue: int64) (value: int64) (littleEndian: int64) ->
            let valueToInt (bits: int64) =
                if (bits &&& 7L) = 1L then int64 (decodeSmi (int32 bits))
                elif (bits &&& 7L) = 0L && bits <> 0L then
                    let numHdr = heapPtr<JsNumberHeader> bits
                    if int64 ((numHdr .*-> fun h -> h.Tag) |> deref) = 0L then FloatI.toInt (JsNumber.bits numHdr) else 0L
                elif bits = int64 jsTrue then 1L
                else 0L
            let bufferBits = obj_get_by_name thisArg (int64 (Str.literal "buffer"))
            let baseBits = obj_get_by_name thisArg (int64 (Str.literal "byteOffset"))
            let baseOff = if (baseBits &&& 7L) = 1L then int64 (decodeSmi (int32 baseBits)) else 0L
            let dataBits = obj_get_by_name bufferBits (int64 (Str.literal "__arrayBufferData"))
            let dataArr = Arr.open_ (int32 dataBits)
            let writeByte (idx: int64) (b: int64) =
                Arr.set dataArr (baseOff + idx) (int32 (mkSmi (int32 (b &&& 0xFFL))))
            let idx = valueToInt offsetValue
            let v = valueToInt value &&& 0xFFFFL
            if littleEndian = int64 jsTrue then
                writeByte idx v
                writeByte (idx + 1L) (v >>> 8)
            else
                writeByte idx (v >>> 8)
                writeByte (idx + 1L) v
            int64 jsUndefined
    @>
    defineBuiltin "js_dataview_set_uint16" quot.Raw

let createJsDataViewSetInt16Builtin () : Builtin =
    let quot = <@
        fun (thisArg: int64) (offsetValue: int64) (value: int64) (littleEndian: int64) ->
            let valueToInt (bits: int64) =
                if (bits &&& 7L) = 1L then int64 (decodeSmi (int32 bits))
                elif (bits &&& 7L) = 0L && bits <> 0L then
                    let numHdr = heapPtr<JsNumberHeader> bits
                    if int64 ((numHdr .*-> fun h -> h.Tag) |> deref) = 0L then FloatI.toInt (JsNumber.bits numHdr) else 0L
                elif bits = int64 jsTrue then 1L
                else 0L
            let bufferBits = obj_get_by_name thisArg (int64 (Str.literal "buffer"))
            let baseBits = obj_get_by_name thisArg (int64 (Str.literal "byteOffset"))
            let baseOff = if (baseBits &&& 7L) = 1L then int64 (decodeSmi (int32 baseBits)) else 0L
            let dataBits = obj_get_by_name bufferBits (int64 (Str.literal "__arrayBufferData"))
            let dataArr = Arr.open_ (int32 dataBits)
            let writeByte (idx: int64) (b: int64) =
                Arr.set dataArr (baseOff + idx) (int32 (mkSmi (int32 (b &&& 0xFFL))))
            let idx = valueToInt offsetValue
            let v = valueToInt value &&& 0xFFFFL
            if littleEndian = int64 jsTrue then
                writeByte idx v
                writeByte (idx + 1L) (v >>> 8)
            else
                writeByte idx (v >>> 8)
                writeByte (idx + 1L) v
            int64 jsUndefined
    @>
    defineBuiltin "js_dataview_set_int16" quot.Raw

let createJsDataViewSetInt32Builtin () : Builtin =
    let quot = <@
        fun (thisArg: int64) (offsetValue: int64) (value: int64) (littleEndian: int64) ->
            let valueToInt (bits: int64) =
                if (bits &&& 7L) = 1L then int64 (decodeSmi (int32 bits))
                elif (bits &&& 7L) = 0L && bits <> 0L then
                    let numHdr = heapPtr<JsNumberHeader> bits
                    if int64 ((numHdr .*-> fun h -> h.Tag) |> deref) = 0L then FloatI.toInt (JsNumber.bits numHdr) else 0L
                elif bits = int64 jsTrue then 1L
                else 0L
            let bufferBits = obj_get_by_name thisArg (int64 (Str.literal "buffer"))
            let baseBits = obj_get_by_name thisArg (int64 (Str.literal "byteOffset"))
            let baseOff = if (baseBits &&& 7L) = 1L then int64 (decodeSmi (int32 baseBits)) else 0L
            let dataBits = obj_get_by_name bufferBits (int64 (Str.literal "__arrayBufferData"))
            let dataArr = Arr.open_ (int32 dataBits)
            let writeByte (idx: int64) (b: int64) =
                Arr.set dataArr (baseOff + idx) (int32 (mkSmi (int32 (b &&& 0xFFL))))
            let idx = valueToInt offsetValue
            let v = valueToInt value &&& 0xFFFFFFFFL
            if littleEndian = int64 jsTrue then
                writeByte idx v
                writeByte (idx + 1L) (v >>> 8)
                writeByte (idx + 2L) (v >>> 16)
                writeByte (idx + 3L) (v >>> 24)
            else
                writeByte idx (v >>> 24)
                writeByte (idx + 1L) (v >>> 16)
                writeByte (idx + 2L) (v >>> 8)
                writeByte (idx + 3L) v
            int64 jsUndefined
    @>
    defineBuiltin "js_dataview_set_int32" quot.Raw

let createJsDataViewSetFloat64Builtin () : Builtin =
    let quot = <@
        fun (thisArg: int64) (offsetValue: int64) (value: int64) (littleEndian: int64) ->
            let valueToInt (bits: int64) =
                if (bits &&& 7L) = 1L then bits >>> 3
                elif (bits &&& 7L) = 0L && bits <> 0L then
                    let abs = toAbsolute (int32 bits)
                    if int64 (load8i abs) = 0L then FloatI.toInt (Num.bits abs) else 0L
                else 0L
            let valueToDoubleBits (bits: int64) =
                if (bits &&& 7L) = 1L then FloatI.fromInt (bits >>> 3)
                elif (bits &&& 7L) = 0L && bits <> 0L then
                    let abs = toAbsolute (int32 bits)
                    if int64 (load8i abs) = 0L then Num.bits abs else FloatI.fromInt 0L
                elif bits = int64 jsTrue then FloatI.fromInt 1L
                else FloatI.fromInt 0L
            let writeByte (idx: int64) (b: int64) =
                let bufferBits = obj_get_by_name thisArg (int64 (Str.literal "buffer"))
                let baseBits = obj_get_by_name thisArg (int64 (Str.literal "byteOffset"))
                let baseOff = if (baseBits &&& 7L) = 1L then baseBits >>> 3 else 0L
                let dataBits = obj_get_by_name bufferBits (int64 (Str.literal "__arrayBufferData"))
                obj_set_by_val dataBits (int64 (mkSmi (int32 (baseOff + idx)))) (int64 (mkSmi (int32 (b &&& 0xFFL)))) |> ignore
            let idx = valueToInt offsetValue
            let bits = valueToDoubleBits value
            let mutable i = 0L
            while i < 8L do
                let shift = if littleEndian = int64 jsTrue then i * 8L else (7L - i) * 8L
                writeByte (idx + i) (bits >>> int shift)
                i <- i + 1L
            int64 jsUndefined
    @>
    defineBuiltin "js_dataview_set_float64" quot.Raw

let createJsDataViewSetFloat32Builtin () : Builtin =
    let quot = <@
        fun (thisArg: int64) (offsetValue: int64) (value: int64) (littleEndian: int64) ->
            let valueToInt (bits: int64) =
                if (bits &&& 7L) = 1L then bits >>> 3
                elif (bits &&& 7L) = 0L && bits <> 0L then
                    let abs = toAbsolute (int32 bits)
                    if int64 (load8i abs) = 0L then FloatI.toInt (Num.bits abs) else 0L
                else 0L
            let valueToDoubleBits (bits: int64) =
                if (bits &&& 7L) = 1L then FloatI.fromInt (bits >>> 3)
                elif (bits &&& 7L) = 0L && bits <> 0L then
                    let abs = toAbsolute (int32 bits)
                    if int64 (load8i abs) = 0L then Num.bits abs else FloatI.fromInt 0L
                elif bits = int64 jsTrue then FloatI.fromInt 1L
                else FloatI.fromInt 0L
            let doubleToFloatBits (bits: int64) =
                let sign = (bits >>> 63) &&& 1L
                let exp = (bits >>> 52) &&& 0x7FFL
                let mant = bits &&& 0x000FFFFFFFFFFFFFL
                if exp = 0L && mant = 0L then
                    sign <<< 31
                elif exp = 0x7FFL then
                    (sign <<< 31) ||| 0x7F800000L ||| (if mant = 0L then 0L else 0x400000L)
                else
                    let mutable fExp = exp - 1023L + 127L
                    if fExp <= 0L then
                        sign <<< 31
                    elif fExp >= 255L then
                        (sign <<< 31) ||| 0x7F800000L
                    else
                        let mutable frac = mant >>> 29
                        let rem = mant &&& 0x1FFFFFFFL
                        let half = 0x10000000L
                        if rem > half || (rem = half && (frac &&& 1L) = 1L) then
                            frac <- frac + 1L
                            if frac = 0x800000L then
                                frac <- 0L
                                fExp <- fExp + 1L
                        if fExp >= 255L then
                            (sign <<< 31) ||| 0x7F800000L
                        else
                            (sign <<< 31) ||| (fExp <<< 23) ||| (frac &&& 0x7FFFFFL)
            let writeByte (idx: int64) (b: int64) =
                let bufferBits = obj_get_by_name thisArg (int64 (Str.literal "buffer"))
                let baseBits = obj_get_by_name thisArg (int64 (Str.literal "byteOffset"))
                let baseOff = if (baseBits &&& 7L) = 1L then baseBits >>> 3 else 0L
                let dataBits = obj_get_by_name bufferBits (int64 (Str.literal "__arrayBufferData"))
                obj_set_by_val dataBits (int64 (mkSmi (int32 (baseOff + idx)))) (int64 (mkSmi (int32 (b &&& 0xFFL)))) |> ignore
            let idx = valueToInt offsetValue
            let bits = doubleToFloatBits (valueToDoubleBits value)
            if littleEndian = int64 jsTrue then
                writeByte idx bits
                writeByte (idx + 1L) (bits >>> 8)
                writeByte (idx + 2L) (bits >>> 16)
                writeByte (idx + 3L) (bits >>> 24)
            else
                writeByte idx (bits >>> 24)
                writeByte (idx + 1L) (bits >>> 16)
                writeByte (idx + 2L) (bits >>> 8)
                writeByte (idx + 3L) bits
            int64 jsUndefined
    @>
    defineBuiltin "js_dataview_set_float32" quot.Raw

let createJsTypedArraySubarrayBuiltin (ctxAddr: int64) : Builtin =
    let typedArraySetFnOffset = int64 (Marshal.OffsetOf<RuntimeContext>("TypedArraySetFn"))
    let typedArraySubarrayFnOffset = int64 (Marshal.OffsetOf<RuntimeContext>("TypedArraySubarrayFn"))
    let typedArraySliceFnOffset = int64 (Marshal.OffsetOf<RuntimeContext>("TypedArraySliceFn"))
    let globalThisOffset = int64 (Marshal.OffsetOf<RuntimeContext>("GlobalThis"))
    let propertyLookupFoundOffset = int64 (Marshal.OffsetOf<RuntimeContext>("PropertyLookupFound"))
    let quot = <@
        fun (thisArg: int64) (startValue: int64) (endValue: int64) ->
            let valueToInteger (bits: int64) =
                let tag = bits &&& 7L
                if tag = 1L then
                    int64 (decodeSmi (int32 bits))
                elif tag = 0L && bits <> 0L then
                    let abs = toAbsolute (int32 bits)
                    if int64 (load8i abs) = 0L then FloatI.toInt (Num.bits abs) else 0L
                else
                    0L
            let clampIndex (raw: int64) (length: int64) =
                let mutable idx = raw
                if idx < 0L then idx <- length + idx
                if idx < 0L then 0L
                elif idx > length then length
                else idx
            let getGlobalPrototype (ctorName: int64) =
                let mutable globalThis = int64 (load32i(ctxAddr + globalThisOffset))
                if globalThis = 0L then
                    int64 jsUndefined
                else
                    let mutable globalAbs = globalThis + QMarkers.heapBase()
                    let mutable globalTag = int64 (load32i globalAbs) &&& 0xFFL
                    while globalTag = 7L do
                        globalThis <- int64 (load32i(globalAbs + 4L))
                        globalAbs <- globalThis + QMarkers.heapBase()
                        globalTag <- int64 (load32i globalAbs) &&& 0xFFL
                    store32i(ctxAddr + globalThisOffset) (int32 globalThis) |> ignore
                    let ctor = obj_get_by_name globalThis ctorName
                    if ctor <> 0L && (ctor &&& 7L) = 0L then
                        obj_get_by_name ctor (int64 (Str.literal "prototype"))
                    else
                        int64 jsUndefined
            let lengthBits = obj_get_by_name thisArg (int64 (Str.literal "length"))
            let sourceLength = if (lengthBits &&& 7L) = 1L then lengthBits >>> 3 else 0L
            let elemBytesBits = obj_get_by_name thisArg (int64 (Str.literal "__typedArrayBytesPerElement"))
            let elemBytesFound = load64i(ctxAddr + propertyLookupFoundOffset)
            if elemBytesFound = 0L || (elemBytesBits &&& 7L) <> 1L then
                int64 jsUndefined
            else
                let bufferBits = obj_get_by_name thisArg (int64 (Str.literal "buffer"))
                let bufferFound = load64i(ctxAddr + propertyLookupFoundOffset)
                let byteOffsetBits = obj_get_by_name thisArg (int64 (Str.literal "byteOffset"))
                let ctorNameBits = obj_get_by_name thisArg (int64 (Str.literal "__typedArrayCtorName"))
                let tagName = int64 (Str.literal "__typedArrayToStringTag")
                let sourceTagBits = obj_get_by_name thisArg tagName
                let byteOffset = if (byteOffsetBits &&& 7L) = 1L then byteOffsetBits >>> 3 else 0L
                let beginIdx = clampIndex (valueToInteger startValue) sourceLength
                let endIdx =
                    if endValue = int64 jsUndefined then
                        sourceLength
                    else
                        clampIndex (valueToInteger endValue) sourceLength
                let newLength = if endIdx > beginIdx then endIdx - beginIdx else 0L
                let elemBytes = elemBytesBits >>> 3
                let newByteOffset = byteOffset + beginIdx * elemBytes
                let newByteLength = newLength * elemBytes
                if bufferFound = 0L then
                    int64 jsUndefined
                else
                    let viewBits = obj_create_default 0L
                    objSetNamedObjectPropStruct viewBits (int64 (Str.literal "length")) (int64 (mkSmi (int32 newLength))) |> ignore
                    objSetNamedObjectPropStruct viewBits (int64 (Str.literal "byteLength")) (int64 (mkSmi (int32 newByteLength))) |> ignore
                    objSetNamedObjectPropStruct viewBits (int64 (Str.literal "byteOffset")) (int64 (mkSmi (int32 newByteOffset))) |> ignore
                    objSetNamedObjectPropStruct viewBits (int64 (Str.literal "buffer")) bufferBits |> ignore
                    let elemBytesName = int64 (Str.literal "__typedArrayBytesPerElement")
                    objSetNamedObjectPropStruct viewBits elemBytesName elemBytesBits |> ignore
                    obj_set_prop_flags viewBits elemBytesName (int64 (mkSmi 5)) |> ignore
                    let ctorNameName = int64 (Str.literal "__typedArrayCtorName")
                    objSetNamedObjectPropStruct viewBits ctorNameName ctorNameBits |> ignore
                    obj_set_prop_flags viewBits ctorNameName (int64 (mkSmi 5)) |> ignore
                    objSetNamedObjectPropStruct viewBits tagName sourceTagBits |> ignore
                    obj_set_prop_flags viewBits tagName (int64 (mkSmi 5)) |> ignore
                    let proto = getGlobalPrototype ctorNameBits
                    if proto <> int64 jsUndefined then
                        objSetNamedObjectProp viewBits (int64 (Str.literal "__proto__")) proto |> ignore
                    let subarrayFn = load64i(ctxAddr + typedArraySubarrayFnOffset)
                    if subarrayFn <> 0L && subarrayFn <> int64 jsUndefined then
                        let subarrayName = int64 (Str.literal "subarray")
                        objSetNamedObjectProp viewBits subarrayName subarrayFn |> ignore
                        obj_set_prop_flags viewBits subarrayName (int64 (mkSmi 5)) |> ignore
                    let sliceFn = load64i(ctxAddr + typedArraySliceFnOffset)
                    if sliceFn <> 0L && sliceFn <> int64 jsUndefined then
                        let sliceName = int64 (Str.literal "slice")
                        objSetNamedObjectProp viewBits sliceName sliceFn |> ignore
                        obj_set_prop_flags viewBits sliceName (int64 (mkSmi 5)) |> ignore
                    let setFn = load64i(ctxAddr + typedArraySetFnOffset)
                    if setFn <> 0L && setFn <> int64 jsUndefined then
                        let setName = int64 (Str.literal "set")
                        objSetNamedObjectProp viewBits setName setFn |> ignore
                        obj_set_prop_flags viewBits setName (int64 (mkSmi 5)) |> ignore
                    viewBits
    @>
    defineBuiltin "js_typed_array_subarray" quot.Raw

let createJsTypedArraySliceBuiltin (ctxAddr: int64) : Builtin =
    let typedArraySetFnOffset = int64 (Marshal.OffsetOf<RuntimeContext>("TypedArraySetFn"))
    let typedArraySubarrayFnOffset = int64 (Marshal.OffsetOf<RuntimeContext>("TypedArraySubarrayFn"))
    let typedArraySliceFnOffset = int64 (Marshal.OffsetOf<RuntimeContext>("TypedArraySliceFn"))
    let globalThisOffset = int64 (Marshal.OffsetOf<RuntimeContext>("GlobalThis"))
    let propertyLookupFoundOffset = int64 (Marshal.OffsetOf<RuntimeContext>("PropertyLookupFound"))
    let quot = <@
        fun (thisArg: int64) (startValue: int64) (endValue: int64) ->
            let valueToInteger (bits: int64) =
                let tag = bits &&& 7L
                if tag = 1L then
                    int64 (decodeSmi (int32 bits))
                elif tag = 0L && bits <> 0L then
                    let abs = toAbsolute (int32 bits)
                    if int64 (load8i abs) = 0L then FloatI.toInt (Num.bits abs) else 0L
                else
                    0L
            let clampIndex (raw: int64) (length: int64) =
                let mutable idx = raw
                if idx < 0L then idx <- length + idx
                if idx < 0L then 0L
                elif idx > length then length
                else idx
            let getGlobalPrototype (ctorName: int64) =
                let mutable globalThis = int64 (load32i(ctxAddr + globalThisOffset))
                if globalThis = 0L then
                    int64 jsUndefined
                else
                    let mutable globalAbs = globalThis + QMarkers.heapBase()
                    let mutable globalTag = int64 (load32i globalAbs) &&& 0xFFL
                    while globalTag = 7L do
                        globalThis <- int64 (load32i(globalAbs + 4L))
                        globalAbs <- globalThis + QMarkers.heapBase()
                        globalTag <- int64 (load32i globalAbs) &&& 0xFFL
                    store32i(ctxAddr + globalThisOffset) (int32 globalThis) |> ignore
                    let ctor = obj_get_by_name globalThis ctorName
                    if ctor <> 0L && (ctor &&& 7L) = 0L then
                        obj_get_by_name ctor (int64 (Str.literal "prototype"))
                    else
                        int64 jsUndefined
            let allocBackingArray (byteLength: int64) =
                let data = Arr.create byteLength
                store32i (data + 4L) (mkSmi (int32 byteLength)) |> ignore
                let mutable i = 0L
                while i < byteLength do
                    Arr.set data i 7
                    i <- i + 1L
                int64 (Arr.finish data)
            let createArrayBuffer (byteLength: int64) =
                let bufferBits = obj_create_default 0L
                objSetNamedObjectPropStruct bufferBits (int64 (Str.literal "byteLength")) (int64 (mkSmi (int32 byteLength))) |> ignore
                let dataName = int64 (Str.literal "__arrayBufferData")
                objSetNamedObjectPropStruct bufferBits dataName (allocBackingArray byteLength) |> ignore
                obj_set_prop_flags bufferBits dataName (int64 (mkSmi 5)) |> ignore
                let tagName = int64 (Str.literal "__arrayBufferToStringTag")
                objSetNamedObjectPropStruct bufferBits tagName (int64 (Str.literal "[object ArrayBuffer]")) |> ignore
                obj_set_prop_flags bufferBits tagName (int64 (mkSmi 5)) |> ignore
                let proto = getGlobalPrototype (int64 (Str.literal "ArrayBuffer"))
                if proto <> int64 jsUndefined then
                    objSetNamedObjectProp bufferBits (int64 (Str.literal "__proto__")) proto |> ignore
                bufferBits
            let lengthBits = obj_get_by_name thisArg (int64 (Str.literal "length"))
            let sourceLength = if (lengthBits &&& 7L) = 1L then lengthBits >>> 3 else 0L
            let elemBytesBits = obj_get_by_name thisArg (int64 (Str.literal "__typedArrayBytesPerElement"))
            let elemBytesFound = load64i(ctxAddr + propertyLookupFoundOffset)
            if elemBytesFound = 0L || (elemBytesBits &&& 7L) <> 1L then
                int64 jsUndefined
            else
                let ctorNameBits = obj_get_by_name thisArg (int64 (Str.literal "__typedArrayCtorName"))
                let tagName = int64 (Str.literal "__typedArrayToStringTag")
                let sourceTagBits = obj_get_by_name thisArg tagName
                let beginIdx = clampIndex (valueToInteger startValue) sourceLength
                let endIdx =
                    if endValue = int64 jsUndefined then
                        sourceLength
                    else
                        clampIndex (valueToInteger endValue) sourceLength
                let newLength = if endIdx > beginIdx then endIdx - beginIdx else 0L
                let elemBytes = elemBytesBits >>> 3
                let newByteLength = newLength * elemBytes
                let bufferBits = createArrayBuffer newByteLength
                let viewBits = obj_create_default 0L
                objSetNamedObjectPropStruct viewBits (int64 (Str.literal "length")) (int64 (mkSmi (int32 newLength))) |> ignore
                objSetNamedObjectPropStruct viewBits (int64 (Str.literal "byteLength")) (int64 (mkSmi (int32 newByteLength))) |> ignore
                objSetNamedObjectPropStruct viewBits (int64 (Str.literal "byteOffset")) (int64 (mkSmi 0)) |> ignore
                objSetNamedObjectPropStruct viewBits (int64 (Str.literal "buffer")) bufferBits |> ignore
                let elemBytesName = int64 (Str.literal "__typedArrayBytesPerElement")
                objSetNamedObjectPropStruct viewBits elemBytesName elemBytesBits |> ignore
                obj_set_prop_flags viewBits elemBytesName (int64 (mkSmi 5)) |> ignore
                let ctorNameName = int64 (Str.literal "__typedArrayCtorName")
                objSetNamedObjectPropStruct viewBits ctorNameName ctorNameBits |> ignore
                obj_set_prop_flags viewBits ctorNameName (int64 (mkSmi 5)) |> ignore
                objSetNamedObjectPropStruct viewBits tagName sourceTagBits |> ignore
                obj_set_prop_flags viewBits tagName (int64 (mkSmi 5)) |> ignore
                let proto = getGlobalPrototype ctorNameBits
                if proto <> int64 jsUndefined then
                    objSetNamedObjectProp viewBits (int64 (Str.literal "__proto__")) proto |> ignore
                let subarrayFn = load64i(ctxAddr + typedArraySubarrayFnOffset)
                if subarrayFn <> 0L && subarrayFn <> int64 jsUndefined then
                    let subarrayName = int64 (Str.literal "subarray")
                    objSetNamedObjectProp viewBits subarrayName subarrayFn |> ignore
                    obj_set_prop_flags viewBits subarrayName (int64 (mkSmi 5)) |> ignore
                let sliceFn = load64i(ctxAddr + typedArraySliceFnOffset)
                if sliceFn <> 0L && sliceFn <> int64 jsUndefined then
                    let sliceName = int64 (Str.literal "slice")
                    objSetNamedObjectProp viewBits sliceName sliceFn |> ignore
                    obj_set_prop_flags viewBits sliceName (int64 (mkSmi 5)) |> ignore
                let setFn = load64i(ctxAddr + typedArraySetFnOffset)
                if setFn <> 0L && setFn <> int64 jsUndefined then
                    let setName = int64 (Str.literal "set")
                    objSetNamedObjectProp viewBits setName setFn |> ignore
                    obj_set_prop_flags viewBits setName (int64 (mkSmi 5)) |> ignore
                let mutable i = 0L
                while i < newLength do
                    obj_set_by_val viewBits (int64 (mkSmi (int32 i))) (obj_get_by_val thisArg (int64 (mkSmi (int32 (beginIdx + i))))) |> ignore
                    i <- i + 1L
                viewBits
    @>
    defineBuiltin "js_typed_array_slice" quot.Raw

let createJsTypedArraySetBuiltin () : Builtin =
    let quot = <@
        fun (thisArg: int64) (source: int64) (offsetValue: int64) ->
            let valueToInteger (bits: int64) =
                let tag = bits &&& 7L
                if tag = 1L then
                    int64 (decodeSmi (int32 bits))
                elif tag = 0L && bits <> 0L then
                    let abs = toAbsolute (int32 bits)
                    if int64 (load8i abs) = 0L then FloatI.toInt (Num.bits abs) else 0L
                elif bits = int64 jsTrue then
                    1L
                else
                    0L
            let lengthBits = obj_get_by_name source (int64 (Str.literal "length"))
            let length =
                if (lengthBits &&& 7L) = 1L then
                    lengthBits >>> 3
                else
                    0L
            let mutable offset = valueToInteger offsetValue
            if offset < 0L then offset <- 0L
            let tmp = Arr.create length
            let mutable i = 0L
            while i < length do
                Arr.set tmp i (int32 (obj_get_by_val source (int64 (mkSmi (int32 i)))))
                i <- i + 1L
            Arr.setLength tmp length
            let tmpBits = int64 (Arr.finish tmp)
            i <- 0L
            while i < length do
                let value = arr_get_index tmpBits i
                obj_set_by_val thisArg (int64 (mkSmi (int32 (offset + i)))) value |> ignore
                i <- i + 1L
            int64 jsUndefined
    @>
    defineBuiltin "js_typed_array_set" quot.Raw

let createJsFunctionConstructorBootstrapBuiltin () : Builtin =
    let quot = <@
        fun (_argc: int64) (_value: int64) ->
            int64 jsUndefined
    @>
    defineBuiltin "js_function_constructor_bootstrap" quot.Raw

let createEventPreventDefaultBuiltin () : Builtin =
    let quot = <@
        fun (thisArg: int64) ->
            objSetNamedObjectProp thisArg (int64 (Str.literal "defaultPrevented")) (int64 jsTrue) |> ignore
            int64 jsUndefined
    @>
    defineBuiltin "event_prevent_default" quot.Raw

let createJsStringConstructorBuiltin (toStringAddr: int64) : Builtin =
    let quot = <@
        fun (argc: int64) (value: int64) ->
            if argc <= 0L then
                int64 (Str.literal "")
            else
                callIndirect1 toStringAddr value
    @>
    defineBuiltin "js_string_constructor" quot.Raw

let createJsBooleanConstructorBuiltin (jsNotAddr: int64) : Builtin =
    let quot = <@
        fun (value: int64) ->
            if callIndirect1 jsNotAddr value = int64 jsTrue then
                int64 jsFalse
            else
                int64 jsTrue
    @>
    defineBuiltin "js_boolean_constructor" quot.Raw

let createJsObjectCreateBuiltin () : Builtin =
    let quot = <@
        fun (_this: int64) (proto: int64) (props: int64) ->
            let obj = obj_create proto
            if props <> int64 jsUndefined then
                // Call the native wrapper directly so create() inherits defineProperties() semantics.
                let keys = obj_keys props
                let lenSmi = arr_len_smi keys
                let len =
                    if (lenSmi &&& 7L) = 1L then lenSmi >>> 3
                    else 0L
                let mutable i = 0L
                while i < len do
                    let key = arr_get_index keys i
                    let desc = obj_get_by_name props key
                    js_object_define_property (int64 jsUndefined) obj key desc |> ignore
                    i <- i + 1L
            obj
    @>
    defineBuiltin "js_object_create" quot.Raw

let createJsObjectCreateStaticBuiltin (_ctxAddr: int64) : Builtin =
    let quot = <@
        fun (proto: int64) (props: int64) ->
            let obj = obj_create proto
            if props <> int64 jsUndefined && props <> int64 jsNull then
                let keys = obj_keys props
                let lenSmi = arr_len_smi keys
                let len =
                    if (lenSmi &&& 7L) = 1L then lenSmi >>> 3
                    else 0L
                let mutable i = 0L
                while i < len do
                    let key = arr_get_index keys i
                    let desc = obj_get_by_name props key
                    js_object_define_property (int64 jsUndefined) obj key desc |> ignore
                    i <- i + 1L
            obj
    @>
    defineBuiltin "js_object_create_static_native" quot.Raw

let createJsObjectFromEntriesBuiltin () : Builtin =
    let quot = <@
        fun (iterable: int64) ->
            let obj = obj_create_default 0L
            let lenSmi = arr_len_smi iterable
            let len =
                if (lenSmi &&& 7L) = 1L then lenSmi >>> 3
                else 0L
            let mutable i = 0L
            while i < len do
                let entry = arr_get_index iterable i
                let entryLenSmi = arr_len_smi entry
                let entryLen =
                    if (entryLenSmi &&& 7L) = 1L then entryLenSmi >>> 3
                    else 0L
                if entryLen >= 2L then
                    let key = arr_get_index entry 0L
                    let value = arr_get_index entry 1L
                    if (key &&& 7L) = 0L && key <> 0L then
                        objSetComputedKey obj key value |> ignore
                i <- i + 1L
            obj
    @>
    defineBuiltin "js_object_from_entries" quot.Raw

let createJsObjectAssignBuiltin (ctxAddr: int64) (objSetPropAddr: int64) : Builtin =
    let targetRootOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot0"))
    let sourceRootOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot1"))
    let keysRootOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RuntimeScratchRoot2"))
    let computedFlagAddr = computedKeyWriteFlagAddr
    let quot = <@
        fun (target: int64) (source: int64) ->
            if source <> int64 jsUndefined && source <> int64 jsNull then
                store64i (ctxAddr + targetRootOffset) target |> ignore
                store64i (ctxAddr + sourceRootOffset) source |> ignore
                store64i (ctxAddr + keysRootOffset) 0L |> ignore
                let keys = obj_keys_enum (load64i (ctxAddr + sourceRootOffset))
                store64i (ctxAddr + keysRootOffset) keys |> ignore
                let lenSmi = arr_len_smi (load64i (ctxAddr + keysRootOffset))
                let len =
                    if (lenSmi &&& 7L) = 1L then lenSmi >>> 3
                    else 0L
                let mutable i = 0L
                while i < len do
                    let key = arr_get_index (load64i (ctxAddr + keysRootOffset)) i
                    let value = obj_get_by_name (load64i (ctxAddr + sourceRootOffset)) key
                    store64i computedFlagAddr 1L |> ignore
                    callIndirect3 objSetPropAddr (load64i (ctxAddr + targetRootOffset)) key value |> ignore
                    i <- i + 1L
                let result = load64i (ctxAddr + targetRootOffset)
                store64i (ctxAddr + targetRootOffset) 0L |> ignore
                store64i (ctxAddr + sourceRootOffset) 0L |> ignore
                store64i (ctxAddr + keysRootOffset) 0L |> ignore
                result
            else
                target
    @>
    defineBuiltin "js_object_assign" quot.Raw

let createJsObjectEnumerationBuiltins (ctxAddr: int64) (objGetByNameAddr: int64) (objSetPropAddr: int64) : Builtin list =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let descNameStrOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let maxPB = int64 MaxPropsPerBlock

    defineBuiltins <@
        let emptyArray () =
            let arr = Arr.create 0L
            int64 (Arr.finish arr)

        let resolveOrdinaryObjectBits (obj: int64) =
            let tag = obj &&& 7L
            if tag = 0L && obj <> 0L then
                let mutable absPtr = obj + QMarkers.heapBase()
                let mutable fwdTag = int64 (load32i absPtr) &&& 0xFFL
                while fwdTag = 7L do
                    let fwd = int64 (load32i(absPtr + 4L))
                    absPtr <- fwd + QMarkers.heapBase()
                    fwdTag <- int64 (load32i absPtr) &&& 0xFFL
                let heapTag = load8i absPtr
                if heapTag = 3L then
                    let companionRaw = int64 (load32i(absPtr + 8L))
                    if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then
                        let mutable actualAbsPtr = companionRaw + QMarkers.heapBase()
                        let mutable actualFwdTag = int64 (load32i actualAbsPtr) &&& 0xFFL
                        while actualFwdTag = 7L do
                            let fwdA = int64 (load32i(actualAbsPtr + 4L))
                            actualAbsPtr <- fwdA + QMarkers.heapBase()
                            actualFwdTag <- int64 (load32i actualAbsPtr) &&& 0xFFL
                        if load8i actualAbsPtr = 2L then actualAbsPtr - QMarkers.heapBase() else 0L
                    else 0L
                elif heapTag = 2L then
                    absPtr - QMarkers.heapBase()
                else
                    0L
            else
                0L

        let resolveOrdinaryObject (obj: int64) =
            let liveObj = resolveOrdinaryObjectBits obj
            if liveObj <> 0L then liveObj + QMarkers.heapBase() else 0L

        let objectDescBase (absPtr: int64) =
            let shapeId = int64 (load32i(absPtr + 4L))
            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
            shapeTableBase + (shapeId >>> 8) * shapeDescSize

        let isSymbolName (nameStr: int32) =
            let mutable nameBits = int64 nameStr
            if (nameBits &&& 7L) <> 0L || nameBits = 0L then
                false
            else
                let mutable abs = nameBits + QMarkers.heapBase()
                let mutable heapTag = load8i abs
                while heapTag = 7L do
                    nameBits <- int64 (load32i(abs + 4L))
                    abs <- nameBits + QMarkers.heapBase()
                    heapTag <- load8i abs
                if heapTag = 5L then
                    true
                elif heapTag = 1L then
                    let s = Str.open_ (int32 nameBits)
                    let slen = Str.length s
                    let isWellKnownSymbolKey =
                        slen = 3L &&
                        Str.get s 0L = 0x40L &&
                        Str.get s 1L = 0x40L &&
                        Str.get s 2L >= 0x31L &&
                        Str.get s 2L <= 0x34L
                    let mutable isInternalSymbolKey =
                        slen > 3L &&
                        Str.get s 0L = 0x40L &&
                        Str.get s 1L = 0x40L &&
                        Str.get s 2L = 0x73L
                    let mutable symOffset = 0L
                    let mutable i = 3L
                    while isInternalSymbolKey && i < slen do
                        let ch = Str.get s i
                        if ch < 0x30L || ch > 0x39L then isInternalSymbolKey <- false
                        else
                            let digit = ch - 0x30L
                            if symOffset > (9223372036854775807L - digit) / 10L then isInternalSymbolKey <- false
                            else symOffset <- symOffset * 10L + digit
                        i <- i + 1L
                    if isInternalSymbolKey then
                        if symOffset = 0L || (symOffset &&& 7L) <> 0L then
                            isInternalSymbolKey <- false
                        else
                            let heapBase = QMarkers.heapBase()
                            let allocPtr = load64i(ctxAddr + 0L)
                            let mutable symAbs = symOffset + heapBase
                            if symAbs < heapBase || symAbs + 8L > allocPtr then
                                isInternalSymbolKey <- false
                            else
                                let mutable symTag = load8i symAbs
                                while isInternalSymbolKey && symTag = 7L do
                                    symOffset <- int64 (load32i(symAbs + 4L))
                                    symAbs <- symOffset + heapBase
                                    if symAbs < heapBase || symAbs + 8L > allocPtr then
                                        isInternalSymbolKey <- false
                                    else
                                        symTag <- load8i symAbs
                                if isInternalSymbolKey && symTag <> 5L then isInternalSymbolKey <- false
                    isWellKnownSymbolKey || isInternalSymbolKey
                else
                    false

        let obj_keys (obj: int64) =
            let actualObj = resolveOrdinaryObjectBits obj
            let absPtr = if actualObj <> 0L then actualObj + QMarkers.heapBase() else 0L
            if absPtr <> 0L then
                let descHdr = objectDescBase absPtr
                let propCount = int64 (load32i(descHdr + propCountOffset))
                let mutable blk0 = descHdr
                let mutable j0 = 0L
                let mutable i0 = 0L
                let mutable keyCount = 0L
                while i0 < propCount do
                    if j0 >= maxPB then
                        blk0 <- load64i(blk0 + shapeHeaderSize + maxPB * propDescSize)
                        j0 <- 0L
                    let pd0 = blk0 + shapeHeaderSize + j0 * propDescSize
                    let rawSI0 = int64 (load32i(pd0 + descSlotIndexOffset))
                    let si0 = rawSI0 &&& 0xFFFFL
                    let slotVal0 = int64 (load32i(int64 (load32i(absPtr + 8L)) + QMarkers.heapBase() + 4L + si0 * 4L))
                    let rawFlags0 = (rawSI0 >>> 16) &&& 0xFFL
                    let effFlags0 =
                        if (rawFlags0 &&& 0x80L) <> 0L then rawFlags0 &&& 0x7FL
                        else 7L
                    let hasAccessor0 = (effFlags0 &&& 0x18L) <> 0L
                    let ns0 = load32i(pd0 + descNameStrOffset)
                    if (slotVal0 <> 7L || hasAccessor0) && not (isSymbolName ns0) then
                        keyCount <- keyCount + 1L
                    j0 <- j0 + 1L
                    i0 <- i0 + 1L
                let mapCount = objDynMapLiveCount actualObj
                let arr = Arr.create (keyCount + mapCount)
                let arrVal = Arr.finish arr
                let mutable blk = descHdr
                let mutable j = 0L
                let mutable i = 0L
                let mutable ki = 0L
                while i < propCount do
                    if j >= maxPB then
                        blk <- load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                        j <- 0L
                    let pd = blk + shapeHeaderSize + j * propDescSize
                    let rawSI = int64 (load32i(pd + descSlotIndexOffset))
                    let si = rawSI &&& 0xFFFFL
                    let slotVal = int64 (load32i(int64 (load32i(absPtr + 8L)) + QMarkers.heapBase() + 4L + si * 4L))
                    let rawFlags = (rawSI >>> 16) &&& 0xFFL
                    let effFlags =
                        if (rawFlags &&& 0x80L) <> 0L then rawFlags &&& 0x7FL
                        else 7L
                    let hasAccessor = (effFlags &&& 0x18L) <> 0L
                    let nameStr = load32i(pd + descNameStrOffset)
                    if (slotVal <> 7L || hasAccessor) && not (isSymbolName nameStr) then
                        Arr.set arr ki nameStr
                        ki <- ki + 1L
                    j <- j + 1L
                    i <- i + 1L
                let mutable mki = 0L
                while mki < mapCount do
                    Arr.set arr ki (int32 (objDynMapEntryAt actualObj mki 0L))
                    ki <- ki + 1L
                    mki <- mki + 1L
                Arr.setLength arr ki
                int64 arrVal
            else
                emptyArray()

        let obj_values (obj: int64) =
            let absPtr = resolveOrdinaryObject obj
            if absPtr <> 0L then
                let descHdr = objectDescBase absPtr
                let propCount = int64 (load32i(descHdr + propCountOffset))
                let mutable blk0 = descHdr
                let mutable bj0 = 0L
                let mutable i0 = 0L
                let mutable valueCount = 0L
                while i0 < propCount do
                    if bj0 >= maxPB then
                        blk0 <- load64i(blk0 + shapeHeaderSize + maxPB * propDescSize)
                        bj0 <- 0L
                    let pd0 = blk0 + shapeHeaderSize + bj0 * propDescSize
                    let rawSI0 = int64 (load32i(pd0 + descSlotIndexOffset))
                    let si0 = rawSI0 &&& 0xFFFFL
                    let slotVal0 = int64 (load32i(int64 (load32i(absPtr + 8L)) + QMarkers.heapBase() + 4L + si0 * 4L))
                    let rawFlags0 = (rawSI0 >>> 16) &&& 0xFFL
                    let effFlags0 =
                        if (rawFlags0 &&& 0x80L) <> 0L then rawFlags0 &&& 0x7FL
                        else 7L
                    let hasAccessor0 = (effFlags0 &&& 0x18L) <> 0L
                    let isEnum0 =
                        if (rawFlags0 &&& 0x80L) <> 0L then (rawFlags0 &&& 0x2L) <> 0L
                        else true
                    let nameStr0 = load32i(pd0 + descNameStrOffset)
                    if isEnum0 && (slotVal0 <> 7L || hasAccessor0) && not (isSymbolName nameStr0) then
                        valueCount <- valueCount + 1L
                    bj0 <- bj0 + 1L
                    i0 <- i0 + 1L

                let arr = Arr.create valueCount
                let arrVal = Arr.finish arr
                let mutable blk = descHdr
                let mutable bj = 0L
                let mutable i = 0L
                let mutable vi = 0L
                while i < propCount do
                    if bj >= maxPB then
                        blk <- load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                        bj <- 0L
                    let pd = blk + shapeHeaderSize + bj * propDescSize
                    let rawSI = int64 (load32i(pd + descSlotIndexOffset))
                    let slotIdx = rawSI &&& 0xFFFFL
                    let slotValue = int64 (load32i(int64 (load32i(absPtr + 8L)) + QMarkers.heapBase() + 4L + slotIdx * 4L))
                    let rawFlags = (rawSI >>> 16) &&& 0xFFL
                    let effFlags =
                        if (rawFlags &&& 0x80L) <> 0L then rawFlags &&& 0x7FL
                        else 7L
                    let hasAccessor = (effFlags &&& 0x18L) <> 0L
                    let isEnum =
                        if (rawFlags &&& 0x80L) <> 0L then (rawFlags &&& 0x2L) <> 0L
                        else true
                    let nameStr = load32i(pd + descNameStrOffset)
                    if isEnum && (slotValue <> 7L || hasAccessor) && not (isSymbolName nameStr) then
                        let value = callIndirect2 objGetByNameAddr obj nameStr
                        let arrNow = Arr.open_ arrVal
                        Arr.set arrNow vi (int32 value)
                        vi <- vi + 1L
                    bj <- bj + 1L
                    i <- i + 1L
                let arrNow = Arr.open_ arrVal
                Arr.setLength arrNow valueCount
                int64 arrVal
            else
                emptyArray()

        let obj_entries (obj: int64) =
            let absPtr = resolveOrdinaryObject obj
            if absPtr <> 0L then
                let descHdr = objectDescBase absPtr
                let propCount = int64 (load32i(descHdr + propCountOffset))
                let mutable blk0 = descHdr
                let mutable bj0 = 0L
                let mutable i0 = 0L
                let mutable entryCount = 0L
                while i0 < propCount do
                    if bj0 >= maxPB then
                        blk0 <- load64i(blk0 + shapeHeaderSize + maxPB * propDescSize)
                        bj0 <- 0L
                    let pd0 = blk0 + shapeHeaderSize + bj0 * propDescSize
                    let rawSI0 = int64 (load32i(pd0 + descSlotIndexOffset))
                    let si0 = rawSI0 &&& 0xFFFFL
                    let slotVal0 = int64 (load32i(int64 (load32i(absPtr + 8L)) + QMarkers.heapBase() + 4L + si0 * 4L))
                    let rawFlags0 = (rawSI0 >>> 16) &&& 0xFFL
                    let effFlags0 =
                        if (rawFlags0 &&& 0x80L) <> 0L then rawFlags0 &&& 0x7FL
                        else 7L
                    let hasAccessor0 = (effFlags0 &&& 0x18L) <> 0L
                    let isEnum0 =
                        if (rawFlags0 &&& 0x80L) <> 0L then (rawFlags0 &&& 0x2L) <> 0L
                        else true
                    let nameStr0 = load32i(pd0 + descNameStrOffset)
                    if isEnum0 && (slotVal0 <> 7L || hasAccessor0) && not (isSymbolName nameStr0) then
                        entryCount <- entryCount + 1L
                    bj0 <- bj0 + 1L
                    i0 <- i0 + 1L

                let outer = Arr.create entryCount
                let outerVal = Arr.finish outer
                let mutable blk = descHdr
                let mutable bj = 0L
                let mutable i = 0L
                let mutable oi = 0L
                while i < propCount do
                    if bj >= maxPB then
                        blk <- load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                        bj <- 0L
                    let pd = blk + shapeHeaderSize + bj * propDescSize
                    let rawSI = int64 (load32i(pd + descSlotIndexOffset))
                    let slotIdx = rawSI &&& 0xFFFFL
                    let nameStr = load32i(pd + descNameStrOffset)
                    let slotValue = int64 (load32i(int64 (load32i(absPtr + 8L)) + QMarkers.heapBase() + 4L + slotIdx * 4L))
                    let rawFlags = (rawSI >>> 16) &&& 0xFFL
                    let effFlags =
                        if (rawFlags &&& 0x80L) <> 0L then rawFlags &&& 0x7FL
                        else 7L
                    let hasAccessor = (effFlags &&& 0x18L) <> 0L
                    let isEnum =
                        if (rawFlags &&& 0x80L) <> 0L then (rawFlags &&& 0x2L) <> 0L
                        else true
                    if isEnum && (slotValue <> 7L || hasAccessor) && not (isSymbolName nameStr) then
                        let value = callIndirect2 objGetByNameAddr obj nameStr
                        let pair = Arr.create 2L
                        let pairVal = Arr.finish pair
                        let pairNow = Arr.open_ pairVal
                        Arr.set pairNow 0L nameStr
                        Arr.set pairNow 1L (int32 value)
                        Arr.setLength pairNow 2L
                        let outerNow = Arr.open_ outerVal
                        Arr.set outerNow oi pairVal
                        oi <- oi + 1L
                    bj <- bj + 1L
                    i <- i + 1L
                let outerNow = Arr.open_ outerVal
                Arr.setLength outerNow entryCount
                int64 outerVal
            else
                emptyArray()

        let obj_keys_enum (obj: int64) =
            let tag = obj &&& 7L
            if tag = 0L && obj <> 0L then
                let mutable absPtr = obj + QMarkers.heapBase()
                let mutable heapTag = load8i absPtr
                while heapTag = 7L do
                    let fwd = int64 (load32i(absPtr + 4L))
                    absPtr <- fwd + QMarkers.heapBase()
                    heapTag <- load8i absPtr
                if heapTag = 4L then
                    let arrLen = (int64 (load32i absPtr)) >>> 16
                    let mutable countIdx = 0L
                    let mutable validCount = 0L
                    while countIdx < arrLen do
                        let elemVal = int64 (load32i(absPtr + 8L + countIdx * 4L))
                        if elemVal <> 7L then
                            validCount <- validCount + 1L
                        countIdx <- countIdx + 1L
                    let arr = Arr.create validCount
                    let arrVal = Arr.finish arr
                    let mutable idx = 0L
                    let mutable outIdx = 0L
                    while idx < arrLen do
                        let elemVal2 = int64 (load32i(absPtr + 8L + idx * 4L))
                        if elemVal2 <> 7L then
                            let mutable temp1 = idx
                            let mutable digs = 1L
                            while temp1 >= 10L do
                                digs <- digs + 1L
                                temp1 <- temp1 / 10L
                            let s = Str.create digs
                            if idx = 0L then
                                Str.set s 0L 48L
                            else
                                let mutable temp2 = idx
                                let mutable pos = digs - 1L
                                while temp2 > 0L do
                                    Str.set s pos (temp2 % 10L + 48L)
                                    temp2 <- temp2 / 10L
                                    pos <- pos - 1L
                            Arr.set arr outIdx (Str.finish s)
                            outIdx <- outIdx + 1L
                        idx <- idx + 1L
                    Arr.setLength arr validCount
                    int64 arrVal
                else
                    let actualAbsPtr = resolveOrdinaryObject obj
                    if actualAbsPtr <> 0L then
                        let descHdr = objectDescBase actualAbsPtr
                        let propCount = int64 (load32i(descHdr + propCountOffset))
                        let mutable blk1 = descHdr
                        let mutable bj1 = 0L
                        let mutable i1 = 0L
                        let mutable enumCount = 0L
                        while i1 < propCount do
                            if bj1 >= maxPB then
                                blk1 <- load64i(blk1 + shapeHeaderSize + maxPB * propDescSize)
                                bj1 <- 0L
                            let pd = blk1 + shapeHeaderSize + bj1 * propDescSize
                            let rawSI = int64 (load32i(pd + descSlotIndexOffset))
                            let si = rawSI &&& 0xFFFFL
                            let slotVal = int64 (load32i(int64 (load32i(actualAbsPtr + 8L)) + QMarkers.heapBase() + 4L + si * 4L))
                            let rawFlags = (rawSI >>> 16) &&& 0xFFL
                            let effFlags =
                                if (rawFlags &&& 0x80L) <> 0L then rawFlags &&& 0x7FL
                                else 7L
                            let hasAccessor = (effFlags &&& 0x18L) <> 0L
                            if slotVal <> 7L || hasAccessor then
                                let isEnum =
                                    if (rawFlags &&& 0x80L) <> 0L then (rawFlags &&& 0x2L) <> 0L
                                    else true
                                let ns = load32i(pd + descNameStrOffset)
                                if isEnum && not (isSymbolName ns) then
                                    enumCount <- enumCount + 1L
                            bj1 <- bj1 + 1L
                            i1 <- i1 + 1L
                        let arr = Arr.create enumCount
                        let arrVal = Arr.finish arr
                        let mutable blk2 = descHdr
                        let mutable bj2 = 0L
                        let mutable i2 = 0L
                        let mutable arrIdx = 0L
                        while i2 < propCount do
                            if bj2 >= maxPB then
                                blk2 <- load64i(blk2 + shapeHeaderSize + maxPB * propDescSize)
                                bj2 <- 0L
                            let pd = blk2 + shapeHeaderSize + bj2 * propDescSize
                            let rawSI = int64 (load32i(pd + descSlotIndexOffset))
                            let si2 = rawSI &&& 0xFFFFL
                            let slotVal2 = int64 (load32i(int64 (load32i(actualAbsPtr + 8L)) + QMarkers.heapBase() + 4L + si2 * 4L))
                            let rawFlags = (rawSI >>> 16) &&& 0xFFL
                            let effFlags =
                                if (rawFlags &&& 0x80L) <> 0L then rawFlags &&& 0x7FL
                                else 7L
                            let hasAccessor = (effFlags &&& 0x18L) <> 0L
                            if slotVal2 <> 7L || hasAccessor then
                                let isEnum =
                                    if (rawFlags &&& 0x80L) <> 0L then (rawFlags &&& 0x2L) <> 0L
                                    else true
                                let nameStr = load32i(pd + descNameStrOffset)
                                if isEnum && not (isSymbolName nameStr) then
                                    Arr.set arr arrIdx nameStr
                                    arrIdx <- arrIdx + 1L
                            bj2 <- bj2 + 1L
                            i2 <- i2 + 1L
                        Arr.setLength arr enumCount
                        int64 arrVal
                    else
                        emptyArray()
            else
                emptyArray()

        let obj_keys_enum_proto (obj: int64) =
            let tag = obj &&& 7L
            if tag = 0L && obj <> 0L then
                let protoName = int64 (Str.literal "__proto__")
                let mutable current = obj
                let mutable guard = 0L
                let mutable total = 0L
                while guard < 1024L
                      && current <> 0L
                      && current <> int64 jsUndefined
                      && current <> int64 jsNull
                      && (current &&& 7L) = 0L do
                    let keys = obj_keys_enum current
                    let lenSmi = arr_len_smi keys
                    if (lenSmi &&& 7L) = 1L then
                        total <- total + (lenSmi >>> 3)
                    current <- obj_get_by_name current protoName
                    guard <- guard + 1L
                let result = Arr.create total
                let resultVal = Arr.finish result
                current <- obj
                guard <- 0L
                let mutable outIdx = 0L
                while guard < 1024L
                      && current <> 0L
                      && current <> int64 jsUndefined
                      && current <> int64 jsNull
                      && (current &&& 7L) = 0L do
                    let keys = obj_keys_enum current
                    let lenSmi = arr_len_smi keys
                    let len =
                        if (lenSmi &&& 7L) = 1L then lenSmi >>> 3
                        else 0L
                    let mutable i = 0L
                    while i < len do
                        let key = arr_get_index keys i
                        let resultNow = Arr.open_ resultVal
                        Arr.set resultNow outIdx (int32 key)
                        outIdx <- outIdx + 1L
                        i <- i + 1L
                    current <- obj_get_by_name current protoName
                    guard <- guard + 1L
                let resultNow = Arr.open_ resultVal
                Arr.setLength resultNow outIdx
                int64 resultVal
            else
                emptyArray()

        let js_object_from_entries (iterable: int64) =
            let obj = obj_create_default 0L
            let lenSmi = arr_len_smi iterable
            let len =
                if (lenSmi &&& 7L) = 1L then lenSmi >>> 3
                else 0L
            let mutable i = 0L
            while i < len do
                let entry = arr_get_index iterable i
                let entryLenSmi = arr_len_smi entry
                let entryLen =
                    if (entryLenSmi &&& 7L) = 1L then entryLenSmi >>> 3
                    else 0L
                if entryLen >= 2L then
                    let key = arr_get_index entry 0L
                    let value = arr_get_index entry 1L
                    if (key &&& 7L) = 0L && key <> 0L then
                        objSetComputedKey obj key value |> ignore
                i <- i + 1L
            obj

        let js_object_keys (_this: int64) (obj: int64) =
            obj_keys_enum obj

        let js_object_values (_this: int64) (obj: int64) =
            obj_values obj

        let js_object_entries (_this: int64) (obj: int64) =
            obj_entries obj

        js_object_entries
    @>

let createJsArrayIsArrayBuiltin () : Builtin =
    let quot = <@
        fun (_this: int64) (value: int64) ->
            if arr_is_array value = int64 jsTrue then
                int64 jsTrue
            else
                let mutable t = proxy_get_target value
                let mutable found = int64 jsFalse
                while t <> int64 jsUndefined && found = int64 jsFalse do
                    if arr_is_array t = int64 jsTrue then
                        found <- int64 jsTrue
                    else
                        t <- proxy_get_target t
                found
    @>
    defineBuiltin "js_array_is_array" quot.Raw

let createJsArrayIsArrayStaticBuiltin () : Builtin =
    let quot = <@
        fun (value: int64) ->
            if arr_is_array value = int64 jsTrue then
                int64 jsTrue
            else
                let mutable t = proxy_get_target value
                let mutable found = int64 jsFalse
                while t <> int64 jsUndefined && found = int64 jsFalse do
                    if arr_is_array t = int64 jsTrue then
                        found <- int64 jsTrue
                    else
                        t <- proxy_get_target t
                found
    @>
    defineBuiltin "js_array_is_array_static" quot.Raw

let createJsObjectGetOwnPropertySymbolsBuiltin () : Builtin =
    let quot = <@
        fun (obj: int64) ->
            if obj = int64 jsUndefined || obj = int64 jsNull then
                int64 (Arr.finish (Arr.create 0L))
            else
                let keyStrs = obj_symbol_keys obj
                let lenSmi = arr_len_smi keyStrs
                let len =
                    if (lenSmi &&& 7L) = 1L then lenSmi >>> 3
                    else 0L
                let result = Arr.create len
                let mutable i = 0L
                while i < len do
                    let idx = int64 (mkSmi (int32 i))
                    let key = arr_get_index keyStrs i
                    let mutable sym = int32 jsUndefined
                    if (key &&& 7L) = 0L && key <> 0L then
                        let mutable keyBits = key
                        let mutable abs = keyBits + QMarkers.heapBase()
                        let mutable heapTag = load8i abs
                        while heapTag = 7L do
                            keyBits <- int64 (load32i(abs + 4L))
                            abs <- keyBits + QMarkers.heapBase()
                            heapTag <- load8i abs
                        if heapTag = 5L then
                            sym <- int32 keyBits
                        elif heapTag = 1L then
                            let s = Str.open_ (int32 keyBits)
                            let slen = Str.length s
                            if slen >= 3L then
                                let c0 = Str.get s 0L
                                let c1 = Str.get s 1L
                                if c0 = 64L && c1 = 64L then
                                    let c2 = Str.get s 2L
                                    if c2 = 115L then
                                        let mutable n = 0L
                                        let mutable j = 3L
                                        while j < slen do
                                            let d = Str.get s j - 48L
                                            if d >= 0L && d <= 9L then
                                                n <- n * 10L + d
                                            j <- j + 1L
                                        sym <- int32 n
                                    else
                                        let mutable n = 0L
                                        let mutable j = 2L
                                        while j < slen do
                                            let d = Str.get s j - 48L
                                            if d >= 0L && d <= 9L then
                                                n <- n * 10L + d
                                            j <- j + 1L
                                        sym <- int32 ((n <<< 3) ||| 6L)
                    Arr.set result i sym
                    i <- i + 1L
                Arr.setLength result len
                int64 (Arr.finish result)
    @>
    defineBuiltin "js_object_get_own_property_symbols" quot.Raw

/// Prevent extensions on an object (clone shape, set NON_EXTENSIBLE bit 2)
/// Parameters: obj (heap offset)
/// Returns: 0 (unused)
let createObjPreventExtensionsBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let shapeCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeCount"))
    let validityCellBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ValidityCellBase"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameSymbolOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameSymbol"))
    let maxPB = int64 MaxPropsPerBlock
    let shapeAllocPreventExtensionsCounterAddr = shapeAllocPreventExtensionsAddr

    let quot = <@
        fun (obj: int64) ->
            let tag = obj &&& 7L
            if tag = 0L && obj <> 0L then
                let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                let mutable absPtr = obj + QMarkers.heapBase()
                let mutable hdrTag = int64 (load32i absPtr) &&& 0xFFL
                while hdrTag = 7L do
                    let fwd = int64 (load32i(absPtr + 4L))
                    absPtr <- fwd + QMarkers.heapBase()
                    hdrTag <- int64 (load32i absPtr) &&& 0xFFL
                let curShapeId = int64 (load32i(absPtr + 4L))
                let curTableIdx = curShapeId >>> 8
                let curHdr = Shape.header (shapeTableBase + curTableIdx * shapeDescSize)
                let curPropCount = int64 (Shape.propCountPtr curHdr |> deref)

                // Clone shape and set NON_EXTENSIBLE flag (bit 2)
                let newShapeCounter = load64i(ctxAddr + shapeCountOffset)
                store64i(ctxAddr + shapeCountOffset) (newShapeCounter + 1L) |> ignore
                store64i shapeAllocPreventExtensionsCounterAddr (load64i shapeAllocPreventExtensionsCounterAddr + 1L) |> ignore
                let newShapeId = (newShapeCounter <<< 8) ||| 2L
                let newHdr = Shape.header (shapeTableBase + newShapeCounter * shapeDescSize)

                Shape.propCountPtr newHdr *<- (Shape.propCountPtr curHdr |> deref)
                Shape.objectSizePtr newHdr *<- (Shape.objectSizePtr curHdr |> deref)
                let oldFlags = int64 (Shape.flagsPtr curHdr |> deref)
                Shape.flagsPtr newHdr *<- int32 (oldFlags ||| 4L)
                Shape.validityCellIdxPtr newHdr *<- 0

                // Invalidate old validity cell
                let oldCellIdx = int64 (Shape.validityCellIdxPtr curHdr |> deref)
                if oldCellIdx > 0L then
                    let vcBase = load64i(ctxAddr + validityCellBaseOffset)
                    store32i(vcBase + oldCellIdx) 0 |> ignore
                    ()

                // Copy property descriptors (chain-aware)
                let mutable srcBlk = curHdr
                let mutable srcJ = 0L
                let mutable dstBlk = newHdr
                let mutable dstJ = 0L
                let mutable i = 0L
                while i < curPropCount do
                    if srcJ >= maxPB then
                        srcBlk <- Shape.nextBlockPtr srcBlk |> deref |> Shape.header
                        srcJ <- 0L
                    if dstJ >= maxPB then
                        let ovIdx = load64i(ctxAddr + shapeCountOffset)
                        store64i(ctxAddr + shapeCountOffset) (ovIdx + 1L) |> ignore
                        store64i shapeAllocPreventExtensionsCounterAddr (load64i shapeAllocPreventExtensionsCounterAddr + 1L) |> ignore
                        let ovAddr = load64i(ctxAddr + shapeTableOffset) + ovIdx * shapeDescSize
                        Shape.nextBlockPtr dstBlk *<- ovAddr
                        dstBlk <- Shape.header ovAddr
                        dstJ <- 0L
                    let srcDesc = Shape.propPtr srcBlk srcJ
                    let dstDesc = Shape.propPtr dstBlk dstJ
                    let srcDescAddr = raw srcBlk + shapeHeaderSize + srcJ * propDescSize
                    let dstDescAddr = raw dstBlk + shapeHeaderSize + dstJ * propDescSize
                    ShapeProp.nameHashPtr dstDesc *<- (ShapeProp.nameHashPtr srcDesc |> deref)
                    ShapeProp.slotIndexPtr dstDesc *<- (ShapeProp.slotIndexPtr srcDesc |> deref)
                    ShapeProp.nameStrPtr dstDesc *<- (ShapeProp.nameStrPtr srcDesc |> deref)
                    store32i(dstDescAddr + descNameSymbolOffset) (load32i(srcDescAddr + descNameSymbolOffset)) |> ignore
                    srcJ <- srcJ + 1L
                    dstJ <- dstJ + 1L
                    i <- i + 1L

                store32i(absPtr + 4L) (int32 newShapeId) |> ignore
                0L
            else 0L
    @>
    defineBuiltin "obj_prevent_extensions" quot.Raw

/// Check if an object is extensible (NON_EXTENSIBLE bit 2 is NOT set)
/// Parameters: obj (heap offset)
/// Returns: Smi(1) if extensible, Smi(0) if not extensible
let createObjIsExtensibleBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let shapeDescSize = int64 ShapeDescriptorSize

    let quot = <@
        fun (obj: int64) ->
            let tag = obj &&& 7L
            if tag = 0L && obj <> 0L then
                let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                let mutable absPtr = obj + QMarkers.heapBase()
                let mutable hdrTag = int64 (load32i absPtr) &&& 0xFFL
                while hdrTag = 7L do
                    let fwd = int64 (load32i(absPtr + 4L))
                    absPtr <- fwd + QMarkers.heapBase()
                    hdrTag <- int64 (load32i absPtr) &&& 0xFFL
                let curShapeId = int64 (load32i(absPtr + 4L))
                let curTableIdx = curShapeId >>> 8
                let curHdr = Shape.header (shapeTableBase + curTableIdx * shapeDescSize)
                let flags = int64 (Shape.flagsPtr curHdr |> deref)
                if (flags &&& 4L) <> 0L then
                    int64 (mkSmi 0)  // non-extensible
                else
                    int64 (mkSmi 1)  // extensible
            else
                int64 (mkSmi 0)  // primitives are not extensible
    @>
    defineBuiltin "obj_is_extensible" quot.Raw

/// Object.keys with enumerable filtering
/// Parameters: obj (heap offset)
/// Returns: array of enumerable property name strings (heap offset)
let createObjKeysEnumBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let descNameStrOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameStr"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let maxPB = int64 MaxPropsPerBlock
    let dataDescriptorShapeId = int64 Js.Object.Shape.registry.DataDescriptorShape.Id

    let quot = <@
        fun (obj: int64) ->
            let isSymbolName (nameStr: int32) =
                let mutable nameBits = int64 nameStr
                if (nameBits &&& 7L) <> 0L || nameBits = 0L then
                    false
                else
                    let mutable abs = nameBits + QMarkers.heapBase()
                    let mutable heapTag = load8i abs
                    while heapTag = 7L do
                        nameBits <- int64 (load32i(abs + 4L))
                        abs <- nameBits + QMarkers.heapBase()
                        heapTag <- load8i abs
                    if heapTag = 5L then
                        true
                    elif heapTag = 1L then
                        let s = Str.open_ (int32 nameBits)
                        let slen = Str.length s
                        let isWellKnownSymbolKey =
                            slen = 3L &&
                            Str.get s 0L = 0x40L &&
                            Str.get s 1L = 0x40L &&
                            Str.get s 2L >= 0x31L &&
                            Str.get s 2L <= 0x34L
                        let mutable isInternalSymbolKey =
                            slen > 3L &&
                            Str.get s 0L = 0x40L &&
                            Str.get s 1L = 0x40L &&
                            Str.get s 2L = 0x73L
                        let mutable symOffset = 0L
                        let mutable i = 3L
                        while isInternalSymbolKey && i < slen do
                            let ch = Str.get s i
                            if ch < 0x30L || ch > 0x39L then isInternalSymbolKey <- false
                            else
                                let digit = ch - 0x30L
                                if symOffset > (9223372036854775807L - digit) / 10L then isInternalSymbolKey <- false
                                else symOffset <- symOffset * 10L + digit
                            i <- i + 1L
                        if isInternalSymbolKey then
                            if symOffset = 0L || (symOffset &&& 7L) <> 0L then
                                isInternalSymbolKey <- false
                            else
                                let heapBase = QMarkers.heapBase()
                                let allocPtr = load64i(ctxAddr + 0L)
                                let mutable symAbs = symOffset + heapBase
                                if symAbs < heapBase || symAbs + 8L > allocPtr then
                                    isInternalSymbolKey <- false
                                else
                                    let mutable symTag = load8i symAbs
                                    while isInternalSymbolKey && symTag = 7L do
                                        symOffset <- int64 (load32i(symAbs + 4L))
                                        symAbs <- symOffset + heapBase
                                        if symAbs < heapBase || symAbs + 8L > allocPtr then
                                            isInternalSymbolKey <- false
                                        else
                                            symTag <- load8i symAbs
                                    if isInternalSymbolKey && symTag <> 5L then isInternalSymbolKey <- false
                        isWellKnownSymbolKey || isInternalSymbolKey
                    else
                        false

            let isHiddenAccessorName (nameStr: int32) =
                let mutable nameBits = int64 nameStr
                if (nameBits &&& 7L) <> 0L || nameBits = 0L then
                    false
                else
                    let mutable abs = nameBits + QMarkers.heapBase()
                    let mutable heapTag = load8i abs
                    while heapTag = 7L do
                        nameBits <- int64 (load32i(abs + 4L))
                        abs <- nameBits + QMarkers.heapBase()
                        heapTag <- load8i abs
                    if heapTag <> 1L then
                        false
                    else
                        let s = Str.open_ (int32 nameBits)
                        let slen = Str.length s
                        slen >= 6L &&
                        Str.get s 0L = 0x5FL &&
                        Str.get s 1L = 0x5FL &&
                        Str.get s 5L = 0x5FL &&
                        ((Str.get s 2L = 0x67L && Str.get s 3L = 0x65L && Str.get s 4L = 0x74L) ||
                         (Str.get s 2L = 0x73L && Str.get s 3L = 0x65L && Str.get s 4L = 0x74L))

            let isFunctionInternalProtoName (nameStr: int32) =
                let mutable nameBits = int64 nameStr
                if (nameBits &&& 7L) <> 0L || nameBits = 0L then
                    false
                else
                    let mutable abs = nameBits + QMarkers.heapBase()
                    let mutable heapTag = load8i abs
                    while heapTag = 7L do
                        nameBits <- int64 (load32i(abs + 4L))
                        abs <- nameBits + QMarkers.heapBase()
                        heapTag <- load8i abs
                    if heapTag <> 1L then
                        false
                    else
                        let s = Str.open_ (int32 nameBits)
                        Str.length s = 9L &&
                        Str.get s 0L = 0x5FL &&
                        Str.get s 1L = 0x5FL &&
                        Str.get s 2L = 0x70L &&
                        Str.get s 3L = 0x72L &&
                        Str.get s 4L = 0x6FL &&
                        Str.get s 5L = 0x74L &&
                        Str.get s 6L = 0x6FL &&
                        Str.get s 7L = 0x5FL &&
                        Str.get s 8L = 0x5FL

            let isFunctionPrototypeName (nameStr: int32) =
                let mutable nameBits = int64 nameStr
                if (nameBits &&& 7L) <> 0L || nameBits = 0L then
                    false
                else
                    let mutable abs = nameBits + QMarkers.heapBase()
                    let mutable heapTag = load8i abs
                    while heapTag = 7L do
                        nameBits <- int64 (load32i(abs + 4L))
                        abs <- nameBits + QMarkers.heapBase()
                        heapTag <- load8i abs
                    if heapTag <> 1L then
                        false
                    else
                        let s = Str.open_ (int32 nameBits)
                        Str.length s = 9L &&
                        Str.get s 0L = 0x70L &&
                        Str.get s 1L = 0x72L &&
                        Str.get s 2L = 0x6FL &&
                        Str.get s 3L = 0x74L &&
                        Str.get s 4L = 0x6FL &&
                        Str.get s 5L = 0x74L &&
                        Str.get s 6L = 0x79L &&
                        Str.get s 7L = 0x70L &&
                        Str.get s 8L = 0x65L

            let tag = obj &&& 7L
            if tag = 0L && obj <> 0L then
                // Follow forwarding pointers (tag=7) for relocated arrays
                let mutable absPtr = obj + QMarkers.heapBase()
                let mutable heapTag = load8i absPtr
                while heapTag = 7L do
                    let fwd = int64 (load32i(absPtr + 4L))
                    absPtr <- fwd + QMarkers.heapBase()
                    heapTag <- load8i absPtr
                if heapTag = 4L then
                    // Array: return string keys for non-hole, non-deleted indices
                    let arrLen = (int64 (load32i absPtr)) >>> 16
                    // First pass: count valid (non-gap, non-deleted) elements
                    let mutable countIdx = 0L
                    let mutable validCount = 0L
                    while countIdx < arrLen do
                        let elemVal = int64 (load32i(absPtr + 8L + countIdx * 4L))
                        // Skip holes/deleted elements; explicit undefined is present.
                        if elemVal <> 7L then
                            validCount <- validCount + 1L
                        countIdx <- countIdx + 1L
                    let arr = Arr.create validCount
                    let arrVal = Arr.finish arr  // reserve element space
                    let mutable idx = 0L
                    let mutable outIdx = 0L
                    while idx < arrLen do
                        let elemVal2 = int64 (load32i(absPtr + 8L + idx * 4L))
                        if elemVal2 <> 7L then
                            // Count digits in idx
                            let mutable temp1 = idx
                            let mutable digs = 1L
                            while temp1 >= 10L do
                                digs <- digs + 1L
                                temp1 <- temp1 / 10L
                            // Create string and write digits
                            let s = Str.create digs
                            if idx = 0L then
                                Str.set s 0L 48L  // '0'
                            else
                                let mutable temp2 = idx
                                let mutable pos = digs - 1L
                                while temp2 > 0L do
                                    Str.set s pos (temp2 % 10L + 48L)
                                    temp2 <- temp2 / 10L
                                    pos <- pos - 1L
                            Arr.set arr outIdx (Str.finish s)
                            outIdx <- outIdx + 1L
                        idx <- idx + 1L
                    Arr.setLength arr validCount
                    int64 arrVal
                else
                // For functions (tag=3), redirect to companion object
                let fromFunction = heapTag = 3L
                let actualObj =
                    if heapTag = 3L then
                        let companionRaw = int64 (load32i(absPtr + 8L))
                        if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then companionRaw
                        else 0L
                    else obj
                let actualAbsPtr = if actualObj <> obj then actualObj + QMarkers.heapBase() else absPtr
                let actualHeapTag = if actualObj <> obj then load8i actualAbsPtr else heapTag
                if actualHeapTag = 2L then
                    let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                    let curShapeId = int64 (load32i(actualAbsPtr + 4L))
                    if curShapeId = dataDescriptorShapeId then
                        let arr = Arr.create 4L
                        let arrVal = Arr.finish arr
                        Arr.set arr 0L (Str.literal "value")
                        Arr.set arr 1L (Str.literal "writable")
                        Arr.set arr 2L (Str.literal "enumerable")
                        Arr.set arr 3L (Str.literal "configurable")
                        Arr.setLength arr 4L
                        int64 arrVal
                    else
                    let descHdr = shapeTableBase + (curShapeId >>> 8) * shapeDescSize
                    let propCount = int64 (load32i(descHdr + propCountOffset))
                    // First pass: count enumerable, non-deleted, non-symbol properties
                    let mutable blk1 = descHdr
                    let mutable bj1 = 0L
                    let mutable i1 = 0L
                    let mutable enumCount = 0L
                    let mutable shapeHasFunctionPrototype = 0L
                    let mutable shapeFunctionPrototypeKey = 0
                    while i1 < propCount do
                        if bj1 >= maxPB then
                            blk1 <- load64i(blk1 + shapeHeaderSize + maxPB * propDescSize)
                            bj1 <- 0L
                        let pd = blk1 + shapeHeaderSize + bj1 * propDescSize
                        let rawSI = int64 (load32i(pd + descSlotIndexOffset))
                        let si = rawSI &&& 0xFFFFL
                        let slotVal = int64 (load32i(int64 (load32i(actualAbsPtr + 8L)) + QMarkers.heapBase() + 4L + si * 4L))
                        let rawFlags = (rawSI >>> 16) &&& 0xFFL
                        let effFlags =
                            if (rawFlags &&& 0x80L) <> 0L then rawFlags &&& 0x7FL
                            else 7L
                        let hasAccessor = (effFlags &&& 0x18L) <> 0L
                        if slotVal <> 7L || hasAccessor then
                            let isEnum =
                                if (rawFlags &&& 0x80L) <> 0L then
                                    (rawFlags &&& 0x2L) <> 0L  // bit 1 = enumerable
                                else true  // default: enumerable
                            if isEnum then
                                // Skip actual symbol properties; ordinary "@@" strings are user keys.
                                let ns = load32i(pd + descNameStrOffset)
                                if not (isSymbolName ns) &&
                                   not (isHiddenAccessorName ns) &&
                                   not (fromFunction && isFunctionInternalProtoName ns) then
                                    if fromFunction && isFunctionPrototypeName ns then
                                        shapeHasFunctionPrototype <- 1L
                                        shapeFunctionPrototypeKey <- ns
                                    enumCount <- enumCount + 1L
                        bj1 <- bj1 + 1L
                        i1 <- i1 + 1L
                    // Per-object dynamic-map keys, including function companions.
                    let mapCount = objDynMapLiveCount actualObj
                    let mutable functionPrototypeFirst = shapeHasFunctionPrototype
                    let mutable functionPrototypeKey = shapeFunctionPrototypeKey
                    if fromFunction && functionPrototypeFirst = 0L then
                        let mutable scanMi = 0L
                        while scanMi < mapCount && functionPrototypeFirst = 0L do
                            let rawFlags = objDynMapEntryAt actualObj scanMi 2L
                            let mk = int32 (objDynMapEntryAt actualObj scanMi 0L)
                            if (rawFlags &&& 0x2L) <> 0L && isFunctionPrototypeName mk then
                                functionPrototypeFirst <- 1L
                                functionPrototypeKey <- mk
                            scanMi <- scanMi + 1L
                    let arr = Arr.create (enumCount + mapCount)
                    let arrVal = Arr.finish arr
                    // Second pass: collect enumerable, non-deleted, non-symbol keys
                    let mutable blk2 = descHdr
                    let mutable bj2 = 0L
                    let mutable i2 = 0L
                    let mutable arrIdx = 0L
                    if functionPrototypeFirst <> 0L then
                        Arr.set arr arrIdx functionPrototypeKey
                        arrIdx <- arrIdx + 1L
                    while i2 < propCount do
                        if bj2 >= maxPB then
                            blk2 <- load64i(blk2 + shapeHeaderSize + maxPB * propDescSize)
                            bj2 <- 0L
                        let pd = blk2 + shapeHeaderSize + bj2 * propDescSize
                        let rawSI = int64 (load32i(pd + descSlotIndexOffset))
                        let si2 = rawSI &&& 0xFFFFL
                        let slotVal2 = int64 (load32i(int64 (load32i(actualAbsPtr + 8L)) + QMarkers.heapBase() + 4L + si2 * 4L))
                        let rawFlags = (rawSI >>> 16) &&& 0xFFL
                        let effFlags =
                            if (rawFlags &&& 0x80L) <> 0L then rawFlags &&& 0x7FL
                            else 7L
                        let hasAccessor = (effFlags &&& 0x18L) <> 0L
                        if slotVal2 <> 7L || hasAccessor then
                            let isEnum =
                                if (rawFlags &&& 0x80L) <> 0L then
                                    (rawFlags &&& 0x2L) <> 0L
                                else true
                            if isEnum then
                                let nameStr = load32i(pd + descNameStrOffset)
                                if not (isSymbolName nameStr) &&
                                   not (isHiddenAccessorName nameStr) &&
                                   not (fromFunction && isFunctionInternalProtoName nameStr) &&
                                   not (functionPrototypeFirst <> 0L && isFunctionPrototypeName nameStr) then
                                    Arr.set arr arrIdx nameStr
                                    arrIdx <- arrIdx + 1L
                        bj2 <- bj2 + 1L
                        i2 <- i2 + 1L
                    // Append dynamic-map keys (insertion-order within map is hash order; v1).
                    let mutable mki = 0L
                    while mki < mapCount do
                        let rawFlags = objDynMapEntryAt actualObj mki 2L
                        if (rawFlags &&& 0x2L) <> 0L then
                            let mapKey = int32 (objDynMapEntryAt actualObj mki 0L)
                            if not (functionPrototypeFirst <> 0L && isFunctionPrototypeName mapKey) then
                                Arr.set arr arrIdx mapKey
                                arrIdx <- arrIdx + 1L
                        mki <- mki + 1L
                    Arr.setLength arr arrIdx
                    int64 arrVal
                else int64 (Arr.finish (Arr.create 0L))
            else int64 (Arr.finish (Arr.create 0L))
    @>
    defineBuiltin "obj_keys_enum" quot.Raw

let createObjKeysEnumProtoBuiltin () : Builtin =
    let quot = <@
        fun (obj: int64) ->
            let tag = obj &&& 7L
            if tag = 0L && obj <> 0L then
                let protoName = int64 (Str.literal "__proto__")
                let mutable current = obj
                let mutable guard = 0L
                let mutable total = 0L
                while guard < 1024L
                      && current <> 0L
                      && current <> int64 jsUndefined
                      && current <> int64 jsNull
                      && (current &&& 7L) = 0L do
                    let keys = obj_keys_enum current
                    let lenSmi = arr_len_smi keys
                    if (lenSmi &&& 7L) = 1L then
                        total <- total + (lenSmi >>> 3)
                    current <- obj_get_by_name current protoName
                    guard <- guard + 1L

                let result = Arr.create total
                let resultVal = Arr.finish result
                current <- obj
                guard <- 0L
                let mutable outIdx = 0L
                while guard < 1024L
                      && current <> 0L
                      && current <> int64 jsUndefined
                      && current <> int64 jsNull
                      && (current &&& 7L) = 0L do
                    let keys = obj_keys_enum current
                    let lenSmi = arr_len_smi keys
                    let len =
                        if (lenSmi &&& 7L) = 1L then lenSmi >>> 3
                        else 0L
                    let mutable i = 0L
                    while i < len do
                        let key = arr_get_index keys i
                        let resultNow = Arr.open_ resultVal
                        Arr.set resultNow outIdx (int32 key)
                        outIdx <- outIdx + 1L
                        i <- i + 1L
                    current <- obj_get_by_name current protoName
                    guard <- guard + 1L
                let resultNow = Arr.open_ resultVal
                Arr.setLength resultNow outIdx
                int64 resultVal
            else
                int64 (Arr.finish (Arr.create 0L))
    @>
    defineBuiltin "obj_keys_enum_proto" quot.Raw

/// Allocate IC data slot - monomorphic version
/// Parameters: ctxAddr, shapeId, slotIndex
/// Returns: IC data address
/// ByteOffset uses 32-bit slot layout: 4 + slotIndex * 4
let createAllocateICBuiltin (ctxAddr: int64) : Builtin =
    let icDataBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ICDataBase"))
    let icSlotCounterOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ICSlotCount"))
    let icDataSize = int64 ICDataSlotSize

    let quot = <@
        fun (shapeId: int64) (slotIndex: int64) ->
            // Read current IC slot counter
            let icSlot = load64i(ctxAddr + icSlotCounterOffset)

            // Increment counter
            store64i(ctxAddr + icSlotCounterOffset) (icSlot + 1L) |> ignore

            // Get IC data base
            let icDataBase = load64i(ctxAddr + icDataBaseOffset)

            // Calculate IC data address
            let icAddr = icDataBase + icSlot * icDataSize

            // Initialize: CachedShapeId (64-bit for fast path comparison)
            store64i icAddr shapeId |> ignore

            // Initialize: ByteOffset (at offset 8 after 64-bit shapeId) = object header + slotIndex * slot size
            let byteOffset = Offsets.ObjectSlots + slotIndex * Sizes.ObjectSlot
            store32i(icAddr + 8L) (int32 byteOffset) |> ignore

            icAddr
    @>
    defineBuiltin "allocate_ic" quot.Raw

/// Allocate polymorphic IC data slot
/// Parameters: shapeId, slotIndex
/// Returns: IC data address
/// Initializes with one entry (monomorphic state)
let createAllocatePolyICBuiltin (ctxAddr: int64) : Builtin =
    let icDataBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ICDataBase"))
    let icSlotCounterOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ICSlotCount"))
    let icDataSize = int64 ICDataSlotSize

    // PolyICData offsets
    let entryCountOffset = int64 (Marshal.OffsetOf<PolyICData>("EntryCount"))
    let stateOffset = int64 (Marshal.OffsetOf<PolyICData>("State"))
    let entry0Offset = int64 (Marshal.OffsetOf<PolyICData>("Entry0"))
    let entryShapeIdOffset = int64 (Marshal.OffsetOf<PolyICEntry>("ShapeId"))
    let entryByteOffsetOffset = int64 (Marshal.OffsetOf<PolyICEntry>("ByteOffset"))

    let quot = <@
        fun (shapeId: int64) (slotIndex: int64) ->
            // Read current IC slot counter
            let icSlot = load64i(ctxAddr + icSlotCounterOffset)

            // Increment counter
            store64i(ctxAddr + icSlotCounterOffset) (icSlot + 1L) |> ignore

            // Get IC data base
            let icDataBase = load64i(ctxAddr + icDataBaseOffset)

            // Calculate IC data address
            let icAddr = icDataBase + icSlot * icDataSize

            // Initialize header: entryCount = 1, state = 1 (monomorphic)
            store32i(icAddr + entryCountOffset) 1 |> ignore
            store32i(icAddr + stateOffset) 1 |> ignore

            // Initialize first entry
            let entry0Addr = icAddr + entry0Offset
            store64i(entry0Addr + entryShapeIdOffset) shapeId |> ignore
            let byteOffset = Offsets.ObjectSlots + slotIndex * Sizes.ObjectSlot
            store32i(entry0Addr + entryByteOffsetOffset) (int32 byteOffset) |> ignore

            icAddr
    @>
    defineBuiltin "allocate_poly_ic" quot.Raw

/// Write polymorphic IC data directly (compile-time only)
/// Used during JS compilation to initialize IC slots
let writePolyICData (icAddr: int64) (shapeId: int64) (slotIndex: int) =
    let addrPtr = nativeint icAddr
    // EntryCount = 1
    Marshal.WriteInt32(addrPtr, 1)
    // State = 1 (monomorphic)
    Marshal.WriteInt32(addrPtr + 4n, 1)
    // Entry0.ShapeId
    Marshal.WriteInt64(addrPtr + 8n, shapeId)
    // Entry0.ByteOffset = ObjectSlots + slotIndex * ObjectSlot
    Marshal.WriteInt32(addrPtr + 16n, int Offsets.ObjectSlots + slotIndex * int Sizes.ObjectSlot)

// ============================================================================
// Prototype Chain Support - Direct Property Lookup
// ============================================================================

/// Create direct property lookup builtin
/// Used by getPropertyWithProto for prototype chain walking
/// Does NOT update IC (we're already in slow path)
/// Parameters: obj (tagged), propHash
/// Returns: property value if found, undefined otherwise; PropertyLookupFound
/// disambiguates an own `undefined` value from an actual miss.
/// ctxAddr is baked in as a constant
let createLookupPropertyDirectBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propertyLookupFoundOffset = int64 (Marshal.OffsetOf<RuntimeContext>("PropertyLookupFound"))
    let propCountOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let maxPB = int64 MaxPropsPerBlock

    let quot = <@
        fun (obj: int64) (propHash: int64) ->
            store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
            let ptr = obj
            let shapeIdRaw = int64 (load32i ptr)
            let shapeSignBit = shapeIdRaw &&& 0x80000000L
            let shapeId = if shapeSignBit > 0L then shapeIdRaw ||| 0xFFFFFFFF00000000L else shapeIdRaw

            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
            let shapeDescAddr = shapeTableBase + shapeId * shapeDescSize
            let propCount = int64 (load32i(shapeDescAddr + propCountOffset))

            // Chain-aware scan. Return the raw SlotIndex word so accessors
            // are not mistaken for deleted data slots when the payload is 7.
            let rec scanDescs (blk: int64) (bj: int64) (i: int64) : int64 =
                if i < propCount then
                    if bj >= maxPB then
                        let nb = load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                        scanDescs nb 0L i
                    else
                        let descAddr = blk + shapeHeaderSize + bj * propDescSize
                        let descHash = load64i(descAddr + descNameHashOffset)
                        if descHash = propHash then
                            int64 (load32i(descAddr + descSlotIndexOffset))
                        else scanDescs blk (bj + 1L) (i + 1L)
                else -1L
            let foundRawSI = scanDescs shapeDescAddr 0L 0L

            if foundRawSI >= 0L then
                // Load 32-bit compressed property value and sign-extend
                let foundSlot = foundRawSI &&& 0xFFFFL
                let rawFlags = (foundRawSI >>> 16) &&& 0xFFL
                let hasAccessor =
                    (rawFlags &&& 0x80L) <> 0L && (rawFlags &&& 0x18L) <> 0L
                let valueAddr = int64 (load32i(ptr + 8L)) + QMarkers.heapBase() + 4L + foundSlot * 4L
                let compressed = int64 (load32i valueAddr)
                if compressed = 7L && not hasAccessor then
                    3L
                else
                    store64i(ctxAddr + propertyLookupFoundOffset) 1L |> ignore
                    let signbit = compressed &&& 0x80000000L
                    if signbit > 0L then compressed ||| 0xFFFFFFFF00000000L
                    else compressed
            else
                // Property not found - return undefined (tag 011 = 3)
                3L
    @>
    defineBuiltin "lookup_property_direct" quot.Raw

/// Create hasOwnProperty lookup builtin
/// Used by hasOwnProperty intrinsic
/// Parameters: obj (tagged), propHash
/// Returns: slot index if found (>= 0), -1 otherwise
/// ctxAddr is baked in as a constant
let createHasOwnPropertyLookupBuiltin (ctxAddr: int64) : Builtin =
    // Pre-compute field offsets
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let heapBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("HeapBase"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())

    let maxPB = int64 MaxPropsPerBlock
    let protoNameHash = hashPropertyName "__proto__"
    let quot = <@
        fun (obj: int64) (propHash: int64) ->
            if obj <> 0L && (obj &&& 7L) = 0L then
                let heapBase = load64i(ctxAddr + heapBaseOffset)
                let mutable rawAbsPtr = obj + heapBase
                let mutable hdrTag = int64 (load32i rawAbsPtr) &&& 0xFFL
                while hdrTag = 7L do
                    let fwd = int64 (load32i(rawAbsPtr + 4L))
                    rawAbsPtr <- fwd + heapBase
                    hdrTag <- int64 (load32i rawAbsPtr) &&& 0xFFL
                let absPtr =
                    if hdrTag = 3L then
                        if propHash = protoNameHash then
                            0L
                        else
                            let mutable companionRaw = int64 (load32i(rawAbsPtr + 8L))
                            if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then
                                let mutable companionAbs = companionRaw + heapBase
                                let mutable companionTag = int64 (load32i companionAbs) &&& 0xFFL
                                while companionTag = 7L do
                                    companionRaw <- int64 (load32i(companionAbs + 4L))
                                    companionAbs <- companionRaw + heapBase
                                    companionTag <- int64 (load32i companionAbs) &&& 0xFFL
                                if companionTag = 2L then companionAbs else 0L
                            else
                                0L
                    elif hdrTag = 2L then rawAbsPtr
                    else 0L
                if absPtr <> 0L then
                    let shapeId = int64 (load32i(absPtr + 4L))
                    let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                    let shapeDescAddr = shapeTableBase + (shapeId >>> 8) * shapeDescSize
                    let propCount = int64 (load32i(shapeDescAddr + propCountOffset))

                    let rec scanDescs (blk: int64) (bj: int64) (i: int64) : int64 =
                        if i < propCount then
                            if bj >= maxPB then
                                let nb = load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                                scanDescs nb 0L i
                            else
                                let descAddr = blk + shapeHeaderSize + bj * propDescSize
                                let descHash = load64i(descAddr + descNameHashOffset)
                                if descHash = propHash then
                                    let rawSI = int64 (load32i(descAddr + descSlotIndexOffset))
                                    let slotIdx = rawSI &&& 0xFFFFL
                                    let rawFlags = (rawSI >>> 16) &&& 0xFFL
                                    let hasAccessor =
                                        (rawFlags &&& 0x80L) <> 0L && (rawFlags &&& 0x18L) <> 0L
                                    let slotVal = int64 (load32i(int64 (load32i(absPtr + 8L)) + QMarkers.heapBase() + 4L + slotIdx * 4L))
                                    if slotVal <> 7L || hasAccessor then slotIdx else -1L
                                else scanDescs blk (bj + 1L) (i + 1L)
                        else -1L
                    scanDescs shapeDescAddr 0L 0L
                else
                    -1L
            else
                -1L
    @>
    defineBuiltin "has_own_property_lookup" quot.Raw

let createJsInBuiltin (ctxAddr: int64) : Builtin =
    let propertyLookupFoundOffset = int64 (Marshal.OffsetOf<RuntimeContext>("PropertyLookupFound"))
    let quot = <@
        fun (prop: int64) (obj: int64) ->
            let symbolKeyToString (sym: int64) =
                let tag = sym &&& 7L
                if tag = 6L then
                    let id = sym >>> 3
                    if id = 1L then int64 (Str.literal "@@1")
                    elif id = 2L then int64 (Str.literal "@@2")
                    elif id = 3L then int64 (Str.literal "@@3")
                    elif id = 4L then int64 (Str.literal "@@4")
                    else int64 (Str.literal "@@0")
                else
                    int64 (Str.literal "@@0")
            let intKeyToString (value: int64) =
                let mutable n = value
                let neg = n < 0L
                if neg then n <- -n
                let mutable digitCount = 0L
                let mutable tmp = n
                if tmp = 0L then digitCount <- 1L
                else
                    while tmp > 0L do
                        digitCount <- digitCount + 1L
                        tmp <- tmp / 10L
                let prefix = if neg then 1L else 0L
                let newStr = Str.create (prefix + digitCount)
                if neg then Str.set newStr 0L 45L
                let mutable pos = prefix + digitCount - 1L
                if n = 0L then
                    Str.set newStr prefix 48L
                else
                    while n > 0L do
                        Str.set newStr pos (n % 10L + 48L)
                        n <- n / 10L
                        pos <- pos - 1L
                int64 (Str.finish newStr)
            let keyName =
                let keyTag = prop &&& 7L
                if keyTag = 1L then
                    intKeyToString (prop >>> 3)
                elif keyTag = 6L then
                    symbolKeyToString prop
                elif keyTag = 0L && prop <> 0L then
                    let mutable keyAbs = toAbsolute (int32 prop)
                    let mutable keyHeapTag = load8i keyAbs
                    while keyHeapTag = 7L do
                        let fwd = int64 (load32i (keyAbs + 4L))
                        keyAbs <- toAbsolute (int32 fwd)
                        keyHeapTag <- load8i keyAbs
                    if keyHeapTag = 1L then
                        prop
                    elif keyHeapTag = 5L then
                        symbolKeyToString prop
                    elif keyHeapTag = 0L then
                        let bits = Num.bits keyAbs
                        let sign = (bits >>> 63) &&& 1L
                        let exp = (bits >>> 52) &&& 0x7FFL
                        let man = bits &&& 0x000FFFFFFFFFFFFFL
                        if exp = 0x7FFL then
                            int64 (Str.literal "NaN")
                        else
                            let intPart =
                                if exp = 0L then 0L
                                else
                                    let e = exp - 1023L
                                    if e < 0L || e > 30L then 0L
                                    else
                                        let mant = (1L <<< 52) ||| man
                                        if e >= 52L then mant <<< int (e - 52L)
                                        else mant >>> int (52L - e)
                            let signedInt = if sign = 1L then -intPart else intPart
                            intKeyToString signedInt
                    else
                        int64 (Str.literal "")
                else
                    int64 (Str.literal "")
            if obj <> 0L && obj <> 2L && obj <> 3L && (obj &&& 7L) = 0L then
                store64i(ctxAddr + propertyLookupFoundOffset) 0L |> ignore
                obj_get_by_name obj keyName |> ignore
                if load64i(ctxAddr + propertyLookupFoundOffset) <> 0L then int64 jsTrue else int64 jsFalse
            else
                int64 jsFalse
    @>
    defineBuiltin "js_in" quot.Raw

let createReflectHasBuiltin () : Builtin =
    let target = Js.IR.Ident.gen "target"
    let prop = Js.IR.Ident.gen "prop"
    {
        Name = "reflect_has"
        Parameters = [ "target"; "prop" ]
        Body = HL.Builtin("js_in", [ HL.Var prop; HL.Var target ])
        Mode = None
    }

let createReflectSetBuiltin () : Builtin =
    let target = Js.IR.Ident.gen "target"
    let prop = Js.IR.Ident.gen "prop"
    let value = Js.IR.Ident.gen "value"
    {
        Name = "reflect_set"
        Parameters = [ "target"; "prop"; "value" ]
        Body =
            HL.Seq(
                HL.Builtin("obj_set_by_val", [ HL.Var target; HL.Var prop; HL.Var value ]),
                HL.Lit(HL.LInt(int64 jsTrue)))
        Mode = None
    }

let createReflectDefinePropertyBuiltin () : Builtin =
    let target = Js.IR.Ident.gen "target"
    let prop = Js.IR.Ident.gen "prop"
    let desc = Js.IR.Ident.gen "desc"
    {
        Name = "reflect_define_property"
        Parameters = [ "target"; "prop"; "desc" ]
        Body =
            HL.Seq(
                HL.Builtin(
                    "js_object_define_property",
                    [ HL.Lit(HL.LInt(int64 jsUndefined)); HL.Var target; HL.Var prop; HL.Var desc ]),
                HL.Lit(HL.LInt(int64 jsTrue)))
        Mode = None
    }

let createReflectDeletePropertyBuiltin () : Builtin =
    let target = Js.IR.Ident.gen "target"
    let prop = Js.IR.Ident.gen "prop"
    {
        Name = "reflect_delete_property"
        Parameters = [ "target"; "prop" ]
        Body =
            HL.Seq(
                HL.Builtin(
                    "obj_set_by_val",
                    [ HL.Var target; HL.Var prop; HL.Lit(HL.LInt Js.Value.Tagged.Tag.Reserved2) ]),
                HL.Lit(HL.LInt(int64 jsTrue)))
        Mode = None
    }

let createReflectSetPrototypeOfBuiltin () : Builtin =
    let target = Js.IR.Ident.gen "target"
    let proto = Js.IR.Ident.gen "proto"
    {
        Name = "reflect_set_prototype_of"
        Parameters = [ "target"; "proto" ]
        Body =
            HL.Seq(
                HL.Builtin("js_object_set_prototype_static", [ HL.Var target; HL.Var proto ]),
                HL.Lit(HL.LInt(int64 jsTrue)))
        Mode = None
    }

let createReflectIsExtensibleBuiltin () : Builtin =
    let target = Js.IR.Ident.gen "target"
    {
        Name = "reflect_is_extensible"
        Parameters = [ "target" ]
        Body =
            HL.Builtin(
                "js_object_is_extensible",
                [ HL.Lit(HL.LInt(int64 jsUndefined)); HL.Var target ])
        Mode = None
    }

let createReflectPreventExtensionsBuiltin () : Builtin =
    let target = Js.IR.Ident.gen "target"
    {
        Name = "reflect_prevent_extensions"
        Parameters = [ "target" ]
        Body =
            HL.Seq(
                HL.Builtin(
                    "js_object_prevent_extensions",
                    [ HL.Lit(HL.LInt(int64 jsUndefined)); HL.Var target ]),
                HL.Lit(HL.LInt(int64 jsTrue)))
        Mode = None
    }

let createJsConstructApplyBuiltin (fnApplyAddr: int64) : Builtin =
    let quot = <@
        fun (target: int64) (argsArray: int64) (newTarget: int64) ->
            let normalizeHeapBits (bits: int64) =
                if bits = 0L || (bits &&& 7L) <> 0L then
                    bits
                else
                    let mutable live = bits
                    let mutable abs = live + QMarkers.heapBase()
                    let mutable heapTag = load8i abs
                    while heapTag = 7L do
                        live <- int64 (load32i(abs + 4L))
                        abs <- live + QMarkers.heapBase()
                        heapTag <- load8i abs
                    live

            let heapTagOf (bits: int64) =
                let live = normalizeHeapBits bits
                if live = 0L || (live &&& 7L) <> 0L then
                    -1L
                else
                    load8i (live + QMarkers.heapBase())

            let isObjectLike (bits: int64) =
                let heapTag = heapTagOf bits
                heapTag >= 2L && heapTag <= 6L

            let isArrayValue (bits: int64) =
                heapTagOf bits = 4L

            let arrayLength (bits: int64) =
                if isArrayValue bits then
                    let arr = Arr.open_ (int32 (normalizeHeapBits bits))
                    Arr.length arr
                else
                    0L

            let arrayGet (bits: int64) (index: int64) =
                if isArrayValue bits then
                    let arr = Arr.open_ (int32 (normalizeHeapBits bits))
                    int64 (Arr.get arr index)
                else
                    int64 jsUndefined

            let emptyArray () =
                let arr = Arr.create 0L
                store32i (arr + 4L) (mkSmi 0) |> ignore
                int64 (Arr.finish arr)

            let concatArrays (left: int64) (right: int64) =
                let leftLen = arrayLength left
                let rightLen = arrayLength right
                let total = leftLen + rightLen
                let result = Arr.create total
                store32i (result + 4L) (mkSmi (int32 total)) |> ignore
                let mutable outIdx = 0L
                let mutable i = 0L
                while i < leftLen do
                    Arr.set result outIdx (int32 (arrayGet left i))
                    outIdx <- outIdx + 1L
                    i <- i + 1L
                let mutable j = 0L
                while j < rightLen do
                    Arr.set result outIdx (int32 (arrayGet right j))
                    outIdx <- outIdx + 1L
                    j <- j + 1L
                int64 (Arr.finish result)

            let boundFunctionAbs (bits: int64) =
                let live = normalizeHeapBits bits
                if live = 0L || (live &&& 7L) <> 0L then
                    0L
                else
                    let abs = live + QMarkers.heapBase()
                    if load8i abs <> 3L then
                        0L
                    else
                        let slotCount = (int64 (load32i abs)) >>> 16
                        if slotCount < 6L then
                            0L
                        else
                            let companion = int64 (load32i(abs + 8L))
                            let nameVal = int64 (load32i(abs + 12L))
                            let cap0 = int64 (load32i(abs + 16L))
                            let cap2 = int64 (load32i(abs + 24L))
                            if companion = int64 (mkSmi 0)
                               && nameVal = int64 jsUndefined
                               && heapTagOf cap0 = 3L
                               && isArrayValue cap2 then
                                abs
                            else
                                0L

            let isBoundFunction (bits: int64) =
                boundFunctionAbs bits <> 0L

            let boundTarget (bits: int64) =
                let abs = boundFunctionAbs bits
                if abs = 0L then bits else normalizeHeapBits (int64 (load32i(abs + 16L)))

            let boundArgs (bits: int64) =
                let abs = boundFunctionAbs bits
                if abs = 0L then emptyArray() else normalizeHeapBits (int64 (load32i(abs + 24L)))

            let mutable actualTarget = normalizeHeapBits target
            let mutable actualArgs =
                if isArrayValue argsArray then normalizeHeapBits argsArray
                else emptyArray()
            let mutable actualNewTarget =
                if newTarget = int64 jsUndefined then actualTarget
                else normalizeHeapBits newTarget

            let mutable guard = 0L
            while guard < 16L && isBoundFunction actualTarget do
                let boundFn = actualTarget
                let innerTarget = boundTarget boundFn
                actualArgs <- concatArrays (boundArgs boundFn) actualArgs
                if actualNewTarget = boundFn then
                    actualNewTarget <- innerTarget
                actualTarget <- innerTarget
                guard <- guard + 1L

            let prototypeName = int64 (Str.literal "prototype")
            let proto = obj_get_by_name actualNewTarget prototypeName
            let thisObj =
                if isObjectLike proto then
                    obj_create proto
                else
                    obj_create_default 0L
            let result = callIndirect3 fnApplyAddr actualTarget thisObj actualArgs
            if isObjectLike result then result else thisObj
    @>
    defineBuiltin "js_construct_apply" quot.Raw

let createReflectConstructBuiltin () : Builtin =
    let target = Js.IR.Ident.gen "target"
    let argsArray = Js.IR.Ident.gen "argsArray"
    let newTarget = Js.IR.Ident.gen "newTarget"
    {
        Name = "reflect_construct"
        Parameters = [ "target"; "argsArray"; "newTarget" ]
        Body = HL.Builtin("js_construct_apply", [ HL.Var target; HL.Var argsArray; HL.Var newTarget ])
        Mode = None
    }

let createJsInstanceOfBuiltin (ctxAddr: int64) : Builtin =
    let protoNameHash = hashPropertyName "__proto__"
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let flagsFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("Flags"))
    let maxPB = int64 MaxPropsPerBlock
    let arrayProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ArrayProtoAddr"))
    let functionProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("FunctionProtoAddr"))
    let regexpProtoOffset = int64 (Marshal.OffsetOf<RuntimeContext>("RegExpProtoAddr"))
    let propertyLookupFoundOffset = int64 (Marshal.OffsetOf<RuntimeContext>("PropertyLookupFound"))
    let quot = <@
        fun (obj: int64) (ctor: int64) ->
            if obj = 0L || ctor = 0L || obj = int64 jsNull || obj = int64 jsUndefined || ctor = int64 jsNull || ctor = int64 jsUndefined then
                int64 jsFalse
            elif (obj &&& 7L) <> 0L || (ctor &&& 7L) <> 0L then
                int64 jsFalse
            else
                let normalizeHeapBits (bits: int64) =
                    if bits = 0L || (bits &&& 7L) <> 0L then
                        bits
                    else
                        let mutable live = bits
                        let mutable abs = toAbsolute (int32 live)
                        let mutable tag = load8i abs
                        while tag = 7L do
                            live <- int64 (load32i(abs + 4L))
                            abs <- toAbsolute (int32 live)
                            tag <- load8i abs
                        live
                let canHavePrototype (bits: int64) =
                    let live = normalizeHeapBits bits
                    if live = 0L || live = int64 jsNull || live = int64 jsUndefined || (live &&& 7L) <> 0L then
                        false
                    else
                        let abs = toAbsolute (int32 live)
                        let tag = load8i abs
                        tag = 2L || tag = 3L || tag = 4L || tag = 5L || tag = 6L
                let extend32 (raw: int64) =
                    if (raw &&& 0x80000000L) <> 0L then raw ||| 0xFFFFFFFF00000000L else raw
                let shapePrototypeSlot (abs: int64) =
                    let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                    let shapeId = int64 (load32i(abs + 4L))
                    let descHdr = shapeTableBase + (shapeId >>> 8) * shapeDescSize
                    let flags = int64 (load32i(descHdr + flagsFieldOffset))
                    if (flags &&& 1L) = 0L then
                        int64 jsUndefined
                    else
                        let objHdr = JsObject.header abs
                        let propsRef = int64 (JsObject.propsRef objHdr)
                        let readProtoSlot (slotIndex: int64) =
                            if propsRef <> 0L && (propsRef &&& 7L) = 0L then
                                let slot = JsObject.slotPtr objHdr slotIndex
                                extend32 (int64 ((slot .*-> fun s -> s.Value) |> deref))
                            else
                                int64 jsUndefined
                        let propCount = int64 (load32i descHdr)
                        let mutable found = 0L
                        let mutable foundValue = int64 jsUndefined
                        let mutable blk = descHdr
                        let mutable bj = 0L
                        let mutable pi = 0L
                        while pi < propCount && found = 0L do
                            if bj >= maxPB then
                                blk <- load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                                bj <- 0L
                            let pd = blk + shapeHeaderSize + bj * propDescSize
                            if load64i pd = protoNameHash then
                                let rawSI = int64 (load32i(pd + 8L))
                                let si = rawSI &&& 0xFFFFL
                                foundValue <- readProtoSlot si
                                found <- 1L
                            bj <- bj + 1L
                            pi <- pi + 1L
                        if found <> 0L then
                            foundValue
                        else
                            readProtoSlot 0L
                let getPrototypeOfHeapObject (bits: int64) =
                    let live = normalizeHeapBits bits
                    if live = 0L || live = int64 jsNull || live = int64 jsUndefined || (live &&& 7L) <> 0L then
                        int64 jsUndefined
                    else
                        let abs = toAbsolute (int32 live)
                        let tag = load8i abs
                        if tag = 7L then
                            int64 jsUndefined
                        elif tag = 4L then
                            load64i(ctxAddr + arrayProtoOffset)
                        elif tag = 6L then
                            load64i(ctxAddr + regexpProtoOffset)
                        elif tag = 3L then
                            let chainResult = objGetFunctionCompanionByHash live protoNameHash 0L
                            if load64i(ctxAddr + propertyLookupFoundOffset) <> 0L then
                                normalizeHeapBits chainResult
                            else
                                load64i(ctxAddr + functionProtoOffset)
                        elif tag = 2L || tag = 5L then
                            normalizeHeapBits (shapePrototypeSlot abs)
                        else
                            int64 jsUndefined
                let getConstructorPrototype (bits: int64) =
                    let live = normalizeHeapBits bits
                    if live = 0L || live = int64 jsNull || live = int64 jsUndefined || (live &&& 7L) <> 0L then
                        int64 jsUndefined
                    else
                        let abs = toAbsolute (int32 live)
                        let tag = load8i abs
                        if tag = 3L then
                            normalizeHeapBits (objGetFunctionPrototype live)
                        else
                            int64 jsUndefined
                if not (canHavePrototype obj) then
                    int64 jsFalse
                else
                    let targetProto = getConstructorPrototype ctor
                    if not (canHavePrototype targetProto) then
                        int64 jsFalse
                    else
                        let mutable current = normalizeHeapBits obj
                        let mutable found = 0L
                        while found = 0L && current <> 0L && current <> int64 jsNull && current <> int64 jsUndefined && (current &&& 7L) = 0L do
                            current <- getPrototypeOfHeapObject current
                            if current = targetProto then
                                found <- 1L
                        if found <> 0L then int64 jsTrue else int64 jsFalse
    @>
    defineBuiltin "js_instanceof" quot.Raw

/// Invalidate the validity cell for an object's current shape
/// Called before writing to a prototype object so IC-cached proto values are invalidated
/// Parameters: obj (compressed pointer)
/// Returns: 0 (dummy)
let createInvalidateValidityCellBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let validityCellIdxFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("ValidityCellIdx"))
    let validityCellBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ValidityCellBase"))
    let shapeDescSize = int64 ShapeDescriptorSize

    let quot = <@
        fun (obj: int64) ->
            let ptr = obj + QMarkers.heapBase()
            let shapeIdRaw = int64 (load32i(ptr + 4L))
            let tableIndex = shapeIdRaw >>> 8
            let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
            let descAddr = shapeTableBase + tableIndex * shapeDescSize
            let cellIdx = int64 (load32i(descAddr + validityCellIdxFieldOffset))
            if cellIdx > 0L then
                let vcBase = load64i(ctxAddr + validityCellBaseOffset)
                store32i(vcBase + cellIdx) 0 |> ignore
                0L
            else
                0L
    @>
    defineBuiltin "invalidate_validity_cell" quot.Raw

/// QuoteLang heap-facing helper builtins. These are the narrow engine-side
/// operations behind JsHeap; managed code does not call into JS heap layout.
let createObjAllocDefaultBuiltin () : Builtin =
    let quot = <@
        fun (_capacityHint: int64) ->
            obj_create_default 0L
    @>
    defineBuiltin "obj_alloc_default" quot.Raw

let createObjDefineOwnDataByNameBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let validityCellBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ValidityCellBase"))
    let globalThisOffset = int64 (Marshal.OffsetOf<RuntimeContext>("GlobalThis"))
    let accessorSetterFnOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterFn"))
    let accessorSetterThisObjOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterThisObj"))
    let accessorSetterValueOffset = int64 (Marshal.OffsetOf<RuntimeContext>("AccessorSetterValue"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameSymbolOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameSymbol"))
    let nameTableBaseOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NameTableBase"))
    let nameTableCountOffset = int64 (Marshal.OffsetOf<RuntimeContext>("NameTableCount"))
    let currentNameSymbolOffset = int64 (Marshal.OffsetOf<RuntimeContext>("CurrentNameSymbol"))
    let nameEntrySize = int64 NameSymbols.EntrySize
    let nameEntryStringBitsOffset = int64 NameSymbols.StringBitsOffset
    let quot = <@
        fun (obj: int64) (nameStr: int64) (value: int64) ->
            if obj = 0L || (obj &&& 7L) <> 0L then
                value
            else
                let mutable rawAbsPtr = obj + QMarkers.heapBase()
                let mutable headerTag = int64 (load32i rawAbsPtr) &&& 0xFFL
                while headerTag = 7L do
                    let fwd = int64 (load32i(rawAbsPtr + 4L))
                    rawAbsPtr <- fwd + QMarkers.heapBase()
                    headerTag <- int64 (load32i rawAbsPtr) &&& 0xFFL
                let mutable liveObjOff = rawAbsPtr - QMarkers.heapBase()
                let mutable currentGlobalLiveOff = int64 (load32i(ctxAddr + globalThisOffset))
                if currentGlobalLiveOff <> 0L && (currentGlobalLiveOff &&& 7L) = 0L then
                    let mutable globalAbs = currentGlobalLiveOff + QMarkers.heapBase()
                    let mutable globalTag = int64 (load32i globalAbs) &&& 0xFFL
                    while globalTag = 7L do
                        currentGlobalLiveOff <- int64 (load32i(globalAbs + 4L))
                        globalAbs <- currentGlobalLiveOff + QMarkers.heapBase()
                        globalTag <- int64 (load32i globalAbs) &&& 0xFFL
                    store32i(ctxAddr + globalThisOffset) (int32 currentGlobalLiveOff) |> ignore
                let isGlobalThis =
                    currentGlobalLiveOff <> 0L &&
                    (currentGlobalLiveOff &&& 7L) = 0L &&
                    liveObjOff = currentGlobalLiveOff
                if headerTag = 3L then
                    store64i(ctxAddr + accessorSetterFnOffset) nameStr |> ignore
                    store64i(ctxAddr + accessorSetterThisObjOffset) liveObjOff |> ignore
                    store64i(ctxAddr + accessorSetterValueOffset) value |> ignore
                    let mutable companionRaw = int64 (load32i(rawAbsPtr + 8L))
                    let mutable companionOff = 0L
                    if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then
                        let mutable companionAbs = companionRaw + QMarkers.heapBase()
                        let mutable companionTag = int64 (load32i companionAbs) &&& 0xFFL
                        while companionTag = 7L do
                            companionRaw <- int64 (load32i(companionAbs + 4L))
                            companionAbs <- companionRaw + QMarkers.heapBase()
                            companionTag <- int64 (load32i companionAbs) &&& 0xFFL
                        if companionTag = 2L then
                            companionOff <- companionRaw
                            if companionOff <> int64 (load32i(rawAbsPtr + 8L)) then
                                store32i(rawAbsPtr + 8L) (int32 companionOff) |> ignore
                    if companionOff = 0L then
                        let companionObj = obj_create 2L
                        if companionObj <> 0L && (companionObj &&& 7L) = 0L then
                            let liveFn = load64i(ctxAddr + accessorSetterThisObjOffset)
                            let mutable liveFnAbs = liveFn + QMarkers.heapBase()
                            let mutable liveFnTag = int64 (load32i liveFnAbs) &&& 0xFFL
                            while liveFnTag = 7L do
                                let fwd = int64 (load32i(liveFnAbs + 4L))
                                liveFnAbs <- fwd + QMarkers.heapBase()
                                liveFnTag <- int64 (load32i liveFnAbs) &&& 0xFFL
                            store32i(liveFnAbs + 8L) (int32 companionObj) |> ignore
                            companionOff <- companionObj
                    if companionOff <> 0L && (companionOff &&& 7L) = 0L then
                        liveObjOff <- companionOff
                        rawAbsPtr <- companionOff + QMarkers.heapBase()
                        headerTag <- int64 (load32i rawAbsPtr) &&& 0xFFL
                        while headerTag = 7L do
                            let fwd = int64 (load32i(rawAbsPtr + 4L))
                            rawAbsPtr <- fwd + QMarkers.heapBase()
                            liveObjOff <- rawAbsPtr - QMarkers.heapBase()
                            headerTag <- int64 (load32i rawAbsPtr) &&& 0xFFL
                if headerTag <> 2L && headerTag <> 5L then
                    value
                else
                let s = Str.open_ (int32 nameStr)
                let strLen = Str.length s
                let mutable hashI = 0L
                let mutable hash = ~~~0x340d631b7bdddcdaL
                while hashI < strLen do
                    hash <- (hash ^^^ (Str.get s hashI)) * 0x100000001b3L
                    hashI <- hashI + 1L
                let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                let nameTableBase = load64i(ctxAddr + nameTableBaseOffset)
                let activeNameSymbol = load64i(ctxAddr + currentNameSymbolOffset)
                let activeNameSymbolMatchesName =
                    activeNameSymbol > 0L &&
                    activeNameSymbol < load64i(ctxAddr + nameTableCountOffset) &&
                    nameTableBase <> 0L &&
                    int64 (load32i(nameTableBase + activeNameSymbol * nameEntrySize + nameEntryStringBitsOffset)) = nameStr
                let curShapeId = int64 (load32i(rawAbsPtr + 4L))
                let curDescAddr = shapeTableBase + ((curShapeId >>> 8) * shapeDescSize)
                let curDescHdr = Shape.header curDescAddr
                let curPropCount = int64 (load32i curDescAddr)
                let rec scanExisting (blk: Ptr<NativeShapeHeader>) (bj: int64) (j: int64) : int64 =
                    if j < curPropCount then
                        if bj >= int64 Sizes.ShapePropsPerBlock then
                            let nextBlk = Shape.nextBlockPtr blk |> deref |> Shape.header
                            scanExisting nextBlk 0L j
                        else
                            let desc = Shape.propPtr blk bj
                            let h = ShapeProp.nameHashPtr desc |> deref
                            let descAddr = raw blk + shapeHeaderSize + bj * propDescSize
                            if h = hash then
                                let rawSI = int64 (ShapeProp.slotIndexPtr desc |> deref)
                                let si = rawSI &&& 0xFFFFL
                                store32i (int64 (load32i(rawAbsPtr + 8L)) + QMarkers.heapBase() + 4L + si * 4L) (int32 value) |> ignore
                                let cellIdx = int64 (Shape.validityCellIdxPtr curDescHdr |> deref)
                                if cellIdx > 0L then
                                    let vcBase = load64i(ctxAddr + validityCellBaseOffset)
                                    store32i(vcBase + cellIdx) 0 |> ignore
                                value
                            else scanExisting blk (bj + 1L) (j + 1L)
                    else -1L
                let existing = scanExisting curDescHdr 0L 0L
                let written =
                    if existing >= 0L then existing
                    else
                        let cachedWrite = objSetNamedObjectPropCachedChild liveObjOff nameStr value
                        if cachedWrite >= 0L then
                            cachedWrite
                        else
                            objSetNamedObjectPropNewShape liveObjOff nameStr value
                written
    @>
    defineBuiltin "obj_define_own_data_by_name" quot.Raw

let createGlobalSetByValBuiltin (ctxAddr: int64) : Builtin =
    let globalThisOffset = int64 (Marshal.OffsetOf<RuntimeContext>("GlobalThis"))
    let quot = <@
        fun (nameOrKey: int64) (value: int64) ->
            let mutable globalThis = int64 (load32i(ctxAddr + globalThisOffset))
            if globalThis = 0L then
                value
            else
                let mutable globalAbs = globalThis + QMarkers.heapBase()
                let mutable globalTag = int64 (load32i globalAbs) &&& 0xFFL
                while globalTag = 7L do
                    globalThis <- int64 (load32i(globalAbs + 4L))
                    globalAbs <- globalThis + QMarkers.heapBase()
                    globalTag <- int64 (load32i globalAbs) &&& 0xFFL
                store32i(ctxAddr + globalThisOffset) (int32 globalThis) |> ignore
                objSetNamedObjectProp globalThis nameOrKey value
    @>
    defineBuiltin "global_set_by_val" quot.Raw

let createJsValueKindBuiltin () : Builtin =
    let quot = <@
        fun (value: int64) ->
            let tag = value &&& 7L
            if value = 0L || value = int64 jsUndefined then
                0L
            elif tag = 1L then
                4L
            elif value = int64 jsNull then
                1L
            elif value = int64 jsFalse then
                2L
            elif value = int64 jsTrue then
                3L
            elif tag = 0L && value <> 0L then
                let mutable abs = value + QMarkers.heapBase()
                let mutable heapTag = int64 (load32i abs) &&& 0xFFL
                while heapTag = 7L do
                    let fwd = int64 (load32i(abs + 4L))
                    abs <- fwd + QMarkers.heapBase()
                    heapTag <- int64 (load32i abs) &&& 0xFFL
                if heapTag = 0L then 4L
                elif heapTag = 1L then 5L
                elif heapTag = 4L then 6L
                elif heapTag = 2L then 7L
                elif heapTag = 3L then 8L
                else 9L
            else
                9L
    @>
    defineBuiltin "js_value_kind" quot.Raw

let createJsStringLengthValueBuiltin () : Builtin =
    let quot = <@
        fun (value: int64) ->
            if (value &&& 7L) = 0L && value <> 0L then
                let mutable abs = value + QMarkers.heapBase()
                let mutable heapTag = int64 (load32i abs) &&& 0xFFL
                while heapTag = 7L do
                    let fwd = int64 (load32i(abs + 4L))
                    abs <- fwd + QMarkers.heapBase()
                    heapTag <- int64 (load32i abs) &&& 0xFFL
                if heapTag = 1L then
                    int64 (load32i abs) >>> 8
                else
                    0L
            else
                0L
    @>
    defineBuiltin "js_string_length_value" quot.Raw

let createJsStringCharCodeAtBuiltin () : Builtin =
    let quot = <@
        fun (value: int64) (index: int64) ->
            if (value &&& 7L) = 0L && value <> 0L then
                let mutable abs = value + QMarkers.heapBase()
                let mutable heapTag = int64 (load32i abs) &&& 0xFFL
                while heapTag = 7L do
                    let fwd = int64 (load32i(abs + 4L))
                    abs <- fwd + QMarkers.heapBase()
                    heapTag <- int64 (load32i abs) &&& 0xFFL
                let len = int64 (load32i abs) >>> 8
                if heapTag = 1L && index >= 0L && index < len then
                    load16i(abs + 4L + index * 2L)
                else
                    0L
            else
                0L
    @>
    defineBuiltin "js_string_char_code_at" quot.Raw

let createJsArrayLengthValueBuiltin () : Builtin =
    let quot = <@
        fun (arrayValue: int64) ->
            let lenSmi = arr_len_smi arrayValue
            if (lenSmi &&& 7L) = 1L then lenSmi >>> 3
            else 0L
    @>
    defineBuiltin "js_array_length_value" quot.Raw

let createJsArrayGetIndexBuiltin () : Builtin =
    let quot = <@
        fun (arrayValue: int64) (index: int64) ->
            if index >= 0L && index <= 0x0FFFFFFFL then
                arr_get_index arrayValue index
            else
                int64 jsUndefined
    @>
    defineBuiltin "js_array_get_index" quot.Raw

let createJsObjectOwnValueByKeyBuiltin (ctxAddr: int64) : Builtin =
    let shapeTableOffset = int64 (Marshal.OffsetOf<RuntimeContext>("ShapeTableBase"))
    let propCountFieldOffset = int64 (Marshal.OffsetOf<ShapeHeader>("PropCount"))
    let shapeDescSize = int64 ShapeDescriptorSize
    let shapeHeaderSize = int64 (Marshal.SizeOf<ShapeHeader>())
    let propDescSize = int64 (Marshal.SizeOf<PropDescriptor>())
    let descNameHashOffset = int64 (Marshal.OffsetOf<PropDescriptor>("NameHash"))
    let descSlotIndexOffset = int64 (Marshal.OffsetOf<PropDescriptor>("SlotIndex"))
    let maxPB = int64 MaxPropsPerBlock

    let quot = <@
        fun (obj: int64) (key: int64) ->
            let normalizeHeapBits (bits: int64) =
                if bits = 0L || (bits &&& 7L) <> 0L then bits
                else
                    let mutable abs = bits + QMarkers.heapBase()
                    let mutable tag = int64 (load32i abs) &&& 0xFFL
                    let mutable live = bits
                    while tag = 7L do
                        live <- int64 (load32i(abs + 4L))
                        abs <- live + QMarkers.heapBase()
                        tag <- int64 (load32i abs) &&& 0xFFL
                    live

            let liveKey = normalizeHeapBits key
            if (obj &&& 7L) = 0L && obj <> 0L && (liveKey &&& 7L) = 0L && liveKey <> 0L then
                let mutable keyAbs = liveKey + QMarkers.heapBase()
                let mutable keyTag = int64 (load32i keyAbs) &&& 0xFFL
                while keyTag = 7L do
                    let fwdK = int64 (load32i(keyAbs + 4L))
                    keyAbs <- fwdK + QMarkers.heapBase()
                    keyTag <- int64 (load32i keyAbs) &&& 0xFFL

                if keyTag = 1L then
                    let keyStr = keyAbs - QMarkers.heapBase()
                    let s = Str.open_ (int32 keyStr)
                    let len = Str.length s
                    let mutable hash = ~~~0x340d631b7bdddcdaL
                    let mutable hi = 0L
                    while hi < len do
                        hash <- (hash ^^^ (Str.get s hi)) * 0x100000001b3L
                        hi <- hi + 1L

                    let mutable absObj = obj + QMarkers.heapBase()
                    let mutable objTag = int64 (load32i absObj) &&& 0xFFL
                    while objTag = 7L do
                        let fwdO = int64 (load32i(absObj + 4L))
                        absObj <- fwdO + QMarkers.heapBase()
                        objTag <- int64 (load32i absObj) &&& 0xFFL

                    if objTag = 4L then
                        obj_get_by_name (absObj - QMarkers.heapBase()) keyStr
                    elif objTag = 2L then
                        let shapeId = int64 (load32i(absObj + 4L))
                        let shapeTableBase = load64i(ctxAddr + shapeTableOffset)
                        let descHdr = shapeTableBase + (shapeId >>> 8) * shapeDescSize
                        let propCount = int64 (load32i(descHdr + propCountFieldOffset))
                        let mutable blk = descHdr
                        let mutable bj = 0L
                        let mutable i = 0L
                        let mutable found = int64 jsUndefined
                        let mutable foundFlag = 0L
                        while i < propCount && foundFlag = 0L do
                            if bj >= maxPB then
                                blk <- load64i(blk + shapeHeaderSize + maxPB * propDescSize)
                                bj <- 0L
                            let desc = blk + shapeHeaderSize + bj * propDescSize
                            if load64i(desc + descNameHashOffset) = hash then
                                let rawSlot = int64 (load32i(desc + descSlotIndexOffset))
                                let slotIdx = rawSlot &&& 0xFFFFL
                                let rawFlags = (rawSlot >>> 16) &&& 0xFFL
                                let hasAccessor =
                                    (rawFlags &&& 0x80L) <> 0L && (rawFlags &&& 0x18L) <> 0L
                                let slotVal = int64 (load32i(int64 (load32i(absObj + 8L)) + QMarkers.heapBase() + 4L + slotIdx * 4L))
                                if slotVal <> 7L || hasAccessor then
                                    found <- slotVal
                                    foundFlag <- 1L
                                else
                                    i <- propCount
                            bj <- bj + 1L
                            i <- i + 1L
                        if foundFlag = 0L then
                            // Shape miss: the key may live in the per-object dynamic map
                            // (computed o[expr] writes). Used by JSON.stringify /
                            // Object.values / Object.entries value lookups.
                            objDynMapGet (absObj - QMarkers.heapBase()) keyStr
                        else
                            found
                    elif objTag = 3L then
                        let companionRaw = int64 (load32i(absObj + 8L))
                        if (companionRaw &&& 7L) = 0L && companionRaw <> 0L then
                            obj_get_by_name companionRaw keyStr
                        else
                            int64 jsUndefined
                    else
                        int64 jsUndefined
                else
                    int64 jsUndefined
            else
                int64 jsUndefined
    @>
    defineBuiltin "js_object_own_value_by_key" quot.Raw
