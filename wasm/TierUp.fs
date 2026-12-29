/// Wasm tier-up contract shared by the baseline emitter, the checked
/// (CPS) compiler and the managed runtime.
///
/// The tier table is a single native array owned by one `CompiledCode` and
/// shared by every instance of that code: publication is a property of the
/// code, not of one instance's globals or memory. Each module function and
/// each validated loop site owns one fixed 4-word record:
///
///   word 0  countdown   threshold remaining; -1 means attempted/terminal
///   word 1  entry       published optimized entry (0 = none)
///   word 2  key         diagnostic identity (function index or packed loop)
///   word 3  enterCount  native entries through the published entry
///
/// Function records occupy indices 0 .. N-1 and loop records N .. N+S-1,
/// where the loop ordinal is the index into `Validation.loopSites` pre-order.
/// Published writes and reads are aligned 64-bit accesses; a value is either
/// the baseline absence (0) or one complete entry pointer.
///
/// Nothing here is serialized into a prepared artifact: cold artifacts are
/// pure baseline by construction and carry no hook bytes.
module WasmEngine.TierUp

open System

/// Native context fields. These alias the literals in
/// `WasmEngine.ToIR.InstanceLayout` (whose `PrefixSize` is 112), so the
/// emitter and the runtime cannot drift.
[<Literal>]
let HotOffset = WasmEngine.ToIR.InstanceLayout.HotOffset
[<Literal>]
let HotHookOffset = WasmEngine.ToIR.InstanceLayout.HotHookOffset

[<Literal>]
let RecordWords = 4
[<Literal>]
let CountdownWord = 0
[<Literal>]
let EntryWord = 1
[<Literal>]
let KeyWord = 2
[<Literal>]
let EnterWord = 3

/// Compile-time and runtime selection for one freshly compiled baseline module.
type HotOptions =
    { HotCall: bool
      HotBackedge: bool
      CallThreshold: int
      BackedgeThreshold: int }
    static member Disabled =
        { HotCall = false
          HotBackedge = false
          CallThreshold = 0
          BackedgeThreshold = 0 }
    member options.Enabled = options.HotCall || options.HotBackedge
    member options.CallEnabled = options.HotCall && options.CallThreshold > 0
    member options.BackedgeEnabled = options.HotBackedge && options.BackedgeThreshold > 0

/// Unset, empty and "0" disable one mechanism. A negative or non-numeric
/// value is a configuration error, never a silent fallback.
let private threshold name value =
    match value with
    | null | "" -> 0
    | text ->
        match Int32.TryParse text with
        | true, 0 -> 0
        | true, value when value > 0 -> value
        | _ -> invalidOp (sprintf "Unsupported %s value '%s' (expected a non-negative integer)" name text)

// Explicit thresholds select exactly those mechanisms, so call-only and
// loop-only runs remain independent controls. Unforced pages use both.
let readOptions automatic =
    let calls = Environment.GetEnvironmentVariable "WASM_HOT_CALL"
    let loops = Environment.GetEnvironmentVariable "WASM_HOT_BACKEDGE"
    let call, backedge =
        if automatic && isNull calls && isNull loops then 2000, 20000
        else threshold "WASM_HOT_CALL" calls, threshold "WASM_HOT_BACKEDGE" loops
    { HotCall = call > 0
      HotBackedge = backedge > 0
      CallThreshold = call
      BackedgeThreshold = backedge }

/// Word index of the record for module function `functionIndex`.
let functionRecordWord (functionIndex: int) = RecordWords * functionIndex

/// Word index of the record for module-global loop ordinal `ordinal`.
let loopRecordWord (functionCount: int) (ordinal: int) = RecordWords * (functionCount + ordinal)

/// Words in the tier table (one record per function and per loop).
let tableWords (functionCount: int) (loopCount: int) = RecordWords * (functionCount + loopCount)

let tableBytes (functionCount: int) (loopCount: int) = tableWords functionCount loopCount * 8

/// Bound on one speculative CPS compilation. A bigger function leaves the
/// baseline body untouched; this keeps one hook call from running a large
/// optimizing compile on a document thread.
[<Literal>]
let MaxSpeculativeWork = 512

let internal canPromote work = work > 0 && work <= MaxSpeculativeWork
