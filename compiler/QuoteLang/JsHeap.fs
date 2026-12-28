/// Opaque QuoteLang API for interacting with JS heap values.
///
/// Runtime code should use this module instead of inspecting JS tags or heap
/// layout directly. The functions are markers: their bodies are never executed
/// by managed code. QuoteLang lowering maps them to JIT runtime operations.
module Js.QuoteLang.JsHeap

[<Struct>]
type Value = private Value of int64

[<Struct>]
type Name = private Name of int64

module ValueKind =
    let undefined = 0L
    let null_ = 1L
    let false_ = 2L
    let true_ = 3L
    let number = 4L
    let string = 5L
    let array = 6L
    let object = 7L
    let function_ = 8L
    let other = 9L
    let bigint = 10L

/// A `Name` is an opaque property-name handle. Runtime code must pass names
/// through these handles so the lowering path can use the shape name-symbol
/// machinery instead of treating property keys as ordinary strings.
let undefined () : Value = failwith "QuoteLang marker"
let null_ () : Value = failwith "QuoteLang marker"
let bool (_value: bool) : Value = failwith "QuoteLang marker"
let int (_value: int64) : Value = failwith "QuoteLang marker"
/// Converts IEEE754 float64 bits to a JS number, using an immediate when it fits.
let numberFromFloat64Bits (_bits: int64) : Value = failwith "QuoteLang marker"
let isSmi (_value: Value) : bool = failwith "QuoteLang marker"
let intValue (_value: Value) : int64 = failwith "QuoteLang marker"
/// Coerces to Number and returns explicit IEEE754 float64 bits.
let float64Bits (_value: Value) : int64 = failwith "QuoteLang marker"

/// Primitive integer operations. Only BigInt(number), not ToBigInt, permits an
/// integral Number; the runtime performs that step before calling bi_from_float.
[<Js.QuoteLang.QuoteLang.QuoteBuiltin>]
let coerce_toPrimitive (_value: Value) (_hint: int64) : Value = failwith "QuoteLang marker"
[<Js.QuoteLang.QuoteLang.QuoteBuiltin>]
let bi_from_float (_bits: int64) : Value = failwith "QuoteLang marker"
[<Js.QuoteLang.QuoteLang.QuoteBuiltin>]
let bi_from_i64 (_bits: int64) : Value = failwith "QuoteLang marker"
[<Js.QuoteLang.QuoteLang.QuoteBuiltin>]
let js_bigint_from_string (_text: Value) : Value = failwith "QuoteLang marker"
[<Js.QuoteLang.QuoteLang.QuoteBuiltin>]
let bi_string (_value: Value) (_radix: int64) : Value = failwith "QuoteLang marker"
[<Js.QuoteLang.QuoteLang.QuoteBuiltin>]
let bi_float_bits (_value: Value) : int64 = failwith "QuoteLang marker"
/// 0 = extensible, 1 = not extensible, 2 = an array whose elements are sealed, 3 = an
/// array whose elements are frozen (Object.preventExtensions / seal / freeze).
[<Js.QuoteLang.QuoteLang.QuoteBuiltin>]
let obj_integrity_level (_value: Value) : int64 = failwith "QuoteLang marker"
/// Tagged property flags, or Smi -1 for a missing own property. No Proxy traps.
[<Js.QuoteLang.QuoteLang.QuoteBuiltin>]
let obj_get_prop_flags (_obj: Value) (_key: Value) : Value = failwith "QuoteLang marker"
[<Js.QuoteLang.QuoteLang.QuoteBuiltin>]
let js_typed_array_length (_view: Value) : Value = failwith "QuoteLang marker"
[<Js.QuoteLang.QuoteLang.QuoteBuiltin>]
let js_typed_array_byte_length (_view: Value) : Value = failwith "QuoteLang marker"
[<Js.QuoteLang.QuoteLang.QuoteBuiltin>]
let js_dataview_byte_length (_view: Value) : Value = failwith "QuoteLang marker"
[<Js.QuoteLang.QuoteLang.QuoteBuiltin>]
let js_view_length_mode (_view: Value) : Value = failwith "QuoteLang marker"
[<Js.QuoteLang.QuoteLang.QuoteBuiltin>]
let js_array_buffer_byte_length (_buffer: Value) : Value = failwith "QuoteLang marker"
[<Js.QuoteLang.QuoteLang.QuoteBuiltin>]
let js_array_buffer_change (_buffer: Value) (_length: Value) (_prototype: Value) (_fixed: Value) : Value = failwith "QuoteLang marker"
[<Js.QuoteLang.QuoteLang.QuoteBuiltin>]
let bi_truncate (_value: Value) (_width: int64) (_signed: bool) : Value = failwith "QuoteLang marker"

let nameLiteral (_name: string) : Name = failwith "QuoteLang marker"
let stringLiteral (_value: string) : Value = failwith "QuoteLang marker"
let functionValue ([<Js.QuoteLang.QuoteLang.JsCallable>] _function: 'fn) (_name: Name) : Value = failwith "QuoteLang marker"
/// A runtime closure has [[Call]] only unless declared as a constructor.
let constructorValue ([<Js.QuoteLang.QuoteLang.JsCallable>] _function: 'fn) (_name: Name) : Value = failwith "QuoteLang marker"
/// Runtime installers linking an existing closure to an interface or callable class.
let setConstructor (_function: Value) (_enabled: bool) : Value = failwith "QuoteLang marker"
/// IsConstructor follows bound functions and proxies without observable property reads.
let isConstructor (_value: Value) : bool = failwith "QuoteLang marker"
let toString (_value: Value) : Value = failwith "QuoteLang marker"
/// The property key string of a symbol: "@@N" for a well-known symbol immediate,
/// "@@s<id>" for a heap symbol (builtin `symbol_to_key`); a string is passed through.
let symbolKey (_symbol: Value) : Value = failwith "QuoteLang marker"
let objectToStringTag (_value: Value) : Value = failwith "QuoteLang marker"
let concat (_left: Value) (_right: Value) : Value = failwith "QuoteLang marker"
let arrayJoinFast (_array: Value) (_separator: Value) : Value = failwith "QuoteLang marker"
let base64EncodeLatin1 (_value: Value) : Value = failwith "QuoteLang marker"
let base64DecodeLatin1 (_value: Value) : Value = failwith "QuoteLang marker"
let strictEquals (_left: Value) (_right: Value) : Value = failwith "QuoteLang marker"
let sameValue (_left: Value) (_right: Value) : Value = failwith "QuoteLang marker"
let kind (_value: Value) : int64 = failwith "QuoteLang marker"
let stringLength (_value: Value) : int64 = failwith "QuoteLang marker"
/// Collates two already-coerced strings using the runtime's default locale.
let stringCollate (_left: Value) (_right: Value) : int64 = failwith "QuoteLang marker"
/// Validate a locale tag and map UTF-16 case through the host's Unicode data.
let localeTagIsValid (_locale: Value) : int64 = failwith "QuoteLang marker"
/// An undefined destination queries the output length. A supplied string receives the result.
let stringLocaleUpper (_source: Value) (_locale: Value) (_destination: Value) : int64 = failwith "QuoteLang marker"
let stringLocaleLower (_source: Value) (_locale: Value) (_destination: Value) : int64 = failwith "QuoteLang marker"
/// Allocate a string whose UTF-16 payload the caller fills before any JS code can read it.
let stringAllocate (_length: int64) : Value = failwith "QuoteLang marker"
let stringCharCodeAt (_value: Value) (_index: int64) : int64 = failwith "QuoteLang marker"
let stringSlice (_value: Value) (_start: int64) (_length: int64) : Value = failwith "QuoteLang marker"
let stringFromCodeUnit (_codeUnit: int64) : Value = failwith "QuoteLang marker"
/// Check UTF-16 (boolean result), or replace unpaired surrogates (string result).
[<Js.QuoteLang.QuoteLang.QuoteBuiltin>]
let str_well_formed (_source: Value) (_repair: Value) : Value = failwith "QuoteLang marker"
[<Js.QuoteLang.QuoteLang.QuoteBuiltin>]
let method_str_codePointAt (_source: Value) (_index: Value) : Value = failwith "QuoteLang marker"
/// `count` code units of `fill` repeated and cut off, in one allocation (builtin `str_repeat_fill`).
/// `fill` must not be empty and `count` must be a valid string length.
let stringRepeatFill (_fill: Value) (_count: int64) : Value = failwith "QuoteLang marker"
/// The string with ASCII a-z mapped to A-Z (builtin `method_str_toUpperCase`), in one allocation.
let stringAsciiUpper (_value: Value) : Value = failwith "QuoteLang marker"
/// The string with ASCII A-Z mapped to a-z (builtin `method_str_toLowerCase`), in one allocation.
let stringAsciiLower (_value: Value) : Value = failwith "QuoteLang marker"
let isRegex (_value: Value) : Value = failwith "QuoteLang marker"
let regexCompile (_source: Value) (_flags: Value) : Value = failwith "QuoteLang marker"
let regexIsGlobal (_value: Value) : Value = failwith "QuoteLang marker"
let regexGetLastIndex (_value: Value) : Value = failwith "QuoteLang marker"
let regexSetLastIndex (_value: Value) (_index: Value) : Value = failwith "QuoteLang marker"
let regexGetSource (_value: Value) : Value = failwith "QuoteLang marker"
let regexGetFlagsBits (_value: Value) : Value = failwith "QuoteLang marker"
let regexExecFrom (_regex: Value) (_str: Value) (_start: Value) : Value = failwith "QuoteLang marker"
let regexExecForSplit (_regex: Value) (_str: Value) (_start: Value) : Value = failwith "QuoteLang marker"
/// Code-unit index from the most recent successful regexExecFrom, before any JS callback.
[<Js.QuoteLang.QuoteLang.QuoteBuiltin>]
let regex_exec_index () : int64 = failwith "QuoteLang marker"
[<Js.QuoteLang.QuoteLang.QuoteBuiltin>]
let regex_legacy_capture (_group: int64) : Value = failwith "QuoteLang marker"
let regexTest (_regex: Value) (_str: Value) : Value = failwith "QuoteLang marker"
let strSearchRegex (_str: Value) (_regex: Value) : Value = failwith "QuoteLang marker"
let strMatchRegex (_str: Value) (_regex: Value) : Value = failwith "QuoteLang marker"
let parseIntValue (_value: Value) : Value = failwith "QuoteLang marker"
let parseIntRadixValue (_value: Value) (_radix: Value) : Value = failwith "QuoteLang marker"
let numberToStringRadix (_value: Value) (_radix: Value) : Value = failwith "QuoteLang marker"
let mathFloor (_value: Value) : Value = failwith "QuoteLang marker"
let mathCeil (_value: Value) : Value = failwith "QuoteLang marker"
let mathRound (_value: Value) : Value = failwith "QuoteLang marker"
let mathRandom () : Value = failwith "QuoteLang marker"
let mathClz32 (_value: Value) : Value = failwith "QuoteLang marker"
let mathImul (_left: Value) (_right: Value) : Value = failwith "QuoteLang marker"
let consoleLogValue (_value: Value) : Value = failwith "QuoteLang marker"
let consoleLogSpace () : Value = failwith "QuoteLang marker"
let consoleLogNewline () : Value = failwith "QuoteLang marker"
let symbolAlloc () : Value = failwith "QuoteLang marker"
/// Well-known symbols are immediates named "@@<id>" as property keys: 1 iterator,
/// 2 toPrimitive, 3 toStringTag, 4 hasInstance, 0 matchAll.
let wellKnownSymbol (_id: int64) : Value = failwith "QuoteLang marker"
let publishSymbolContext
    (_ctor: Value)
    (_proto: Value)
    (_iterator: Value)
    (_toPrimitive: Value)
    (_toStringTag: Value)
    (_hasInstance: Value)
    : Value =
    failwith "QuoteLang marker"

let publishErrorContext
    (_typeErrorNull: Value)
    (_typeErrorUndefined: Value)
    (_rangeError: Value)
    : Value =
    failwith "QuoteLang marker"

let runtimeScratchRoot0 () : Value = failwith "QuoteLang marker"
let runtimeScratchRoot1 () : Value = failwith "QuoteLang marker"
let runtimeScratchRoot2 () : Value = failwith "QuoteLang marker"
let runtimeScratchRoot3 () : Value = failwith "QuoteLang marker"
let runtimeScratchInt3 () : int64 = failwith "QuoteLang marker"

module RuntimeContextSlot =
    let promiseReactionQueue = 0L
    let promiseUnhandledQueue = 1L
    let promiseDeferredReactionQueue = 2L
    let promiseReactionDrain = 3L
    let messageChannelQueue = 4L
    let browserTimerState = 5L
    let browserFetchState = 6L
    let domState = 7L
    let fileReaderQueue = 8L
    let postMessageQueue = 9L
    let animationFinishQueue = 10L
    let objectUrlRegistry = 11L
    let objectUrlNext = 12L
    let webRtcRegistry = 13L
    let nativeMicrotaskDeferredHead = 14L
    let nativeMicrotaskDeferredTail = 15L
    let mediaSourceOpenQueue = 16L
    let sourceBufferUpdateQueue = 17L
    let arrayIteratorFunction = 18L
    // 19..26: suspension intrinsics and spread roots, numbered in CoroutineLayout.ContextSlot.
    /// %ArrayIteratorPrototype% and the `next` it was created with: array iteration is
    /// unobservable (and for-of may index the array directly) only while
    /// `Array.prototype[Symbol.iterator]` and this `next` are both the originals.
    let arrayIteratorPrototype = 27L
    let arrayIteratorNext = 28L
    // 29..45: iteration protocol and async intrinsics, numbered in CoroutineLayout.ContextSlot.
    // 46..55: language-construct intrinsics, numbered in LangIntrinsicsRuntime.Slot.
    /// Realm intrinsics: a fixed-length traced array (never handed to page code)
    /// indexed by `IteratorIntrinsic`. Element 0 is %IteratorPrototype%, the one object
    /// every built-in iterator prototype (array, map, set, string, regexp-string,
    /// generator) inherits from. Other entries retain original constructors, symbols,
    /// and error prototypes independently of writable global bindings. Created by
    /// whichever runtime module needs it first. An array, rather than hidden slots
    /// of %IteratorPrototype%, survives the world reset during runtime installation.
    let iteratorIntrinsics = 56L
    /// Smi counter of symbol ids (symbol_alloc): a symbol's property key is "@@s<id>".
    let symbolIdCounter = 57L
    /// Object mapping a symbol's key string ("@@s<id>") to the symbol, for
    /// Object.getOwnPropertySymbols / Reflect.ownKeys (SymbolRuntime registers every
    /// symbol it creates; the symbols stay alive as long as the realm).
    let symbolsByKey = 58L
    /// The Symbol.for registry: an array of keys and the array of their symbols.
    let symbolForKeys = 59L
    let symbolForValues = 60L
    /// A function that throws the TypeError of converting a symbol to a string or a
    /// number (called by the coercing `to_string` / `to_number` builtins).
    let symbolCoercionThrower = 61L
    /// Symbol.prototype.toString as installed: String(symbol) calls it.
    let symbolDescriptiveString = 62L
    let bigIntPrototype = 63L

/// Indices into the realm-intrinsics array (RuntimeContextSlot.iteratorIntrinsics).
module IteratorIntrinsic =
    let iteratorPrototype = 0L
    let mapIteratorPrototype = 1L
    let setIteratorPrototype = 2L
    let stringIteratorPrototype = 3L
    let regExpStringIteratorPrototype = 4L
    /// The functions the engine installed, for "is it still the original" checks.
    let stringIteratorFunction = 5L
    let stringIteratorNext = 6L
    let mapSet = 7L
    let setAdd = 8L
    let weakMapSet = 9L
    let weakSetAdd = 10L
    /// The `next` of %MapIteratorPrototype% / %SetIteratorPrototype% as installed, and
    /// for each built-in iterator an internal step function (never handed to page code):
    /// step(this = iterator) answers the next value itself, or the done sentinel
    /// (CoroutineLayout.ContextSlot.forofDone), without allocating a result object. The
    /// iteration protocol calls it instead of `next` when `next` is still the original.
    let mapIteratorNext = 11L
    let mapIteratorStep = 12L
    let setIteratorNext = 13L
    let setIteratorStep = 14L
    let arrayIteratorStep = 15L
    /// Symbol.match and Symbol.isConcatSpreadable (heap symbols; undefined until the
    /// module that creates them has run).
    let matchSymbol = 16L
    let isConcatSpreadableSymbol = 17L
    /// The Array constructor as installed (what `Array.prototype.constructor` holds
    /// while nobody replaced it).
    let arrayConstructor = 18L
    /// Array.prototype.concat for the cases its fast path declines (a receiver or
    /// argument with @@isConcatSpreadable in reach, a species constructor): a function
    /// called with the same receiver and arguments.
    let concatGeneric = 19L
    /// A function reading `value.then` (BrowserPromiseRuntime): the promise resolve
    /// function calls it protected, so a throwing `then` getter rejects the promise.
    let promiseThenReader = 20L
    /// The original error prototypes, unaffected by writes to global constructors.
    let errorReferencePrototype = 21L
    let errorTypePrototype = 22L
    let errorSyntaxPrototype = 23L
    let originalEval = 24L
    let directEval = 25L
    let evalSyntaxThrower = 26L
    /// Private-name intrinsics (LangIntrinsicsRuntime; Ast.Intrinsic.PrivateGet ...).
    let privateGet = 27L
    let privateSet = 28L
    let privateDefine = 29L
    let privateDefineAccessor = 30L
    let privateHas = 31L
    /// The value a private field holding `undefined` stores: an empty hidden slot reads
    /// as undefined and means "no such member".
    let privateUndefined = 32L
    /// Function.prototype[@@hasInstance] as installed (SpecGapsRuntime): `instanceof`
    /// (js_instanceof) takes its own path for any other @@hasInstance.
    let functionHasInstance = 33L
    /// privateNameAlloc (LangIntrinsicsRuntime; Ast.Intrinsic.PrivateNameAlloc) and the
    /// Smi count of private-name ids handed out. Part of the heap: the runtime image
    /// carries it, a world reset rewinds it to the image's value (ids allocated before
    /// the capture are never reissued).
    let privateNameAlloc = 34L
    let privateNameCounter = 35L
    /// derivedConstructorReturn (LangIntrinsicsRuntime; Ast.Intrinsic.DerivedConstructorReturn)
    let derivedConstructorReturn = 36L
    /// ArraySpeciesCreate(original, length) (SpecGapsRuntime): the array a species
    /// constructor made, or undefined when the result is a plain array.
    let arraySpeciesCreate = 37L
    /// CreateDynamicFunction(name, parameters, body, scopes) (LangIntrinsicsRuntime): the
    /// Function constructor and the DOM's event handler content attributes use it.
    let createDynamicFunction = 38L
    /// Throws the SyntaxError of the last failed dynamic function compilation.
    let dynamicFunctionSyntaxThrower = 39L
    /// definePropertyValidate(obj, key, desc, throwOnReject) (LangIntrinsicsRuntime): the
    /// checks ValidateAndApplyPropertyDescriptor makes against an existing non-configurable
    /// property. true: the definition may go ahead; false (or a TypeError) otherwise.
    let definePropertyValidate = 40L
    /// copyDataProperties(target, source) -> target: object spread `{...source}`
    /// (CopyDataProperties: own enumerable keys defined on target, never set).
    let copyDataProperties = 41L
    /// objectLiteralProto(target, value) -> target: an object literal's `__proto__: value`
    /// (an object or null becomes target's [[Prototype]], anything else is ignored).
    let objectLiteralProto = 42L
    /// strictFailure(this = reason, key, obj): throws the TypeError of a strict-mode
    /// assignment or delete the object refused (reason: obj_set_strict_reason's, 6 a
    /// delete of a non-configurable property).
    let strictFailure = 43L
    /// Destructuring (ForOfRuntime / LangIntrinsicsRuntime; Ast.Intrinsic.DestructOpen ...).
    let destructOpen = 44L
    let destructStep = 45L
    let destructRest = 46L
    let destructClose = 47L
    let copyDataExcluding = 48L
    /// The template objects of tagged templates by site (LangIntrinsicsRuntime
    /// templateObject): a null-prototype object keyed by the parser's site key.
    let templateRegistry = 49L
    /// Symbol.unscopables (SpecGapsRuntime) and withHasBinding(obj, name): HasBinding of
    /// an object environment record (`with`), Ast.Intrinsic.WithHasBinding.
    let unscopablesSymbol = 50L
    let withHasBinding = 51L
    /// toObject(value) -> ToObject(value) for a primitive other than undefined / null (a
    /// wrapper with the realm's prototype); an object is answered as itself
    /// (SpecGapsRuntime). The `this` of a sloppy-mode function (js_sloppy_this).
    let toObject = 52L
    /// Object.freeze as installed (SpecGapsRuntime): template objects are frozen with it.
    let objectFreeze = 53L
    /// tdzError(name): throws the ReferenceError of a binding read before its
    /// declaration (LangIntrinsicsRuntime; Ast.Intrinsic.TdzError).
    let tdzError = 54L
    /// makeArguments(array, callee, strict): the Arguments object of a function, made in
    /// place from its arguments array (SpecGapsRuntime; Ast.Intrinsic.MakeArguments).
    let makeArguments = 55L
    /// %ThrowTypeError%: getter and setter of a strict Arguments object's `callee`.
    let throwTypeError = 56L
    let dynamicImport = 57L
    let evaluateModule = 58L
    let moduleCache = 59L
    let loadModule = 60L
    let asyncIteratorSymbol = 61L
    let forAwaitOpen = 62L
    let forAwaitNext = 63L
    let forAwaitReturn = 64L
    let forAwaitResult = 65L
    let asyncGeneratorStart = 66L
    let asyncGeneratorInitFunction = 67L
    let asyncGeneratorPrototype = 68L
    let asyncGeneratorFunctionPrototype = 69L
    let asyncDelegateBegin = 70L
    let asyncDelegateStep = 71L
    let asyncDelegateFinish = 72L
    /// Cached immutable accessor descriptor `{ get: thrower, set: thrower, enumerable: false, configurable: false }` for strict Arguments.
    let strictCalleeDescriptor = 73L
    let superConstructor = 74L
    let asyncFunctionPrototype = 75L
    let asyncFunctionInitFunction = 76L
    let createDynamicAsyncFunction = 77L
    let getNewTarget = 78L
    let count = 79L

let runtimeContextGet (_slotId: int64) : Value = failwith "QuoteLang marker"

/// Fixed native address of a small process-local buffer (not heap, not part of a
/// snapshot): cell 0 holds the code address of the `array_iter_pristine` builtin, the
/// cells after it its inline cache. Allocated and published by BuiltinRegistry.
let arrayIterPristineCellAddress = 0x50010E000000L

/// The cell at + 40 of that buffer holds the code address of `array_concat_pristine`,
/// the cells after it its inline cache.
let arrayConcatPristineCellAddress = arrayIterPristineCellAddress + 40L

/// The cells at + 80 and + 112 hold the code addresses of `obj_assign_target_plain` and
/// `obj_assign_source_plain`, the three cells between them their inline cache (shape
/// ids last found plain: target, source, Object.prototype).
let objectAssignTargetPlainCellAddress = arrayIterPristineCellAddress + 80L
let objectAssignSourcePlainCellAddress = arrayIterPristineCellAddress + 112L

/// Fixed native address of the cell holding the code address of the `fn_meta` builtin
/// (BuiltinRegistry): a function's intrinsic `name`, `length` and source text. Other
/// builtins call it through this cell. The next cell (+ 8) holds `fn_meta_set`.
let fnMetaCellAddress = 0x50010F000000L

/// The cell after those two (+ 16) holds the code address of `symbol_to_key`.
let symbolToKeyCellAddress = fnMetaCellAddress + 16L

/// + 24 holds the code address of `arr_get_proto` (an array's [[Prototype]]), + 32 that
/// of `hidden_slot_set`: the prototype builtins compiled before them reach them here
/// (0 until published).
let arrayPrototypeCellAddress = fnMetaCellAddress + 24L
let hiddenSlotSetCellAddress = fnMetaCellAddress + 32L
/// + 40 holds that of `obj_set_inherited` (the prototype-chain part of [[Set]] for a
/// function or an array receiver), which obj_set_prop, compiled before it, calls.
let inheritedSetCellAddress = fnMetaCellAddress + 40L

/// + 48 / + 56 / + 64 / + 72 hold the code addresses of `obj_get_by_val`, `obj_set_by_val`,
/// `to_number` and `str_eq`: the named property builtins compiled before them (a typed
/// array's canonical numeric keys) reach them here (0 until published).
let objGetByValCellAddress = fnMetaCellAddress + 48L
let objSetByValCellAddress = fnMetaCellAddress + 56L
let toNumberCellAddress = fnMetaCellAddress + 64L
let strEqCellAddress = fnMetaCellAddress + 72L
/// + 80: `js_to_bigint` (a BigInt64Array element write; it calls the global BigInt).
let toBigIntCellAddress = fnMetaCellAddress + 80L
/// + 88 / + 96: `objGetArrayByName` and `obj_get_by_name` (used by `objGetShapeChain`,
/// compiled before them, when a prototype chain passes through an Array or Function).
let objGetArrayByNameCellAddress = fnMetaCellAddress + 88L
let objGetByNameCellAddress = fnMetaCellAddress + 96L

/// Fixed native address of the process-local number-formatting block (not heap, not part
/// of a snapshot; allocated by Js.Runtime.NumberFormat, published by BuiltinRegistry):
/// cell 0 holds the code address of the managed formatting helper
/// `(float64 bits, mode, argument) -> length`, cell 1 (+ 8) the code address of the
/// `num_format` builtin `(number value, Smi mode, Smi argument) -> string value`, and
/// the UTF-16 text the helper produced starts at `numFormatTextAddress`.
let numFormatCellAddress = 0x500110000000L
let numFormatTextAddress = numFormatCellAddress + 64L
/// Scratch UTF-16 buffer for zero-allocation fast JSON serialization (112 KiB = 57344 chars).
let jsonFastTextAddress = numFormatCellAddress + 16384L
let jsonFastTextCapacityChars = 57344L

/// Formatting modes shared by the managed helper and its callers.
module NumFormatMode =
    /// Number::toString (shortest round-trip digits, ECMAScript layout).
    [<Literal>]
    let shortest = 0L
    /// Number.prototype.toString(radix), argument = radix 2..36.
    [<Literal>]
    let radix = 1L
    /// Number.prototype.toFixed, argument = fraction digits 0..100.
    [<Literal>]
    let fixed_ = 2L
    /// Number.prototype.toPrecision, argument = precision 1..100.
    [<Literal>]
    let precision = 3L
    /// Number.prototype.toExponential, argument = fraction digits 0..100.
    [<Literal>]
    let exponential = 4L
    /// Number.prototype.toExponential with no argument (as many digits as necessary).
    [<Literal>]
    let exponentialShortest = 5L

/// Format a number: `mode` is a NumFormatMode, `argument` its integer argument (0..100).
/// Lowers to the `num_toFixed` builtin, which forwards to `num_format`.
let numberFormat (_value: Value) (_mode: int64) (_argument: int64) : Value = failwith "QuoteLang marker"

/// Give a runtime function its intrinsic `name` and `length`: `triple` is the array
/// [function; name string; length]. Calls `fn_meta_set` (BuiltinRegistry) through the
/// cell after `fnMetaCellAddress`. Used once, when the runtime is installed.
let functionMetaSet (_triple: Value) : Value = failwith "QuoteLang marker"

/// True when iterating this value is certainly unobservable: it is a plain array with
/// no expando companion, `Array.prototype[Symbol.iterator]` is an own data property
/// holding the engine's function and `%ArrayIteratorPrototype%.next` likewise. False
/// means "do not know": the caller runs the generic check. Never allocates.
let arrayIterationPristineFast (_value: Value) : bool = failwith "QuoteLang marker"
/// True when `value` is an array that Array.prototype.concat certainly spreads and that
/// certainly selects the Array constructor: no expando companion (so no own
/// `constructor` or @@isConcatSpreadable), `Array.prototype.constructor` still the
/// engine's Array, and neither Array.prototype nor Object.prototype has a property keyed
/// by Symbol.isConcatSpreadable. False means "do not know". Never allocates.
let arrayConcatPristineFast (_value: Value) : bool = failwith "QuoteLang marker"
/// Copy contiguous non-hole elements of `src` into `dst` starting at `dstStart`; returns count copied (stops at first hole).
let arrayCopyDenseRange (_dst: Value) (_dstStart: int64) (_src: Value) : int64 = failwith "QuoteLang marker"
/// Both true: the native own-enumerable-string-keys copy is exactly Object.assign for
/// this (target, source) pair. The source is an ordinary object with no computed-key
/// map (where symbol keys live), no accessor and no symbol-named shape property; storing
/// into the target cannot run page code (an ordinary object with no accessor, whose
/// prototype is Object.prototype or none, and Object.prototype has no accessor but
/// `__proto__`). False means "do not know". Neither allocates. (Builtins
/// `obj_assign_target_plain` / `obj_assign_source_plain`, through fixed cells.)
let objectAssignTargetPlainFast (_target: Value) : bool = failwith "QuoteLang marker"
let objectAssignSourcePlainFast (_source: Value) : bool = failwith "QuoteLang marker"
/// The native copy itself (builtin `js_object_assign`): returns the target.
let objectAssignNative (_target: Value) (_source: Value) : Value = failwith "QuoteLang marker"
let runtimeContextSet (_slotId: int64) (_value: Value) : Value = failwith "QuoteLang marker"

let call (_fn: Value) (_thisArg: Value) (_argsArray: Value) : Value = failwith "QuoteLang marker"
let callProtected (_fn: Value) (_thisArg: Value) (_argsArray: Value) : Value = failwith "QuoteLang marker"
let call0 (_fn: Value) (_thisArg: Value) : Value = failwith "QuoteLang marker"
let call1 (_fn: Value) (_thisArg: Value) (_arg0: Value) : Value = failwith "QuoteLang marker"
let call2 (_fn: Value) (_thisArg: Value) (_arg0: Value) (_arg1: Value) : Value = failwith "QuoteLang marker"
let call3 (_fn: Value) (_thisArg: Value) (_arg0: Value) (_arg1: Value) (_arg2: Value) : Value = failwith "QuoteLang marker"
let call4 (_fn: Value) (_thisArg: Value) (_arg0: Value) (_arg1: Value) (_arg2: Value) (_arg3: Value) : Value = failwith "QuoteLang marker"
let call5 (_fn: Value) (_thisArg: Value) (_arg0: Value) (_arg1: Value) (_arg2: Value) (_arg3: Value) (_arg4: Value) : Value = failwith "QuoteLang marker"
let call0Protected (_fn: Value) (_thisArg: Value) : Value = failwith "QuoteLang marker"
let call1Protected (_fn: Value) (_thisArg: Value) (_arg0: Value) : Value = failwith "QuoteLang marker"
let call2Protected (_fn: Value) (_thisArg: Value) (_arg0: Value) (_arg1: Value) : Value = failwith "QuoteLang marker"
let call3Protected (_fn: Value) (_thisArg: Value) (_arg0: Value) (_arg1: Value) (_arg2: Value) : Value = failwith "QuoteLang marker"
let call4Protected (_fn: Value) (_thisArg: Value) (_arg0: Value) (_arg1: Value) (_arg2: Value) (_arg3: Value) : Value = failwith "QuoteLang marker"
let call5Protected (_fn: Value) (_thisArg: Value) (_arg0: Value) (_arg1: Value) (_arg2: Value) (_arg3: Value) (_arg4: Value) : Value = failwith "QuoteLang marker"
let hasException () : bool = failwith "QuoteLang marker"
let takeException () : Value = failwith "QuoteLang marker"
/// Execute parsed eval code on the current JS stack. A direct call returns
/// an executable closure; indirect eval returns the script completion.
let compileEval (_source: Value) (_direct: Value) (_strict: Value) (_syntaxThrower: Value) : Value = failwith "QuoteLang marker"
/// CreateDynamicFunction, staged: each part of a request is copied by the compiler as it
/// arrives (kind 0 starts a request, 1 the name, 2 a parameter name, 3 parameter text parsed
/// as FormalParameters, 4 the body parsed as FunctionBody); nothing is concatenated.
let dynamicFunctionPart (_kind: int64) (_text: Value) : int64 = failwith "QuoteLang marker"
/// Compiles the staged request: the function, or with `scopeCount` > 0 a function of that
/// many scope objects (innermost first) returning it. A syntax error calls `syntaxThrower`.
let compileDynamicFunction (_scopeCount: Value) (_syntaxThrower: Value) : Value = failwith "QuoteLang marker"
/// The message of the last failed dynamic function compilation.
let dynamicFunctionError () : Value = failwith "QuoteLang marker"
/// The JS frames that are running, innermost first, as the lines that follow the first
/// line of an Error's `stack` ("\n    at f (url:line:col)"...); "" when none is known.
let captureStackFrames () : Value = failwith "QuoteLang marker"
/// The frames of the place where the engine last threw one of its pre-built errors,
/// in the form of captureStackFrames.
let engineErrorFrames () : Value = failwith "QuoteLang marker"
/// The URL the errors of the next page script name (a string; "" none).
let setScriptUrl (_url: Value) (_importBase: Value) : int64 = failwith "QuoteLang marker"
/// Execute a classic script in the current JS world. The source is a consumed
/// UTF-8 HostBuffer chain id, not a JS reference crossing the host boundary.
/// Compilation failure calls errorFactory only on failure, storing its SyntaxError
/// result in ExceptionValue; an uncaught throw stores its own value unchanged.
/// Both are read via hasException/takeException.
let executeClassicScript (_sourceChainId: int64) (_errorFactory: Value) : Value = failwith "QuoteLang marker"
/// Executes a top-level classic script and its microtask checkpoint in one deadline scope.
let executePageScript (_sourceChainId: int64) (_errorFactory: Value) : Value = failwith "QuoteLang marker"
/// Resolves a module request before entering its compile/execution/checkpoint deadline scope.
let executeModuleScript (_requestChainId: int64) (_errorFactory: Value) : Value = failwith "QuoteLang marker"

/// Execute a dynamically loaded module without starting a nested checkpoint.
let executeDynamicModuleScript (_requestChainId: int64) (_errorFactory: Value) : Value = failwith "QuoteLang marker"
let throwValue (_value: Value) : Value = failwith "QuoteLang marker"

let globalThis () : Value = failwith "QuoteLang marker"
let intrinsicArrayPrototype () : Value = failwith "QuoteLang marker"
let intrinsicStringPrototype () : Value = failwith "QuoteLang marker"
let newObject () : Value = failwith "QuoteLang marker"
let newObjectWithPrototype (_prototype: Value) : Value = failwith "QuoteLang marker"
let proxyCreate (_target: Value) (_handler: Value) : Value = failwith "QuoteLang marker"
let proxyTarget (_obj: Value) : Value = failwith "QuoteLang marker"
let prototypeOf (_obj: Value) : Value = failwith "QuoteLang marker"
let setPrototype (_obj: Value) (_prototype: Value) : Value = failwith "QuoteLang marker"
let get (_obj: Value) (_name: Name) : Value = failwith "QuoteLang marker"
/// Property read with the semantics of a JS `obj.name` read: runs an accessor's
/// getter and a proxy's `get` trap (plain `get` answers an accessor property with the
/// accessor marker). An exception thrown by the getter propagates.
let getInvokingAccessors (_obj: Value) (_name: Name) : Value = failwith "QuoteLang marker"
let getByValue (_obj: Value) (_key: Value) : Value = failwith "QuoteLang marker"
/// Accessor-invoking read with an already converted string property key.
let getByStringInvokingAccessors (_obj: Value) (_key: Value) : Value = failwith "QuoteLang marker"
/// Read from a prototype chain while preserving the original getter receiver.
let getFromPrototypeByString (_prototype: Value) (_receiver: Value) (_key: Value) : Value = failwith "QuoteLang marker"
/// Property membership without reading the property's value.
let hasByValue (_obj: Value) (_key: Value) : Value = failwith "QuoteLang marker"
let getOwnPropertyDescriptor (_obj: Value) (_key: Value) : Value = failwith "QuoteLang marker"
let set (_obj: Value) (_name: Name) (_value: Value) : Value = failwith "QuoteLang marker"
let setByValue (_obj: Value) (_key: Value) (_value: Value) : Value = failwith "QuoteLang marker"

module HiddenSlot =
    let hostHandle = 2L
    let iteratorIndex = 3L
    let iteratorSource = 4L
    let arrayIteratorSource = 5L
    let mapKeys = 6L
    let mapValues = 7L
    let setItems = 8L
    let weakMapKeys = 9L
    let weakMapValues = 10L
    let weakSetItems = 11L
    let mapStringIndex = 200L
    let setStringIndex = 201L
    let weakMapObjectIndex = 202L
    let weakCollectionObjectKey = 203L
    let weakCollectionNextObjectKey = 204L
    let mapObjectIndex = 205L
    let setObjectIndex = 206L
    /// Realm-owned classic-script lexical bindings. Lives on globalThis's
    /// traced hidden storage, never in its observable property namespace.
    let globalLexicalEnvironment = 207L
    /// The [[Prototype]] of a JS array whose prototype is not Array.prototype (a
    /// subclass instance, Object.setPrototypeOf): in the hidden storage of the array's
    /// expando companion. Empty (undefined) means Array.prototype; null is stored as null.
    let arrayPrototype = 217L
    /// A function whose intrinsic `name` (bit 1) / `length` (bit 2) was deleted: a Smi
    /// in the hidden storage of its companion. The intrinsic value is then no own
    /// property (fn_meta is not consulted for it).
    let fnIntrinsicDeleted = 218L
    /// Smi 1 on an Arguments object (an array's companion; makeArguments): it is no
    /// Array (IsArray false, Object.prototype.toString "[object Arguments]").
    let argumentsObject = 219L
    /// Private constructor implementation; not an observable function property.
    let constructImplementation = 208L
    /// Private [realm, instance] brand on an exported Wasm ArrayBuffer. The
    /// privileged JS shim passes this raw slot key as a tagged Smi argument.
    let wasmMemoryOwner = 209L
    /// ImageData owns its view (not a copy of the pixels) through traced hidden storage.
    let imageDataView = 211L
    let imageDataWidth = 212L
    let imageDataHeight = 213L
    let animationTimeline = 12L
    let keyframeEffectKeyframes = 13L
    let keyframeEffectTiming = 14L
    let performanceStartMs = 15L
    let dateMs = 16L
    let promiseState = 19L
    let promiseValue = 20L
    let promiseHandlers = 21L
    let promiseHandled = 22L
    let messagePortClosed = 24L
    let messagePortPeer = 25L
    let blobText = 27L
    let blobByteChain = 125L
    let fileReaderToken = 29L
    let cacheStorageEntries = 31L
    let cacheEntries = 32L
    let cacheName = 33L
    let mediaQueryListeners = 34L
    let customElementUpgraded = 35L
    let customElementState = 36L
    let customElementFlushCallback = 37L
    let eventListeners = 38L
    let eventStopImmediatePropagation = 40L
    let eventDispatchPath = 41L
    let templateContent = 42L
    let mutationObserverCallback = 43L
    let mutationObserverRecords = 44L
    let mutationObserverTargets = 45L
    let intersectionObserverCallback = 46L
    let intersectionObserverState = 47L
    let intersectionEntryData = 214L
    /// [[NumberData]] / [[StringData]] / [[BooleanData]] of a primitive wrapper object
    /// (`new Number(5)`, `new String('a')`, `new Boolean(false)`).
    let primitiveValue = 215L
    /// Smi 1 on an object an Error constructor initialized (the [[ErrorData]] internal
    /// slot): Object.prototype.toString reports "[object Error]" for it (obj_tostring_tag).
    let errorData = 216L
    let mediaSource = 48L
    let mediaSourceOwner = 50L
    let urlSearchParamsEntries = 51L
    let formDataEntries = 52L
    let namespaceUri = 54L
    let classListOwner = 55L
    let datasetOwner = 56L
    let styleOwner = 57L
    let styleComputed = 58L
    let canvasContextHandle = 59L
    let canvasContext2d = 60L
    let canvasFillStyle = 61L
    let canvasStrokeStyle = 62L
    let canvasLineWidth = 63L
    let canvasGlobalAlpha = 64L
    let canvasFont = 65L
    let locationHref = 66L
    let responseBody = 67L
    let responseText = 68L
    let headersMap = 69L
    let browserFetchNextId = 71L
    let xhrListeners = 72L
    let xhrHeaders = 73L
    let xhrResponseHeaders = 74L
    let xhrMethod = 75L
    let xhrUrl = 76L
    let xhrAsync = 77L
    let xhrSeq = 78L
    let xhrAborted = 79L
    let webSocketRegistry = 80L
    let webSocketNextId = 81L
    let webSocketId = 82L
    let webSocketListeners = 83L
    let classConstructor = 84L
    let classPrototype = 85L
    let animationTimelineAnimations = 86L
    let animationTargetAnimations = 87L
    let animationFinishToken = 89L
    let shadowRoot = 90L
    let shadowHost = 91L
    let shadowMode = 92L
    let animationFinishedPromise = 93L
    let animationFinishedResolve = 94L
    let requestUrl = 95L
    let requestMethod = 96L
    let requestHeaders = 97L
    let requestBody = 98L
    let requestCredentials = 99L
    let requestSignal = 105L
    let animationCurrentTime = 100L
    let domNodeType = 101L
    let mediaSourceId = 102L
    let sourceBufferAppendVideo = 103L
    let domDocumentElement = 102L
    let domHead = 103L
    let domBody = 104L
    let webRtcNextId = 106L
    let webRtcPcId = 107L
    let webRtcListeners = 108L
    let webRtcDataChannels = 109L
    let webRtcDcOwner = 110L
    let webRtcDcId = 111L
    let webRtcDcLabel = 112L
    let rangeStartContainer = 120L
    let rangeStartOffset = 121L
    let rangeEndContainer = 122L
    let rangeEndOffset = 123L
    let selectionRanges = 124L
    let mediaPendingPlay = 113L
    let mediaSourceDetached = 114L
    let mediaSourceVideo = 220L
    let timeRangeStart = 221L
    let timeRangeEnd = 222L
    let mediaTextTracks = 223L
    let mediaSourceDuration = 224L
    let mediaVideoSource = 225L
    let weakRefTarget = 226L
    let finalizationRegistryCallback = 227L
    let finalizationRegistryCells = 228L
    /// Active `new.target` during `js_construct_apply` on a newly constructed `this` object.
    let constructNewTarget = 229L
    /// Intrinsic fallback when a constructor's newTarget.prototype is not an object.
    let constructDefaultPrototype = 230L
    let responseBodyChain = 115L
    let arrayBufferHostChain = 116L
    let arrayBufferHostOffset = 117L
    let arrayBufferHostLength = 118L
    /// Logical byteLength of a lazy buffer. The host chain may cover only a prefix;
    /// materialized buffers use the length of their backing array instead.
    let arrayBufferByteLength = 210L
    /// Present only on resizable buffers; retained after detachment.
    let arrayBufferMaxByteLength = 231L
    let arrayBufferData = 126L
    let domTagName = 128L
    let domLocalName = 129L
    let typedArrayBytesPerElement = 130L
    let typedArrayCtorName = 131L
    let typedArrayToStringTag = 132L
    /// A typed array's element kind and width in one Smi (kind * 16 + width; the kinds are
    /// Builtins.typedArrayElementKind's), set with the constructor name: the element reads
    /// and writes look this up instead of the width.
    let typedArrayElementInfo = 136L
    // Thin-DOM wrapper node id (registry id minted JS- or managed-side; see
    // docs/DOM-BATCHED-BOUNDARY-DESIGN.md). Distinct from hostHandle (=2L,
    // the legacy QuoteLang-DOM handle) so the two surfaces can coexist.
    let domNodeId = 133L
    // Thin-DOM parent-resolver function, stored on the document object so the
    // event dispatch path can walk thin ancestors (QuoteLang JsHeap.get cannot
    // invoke accessors, so the getter property is unusable from quotations).
    let domThinParentFn = 134L
    // Thin-DOM id -> HandleTable-handle resolver fn (call1-able from any
    // quotation context; managed primitives can't lower from inlined helpers).
    let domThinIdToHandleFn = 135L
    /// Strong, GC-traced owner reference from VM CSSOM/DOMTokenList/dataset objects.
    let domOwnerNode = 163L
    /// Marks shared nodes whose prototype and inline handlers were initialized.
    let domInitialized = 164L
    /// TextDecoder's unobservable UTF-8 decoder state; only its constructor can create it.
    let textDecoderState = 165L
    /// Unforgeable marker on DataView instances (distinct from their visible tag).
    let dataViewBrand = 166L
    let dataViewBuffer = 167L
    let dataViewByteOffset = 168L
    let dataViewByteLength = 169L
    // The indexed view's backing range, independent of its visible properties.
    let typedArrayBuffer = 170L
    let typedArrayByteOffset = 171L
    let typedArrayByteLength = 172L
    // 173L is CoroutineLayout.hiddenAsyncActivation.
    let sharedBufferDesc = 174L
    let fetchCompletionId = 119L
    let fetchCompletionStatus = 120L
    let fetchCompletionBodyChain = 121L
    let fetchCompletionPayloadText = 122L
    let promiseDeferredReactionQueue = 123L
    let promiseReactionDrain = 124L
    // 136: generator activation, see CoroutineLayout.hiddenActivation.
    // 140..: built-in iterators and Map/Set storage (this file).
    /// Smi kind of a built-in iterator object: array 1 keys / 2 values / 3 entries,
    /// map 11 / 12 / 13, set 22 / 23, string 31, regexp-string 41. `next` checks it,
    /// so a `next` applied to anything else is a TypeError.
    let iteratorKind = 140L
    /// Map/Set iterator: the table (see mapTable) the index refers to.
    let iteratorTable = 141L
    /// Map/Set: Smi count of tombstoned entries in the keys array.
    let collectionTombstones = 142L
    /// Map/Set: the current table, a 3-element array [keys; next table; cleared].
    /// A new table replaces it when the collection is compacted or cleared; the old
    /// one then links to it, so an iterator holding an old table can translate its index.
    let collectionTable = 143L
    /// Iterator record of the iteration protocol (CoroutineLayout.hiddenIter*): Smi 0
    /// when its "next" slot holds the iterator's `next` method, 1 / 2 when it holds an
    /// engine step function instead (2: the step can run page code, so it can throw).
    let iteratorRecordDirect = 144L
    /// RegExp String Iterator state.
    let regExpIteratorRegex = 160L
    let regExpIteratorString = 161L
    let regExpIteratorDone = 162L
    // 137..139: iterator record, see CoroutineLayout.hiddenIter*.

let hiddenGet (_obj: Value) (_slotId: int64) : Value = failwith "QuoteLang marker"
let hiddenSet (_obj: Value) (_slotId: int64) (_value: Value) : Value = failwith "QuoteLang marker"

/// A Proxy inherits [[Call]] recursively. Classify only; invocation must use
/// the original receiver and callable so every apply trap still runs.
let isCallableQuotation = <@ fun (value: Value) ->
    let mutable target = value
    let mutable tag = kind target
    while tag = ValueKind.object do
        target <- proxyTarget target
        tag <- kind target
    tag = ValueKind.function_ @>

/// Construction with an already allocated receiver (super, element upgrade, etc.)
/// uses the same private entry as js_construct_apply. Ordinary functions have only
/// one entry, while calling a class's public entry always throws.
let constructTargetQuotation = <@ fun (ctor: Value) ->
    let impl = hiddenGet ctor HiddenSlot.constructImplementation
    if impl = undefined() then ctor else impl @>

let internalGet (_obj: Value) (_name: Name) : Value = failwith "QuoteLang marker"
let internalSet (_obj: Value) (_name: Name) (_value: Value) : Value = failwith "QuoteLang marker"
let internalGetByValue (_obj: Value) (_key: Value) : Value = failwith "QuoteLang marker"
let internalSetByValue (_obj: Value) (_key: Value) (_value: Value) : Value = failwith "QuoteLang marker"
let defineOwnData (_obj: Value) (_name: Name) (_value: Value) : Value = failwith "QuoteLang marker"
let defineOwnDataByValue (_obj: Value) (_key: Value) (_value: Value) : Value = failwith "QuoteLang marker"
let deleteOwn (_obj: Value) (_name: Name) : Value = failwith "QuoteLang marker"
/// [[DefineOwnProperty]] with a descriptor object: the entry `Object.defineProperty`
/// uses, reached by address. Returns the object.
let defineProperty (_obj: Value) (_key: Value) (_descriptor: Value) : Value = failwith "QuoteLang marker"
let setAccessorSetter (_obj: Value) (_key: Value) (_setter: Value) : Value = failwith "QuoteLang marker"
let setOwnPropertyFlagsByValue (_obj: Value) (_key: Value) (_flags: int64) : Value = failwith "QuoteLang marker"
/// Define a new own data property with its attributes (flags: 1 writable, 2 enumerable,
/// 4 configurable) through the shared flag-aware transitions; on an array, on its
/// existing expando companion. Pass a key string (`symbolKey` for symbols).
/// Returns the value.
let defineOwnDataWithFlags (_obj: Value) (_key: Value) (_value: Value) (_flags: int64) : Value = failwith "QuoteLang marker"
let setGlobal (_name: Name) (_value: Value) : Value = failwith "QuoteLang marker"

let newArray (_length: int64) : Value = failwith "QuoteLang marker"
let arrayPush (_array: Value) (_value: Value) : Value = failwith "QuoteLang marker"
let arrayLength (_array: Value) : int64 = failwith "QuoteLang marker"
let bytesBlockLength (_value: Value) : int64 = failwith "QuoteLang marker"
let arrayGet (_array: Value) (_index: int64) : Value = failwith "QuoteLang marker"
let arrayGetIndex (_array: Value) (_index: int64) : Value = failwith "QuoteLang marker"
let arrayHasIndex (_array: Value) (_index: int64) : bool = failwith "QuoteLang marker"
let arraySetHole (_array: Value) (_index: int64) : Value = failwith "QuoteLang marker"
let arraySet (_array: Value) (_index: int64) (_value: Value) : Value = failwith "QuoteLang marker"
let ownEnumerableStringKeys (_obj: Value) : Value = failwith "QuoteLang marker"
let ownStringKeys (_obj: Value) : Value = failwith "QuoteLang marker"
/// The property key strings of an object's own symbol-keyed properties ("@@N" for a
/// well-known symbol, "@@s<id>" for a heap symbol: `symbolKey`), in creation order.
let ownSymbolKeyStrings (_obj: Value) : Value = failwith "QuoteLang marker"
let getOwnValueByKey (_obj: Value) (_key: Value) : Value = failwith "QuoteLang marker"
/// Fast-path JSON.stringify (replacer=undefined, gap=""): returns a JS string on hit or undefined on fallback.
let jsonStringifyFast (_value: Value) : Value = failwith "QuoteLang marker"

/// The `groups` of a match (ECMA-262 RegExpBuiltinExec): undefined unless the pattern has named
/// groups, else an object with a null prototype holding each name's capture. The names come from
/// the pattern source: the n-th capturing group is the n-th "(" that is not escaped, not in a
/// class and not a "(?" group other than "(?<name>".
let regexGroupsQuotation = <@ fun (regex: Value) (captures: Value) ->
    let source = regexGetSource regex
    let mutable groups = undefined()
    if kind source = ValueKind.string then
        let len = stringLength source
        let mutable i = 0L
        let mutable index = 0L
        let mutable inClass = false
        while i < len do
            let c = stringCharCodeAt source i
            if c = 92L then
                i <- i + 2L
            elif inClass then
                if c = 93L then inClass <- false
                i <- i + 1L
            elif c = 91L then
                inClass <- true
                i <- i + 1L
            elif c = 40L then
                if i + 1L < len && stringCharCodeAt source (i + 1L) = 63L then
                    let named =
                        i + 3L < len && stringCharCodeAt source (i + 2L) = 60L
                        && stringCharCodeAt source (i + 3L) <> 61L && stringCharCodeAt source (i + 3L) <> 33L
                    if named then
                        index <- index + 1L
                        let nameStart = i + 3L
                        let mutable j = nameStart
                        while j < len && stringCharCodeAt source j <> 62L do
                            j <- j + 1L
                        if kind groups <> ValueKind.object then
                            groups <- newObjectWithPrototype (null_())
                        setByValue groups (stringSlice source nameStart (j - nameStart)) (arrayGetIndex captures index) |> ignore
                        i <- j + 1L
                    else
                        i <- i + 2L
                else
                    index <- index + 1L
                    i <- i + 1L
            else
                i <- i + 1L
    groups @>

/// Only JS-visible capture arrays need an expando for these properties.
let regexExecResultQuotation = <@ fun regex str start ->
    let captures = regexExecFrom regex str start
    if captures <> null_() then
        let index = int (regex_exec_index())
        if (intValue (regexGetFlagsBits regex) &&& 128L) <> 0L then
            let indices = runtimeScratchRoot0()
            if kind indices = ValueKind.array then
                set indices (nameLiteral "groups") ((%regexGroupsQuotation) regex indices) |> ignore
                set captures (nameLiteral "indices") indices |> ignore
        set captures (nameLiteral "index") index |> ignore
        set captures (nameLiteral "input") str |> ignore
        set captures (nameLiteral "groups") ((%regexGroupsQuotation) regex captures) |> ignore
    captures @>

// Byte consumers must use the view's original extent, not shadowable public
// properties. Non-view values retain the existing array-like body fallback.
let sourceBufferQuotation = <@ fun (v: Value) ->
    let typed = hiddenGet v HiddenSlot.typedArrayBuffer
    if kind typed = ValueKind.object then typed
    elif hiddenGet v HiddenSlot.dataViewBrand = int 1L then hiddenGet v HiddenSlot.dataViewBuffer
    else get v (nameLiteral "buffer") @>

let sourceByteOffsetQuotation = <@ fun (v: Value) ->
    let typed = hiddenGet v HiddenSlot.typedArrayBuffer
    if kind typed = ValueKind.object then hiddenGet v HiddenSlot.typedArrayByteOffset
    elif hiddenGet v HiddenSlot.dataViewBrand = int 1L then hiddenGet v HiddenSlot.dataViewByteOffset
    else get v (nameLiteral "byteOffset") @>

let sourceByteLengthQuotation = <@ fun (v: Value) ->
    let typed = hiddenGet v HiddenSlot.typedArrayBuffer
    if kind typed = ValueKind.object then
        js_typed_array_byte_length v
    elif hiddenGet v HiddenSlot.dataViewBrand = int 1L then
        if intValue (js_view_length_mode v) < 0L then int 0L else js_dataview_byte_length v
    else
        let data = hiddenGet v HiddenSlot.arrayBufferData
        if data = null_() then int 0L
        else
            let bl = bytesBlockLength data
            if bl >= 0L then int bl
            elif kind data = ValueKind.array then int (arrayLength data)
            else
                let logical = hiddenGet v HiddenSlot.arrayBufferByteLength
                if kind logical = ValueKind.number then logical else get v (nameLiteral "byteLength") @>
