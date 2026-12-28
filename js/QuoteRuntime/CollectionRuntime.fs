/// GC-mode QuoteLang collection runtime.
///
/// The collection objects, callbacks, and iterators live in compiled QuoteLang.
/// Managed code installs the quotation but does not inspect collection storage,
/// JS values, iterator state, or callback functions.
module Js.QuoteLang.CollectionRuntime

open Microsoft.FSharp.Quotations
module Float = Js.QuoteLang.Float
module JsClass = Js.QuoteLang.JsClass
module JsHeap = Js.QuoteLang.JsHeap
module JsObjectDef = Js.QuoteLang.JsObjectDef
module Layout = Js.QuoteLang.CoroutineLayout

module private SetOp =
    [<Literal>]
    let union = 0L
    [<Literal>]
    let intersection = 1L
    [<Literal>]
    let difference = 2L
    [<Literal>]
    let symmetricDifference = 3L
    [<Literal>]
    let isSubsetOf = 4L
    [<Literal>]
    let isSupersetOf = 5L
    [<Literal>]
    let isDisjointFrom = 6L

type MapIteratorPrototypeBrand = MapIteratorPrototypeBrand
type SetIteratorPrototypeBrand = SetIteratorPrototypeBrand
type MapBrand = MapBrand
type SetBrand = SetBrand
type WeakMapBrand = WeakMapBrand
type WeakSetBrand = WeakSetBrand
type WeakRefBrand = WeakRefBrand
type FinalizationRegistryBrand = FinalizationRegistryBrand

let collectionGlobalsQuotation : Expr<JsHeap.Value> =
    <@
        let rec isUndefinedOrNull (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_

        and usable (value: JsHeap.Value) =
            not (isUndefinedOrNull value)

        /// Map.prototype.set and Set.prototype.add store a -0 key as +0.
        and normalizedZeroKey (key: JsHeap.Value) =
            if JsHeap.kind key = JsHeap.ValueKind.number
               && JsHeap.float64Bits key = -9223372036854775807L - 1L then
                JsHeap.int 0L
            else
                key

        and isFunction (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.function_

        and isArray (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.array

        and isRegExp (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.other && JsHeap.isRegex value = JsHeap.bool true

        and isObjectLike (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.object || kind = JsHeap.ValueKind.array || kind = JsHeap.ValueKind.function_ || isRegExp value

        and isSymbol (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.other && JsHeap.isRegex value <> JsHeap.bool true

        and isNonRegisteredSymbol (value: JsHeap.Value) =
            if not (isSymbol value) then false
            else
                let registryValues = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.symbolForValues
                if not (isArray registryValues) then true
                else
                    let len = JsHeap.arrayLength registryValues
                    let mutable i = 0L
                    let mutable found = false
                    while i < len && not found do
                        if JsHeap.strictEquals (JsHeap.arrayGetIndex registryValues i) value = JsHeap.bool true then
                            found <- true
                        i <- i + 1L
                    not found

        and canBeHeldWeakly (value: JsHeap.Value) =
            isObjectLike value || isNonRegisteredSymbol value

        and truthy (value: JsHeap.Value) =
            if isUndefinedOrNull value || value = JsHeap.bool false then
                false
            else
                let kind = JsHeap.kind value
                if kind = JsHeap.ValueKind.string then
                    JsHeap.stringLength value <> 0L
                elif kind = JsHeap.ValueKind.number then
                    let bits = JsHeap.float64Bits value
                    let negativeZeroBits = -9223372036854775807L - 1L
                    let expMask = 9218868437227405312L
                    let mantissaMask = 4503599627370495L
                    let isNaN = (bits &&& expMask) = expMask && (bits &&& mantissaMask) <> 0L
                    bits <> 0L && bits <> negativeZeroBits && not isNaN
                else
                    true

        and sameValueZero (left: JsHeap.Value) (right: JsHeap.Value) =
            if truthy (JsHeap.strictEquals left right) then
                true
            else
                let leftKind = JsHeap.kind left
                let rightKind = JsHeap.kind right
                if leftKind = JsHeap.ValueKind.number && rightKind = JsHeap.ValueKind.number then
                    let leftBits = JsHeap.float64Bits left
                    let rightBits = JsHeap.float64Bits right
                    let expMask = 9218868437227405312L
                    let mantissaMask = 4503599627370495L
                    let leftNaN = (leftBits &&& expMask) = expMask && (leftBits &&& mantissaMask) <> 0L
                    let rightNaN = (rightBits &&& expMask) = expMask && (rightBits &&& mantissaMask) <> 0L
                    let leftZero = (leftBits &&& 9223372036854775807L) = 0L
                    let rightZero = (rightBits &&& 9223372036854775807L) = 0L
                    (leftNaN && rightNaN) || (leftZero && rightZero)
                else
                    false

        and ensureGlobalAliases () =
            let globalObj = JsHeap.globalThis()
            JsHeap.defineOwnData globalObj (JsHeap.nameLiteral "globalThis") globalObj |> ignore
            globalObj

        and publish (name: JsHeap.Name) (value: JsHeap.Value) =
            let globalObj = ensureGlobalAliases()
            JsObjectDef.ofValue<JsHeap.Value> globalObj
            |> JsObjectDef.defineProperty name value true false true
            |> ignore
            JsHeap.setOwnPropertyFlagsByValue value (JsHeap.stringLiteral "prototype") 0L |> ignore
            JsHeap.setGlobal name value |> ignore
            value

        and objectPrototypeValue () =
            let objectCtor = JsHeap.get (ensureGlobalAliases()) (JsHeap.nameLiteral "Object")
            let prototype = JsHeap.get objectCtor (JsHeap.nameLiteral "prototype")
            if usable prototype then prototype else JsHeap.null_()

        and typeError (message: JsHeap.Value) =
            let error =
                JsHeap.newObjectWithPrototype
                    (JsHeap.runtimeContextGet Layout.ContextSlot.typeErrorPrototype)
            JsHeap.defineOwnData error (JsHeap.nameLiteral "message") message |> ignore
            error

        and removeAt (items: JsHeap.Value) (index: int64) =
            let len = JsHeap.arrayLength items
            let mutable i = index
            while i + 1L < len do
                JsHeap.arraySet items i (JsHeap.arrayGetIndex items (i + 1L)) |> ignore
                i <- i + 1L
            if len > 0L then
                JsHeap.arraySet items (len - 1L) (JsHeap.undefined()) |> ignore
                JsHeap.set items (JsHeap.nameLiteral "length") (JsHeap.int (len - 1L)) |> ignore
            JsHeap.undefined()

        and makePair (left: JsHeap.Value) (right: JsHeap.Value) =
            let pair = JsHeap.newArray 2L
            JsHeap.arraySet pair 0L left |> ignore
            JsHeap.arraySet pair 1L right |> ignore
            pair

        // Both reads and the call must share the iterator's abrupt-completion boundary.
        and addEntry (target: JsHeap.Value) (adder: JsHeap.Value) (entry: JsHeap.Value) =
            let key = JsHeap.getByStringInvokingAccessors entry (JsHeap.stringLiteral "0")
            let value = JsHeap.getByStringInvokingAccessors entry (JsHeap.stringLiteral "1")
            JsHeap.call2 adder target key value

        and iteratorIdentity (thisArg: JsHeap.Value) =
            thisArg

        /// The iteration intrinsics array (JsHeap.IteratorIntrinsic), created with
        /// %IteratorPrototype% by whichever runtime module runs first.
        and iteratorIntrinsics () =
            let existing = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
            if JsHeap.kind existing = JsHeap.ValueKind.array then
                existing
            else
                let created = JsHeap.newArray JsHeap.IteratorIntrinsic.count
                let mutable i = 0L
                while i < JsHeap.IteratorIntrinsic.count do
                    JsHeap.arraySet created i (JsHeap.undefined()) |> ignore
                    i <- i + 1L
                let prototype = JsHeap.newObject()
                JsHeap.defineOwnData prototype (JsHeap.nameLiteral "@@1")
                    (JsHeap.functionValue iteratorIdentity (JsHeap.nameLiteral "[Symbol.iterator]")) |> ignore
                JsHeap.setOwnPropertyFlagsByValue prototype (JsHeap.stringLiteral "@@1") 5L |> ignore
                JsHeap.arraySet created JsHeap.IteratorIntrinsic.iteratorPrototype prototype |> ignore
                JsHeap.runtimeContextSet JsHeap.RuntimeContextSlot.iteratorIntrinsics created |> ignore
                created

        and intrinsic (index: int64) =
            JsHeap.arrayGetIndex (iteratorIntrinsics ()) index

        and iteratorPrototype () =
            intrinsic JsHeap.IteratorIntrinsic.iteratorPrototype

        and iteratorResult (value: JsHeap.Value) (done_: bool) =
            let result = JsHeap.newObject()
            JsHeap.defineOwnData result (JsHeap.nameLiteral "value") value |> ignore
            JsHeap.defineOwnData result (JsHeap.nameLiteral "done") (JsHeap.bool done_) |> ignore
            result

        // ---- Map / Set storage -------------------------------------------------
        //
        // A collection keeps its keys in insertion order in one array (a Map keeps
        // its values in a parallel one). Deleting does not shift: the key is
        // overwritten with a tombstone - an object page code can never hold - and
        // counted. When the tombstones are at least 8 and at least half the entries
        // the arrays are rebuilt without them (compaction).
        //
        // Iterators survive all of that through the collection's "table": a
        // 3-element array [keys; next table; cleared]. Compaction and `clear` install
        // a new table and link the old one to it. An iterator remembers (collection,
        // table, index); when its table is no longer the current one it translates
        // its index table by table: to 0 across a clear, minus the tombstones that
        // preceded it across a compaction (the old table still references the old
        // keys array, which nothing writes any more).
        //
        // The string / object / numeric index side tables map a key to (index + 1).
        // Numeric indices live in slots 3 (small non-negative integers [0, 2048)) and 4
        // (null-prototype map keyed by canonical number string) of the collection's
        // current table, so clearing or compacting automatically drops them. A lookup
        // verifies the key at the index it found, so entries left behind by a delete
        // are harmless.

        /// The tombstone: the done sentinel of the iteration protocol, an object
        /// that is never handed to page code. Always re-read from its slot.
        and tombstone () =
            JsHeap.runtimeContextGet Layout.ContextSlot.forofDone

        and collKeysOf (coll: JsHeap.Value) (keysSlot: int64) =
            let keys = JsHeap.hiddenGet coll keysSlot
            if isArray keys then keys
            else JsHeap.throwValue (typeError (JsHeap.stringLiteral "Incompatible collection receiver"))

        and collTombstones (coll: JsHeap.Value) =
            let count = JsHeap.hiddenGet coll JsHeap.HiddenSlot.collectionTombstones
            if JsHeap.kind count = JsHeap.ValueKind.number then JsHeap.intValue count else 0L

        and collSize (coll: JsHeap.Value) (keysSlot: int64) =
            JsHeap.arrayLength (collKeysOf coll keysSlot) - collTombstones coll

        and newTable (keys: JsHeap.Value) =
            let table = JsHeap.newArray 5L
            JsHeap.arraySet table 0L keys |> ignore
            JsHeap.arraySet table 1L (JsHeap.undefined()) |> ignore
            JsHeap.arraySet table 2L (JsHeap.bool false) |> ignore
            JsHeap.arraySet table 3L (JsHeap.undefined()) |> ignore
            JsHeap.arraySet table 4L (JsHeap.undefined()) |> ignore
            table

        /// Fresh, empty storage. `valuesSlot` is 0 for a Set. `cleared` links the
        /// table being replaced to the new one as a clear.
        and collReset (coll: JsHeap.Value) (keysSlot: int64) (valuesSlot: int64) (stringSlot: int64) (objectSlot: int64) =
            let oldTable = JsHeap.hiddenGet coll JsHeap.HiddenSlot.collectionTable
            let keys = JsHeap.newArray 0L
            JsHeap.hiddenSet coll keysSlot keys |> ignore
            if valuesSlot <> 0L then
                JsHeap.hiddenSet coll valuesSlot (JsHeap.newArray 0L) |> ignore
            JsHeap.hiddenSet coll stringSlot (JsHeap.undefined()) |> ignore
            JsHeap.hiddenSet coll objectSlot (JsHeap.undefined()) |> ignore
            JsHeap.hiddenSet coll JsHeap.HiddenSlot.collectionTombstones (JsHeap.int 0L) |> ignore
            let table = newTable (collKeysOf coll keysSlot)
            if isArray oldTable then
                JsHeap.arraySet oldTable 1L table |> ignore
                JsHeap.arraySet oldTable 2L (JsHeap.bool true) |> ignore
                JsHeap.arraySet oldTable 3L (JsHeap.undefined()) |> ignore
                JsHeap.arraySet oldTable 4L (JsHeap.undefined()) |> ignore
            JsHeap.hiddenSet coll JsHeap.HiddenSlot.collectionTable table |> ignore
            JsHeap.undefined()

        and newStringIndexTable () =
            JsHeap.newObjectWithPrototype (JsHeap.null_())

        and stringIndexThreshold () =
            8L

        and smallIntIndexLimit () =
            2048L

        /// Non-negative integer index in [0, 2048) for numeric keys (-0 maps to 0),
        /// or -1L for all other values.
        and smallIntKeyIndex (key: JsHeap.Value) =
            if JsHeap.isSmi key then
                let n = JsHeap.intValue key
                if n >= 0L && n < smallIntIndexLimit () then n else -1L
            elif JsHeap.kind key = JsHeap.ValueKind.number then
                let bits = JsHeap.float64Bits key
                let negativeZeroBits = -9223372036854775807L - 1L
                if bits = 0L || bits = negativeZeroBits then
                    0L
                elif bits > 0L then
                    let exp = (bits >>> 52) &&& 0x7FFL
                    if exp >= 1023L && exp < 1034L then
                        let n = Float.toInt bits
                        if Float.fromInt n = bits && n >= 0L && n < smallIntIndexLimit () then n else -1L
                    else
                        -1L
                else
                    -1L
            else
                -1L

        and isProtoString (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.string
            && JsHeap.stringLength value = 9L
            && JsHeap.stringCharCodeAt value 0L = 95L
            && JsHeap.stringCharCodeAt value 1L = 95L
            && JsHeap.stringCharCodeAt value 2L = 112L
            && JsHeap.stringCharCodeAt value 3L = 114L
            && JsHeap.stringCharCodeAt value 4L = 111L
            && JsHeap.stringCharCodeAt value 5L = 116L
            && JsHeap.stringCharCodeAt value 6L = 111L
            && JsHeap.stringCharCodeAt value 7L = 95L
            && JsHeap.stringCharCodeAt value 8L = 95L

        and isIndexedString (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.string && not (isProtoString value)

        // The object index also holds symbols and BigInts. Its three namespaces
        // are disjoint: cached object ids start with "o", symbol keys with "@@",
        // and signed hexadecimal BigInts use only "-0123456789abcdef". None
        // depend on a heap address, a user conversion or a symbol description.
        and collObjectIndexKey (key: JsHeap.Value) =
            let kind = JsHeap.kind key
            if kind = JsHeap.ValueKind.bigint then
                JsHeap.bi_string key 16L
            elif kind = JsHeap.ValueKind.string || kind = JsHeap.ValueKind.number then
                JsHeap.undefined()
            elif isSymbol key then
                JsHeap.symbolKey key
            elif isObjectLike key && key <> tombstone () then
                weakCollectionObjectKey key
            else
                JsHeap.undefined()

        /// The side table in `slot`, built from the live keys when it does not exist.
        /// `forObjects` selects the shared object/symbol/BigInt table over the string one.
        and collIndexTable (coll: JsHeap.Value) (keysSlot: int64) (slot: int64) (forObjects: bool) =
            let existing = JsHeap.hiddenGet coll slot
            if usable existing then
                existing
            else
                let created = newStringIndexTable()
                let keys = collKeysOf coll keysSlot
                let len = JsHeap.arrayLength keys
                let mutable i = 0L
                while i < len do
                    let key = JsHeap.arrayGetIndex keys i
                    if forObjects then
                        let token = collObjectIndexKey key
                        if usable token then
                            JsHeap.internalSetByValue created token (JsHeap.int (i + 1L)) |> ignore
                    elif isIndexedString key then
                        JsHeap.internalSetByValue created key (JsHeap.int (i + 1L)) |> ignore
                    i <- i + 1L
                JsHeap.hiddenSet coll slot created |> ignore
                created

        /// Dense/sparse Smi array in table[3] mapping small integer keys [0, 2048) to (index + 1).
        and collSmallIntIndexTable (coll: JsHeap.Value) (keysSlot: int64) =
            let table = JsHeap.hiddenGet coll JsHeap.HiddenSlot.collectionTable
            if not (isArray table) then
                JsHeap.undefined()
            else
                let existing = JsHeap.arrayGetIndex table 3L
                if isArray existing then
                    existing
                else
                    let keys = collKeysOf coll keysSlot
                    let len = JsHeap.arrayLength keys
                    let mutable maxSmall = -1L
                    let mutable i = 0L
                    while i < len do
                        let small = smallIntKeyIndex (JsHeap.arrayGetIndex keys i)
                        if small > maxSmall then
                            maxSmall <- small
                        i <- i + 1L
                    let created = JsHeap.newArray (maxSmall + 1L)
                    i <- 0L
                    while i < len do
                        let small = smallIntKeyIndex (JsHeap.arrayGetIndex keys i)
                        if small >= 0L then
                            JsHeap.arraySet created small (JsHeap.int (i + 1L)) |> ignore
                        i <- i + 1L
                    let tableNow = JsHeap.hiddenGet coll JsHeap.HiddenSlot.collectionTable
                    if isArray tableNow then
                        JsHeap.arraySet tableNow 3L created |> ignore
                    created

        /// Null-prototype index object in table[4] mapping general numeric keys to (index + 1).
        and collNumberIndexTable (coll: JsHeap.Value) (keysSlot: int64) =
            let table = JsHeap.hiddenGet coll JsHeap.HiddenSlot.collectionTable
            if not (isArray table) then
                JsHeap.undefined()
            else
                let existing = JsHeap.arrayGetIndex table 4L
                if usable existing then
                    existing
                else
                    let created = newStringIndexTable()
                    let keys = collKeysOf coll keysSlot
                    let len = JsHeap.arrayLength keys
                    let mutable i = 0L
                    while i < len do
                        let key = JsHeap.arrayGetIndex keys i
                        if JsHeap.kind key = JsHeap.ValueKind.number && smallIntKeyIndex key < 0L then
                            JsHeap.internalSetByValue created (JsHeap.toString (normalizedZeroKey key)) (JsHeap.int (i + 1L)) |> ignore
                        i <- i + 1L
                    let tableNow = JsHeap.hiddenGet coll JsHeap.HiddenSlot.collectionTable
                    if isArray tableNow then
                        JsHeap.arraySet tableNow 4L created |> ignore
                    created

        and collVerifyCandidate (keys: JsHeap.Value) (len: int64) (indexValue: JsHeap.Value) (key: JsHeap.Value) =
            if JsHeap.kind indexValue = JsHeap.ValueKind.number then
                let index = JsHeap.intValue indexValue - 1L
                if index >= 0L && index < len && sameValueZero (JsHeap.arrayGetIndex keys index) key then index
                else -1L
            else
                -1L

        and collFindIndexLinear (keys: JsHeap.Value) (len: int64) (key: JsHeap.Value) =
            let mutable i = 0L
            let mutable found = -1L
            while i < len && found < 0L do
                if sameValueZero (JsHeap.arrayGetIndex keys i) key then
                    found <- i
                i <- i + 1L
            found

        and collFindIndex (coll: JsHeap.Value) (keysSlot: int64) (stringSlot: int64) (objectSlot: int64) (key: JsHeap.Value) =
            let keys = collKeysOf coll keysSlot
            let len = JsHeap.arrayLength keys
            if len < stringIndexThreshold() then
                collFindIndexLinear keys len key
            else
                collFindIndexed coll keysSlot stringSlot objectSlot keys len key (collObjectIndexKey key)

        and collFindIndexed (coll: JsHeap.Value) (keysSlot: int64) (stringSlot: int64) (objectSlot: int64)
                            (keys: JsHeap.Value) (len: int64) (key: JsHeap.Value) (token: JsHeap.Value) =
            if usable token then
                let indexValue = JsHeap.internalGetByValue (collIndexTable coll keysSlot objectSlot true) token
                collVerifyCandidate keys len indexValue key
            elif isIndexedString key then
                let indexValue = JsHeap.internalGetByValue (collIndexTable coll keysSlot stringSlot false) key
                collVerifyCandidate keys len indexValue key
            elif JsHeap.kind key = JsHeap.ValueKind.number then
                let small = smallIntKeyIndex key
                if small >= 0L then
                    let smallTable = collSmallIntIndexTable coll keysSlot
                    if isArray smallTable then
                        collVerifyCandidate keys len (JsHeap.arrayGetIndex smallTable small) key
                    else
                        collFindIndexLinear keys len key
                else
                    let numTable = collNumberIndexTable coll keysSlot
                    if usable numTable then
                        let indexValue = JsHeap.internalGetByValue numTable (JsHeap.toString (normalizedZeroKey key))
                        collVerifyCandidate keys len indexValue key
                    else
                        collFindIndexLinear keys len key
            else
                collFindIndexLinear keys len key

        /// Add or overwrite. Returns nothing; `valuesSlot` is 0 for a Set.
        and collPut
            (coll: JsHeap.Value)
            (keysSlot: int64)
            (valuesSlot: int64)
            (stringSlot: int64)
            (objectSlot: int64)
            (rawKey: JsHeap.Value)
            (rawValue: JsHeap.Value)
            =
            let key = normalizedZeroKey rawKey
            // A Set stores its value as its key: the same normalization.
            let value = if valuesSlot = 0L then key else rawValue
            let keys = collKeysOf coll keysSlot
            let len = JsHeap.arrayLength keys
            // Reuse the lookup token on insertion. At the threshold itself no
            // index exists yet; the next indexed lookup builds it from all keys.
            let indexed = len >= stringIndexThreshold()
            let token = if indexed then collObjectIndexKey key else JsHeap.undefined()
            let index =
                if indexed then collFindIndexed coll keysSlot stringSlot objectSlot keys len key token
                else collFindIndexLinear keys len key
            if index >= 0L then
                if valuesSlot <> 0L then
                    JsHeap.arraySet (JsHeap.hiddenGet coll valuesSlot) index value |> ignore
            else
                JsHeap.arrayPush keys key |> ignore
                if valuesSlot <> 0L then
                    JsHeap.arrayPush (JsHeap.hiddenGet coll valuesSlot) value |> ignore
                if indexed then
                    let len = len + 1L
                    if usable token then
                        JsHeap.internalSetByValue (collIndexTable coll keysSlot objectSlot true) token (JsHeap.int len) |> ignore
                    elif isIndexedString key then
                        JsHeap.internalSetByValue (collIndexTable coll keysSlot stringSlot false) key (JsHeap.int len) |> ignore
                    elif JsHeap.kind key = JsHeap.ValueKind.number then
                        let small = smallIntKeyIndex key
                        if small >= 0L then
                            let smallTable = collSmallIntIndexTable coll keysSlot
                            if isArray smallTable then
                                JsHeap.arraySet smallTable small (JsHeap.int len) |> ignore
                        else
                            let numTable = collNumberIndexTable coll keysSlot
                            if usable numTable then
                                JsHeap.internalSetByValue numTable (JsHeap.toString (normalizedZeroKey key)) (JsHeap.int len) |> ignore
            JsHeap.undefined()

        /// Rebuild the arrays without tombstones and install a new table.
        and collCompact (coll: JsHeap.Value) (keysSlot: int64) (valuesSlot: int64) (stringSlot: int64) (objectSlot: int64) =
            let oldKeys = collKeysOf coll keysSlot
            let len = JsHeap.arrayLength oldKeys
            let newKeys = JsHeap.newArray 0L
            let mutable i = 0L
            if valuesSlot <> 0L then
                let oldValues = JsHeap.hiddenGet coll valuesSlot
                let newValues = JsHeap.newArray 0L
                while i < len do
                    let key = JsHeap.arrayGetIndex oldKeys i
                    if key <> tombstone () then
                        JsHeap.arrayPush newKeys key |> ignore
                        JsHeap.arrayPush newValues (JsHeap.arrayGetIndex oldValues i) |> ignore
                    i <- i + 1L
                JsHeap.hiddenSet coll valuesSlot newValues |> ignore
            else
                while i < len do
                    let key = JsHeap.arrayGetIndex oldKeys i
                    if key <> tombstone () then
                        JsHeap.arrayPush newKeys key |> ignore
                    i <- i + 1L
            JsHeap.hiddenSet coll keysSlot newKeys |> ignore
            JsHeap.hiddenSet coll stringSlot (JsHeap.undefined()) |> ignore
            JsHeap.hiddenSet coll objectSlot (JsHeap.undefined()) |> ignore
            JsHeap.hiddenSet coll JsHeap.HiddenSlot.collectionTombstones (JsHeap.int 0L) |> ignore
            let oldTable = JsHeap.hiddenGet coll JsHeap.HiddenSlot.collectionTable
            let table = newTable (collKeysOf coll keysSlot)
            if isArray oldTable then
                JsHeap.arraySet oldTable 1L table |> ignore
                JsHeap.arraySet oldTable 3L (JsHeap.undefined()) |> ignore
                JsHeap.arraySet oldTable 4L (JsHeap.undefined()) |> ignore
            JsHeap.hiddenSet coll JsHeap.HiddenSlot.collectionTable table |> ignore
            JsHeap.undefined()

        and collRemove (coll: JsHeap.Value) (keysSlot: int64) (valuesSlot: int64) (stringSlot: int64) (objectSlot: int64) (key: JsHeap.Value) =
            let index = collFindIndex coll keysSlot stringSlot objectSlot key
            if index >= 0L then
                let keys = collKeysOf coll keysSlot
                JsHeap.arraySet keys index (tombstone ()) |> ignore
                if valuesSlot <> 0L then
                    JsHeap.arraySet (JsHeap.hiddenGet coll valuesSlot) index (JsHeap.undefined()) |> ignore
                let dead = collTombstones coll + 1L
                JsHeap.hiddenSet coll JsHeap.HiddenSlot.collectionTombstones (JsHeap.int dead) |> ignore
                if dead >= 8L && dead * 2L >= JsHeap.arrayLength keys then
                    collCompact coll keysSlot valuesSlot stringSlot objectSlot |> ignore
                true
            else
                false

        /// A cursor over a collection: an object with the collection, its current
        /// table, the next index and the iteration kind in hidden slots.
        and collCursor (coll: JsHeap.Value) (prototype: JsHeap.Value) (iterationKind: int64) =
            let cursor = JsHeap.newObjectWithPrototype prototype
            JsHeap.hiddenSet cursor JsHeap.HiddenSlot.iteratorSource coll |> ignore
            JsHeap.hiddenSet cursor JsHeap.HiddenSlot.iteratorTable (JsHeap.hiddenGet coll JsHeap.HiddenSlot.collectionTable) |> ignore
            JsHeap.hiddenSet cursor JsHeap.HiddenSlot.iteratorIndex (JsHeap.int 0L) |> ignore
            JsHeap.hiddenSet cursor JsHeap.HiddenSlot.iteratorKind (JsHeap.int iterationKind) |> ignore
            cursor

        /// Step a cursor: the index of the next live entry in the collection's
        /// current arrays, or -1 when there is none. An exhausted cursor drops its
        /// collection, so it stays exhausted whatever is added later.
        and collAdvance (cursor: JsHeap.Value) =
            let coll = JsHeap.hiddenGet cursor JsHeap.HiddenSlot.iteratorSource
            let startTable = JsHeap.hiddenGet cursor JsHeap.HiddenSlot.iteratorTable
            if not (isObjectLike coll) || not (isArray startTable) then
                -1L
            else
                let mutable table = startTable
                let mutable index = JsHeap.intValue (JsHeap.hiddenGet cursor JsHeap.HiddenSlot.iteratorIndex)
                let mutable next = JsHeap.arrayGetIndex table 1L
                while isArray next do
                    if JsHeap.arrayGetIndex table 2L = JsHeap.bool true then
                        index <- 0L
                    else
                        let oldKeys = JsHeap.arrayGetIndex table 0L
                        let oldLen = JsHeap.arrayLength oldKeys
                        let limit = if index < oldLen then index else oldLen
                        let mutable dead = 0L
                        let mutable i = 0L
                        while i < limit do
                            if JsHeap.arrayGetIndex oldKeys i = tombstone () then
                                dead <- dead + 1L
                            i <- i + 1L
                        index <- index - dead
                    table <- next
                    next <- JsHeap.arrayGetIndex table 1L
                let keys = JsHeap.arrayGetIndex table 0L
                let len = JsHeap.arrayLength keys
                while index < len && JsHeap.arrayGetIndex keys index = tombstone () do
                    index <- index + 1L
                if index < len then
                    JsHeap.hiddenSet cursor JsHeap.HiddenSlot.iteratorTable table |> ignore
                    JsHeap.hiddenSet cursor JsHeap.HiddenSlot.iteratorIndex (JsHeap.int (index + 1L)) |> ignore
                    index
                else
                    JsHeap.hiddenSet cursor JsHeap.HiddenSlot.iteratorSource (JsHeap.undefined()) |> ignore
                    JsHeap.hiddenSet cursor JsHeap.HiddenSlot.iteratorTable (JsHeap.undefined()) |> ignore
                    -1L

        and cursorKind (cursor: JsHeap.Value) =
            if JsHeap.kind cursor = JsHeap.ValueKind.object then
                let kindValue = JsHeap.hiddenGet cursor JsHeap.HiddenSlot.iteratorKind
                if JsHeap.kind kindValue = JsHeap.ValueKind.number then JsHeap.intValue kindValue else 0L
            else
                0L

        and throwIncompatibleReceiver () =
            JsHeap.throwValue (typeError (JsHeap.stringLiteral "next method called on incompatible receiver"))

        and throwNotCallable () =
            JsHeap.throwValue (typeError (JsHeap.stringLiteral "callback is not a function"))

        /// AddEntriesFromIterable / the Set-like equivalent, shared by the four
        /// constructors. `adder` is `this.set` / `this.add`, looked up once by the
        /// caller. The iterable is consumed through the shared iteration protocol
        /// and closed when an entry is not an object or the adder throws. When the
        /// adder is the engine's own function the entry is stored directly.
        /// `which`: 1 Map, 2 Set, 3 WeakMap, 4 WeakSet.
        and fillFromIterable
            (target: JsHeap.Value)
            (iterable: JsHeap.Value)
            (adder: JsHeap.Value)
            (originalAdder: JsHeap.Value)
            (which: int64)
            =
            if not ((%JsHeap.isCallableQuotation) adder) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "adder is not a function"))
            else
                let opened =
                    JsHeap.call1
                        (JsHeap.runtimeContextGet Layout.ContextSlot.forofOpen)
                        (JsHeap.undefined())
                        iterable
                // Weak adders can reject a key. Use the protected path to close the iterator.
                let direct = which <= 2L && adder = originalAdder
                let pairs = which = 1L || which = 3L
                let mutable addEntryFn = JsHeap.undefined()
                let mutable index = 0L
                let mutable running = true
                while running do
                    // An array here is one the protocol said may be indexed directly.
                    let item =
                        if isArray opened then
                            if index >= JsHeap.arrayLength opened then tombstone ()
                            elif JsHeap.arrayHasIndex opened index then JsHeap.arrayGetIndex opened index
                            else JsHeap.getByValue opened (JsHeap.int index)
                        else
                            JsHeap.call2
                                (JsHeap.runtimeContextGet Layout.ContextSlot.forofNext)
                                (JsHeap.undefined())
                                opened
                                (JsHeap.int index)
                    if item = tombstone () then
                        running <- false
                    elif pairs && not (isObjectLike item) then
                        JsHeap.call2
                            (JsHeap.runtimeContextGet Layout.ContextSlot.forofClose)
                            (JsHeap.undefined())
                            opened
                            (JsHeap.bool true)
                        |> ignore
                        JsHeap.throwValue (typeError (JsHeap.stringLiteral "Iterator value is not an entry object")) |> ignore
                    elif direct && not pairs then
                        setAdd target item |> ignore
                    else
                        if not pairs then
                            JsHeap.call1Protected adder target item |> ignore
                        elif isArray item && JsHeap.arrayHasIndex item 0L && JsHeap.arrayHasIndex item 1L then
                            let key = JsHeap.arrayGetIndex item 0L
                            let value = JsHeap.arrayGetIndex item 1L
                            if direct then mapSet target key value |> ignore
                            else JsHeap.call2Protected adder target key value |> ignore
                        else
                            if not (usable addEntryFn) then
                                addEntryFn <- JsHeap.functionValue addEntry (JsHeap.nameLiteral "addEntry")
                            JsHeap.call2Protected addEntryFn target adder item |> ignore
                        if JsHeap.hasException() then
                            let error = JsHeap.takeException()
                            JsHeap.call2
                                (JsHeap.runtimeContextGet Layout.ContextSlot.forofClose)
                                (JsHeap.undefined())
                                opened
                                (JsHeap.bool true)
                            |> ignore
                            JsHeap.throwValue error |> ignore
                    index <- index + 1L
                target

        and mapCall (_receiver: JsHeap.Value) =
            JsHeap.throwValue (typeError (JsHeap.stringLiteral "Constructor Map requires 'new'"))

        and setCall (_receiver: JsHeap.Value) =
            JsHeap.throwValue (typeError (JsHeap.stringLiteral "Constructor Set requires 'new'"))

        and weakMapCall (_receiver: JsHeap.Value) =
            JsHeap.throwValue (typeError (JsHeap.stringLiteral "Constructor WeakMap requires 'new'"))

        and weakSetCall (_receiver: JsHeap.Value) =
            JsHeap.throwValue (typeError (JsHeap.stringLiteral "Constructor WeakSet requires 'new'"))

        and installCollectionConstructor (ctor: JsHeap.Value) (impl: JsHeap.Value) =
            let proto = JsHeap.get ctor (JsHeap.nameLiteral "prototype")
            JsHeap.hiddenSet ctor JsHeap.HiddenSlot.constructImplementation impl |> ignore
            JsHeap.hiddenSet ctor JsHeap.HiddenSlot.constructDefaultPrototype proto |> ignore

        // ---- Map ---------------------------------------------------------------

        and mapSet (thisArg: JsHeap.Value) (key: JsHeap.Value) (value: JsHeap.Value) =
            collPut
                thisArg
                JsHeap.HiddenSlot.mapKeys
                JsHeap.HiddenSlot.mapValues
                JsHeap.HiddenSlot.mapStringIndex
                JsHeap.HiddenSlot.mapObjectIndex
                key
                value
            |> ignore
            thisArg

        and mapFindIndex (thisArg: JsHeap.Value) (key: JsHeap.Value) =
            collFindIndex
                thisArg
                JsHeap.HiddenSlot.mapKeys
                JsHeap.HiddenSlot.mapStringIndex
                JsHeap.HiddenSlot.mapObjectIndex
                key

        and mapGet (thisArg: JsHeap.Value) (key: JsHeap.Value) =
            let index = mapFindIndex thisArg key
            if index >= 0L then
                JsHeap.arrayGetIndex (JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.mapValues) index
            else
                JsHeap.undefined()

        and getOrInsert (target: JsHeap.Value) (rawKey: JsHeap.Value) (arg: JsHeap.Value) (weak: bool) (computed: bool) =
            let keysSlot = if weak then JsHeap.HiddenSlot.weakMapKeys else JsHeap.HiddenSlot.mapKeys
            if not (isObjectLike target && isArray (JsHeap.hiddenGet target keysSlot)) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Incompatible map receiver"))
            elif computed && not ((%JsHeap.isCallableQuotation) arg) then
                throwNotCallable ()
            elif weak && not (canBeHeldWeakly rawKey) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Invalid value used as weak map key"))
            else
                let key = if weak then rawKey else normalizedZeroKey rawKey
                let index = if weak then weakMapFindIndex target key else mapFindIndex target key
                if index >= 0L then
                    let valuesSlot = if weak then JsHeap.HiddenSlot.weakMapValues else JsHeap.HiddenSlot.mapValues
                    JsHeap.arrayGetIndex (JsHeap.hiddenGet target valuesSlot) index
                else
                    let value = if computed then JsHeap.call1 arg (JsHeap.undefined()) key else arg
                    // The callback can insert this key or replace the table. Re-probe on write.
                    if weak then weakMapSet target key value |> ignore
                    else mapSet target key value |> ignore
                    value

        and mapGetOrInsert (target: JsHeap.Value) (key: JsHeap.Value) (value: JsHeap.Value) =
            getOrInsert target key value false false

        and mapGetOrInsertComputed (target: JsHeap.Value) (key: JsHeap.Value) (callback: JsHeap.Value) =
            getOrInsert target key callback false true

        and weakMapGetOrInsert (target: JsHeap.Value) (key: JsHeap.Value) (value: JsHeap.Value) =
            getOrInsert target key value true false

        and weakMapGetOrInsertComputed (target: JsHeap.Value) (key: JsHeap.Value) (callback: JsHeap.Value) =
            getOrInsert target key callback true true

        and mapHas (thisArg: JsHeap.Value) (key: JsHeap.Value) =
            JsHeap.bool (mapFindIndex thisArg key >= 0L)

        and mapDelete (thisArg: JsHeap.Value) (key: JsHeap.Value) =
            JsHeap.bool
                (collRemove
                    thisArg
                    JsHeap.HiddenSlot.mapKeys
                    JsHeap.HiddenSlot.mapValues
                    JsHeap.HiddenSlot.mapStringIndex
                    JsHeap.HiddenSlot.mapObjectIndex
                    key)

        and mapReset (thisArg: JsHeap.Value) =
            collReset
                thisArg
                JsHeap.HiddenSlot.mapKeys
                JsHeap.HiddenSlot.mapValues
                JsHeap.HiddenSlot.mapStringIndex
                JsHeap.HiddenSlot.mapObjectIndex

        and mapClear (thisArg: JsHeap.Value) =
            collKeysOf thisArg JsHeap.HiddenSlot.mapKeys |> ignore
            mapReset thisArg

        and mapSizeGetter (thisArg: JsHeap.Value) =
            JsHeap.int (collSize thisArg JsHeap.HiddenSlot.mapKeys)

        and mapCtor (thisArg: JsHeap.Value) (init: JsHeap.Value) =
            mapReset thisArg |> ignore
            if usable init then
                fillFromIterable
                    thisArg
                    init
                    (JsHeap.getInvokingAccessors thisArg (JsHeap.nameLiteral "set"))
                    (intrinsic JsHeap.IteratorIntrinsic.mapSet)
                    1L
                |> ignore
            thisArg

        and mapForEach (thisArg: JsHeap.Value) (callback: JsHeap.Value) (callbackThis: JsHeap.Value) =
            collKeysOf thisArg JsHeap.HiddenSlot.mapKeys |> ignore
            if not ((%JsHeap.isCallableQuotation) callback) then
                throwNotCallable ()
            else
                let cursor = collCursor thisArg (JsHeap.null_()) 13L
                let mutable running = true
                while running do
                    let index = collAdvance cursor
                    if index < 0L then
                        running <- false
                    else
                        JsHeap.call3
                            callback
                            callbackThis
                            (JsHeap.arrayGetIndex (JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.mapValues) index)
                            (JsHeap.arrayGetIndex (JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.mapKeys) index)
                            thisArg
                        |> ignore
                JsHeap.undefined()

        and mapIterator (thisArg: JsHeap.Value) (iterationKind: int64) =
            collKeysOf thisArg JsHeap.HiddenSlot.mapKeys |> ignore
            collCursor
                thisArg
                (intrinsic JsHeap.IteratorIntrinsic.mapIteratorPrototype)
                iterationKind

        and mapKeys (thisArg: JsHeap.Value) =
            mapIterator thisArg 11L

        and mapValues (thisArg: JsHeap.Value) =
            mapIterator thisArg 12L

        /// Map.prototype.entries, which is also Map.prototype[Symbol.iterator].
        and mapEntries (thisArg: JsHeap.Value) =
            mapIterator thisArg 13L

        /// One step of a Map iterator of a known kind: the next value, or the
        /// tombstone (which is the done sentinel of the iteration protocol).
        and mapIteratorAdvance (cursor: JsHeap.Value) (iterationKind: int64) =
            let source = JsHeap.hiddenGet cursor JsHeap.HiddenSlot.iteratorSource
            let index = collAdvance cursor
            if index < 0L then
                tombstone ()
            elif iterationKind = 11L then
                JsHeap.arrayGetIndex (JsHeap.hiddenGet source JsHeap.HiddenSlot.mapKeys) index
            elif iterationKind = 12L then
                JsHeap.arrayGetIndex (JsHeap.hiddenGet source JsHeap.HiddenSlot.mapValues) index
            else
                makePair
                    (JsHeap.arrayGetIndex (JsHeap.hiddenGet source JsHeap.HiddenSlot.mapKeys) index)
                    (JsHeap.arrayGetIndex (JsHeap.hiddenGet source JsHeap.HiddenSlot.mapValues) index)

        /// %MapIteratorPrototype%.next, shared by the three kinds.
        and mapIteratorNext (thisArg: JsHeap.Value) =
            let iterationKind = cursorKind thisArg
            if iterationKind < 11L || iterationKind > 13L then
                throwIncompatibleReceiver ()
            else
                let value = mapIteratorAdvance thisArg iterationKind
                if value = tombstone () then iteratorResult (JsHeap.undefined()) true
                else iteratorResult value false

        /// Internal step for the iteration protocol (IteratorIntrinsic.mapIteratorStep);
        /// the caller has checked that `this` is a Map iterator.
        and mapIteratorStep (thisArg: JsHeap.Value) =
            mapIteratorAdvance thisArg (cursorKind thisArg)

        // ---- Set ---------------------------------------------------------------

        and setAdd (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            collPut
                thisArg
                JsHeap.HiddenSlot.setItems
                0L
                JsHeap.HiddenSlot.setStringIndex
                JsHeap.HiddenSlot.setObjectIndex
                value
                value
            |> ignore
            thisArg

        and setHas (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            JsHeap.bool
                (collFindIndex
                    thisArg
                    JsHeap.HiddenSlot.setItems
                    JsHeap.HiddenSlot.setStringIndex
                    JsHeap.HiddenSlot.setObjectIndex
                    value
                 >= 0L)

        and setDelete (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            JsHeap.bool
                (collRemove
                    thisArg
                    JsHeap.HiddenSlot.setItems
                    0L
                    JsHeap.HiddenSlot.setStringIndex
                    JsHeap.HiddenSlot.setObjectIndex
                    value)

        and setReset (thisArg: JsHeap.Value) =
            collReset
                thisArg
                JsHeap.HiddenSlot.setItems
                0L
                JsHeap.HiddenSlot.setStringIndex
                JsHeap.HiddenSlot.setObjectIndex

        and setClear (thisArg: JsHeap.Value) =
            collKeysOf thisArg JsHeap.HiddenSlot.setItems |> ignore
            setReset thisArg

        and setSizeGetter (thisArg: JsHeap.Value) =
            JsHeap.int (collSize thisArg JsHeap.HiddenSlot.setItems)

        and setCtor (thisArg: JsHeap.Value) (init: JsHeap.Value) =
            setReset thisArg |> ignore
            if usable init then
                fillFromIterable
                    thisArg
                    init
                    (JsHeap.getInvokingAccessors thisArg (JsHeap.nameLiteral "add"))
                    (intrinsic JsHeap.IteratorIntrinsic.setAdd)
                    2L
                |> ignore
            thisArg

        and setForEach (thisArg: JsHeap.Value) (callback: JsHeap.Value) (callbackThis: JsHeap.Value) =
            collKeysOf thisArg JsHeap.HiddenSlot.setItems |> ignore
            if not ((%JsHeap.isCallableQuotation) callback) then
                throwNotCallable ()
            else
                let cursor = collCursor thisArg (JsHeap.null_()) 22L
                let mutable running = true
                while running do
                    let index = collAdvance cursor
                    if index < 0L then
                        running <- false
                    else
                        let value = JsHeap.arrayGetIndex (JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.setItems) index
                        JsHeap.call3 callback callbackThis value value thisArg |> ignore
                JsHeap.undefined()

        and setIterator (thisArg: JsHeap.Value) (iterationKind: int64) =
            collKeysOf thisArg JsHeap.HiddenSlot.setItems |> ignore
            collCursor
                thisArg
                (intrinsic JsHeap.IteratorIntrinsic.setIteratorPrototype)
                iterationKind

        /// Set.prototype.values: also `keys` and Set.prototype[Symbol.iterator].
        and setValues (thisArg: JsHeap.Value) =
            setIterator thisArg 22L

        and setEntries (thisArg: JsHeap.Value) =
            setIterator thisArg 23L

        and setIteratorAdvance (cursor: JsHeap.Value) (iterationKind: int64) =
            let source = JsHeap.hiddenGet cursor JsHeap.HiddenSlot.iteratorSource
            let index = collAdvance cursor
            if index < 0L then
                tombstone ()
            else
                let value = JsHeap.arrayGetIndex (JsHeap.hiddenGet source JsHeap.HiddenSlot.setItems) index
                if iterationKind = 22L then value else makePair value value

        /// %SetIteratorPrototype%.next, shared by the two kinds.
        and setIteratorNext (thisArg: JsHeap.Value) =
            let iterationKind = cursorKind thisArg
            if iterationKind < 22L || iterationKind > 23L then
                throwIncompatibleReceiver ()
            else
                let value = setIteratorAdvance thisArg iterationKind
                if value = tombstone () then iteratorResult (JsHeap.undefined()) true
                else iteratorResult value false

        /// Internal step for the iteration protocol (IteratorIntrinsic.setIteratorStep).
        and setIteratorStep (thisArg: JsHeap.Value) =
            setIteratorAdvance thisArg (cursorKind thisArg)

        and weakCollectionKeysOf (target: JsHeap.Value) (keysSlot: int64) =
            JsHeap.hiddenGet target keysSlot

        and weakMapKeysOf (map: JsHeap.Value) =
            weakCollectionKeysOf map JsHeap.HiddenSlot.weakMapKeys

        and weakMapValuesOf (map: JsHeap.Value) =
            JsHeap.hiddenGet map JsHeap.HiddenSlot.weakMapValues

        and weakCollectionObjectIndexThreshold () =
            8L

        and weakCollectionObjectKey (key: JsHeap.Value) =
            let existing = JsHeap.hiddenGet key JsHeap.HiddenSlot.weakCollectionObjectKey
            if JsHeap.kind existing = JsHeap.ValueKind.string then
                existing
            else
                let globalObj = ensureGlobalAliases()
                let nextValue = JsHeap.hiddenGet globalObj JsHeap.HiddenSlot.weakCollectionNextObjectKey
                let next =
                    if JsHeap.kind nextValue = JsHeap.ValueKind.number then
                        JsHeap.intValue nextValue
                    else
                        1L
                let keyText = JsHeap.concat (JsHeap.stringLiteral "o") (JsHeap.toString (JsHeap.int next))
                JsHeap.hiddenSet key JsHeap.HiddenSlot.weakCollectionObjectKey keyText |> ignore
                JsHeap.hiddenSet globalObj JsHeap.HiddenSlot.weakCollectionNextObjectKey (JsHeap.int (next + 1L)) |> ignore
                keyText

        and buildWeakCollectionObjectIndexTable (target: JsHeap.Value) (keysSlot: int64) (indexSlot: int64) =
            let table = newStringIndexTable()
            let keys = weakCollectionKeysOf target keysSlot
            let len = JsHeap.arrayLength keys
            let mutable i = 0L
            while i < len do
                let key = JsHeap.arrayGetIndex keys i
                if isObjectLike key then
                    JsHeap.internalSetByValue table (weakCollectionObjectKey key) (JsHeap.int (i + 1L)) |> ignore
                i <- i + 1L
            JsHeap.hiddenSet target indexSlot table |> ignore
            table

        and ensureWeakCollectionObjectIndexTable (target: JsHeap.Value) (keysSlot: int64) (indexSlot: int64) =
            let table = JsHeap.hiddenGet target indexSlot
            if usable table then
                table
            else
                buildWeakCollectionObjectIndexTable target keysSlot indexSlot

        and setWeakCollectionObjectIndex (target: JsHeap.Value) (keysSlot: int64) (indexSlot: int64) (key: JsHeap.Value) (index: int64) =
            if isObjectLike key then
                let keys = weakCollectionKeysOf target keysSlot
                if JsHeap.arrayLength keys >= weakCollectionObjectIndexThreshold() then
                    let table = ensureWeakCollectionObjectIndexTable target keysSlot indexSlot
                    JsHeap.internalSetByValue table (weakCollectionObjectKey key) (JsHeap.int (index + 1L)) |> ignore
            JsHeap.undefined()

        and findWeakCollectionObjectIndex (target: JsHeap.Value) (keysSlot: int64) (indexSlot: int64) (key: JsHeap.Value) (keys: JsHeap.Value) =
            if not (isObjectLike key) then
                -1L
            else
                let table = ensureWeakCollectionObjectIndexTable target keysSlot indexSlot
                let indexValue = JsHeap.internalGetByValue table (weakCollectionObjectKey key)
                if JsHeap.kind indexValue = JsHeap.ValueKind.number then
                    let index = JsHeap.intValue indexValue - 1L
                    if index >= 0L && index < JsHeap.arrayLength keys && truthy (JsHeap.strictEquals (JsHeap.arrayGetIndex keys index) key) then
                        index
                    else
                        -1L
                else
                    -1L

        and initWeakMapStorage (target: JsHeap.Value) =
            JsHeap.hiddenSet target JsHeap.HiddenSlot.weakMapKeys (JsHeap.newArray 0L) |> ignore
            JsHeap.hiddenSet target JsHeap.HiddenSlot.weakMapValues (JsHeap.newArray 0L) |> ignore
            JsHeap.hiddenSet target JsHeap.HiddenSlot.weakMapObjectIndex (JsHeap.undefined()) |> ignore
            target

        and weakCollectionFindIndexLinear (keys: JsHeap.Value) (key: JsHeap.Value) =
            let len = JsHeap.arrayLength keys
            let mutable i = 0L
            let mutable found = -1L
            while i < len && found < 0L do
                if truthy (JsHeap.strictEquals (JsHeap.arrayGetIndex keys i) key) then
                    found <- i
                i <- i + 1L
            found

        and weakCollectionFindIndex (target: JsHeap.Value) (keysSlot: int64) (indexSlot: int64) (key: JsHeap.Value) =
            // Validate the receiver even when the key would be an immediate miss.
            let keys = if isObjectLike target then weakCollectionKeysOf target keysSlot else JsHeap.undefined()
            if not (isArray keys) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Incompatible weak collection receiver")) |> ignore
            // Symbols have no object identity slot and never enter the object index.
            if isSymbol key then
                weakCollectionFindIndexLinear keys key
            elif not (isObjectLike key) then
                -1L
            else
                if JsHeap.arrayLength keys >= weakCollectionObjectIndexThreshold() then
                    findWeakCollectionObjectIndex target keysSlot indexSlot key keys
                else
                    weakCollectionFindIndexLinear keys key

        /// Rebuild or clear the weak-collection object index after removing an entry via `removeAt`.
        and syncWeakCollectionObjectIndexAfterRemove (target: JsHeap.Value) (keysSlot: int64) (indexSlot: int64) (keys: JsHeap.Value) =
            if usable (JsHeap.hiddenGet target indexSlot) then
                if JsHeap.arrayLength keys >= weakCollectionObjectIndexThreshold() then
                    buildWeakCollectionObjectIndexTable target keysSlot indexSlot |> ignore
                else
                    JsHeap.hiddenSet target indexSlot (JsHeap.undefined()) |> ignore

        and weakMapFindIndex (target: JsHeap.Value) (key: JsHeap.Value) =
            weakCollectionFindIndex target JsHeap.HiddenSlot.weakMapKeys JsHeap.HiddenSlot.weakMapObjectIndex key

        and weakMapSet (thisArg: JsHeap.Value) (key: JsHeap.Value) (value: JsHeap.Value) =
            if not (canBeHeldWeakly key) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Invalid value used as weak map key")) |> ignore
            else
                let index = weakMapFindIndex thisArg key
                let values = weakMapValuesOf thisArg
                if index >= 0L then
                    JsHeap.arraySet values index value |> ignore
                else
                    let keys = weakMapKeysOf thisArg
                    JsHeap.arrayPush keys key |> ignore
                    JsHeap.arrayPush values value |> ignore
                    setWeakCollectionObjectIndex
                        thisArg
                        JsHeap.HiddenSlot.weakMapKeys
                        JsHeap.HiddenSlot.weakMapObjectIndex
                        key
                        (JsHeap.arrayLength keys - 1L)
                    |> ignore
            thisArg

        and weakMapGet (thisArg: JsHeap.Value) (key: JsHeap.Value) =
            let index = weakMapFindIndex thisArg key
            if index >= 0L then JsHeap.arrayGetIndex (weakMapValuesOf thisArg) index else JsHeap.undefined()

        and weakMapHas (thisArg: JsHeap.Value) (key: JsHeap.Value) =
            JsHeap.bool (weakMapFindIndex thisArg key >= 0L)

        and weakMapDelete (thisArg: JsHeap.Value) (key: JsHeap.Value) =
            let index = weakMapFindIndex thisArg key
            if index >= 0L then
                let keys = weakMapKeysOf thisArg
                let values = weakMapValuesOf thisArg
                removeAt keys index |> ignore
                removeAt values index |> ignore
                syncWeakCollectionObjectIndexAfterRemove
                    thisArg
                    JsHeap.HiddenSlot.weakMapKeys
                    JsHeap.HiddenSlot.weakMapObjectIndex
                    keys
                JsHeap.bool true
            else
                JsHeap.bool false

        and weakMapCtor (thisArg: JsHeap.Value) (init: JsHeap.Value) =
            initWeakMapStorage thisArg |> ignore
            if usable init then
                fillFromIterable
                    thisArg
                    init
                    (JsHeap.getInvokingAccessors thisArg (JsHeap.nameLiteral "set"))
                    (intrinsic JsHeap.IteratorIntrinsic.weakMapSet)
                    3L
                |> ignore
            thisArg

        and weakSetItemsOf (set: JsHeap.Value) =
            weakCollectionKeysOf set JsHeap.HiddenSlot.weakSetItems

        and initWeakSetStorage (target: JsHeap.Value) =
            JsHeap.hiddenSet target JsHeap.HiddenSlot.weakSetItems (JsHeap.newArray 0L) |> ignore
            JsHeap.hiddenSet target JsHeap.HiddenSlot.setObjectIndex (JsHeap.undefined()) |> ignore
            target

        and weakSetFindIndex (target: JsHeap.Value) (value: JsHeap.Value) =
            weakCollectionFindIndex target JsHeap.HiddenSlot.weakSetItems JsHeap.HiddenSlot.setObjectIndex value

        and weakSetAdd (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            if not (canBeHeldWeakly value) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Invalid value used in weak set")) |> ignore
            elif weakSetFindIndex thisArg value < 0L then
                let items = weakSetItemsOf thisArg
                JsHeap.arrayPush items value |> ignore
                setWeakCollectionObjectIndex
                    thisArg
                    JsHeap.HiddenSlot.weakSetItems
                    JsHeap.HiddenSlot.setObjectIndex
                    value
                    (JsHeap.arrayLength items - 1L)
                |> ignore
            thisArg

        and weakSetHas (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            JsHeap.bool (weakSetFindIndex thisArg value >= 0L)

        and weakSetDelete (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            let index = weakSetFindIndex thisArg value
            if index >= 0L then
                let items = weakSetItemsOf thisArg
                removeAt items index |> ignore
                syncWeakCollectionObjectIndexAfterRemove
                    thisArg
                    JsHeap.HiddenSlot.weakSetItems
                    JsHeap.HiddenSlot.setObjectIndex
                    items
                JsHeap.bool true
            else
                JsHeap.bool false

        and weakSetCtor (thisArg: JsHeap.Value) (init: JsHeap.Value) =
            initWeakSetStorage thisArg |> ignore
            if usable init then
                fillFromIterable
                    thisArg
                    init
                    (JsHeap.getInvokingAccessors thisArg (JsHeap.nameLiteral "add"))
                    (intrinsic JsHeap.IteratorIntrinsic.weakSetAdd)
                    4L
                |> ignore
            thisArg

        and weakRefCtor (thisArg: JsHeap.Value) (target: JsHeap.Value) =
            if not (canBeHeldWeakly target) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Invalid value used as weak ref target"))
            else
                JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.weakRefTarget target |> ignore
                thisArg

        and weakRefDeref (thisArg: JsHeap.Value) =
            if JsHeap.kind thisArg <> JsHeap.ValueKind.object then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Method WeakRef.prototype.deref called on incompatible receiver"))
            else
                let target = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.weakRefTarget
                if JsHeap.kind target = JsHeap.ValueKind.undefined then
                    JsHeap.throwValue (typeError (JsHeap.stringLiteral "Method WeakRef.prototype.deref called on incompatible receiver"))
                else
                    target

        and requireFinalizationRegistryCells (thisArg: JsHeap.Value) (methodName: JsHeap.Value) =
            if JsHeap.kind thisArg <> JsHeap.ValueKind.object
               || not (isFunction (JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.finalizationRegistryCallback)) then
                JsHeap.throwValue (typeError (JsHeap.concat (JsHeap.stringLiteral "Method FinalizationRegistry.prototype.") (JsHeap.concat methodName (JsHeap.stringLiteral " called on incompatible receiver"))))
            else
                let cells = JsHeap.hiddenGet thisArg JsHeap.HiddenSlot.finalizationRegistryCells
                if isArray cells then cells else JsHeap.newArray 0L

        and finalizationRegistryCtor (thisArg: JsHeap.Value) (cleanupCallback: JsHeap.Value) =
            if not (isFunction cleanupCallback) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "FinalizationRegistry cleanup callback must be callable"))
            else
                JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.finalizationRegistryCallback cleanupCallback |> ignore
                JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.finalizationRegistryCells (JsHeap.newArray 0L) |> ignore
                thisArg

        and finalizationRegistryRegister (thisArg: JsHeap.Value) (target: JsHeap.Value) (heldValue: JsHeap.Value) (unregisterToken: JsHeap.Value) =
            let cells = requireFinalizationRegistryCells thisArg (JsHeap.stringLiteral "register")
            if not (canBeHeldWeakly target) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Invalid value used as FinalizationRegistry target"))
            elif truthy (JsHeap.sameValue target heldValue) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "FinalizationRegistry target and heldValue cannot be the same"))
            elif JsHeap.kind unregisterToken <> JsHeap.ValueKind.undefined && not (canBeHeldWeakly unregisterToken) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Invalid value used as FinalizationRegistry unregisterToken"))
            else
                let cell = JsHeap.newArray 3L
                JsHeap.arraySet cell 0L target |> ignore
                JsHeap.arraySet cell 1L heldValue |> ignore
                JsHeap.arraySet cell 2L unregisterToken |> ignore
                JsHeap.arrayPush cells cell |> ignore
                JsHeap.undefined()

        and finalizationRegistryUnregister (thisArg: JsHeap.Value) (unregisterToken: JsHeap.Value) =
            let cells = requireFinalizationRegistryCells thisArg (JsHeap.stringLiteral "unregister")
            if not (canBeHeldWeakly unregisterToken) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Invalid value used as FinalizationRegistry unregisterToken"))
            else
                let mutable removed = false
                let mutable i = JsHeap.arrayLength cells - 1L
                while i >= 0L do
                    let cell = JsHeap.arrayGetIndex cells i
                    if truthy (JsHeap.sameValue (JsHeap.arrayGetIndex cell 2L) unregisterToken) then
                        removeAt cells i |> ignore
                        removed <- true
                    i <- i - 1L
                JsHeap.bool removed

        // The tombstone must exist before the first collection is used; the
        // iteration protocol module (installed later) keeps the one it finds.
        if JsHeap.kind (tombstone ()) <> JsHeap.ValueKind.object then
            JsHeap.runtimeContextSet Layout.ContextSlot.forofDone (JsHeap.newObject()) |> ignore
        let intrinsics = iteratorIntrinsics ()

        let mapClass =
            JsClass.defineNamedClass<MapBrand, _>
                (JsHeap.nameLiteral "Map")
                (JsHeap.nameLiteral "Map")
                mapCall
                (objectPrototypeValue())
        installCollectionConstructor (JsClass.classConstructor mapClass)
            (JsHeap.functionValue mapCtor (JsHeap.nameLiteral "Map"))

        mapClass
        |> JsClass.classPrototype
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "set") (JsHeap.nameLiteral "Map.prototype.set") mapSet
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "get") (JsHeap.nameLiteral "Map.prototype.get") mapGet
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "getOrInsert") (JsHeap.nameLiteral "Map.prototype.getOrInsert") mapGetOrInsert
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "getOrInsertComputed") (JsHeap.nameLiteral "Map.prototype.getOrInsertComputed") mapGetOrInsertComputed
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "has") (JsHeap.nameLiteral "Map.prototype.has") mapHas
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "delete") (JsHeap.nameLiteral "Map.prototype.delete") mapDelete
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "clear") (JsHeap.nameLiteral "Map.prototype.clear") mapClear
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "forEach") (JsHeap.nameLiteral "Map.prototype.forEach") mapForEach
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "keys") (JsHeap.nameLiteral "keys") mapKeys
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "values") (JsHeap.nameLiteral "values") mapValues
        |> JsClass.prototypeValue
        |> ignore

        // `entries` and @@iterator are one function object; `size` is an accessor on
        // the prototype, never an own property of an instance.
        let mapProto = JsClass.prototypeValue (JsClass.classPrototype mapClass)
        let mapEntriesFn = JsHeap.functionValue mapEntries (JsHeap.nameLiteral "entries")
        JsObjectDef.ofValue<MapBrand> mapProto
        |> JsObjectDef.defineProperty (JsHeap.nameLiteral "entries") mapEntriesFn true false true
        |> JsObjectDef.defineProperty (JsHeap.nameLiteral "@@1") mapEntriesFn true false true
        |> JsObjectDef.defineProperty (JsHeap.nameLiteral "@@3") (JsHeap.stringLiteral "Map") false false true
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "size")
            (JsHeap.functionValue mapSizeGetter (JsHeap.nameLiteral "get size"))
            (JsHeap.undefined())
            false
            true
        |> JsObjectDef.value
        |> ignore
        JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.mapSet (JsHeap.get mapProto (JsHeap.nameLiteral "set")) |> ignore

        // %MapIteratorPrototype%: own `next` and @@toStringTag, inheriting @@iterator.
        let mapIteratorProto = JsHeap.newObjectWithPrototype (iteratorPrototype ())
        let mapIteratorNextFn = JsHeap.functionValue mapIteratorNext (JsHeap.nameLiteral "next")
        JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.mapIteratorNext mapIteratorNextFn |> ignore
        JsHeap.arraySet
            intrinsics
            JsHeap.IteratorIntrinsic.mapIteratorStep
            (JsHeap.functionValue mapIteratorStep (JsHeap.nameLiteral "mapIteratorStep"))
        |> ignore
        JsObjectDef.ofValue<MapIteratorPrototypeBrand> mapIteratorProto
        |> JsObjectDef.defineProperty (JsHeap.nameLiteral "next") mapIteratorNextFn true false true
        |> JsObjectDef.defineProperty (JsHeap.nameLiteral "@@3") (JsHeap.stringLiteral "Map Iterator") false false true
        |> JsObjectDef.value
        |> ignore
        JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.mapIteratorPrototype mapIteratorProto |> ignore

        let setClass =
            JsClass.defineNamedClass<SetBrand, _>
                (JsHeap.nameLiteral "Set")
                (JsHeap.nameLiteral "Set")
                setCall
                (objectPrototypeValue())
        installCollectionConstructor (JsClass.classConstructor setClass)
            (JsHeap.functionValue setCtor (JsHeap.nameLiteral "Set"))

        setClass
        |> JsClass.classPrototype
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "add") (JsHeap.nameLiteral "Set.prototype.add") setAdd
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "has") (JsHeap.nameLiteral "Set.prototype.has") setHas
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "delete") (JsHeap.nameLiteral "Set.prototype.delete") setDelete
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "clear") (JsHeap.nameLiteral "Set.prototype.clear") setClear
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "forEach") (JsHeap.nameLiteral "Set.prototype.forEach") setForEach
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "entries") (JsHeap.nameLiteral "entries") setEntries
        |> JsClass.prototypeValue
        |> ignore

        // `values`, `keys` and @@iterator are one function object.
        let setProto = JsClass.prototypeValue (JsClass.classPrototype setClass)
        let rangeErrorCtor = JsHeap.get (JsHeap.globalThis()) (JsHeap.nameLiteral "RangeError")

        // GetSetRecord observes size, has and keys once, in that order, even for
        // operations that can answer immediately from the sizes.
        let rec setLikeSize (other: JsHeap.Value) =
            if not (isObjectLike other) then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Expected a set-like object")) |> ignore
            let size = JsHeap.coerce_toPrimitive (JsHeap.getInvokingAccessors other (JsHeap.nameLiteral "size")) 1L
            if JsHeap.kind size = JsHeap.ValueKind.bigint || JsHeap.kind size = JsHeap.ValueKind.other then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Invalid set size")) |> ignore
            let bits = JsHeap.float64Bits size
            let magnitude = bits &&& 9223372036854775807L
            if magnitude > 9218868437227405312L then
                JsHeap.throwValue (typeError (JsHeap.stringLiteral "Set size is NaN")) |> ignore
            if bits < 0L && magnitude >= 4607182418800017408L then
                JsHeap.throwValue (JsHeap.call1 rangeErrorCtor (JsHeap.undefined()) (JsHeap.stringLiteral "Negative set size")) |> ignore
            if magnitude >>> 52 >= 1076L then 9007199254740992L else Float.toInt bits

        and copySetData (source: JsHeap.Value) (target: JsHeap.Value) =
            let items = collKeysOf source JsHeap.HiddenSlot.setItems
            let len = JsHeap.arrayLength items
            let mutable i = 0L
            while i < len do
                let key = JsHeap.arrayGetIndex items i
                if key <> tombstone () then setAdd target key |> ignore
                i <- i + 1L

        and closeSetKeys (iterator: JsHeap.Value) =
            let finish = JsHeap.getInvokingAccessors iterator (JsHeap.nameLiteral "return")
            if usable finish then
                let result = JsHeap.call0 finish iterator
                if not (isObjectLike result) then
                    JsHeap.throwValue (typeError (JsHeap.stringLiteral "Iterator return result is not an object")) |> ignore

        and composeSet (source: JsHeap.Value) (other: JsHeap.Value) (op: int64) =
            collKeysOf source JsHeap.HiddenSlot.setItems |> ignore
            let size = setLikeSize other
            let has = JsHeap.getInvokingAccessors other (JsHeap.nameLiteral "has")
            if not ((%JsHeap.isCallableQuotation) has) then throwNotCallable () |> ignore
            let keys = JsHeap.getInvokingAccessors other (JsHeap.nameLiteral "keys")
            if not ((%JsHeap.isCallableQuotation) keys) then throwNotCallable () |> ignore
            let ownSize = collSize source JsHeap.HiddenSlot.setItems
            if (op = SetOp.isSubsetOf && ownSize > size) || (op = SetOp.isSupersetOf && ownSize < size) then
                JsHeap.bool false
            else
                let predicate = op = SetOp.isSubsetOf || op = SetOp.isSupersetOf || op = SetOp.isDisjointFrom
                let result = if predicate then JsHeap.undefined() else JsHeap.newObjectWithPrototype setProto
                if not predicate then
                    setReset result |> ignore
                    if op <> SetOp.intersection then copySetData source result
                let mutable answer = true
                let mutable running = true
                if op = SetOp.isSubsetOf || (ownSize <= size && (op = SetOp.isDisjointFrom || op = SetOp.intersection || op = SetOp.difference)) then
                    // Difference walks its snapshot. The others follow live updates
                    // to the receiver, including clear and delete/reinsert in has().
                    let baseSet = if op = SetOp.difference then result else source
                    let cursor = collCursor baseSet (JsHeap.null_()) 22L
                    while running do
                        let key = setIteratorAdvance cursor 22L
                        if key = tombstone () then running <- false
                        else
                            let present = truthy (JsHeap.call1 has other key)
                            if predicate then
                                answer <- if op = SetOp.isSubsetOf then present else not present
                                running <- answer
                            elif present then
                                if op = SetOp.difference then setDelete result key |> ignore
                                else setAdd result key |> ignore
                else
                    let iterator = JsHeap.call0 keys other
                    if not (isObjectLike iterator) then
                        JsHeap.throwValue (typeError (JsHeap.stringLiteral "keys must return an iterator")) |> ignore
                    let next = JsHeap.getInvokingAccessors iterator (JsHeap.nameLiteral "next")
                    while running do
                        let step = JsHeap.call0 next iterator
                        if not (isObjectLike step) then
                            JsHeap.throwValue (typeError (JsHeap.stringLiteral "Iterator result is not an object")) |> ignore
                        if truthy (JsHeap.getInvokingAccessors step (JsHeap.nameLiteral "done")) then running <- false
                        else
                            let key = JsHeap.getInvokingAccessors step (JsHeap.nameLiteral "value")
                            if op = SetOp.union then setAdd result key |> ignore
                            elif op = SetOp.difference then setDelete result key |> ignore
                            else
                                let present = setHas source key = JsHeap.bool true
                                if predicate then
                                    answer <- if op = SetOp.isSupersetOf then present else not present
                                    if not answer then
                                        closeSetKeys iterator
                                        running <- false
                                elif op = SetOp.symmetricDifference then
                                    if present then setDelete result key |> ignore
                                    else setAdd result key |> ignore
                                elif present then setAdd result key |> ignore
                if predicate then JsHeap.bool answer else result

        and union (receiver: JsHeap.Value) (other: JsHeap.Value) = composeSet receiver other SetOp.union
        and intersection (receiver: JsHeap.Value) (other: JsHeap.Value) = composeSet receiver other SetOp.intersection
        and difference (receiver: JsHeap.Value) (other: JsHeap.Value) = composeSet receiver other SetOp.difference
        and symmetricDifference (receiver: JsHeap.Value) (other: JsHeap.Value) = composeSet receiver other SetOp.symmetricDifference
        and isSubsetOf (receiver: JsHeap.Value) (other: JsHeap.Value) = composeSet receiver other SetOp.isSubsetOf
        and isSupersetOf (receiver: JsHeap.Value) (other: JsHeap.Value) = composeSet receiver other SetOp.isSupersetOf
        and isDisjointFrom (receiver: JsHeap.Value) (other: JsHeap.Value) = composeSet receiver other SetOp.isDisjointFrom

        let setValuesFn = JsHeap.functionValue setValues (JsHeap.nameLiteral "values")
        JsObjectDef.ofValue<SetBrand> setProto
        |> JsObjectDef.defineMethod (JsHeap.nameLiteral "union") union
        |> JsObjectDef.defineMethod (JsHeap.nameLiteral "intersection") intersection
        |> JsObjectDef.defineMethod (JsHeap.nameLiteral "difference") difference
        |> JsObjectDef.defineMethod (JsHeap.nameLiteral "symmetricDifference") symmetricDifference
        |> JsObjectDef.defineMethod (JsHeap.nameLiteral "isSubsetOf") isSubsetOf
        |> JsObjectDef.defineMethod (JsHeap.nameLiteral "isSupersetOf") isSupersetOf
        |> JsObjectDef.defineMethod (JsHeap.nameLiteral "isDisjointFrom") isDisjointFrom
        |> JsObjectDef.defineProperty (JsHeap.nameLiteral "values") setValuesFn true false true
        |> JsObjectDef.defineProperty (JsHeap.nameLiteral "keys") setValuesFn true false true
        |> JsObjectDef.defineProperty (JsHeap.nameLiteral "@@1") setValuesFn true false true
        |> JsObjectDef.defineProperty (JsHeap.nameLiteral "@@3") (JsHeap.stringLiteral "Set") false false true
        |> JsObjectDef.defineAccessor
            (JsHeap.nameLiteral "size")
            (JsHeap.functionValue setSizeGetter (JsHeap.nameLiteral "get size"))
            (JsHeap.undefined())
            false
            true
        |> JsObjectDef.value
        |> ignore
        JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.setAdd (JsHeap.get setProto (JsHeap.nameLiteral "add")) |> ignore

        // %SetIteratorPrototype%
        let setIteratorProto = JsHeap.newObjectWithPrototype (iteratorPrototype ())
        let setIteratorNextFn = JsHeap.functionValue setIteratorNext (JsHeap.nameLiteral "next")
        JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.setIteratorNext setIteratorNextFn |> ignore
        JsHeap.arraySet
            intrinsics
            JsHeap.IteratorIntrinsic.setIteratorStep
            (JsHeap.functionValue setIteratorStep (JsHeap.nameLiteral "setIteratorStep"))
        |> ignore
        JsObjectDef.ofValue<SetIteratorPrototypeBrand> setIteratorProto
        |> JsObjectDef.defineProperty (JsHeap.nameLiteral "next") setIteratorNextFn true false true
        |> JsObjectDef.defineProperty (JsHeap.nameLiteral "@@3") (JsHeap.stringLiteral "Set Iterator") false false true
        |> JsObjectDef.value
        |> ignore
        JsHeap.arraySet intrinsics JsHeap.IteratorIntrinsic.setIteratorPrototype setIteratorProto |> ignore

        let weakMapClass =
            JsClass.defineNamedClass<WeakMapBrand, _>
                (JsHeap.nameLiteral "WeakMap")
                (JsHeap.nameLiteral "WeakMap")
                weakMapCall
                (objectPrototypeValue())
        installCollectionConstructor (JsClass.classConstructor weakMapClass)
            (JsHeap.functionValue weakMapCtor (JsHeap.nameLiteral "WeakMap"))

        weakMapClass
        |> JsClass.classPrototype
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "set") (JsHeap.nameLiteral "WeakMap.prototype.set") weakMapSet
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "get") (JsHeap.nameLiteral "WeakMap.prototype.get") weakMapGet
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "getOrInsert") (JsHeap.nameLiteral "WeakMap.prototype.getOrInsert") weakMapGetOrInsert
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "getOrInsertComputed") (JsHeap.nameLiteral "WeakMap.prototype.getOrInsertComputed") weakMapGetOrInsertComputed
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "has") (JsHeap.nameLiteral "WeakMap.prototype.has") weakMapHas
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "delete") (JsHeap.nameLiteral "WeakMap.prototype.delete") weakMapDelete
        |> JsClass.prototypeValue
        |> JsObjectDef.ofValue<WeakMapBrand>
        |> JsObjectDef.defineProperty (JsHeap.nameLiteral "@@3") (JsHeap.stringLiteral "WeakMap") false false true
        |> ignore
        JsHeap.arraySet
            intrinsics
            JsHeap.IteratorIntrinsic.weakMapSet
            (JsHeap.get (JsClass.prototypeValue (JsClass.classPrototype weakMapClass)) (JsHeap.nameLiteral "set"))
        |> ignore

        let weakSetClass =
            JsClass.defineNamedClass<WeakSetBrand, _>
                (JsHeap.nameLiteral "WeakSet")
                (JsHeap.nameLiteral "WeakSet")
                weakSetCall
                (objectPrototypeValue())
        installCollectionConstructor (JsClass.classConstructor weakSetClass)
            (JsHeap.functionValue weakSetCtor (JsHeap.nameLiteral "WeakSet"))

        weakSetClass
        |> JsClass.classPrototype
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "add") (JsHeap.nameLiteral "WeakSet.prototype.add") weakSetAdd
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "has") (JsHeap.nameLiteral "WeakSet.prototype.has") weakSetHas
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "delete") (JsHeap.nameLiteral "WeakSet.prototype.delete") weakSetDelete
        |> JsClass.prototypeValue
        |> JsObjectDef.ofValue<WeakSetBrand>
        |> JsObjectDef.defineProperty (JsHeap.nameLiteral "@@3") (JsHeap.stringLiteral "WeakSet") false false true
        |> ignore
        JsHeap.arraySet
            intrinsics
            JsHeap.IteratorIntrinsic.weakSetAdd
            (JsHeap.get (JsClass.prototypeValue (JsClass.classPrototype weakSetClass)) (JsHeap.nameLiteral "add"))
        |> ignore

        let weakRefClass =
            JsClass.defineNamedClass<WeakRefBrand, _>
                (JsHeap.nameLiteral "WeakRef")
                (JsHeap.nameLiteral "WeakRef")
                weakRefCtor
                (objectPrototypeValue())

        weakRefClass
        |> JsClass.classPrototype
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "deref") (JsHeap.nameLiteral "deref") weakRefDeref
        |> JsClass.prototypeValue
        |> ignore

        let weakRefProto = JsClass.prototypeValue (JsClass.classPrototype weakRefClass)
        JsObjectDef.ofValue<WeakRefBrand> weakRefProto
        |> JsObjectDef.defineProperty (JsHeap.nameLiteral "@@3") (JsHeap.stringLiteral "WeakRef") false false true
        |> JsObjectDef.value
        |> ignore

        let finalizationRegistryClass =
            JsClass.defineNamedClass<FinalizationRegistryBrand, _>
                (JsHeap.nameLiteral "FinalizationRegistry")
                (JsHeap.nameLiteral "FinalizationRegistry")
                finalizationRegistryCtor
                (objectPrototypeValue())

        finalizationRegistryClass
        |> JsClass.classPrototype
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "register") (JsHeap.nameLiteral "register") finalizationRegistryRegister
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "unregister") (JsHeap.nameLiteral "unregister") finalizationRegistryUnregister
        |> JsClass.prototypeValue
        |> ignore

        let finalizationRegistryProto = JsClass.prototypeValue (JsClass.classPrototype finalizationRegistryClass)
        JsObjectDef.ofValue<FinalizationRegistryBrand> finalizationRegistryProto
        |> JsObjectDef.defineProperty (JsHeap.nameLiteral "@@3") (JsHeap.stringLiteral "FinalizationRegistry") false false true
        |> JsObjectDef.value
        |> ignore
        let registerFn = JsHeap.get finalizationRegistryProto (JsHeap.nameLiteral "register")
        if isFunction registerFn then
            let metaTriple = JsHeap.newArray 0L
            JsHeap.arrayPush metaTriple registerFn |> ignore
            JsHeap.arrayPush metaTriple (JsHeap.stringLiteral "register") |> ignore
            JsHeap.arrayPush metaTriple (JsHeap.int 2L) |> ignore
            JsHeap.functionMetaSet metaTriple |> ignore

        publish (JsHeap.nameLiteral "Map") (JsClass.classConstructor mapClass) |> ignore
        publish (JsHeap.nameLiteral "Set") (JsClass.classConstructor setClass) |> ignore
        publish (JsHeap.nameLiteral "WeakMap") (JsClass.classConstructor weakMapClass) |> ignore
        publish (JsHeap.nameLiteral "WeakSet") (JsClass.classConstructor weakSetClass) |> ignore
        publish (JsHeap.nameLiteral "WeakRef") (JsClass.classConstructor weakRefClass) |> ignore
        publish (JsHeap.nameLiteral "FinalizationRegistry") (JsClass.classConstructor finalizationRegistryClass)
    @>
