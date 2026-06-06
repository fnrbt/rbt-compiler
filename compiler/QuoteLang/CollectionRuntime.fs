/// GC-mode QuoteLang collection runtime.
///
/// The collection objects, callbacks, and iterators live in compiled QuoteLang.
/// Managed code installs the quotation but does not inspect collection storage,
/// JS values, iterator state, or callback functions.
module Js.QuoteLang.CollectionRuntime

open Microsoft.FSharp.Quotations
module JsClass = Js.QuoteLang.JsClass
module JsHeap = Js.QuoteLang.JsHeap

type MapBrand = MapBrand
type SetBrand = SetBrand
type WeakMapBrand = WeakMapBrand
type WeakSetBrand = WeakSetBrand

let collectionGlobalsQuotation : Expr<JsHeap.Value> =
    <@
        let rec isUndefinedOrNull (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.undefined || kind = JsHeap.ValueKind.null_

        and usable (value: JsHeap.Value) =
            not (isUndefinedOrNull value)

        and isFunction (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.function_

        and isArray (value: JsHeap.Value) =
            JsHeap.kind value = JsHeap.ValueKind.array

        and isObjectLike (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.object || kind = JsHeap.ValueKind.array || kind = JsHeap.ValueKind.function_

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
            JsHeap.defineOwnData globalObj name value |> ignore
            JsHeap.setGlobal name value |> ignore
            value

        and objectPrototypeValue () =
            let objectCtor = JsHeap.get (ensureGlobalAliases()) (JsHeap.nameLiteral "Object")
            let prototype = JsHeap.get objectCtor (JsHeap.nameLiteral "prototype")
            if usable prototype then prototype else JsHeap.null_()

        and setSize (target: JsHeap.Value) (size: int64) =
            JsHeap.defineOwnData target (JsHeap.nameLiteral "size") (JsHeap.int size) |> ignore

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

        and pairEntryKey (entry: JsHeap.Value) =
            if isArray entry then JsHeap.arrayGetIndex entry 0L else JsHeap.getByValue entry (JsHeap.int 0L)

        and pairEntryValue (entry: JsHeap.Value) =
            if isArray entry then JsHeap.arrayGetIndex entry 1L else JsHeap.getByValue entry (JsHeap.int 1L)

        and iteratorIdentity (thisArg: JsHeap.Value) =
            thisArg

        and iteratorResult (value: JsHeap.Value) (done_: bool) =
            let result = JsHeap.newObject()
            JsHeap.defineOwnData result (JsHeap.nameLiteral "value") value |> ignore
            JsHeap.defineOwnData result (JsHeap.nameLiteral "done") (JsHeap.bool done_) |> ignore
            result

        and attachIteratorMethods (iterator: JsHeap.Value) (nextFn: JsHeap.Value) =
            JsHeap.defineOwnData iterator (JsHeap.nameLiteral "next") nextFn |> ignore
            JsHeap.defineOwnData
                iterator
                (JsHeap.nameLiteral "@@1")
                (JsHeap.functionValue iteratorIdentity (JsHeap.nameLiteral "iterator.@@1"))
            |> ignore
            iterator

        and iteratorIndexOf (iterator: JsHeap.Value) =
            let indexValue = JsHeap.hiddenGet iterator JsHeap.HiddenSlot.iteratorIndex
            if JsHeap.kind indexValue = JsHeap.ValueKind.number then JsHeap.intValue indexValue else 0L

        and setIteratorIndex (iterator: JsHeap.Value) (index: int64) =
            JsHeap.hiddenSet iterator JsHeap.HiddenSlot.iteratorIndex (JsHeap.int index) |> ignore

        and iteratorSourceOf (iterator: JsHeap.Value) =
            JsHeap.hiddenGet iterator JsHeap.HiddenSlot.iteratorSource

        and initIterator (source: JsHeap.Value) (nextFn: JsHeap.Value) =
            let iterator = JsHeap.newObject()
            JsHeap.hiddenSet iterator JsHeap.HiddenSlot.iteratorSource source |> ignore
            JsHeap.hiddenSet iterator JsHeap.HiddenSlot.iteratorIndex (JsHeap.int 0L) |> ignore
            attachIteratorMethods iterator nextFn

        and mapKeysOf (map: JsHeap.Value) =
            let keys = JsHeap.hiddenGet map JsHeap.HiddenSlot.mapKeys
            if usable keys then keys else JsHeap.newArray 0L

        and mapValuesOf (map: JsHeap.Value) =
            let values = JsHeap.hiddenGet map JsHeap.HiddenSlot.mapValues
            if usable values then values else JsHeap.newArray 0L

        and newStringIndexTable () =
            JsHeap.newObjectWithPrototype (JsHeap.null_())

        and stringIndexThreshold () =
            8L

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

        and mapStringIndexTableOf (map: JsHeap.Value) =
            JsHeap.hiddenGet map JsHeap.HiddenSlot.mapStringIndex

        and mapObjectIndexTableOf (map: JsHeap.Value) =
            JsHeap.hiddenGet map JsHeap.HiddenSlot.mapObjectIndex

        and ensureMapStringIndexTable (map: JsHeap.Value) =
            let table = JsHeap.hiddenGet map JsHeap.HiddenSlot.mapStringIndex
            if usable table then
                table
            else
                let created = newStringIndexTable()
                let keys = mapKeysOf map
                let len = JsHeap.arrayLength keys
                let mutable i = 0L
                while i < len do
                    let key = JsHeap.arrayGetIndex keys i
                    if isIndexedString key then
                        JsHeap.internalSetByValue created key (JsHeap.int (i + 1L)) |> ignore
                    i <- i + 1L
                JsHeap.hiddenSet map JsHeap.HiddenSlot.mapStringIndex created |> ignore
                created

        and rebuildMapStringIndexTable (map: JsHeap.Value) =
            let table = newStringIndexTable()
            let keys = mapKeysOf map
            let len = JsHeap.arrayLength keys
            let mutable i = 0L
            while i < len do
                let key = JsHeap.arrayGetIndex keys i
                if isIndexedString key then
                    JsHeap.internalSetByValue table key (JsHeap.int (i + 1L)) |> ignore
                i <- i + 1L
            JsHeap.hiddenSet map JsHeap.HiddenSlot.mapStringIndex table |> ignore
            table

        and ensureMapObjectIndexTable (map: JsHeap.Value) =
            let table = JsHeap.hiddenGet map JsHeap.HiddenSlot.mapObjectIndex
            if usable table then
                table
            else
                let created = newStringIndexTable()
                let keys = mapKeysOf map
                let len = JsHeap.arrayLength keys
                let mutable i = 0L
                while i < len do
                    let key = JsHeap.arrayGetIndex keys i
                    if isObjectLike key then
                        JsHeap.internalSetByValue created (weakCollectionObjectKey key) (JsHeap.int (i + 1L)) |> ignore
                    i <- i + 1L
                JsHeap.hiddenSet map JsHeap.HiddenSlot.mapObjectIndex created |> ignore
                created

        and rebuildMapObjectIndexTable (map: JsHeap.Value) =
            let table = newStringIndexTable()
            let keys = mapKeysOf map
            let len = JsHeap.arrayLength keys
            let mutable i = 0L
            while i < len do
                let key = JsHeap.arrayGetIndex keys i
                if isObjectLike key then
                    JsHeap.internalSetByValue table (weakCollectionObjectKey key) (JsHeap.int (i + 1L)) |> ignore
                i <- i + 1L
            JsHeap.hiddenSet map JsHeap.HiddenSlot.mapObjectIndex table |> ignore
            table

        and setMapStringIndex (map: JsHeap.Value) (key: JsHeap.Value) (index: int64) =
            if isIndexedString key then
                let keys = mapKeysOf map
                if JsHeap.arrayLength keys >= stringIndexThreshold() then
                    let table = ensureMapStringIndexTable map
                    JsHeap.internalSetByValue table key (JsHeap.int (index + 1L)) |> ignore
            JsHeap.undefined()

        and setMapObjectIndex (map: JsHeap.Value) (key: JsHeap.Value) (index: int64) =
            if isObjectLike key then
                let keys = mapKeysOf map
                if JsHeap.arrayLength keys >= stringIndexThreshold() then
                    let table = ensureMapObjectIndexTable map
                    JsHeap.internalSetByValue table (weakCollectionObjectKey key) (JsHeap.int (index + 1L)) |> ignore
            JsHeap.undefined()

        and findMapStringIndex (map: JsHeap.Value) (key: JsHeap.Value) (keys: JsHeap.Value) =
            if not (isIndexedString key) then
                -1L
            else
                let table = ensureMapStringIndexTable map
                let indexValue = JsHeap.internalGetByValue table key
                if JsHeap.kind indexValue = JsHeap.ValueKind.number then
                    let index = JsHeap.intValue indexValue - 1L
                    if index >= 0L && index < JsHeap.arrayLength keys && sameValueZero (JsHeap.arrayGetIndex keys index) key then
                        index
                    else
                        -1L
                else
                    -1L

        and findMapObjectIndex (map: JsHeap.Value) (key: JsHeap.Value) (keys: JsHeap.Value) =
            if not (isObjectLike key) then
                -1L
            else
                let table = ensureMapObjectIndexTable map
                let indexValue = JsHeap.internalGetByValue table (weakCollectionObjectKey key)
                if JsHeap.kind indexValue = JsHeap.ValueKind.number then
                    let index = JsHeap.intValue indexValue - 1L
                    if index >= 0L && index < JsHeap.arrayLength keys && truthy (JsHeap.strictEquals (JsHeap.arrayGetIndex keys index) key) then
                        index
                    else
                        -1L
                else
                    -1L

        and initMapStorage (target: JsHeap.Value) =
            JsHeap.hiddenSet target JsHeap.HiddenSlot.mapKeys (JsHeap.newArray 0L) |> ignore
            JsHeap.hiddenSet target JsHeap.HiddenSlot.mapValues (JsHeap.newArray 0L) |> ignore
            JsHeap.hiddenSet target JsHeap.HiddenSlot.mapStringIndex (JsHeap.undefined()) |> ignore
            JsHeap.hiddenSet target JsHeap.HiddenSlot.mapObjectIndex (JsHeap.undefined()) |> ignore
            setSize target 0L
            target

        and mapFindIndexLinear (keys: JsHeap.Value) (key: JsHeap.Value) =
            let len = JsHeap.arrayLength keys
            let mutable i = 0L
            let mutable found = -1L
            while i < len && found < 0L do
                if sameValueZero (JsHeap.arrayGetIndex keys i) key then
                    found <- i
                i <- i + 1L
            found

        and mapFindIndex (target: JsHeap.Value) (key: JsHeap.Value) =
            let keys = mapKeysOf target
            let len = JsHeap.arrayLength keys
            if isIndexedString key && len >= stringIndexThreshold() then
                findMapStringIndex target key keys
            elif isObjectLike key && len >= stringIndexThreshold() then
                findMapObjectIndex target key keys
            else
                mapFindIndexLinear keys key

        and mapSet (thisArg: JsHeap.Value) (key: JsHeap.Value) (value: JsHeap.Value) =
            let keys = mapKeysOf thisArg
            let values = mapValuesOf thisArg
            let index = mapFindIndex thisArg key
            if index >= 0L then
                JsHeap.arraySet values index value |> ignore
            else
                JsHeap.arrayPush keys key |> ignore
                JsHeap.arrayPush values value |> ignore
                setMapStringIndex thisArg key (JsHeap.arrayLength keys - 1L) |> ignore
                setMapObjectIndex thisArg key (JsHeap.arrayLength keys - 1L) |> ignore
                setSize thisArg (JsHeap.arrayLength keys)
            thisArg

        and mapGet (thisArg: JsHeap.Value) (key: JsHeap.Value) =
            let index = mapFindIndex thisArg key
            if index >= 0L then JsHeap.arrayGetIndex (mapValuesOf thisArg) index else JsHeap.undefined()

        and mapHas (thisArg: JsHeap.Value) (key: JsHeap.Value) =
            JsHeap.bool (mapFindIndex thisArg key >= 0L)

        and mapDelete (thisArg: JsHeap.Value) (key: JsHeap.Value) =
            let index = mapFindIndex thisArg key
            if index >= 0L then
                let keys = mapKeysOf thisArg
                let values = mapValuesOf thisArg
                removeAt keys index |> ignore
                removeAt values index |> ignore
                if usable (mapStringIndexTableOf thisArg) then
                    if JsHeap.arrayLength keys >= stringIndexThreshold() then
                        rebuildMapStringIndexTable thisArg |> ignore
                    else
                        JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.mapStringIndex (JsHeap.undefined()) |> ignore
                if usable (mapObjectIndexTableOf thisArg) then
                    if JsHeap.arrayLength keys >= stringIndexThreshold() then
                        rebuildMapObjectIndexTable thisArg |> ignore
                    else
                        JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.mapObjectIndex (JsHeap.undefined()) |> ignore
                setSize thisArg (JsHeap.arrayLength keys)
                JsHeap.bool true
            else
                JsHeap.bool false

        and mapClear (thisArg: JsHeap.Value) =
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.mapKeys (JsHeap.newArray 0L) |> ignore
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.mapValues (JsHeap.newArray 0L) |> ignore
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.mapStringIndex (JsHeap.undefined()) |> ignore
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.mapObjectIndex (JsHeap.undefined()) |> ignore
            setSize thisArg 0L
            JsHeap.undefined()

        and addMapEntry (target: JsHeap.Value) (entry: JsHeap.Value) =
            if usable entry then
                mapSet
                    target
                    (pairEntryKey entry)
                    (pairEntryValue entry)
                |> ignore
            JsHeap.undefined()

        and addMapArrayEntries (target: JsHeap.Value) (entries: JsHeap.Value) =
            let len = JsHeap.arrayLength entries
            let mutable i = 0L
            while i < len do
                addMapEntry target (JsHeap.arrayGetIndex entries i) |> ignore
                i <- i + 1L
            JsHeap.undefined()

        and addMapIteratorEntries (target: JsHeap.Value) (iterable: JsHeap.Value) =
            let iteratorFn = JsHeap.get iterable (JsHeap.nameLiteral "@@1")
            let iterator = if isFunction iteratorFn then JsHeap.call0 iteratorFn iterable else iterable
            let nextFn = JsHeap.get iterator (JsHeap.nameLiteral "next")
            if isFunction nextFn then
                let mutable done_ = false
                while not done_ do
                    let step = JsHeap.call0 nextFn iterator
                    if truthy (JsHeap.get step (JsHeap.nameLiteral "done")) then
                        done_ <- true
                    else
                        addMapEntry target (JsHeap.get step (JsHeap.nameLiteral "value")) |> ignore
            JsHeap.undefined()

        and mapCtor (thisArg: JsHeap.Value) (init: JsHeap.Value) =
            initMapStorage thisArg |> ignore
            if usable init then
                if isArray init then
                    addMapArrayEntries thisArg init |> ignore
                else
                    addMapIteratorEntries thisArg init |> ignore
            thisArg

        and mapForEach (thisArg: JsHeap.Value) (callback: JsHeap.Value) (callbackThis: JsHeap.Value) =
            if isFunction callback then
                let keys = mapKeysOf thisArg
                let values = mapValuesOf thisArg
                let len = JsHeap.arrayLength keys
                let mutable i = 0L
                while i < len do
                    JsHeap.call3
                        callback
                        callbackThis
                        (JsHeap.arrayGetIndex values i)
                        (JsHeap.arrayGetIndex keys i)
                        thisArg
                    |> ignore
                    i <- i + 1L
            JsHeap.undefined()

        and mapEntriesNext (thisArg: JsHeap.Value) =
            let source = iteratorSourceOf thisArg
            let index = iteratorIndexOf thisArg
            let keys = mapKeysOf source
            let values = mapValuesOf source
            let len = JsHeap.arrayLength keys
            if index < len then
                let pair = makePair (JsHeap.arrayGetIndex keys index) (JsHeap.arrayGetIndex values index)
                setIteratorIndex thisArg (index + 1L)
                iteratorResult pair false
            else
                iteratorResult (JsHeap.undefined()) true

        and mapEntries (thisArg: JsHeap.Value) =
            initIterator
                thisArg
                (JsHeap.functionValue mapEntriesNext (JsHeap.nameLiteral "Map.entries.next"))

        and mapKeysNext (thisArg: JsHeap.Value) =
            let source = iteratorSourceOf thisArg
            let index = iteratorIndexOf thisArg
            let keys = mapKeysOf source
            let len = JsHeap.arrayLength keys
            if index < len then
                let value = JsHeap.arrayGetIndex keys index
                setIteratorIndex thisArg (index + 1L)
                iteratorResult value false
            else
                iteratorResult (JsHeap.undefined()) true

        and mapKeys (thisArg: JsHeap.Value) =
            initIterator
                thisArg
                (JsHeap.functionValue mapKeysNext (JsHeap.nameLiteral "Map.keys.next"))

        and mapValuesNext (thisArg: JsHeap.Value) =
            let source = iteratorSourceOf thisArg
            let index = iteratorIndexOf thisArg
            let values = mapValuesOf source
            let len = JsHeap.arrayLength values
            if index < len then
                let value = JsHeap.arrayGetIndex values index
                setIteratorIndex thisArg (index + 1L)
                iteratorResult value false
            else
                iteratorResult (JsHeap.undefined()) true

        and mapValues (thisArg: JsHeap.Value) =
            initIterator
                thisArg
                (JsHeap.functionValue mapValuesNext (JsHeap.nameLiteral "Map.values.next"))

        and setItemsOf (set: JsHeap.Value) =
            let items = JsHeap.hiddenGet set JsHeap.HiddenSlot.setItems
            if usable items then items else JsHeap.newArray 0L

        and setStringIndexTableOf (set: JsHeap.Value) =
            JsHeap.hiddenGet set JsHeap.HiddenSlot.setStringIndex

        and setObjectIndexTableOf (set: JsHeap.Value) =
            JsHeap.hiddenGet set JsHeap.HiddenSlot.setObjectIndex

        and ensureSetStringIndexTable (set: JsHeap.Value) =
            let table = JsHeap.hiddenGet set JsHeap.HiddenSlot.setStringIndex
            if usable table then
                table
            else
                let created = newStringIndexTable()
                let items = setItemsOf set
                let len = JsHeap.arrayLength items
                let mutable i = 0L
                while i < len do
                    let value = JsHeap.arrayGetIndex items i
                    if isIndexedString value then
                        JsHeap.internalSetByValue created value (JsHeap.int (i + 1L)) |> ignore
                    i <- i + 1L
                JsHeap.hiddenSet set JsHeap.HiddenSlot.setStringIndex created |> ignore
                created

        and rebuildSetStringIndexTable (set: JsHeap.Value) =
            let table = newStringIndexTable()
            let items = setItemsOf set
            let len = JsHeap.arrayLength items
            let mutable i = 0L
            while i < len do
                let value = JsHeap.arrayGetIndex items i
                if isIndexedString value then
                    JsHeap.internalSetByValue table value (JsHeap.int (i + 1L)) |> ignore
                i <- i + 1L
            JsHeap.hiddenSet set JsHeap.HiddenSlot.setStringIndex table |> ignore
            table

        and ensureSetObjectIndexTable (set: JsHeap.Value) =
            let table = JsHeap.hiddenGet set JsHeap.HiddenSlot.setObjectIndex
            if usable table then
                table
            else
                let created = newStringIndexTable()
                let items = setItemsOf set
                let len = JsHeap.arrayLength items
                let mutable i = 0L
                while i < len do
                    let value = JsHeap.arrayGetIndex items i
                    if isObjectLike value then
                        JsHeap.internalSetByValue created (weakCollectionObjectKey value) (JsHeap.int (i + 1L)) |> ignore
                    i <- i + 1L
                JsHeap.hiddenSet set JsHeap.HiddenSlot.setObjectIndex created |> ignore
                created

        and rebuildSetObjectIndexTable (set: JsHeap.Value) =
            let table = newStringIndexTable()
            let items = setItemsOf set
            let len = JsHeap.arrayLength items
            let mutable i = 0L
            while i < len do
                let value = JsHeap.arrayGetIndex items i
                if isObjectLike value then
                    JsHeap.internalSetByValue table (weakCollectionObjectKey value) (JsHeap.int (i + 1L)) |> ignore
                i <- i + 1L
            JsHeap.hiddenSet set JsHeap.HiddenSlot.setObjectIndex table |> ignore
            table

        and setSetStringIndex (set: JsHeap.Value) (value: JsHeap.Value) (index: int64) =
            if isIndexedString value then
                let items = setItemsOf set
                if JsHeap.arrayLength items >= stringIndexThreshold() then
                    let table = ensureSetStringIndexTable set
                    JsHeap.internalSetByValue table value (JsHeap.int (index + 1L)) |> ignore
            JsHeap.undefined()

        and setSetObjectIndex (set: JsHeap.Value) (value: JsHeap.Value) (index: int64) =
            if isObjectLike value then
                let items = setItemsOf set
                if JsHeap.arrayLength items >= stringIndexThreshold() then
                    let table = ensureSetObjectIndexTable set
                    JsHeap.internalSetByValue table (weakCollectionObjectKey value) (JsHeap.int (index + 1L)) |> ignore
            JsHeap.undefined()

        and findSetStringIndex (set: JsHeap.Value) (value: JsHeap.Value) (items: JsHeap.Value) =
            if not (isIndexedString value) then
                -1L
            else
                let table = ensureSetStringIndexTable set
                let indexValue = JsHeap.internalGetByValue table value
                if JsHeap.kind indexValue = JsHeap.ValueKind.number then
                    let index = JsHeap.intValue indexValue - 1L
                    if index >= 0L && index < JsHeap.arrayLength items && sameValueZero (JsHeap.arrayGetIndex items index) value then
                        index
                    else
                        -1L
                else
                    -1L

        and findSetObjectIndex (set: JsHeap.Value) (value: JsHeap.Value) (items: JsHeap.Value) =
            if not (isObjectLike value) then
                -1L
            else
                let table = ensureSetObjectIndexTable set
                let indexValue = JsHeap.internalGetByValue table (weakCollectionObjectKey value)
                if JsHeap.kind indexValue = JsHeap.ValueKind.number then
                    let index = JsHeap.intValue indexValue - 1L
                    if index >= 0L && index < JsHeap.arrayLength items && truthy (JsHeap.strictEquals (JsHeap.arrayGetIndex items index) value) then
                        index
                    else
                        -1L
                else
                    -1L

        and initSetStorage (target: JsHeap.Value) =
            JsHeap.hiddenSet target JsHeap.HiddenSlot.setItems (JsHeap.newArray 0L) |> ignore
            JsHeap.hiddenSet target JsHeap.HiddenSlot.setStringIndex (JsHeap.undefined()) |> ignore
            JsHeap.hiddenSet target JsHeap.HiddenSlot.setObjectIndex (JsHeap.undefined()) |> ignore
            setSize target 0L
            target

        and setFindIndexLinear (items: JsHeap.Value) (value: JsHeap.Value) =
            let len = JsHeap.arrayLength items
            let mutable i = 0L
            let mutable found = -1L
            while i < len && found < 0L do
                if sameValueZero (JsHeap.arrayGetIndex items i) value then
                    found <- i
                i <- i + 1L
            found

        and setFindIndex (target: JsHeap.Value) (value: JsHeap.Value) =
            let items = setItemsOf target
            let len = JsHeap.arrayLength items
            if isIndexedString value && len >= stringIndexThreshold() then
                findSetStringIndex target value items
            elif isObjectLike value && len >= stringIndexThreshold() then
                findSetObjectIndex target value items
            else
                setFindIndexLinear items value

        and setAdd (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            if setFindIndex thisArg value < 0L then
                let items = setItemsOf thisArg
                JsHeap.arrayPush items value |> ignore
                setSetStringIndex thisArg value (JsHeap.arrayLength items - 1L) |> ignore
                setSetObjectIndex thisArg value (JsHeap.arrayLength items - 1L) |> ignore
                setSize thisArg (JsHeap.arrayLength items)
            thisArg

        and setHas (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            JsHeap.bool (setFindIndex thisArg value >= 0L)

        and setDelete (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            let index = setFindIndex thisArg value
            if index >= 0L then
                let items = setItemsOf thisArg
                removeAt items index |> ignore
                if usable (setStringIndexTableOf thisArg) then
                    if JsHeap.arrayLength items >= stringIndexThreshold() then
                        rebuildSetStringIndexTable thisArg |> ignore
                    else
                        JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.setStringIndex (JsHeap.undefined()) |> ignore
                if usable (setObjectIndexTableOf thisArg) then
                    if JsHeap.arrayLength items >= stringIndexThreshold() then
                        rebuildSetObjectIndexTable thisArg |> ignore
                    else
                        JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.setObjectIndex (JsHeap.undefined()) |> ignore
                setSize thisArg (JsHeap.arrayLength items)
                JsHeap.bool true
            else
                JsHeap.bool false

        and setClear (thisArg: JsHeap.Value) =
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.setItems (JsHeap.newArray 0L) |> ignore
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.setStringIndex (JsHeap.undefined()) |> ignore
            JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.setObjectIndex (JsHeap.undefined()) |> ignore
            setSize thisArg 0L
            JsHeap.undefined()

        and addSetArrayValues (target: JsHeap.Value) (values: JsHeap.Value) =
            let len = JsHeap.arrayLength values
            let mutable i = 0L
            while i < len do
                setAdd target (JsHeap.arrayGetIndex values i) |> ignore
                i <- i + 1L
            JsHeap.undefined()

        and addSetIteratorValues (target: JsHeap.Value) (iterable: JsHeap.Value) =
            let iteratorFn = JsHeap.get iterable (JsHeap.nameLiteral "@@1")
            let iterator = if isFunction iteratorFn then JsHeap.call0 iteratorFn iterable else iterable
            let nextFn = JsHeap.get iterator (JsHeap.nameLiteral "next")
            if isFunction nextFn then
                let mutable done_ = false
                while not done_ do
                    let step = JsHeap.call0 nextFn iterator
                    if truthy (JsHeap.get step (JsHeap.nameLiteral "done")) then
                        done_ <- true
                    else
                        setAdd target (JsHeap.get step (JsHeap.nameLiteral "value")) |> ignore
            JsHeap.undefined()

        and setCtor (thisArg: JsHeap.Value) (init: JsHeap.Value) =
            initSetStorage thisArg |> ignore
            if usable init then
                if isArray init then
                    addSetArrayValues thisArg init |> ignore
                else
                    addSetIteratorValues thisArg init |> ignore
            thisArg

        and setForEach (thisArg: JsHeap.Value) (callback: JsHeap.Value) (callbackThis: JsHeap.Value) =
            if isFunction callback then
                let items = setItemsOf thisArg
                let len = JsHeap.arrayLength items
                let mutable i = 0L
                while i < len do
                    let value = JsHeap.arrayGetIndex items i
                    JsHeap.call3 callback callbackThis value value thisArg |> ignore
                    i <- i + 1L
            JsHeap.undefined()

        and setValuesNext (thisArg: JsHeap.Value) =
            let source = iteratorSourceOf thisArg
            let index = iteratorIndexOf thisArg
            let items = setItemsOf source
            let len = JsHeap.arrayLength items
            if index < len then
                let value = JsHeap.arrayGetIndex items index
                setIteratorIndex thisArg (index + 1L)
                iteratorResult value false
            else
                iteratorResult (JsHeap.undefined()) true

        and setValues (thisArg: JsHeap.Value) =
            initIterator
                thisArg
                (JsHeap.functionValue setValuesNext (JsHeap.nameLiteral "Set.values.next"))

        and setEntriesNext (thisArg: JsHeap.Value) =
            let source = iteratorSourceOf thisArg
            let index = iteratorIndexOf thisArg
            let items = setItemsOf source
            let len = JsHeap.arrayLength items
            if index < len then
                let value = JsHeap.arrayGetIndex items index
                setIteratorIndex thisArg (index + 1L)
                iteratorResult (makePair value value) false
            else
                iteratorResult (JsHeap.undefined()) true

        and setEntries (thisArg: JsHeap.Value) =
            initIterator
                thisArg
                (JsHeap.functionValue setEntriesNext (JsHeap.nameLiteral "Set.entries.next"))

        and weakMapKeysOf (map: JsHeap.Value) =
            let keys = JsHeap.hiddenGet map JsHeap.HiddenSlot.weakMapKeys
            if usable keys then keys else JsHeap.newArray 0L

        and weakMapValuesOf (map: JsHeap.Value) =
            let values = JsHeap.hiddenGet map JsHeap.HiddenSlot.weakMapValues
            if usable values then values else JsHeap.newArray 0L

        and weakMapObjectIndexThreshold () =
            8L

        and weakMapObjectIndexTableOf (map: JsHeap.Value) =
            JsHeap.hiddenGet map JsHeap.HiddenSlot.weakMapObjectIndex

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
                let keyText = JsHeap.toString (JsHeap.int next)
                JsHeap.hiddenSet key JsHeap.HiddenSlot.weakCollectionObjectKey keyText |> ignore
                JsHeap.hiddenSet globalObj JsHeap.HiddenSlot.weakCollectionNextObjectKey (JsHeap.int (next + 1L)) |> ignore
                keyText

        and ensureWeakMapObjectIndexTable (map: JsHeap.Value) =
            let table = JsHeap.hiddenGet map JsHeap.HiddenSlot.weakMapObjectIndex
            if usable table then
                table
            else
                let created = newStringIndexTable()
                let keys = weakMapKeysOf map
                let len = JsHeap.arrayLength keys
                let mutable i = 0L
                while i < len do
                    let key = JsHeap.arrayGetIndex keys i
                    if isObjectLike key then
                        JsHeap.internalSetByValue created (weakCollectionObjectKey key) (JsHeap.int (i + 1L)) |> ignore
                    i <- i + 1L
                JsHeap.hiddenSet map JsHeap.HiddenSlot.weakMapObjectIndex created |> ignore
                created

        and rebuildWeakMapObjectIndexTable (map: JsHeap.Value) =
            let table = newStringIndexTable()
            let keys = weakMapKeysOf map
            let len = JsHeap.arrayLength keys
            let mutable i = 0L
            while i < len do
                let key = JsHeap.arrayGetIndex keys i
                if isObjectLike key then
                    JsHeap.internalSetByValue table (weakCollectionObjectKey key) (JsHeap.int (i + 1L)) |> ignore
                i <- i + 1L
            JsHeap.hiddenSet map JsHeap.HiddenSlot.weakMapObjectIndex table |> ignore
            table

        and setWeakMapObjectIndex (map: JsHeap.Value) (key: JsHeap.Value) (index: int64) =
            if isObjectLike key then
                let keys = weakMapKeysOf map
                if JsHeap.arrayLength keys >= weakMapObjectIndexThreshold() then
                    let table = ensureWeakMapObjectIndexTable map
                    JsHeap.internalSetByValue table (weakCollectionObjectKey key) (JsHeap.int (index + 1L)) |> ignore
            JsHeap.undefined()

        and findWeakMapObjectIndex (map: JsHeap.Value) (key: JsHeap.Value) (keys: JsHeap.Value) =
            if not (isObjectLike key) then
                -1L
            else
                let table = ensureWeakMapObjectIndexTable map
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

        and weakMapFindIndexLinear (keys: JsHeap.Value) (key: JsHeap.Value) =
            let len = JsHeap.arrayLength keys
            let mutable i = 0L
            let mutable found = -1L
            while i < len && found < 0L do
                if truthy (JsHeap.strictEquals (JsHeap.arrayGetIndex keys i) key) then
                    found <- i
                i <- i + 1L
            found

        and weakMapFindIndex (target: JsHeap.Value) (key: JsHeap.Value) =
            if not (isObjectLike key) then
                -1L
            else
                let keys = weakMapKeysOf target
                if JsHeap.arrayLength keys >= weakMapObjectIndexThreshold() then
                    findWeakMapObjectIndex target key keys
                else
                    weakMapFindIndexLinear keys key

        and weakMapSet (thisArg: JsHeap.Value) (key: JsHeap.Value) (value: JsHeap.Value) =
            if isObjectLike key then
                let keys = weakMapKeysOf thisArg
                let values = weakMapValuesOf thisArg
                let index = weakMapFindIndex thisArg key
                if index >= 0L then
                    JsHeap.arraySet values index value |> ignore
                else
                    JsHeap.arrayPush keys key |> ignore
                    JsHeap.arrayPush values value |> ignore
                    setWeakMapObjectIndex thisArg key (JsHeap.arrayLength keys - 1L) |> ignore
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
                if usable (weakMapObjectIndexTableOf thisArg) then
                    if JsHeap.arrayLength keys >= weakMapObjectIndexThreshold() then
                        rebuildWeakMapObjectIndexTable thisArg |> ignore
                    else
                        JsHeap.hiddenSet thisArg JsHeap.HiddenSlot.weakMapObjectIndex (JsHeap.undefined()) |> ignore
                JsHeap.bool true
            else
                JsHeap.bool false

        and addWeakMapEntry (target: JsHeap.Value) (entry: JsHeap.Value) =
            if usable entry then
                weakMapSet
                    target
                    (pairEntryKey entry)
                    (pairEntryValue entry)
                |> ignore
            JsHeap.undefined()

        and addWeakMapArrayEntries (target: JsHeap.Value) (entries: JsHeap.Value) =
            let len = JsHeap.arrayLength entries
            let mutable i = 0L
            while i < len do
                addWeakMapEntry target (JsHeap.arrayGetIndex entries i) |> ignore
                i <- i + 1L
            JsHeap.undefined()

        and addWeakMapIteratorEntries (target: JsHeap.Value) (iterable: JsHeap.Value) =
            let iteratorFn = JsHeap.get iterable (JsHeap.nameLiteral "@@1")
            let iterator = if isFunction iteratorFn then JsHeap.call0 iteratorFn iterable else iterable
            let nextFn = JsHeap.get iterator (JsHeap.nameLiteral "next")
            if isFunction nextFn then
                let mutable done_ = false
                while not done_ do
                    let step = JsHeap.call0 nextFn iterator
                    if truthy (JsHeap.get step (JsHeap.nameLiteral "done")) then
                        done_ <- true
                    else
                        addWeakMapEntry target (JsHeap.get step (JsHeap.nameLiteral "value")) |> ignore
            JsHeap.undefined()

        and weakMapCtor (thisArg: JsHeap.Value) (init: JsHeap.Value) =
            initWeakMapStorage thisArg |> ignore
            if usable init then
                if isArray init then
                    addWeakMapArrayEntries thisArg init |> ignore
                else
                    addWeakMapIteratorEntries thisArg init |> ignore
            thisArg

        and weakSetItemsOf (set: JsHeap.Value) =
            let items = JsHeap.hiddenGet set JsHeap.HiddenSlot.weakSetItems
            if usable items then items else JsHeap.newArray 0L

        and initWeakSetStorage (target: JsHeap.Value) =
            JsHeap.hiddenSet target JsHeap.HiddenSlot.weakSetItems (JsHeap.newArray 0L) |> ignore
            target

        and weakSetFindIndex (target: JsHeap.Value) (value: JsHeap.Value) =
            let items = weakSetItemsOf target
            let len = JsHeap.arrayLength items
            let mutable i = 0L
            let mutable found = -1L
            while i < len && found < 0L do
                if truthy (JsHeap.strictEquals (JsHeap.arrayGetIndex items i) value) then
                    found <- i
                i <- i + 1L
            found

        and weakSetAdd (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            if isObjectLike value && weakSetFindIndex thisArg value < 0L then
                JsHeap.arrayPush (weakSetItemsOf thisArg) value |> ignore
            thisArg

        and weakSetHas (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            JsHeap.bool (weakSetFindIndex thisArg value >= 0L)

        and weakSetDelete (thisArg: JsHeap.Value) (value: JsHeap.Value) =
            let index = weakSetFindIndex thisArg value
            if index >= 0L then
                removeAt (weakSetItemsOf thisArg) index |> ignore
                JsHeap.bool true
            else
                JsHeap.bool false

        and addWeakSetArrayValues (target: JsHeap.Value) (values: JsHeap.Value) =
            let len = JsHeap.arrayLength values
            let mutable i = 0L
            while i < len do
                weakSetAdd target (JsHeap.arrayGetIndex values i) |> ignore
                i <- i + 1L
            JsHeap.undefined()

        and addWeakSetIteratorValues (target: JsHeap.Value) (iterable: JsHeap.Value) =
            let iteratorFn = JsHeap.get iterable (JsHeap.nameLiteral "@@1")
            let iterator = if isFunction iteratorFn then JsHeap.call0 iteratorFn iterable else iterable
            let nextFn = JsHeap.get iterator (JsHeap.nameLiteral "next")
            if isFunction nextFn then
                let mutable done_ = false
                while not done_ do
                    let step = JsHeap.call0 nextFn iterator
                    if truthy (JsHeap.get step (JsHeap.nameLiteral "done")) then
                        done_ <- true
                    else
                        weakSetAdd target (JsHeap.get step (JsHeap.nameLiteral "value")) |> ignore
            JsHeap.undefined()

        and weakSetCtor (thisArg: JsHeap.Value) (init: JsHeap.Value) =
            initWeakSetStorage thisArg |> ignore
            if usable init then
                if isArray init then
                    addWeakSetArrayValues thisArg init |> ignore
                else
                    addWeakSetIteratorValues thisArg init |> ignore
            thisArg

        let mapClass =
            JsClass.defineNamedClass<MapBrand, _>
                (JsHeap.nameLiteral "Map")
                (JsHeap.nameLiteral "Map")
                mapCtor
                (objectPrototypeValue())

        mapClass
        |> JsClass.classPrototype
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "set") (JsHeap.nameLiteral "Map.prototype.set") mapSet
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "get") (JsHeap.nameLiteral "Map.prototype.get") mapGet
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "has") (JsHeap.nameLiteral "Map.prototype.has") mapHas
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "delete") (JsHeap.nameLiteral "Map.prototype.delete") mapDelete
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "clear") (JsHeap.nameLiteral "Map.prototype.clear") mapClear
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "forEach") (JsHeap.nameLiteral "Map.prototype.forEach") mapForEach
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "entries") (JsHeap.nameLiteral "Map.prototype.entries") mapEntries
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "keys") (JsHeap.nameLiteral "Map.prototype.keys") mapKeys
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "values") (JsHeap.nameLiteral "Map.prototype.values") mapValues
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "@@1") (JsHeap.nameLiteral "Map.prototype.@@iterator") mapEntries
        |> JsClass.prototypeValue
        |> ignore

        let setClass =
            JsClass.defineNamedClass<SetBrand, _>
                (JsHeap.nameLiteral "Set")
                (JsHeap.nameLiteral "Set")
                setCtor
                (objectPrototypeValue())

        setClass
        |> JsClass.classPrototype
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "add") (JsHeap.nameLiteral "Set.prototype.add") setAdd
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "has") (JsHeap.nameLiteral "Set.prototype.has") setHas
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "delete") (JsHeap.nameLiteral "Set.prototype.delete") setDelete
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "clear") (JsHeap.nameLiteral "Set.prototype.clear") setClear
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "forEach") (JsHeap.nameLiteral "Set.prototype.forEach") setForEach
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "values") (JsHeap.nameLiteral "Set.prototype.values") setValues
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "keys") (JsHeap.nameLiteral "Set.prototype.keys") setValues
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "entries") (JsHeap.nameLiteral "Set.prototype.entries") setEntries
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "@@1") (JsHeap.nameLiteral "Set.prototype.@@iterator") setValues
        |> JsClass.prototypeValue
        |> ignore

        let weakMapClass =
            JsClass.defineNamedClass<WeakMapBrand, _>
                (JsHeap.nameLiteral "WeakMap")
                (JsHeap.nameLiteral "WeakMap")
                weakMapCtor
                (objectPrototypeValue())

        weakMapClass
        |> JsClass.classPrototype
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "set") (JsHeap.nameLiteral "WeakMap.prototype.set") weakMapSet
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "get") (JsHeap.nameLiteral "WeakMap.prototype.get") weakMapGet
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "has") (JsHeap.nameLiteral "WeakMap.prototype.has") weakMapHas
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "delete") (JsHeap.nameLiteral "WeakMap.prototype.delete") weakMapDelete
        |> JsClass.prototypeValue
        |> ignore

        let weakSetClass =
            JsClass.defineNamedClass<WeakSetBrand, _>
                (JsHeap.nameLiteral "WeakSet")
                (JsHeap.nameLiteral "WeakSet")
                weakSetCtor
                (objectPrototypeValue())

        weakSetClass
        |> JsClass.classPrototype
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "add") (JsHeap.nameLiteral "WeakSet.prototype.add") weakSetAdd
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "has") (JsHeap.nameLiteral "WeakSet.prototype.has") weakSetHas
        |> JsClass.defineNamedMethod (JsHeap.nameLiteral "delete") (JsHeap.nameLiteral "WeakSet.prototype.delete") weakSetDelete
        |> JsClass.prototypeValue
        |> ignore

        publish (JsHeap.nameLiteral "Map") (JsClass.classConstructor mapClass) |> ignore
        publish (JsHeap.nameLiteral "Set") (JsClass.classConstructor setClass) |> ignore
        publish (JsHeap.nameLiteral "WeakMap") (JsClass.classConstructor weakMapClass) |> ignore
        publish (JsHeap.nameLiteral "WeakSet") (JsClass.classConstructor weakSetClass)
    @>
