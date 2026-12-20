/// Spec `name` and `length` of the built-in functions.
///
/// GENERATED TABLE (`table`, at the end): the lines are what Node 24 reports for every function
/// reachable from the standard globals (tools/function-meta-table.node.js and .py,
/// `path|name|length`; a path segment `<key` / `>key` is the getter / setter of an
/// accessor, `@@x` the well-known symbol `Symbol.x`). After the runtime is installed,
/// each path that exists in this engine gets that name and length as the function's
/// intrinsic metadata (JsHeap.functionMetaSet: the header name and the length bits of the
/// call-metadata word), so `name` / `length` read, reflect and redefine like any other
/// function's. Paths the engine does not have are skipped.
module Js.QuoteLang.FunctionMetaRuntime

open Microsoft.FSharp.Quotations
module JsHeap = Js.QuoteLang.JsHeap
module ContextSlot = Js.QuoteLang.CoroutineLayout.ContextSlot

let functionMetaQuotation : Expr<JsHeap.Value> =
    <@
        let rec usable (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind <> JsHeap.ValueKind.undefined && kind <> JsHeap.ValueKind.null_

        and isObjectLike (value: JsHeap.Value) =
            let kind = JsHeap.kind value
            kind = JsHeap.ValueKind.object || kind = JsHeap.ValueKind.function_ || kind = JsHeap.ValueKind.array

        and addRoot (roots: JsHeap.Value) (name: JsHeap.Value) (value: JsHeap.Value) =
            if usable value then JsHeap.defineOwnDataByValue roots name value |> ignore

        and apply (table: JsHeap.Value) =
            let globalObj = JsHeap.globalThis()
            let symbolCtor = JsHeap.get globalObj (JsHeap.nameLiteral "Symbol")
            // Path roots: the intrinsics no global names; anything else is a global.
            let roots = JsHeap.newObject()
            let intrinsics = JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.iteratorIntrinsics
            addRoot roots (JsHeap.stringLiteral "%ArrayIteratorPrototype%") (JsHeap.runtimeContextGet JsHeap.RuntimeContextSlot.arrayIteratorPrototype)
            addRoot roots (JsHeap.stringLiteral "%GeneratorPrototype%") (JsHeap.runtimeContextGet ContextSlot.generatorPrototype)
            if JsHeap.kind intrinsics = JsHeap.ValueKind.array then
                addRoot roots (JsHeap.stringLiteral "%IteratorPrototype%") (JsHeap.arrayGet intrinsics JsHeap.IteratorIntrinsic.iteratorPrototype)
                addRoot roots (JsHeap.stringLiteral "%MapIteratorPrototype%") (JsHeap.arrayGet intrinsics JsHeap.IteratorIntrinsic.mapIteratorPrototype)
                addRoot roots (JsHeap.stringLiteral "%SetIteratorPrototype%") (JsHeap.arrayGet intrinsics JsHeap.IteratorIntrinsic.setIteratorPrototype)
                addRoot roots (JsHeap.stringLiteral "%StringIteratorPrototype%") (JsHeap.arrayGet intrinsics JsHeap.IteratorIntrinsic.stringIteratorPrototype)
                addRoot roots (JsHeap.stringLiteral "%RegExpStringIteratorPrototype%") (JsHeap.arrayGet intrinsics JsHeap.IteratorIntrinsic.regExpStringIteratorPrototype)
            // %TypedArray%: the [[Prototype]] of the typed-array constructors (TypedArrayIntrinsicRuntime).
            let uint8Ctor = JsHeap.get globalObj (JsHeap.nameLiteral "Uint8Array")
            if JsHeap.kind uint8Ctor = JsHeap.ValueKind.function_ then
                addRoot roots (JsHeap.stringLiteral "%TypedArray%") (JsHeap.prototypeOf uint8Ctor)
            let n = JsHeap.stringLength table
            let mutable pos = 0L
            while pos < n do
                let mutable p1 = pos
                while p1 < n && JsHeap.stringCharCodeAt table p1 <> 124L do
                    p1 <- p1 + 1L
                let mutable p2 = p1 + 1L
                while p2 < n && JsHeap.stringCharCodeAt table p2 <> 124L do
                    p2 <- p2 + 1L
                let mutable p3 = p2 + 1L
                let mutable length = 0L
                while p3 < n && JsHeap.stringCharCodeAt table p3 <> 10L do
                    length <- length * 10L + (JsHeap.stringCharCodeAt table p3 - 48L)
                    p3 <- p3 + 1L
                // Walk the path [pos, p1).
                let mutable current = roots
                let mutable first = true
                let mutable segStart = pos
                while segStart < p1 && isObjectLike current do
                    let mutable segEnd = segStart
                    while segEnd < p1 && JsHeap.stringCharCodeAt table segEnd <> 46L do
                        segEnd <- segEnd + 1L
                    let c0 = JsHeap.stringCharCodeAt table segStart
                    let accessor = c0 = 60L || c0 = 62L
                    let keyStart = if accessor then segStart + 1L else segStart
                    let key =
                        if segEnd - keyStart > 2L
                           && JsHeap.stringCharCodeAt table keyStart = 64L
                           && JsHeap.stringCharCodeAt table (keyStart + 1L) = 64L then
                            JsHeap.getByValue symbolCtor (JsHeap.stringSlice table (keyStart + 2L) (segEnd - keyStart - 2L))
                        else
                            JsHeap.stringSlice table keyStart (segEnd - keyStart)
                    if not (usable key) then
                        current <- JsHeap.undefined()
                    elif accessor then
                        let descriptor = JsHeap.getOwnPropertyDescriptor current key
                        current <-
                            if isObjectLike descriptor then
                                (if c0 = 60L then JsHeap.get descriptor (JsHeap.nameLiteral "get")
                                 else JsHeap.get descriptor (JsHeap.nameLiteral "set"))
                            else JsHeap.undefined()
                    elif first then
                        let rooted = JsHeap.getByValue roots key
                        current <- if usable rooted then rooted else JsHeap.getByValue globalObj key
                    else
                        current <- JsHeap.getByValue current key
                    first <- false
                    segStart <- segEnd + 1L
                if JsHeap.kind current = JsHeap.ValueKind.function_ then
                    let triple = JsHeap.newArray 0L
                    JsHeap.arrayPush triple current |> ignore
                    JsHeap.arrayPush triple (JsHeap.stringSlice table (p1 + 1L) (p2 - p1 - 1L)) |> ignore
                    JsHeap.arrayPush triple (JsHeap.int length) |> ignore
                    JsHeap.functionMetaSet triple |> ignore
                pos <- p3 + 1L
            JsHeap.undefined()

        apply (JsHeap.runtimeScratchRoot0())
    @>

/// The table, in chunks (one runtime string each, handed to the quotation above).
let table : string[] =
    [|
       "Object|Object|1\nObject.assign|assign|2\nObject.create|create|2\nObject.defineProperties|defineProperties|2\nObject.defineProperty|defineProperty|3\nObject.entries|entries|1\nObject.freeze|freeze|1\nObject.fromEntries|fromEntries|1\nObject.getOwnPropertyDescriptor|getOwnPropertyDescriptor|2\nObject.getOwnPropertyDescriptors|getOwnPropertyDescriptors|1\nObject.getOwnPropertyNames|getOwnPropertyNames|1\nObject.getOwnPropertySymbols|getOwnPropertySymbols|1\nObject.getPrototypeOf|getPrototypeOf|1\nObject.groupBy|groupBy|2\nObject.hasOwn|hasOwn|2\nObject.is|is|2\nObject.isExtensible|isExtensible|1\nObject.isFrozen|isFrozen|1\nObject.isSealed|isSealed|1\nObject.keys|keys|1\nObject.preventExtensions|preventExtensions|1\nObject.seal|seal|1\nObject.setPrototypeOf|setPrototypeOf|2\nObject.values|values|1\nObject.prototype.__defineGetter__|__defineGetter__|2\nObject.prototype.__defineSetter__|__defineSetter__|2\nObject.prototype.__lookupGetter__|__lookupGetter__|1\nObject.prototype.__lookupSetter__|__lookupSetter__|1\nObject.prototype.<__proto__|get __proto__|0\nObject.prototype.>__proto__|set __proto__|1\nObject.prototype.hasOwnProperty|hasOwnProperty|1\nObject.prototype.isPrototypeOf|isPrototypeOf|1\nObject.prototype.propertyIsEnumerable|propertyIsEnumerable|1\nObject.prototype.toLocaleString|toLocaleString|0\nObject.prototype.toString|toString|0\nObject.prototype.valueOf|valueOf|0\n"
       "Function|Function|1\nFunction.prototype.apply|apply|2\nFunction.prototype.<arguments||0\nFunction.prototype.>arguments||0\nFunction.prototype.bind|bind|1\nFunction.prototype.call|call|1\nFunction.prototype.<caller||0\nFunction.prototype.>caller||0\nFunction.prototype.toString|toString|0\nFunction.prototype.@@hasInstance|[Symbol.hasInstance]|1\n"
       "Array|Array|1\nArray.from|from|1\nArray.fromAsync|fromAsync|1\nArray.isArray|isArray|1\nArray.of|of|0\nArray.<@@species|get [Symbol.species]|0\nArray.prototype.at|at|1\nArray.prototype.concat|concat|1\nArray.prototype.copyWithin|copyWithin|2\nArray.prototype.entries|entries|0\nArray.prototype.every|every|1\nArray.prototype.fill|fill|1\nArray.prototype.filter|filter|1\nArray.prototype.find|find|1\nArray.prototype.findIndex|findIndex|1\nArray.prototype.findLast|findLast|1\nArray.prototype.findLastIndex|findLastIndex|1\nArray.prototype.flat|flat|0\nArray.prototype.flatMap|flatMap|1\nArray.prototype.forEach|forEach|1\nArray.prototype.includes|includes|1\nArray.prototype.indexOf|indexOf|1\nArray.prototype.join|join|1\nArray.prototype.keys|keys|0\nArray.prototype.lastIndexOf|lastIndexOf|1\nArray.prototype.map|map|1\nArray.prototype.pop|pop|0\nArray.prototype.push|push|1\nArray.prototype.reduce|reduce|1\nArray.prototype.reduceRight|reduceRight|1\nArray.prototype.reverse|reverse|0\nArray.prototype.shift|shift|0\nArray.prototype.slice|slice|2\nArray.prototype.some|some|1\nArray.prototype.sort|sort|1\nArray.prototype.splice|splice|2\nArray.prototype.toLocaleString|toLocaleString|0\nArray.prototype.toReversed|toReversed|0\nArray.prototype.toSorted|toSorted|1\nArray.prototype.toSpliced|toSpliced|2\nArray.prototype.toString|toString|0\nArray.prototype.unshift|unshift|1\nArray.prototype.values|values|0\nArray.prototype.with|with|2\nArray.prototype.@@iterator|values|0\n"
       "String|String|1\nString.fromCharCode|fromCharCode|1\nString.fromCodePoint|fromCodePoint|1\nString.raw|raw|1\nString.prototype.anchor|anchor|1\nString.prototype.at|at|1\nString.prototype.big|big|0\nString.prototype.blink|blink|0\nString.prototype.bold|bold|0\nString.prototype.charAt|charAt|1\nString.prototype.charCodeAt|charCodeAt|1\nString.prototype.codePointAt|codePointAt|1\nString.prototype.concat|concat|1\nString.prototype.endsWith|endsWith|1\nString.prototype.fixed|fixed|0\nString.prototype.fontcolor|fontcolor|1\nString.prototype.fontsize|fontsize|1\nString.prototype.includes|includes|1\nString.prototype.indexOf|indexOf|1\nString.prototype.isWellFormed|isWellFormed|0\nString.prototype.italics|italics|0\nString.prototype.lastIndexOf|lastIndexOf|1\nString.prototype.link|link|1\nString.prototype.localeCompare|localeCompare|1\nString.prototype.match|match|1\nString.prototype.matchAll|matchAll|1\nString.prototype.normalize|normalize|0\nString.prototype.padEnd|padEnd|1\nString.prototype.padStart|padStart|1\nString.prototype.repeat|repeat|1\nString.prototype.replace|replace|2\nString.prototype.replaceAll|replaceAll|2\nString.prototype.search|search|1\nString.prototype.slice|slice|2\nString.prototype.small|small|0\nString.prototype.split|split|2\nString.prototype.startsWith|startsWith|1\nString.prototype.strike|strike|0\nString.prototype.sub|sub|0\nString.prototype.substr|substr|2\nString.prototype.substring|substring|2\nString.prototype.sup|sup|0\nString.prototype.toLocaleLowerCase|toLocaleLowerCase|0\n"
       "String.prototype.toLocaleUpperCase|toLocaleUpperCase|0\nString.prototype.toLowerCase|toLowerCase|0\nString.prototype.toString|toString|0\nString.prototype.toUpperCase|toUpperCase|0\nString.prototype.toWellFormed|toWellFormed|0\nString.prototype.trim|trim|0\nString.prototype.trimEnd|trimEnd|0\nString.prototype.trimLeft|trimStart|0\nString.prototype.trimRight|trimEnd|0\nString.prototype.trimStart|trimStart|0\nString.prototype.valueOf|valueOf|0\nString.prototype.@@iterator|[Symbol.iterator]|0\n"
       "Number|Number|1\nNumber.isFinite|isFinite|1\nNumber.isInteger|isInteger|1\nNumber.isNaN|isNaN|1\nNumber.isSafeInteger|isSafeInteger|1\nNumber.parseFloat|parseFloat|1\nNumber.parseInt|parseInt|2\nNumber.prototype.toExponential|toExponential|1\nNumber.prototype.toFixed|toFixed|1\nNumber.prototype.toLocaleString|toLocaleString|0\nNumber.prototype.toPrecision|toPrecision|1\nNumber.prototype.toString|toString|1\nNumber.prototype.valueOf|valueOf|0\n"
       "Boolean|Boolean|1\nBoolean.prototype.toString|toString|0\nBoolean.prototype.valueOf|valueOf|0\n"
       "Symbol|Symbol|0\nSymbol.for|for|1\nSymbol.keyFor|keyFor|1\nSymbol.prototype.<description|get description|0\nSymbol.prototype.toString|toString|0\nSymbol.prototype.valueOf|valueOf|0\nSymbol.prototype.@@toPrimitive|[Symbol.toPrimitive]|1\n"
       "Map|Map|0\nMap.groupBy|groupBy|2\nMap.<@@species|get [Symbol.species]|0\nMap.prototype.clear|clear|0\nMap.prototype.delete|delete|1\nMap.prototype.entries|entries|0\nMap.prototype.forEach|forEach|1\nMap.prototype.get|get|1\nMap.prototype.has|has|1\nMap.prototype.keys|keys|0\nMap.prototype.set|set|2\nMap.prototype.<size|get size|0\nMap.prototype.values|values|0\nMap.prototype.@@iterator|entries|0\n"
       "Set|Set|0\nSet.<@@species|get [Symbol.species]|0\nSet.prototype.add|add|1\nSet.prototype.clear|clear|0\nSet.prototype.delete|delete|1\nSet.prototype.difference|difference|1\nSet.prototype.entries|entries|0\nSet.prototype.forEach|forEach|1\nSet.prototype.has|has|1\nSet.prototype.intersection|intersection|1\nSet.prototype.isDisjointFrom|isDisjointFrom|1\nSet.prototype.isSubsetOf|isSubsetOf|1\nSet.prototype.isSupersetOf|isSupersetOf|1\nSet.prototype.keys|values|0\nSet.prototype.<size|get size|0\nSet.prototype.symmetricDifference|symmetricDifference|1\nSet.prototype.union|union|1\nSet.prototype.values|values|0\nSet.prototype.@@iterator|values|0\n"
       "WeakMap|WeakMap|0\nWeakMap.prototype.delete|delete|1\nWeakMap.prototype.get|get|1\nWeakMap.prototype.has|has|1\nWeakMap.prototype.set|set|2\n"
       "Map.prototype.getOrInsert|getOrInsert|2\nMap.prototype.getOrInsertComputed|getOrInsertComputed|2\nWeakMap.prototype.getOrInsert|getOrInsert|2\nWeakMap.prototype.getOrInsertComputed|getOrInsertComputed|2\n"
       "WeakSet|WeakSet|0\nWeakSet.prototype.add|add|1\nWeakSet.prototype.delete|delete|1\nWeakSet.prototype.has|has|1\n"
       "WeakRef|WeakRef|1\nWeakRef.prototype.deref|deref|0\n"
       "FinalizationRegistry|FinalizationRegistry|1\nFinalizationRegistry.prototype.register|register|2\nFinalizationRegistry.prototype.unregister|unregister|1\n"
       "Promise|Promise|1\nPromise.all|all|1\nPromise.allSettled|allSettled|1\nPromise.any|any|1\nPromise.race|race|1\nPromise.reject|reject|1\nPromise.resolve|resolve|1\nPromise.try|try|1\nPromise.withResolvers|withResolvers|0\nPromise.<@@species|get [Symbol.species]|0\nPromise.prototype.catch|catch|1\nPromise.prototype.finally|finally|1\nPromise.prototype.then|then|2\n"
       "RegExp|RegExp|2\nRegExp.<$&|get $&|0\nRegExp.>$&|set $&|1\nRegExp.<$'|get $'|0\nRegExp.>$'|set $'|1\nRegExp.<$+|get $+|0\nRegExp.>$+|set $+|1\nRegExp.<$1|get $1|0\nRegExp.>$1|set $1|1\nRegExp.<$2|get $2|0\nRegExp.>$2|set $2|1\nRegExp.<$3|get $3|0\nRegExp.>$3|set $3|1\nRegExp.<$4|get $4|0\nRegExp.>$4|set $4|1\nRegExp.<$5|get $5|0\nRegExp.>$5|set $5|1\nRegExp.<$6|get $6|0\nRegExp.>$6|set $6|1\nRegExp.<$7|get $7|0\nRegExp.>$7|set $7|1\nRegExp.<$8|get $8|0\nRegExp.>$8|set $8|1\nRegExp.<$9|get $9|0\nRegExp.>$9|set $9|1\nRegExp.<$_|get $_|0\nRegExp.>$_|set $_|1\nRegExp.<$`|get $`|0\nRegExp.>$`|set $`|1\nRegExp.escape|escape|1\nRegExp.<input|get input|0\nRegExp.>input|set input|1\nRegExp.<lastMatch|get lastMatch|0\nRegExp.>lastMatch|set lastMatch|1\nRegExp.<lastParen|get lastParen|0\nRegExp.>lastParen|set lastParen|1\nRegExp.<leftContext|get leftContext|0\nRegExp.>leftContext|set leftContext|1\nRegExp.<rightContext|get rightContext|0\nRegExp.>rightContext|set rightContext|1\nRegExp.<@@species|get [Symbol.species]|0\nRegExp.prototype.compile|compile|2\nRegExp.prototype.<dotAll|get dotAll|0\nRegExp.prototype.exec|exec|1\nRegExp.prototype.<flags|get flags|0\nRegExp.prototype.<global|get global|0\nRegExp.prototype.<hasIndices|get hasIndices|0\nRegExp.prototype.<ignoreCase|get ignoreCase|0\nRegExp.prototype.<multiline|get multiline|0\nRegExp.prototype.<source|get source|0\nRegExp.prototype.<sticky|get sticky|0\nRegExp.prototype.test|test|1\nRegExp.prototype.toString|toString|0\nRegExp.prototype.<unicode|get unicode|0\n"
       "RegExp.prototype.<unicodeSets|get unicodeSets|0\nRegExp.prototype.@@matchAll|[Symbol.matchAll]|1\nRegExp.prototype.@@match|[Symbol.match]|1\nRegExp.prototype.@@replace|[Symbol.replace]|2\nRegExp.prototype.@@search|[Symbol.search]|1\nRegExp.prototype.@@split|[Symbol.split]|2\n"
       "Date|Date|7\nDate.UTC|UTC|7\nDate.now|now|0\nDate.parse|parse|1\nDate.prototype.getDate|getDate|0\nDate.prototype.getDay|getDay|0\nDate.prototype.getFullYear|getFullYear|0\nDate.prototype.getHours|getHours|0\nDate.prototype.getMilliseconds|getMilliseconds|0\nDate.prototype.getMinutes|getMinutes|0\nDate.prototype.getMonth|getMonth|0\nDate.prototype.getSeconds|getSeconds|0\nDate.prototype.getTime|getTime|0\nDate.prototype.getTimezoneOffset|getTimezoneOffset|0\nDate.prototype.getUTCDate|getUTCDate|0\nDate.prototype.getUTCDay|getUTCDay|0\nDate.prototype.getUTCFullYear|getUTCFullYear|0\nDate.prototype.getUTCHours|getUTCHours|0\nDate.prototype.getUTCMilliseconds|getUTCMilliseconds|0\nDate.prototype.getUTCMinutes|getUTCMinutes|0\nDate.prototype.getUTCMonth|getUTCMonth|0\nDate.prototype.getUTCSeconds|getUTCSeconds|0\nDate.prototype.getYear|getYear|0\nDate.prototype.setDate|setDate|1\nDate.prototype.setFullYear|setFullYear|3\nDate.prototype.setHours|setHours|4\nDate.prototype.setMilliseconds|setMilliseconds|1\nDate.prototype.setMinutes|setMinutes|3\nDate.prototype.setMonth|setMonth|2\nDate.prototype.setSeconds|setSeconds|2\nDate.prototype.setTime|setTime|1\nDate.prototype.setUTCDate|setUTCDate|1\nDate.prototype.setUTCFullYear|setUTCFullYear|3\nDate.prototype.setUTCHours|setUTCHours|4\nDate.prototype.setUTCMilliseconds|setUTCMilliseconds|1\nDate.prototype.setUTCMinutes|setUTCMinutes|3\nDate.prototype.setUTCMonth|setUTCMonth|2\nDate.prototype.setUTCSeconds|setUTCSeconds|2\nDate.prototype.setYear|setYear|1\n"
       "Date.prototype.toDateString|toDateString|0\nDate.prototype.toGMTString|toUTCString|0\nDate.prototype.toISOString|toISOString|0\nDate.prototype.toJSON|toJSON|1\nDate.prototype.toLocaleDateString|toLocaleDateString|0\nDate.prototype.toLocaleString|toLocaleString|0\nDate.prototype.toLocaleTimeString|toLocaleTimeString|0\nDate.prototype.toString|toString|0\nDate.prototype.toTimeString|toTimeString|0\nDate.prototype.toUTCString|toUTCString|0\nDate.prototype.valueOf|valueOf|0\nDate.prototype.@@toPrimitive|[Symbol.toPrimitive]|1\n"
       "Error|Error|1\nError.captureStackTrace|captureStackTrace|2\nError.isError|isError|1\nError.prepareStackTrace|ErrorPrepareStackTrace|2\nError.prototype.toString|toString|0\n"
       "EvalError|EvalError|1\n"
       "RangeError|RangeError|1\n"
       "ReferenceError|ReferenceError|1\n"
       "SyntaxError|SyntaxError|1\n"
       "TypeError|TypeError|1\n"
       "URIError|URIError|1\n"
       "AggregateError|AggregateError|2\n"
       "Math.abs|abs|1\nMath.acos|acos|1\nMath.acosh|acosh|1\nMath.asin|asin|1\nMath.asinh|asinh|1\nMath.atan|atan|1\nMath.atan2|atan2|2\nMath.atanh|atanh|1\nMath.cbrt|cbrt|1\nMath.ceil|ceil|1\nMath.clz32|clz32|1\nMath.cos|cos|1\nMath.cosh|cosh|1\nMath.exp|exp|1\nMath.expm1|expm1|1\nMath.f16round|f16round|1\nMath.floor|floor|1\nMath.fround|fround|1\nMath.hypot|hypot|2\nMath.imul|imul|2\nMath.log|log|1\nMath.log10|log10|1\nMath.log1p|log1p|1\nMath.log2|log2|1\nMath.max|max|2\nMath.min|min|2\nMath.pow|pow|2\nMath.random|random|0\nMath.round|round|1\nMath.sign|sign|1\nMath.sin|sin|1\nMath.sinh|sinh|1\nMath.sqrt|sqrt|1\nMath.tan|tan|1\nMath.tanh|tanh|1\nMath.trunc|trunc|1\n"
       "JSON.isRawJSON|isRawJSON|1\nJSON.parse|parse|2\nJSON.rawJSON|rawJSON|1\nJSON.stringify|stringify|3\n"
       "Reflect.apply|apply|3\nReflect.construct|construct|2\nReflect.defineProperty|defineProperty|3\nReflect.deleteProperty|deleteProperty|2\nReflect.get|get|2\nReflect.getOwnPropertyDescriptor|getOwnPropertyDescriptor|2\nReflect.getPrototypeOf|getPrototypeOf|1\nReflect.has|has|2\nReflect.isExtensible|isExtensible|1\nReflect.ownKeys|ownKeys|1\nReflect.preventExtensions|preventExtensions|1\nReflect.set|set|3\nReflect.setPrototypeOf|setPrototypeOf|2\n"
       "ArrayBuffer|ArrayBuffer|1\nArrayBuffer.isView|isView|1\nArrayBuffer.<@@species|get [Symbol.species]|0\nArrayBuffer.prototype.<byteLength|get byteLength|0\nArrayBuffer.prototype.<detached|get detached|0\nArrayBuffer.prototype.<maxByteLength|get maxByteLength|0\nArrayBuffer.prototype.<resizable|get resizable|0\nArrayBuffer.prototype.resize|resize|1\nArrayBuffer.prototype.slice|slice|2\nArrayBuffer.prototype.transfer|transfer|0\nArrayBuffer.prototype.transferToFixedLength|transferToFixedLength|0\n"
       "SharedArrayBuffer|SharedArrayBuffer|1\nSharedArrayBuffer.<@@species|get [Symbol.species]|0\nSharedArrayBuffer.prototype.<byteLength|get byteLength|0\nSharedArrayBuffer.prototype.grow|grow|1\nSharedArrayBuffer.prototype.<growable|get growable|0\nSharedArrayBuffer.prototype.<maxByteLength|get maxByteLength|0\nSharedArrayBuffer.prototype.slice|slice|2\n"
       "Uint8Array|Uint8Array|3\n"
       "Int8Array|Int8Array|3\n"
       "Uint8ClampedArray|Uint8ClampedArray|3\n"
       "Uint16Array|Uint16Array|3\n"
       "Int16Array|Int16Array|3\n"
       "Uint32Array|Uint32Array|3\n"
       "Int32Array|Int32Array|3\n"
       "Float32Array|Float32Array|3\n"
       "Float64Array|Float64Array|3\n"
       "BigInt64Array|BigInt64Array|3\n"
       "BigUint64Array|BigUint64Array|3\n"
       "DataView|DataView|1\nDataView.prototype.<buffer|get buffer|0\nDataView.prototype.<byteLength|get byteLength|0\nDataView.prototype.<byteOffset|get byteOffset|0\nDataView.prototype.getBigInt64|getBigInt64|1\nDataView.prototype.getBigUint64|getBigUint64|1\nDataView.prototype.getFloat16|getFloat16|1\nDataView.prototype.getFloat32|getFloat32|1\nDataView.prototype.getFloat64|getFloat64|1\nDataView.prototype.getInt16|getInt16|1\nDataView.prototype.getInt32|getInt32|1\nDataView.prototype.getInt8|getInt8|1\nDataView.prototype.getUint16|getUint16|1\nDataView.prototype.getUint32|getUint32|1\nDataView.prototype.getUint8|getUint8|1\nDataView.prototype.setBigInt64|setBigInt64|2\nDataView.prototype.setBigUint64|setBigUint64|2\nDataView.prototype.setFloat16|setFloat16|2\nDataView.prototype.setFloat32|setFloat32|2\nDataView.prototype.setFloat64|setFloat64|2\nDataView.prototype.setInt16|setInt16|2\nDataView.prototype.setInt32|setInt32|2\nDataView.prototype.setInt8|setInt8|2\nDataView.prototype.setUint16|setUint16|2\nDataView.prototype.setUint32|setUint32|2\nDataView.prototype.setUint8|setUint8|2\n"
       "Proxy|Proxy|2\nProxy.revocable|revocable|2\n"
       "BigInt|BigInt|1\nBigInt.asIntN|asIntN|2\nBigInt.asUintN|asUintN|2\nBigInt.prototype.toLocaleString|toLocaleString|0\nBigInt.prototype.toString|toString|0\nBigInt.prototype.valueOf|valueOf|0\n"
       "Atomics.add|add|3\nAtomics.and|and|3\nAtomics.compareExchange|compareExchange|4\nAtomics.exchange|exchange|3\nAtomics.isLockFree|isLockFree|1\nAtomics.load|load|2\nAtomics.notify|notify|3\nAtomics.or|or|3\nAtomics.pause|pause|0\nAtomics.store|store|3\nAtomics.sub|sub|3\nAtomics.wait|wait|4\nAtomics.waitAsync|waitAsync|4\nAtomics.xor|xor|3\n"
       "Iterator|Iterator|0\nIterator.concat|concat|0\nIterator.from|from|1\nIterator.zip|zip|1\nIterator.zipKeyed|zipKeyed|1\n"
       "Iterator.prototype.chunks|chunks|1\nIterator.prototype.drop|drop|1\nIterator.prototype.every|every|1\nIterator.prototype.filter|filter|1\nIterator.prototype.find|find|1\nIterator.prototype.flatMap|flatMap|1\nIterator.prototype.forEach|forEach|1\nIterator.prototype.includes|includes|1\nIterator.prototype.join|join|1\nIterator.prototype.map|map|1\nIterator.prototype.reduce|reduce|1\nIterator.prototype.some|some|1\nIterator.prototype.take|take|1\nIterator.prototype.toArray|toArray|0\nIterator.prototype.windows|windows|1\nIterator.prototype.@@iterator|[Symbol.iterator]|0\n"
       "parseInt|parseInt|2\nparseFloat|parseFloat|1\nisNaN|isNaN|1\nisFinite|isFinite|1\ndecodeURI|decodeURI|1\ndecodeURIComponent|decodeURIComponent|1\nencodeURI|encodeURI|1\nencodeURIComponent|encodeURIComponent|1\nescape|escape|1\nunescape|unescape|1\neval|eval|1\nqueueMicrotask|queueMicrotask|1\nstructuredClone|structuredClone|2\nsetTimeout|setTimeout|2\nsetInterval|setInterval|2\nclearTimeout|clearTimeout|1\nclearInterval|clearInterval|1\n"
       "%ArrayIteratorPrototype%.next|next|0\n"
       "%IteratorPrototype%.drop|drop|1\n%IteratorPrototype%.every|every|1\n%IteratorPrototype%.filter|filter|1\n%IteratorPrototype%.find|find|1\n%IteratorPrototype%.flatMap|flatMap|1\n%IteratorPrototype%.forEach|forEach|1\n%IteratorPrototype%.map|map|1\n%IteratorPrototype%.reduce|reduce|1\n%IteratorPrototype%.some|some|1\n%IteratorPrototype%.take|take|1\n%IteratorPrototype%.toArray|toArray|0\n%IteratorPrototype%.@@iterator|[Symbol.iterator]|0\n"
       "%MapIteratorPrototype%.next|next|0\n"
       "%SetIteratorPrototype%.next|next|0\n"
       "%StringIteratorPrototype%.next|next|0\n"
       "%RegExpStringIteratorPrototype%.next|next|0\n"
       "%GeneratorPrototype%.next|next|1\n%GeneratorPrototype%.return|return|1\n%GeneratorPrototype%.throw|throw|1\n"
       "%GeneratorFunction%|GeneratorFunction|1\n"
       "%AsyncFunction%|AsyncFunction|1\n"
       "%TypedArray%|TypedArray|0\n%TypedArray%.from|from|1\n%TypedArray%.of|of|0\n%TypedArray%.<@@species|get [Symbol.species]|0\n%TypedArray%.prototype.at|at|1\n%TypedArray%.prototype.<buffer|get buffer|0\n%TypedArray%.prototype.<byteLength|get byteLength|0\n%TypedArray%.prototype.<byteOffset|get byteOffset|0\n%TypedArray%.prototype.copyWithin|copyWithin|2\n%TypedArray%.prototype.entries|entries|0\n%TypedArray%.prototype.every|every|1\n%TypedArray%.prototype.fill|fill|1\n%TypedArray%.prototype.filter|filter|1\n%TypedArray%.prototype.find|find|1\n%TypedArray%.prototype.findIndex|findIndex|1\n%TypedArray%.prototype.findLast|findLast|1\n%TypedArray%.prototype.findLastIndex|findLastIndex|1\n%TypedArray%.prototype.forEach|forEach|1\n%TypedArray%.prototype.includes|includes|1\n%TypedArray%.prototype.indexOf|indexOf|1\n%TypedArray%.prototype.join|join|1\n%TypedArray%.prototype.keys|keys|0\n%TypedArray%.prototype.lastIndexOf|lastIndexOf|1\n%TypedArray%.prototype.<length|get length|0\n%TypedArray%.prototype.map|map|1\n%TypedArray%.prototype.reduce|reduce|1\n%TypedArray%.prototype.reduceRight|reduceRight|1\n%TypedArray%.prototype.reverse|reverse|0\n%TypedArray%.prototype.set|set|1\n%TypedArray%.prototype.slice|slice|2\n%TypedArray%.prototype.some|some|1\n%TypedArray%.prototype.sort|sort|1\n%TypedArray%.prototype.subarray|subarray|2\n%TypedArray%.prototype.toLocaleString|toLocaleString|0\n%TypedArray%.prototype.toReversed|toReversed|0\n%TypedArray%.prototype.toSorted|toSorted|1\n%TypedArray%.prototype.toString|toString|0\n"
       "%TypedArray%.prototype.values|values|0\n%TypedArray%.prototype.with|with|2\n%TypedArray%.prototype.@@iterator|values|0\n"
    |]
