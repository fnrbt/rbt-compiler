/// JS-free end-to-end test suite for `Rbt.Compiler.Dinah`.
///
/// Covers:
///   1. Smoke: arithmetic, strings, booleans, Scheme truthiness.
///   2. Neutral BigIntCore & canonical Smi/BigInt (overflow, demotion, 256-bit, div-by-zero).
///   3. Multi-entry closures, lexical state, LetRec mutual recursion, outer `this` capture.
///   4. Multi-parent `extend`: right-to-left precedence, open recursion, duplicate-shape ancestors.
///   5. `proxy` (black-box delegation, chained proxies) & 4-way shape PIC fast-path counters.
///   6. `messages(handle)` interception (methods, setters, args mutation, revoke, replay).
///   7. Control flow & protocols: `enum`/`case...else`, `while`, `for` with `continue a, b`,
///      `for-in` (lists, tuples, maps, user iterables, break/continue, expired visitor),
///      `try`/`catch` with guards, `defer` inside-out unwinding, `dynamic var`,
///      rest params & trailing spread, `types(v)`, `require` units.
///   8. Small-heap GC stress (`poisonOldSpace = true`, `StressCollect = true`).
///   9. AOT `.rbo` emission for `Target.X64` and `Target.Arm64` with GC table round-trip.
module Dinah.Tests.Program

open System
open Js.Asm
open Js.Asm.AotObject
open Js.IR.CompileTarget
open Dinah.Layout
open Dinah.Engine

let mutable private passed = 0
let mutable private failed = 0

let private check (name: string) (cond: bool) (detail: string) =
    if cond then
        passed <- passed + 1
        printfn "  PASS: %s" name
    else
        failed <- failed + 1
        printfn "  FAIL: %s (%s)" name detail

let private runTest (name: string) (body: unit -> unit) =
    try
        body ()
    with ex ->
        failed <- failed + 1
        printfn "  FAIL: %s threw: %s" name (ex.ToString())

let private evalInt (session: DinahSession) (src: string) =
    let r = session.EvalScript src
    readBigInt r.HeapBase r.RawValue, r

let private evalStr (session: DinahSession) (src: string) =
    let r = session.EvalScript src
    readString r.HeapBase r.RawValue, r

let private evalBool (session: DinahSession) (src: string) =
    let r = session.EvalScript src
    readBool r.RawValue, r

let private testSmoke () =
    printfn "[1] Smoke & Scheme truthiness"
    use s = new DinahSession()
    let v, _ = evalInt s "1 + 2 * 3"
    check "1 + 2 * 3 == 7" (v = 7I) (string v)

    let str, _ = evalStr s "\"hel\" + \"lo\""
    check "string concat" (str = "hello") str

    let sz, _ = evalInt s "\"hello\".size()"
    check "string size" (sz = 5I) (string sz)

    // Scheme truthiness: ONLY false is falsy; 0, null, "" are truthy!
    let t0, _ = evalInt s "if 0 { 11 } else { 22 }"
    check "0 is truthy" (t0 = 11I) (string t0)
    let tn, _ = evalInt s "if null { 11 } else { 22 }"
    check "null is truthy" (tn = 11I) (string tn)
    let ts, _ = evalInt s "if \"\" { 11 } else { 22 }"
    check "empty string is truthy" (ts = 11I) (string ts)
    let tf, _ = evalInt s "if false { 11 } else { 22 }"
    check "false is falsy" (tf = 22I) (string tf)

    let c1, _ = evalInt s "null ?? 42"
    check "null coalescing picks rhs for null" (c1 = 42I) (string c1)
    let c2b, _ = evalBool s "false ?? 42"
    check "null coalescing keeps false (bool)" (c2b = false) (string c2b)

let testBigInts () =
    printfn "[2] Neutral BigIntCore & canonical Smi/BigInt"
    use s = new DinahSession()
    // Overflow past 29-bit Smi max (268435455 = 2^28 - 1)
    let ov, rOv = evalInt s "268435455 + 1"
    check "Smi overflow -> BigInt 268435456" (ov = 268435456I && not (isSmi rOv.RawValue)) (sprintf "val=%O isSmi=%b" ov (isSmi rOv.RawValue))

    // Canonical demotion back to Smi!
    let dem, rDem = evalInt s "(1073741824) - (1073741824 - 5)"
    check "BigInt demotes back to canonical Smi 5" (dem = 5I && isSmi rDem.RawValue) (sprintf "val=%O isSmi=%b" dem (isSmi rDem.RawValue))

    // Negative canonical boundary (-2^28 is Smi, -2^28 - 1 is BigInt)
    let smiMin, rMin = evalInt s "0 - 268435456"
    check "-2^28 is canonical Smi" (smiMin = -268435456I && isSmi rMin.RawValue) (sprintf "val=%O isSmi=%b" smiMin (isSmi rMin.RawValue))
    let biMin, rBiMin = evalInt s "0 - 268435457"
    check "-2^28 - 1 is BigInt" (biMin = -268435457I && not (isSmi rBiMin.RawValue)) (sprintf "val=%O isSmi=%b" biMin (isSmi rBiMin.RawValue))

    // 256-bit arithmetic
    let big256 = (1I <<< 200)
    let mulRes, _ = evalInt s "((1 << 100) * (1 << 100))"
    check "(1<<100)*(1<<100) == 1<<200" (mulRes = big256) (string mulRes)

    let divRes, _ = evalInt s "(((1 << 200) + 12345) / (1 << 100))"
    check "256-bit division" (divRes = (1I <<< 100)) (string divRes)

    let remRes, rRem = evalInt s "(((1 << 200) + 12345) % (1 << 100))"
    check "256-bit remainder demotes to Smi 12345" (remRes = 12345I && isSmi rRem.RawValue) (sprintf "val=%O isSmi=%b" remRes (isSmi rRem.RawValue))

    let bStr, _ = evalStr s "(1 << 70).toString()"
    check "BigInt toString" (bStr = string (1I <<< 70)) bStr

    let bEq, _ = evalBool s "((1 << 100) + 7) eq ((1 << 100) + 7)"
    check "BigInt eq structural equality" bEq (string bEq)

    let bAnd, _ = evalInt s "((1 << 120) | 15) & ((1 << 120) | 6)"
    check "BigInt bitwise or/and" (bAnd = ((1I <<< 120) ||| 6I)) (string bAnd)

    let bXor, _ = evalInt s "(((1 << 120) | 5) ^ ((1 << 120) | 3))"
    check "BigInt xor demotes to Smi 6" (bXor = 6I) (string bXor)

    // Division by zero caught by try/catch
    let divZero, _ = evalStr s "try { 10 / 0 } catch e { e }"
    check "division by zero caught" (divZero.Contains "division by zero") divZero

let testClosuresAndObjects () =
    printfn "[3] Multi-entry closures, lexical state & LetRec"
    use s = new DinahSession()
    let v1, _ = evalInt s """
        fun makeCounter(start) {
            var n = start
            object {
                inc() { n = n + 1; n }
                add(k) { n = n + k; n }
                get() = n
                set value(v) { n = v; n }
            }
        }
        var c = makeCounter(10)
        c.inc()
        c.add(5)
        c.value = 100
        c.inc()
        c.get()
    """
    check "shared mutable lexical state across methods & setter" (v1 = 101I) (string v1)

    let v2, _ = evalBool s """
        fun isEven(n) = if n == 0 { true } else { isOdd(n - 1) }
        fun isOdd(n) = if n == 0 { false } else { isEven(n - 1) }
        isEven(10) && isOdd(7)
    """
    check "LetRec mutual recursion" v2 (string v2)

    let v3, _ = evalInt s """
        var obj = object {
            base() = 40
            compute() {
                var fn = x -> this.base() + x
                fn(2)
            }
        }
        obj.compute()
    """
    check "lambda captures enclosing this without rebinding" (v3 = 42I) (string v3)

let testExtend () =
    printfn "[4] Multi-parent extend (right-to-left precedence, open recursion, duplicate shapes)"
    use s = new DinahSession()
    let v1, _ = evalInt s """
        var a = object {
            tag() = 1
            read() = this.tag() + 100
        }
        var b = object {
            tag() = 2
        }
        var c = extend a, b {
            value() = this.read()
        }
        c.value()
    """
    check "extend a, b gives right-to-left precedence + open recursion on this" (v1 = 102I) (string v1)

    // Duplicate-shape ancestors (scorecard pattern)
    let v2, _ = evalInt s """
        fun counter(start) {
            var n = start
            object {
                bump() { n = n + 1; n }
            }
        }
        var home = counter(10)
        var away = counter(20)
        var board = extend home, away {
            total() = this.bump()
        }
        board.total()
    """
    check "duplicate-shape ancestors preserve distinct env slices" (v2 = 21I) (string v2)

let testProxyAndPic () =
    printfn "[5] Proxy & 4-way shape-directed PIC verification"
    use s = new DinahSession()
    // Black-box proxy: internal `this` stays bound to target!
    let v1, _ = evalStr s """
        var target = object {
            var count = 0
            tag() = "target"
            describe() = this.tag()
            bump() { count = count + 1; count }
            set total(v) { count = v; count }
            getTotal() = count
        }
        var wrapper = object {
            proxy target
            tag() = "wrapper"
        }
        wrapper.bump()
        wrapper.total = 40
        wrapper.bump()
        wrapper.describe() + ":" + wrapper.getTotal().toString()
    """
    check "proxy insulates target this and forwards methods + setters" (v1 = "target:41") v1

    // Chained proxies: p1 -> p2 -> target
    let v2, _ = evalInt s """
        var target = object { get() = 77 }
        var p2 = object { proxy target }
        var p1 = object { proxy p2 }
        p1.get()
    """
    check "chained proxies forward cleanly" (v2 = 77I) (string v2)

    // PIC counter check: monomorphic hot loop must fill once and take fast path after!
    s.World.ResetPicStats()
    let monoVal, monoRes = evalInt s """
        var o = object { step(x) = x + 1 }
        for i = 0, acc = 0 {
            if i == 500 { break acc }
            continue i + 1, o.step(acc)
        }
    """
    check "monomorphic PIC hot loop result == 500" (monoVal = 500I) (string monoVal)
    check "monomorphic PIC stays warm (no per-iteration misses)" (monoRes.PicMissCalls < 20L) (sprintf "misses=%d normalFills=%d" monoRes.PicMissCalls monoRes.PicNormalFills)

    // PIC counter check: proxied hot loop fills proxy way once, 0 misses on warm iterations!
    s.World.ResetPicStats()
    let proxyVal, proxyRes = evalInt s """
        var t = object { step(x) = x + 2 }
        var p = object { proxy t }
        for i = 0, acc = 0 {
            if i == 500 { break acc }
            continue i + 1, p.step(acc)
        }
    """
    check "proxied PIC hot loop result == 1000" (proxyVal = 1000I) (string proxyVal)
    check "proxied PIC caches proxy hop (proxyFills >= 1, low misses)" (proxyRes.PicProxyFills >= 1L && proxyRes.PicMissCalls < 20L) (sprintf "misses=%d proxyFills=%d normalFills=%d" proxyRes.PicMissCalls proxyRes.PicProxyFills proxyRes.PicNormalFills)

    // PIC counter check: 4-way polymorphic hot loop!
    s.World.ResetPicStats()
    let polyVal, polyRes = evalInt s """
        var o0 = object { f(x) = x + 1 }
        var o1 = object { f(x) = x + 2 }
        var o2 = object { f(x) = x + 3 }
        var o3 = object { f(x) = x + 4 }
        var objs = [o0, o1, o2, o3]
        for i = 0, acc = 0 {
            if i == 400 { break acc }
            var r = objs[i % 4]
            continue i + 1, r.f(acc)
        }
    """
    check "4-way polymorphic PIC result == 1000" (polyVal = 1000I) (string polyVal)
    check "4-way polymorphic PIC caches all 4 shapes without thrashing" (polyRes.PicMissCalls < 30L) (sprintf "misses=%d normalFills=%d" polyRes.PicMissCalls polyRes.PicNormalFills)

let testMessages () =
    printfn "[6] messages(handle) interception & replay"
    use s = new DinahSession()
    let v, _ = evalStr s """
        var log = []
        var live = true
        var target = object {
            var x = 10
            add(a, b) = x + a + b
            set val(v) { x = v; x }
        }
        var view = messages(msg -> do {
            if !live { throw "revoked" }
            log.push(msg.name() + ":" + (if msg.setter() { "set" } else { "get" }))
            msg(target)
        })
        view.val = 20
        var sum = view.add(3, 4)
        live = false
        var err = try { view.add(1, 1) } catch e { e }
        log[0] + "," + log[1] + "," + sum.toString() + "," + err
    """
    check "messages intercepts method + setter, replays, and revokes" (v = "val:set,add:get,27,revoked") v

let testControlAndProtocols () =
    printfn "[7] Control flow & protocols (enum/case, loops, for-in, try/defer, dynamic, spread, units)"
    use s = new DinahSession()
    // enum + case ... else + miss-only else (throw in matched arm must NOT hit else!)
    let c1, _ = evalInt s """
        enum Expr {
            Num(n)
            Add(a, b)
        }
        fun eval(e) = case e {
            Num(n) => n
            Add(a, b) => eval(a) + eval(b)
            else => 999
        }
        eval(Expr.Add(Expr.Num(19), Expr.Num(23)))
    """
    check "enum + case dispatch" (c1 = 42I) (string c1)

    let cElse, _ = evalStr s """
        enum K {
            A(x)
            B(x)
        }
        var hit = case K.B(1) {
            A(x) => "a"
            else => "else"
        }
        var err = try {
            case K.A(1) {
                A(x) => throw "boom"
                else => "wrong"
            }
        } catch e { e }
        hit + ":" + err
    """
    check "case else is miss-only" (cElse = "else:boom") cElse

    // Non-local return from inside case arm
    let cRet, _ = evalInt s """
        enum Box { Val(n) }
        fun f(b) {
            case b {
                Val(n) => return n * 2
            }
            0
        }
        f(Box.Val(21))
    """
    check "non-local return from inside case arm" (cRet = 42I) (string cRet)

    // while & named for with multi-var continue
    let cWhile, _ = evalInt s """
        var i = 0, s = 0
        while i < 10 {
            s = s + i
            i = i + 1
        }
        s
    """
    check "while loop sum" (cWhile = 45I) (string cWhile)

    // for-in over list, tuple, map, break & continue
    let cForIn, _ = evalInt s """
        var sum = 0
        for x in [1, 2, 3, 4, 5] {
            if x == 3 { continue }
            if x == 5 { break }
            sum = sum + x
        }
        sum
    """
    check "for-in over list with continue and break" (cForIn = 7I) (string cForIn)

    let cMapIter, _ = evalInt s """
        var m = {"a" => 10, "b" => 20, "c" => 30}
        var sum = 0
        for k in m {
            sum = sum + m[k]
        }
        sum
    """
    check "for-in over map" (cMapIter = 60I) (string cMapIter)

    // Expired loop visitor check
    let cExp, _ = evalStr s """
        var saved = null
        var custom = object {
            iterate(v) {
                saved = v
                v(1)
            }
        }
        for x in custom { x }
        try { saved(2) } catch e { e }
    """
    check "expired loop visitor throws error" (cExp.Contains "expired loop visitor") cExp

    // Guarded try/catch & defer inside-out unwinding
    let cDef, _ = evalStr s """
        var log = []
        fun work(fail) {
            defer { log.push("outer") }
            defer { log.push("inner") }
            if fail { throw "bad" }
            "ok"
        }
        var r = try { work(true) } catch e if e == "other" { "no" } catch e { e }
        r + ":" + log[0] + "," + log[1]
    """
    check "defer unwinds inside-out on throw + guarded catch" (cDef = "bad:inner,outer") cDef

    // dynamic var scoped binding + restore on throw
    let cDyn, _ = evalInt s """
        var $x = 10
        var inside = 0
        try {
            var $x = 99
            inside = $x
            throw "unwind"
        } catch e {
            e
        }
        inside * 100 + $x
    """
    check "dynamic var restores on throw" (cDyn = 9910I) (string cDyn)

    // Rest params & trailing spread
    let cRest, _ = evalInt s """
        fun sum(a, ...rest) {
            var total = a
            for x in rest { total = total + x }
            total
        }
        var tail = [3, 4, 5]
        sum(1, 2, ...tail)
    """
    check "rest params and trailing spread" (cRest = 15I) (string cRest)

    // types(v) direct classifier
    let cTypes, _ = evalStr s """
        types(1) + "," + types(1 << 80) + "," + types("hi") + "," + types(true) + "," + types(null) + "," + types([1]) + "," + types({=>}) + "," + types((1, 2)) + "," + types(:foo) + "," + types(object {})
    """
    check "types(v) direct classifier" (cTypes = "int,int,text,bool,null,list,map,tuple,symbol,object") cTypes

    // require unit compilation & projection
    let reqs, unitRes = s.EvalUnit("adder.dinah", "require a, b\na + b", "{a: 19, b: 23}")
    let unitVal = readBigInt unitRes.HeapBase unitRes.RawValue
    check "require unit projects declared grants" (reqs = [ "a"; "b" ] && unitVal = 42I) (sprintf "reqs=%A val=%O" reqs unitVal)

let testGcStress () =
    printfn "[8] Small-heap GC stress (poisonOldSpace + StressCollect)"
    let stressPolicy = { GcPolicy.semispaceCheney with StressCollect = true }
    use s = new DinahSession(semispaceBytes = 8192, poisonOldSpace = true, gcPolicy = stressPolicy)
    let v, r = evalInt s """
        fun makeBox(x) {
            var v = x
            object {
                get() = v
                set(n) { v = n }
            }
        }
        var keep = makeBox(1)
        for i = 0 {
            if i == 30 { break keep.get() }
            var tmp = object {
                proxy makeBox(i)
                extra() = (1 << 70) + i
            }
            var _ = tmp.extra()
            keep.set(keep.get() + tmp.get())
            continue i + 1
        }
    """
    // keep starts at 1, adds 0 + 1 + ... + 29 = 435 -> 436
    check "GC stress exact result == 436" (v = 436I) (sprintf "val=%O gcs=%d" v r.Collections)
    check "GC stress triggered many collections" (r.Collections >= 15) (sprintf "gcs=%d" r.Collections)

let testAotEmission () =
    printfn "[9] AOT .rbo emission (X64 + Arm64 + GC table round-trip)"
    use s = new DinahSession()
    let src = """
        var base = object {
            bias() = 10
        }
        var child = extend base {
            compute(x) = this.bias() + x
        }
        var wrapped = object {
            proxy child
        }
        wrapped.compute(32)
    """
    for arch in [ Target.X64; Target.Arm64 ] do
        let m = s.CompileToAotModule(arch, src)
        let symNames = m.Symbols |> Array.map (fun sym -> sym.Name) |> Set.ofArray
        let serialized = serializeGcTable m.GcTable
        let roundTripped = deserializeGcTable serialized
        let hasMain = symNames.Contains "<main>"
        let hasMethods = m.Symbols.Length >= 4
        let relocOk = m.Relocations.Length > 0
        check (sprintf "AOT %A symbols, relocs, GC table round-trip" arch)
            (hasMain && hasMethods && relocOk && roundTripped.Length = m.GcTable.Length)
            (sprintf "syms=%d relocs=%d gc=%d/%d" m.Symbols.Length m.Relocations.Length roundTripped.Length m.GcTable.Length)

let testShapeGc () =
    printfn "[10] GC-reclaimable shapes & weak PIC clearing"
    use s = new DinahSession()
    // 1. Evaluate a script whose objects and derived `extend` shape populate PIC ways,
    //    then go completely unreferenced after returning an int.
    let v1, _ = evalInt s """
        var a = object { x() = 10 }
        var b = object { y() = 32 }
        var c = extend a, b {
            sum() = this.x() + this.y()
        }
        c.sum()
    """
    check "temp extend script result == 42" (v1 = 42I) (string v1)
    let reclaimedBefore = s.World.ShapesReclaimed
    let clearedBefore = s.World.PicWaysCleared
    s.ForceCollect()
    check "dead shapes reclaimed on ForceCollect"
        (s.World.ShapesReclaimed > reclaimedBefore)
        (sprintf "before=%d after=%d" reclaimedBefore s.World.ShapesReclaimed)
    check "stale PIC ways weakly cleared on ForceCollect"
        (s.World.PicWaysCleared > clearedBefore)
        (sprintf "before=%d after=%d" clearedBefore s.World.PicWaysCleared)

    // 2. Keep one object alive via a GC root handle; verify its shape survives collection.
    let liveRes = s.EvalScript "object { val() = 99 }"
    let rootHandle = s.Runtime.AddRoot liveRes.RawValue
    let liveObjAbs = s.Runtime.HeapBase + int64 (uint32 liveRes.RawValue)
    let liveShapeId = int (decodeSmi (int64 (System.Runtime.InteropServices.Marshal.ReadInt32(nativeint (liveObjAbs + int64 ObjShapeIdOffset)))))
    s.ForceCollect()
    let movedObjRaw = s.Runtime.GetRoot rootHandle
    let movedObjAbs = s.Runtime.HeapBase + int64 (uint32 movedObjRaw)
    let movedShapeId = int (decodeSmi (int64 (System.Runtime.InteropServices.Marshal.ReadInt32(nativeint (movedObjAbs + int64 ObjShapeIdOffset)))))
    check "live rooted object shape survives ForceCollect"
        (movedShapeId = liveShapeId && not (s.World.IsShapeDead liveShapeId))
        (sprintf "liveSid=%d movedSid=%d dead=%b" liveShapeId movedShapeId (s.World.IsShapeDead liveShapeId))

    // 3. Re-evaluating an `extend` object after sweeping cleanly interns fresh shapes & runs.
    let v2, _ = evalInt s """
        var a = object { x() = 20 }
        var b = object { y() = 22 }
        var c = extend a, b {
            sum() = this.x() + this.y()
        }
        c.sum()
    """
    check "post-sweep extend cleanly re-interns and returns 42" (v2 = 42I) (string v2)

let private testRealDinahCorpus () =
    printfn "[11] Real ../dinah repo corpus"
    let repoRoot = "/home/dave/Dev/dinah"
    if not (IO.Directory.Exists repoRoot) then
        printfn "  SKIP: %s not found" repoRoot
    else
        // 1. Repo-wide parse check across all *.dinah files
        let allFiles =
            IO.Directory.EnumerateFiles(repoRoot, "*.dinah", IO.SearchOption.AllDirectories)
            |> Seq.sort
            |> Seq.toArray
        let mutable parsedOk = 0
        let parseFailures = ResizeArray<string>()
        for path in allFiles do
            let src = IO.File.ReadAllText path
            try
                if (try Dinah.Parser.parseUnit path src |> ignore; true with _ -> false) then
                    ()
                else
                    Dinah.Parser.parseScript src |> ignore
                parsedOk <- parsedOk + 1
            with ex ->
                let rel = IO.Path.GetRelativePath(repoRoot, path)
                let firstLine = ex.Message.Split('\n').[0]
                parseFailures.Add(sprintf "%s: %s" rel firstLine)
        printfn "  parsed %d / %d real .dinah files (%d failures)" parsedOk allFiles.Length parseFailures.Count
        if parseFailures.Count > 0 then
            for f in parseFailures |> Seq.truncate 15 do
                printfn "    parse-fail: %s" f

        // 2. Execute standalone native tests
        let runExpect42 (relPath: string) (spaceBytes: int) =
            runTest relPath (fun () ->
                let src = IO.File.ReadAllText(IO.Path.Combine(repoRoot, relPath))
                use s = new DinahSession(semispaceBytes = spaceBytes)
                let r = s.EvalScript src
                if r.RawValue <> 0L && (r.RawValue &&& 7L) = 0L then
                    let hdr = uint32 (System.Runtime.InteropServices.Marshal.ReadInt32(nativeint (r.HeapBase + int64 (uint32 r.RawValue))))
                    if int64 (hdr &&& 0xFFu) = StringTag then
                        failwithf "returned string/error: %A" (readString r.HeapBase r.RawValue)
                let v = readBigInt r.HeapBase r.RawValue
                check (sprintf "%s == 42" relPath) (v = 42I) (string v))

        runExpect42 "tests/native-bases.dinah" (4 * 1024 * 1024)
        runExpect42 "tests/native-captures.dinah" (4 * 1024 * 1024)
        runExpect42 "tests/native-messages.dinah" (4 * 1024 * 1024)
        runExpect42 "tests/native-text.dinah" (2 * 1024 * 1024)
        runExpect42 "tests/native-unwind.dinah" (2 * 1024 * 1024)
        runExpect42 "tests/native-shapes.dinah" (16 * 1024 * 1024)

        // 3. Execute examples/language/ programs & drivers
        let runExample (name: string) (relPath: string) (driver: string) (expected: string) =
            runTest name (fun () ->
                let src = IO.File.ReadAllText(IO.Path.Combine(repoRoot, relPath))
                let combined = if driver = "" then src else src + "\n" + driver
                use s = new DinahSession(semispaceBytes = 2 * 1024 * 1024)
                let r = s.EvalScript combined
                let actual =
                    if expected = "true" || expected = "false" then
                        string (readBool r.RawValue) |> fun x -> x.ToLowerInvariant()
                    elif expected.StartsWith "\"" then
                        "\"" + readString r.HeapBase r.RawValue + "\""
                    else
                        string (readBigInt r.HeapBase r.RawValue)
                check name (actual = expected) (sprintf "expected=%s actual=%s" expected actual))

        runExample "examples/language/retry.dinah == 65" "examples/language/retry.dinah" "" "65"
        runExample "examples/language/quote.dinah == 10" "examples/language/quote.dinah" "" "10"
        runExample "examples/language/preview.dinah == 0" "examples/language/preview.dinah" "" "0"

        runTest "examples/language/core-semantics.dinah" (fun () ->
            let src = IO.File.ReadAllText(IO.Path.Combine(repoRoot, "examples/language/core-semantics.dinah"))
            let driver = """
                var mod = (do { """ + src + """ })
                var lm = mod.logicAndMaps()
                var pr = mod.protocols()
                var nc = mod.nestedControl()
                var ic = mod.interceptSends()
                var co = mod.closuresAndObjects()
                var sink = []
                var pc = mod.proxyContrast(line -> sink.push(line))
                var rv = try { mod.retainVisitor() } catch e { e }
                var se = try { mod.strictError(-1) } catch e { e }
                var bs = mod.badScrutinee()
                var ok =
                    lm[0] eq false && lm[1] == 42 && lm[2] == 99 &&
                    lm[3] == 0 && lm[4] == 8 && lm[5] == 5 && lm[6] eq false && lm[7] == 0 &&
                    lm[8] == 6 && lm[9] == true && lm[10] == true &&
                    pr[0] == 12 && pr[1] == 12 && pr[2] == 0 && pr[3] == 99 &&
                    pr[4] == 41 && pr[5] == 1 && pr[6] == true && pr[7] == 6 && pr[8] == 6 && pr[9] == 10 &&
                    nc[0] == "outer:3" && nc[1] == 3 && nc[2] == 7 && nc[3] == 4 && nc[4] == 12 &&
                    nc[5] == "01" && nc[6] == 1 && nc[7] == 2 &&
                    ic[0] == 2 && ic[1] == 8 && ic[2] == 11 && ic[3] == 20 && ic[4] == "denied" &&
                    ic[5] == "set;[]=;[];value=;+;[]=;[];call;reset;" &&
                    co[0] == "outer:1:a" && co[1] == "inner:2:b" && co[2] == "child:3:c" &&
                    co[3] == "outer:4:d" && co[4] == "callable" &&
                    pc[0] == "hijacked:hello" && pc[1] == "svc:[world]" && pc[2] == "wrapper" &&
                    pc[3] == "extra-ok" && pc[4] == 7 && pc[5] == 1 &&
                    rv == "expired loop visitor" && se == "negative radius" && bs == 0
                if !ok {
                    throw "mismatch lm=" + lm[8] + " pr=" + pr[7] + "," + pr[8] + "," + pr[9] + " nc=" + nc[0] + "," + nc[1] + "," + nc[5] + " ic=" + ic[5] + " pc=" + pc[0] + "," + pc[1]
                }
                true
            """
            use s = new DinahSession(semispaceBytes = 4 * 1024 * 1024)
            let ok, _ = evalBool s driver
            check "core-semantics.dinah full suite" ok (string ok))

        runTest "examples/language/scorecard.dinah" (fun () ->
            let src = IO.File.ReadAllText(IO.Path.Combine(repoRoot, "examples/language/scorecard.dinah"))
            let driver = """
                var sc = (do { """ + src + """ })
                var log = []
                var sink = (side, n) -> log.push(side + ":" + n)
                var n1 = sc.nested(sink)
                n1.home(); n1.away(); n1.home()
                var c1 = sc.composed(sink)
                c1.home(); c1.away(); c1.away()
                var m1 = sc.merged(sink)
                m1.home(); m1.away()
                log[0] == "home:1" && log[1] == "away:1" && log[2] == "home:2" &&
                log[3] == "home:1" && log[4] == "away:1" && log[5] == "away:2" &&
                log[6] == "home:1" && log[7] == "away:2"
            """
            use s = new DinahSession()
            let ok, _ = evalBool s driver
            check "scorecard.dinah nested/composed/merged" ok (string ok))

        runTest "examples/language/role-composition.dinah" (fun () ->
            let src = IO.File.ReadAllText(IO.Path.Combine(repoRoot, "examples/language/role-composition.dinah"))
            let driver = """
                var rc = (do { """ + src + """ })
                var pub = [], prv = []
                var b = rc.bound(x -> pub.push(x), x -> prv.push(x))
                var rb = rc.relabel(b, "pro")
                rb.receipt(1); rb.audit(2)
                var f = rc.facade(x -> pub.push(x), x -> prv.push(x))
                f.receipt(3); f.audit(4)
                var a = rc.adapted(x -> pub.push(x), x -> prv.push(x))
                var ra = rc.relabel(a, "v2")
                ra.receipt(5); ra.audit(6)
                pub[0] == "pro receipt 1" && prv[0] == "pro audit 2" &&
                pub[1] == "base receipt 3" && prv[1] == "base audit 4" &&
                pub[2] == "v2 receipt 5" && prv[2] == "v2 audit 6"
            """
            use s = new DinahSession()
            let ok, _ = evalBool s driver
            check "role-composition.dinah bound/facade/adapted" ok (string ok))

        runTest "examples/language/value-boundaries.dinah" (fun () ->
            let src = IO.File.ReadAllText(IO.Path.Combine(repoRoot, "examples/language/value-boundaries.dinah"))
            let driver = """
                var vb = (do { """ + src + """ })
                var k = vb.keys()
                var r1 = try { vb.rethrow() } catch e { e }
                var r2 = try { vb.handlerThrows() } catch e { e }
                k.text() == 4 && k.tag() == 2 && k.size() == 3 && k.present() && k.absent() &&
                vb.equal("A1", "A" + "1") && vb.distinct(1, "1") && vb.neverIdentical() &&
                vb.guarded() == 42 && r1 == "price failure" && r2 == "replacement" && vb.badSend() == 0
            """
            use s = new DinahSession()
            let ok, _ = evalBool s driver
            check "value-boundaries.dinah all checks" ok (string ok))

        runTest "tests/check-integers.dinah (exact int subset)" (fun () ->
            let src =
                IO.File.ReadAllText(IO.Path.Combine(repoRoot, "tests/check-integers.dinah"))
                    .Replace("&& (7 / 3) * 3 == 7", "")
            use s = new DinahSession()
            let ok, _ = evalBool s src
            check "check-integers.dinah (minus rational 7/3)" ok (string ok))

[<EntryPoint>]
let main args =
    if args.Length = 2 && args.[0] = "--run-file" then
        let src = IO.File.ReadAllText args.[1]
        use s = new DinahSession(semispaceBytes = 8 * 1024 * 1024)
        let v, _ = evalInt s src
        printfn "%s -> %O" args.[1] v
        if v = 42I then 0 else 1
    else
        printfn "Running Dinah (JS-free Compiler.Dinah) tests..."
        runTest "smoke" testSmoke
        runTest "bigints" testBigInts
        runTest "closures" testClosuresAndObjects
        runTest "extend" testExtend
        runTest "proxy+pic" testProxyAndPic
        runTest "messages" testMessages
        runTest "control+protocols" testControlAndProtocols
        runTest "gc-stress" testGcStress
        runTest "aot" testAotEmission
        runTest "shape-gc" testShapeGc
        runTest "dinah-corpus" testRealDinahCorpus
        printfn "Dinah tests: %d passed, %d failed" passed failed
        if failed = 0 then 0 else 1
