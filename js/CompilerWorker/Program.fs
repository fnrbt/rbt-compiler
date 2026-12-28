open System
open System.IO
open System.Runtime.InteropServices
open System.Text
open Js.CompilerWorker.RjsAbi
open Js.CompilerWorker.Entry
open Js.CompilerWorker.RbtOsChan

let private standardBuiltinNames = [|
    "baseline_global_decl_check"; "baseline_global_decl_install"
    "baseline_global_lex_cell"; "baseline_global_lex_store"; "baseline_global_var_create"
    "baseline_named_get"; "baseline_named_set"; "baseline_named_set_strict"
    "computed_string_dynmap_get_ic"; "coro_save_frame"; "for_in_present"
    "gc_collect_minor"; "gc_heap_exhausted"
    "ic_populate_own_data"; "ic_populate_own_dynmap_key"; "ic_try_get_own_dynmap"
    "ic_try_set_own_dynmap"; "ic_try_set_own_dynmap_key"; "invoke_accessor_getter"
    "js_add_slow"; "js_add_slow_runtime"; "js_sub_slow"; "js_sub_slow_runtime"
    "js_mul_slow"; "js_mul_slow_runtime"; "js_div_slow"; "js_div_slow_runtime"
    "js_mod_slow_runtime"; "js_neg_runtime"; "js_not"; "js_bitand"; "js_bitnot"
    "js_bitor"; "js_bitxor"; "js_shl"; "js_shr"; "js_ushr"; "js_in"; "js_instanceof"
    "js_typeof"; "js_increment"; "js_decrement"; "js_construct_apply"; "js_sloppy_this"
    "js_throw_range_error"; "js_throw_stack_overflow"; "loose_eq"; "math_pow"
    "normalize_heap_value"; "num_from_f64_bits"; "objGetFunctionByName"; "obj_create"
    "obj_define_own_data_by_name"; "obj_get_by_name"; "obj_get_by_val"
    "obj_set_by_val"; "obj_set_by_val_strict"; "obj_integrity_level"
    "obj_keys_enum_proto"; "obj_set_prop"; "promise_get_state_any"; "promise_get_value_any"
    "reflect_delete_property"; "strictEqual"; "to_number"; "to_number_runtime"; "to_numeric"
    "to_boolean"; "to_string"; "num_format_host"; "num_format"
    "b4:call-rooted-stack"; "jsLessThan"; "jsLessOrEqual"
|]

let private printSummary (label: string) (ok: bool) (r: RjsCompileResponse) =
    let sb = StringBuilder()
    sb.Append("[RJS-WORKER] ").Append(if ok then "PASS" else "FAIL")
      .Append(" ").Append(label)
      .Append(" code=").Append(if r.CodeInShm then int r.CodeByteLength else r.CodeBytes.Length)
      .Append(if r.CodeInShm then "B(shm)" else "B")
      .Append(" rodata=").Append(r.RoDataBytes.Length).Append("B")
      .Append(" perm=").Append(r.PermBytes.Length).Append("B")
      .Append(" funcs=").Append(r.FuncSlots.Length)
      .Append(" shapes=").Append(r.Shapes.Length)
      .Append(" ics=").Append(r.IcSlots.Length)
      .Append(" syms=").Append(r.NameSymbols.Length)
      .Append(" relocs=").Append(r.Relocs.Length)
      .Append(" exports=").Append(r.ModuleExports.Length) |> ignore
    Console.WriteLine(sb.ToString())

let private runSelfTest () : int =
    let builtins =
        standardBuiltinNames
        |> Array.mapi (fun i nm ->
            { Name = nm; Flags = 0u; AddressVa = 0x460000010000UL + uint64 i * 0x100UL })

    let mkReq kind flags mods edges entryIdx codeCursor : RjsCompileRequest = {
        Kind = kind
        Flags = flags
        TargetArch = ArchX86_64
        CodeVaCursor = codeCursor
        DataVaCursor = 0x560008000000UL
        HeapBaseVa = 0x500000000620UL
        PermBaseVa = 0x500040000000UL
        PermFreeCursor = 0u
        NextFuncIdx = 16u
        NextSourceId = 1u
        NextIcSlotIndex = 0u
        NextShapeCounter = 1UL
        FuncTableBaseVa = 0x520000000000UL
        FuncMetaBaseVa = 0x528000000000UL
        ActivationCountVa = 0x500100014000UL
        IcDataBaseVa = 0x560070000000UL
        ShapeTableBaseVa = 0x560080000000UL
        ImportTableBaseVa = 0x530000400000UL
        GlobalLexicalEpochVa = 0x560090000000UL
        IcSlowGetVa = 0x460001001000UL
        TypeErrorThrowVa = 0x460001002000UL
        GcTrampolineVa = 0x460001003000UL
        TypeErrorDiagBaseVa = 0x500100000000UL
        ComputedKeyWriteFlagVa = 0x500100800130UL
        TypedArrayFastCacheVa = 0x500122000000UL
        NextSymbolId = 1u
        EntryModuleIndex = entryIdx
        SourceShmBytes = 0u
        Modules = mods
        Edges = edges
        Builtins = builtins
        ImportSlots = Array.empty
        NameSymbols = Array.empty
        WordCache = Array.empty
        GlobalIcs = Array.empty
    }

    let baseCursor = 0x460004000000UL

    // 1. Classic script: function + object literal + loop
    let classicSrc =
        "function add(a, b) { return a + b; }\n" +
        "var o = { x: 20, y: 22 };\n" +
        "var sum = 0;\n" +
        "for (var i = 0; i < 4; i++) { sum = add(sum, o.x + o.y); }\n" +
        "sum;\n"
    let req1 =
        mkReq KindClassicScript 0u
            [| { Url = "inline:test.js"; BaseUrl = "inline:"; SourceUtf8 = Encoding.UTF8.GetBytes classicSrc; SourceId = 1u; ShmSourceOffset = 0u; ShmSourceLength = 0u } |]
            Array.empty 0u baseCursor
    let rawResp1 = compileRequestBytes (encodeRequest req1)
    let mutable nextCursor = baseCursor
    let rc1 =
        match decodeResponse rawResp1 with
        | Error e ->
            Console.WriteLine("[RJS-WORKER] FAIL decode classic: " + e)
            1
        | Ok r1 when r1.Status <> StatusOk ->
            Console.WriteLine("[RJS-WORKER] FAIL classic status=" + string r1.Status + " err=" + r1.ErrorMessage)
            1
        | Ok r1 ->
            nextCursor <- (baseCursor + uint64 r1.CodeBytes.Length + 0xFFFUL) &&& (~~~0xFFFUL)
            let ok1 =
                r1.CodeBytes.Length > 0 &&
                r1.EntryVa >= req1.CodeVaCursor &&
                r1.FuncSlots.Length > 0 &&
                r1.Shapes.Length > 0 &&
                r1.RoDataBytes.Length > 0 &&
                r1.Relocs.Length > 0
            printSummary "classic" ok1 r1
            if ok1 then 0 else 1

    // 2. ES module graph (hot cache, advancing code cursor)
    let mathMod : RjsModuleEntry = {
        Url = "https://example.test/math.js"
        BaseUrl = "https://example.test/"
        SourceUtf8 = Encoding.UTF8.GetBytes("export function add(a, b) { return a + b; }\n")
        SourceId = 2u
        ShmSourceOffset = 0u
        ShmSourceLength = 0u
    }
    let entryMod : RjsModuleEntry = {
        Url = "https://example.test/entry.js"
        BaseUrl = "https://example.test/"
        SourceUtf8 = Encoding.UTF8.GetBytes("import { add } from './math.js';\nexport const answer = add(20, 22);\n")
        SourceId = 3u
        ShmSourceOffset = 0u
        ShmSourceLength = 0u
    }
    let req2 =
        mkReq KindEsModuleGraph 0u
            [| mathMod; entryMod |]
            [| { ImporterIdx = 1u; TargetIdx = 0u; Specifier = "./math.js" } |]
            1u nextCursor
    let rawResp2 = compileRequestBytes (encodeRequest req2)
    let rc2 =
        match decodeResponse rawResp2 with
        | Error e ->
            Console.WriteLine("[RJS-WORKER] FAIL decode esm: " + e)
            1
        | Ok r2 when r2.Status <> StatusOk ->
            Console.WriteLine("[RJS-WORKER] FAIL esm status=" + string r2.Status + " err=" + r2.ErrorMessage)
            1
        | Ok r2 ->
            let ok2 =
                r2.CodeBytes.Length > 0 &&
                r2.EntryVa >= req2.CodeVaCursor &&
                r2.ModuleExports.Length > 0
            printSummary "esm" ok2 r2
            if ok2 then 0 else 1

    // 3. ES module graph with ReqFlagResetCaches (deterministic cold-cache output)
    let req3 =
        mkReq KindEsModuleGraph ReqFlagResetCaches
            [| mathMod; entryMod |]
            [| { ImporterIdx = 1u; TargetIdx = 0u; Specifier = "./math.js" } |]
            1u baseCursor
    let rawResp3 = compileRequestBytes (encodeRequest req3)
    let rc3 =
        match decodeResponse rawResp3 with
        | Error e ->
            Console.WriteLine("[RJS-WORKER] FAIL decode esm-cold: " + e)
            1
        | Ok r3 when r3.Status <> StatusOk ->
            Console.WriteLine("[RJS-WORKER] FAIL esm-cold status=" + string r3.Status + " err=" + r3.ErrorMessage)
            1
        | Ok r3 ->
            let ok3 =
                r3.CodeBytes.Length > 15000 &&
                r3.EntryVa >= baseCursor &&
                r3.ModuleExports.Length = 2
            printSummary "esm-cold" ok3 r3
            if ok3 then 0 else 1

    // 4. Zero-copy SHM source + SHM code output path (simulated pinned SHM buffer)
    let shmSrcBytes = Encoding.UTF8.GetBytes classicSrc
    let shmSrcHandle = GCHandle.Alloc(shmSrcBytes, GCHandleType.Pinned)
    let mutable shmCapturedCode = Array.empty<byte>
    let rc4 =
        try
            let req4 = {
                mkReq KindClassicScript (ReqFlagResetCaches ||| ReqFlagSourceInShm)
                    [| { Url = "https://example.test/shm.js"; BaseUrl = "https://example.test/"; SourceUtf8 = Array.empty; SourceId = 1u; ShmSourceOffset = 0u; ShmSourceLength = uint32 shmSrcBytes.Length } |]
                    Array.empty 0u baseCursor with
                    SourceShmBytes = uint32 shmSrcBytes.Length
            }
            let (rawResp4, outShmH) =
                compileRequestBytesToShmCode
                    (encodeRequest req4)
                    (shmSrcHandle.AddrOfPinnedObject())
                    shmSrcBytes.Length
                    (fun codeArr codeLen ->
                        let copy = Array.zeroCreate<byte> codeLen
                        Array.Copy(codeArr, 0, copy, 0, codeLen)
                        shmCapturedCode <- copy
                        Ok 42L)
            match decodeResponse rawResp4 with
            | Error e ->
                Console.WriteLine("[RJS-WORKER] FAIL decode shm: " + e)
                1
            | Ok r4 when r4.Status <> StatusOk ->
                Console.WriteLine("[RJS-WORKER] FAIL shm status=" + string r4.Status + " err=" + r4.ErrorMessage)
                1
            | Ok r4 ->
                let ok4 =
                    r4.CodeInShm &&
                    r4.CodeBytes.Length = 0 &&
                    outShmH = 42L &&
                    r4.CodeByteLength > 0u &&
                    shmCapturedCode.Length = int r4.CodeByteLength
                printSummary "shm-zerocopy" ok4 r4
                if ok4 then 0 else 1
        finally
            shmSrcHandle.Free()

    // 5. RJSZ 16-byte envelope + packed [codePages | metaPages] SHM output path
    let shmEnvHandle = GCHandle.Alloc(shmSrcBytes, GCHandleType.Pinned)
    let mutable packedShm = Array.empty<byte>
    let mutable packedMetaOff = 0
    let mutable packedCodeLen = 0
    let rc5 =
        try
            let req5 = {
                mkReq KindClassicScript (ReqFlagResetCaches ||| ReqFlagSourceInShm)
                    [| { Url = "https://example.test/rjsz.js"; BaseUrl = "https://example.test/"; SourceUtf8 = Array.empty; SourceId = 1u; ShmSourceOffset = 0u; ShmSourceLength = uint32 shmSrcBytes.Length } |]
                    Array.empty 0u baseCursor with
                    SourceShmBytes = uint32 shmSrcBytes.Length
            }
            let (env, outShmH) =
                compileRequestBytesToShmEnvelope
                    (encodeRequest req5)
                    (shmEnvHandle.AddrOfPinnedObject())
                    shmSrcBytes.Length
                    (fun codeArr codeLen metaBytes ->
                        let codePages = if codeLen > 0 then (codeLen + 4095) / 4096 else 0
                        let metaOff = codePages * 4096
                        let metaPages = (metaBytes.Length + 4095) / 4096
                        let buf = Array.zeroCreate<byte> ((codePages + metaPages) * 4096)
                        if codeLen > 0 then
                            Array.Copy(codeArr, 0, buf, 0, codeLen)
                        Array.Copy(metaBytes, 0, buf, metaOff, metaBytes.Length)
                        packedShm <- buf
                        packedMetaOff <- metaOff
                        packedCodeLen <- codeLen
                        Ok (77L, metaOff))
            let rdU32 (b: byte[]) (off: int) =
                uint32 b.[off] ||| (uint32 b.[off + 1] <<< 8) ||| (uint32 b.[off + 2] <<< 16) ||| (uint32 b.[off + 3] <<< 24)
            let expectedMetaOff = if packedCodeLen > 0 then ((packedCodeLen + 4095) / 4096) * 4096 else 0
            if env.Length <> 16 || rdU32 env 0 <> RjszEnvelopeMagic || outShmH <> 77L then
                Console.WriteLine("[RJS-WORKER] FAIL rjsz envelope header")
                1
            else
                let envCodeLen = int (rdU32 env 4)
                let envMetaOff = int (rdU32 env 8)
                let envMetaLen = int (rdU32 env 12)
                if envCodeLen <> packedCodeLen || envMetaOff <> expectedMetaOff || envMetaLen <= 0 || envMetaOff + envMetaLen > packedShm.Length then
                    Console.WriteLine("[RJS-WORKER] FAIL rjsz envelope bounds")
                    1
                else
                    let metaSlice = Array.zeroCreate<byte> envMetaLen
                    Array.Copy(packedShm, envMetaOff, metaSlice, 0, envMetaLen)
                    match decodeResponse metaSlice with
                    | Error e ->
                        Console.WriteLine("[RJS-WORKER] FAIL decode rjsz meta: " + e)
                        1
                    | Ok r5 when r5.Status <> StatusOk ->
                        Console.WriteLine("[RJS-WORKER] FAIL rjsz status=" + string r5.Status + " err=" + r5.ErrorMessage)
                        1
                    | Ok r5 ->
                        let ok5 = r5.CodeInShm && r5.CodeByteLength = uint32 envCodeLen && envCodeLen > 0
                        printSummary "rjsz-envelope" ok5 r5
                        if ok5 then 0 else 1
        finally
            shmEnvHandle.Free()

    if rc1 = 0 && rc2 = 0 && rc3 = 0 && rc4 = 0 && rc5 = 0 then 0 else 1

#if RBT_OS_WORKER
let private runOsChanLoop (chanCap: uint64) : int =
    let mutable rxBuf = Array.zeroCreate<byte> (4 * 1024 * 1024)
    let mutable running = true
    while running do
        let mutable tag = 0u
        let mutable inShm = 0L
        let rxPin = GCHandle.Alloc(rxBuf, GCHandleType.Pinned)
        let n =
            try
                Native.chanRecvCap(chanCap, &tag, rxPin.AddrOfPinnedObject(), unativeint rxBuf.Length, &inShm)
            finally
                rxPin.Free()
        if n = ErrNoMem && rxBuf.Length < 16 * 1024 * 1024 then
            rxBuf <- Array.zeroCreate<byte> (rxBuf.Length * 2)
        elif n < 0L then
            Console.Error.WriteLine("[RJS-WORKER] chanRecvCap failed rc=" + string n)
            running <- false
        elif n = 0L then
            if inShm > 0L then Native.shmClose(inShm) |> ignore
            running <- false
        else
            let msgLen = int n
            let reqBytes = Array.zeroCreate<byte> msgLen
            Array.Copy(rxBuf, 0, reqBytes, 0, msgLen)
            let mutable mappedSrcVa = 0UL
            let mutable srcShmBytes = 0
            try
                if inShm > 0L then
                    match decodeRequest reqBytes with
                    | Ok req when (req.Flags &&& ReqFlagSourceInShm) <> 0u && req.SourceShmBytes > 0u ->
                        let pages = unativeint ((int req.SourceShmBytes + 4095) / 4096)
                        let mutable va = 0UL
                        if Native.shmMap(inShm, 0un, pages, ProtReadOnly, &va) = 0 && va <> 0UL then
                            mappedSrcVa <- va
                            srcShmBytes <- int req.SourceShmBytes
                    | _ -> ()
                let (respBytes, outShm) =
                    compileRequestBytesToShmEnvelope
                        reqBytes
                        (nativeint (int64 mappedSrcVa))
                        srcShmBytes
                        writeCodeAndMetaToShm
                let txPin = GCHandle.Alloc(respBytes, GCHandleType.Pinned)
                let sent =
                    try
                        let flags = if outShm > 0L then ShmSendFlagMove else 0u
                        Native.chanSendCap(chanCap, 1u, txPin.AddrOfPinnedObject(), unativeint respBytes.Length, outShm, flags)
                    finally
                        txPin.Free()
                if sent < 0L then
                    Console.Error.WriteLine("[RJS-WORKER] chanSendCap failed rc=" + string sent + " len=" + string respBytes.Length + " shm=" + string outShm)
                    if outShm > 0L then Native.shmClose(outShm) |> ignore
                    running <- false
            finally
                if mappedSrcVa <> 0UL then Native.shmUnmap(mappedSrcVa) |> ignore
                if inShm > 0L then Native.shmClose(inShm) |> ignore
    0
#endif

let private runMemPipeLoop (fd: int) : int =
    // Linux MemPipe is shared memory: it has no kernel EOF when a browser
    // crashes. The parent's redirected stdin is a lifetime signal only.
    if Environment.GetEnvironmentVariable("RBT_RJS_PARENT_PIPE") = "1" then
        let watch = Threading.Thread(fun () ->
            use input = Console.OpenStandardInput()
            if input.ReadByte() = -1 then Environment.Exit 0)
        watch.IsBackground <- true
        watch.Start()
    match Rbt.Ipc.LinuxMemPipe.attachFd fd true true with
    | Error e ->
        Console.Error.WriteLine("[RJS-WORKER] MemPipe attach failed: " + e)
        1
    | Ok pipe ->
        use _p = pipe
        let ep = pipe.Endpoint
        let mutable running = true
        while running do
            match Rbt.Ipc.MemPipe.readMessageBytes ep -1 with
            | Ok (Some (_kind, reqBytes)) ->
                if reqBytes.Length = 0 then
                    running <- false
                else
                    let respBytes = compileRequestBytes reqBytes
                    match Rbt.Ipc.MemPipe.writeMessageBytes ep 1u respBytes with
                    | Ok _ -> ()
                    | Error _ -> running <- false
            | Ok None ->
                running <- false
            | Error e ->
                Console.Error.WriteLine("[RJS-WORKER] MemPipe read error: " + e)
                running <- false
        0

[<EntryPoint>]
let main argv =
    if argv.Length = 0 then
        let osChanEnv =
#if RBT_OS_WORKER
            Environment.GetEnvironmentVariable("RBT_OSCHAN_CAP")
#else
            null
#endif
#if RBT_OS_WORKER
        match osChanEnv with
        | s when not (String.IsNullOrEmpty s) ->
            match UInt64.TryParse(s) with
            | true, cap when cap > 0UL -> runOsChanLoop cap
            | _ ->
                Console.Error.WriteLine("Invalid RBT_OSCHAN_CAP: " + s)
                2
        | _ ->
            match Environment.GetEnvironmentVariable("RBT_MEMPIPE_FD") with
            | null | "" -> runSelfTest ()
            | s ->
                match Int32.TryParse(s) with
                | true, fd when fd >= 0 -> runMemPipeLoop fd
                | _ ->
                    Console.Error.WriteLine("Invalid RBT_MEMPIPE_FD: " + s)
                    2
#else
        ignore osChanEnv
        match Environment.GetEnvironmentVariable("RBT_MEMPIPE_FD") with
        | null | "" -> runSelfTest ()
        | s ->
            match Int32.TryParse(s) with
            | true, fd when fd >= 0 -> runMemPipeLoop fd
            | _ ->
                Console.Error.WriteLine("Invalid RBT_MEMPIPE_FD: " + s)
                2
#endif
    elif argv.[0] = "--self-test" then
        runSelfTest ()
    elif argv.[0] = "--mempipe-fd" && argv.Length = 2 then
        match Int32.TryParse(argv.[1]) with
        | true, fd when fd >= 0 -> runMemPipeLoop fd
        | _ ->
            Console.Error.WriteLine("Invalid --mempipe-fd: " + argv.[1])
            2
    elif argv.Length = 2 then
        let reqBytes = File.ReadAllBytes(argv.[0])
        let respBytes = compileRequestBytes reqBytes
        File.WriteAllBytes(argv.[1], respBytes)
        0
    else
        Console.Error.WriteLine("Usage: Js.CompilerWorker [--self-test | --mempipe-fd <fd> | <in.rjsr> <out.rjsp>]")
        2
