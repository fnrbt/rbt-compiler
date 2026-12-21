#load "Compression.fs"

open System
open System.IO
open System.IO.Compression
open System.Text
open Rbt.Stdlib.Compression

let mutable passed = 0
let mutable failed = 0

let check (name: string) (cond: bool) =
    if cond then
        passed <- passed + 1
    else
        failed <- failed + 1
        printfn "FAIL: %s" name

let checkBytes (name: string) (expected: byte[]) (actual: Result<byte[], string>) =
    match actual with
    | Ok bytes when bytes = expected -> passed <- passed + 1
    | Ok bytes ->
        failed <- failed + 1
        let mutable diffIdx = -1
        let lim = min expected.Length bytes.Length
        let mutable i = 0
        while i < lim && diffIdx < 0 do
            if expected.[i] <> bytes.[i] then diffIdx <- i
            i <- i + 1
        printfn "FAIL: %s (expected len %d, got len %d, first diff at %d)" name expected.Length bytes.Length diffIdx
    | Error e ->
        failed <- failed + 1
        printfn "FAIL: %s (unexpected error: %s)" name e

let checkError (name: string) (actual: Result<byte[], string>) =
    match actual with
    | Error _ -> passed <- passed + 1
    | Ok bytes ->
        failed <- failed + 1
        printfn "FAIL: %s (expected Error, got Ok len %d)" name bytes.Length

let dotNetDeflate (level: CompressionLevel) (data: byte[]) =
    use ms = new MemoryStream()
    (use ds = new DeflateStream(ms, level, true)
     ds.Write(data, 0, data.Length))
    ms.ToArray()

let dotNetInflate (data: byte[]) =
    use ms = new MemoryStream(data)
    use ds = new DeflateStream(ms, CompressionMode.Decompress)
    use out = new MemoryStream()
    ds.CopyTo(out)
    out.ToArray()

let dotNetZlib (level: CompressionLevel) (data: byte[]) =
    use ms = new MemoryStream()
    (use zs = new ZLibStream(ms, level, true)
     zs.Write(data, 0, data.Length))
    ms.ToArray()

let dotNetUnzlib (data: byte[]) =
    use ms = new MemoryStream(data)
    use zs = new ZLibStream(ms, CompressionMode.Decompress)
    use out = new MemoryStream()
    zs.CopyTo(out)
    out.ToArray()

let dotNetGzip (level: CompressionLevel) (data: byte[]) =
    use ms = new MemoryStream()
    (use gs = new GZipStream(ms, level, true)
     gs.Write(data, 0, data.Length))
    ms.ToArray()

let dotNetUngzip (data: byte[]) =
    use ms = new MemoryStream(data)
    use gs = new GZipStream(ms, CompressionMode.Decompress)
    use out = new MemoryStream()
    gs.CopyTo(out)
    out.ToArray()

let dotNetBrotli (quality: int) (window: int) (data: byte[]) =
    let maxLen = BrotliEncoder.GetMaxCompressedLength(data.Length)
    let dst = Array.zeroCreate<byte> maxLen
    let mutable written = 0
    if not (BrotliEncoder.TryCompress(ReadOnlySpan<byte>(data), Span<byte>(dst), &written, quality, window)) then
        failwithf "BrotliEncoder failed q=%d w=%d len=%d" quality window data.Length
    Array.sub dst 0 written

// Deterministic PRNG
let makeRandom (seed: uint32) (len: int) =
    let mutable x = seed
    Array.init len (fun _ ->
        x <- x ^^^ (x <<< 13)
        x <- x ^^^ (x >>> 17)
        x <- x ^^^ (x <<< 5)
        byte (x &&& 0xFFu))

let repeatBytes (pattern: byte[]) (count: int) =
    let out = Array.zeroCreate<byte> (pattern.Length * count)
    for i = 0 to count - 1 do
        Array.Copy(pattern, 0, out, i * pattern.Length, pattern.Length)
    out

let htmlCssSample =
    let chunk = """<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <title>Compression Differential Verification Page</title>
  <style>
    body { font-family: system-ui, -apple-system, sans-serif; margin: 0; padding: 16px; color: #222; background: #fafafa; }
    .container { max-width: 960px; margin: 0 auto; border: 1px solid #ddd; border-radius: 6px; padding: 24px; }
    .button { display: inline-block; padding: 8px 16px; background: #0066cc; color: #fff; text-decoration: none; }
    .card { margin: 12px 0; padding: 12px; border-bottom: 1px solid #eee; }
    h1, h2, h3 { font-weight: 600; line-height: 1.3; }
  </style>
</head>
<body>
  <div class="container">
    <h1>Applications, Documents, Configuration, and Information</h1>
    <p>The quick brown fox jumps over the lazy dog. This paragraph contains common English words and HTML attributes that exercise the Brotli static dictionary and RFC 7932 Appendix B transforms, including UPPERCASE, Titlecase, punctuation, quotes, and URLs like https://example.com/applications/index.html.</p>
    <ul>
      <li>First item in the navigation list with some descriptive text.</li>
      <li>Second item for the documentation section and reference manual.</li>
      <li>Third item describing the implementation of DEFLATE, zlib, gzip, and Brotli.</li>
    </ul>
  </div>
</body>
</html>
"""
    Encoding.UTF8.GetBytes(String.replicate 12 chunk)

let utf8Sample =
    Encoding.UTF8.GetBytes(String.replicate 40 "Héllo Wörld! Café résumé naïve — Ελληνικά, Привет мир, 日本語のテキスト, 中文测试, 한국어, 🚀🎉🔥.\n")

let signedSample =
    Array.init 20000 (fun i ->
        let v = int (Math.Sin(float i * 0.05) * 120.0 + Math.Cos(float i * 0.013) * 60.0)
        byte (v &&& 0xFF))

let multiBlockMixed =
    let parts = [|
        repeatBytes (Encoding.ASCII.GetBytes("REPEATED_BLOCK_DATA_0123456789ABCDEF_")) 1200 // ~44 KB
        makeRandom 0xDEADBEEFu 40000                                                         // 40 KB incompressible
        htmlCssSample                                                                        // ~15 KB HTML/CSS
    |]
    let total = parts |> Array.sumBy Array.length
    let out = Array.zeroCreate<byte> total
    let mutable off = 0
    for p in parts do
        Array.Copy(p, 0, out, off, p.Length)
        off <- off + p.Length
    out

let payloads : (string * byte[])[] = [|
    "empty", [||]
    "1-byte", [| 0x42uy |]
    "short-ascii", Encoding.ASCII.GetBytes("Hello, compression world!")
    "repetitive-50k", repeatBytes (Encoding.ASCII.GetBytes("abcde")) 10000
    "zeros-100k", Array.zeroCreate<byte> 100000
    "random-1k", makeRandom 12345u 1024
    "random-80k", makeRandom 987654321u 80000
    "html-css", htmlCssSample
    "utf8-multibyte", utf8Sample
    "signed-wave", signedSample
    "multi-block-mixed", multiBlockMixed
|]

let levels = [|
    "NoCompression", CompressionLevel.NoCompression
    "Fastest", CompressionLevel.Fastest
    "Optimal", CompressionLevel.Optimal
    "SmallestSize", CompressionLevel.SmallestSize
|]

// 1. DEFLATE / ZLIB / GZIP differential tests
for (name, data) in payloads do
    // Round-trip our deflate -> .NET & ours
    let dOwn = deflate data
    check (sprintf "deflate->dotNet %s" name) (dotNetInflate dOwn = data)
    checkBytes (sprintf "deflate->inflateDeflate %s" name) data (inflateDeflate data.Length dOwn)

    let zOwn = deflateZlib data
    check (sprintf "deflateZlib->dotNet %s" name) (dotNetUnzlib zOwn = data)
    checkBytes (sprintf "deflateZlib->inflateZlib %s" name) data (inflateZlib data.Length zOwn)

    let gOwn = deflateGzip data
    check (sprintf "deflateGzip->dotNet %s" name) (dotNetUngzip gOwn = data)
    checkBytes (sprintf "deflateGzip->inflateGzip %s" name) data (inflateGzip data.Length gOwn)

    // .NET -> ours across all CompressionLevels
    // Note: in .NET, disposing DeflateStream/ZLibStream/GZipStream after writing 0 bytes emits an empty byte[].
    for (lname, lvl) in levels do
        let dNet = dotNetDeflate lvl data
        if data.Length = 0 && dNet.Length = 0 then passed <- passed + 1
        else checkBytes (sprintf "dotNetDeflate(%s)->ours %s" lname name) data (inflateDeflate data.Length dNet)

        let zNet = dotNetZlib lvl data
        if data.Length = 0 && zNet.Length = 0 then passed <- passed + 1
        else checkBytes (sprintf "dotNetZlib(%s)->ours %s" lname name) data (inflateZlib data.Length zNet)

        let gNet = dotNetGzip lvl data
        if data.Length = 0 && gNet.Length = 0 then passed <- passed + 1
        else checkBytes (sprintf "dotNetGzip(%s)->ours %s" lname name) data (inflateGzip data.Length gNet)

// Verify deflate actually compresses repetitive data and stays compact on random data
let rep50k = snd payloads.[3]
let rand80k = snd payloads.[6]
check "deflate compresses repetitive" ((deflate rep50k).Length < rep50k.Length / 10)
check "deflate stored fallback on random" ((deflate rand80k).Length <= rand80k.Length + 20)

// 2. Brotli differential tests across qualities 0..11 and multiple window sizes
for (name, data) in payloads do
    for q in [| 0; 1; 4; 6; 9; 11 |] do
        let w = if data.Length > 32768 then 22 else 18
        let br = dotNetBrotli q w data
        checkBytes (sprintf "brotli(q=%d,w=%d)->ours %s" q w name) data (decompressBrotli data.Length br)

// Extra Brotli window-bit sweeps (10..24) on htmlCssSample
for w = 10 to 24 do
    let br = dotNetBrotli 5 w htmlCssSample
    checkBytes (sprintf "brotli(q=5,w=%d)->ours html-css" w) htmlCssSample (decompressBrotli htmlCssSample.Length br)

// BrotliStream wrapper check
for (lname, lvl) in levels do
    use ms = new MemoryStream()
    (use bs = new BrotliStream(ms, lvl, true)
     bs.Write(htmlCssSample, 0, htmlCssSample.Length))
    checkBytes (sprintf "BrotliStream(%s)->ours html-css" lname) htmlCssSample (decompressBrotli htmlCssSample.Length (ms.ToArray()))

// Brotli metadata block + uncompressed meta-block handcrafted stream
let brMetaAndUncomp =
    let payload = Encoding.ASCII.GetBytes("Meta+Uncomp!")
    // WBITS=16 (0), MB1: ISLAST=0 (0), MNIBBLES=3 (metadata) (11), RESV=0 (0), MSKIPBYTES=1 (01), MLEN-1=2 (0x02), align to byte
    // bits: 0 0 11 0 01 = 0b01001100 = 0x4C (7 bits -> 1 zero pad bit = 0x4C)
    // wait: LSB-first: b0=0, b1=0, b2=1, b3=1, b4=0, b5=1, b6=0 => 0x2C, byte 1 = 0x02 (len=3), bytes 2..4 = 0xAA, 0xBB, 0xCC
    let ms = new MemoryStream()
    let mutable bits = 0UL
    let mutable n = 0
    let wr (v: uint64) (c: int) =
        bits <- bits ||| (v <<< n)
        n <- n + c
        while n >= 8 do
            ms.WriteByte(byte (bits &&& 0xFFUL))
            bits <- bits >>> 8
            n <- n - 8
    let align () =
        if n > 0 then
            ms.WriteByte(byte (bits &&& 0xFFUL))
            bits <- 0UL
            n <- 0
    wr 0UL 1      // WBITS=16
    wr 0UL 1      // ISLAST=0
    wr 3UL 2      // MNIBBLES=0 (metadata)
    wr 0UL 1      // reserved=0
    wr 1UL 2      // MSKIPBYTES=1
    wr 2UL 8      // mlen = 3
    align ()
    ms.Write([| 0xAAuy; 0xBBuy; 0xCCuy |], 0, 3)
    // MB2: uncompressed
    wr 0UL 1      // ISLAST=0
    wr 0UL 2      // MNIBBLES=4
    wr (uint64 (payload.Length - 1)) 16
    wr 1UL 1      // ISUNCOMPRESSED=1
    align ()
    ms.Write(payload, 0, payload.Length)
    // MB3: ISLAST=1, ISLASTEMPTY=1
    wr 1UL 1
    wr 1UL 1
    align ()
    ms.ToArray()
checkBytes "brotli metadata + uncompressed + empty" (Encoding.ASCII.GetBytes("Meta+Uncomp!")) (decompressBrotli 1024 brMetaAndUncomp)

// 3. Gzip optional flags (FEXTRA, FNAME, FCOMMENT, FHCRC) & concatenated members
let crc32Ref (data: byte[]) (off: int) (len: int) =
    let mutable c = 0xFFFFFFFFu
    for i = off to off + len - 1 do
        c <- c ^^^ uint32 data.[i]
        for _ = 0 to 7 do
            c <- if (c &&& 1u) <> 0u then 0xEDB88320u ^^^ (c >>> 1) else c >>> 1
    c ^^^ 0xFFFFFFFFu

let makeGzipWithFlags (payload: byte[]) (useHcrc: bool) =
    let body = dotNetDeflate CompressionLevel.Optimal payload
    let ms = new MemoryStream()
    let flg = 0x04 ||| 0x08 ||| 0x10 ||| (if useHcrc then 0x02 else 0x00)
    ms.Write([| 0x1Fuy; 0x8Buy; 0x08uy; byte flg; 0uy; 0uy; 0uy; 0uy; 0uy; 0x03uy |], 0, 10)
    // FEXTRA (len=4)
    ms.Write([| 4uy; 0uy; 0x41uy; 0x42uy; 0x00uy; 0x00uy |], 0, 6)
    // FNAME
    let fn = Encoding.ASCII.GetBytes("hello.txt\000")
    ms.Write(fn, 0, fn.Length)
    // FCOMMENT
    let fc = Encoding.ASCII.GetBytes("test comment\000")
    ms.Write(fc, 0, fc.Length)
    if useHcrc then
        let hdr = ms.ToArray()
        let hcrc = crc32Ref hdr 0 hdr.Length &&& 0xFFFFu
        ms.WriteByte(byte (hcrc &&& 0xFFu))
        ms.WriteByte(byte ((hcrc >>> 8) &&& 0xFFu))
    ms.Write(body, 0, body.Length)
    let crc = crc32Ref payload 0 payload.Length
    ms.Write(BitConverter.GetBytes(crc), 0, 4)
    ms.Write(BitConverter.GetBytes(uint32 payload.Length), 0, 4)
    ms.ToArray()

let gzFlagPayload = Encoding.ASCII.GetBytes("Gzip flags check payload! 1234567890")
let gzWithAll = makeGzipWithFlags gzFlagPayload true
checkBytes "gzip all header flags + FHCRC" gzFlagPayload (inflateGzip 1024 gzWithAll)

// Concatenated gzip members
let gzConcat =
    let m1 = deflateGzip (Encoding.ASCII.GetBytes("Member one. "))
    let m2 = deflateGzip (Encoding.ASCII.GetBytes("Member two."))
    Array.append m1 m2
checkBytes "gzip concatenated members" (Encoding.ASCII.GetBytes("Member one. Member two.")) (inflateGzip 1024 gzConcat)

// 4. Error handling & zip-bomb cap tests
let sample = Encoding.ASCII.GetBytes("Hello, error checking world! Repeated repeated repeated.")
let dSample = deflate sample
let zSample = deflateZlib sample
let gSample = deflateGzip sample
let bSample = dotNetBrotli 6 20 sample

// maxOutputBytes cap
checkError "inflateDeflate maxOutputBytes cap-1" (inflateDeflate (sample.Length - 1) dSample)
checkBytes "inflateDeflate maxOutputBytes exact" sample (inflateDeflate sample.Length dSample)
checkError "inflateDeflate negative cap" (inflateDeflate -1 dSample)

checkError "inflateZlib maxOutputBytes cap-1" (inflateZlib (sample.Length - 1) zSample)
checkBytes "inflateZlib maxOutputBytes exact" sample (inflateZlib sample.Length zSample)

checkError "inflateGzip maxOutputBytes cap-1" (inflateGzip (sample.Length - 1) gSample)
checkBytes "inflateGzip maxOutputBytes exact" sample (inflateGzip sample.Length gSample)

checkError "decompressBrotli maxOutputBytes cap-1" (decompressBrotli (sample.Length - 1) bSample)
checkBytes "decompressBrotli maxOutputBytes exact" sample (decompressBrotli sample.Length bSample)

// Zip bomb: 100 KB of zeros capped at 1024 bytes
let zeros100k = Array.zeroCreate<byte> 100000
checkError "zip-bomb deflate" (inflateDeflate 1024 (deflate zeros100k))
checkError "zip-bomb zlib" (inflateZlib 1024 (deflateZlib zeros100k))
checkError "zip-bomb gzip" (inflateGzip 1024 (deflateGzip zeros100k))
checkError "zip-bomb brotli" (decompressBrotli 1024 (dotNetBrotli 6 20 zeros100k))

// Corrupt zlib header/checksum/FDICT/trailing
let badZlibCm = Array.copy zSample in badZlibCm.[0] <- 0x77uy
checkError "zlib bad CM" (inflateZlib 1024 badZlibCm)
let badZlibCinfo = Array.copy zSample in badZlibCinfo.[0] <- 0x88uy
checkError "zlib bad CINFO" (inflateZlib 1024 badZlibCinfo)
let badZlibFcheck = Array.copy zSample in badZlibFcheck.[1] <- badZlibFcheck.[1] ^^^ 1uy
checkError "zlib bad FCHECK" (inflateZlib 1024 badZlibFcheck)
let badZlibFdict = [| 0x78uy; 0xBBuy; 0x00uy; 0x00uy; 0x00uy; 0x00uy |] // (0x78BB % 31 = 0, FDICT=1)
checkError "zlib FDICT rejected" (inflateZlib 1024 badZlibFdict)
let badZlibAdler = Array.copy zSample in badZlibAdler.[badZlibAdler.Length - 1] <- badZlibAdler.[badZlibAdler.Length - 1] ^^^ 1uy
checkError "zlib bad Adler-32" (inflateZlib 1024 badZlibAdler)
checkError "zlib trailing junk" (inflateZlib 1024 (Array.append zSample [| 0uy |]))
checkError "zlib truncated" (inflateZlib 1024 (Array.sub zSample 0 (zSample.Length - 1)))

// Corrupt gzip header/FHCRC/CRC32/ISIZE/truncated
let badGzMagic = Array.copy gSample in badGzMagic.[0] <- 0x00uy
checkError "gzip bad magic" (inflateGzip 1024 badGzMagic)
let badGzHcrc = Array.copy gzWithAll
// Flip byte in FHCRC (right before deflate body)
let hcrcPos = 10 + 6 + 10 + 13
badGzHcrc.[hcrcPos] <- badGzHcrc.[hcrcPos] ^^^ 1uy
checkError "gzip bad FHCRC" (inflateGzip 1024 badGzHcrc)
let badGzCrc = Array.copy gSample in badGzCrc.[badGzCrc.Length - 8] <- badGzCrc.[badGzCrc.Length - 8] ^^^ 1uy
checkError "gzip bad CRC-32" (inflateGzip 1024 badGzCrc)
let badGzIsize = Array.copy gSample in badGzIsize.[badGzIsize.Length - 1] <- badGzIsize.[badGzIsize.Length - 1] ^^^ 1uy
checkError "gzip bad ISIZE" (inflateGzip 1024 badGzIsize)
checkError "gzip truncated" (inflateGzip 1024 (Array.sub gSample 0 (gSample.Length - 1)))
checkError "gzip empty input" (inflateGzip 1024 [||])

// Corrupt deflate
checkError "deflate reserved block type" (inflateDeflate 1024 [| 0x07uy |])
checkError "deflate stored NLEN mismatch" (inflateDeflate 1024 [| 0x01uy; 0x01uy; 0x00uy; 0x00uy; 0x00uy; 0x41uy |])
checkError "deflate truncated" (inflateDeflate 1024 (Array.sub dSample 0 (dSample.Length - 1)))

// Corrupt Brotli
checkError "brotli empty input" (decompressBrotli 1024 [||])
checkError "brotli invalid wbits" (decompressBrotli 1024 [| 0x11uy |]) // 1, 000, 001 -> n2=1 invalid
checkError "brotli truncated" (decompressBrotli 1024 (Array.sub bSample 0 (bSample.Length - 1)))
checkError "brotli trailing junk" (decompressBrotli 1024 (Array.append bSample [| 0uy |]))

// 5. Stateful zero-copy streaming decompressor tests
let streamDecode
    (step: byte[] -> int -> int -> byte[] -> int -> int -> struct (DecodeStatus * int * int))
    (isDone: unit -> bool)
    (totalOut: unit -> int)
    (lastErr: unit -> string)
    (src: byte[])
    (inChunk: int)
    (outChunk: int)
    (useRandomIn: bool)
    (useOffsets: bool)
    (seed: uint32)
    : Result<byte[] * int, string> =
    let inPad = if useOffsets then 5 else 0
    let outPad = if useOffsets then 7 else 0
    let paddedIn = Array.zeroCreate<byte> (inPad + src.Length + inPad)
    if src.Length > 0 then Array.Copy(src, 0, paddedIn, inPad, src.Length)
    let outSlice = Array.zeroCreate<byte> (outPad + outChunk + outPad)
    let outMs = new MemoryStream()
    let mutable rng = seed
    let nextRandIn () =
        rng <- rng ^^^ (rng <<< 13)
        rng <- rng ^^^ (rng >>> 17)
        rng <- rng ^^^ (rng <<< 5)
        1 + int (rng % 23u)
    let mutable inPos = 0
    let mutable st = NeedMoreData
    let mutable doneFlag = false
    let mutable errMsg = ""
    let mutable noProgress = 0
    let mutable iters = 0
    let maxIters = max 10000 (src.Length * 8 + 200000)
    while not doneFlag && iters < maxIters do
        iters <- iters + 1
        let rem = src.Length - inPos
        let chunk =
            if st = DestinationTooSmall then 0
            elif useRandomIn then min rem (nextRandIn ())
            else min rem inChunk
        let struct (s, consumed, written) = step paddedIn (inPad + inPos) chunk outSlice outPad outChunk
        if consumed < 0 || consumed > chunk then
            errMsg <- sprintf "invalid consumed=%d (chunk=%d)" consumed chunk
            doneFlag <- true
        elif written < 0 || written > outChunk then
            errMsg <- sprintf "invalid written=%d (outChunk=%d)" written outChunk
            doneFlag <- true
        else
            inPos <- inPos + consumed
            if written > 0 then
                outMs.Write(outSlice, outPad, written)
            st <- s
            match s with
            | Done -> doneFlag <- true
            | InvalidData ->
                errMsg <- lastErr ()
                doneFlag <- true
            | NeedMoreData ->
                if consumed = 0 && written = 0 then
                    if inPos >= src.Length then
                        errMsg <- "truncated stream (NeedMoreData at EOF)"
                        doneFlag <- true
                    else
                        noProgress <- noProgress + 1
                        if noProgress > 8 then
                            errMsg <- "stalled (NeedMoreData with no progress)"
                            doneFlag <- true
                else
                    noProgress <- 0
            | DestinationTooSmall ->
                if consumed = 0 && written = 0 && outChunk = 0 then
                    errMsg <- "DestinationTooSmall with 0-byte output"
                    doneFlag <- true
                elif consumed = 0 && written = 0 then
                    noProgress <- noProgress + 1
                    if noProgress > 8 then
                        errMsg <- "stalled (DestinationTooSmall with no progress)"
                        doneFlag <- true
                else
                    noProgress <- 0
    if iters >= maxIters then Error "exceeded max iterations"
    elif errMsg.Length > 0 then Error errMsg
    elif not (isDone ()) then Error "decoder IsDone=false after Done"
    elif totalOut () <> int outMs.Length then Error (sprintf "TotalOutput=%d <> written=%d" (totalOut ()) (int outMs.Length))
    else Ok (outMs.ToArray(), inPos)

let streamMultiGzip (maxOut: int) (src: byte[]) (inChunk: int) (outChunk: int) (useRandomIn: bool) (seed: uint32) : Result<byte[] * int, string> =
    let dec = GzipDecoder(maxOut)
    let outBuf = Array.zeroCreate<byte> outChunk
    let outMs = new MemoryStream()
    let mutable rng = seed
    let nextRandIn () =
        rng <- rng ^^^ (rng <<< 13)
        rng <- rng ^^^ (rng >>> 17)
        rng <- rng ^^^ (rng <<< 5)
        1 + int (rng % 23u)
    let mutable inPos = 0
    let mutable st = NeedMoreData
    let mutable members = 0
    let mutable errMsg = ""
    let mutable doneFlag = false
    while not doneFlag do
        let chunk =
            if st = DestinationTooSmall then 0
            elif useRandomIn then min (src.Length - inPos) (nextRandIn ())
            else min (src.Length - inPos) inChunk
        let struct (s, consumed, written) = dec.Decompress(src, inPos, chunk, outBuf, 0, outChunk)
        inPos <- inPos + consumed
        if written > 0 then outMs.Write(outBuf, 0, written)
        st <- s
        match s with
        | Done ->
            members <- members + 1
            if inPos < src.Length then
                dec.Reset()
                st <- NeedMoreData
            else
                doneFlag <- true
        | InvalidData ->
            errMsg <- dec.LastError
            doneFlag <- true
        | NeedMoreData when consumed = 0 && written = 0 && inPos >= src.Length ->
            errMsg <- "truncated multi-member gzip"
            doneFlag <- true
        | _ -> ()
    if errMsg.Length > 0 then Error errMsg
    else Ok (outMs.ToArray(), members)

let checkStreamResult (name: string) (expected: byte[]) (expectedConsumed: int) (res: Result<byte[] * int, string>) =
    match res with
    | Ok (actual, consumed) when actual = expected && consumed = expectedConsumed ->
        passed <- passed + 1
    | Ok (actual, consumed) ->
        failed <- failed + 1
        let mutable diffIdx = -1
        let lim = min expected.Length actual.Length
        let mutable i = 0
        while i < lim && diffIdx < 0 do
            if expected.[i] <> actual.[i] then diffIdx <- i
            i <- i + 1
        printfn "FAIL: %s (len %d/%d, consumed %d/%d, first diff %d)" name actual.Length expected.Length consumed expectedConsumed diffIdx
    | Error e ->
        failed <- failed + 1
        printfn "FAIL: %s (unexpected error: %s)" name e

let checkStreamInvalid (name: string) (res: Result<byte[] * int, string>) =
    match res with
    | Error _ -> passed <- passed + 1
    | Ok (actual, _) ->
        failed <- failed + 1
        printfn "FAIL: %s (expected error, got %d bytes)" name actual.Length

let inChunkModes : (string * int * bool)[] = [|
    "in1", 1, false
    "in3", 3, false
    "in7", 7, false
    "inRand", 0, true
|]
let outChunkSizes = [| 1; 5; 17; 32768 |]

let streamPayloads : (string * byte[])[] = [|
    "empty", [||]
    "1-byte", [| 0x42uy |]
    "short-ascii", Encoding.ASCII.GetBytes("Hello, streaming compression world!")
    "repetitive-50k", repeatBytes (Encoding.ASCII.GetBytes("abcde")) 10000
    "html-css", htmlCssSample
    "utf8-multibyte", utf8Sample
    "multi-block-mixed", multiBlockMixed
|]

// Streaming sweep: Deflate, Zlib, Gzip across all input/output chunk sizes
for (pname, data) in streamPayloads do
    // .NET Optimal exercises dynamic Huffman + stored blocks + >32KB wraparound
    let dNet = if data.Length = 0 then [| 0x03uy; 0x00uy |] else dotNetDeflate CompressionLevel.Optimal data
    let zNet = if data.Length = 0 then deflateZlib data else dotNetZlib CompressionLevel.Optimal data
    let gNet = if data.Length = 0 then deflateGzip data else dotNetGzip CompressionLevel.Optimal data
    // Own deflate/zlib/gzip as well
    let dOwn = deflate data
    for (icName, ic, isRand) in inChunkModes do
        for oc in outChunkSizes do
            // Skip huge 1-byte output loops on 100KB payload to keep check runtime snappy (still cover 1-byte on <=15KB and 5/17/32768 on all!)
            if oc > 1 || data.Length <= 20000 then
                let df = DeflateDecoder(data.Length + 16)
                checkStreamResult
                    (sprintf "stream Deflate(.NET) %s %s out%d" pname icName oc)
                    data dNet.Length
                    (streamDecode (fun i io il o oo ol -> df.Decompress(i, io, il, o, oo, ol)) (fun () -> df.IsDone) (fun () -> df.TotalOutput) (fun () -> df.LastError) dNet ic oc isRand (oc = 5) 0x11223344u)

                let zl = ZlibDecoder(data.Length + 16)
                checkStreamResult
                    (sprintf "stream Zlib(.NET) %s %s out%d" pname icName oc)
                    data zNet.Length
                    (streamDecode (fun i io il o oo ol -> zl.Decompress(i, io, il, o, oo, ol)) (fun () -> zl.IsDone) (fun () -> zl.TotalOutput) (fun () -> zl.LastError) zNet ic oc isRand (oc = 5) 0x22334455u)

                let gz = GzipDecoder(data.Length + 16)
                checkStreamResult
                    (sprintf "stream Gzip(.NET) %s %s out%d" pname icName oc)
                    data gNet.Length
                    (streamDecode (fun i io il o oo ol -> gz.Decompress(i, io, il, o, oo, ol)) (fun () -> gz.IsDone) (fun () -> gz.TotalOutput) (fun () -> gz.LastError) gNet ic oc isRand (oc = 5) 0x33445566u)

                if ic = 3 && oc = 17 then
                    let df2 = DeflateDecoder(data.Length + 16)
                    checkStreamResult
                        (sprintf "stream Deflate(ours) %s in3 out17" pname)
                        data dOwn.Length
                        (streamDecode (fun i io il o oo ol -> df2.Decompress(i, io, il, o, oo, ol)) (fun () -> df2.IsDone) (fun () -> df2.TotalOutput) (fun () -> df2.LastError) dOwn 3 17 false false 0u)

// Streaming sweep: Brotli (literals, backrefs, static dictionary + transforms, small window wrap, multi-block, metadata+uncomp)
let brStreamCases : (string * byte[] * byte[])[] = [|
    "empty", [||], dotNetBrotli 6 16 [||]
    "1-byte", [| 0x42uy |], dotNetBrotli 6 16 [| 0x42uy |]
    "html-css-q6-w18", htmlCssSample, dotNetBrotli 6 18 htmlCssSample
    "html-css-q11-w10", htmlCssSample, dotNetBrotli 11 10 htmlCssSample
    "utf8-q9-w18", utf8Sample, dotNetBrotli 9 18 utf8Sample
    "mixed-q5-w20", multiBlockMixed, dotNetBrotli 5 20 multiBlockMixed
    "meta+uncomp", Encoding.ASCII.GetBytes("Meta+Uncomp!"), brMetaAndUncomp
|]

for (cname, data, brSrc) in brStreamCases do
    for (icName, ic, isRand) in inChunkModes do
        for oc in outChunkSizes do
            if oc > 1 || data.Length <= 20000 then
                let brd = BrotliDecoder(data.Length + 16)
                checkStreamResult
                    (sprintf "stream Brotli %s %s out%d" cname icName oc)
                    data brSrc.Length
                    (streamDecode (fun i io il o oo ol -> brd.Decompress(i, io, il, o, oo, ol)) (fun () -> brd.IsDone) (fun () -> brd.TotalOutput) (fun () -> brd.LastError) brSrc ic oc isRand (oc = 5) 0x44556677u)

// Zero-copy ReadOnlySpan<byte>/Span<byte> overload checks on all 4 decoders
let runSpanKind (name: string) (kind: int) (expected: byte[]) (src: byte[]) (inChunk: int) (outChunk: int) =
    let df = DeflateDecoder(expected.Length + 16)
    let zl = ZlibDecoder(expected.Length + 16)
    let gz = GzipDecoder(expected.Length + 16)
    let br = BrotliDecoder(expected.Length + 16)
    let outBuf = Array.zeroCreate<byte> outChunk
    let outMs = new MemoryStream()
    let mutable inPos = 0
    let mutable st = NeedMoreData
    let mutable doneFlag = false
    let mutable errMsg = ""
    while not doneFlag do
        let chunk = if st = DestinationTooSmall then 0 else min (src.Length - inPos) inChunk
        let inSpan = ReadOnlySpan<byte>(src, inPos, chunk)
        let outSpan = Span<byte>(outBuf, 0, outChunk)
        let struct (s, consumed, written) =
            if kind = 0 then df.Decompress(inSpan, outSpan)
            elif kind = 1 then zl.Decompress(inSpan, outSpan)
            elif kind = 2 then gz.Decompress(inSpan, outSpan)
            else br.Decompress(inSpan, outSpan)
        inPos <- inPos + consumed
        if written > 0 then outMs.Write(outBuf, 0, written)
        st <- s
        match s with
        | Done -> doneFlag <- true
        | InvalidData -> errMsg <- "InvalidData"; doneFlag <- true
        | NeedMoreData when consumed = 0 && written = 0 && inPos >= src.Length ->
            errMsg <- "truncated"; doneFlag <- true
        | _ -> ()
    let res = if errMsg.Length > 0 then Error errMsg else Ok (outMs.ToArray(), inPos)
    checkStreamResult name expected src.Length res

let spanPayload = htmlCssSample
let dSpanSrc = dotNetDeflate CompressionLevel.Optimal spanPayload
let zSpanSrc = dotNetZlib CompressionLevel.Optimal spanPayload
let gSpanSrc = dotNetGzip CompressionLevel.Optimal spanPayload
let bSpanSrc = dotNetBrotli 9 18 spanPayload

runSpanKind "span DeflateDecoder" 0 spanPayload dSpanSrc 7 17
runSpanKind "span ZlibDecoder" 1 spanPayload zSpanSrc 7 17
runSpanKind "span GzipDecoder" 2 spanPayload gSpanSrc 7 17
runSpanKind "span BrotliDecoder" 3 spanPayload bSpanSrc 7 17

// Gzip with all optional header flags (FEXTRA, FNAME, FCOMMENT, FHCRC) streamed 1 byte at a time
let gzFlagsDec = GzipDecoder(1024)
checkStreamResult "stream gzip all flags + FHCRC" gzFlagPayload gzWithAll.Length
    (streamDecode (fun i io il o oo ol -> gzFlagsDec.Decompress(i, io, il, o, oo, ol)) (fun () -> gzFlagsDec.IsDone) (fun () -> gzFlagsDec.TotalOutput) (fun () -> gzFlagsDec.LastError) gzWithAll 1 1 false false 0u)

// Gzip multi-member (3 members including an empty member in the middle)
let gzM1 = deflateGzip (Encoding.ASCII.GetBytes("First gzip member. "))
let gzM2 = deflateGzip [||]
let gzM3 = dotNetGzip CompressionLevel.Optimal (Encoding.ASCII.GetBytes("Third gzip member!"))
let gzMulti3 = Array.concat [| gzM1; gzM2; gzM3 |]
let gzMulti3Expected = Encoding.ASCII.GetBytes("First gzip member. Third gzip member!")
for (icName, ic, isRand) in inChunkModes do
    for oc in outChunkSizes do
        match streamMultiGzip 1024 gzMulti3 ic oc isRand 0x55667788u with
        | Ok (actual, members) when actual = gzMulti3Expected && members = 3 ->
            passed <- passed + 1
        | Ok (actual, members) ->
            failed <- failed + 1
            printfn "FAIL: stream multi-gzip %s out%d (members=%d, len=%d)" icName oc members actual.Length
        | Error e ->
            failed <- failed + 1
            printfn "FAIL: stream multi-gzip %s out%d (%s)" icName oc e

// Trailing data after stream terminator must NOT be over-consumed
let dTrailing = Array.append dSample [| 0xDEuy; 0xADuy; 0xBEuy; 0xEFuy |]
let dfTrail = DeflateDecoder(1024)
checkStreamResult "stream deflate stops before trailing" sample dSample.Length
    (streamDecode (fun i io il o oo ol -> dfTrail.Decompress(i, io, il, o, oo, ol)) (fun () -> dfTrail.IsDone) (fun () -> dfTrail.TotalOutput) (fun () -> dfTrail.LastError) dTrailing 7 32768 false false 0u)
let zTrailing = Array.append zSample [| 0xDEuy; 0xADuy |]
let zlTrail = ZlibDecoder(1024)
checkStreamResult "stream zlib stops before trailing" sample zSample.Length
    (streamDecode (fun i io il o oo ol -> zlTrail.Decompress(i, io, il, o, oo, ol)) (fun () -> zlTrail.IsDone) (fun () -> zlTrail.TotalOutput) (fun () -> zlTrail.LastError) zTrailing 7 32768 false false 0u)
let bTrailing = Array.append bSample [| 0xDEuy; 0xADuy |]
let brTrail = BrotliDecoder(1024)
checkStreamResult "stream brotli stops before trailing" sample bSample.Length
    (streamDecode (fun i io il o oo ol -> brTrail.Decompress(i, io, il, o, oo, ol)) (fun () -> brTrail.IsDone) (fun () -> brTrail.TotalOutput) (fun () -> brTrail.LastError) bTrailing 7 32768 false false 0u)

// Calling Decompress with inLen=0 after Done returns (Done, 0, 0); calling after truncation returns (NeedMoreData, 0, 0)
let emptyOut = Array.zeroCreate<byte> 16
let struct (postDoneSt, postDoneC, postDoneW) = dfTrail.Decompress([||], 0, 0, emptyOut, 0, 16)
check "inLen=0 after Done" (postDoneSt = Done && postDoneC = 0 && postDoneW = 0)

let dTrunc = Array.sub dSample 0 (dSample.Length - 2)
let dfTrunc = DeflateDecoder(1024)
let struct (trSt1, _, _) = dfTrunc.Decompress(dTrunc, 0, dTrunc.Length, Array.zeroCreate<byte> 1024, 0, 1024)
let struct (trSt2, trC2, trW2) = dfTrunc.Decompress([||], 0, 0, emptyOut, 0, 16)
check "inLen=0 on truncated deflate" (trSt1 = NeedMoreData && trSt2 = NeedMoreData && trC2 = 0 && trW2 = 0 && not dfTrunc.IsDone)

// Calling Decompress with 0-byte output on empty streams returns Done
let dfEmpty0 = DeflateDecoder(0)
let struct (de0St, _, de0W) = dfEmpty0.Decompress([| 0x03uy; 0x00uy |], 0, 2, [||], 0, 0)
check "deflate empty with outLen=0" (de0St = Done && de0W = 0 && dfEmpty0.IsDone)
let zlEmpty0 = ZlibDecoder(0)
let zEmptySrc = deflateZlib [||]
let struct (ze0St, _, ze0W) = zlEmpty0.Decompress(zEmptySrc, 0, zEmptySrc.Length, [||], 0, 0)
check "zlib empty with outLen=0" (ze0St = Done && ze0W = 0 && zlEmpty0.IsDone)
let gzEmpty0 = GzipDecoder(0)
let gEmptySrc = deflateGzip [||]
let struct (ge0St, _, ge0W) = gzEmpty0.Decompress(gEmptySrc, 0, gEmptySrc.Length, [||], 0, 0)
check "gzip empty with outLen=0" (ge0St = Done && ge0W = 0 && gzEmpty0.IsDone)
let brEmpty0 = BrotliDecoder(0)
let bEmptySrc = dotNetBrotli 6 16 [||]
let struct (be0St, _, be0W) = brEmpty0.Decompress(bEmptySrc, 0, bEmptySrc.Length, [||], 0, 0)
check "brotli empty with outLen=0" (be0St = Done && be0W = 0 && brEmpty0.IsDone)

// Streaming strict maxOutputBytes cap & zip-bomb tests
let checkCap (name: string) (factory: int -> byte[] -> Result<byte[] * int, string>) (src: byte[]) (exact: int) =
    checkStreamInvalid (name + " cap-1") (factory (exact - 1) src)
    checkStreamInvalid (name + " cap-negative") (factory -1 src)
    match factory exact src with
    | Ok (b, _) when b.Length = exact -> passed <- passed + 1
    | _ -> failed <- failed + 1; printfn "FAIL: %s exact cap failed" name

checkCap "stream deflate" (fun cap src -> let d = DeflateDecoder(cap) in streamDecode (fun i io il o oo ol -> d.Decompress(i, io, il, o, oo, ol)) (fun () -> d.IsDone) (fun () -> d.TotalOutput) (fun () -> d.LastError) src 3 5 false false 0u) dSample sample.Length
checkCap "stream zlib" (fun cap src -> let d = ZlibDecoder(cap) in streamDecode (fun i io il o oo ol -> d.Decompress(i, io, il, o, oo, ol)) (fun () -> d.IsDone) (fun () -> d.TotalOutput) (fun () -> d.LastError) src 3 5 false false 0u) zSample sample.Length
checkCap "stream gzip" (fun cap src -> let d = GzipDecoder(cap) in streamDecode (fun i io il o oo ol -> d.Decompress(i, io, il, o, oo, ol)) (fun () -> d.IsDone) (fun () -> d.TotalOutput) (fun () -> d.LastError) src 3 5 false false 0u) gSample sample.Length
checkCap "stream brotli" (fun cap src -> let d = BrotliDecoder(cap) in streamDecode (fun i io il o oo ol -> d.Decompress(i, io, il, o, oo, ol)) (fun () -> d.IsDone) (fun () -> d.TotalOutput) (fun () -> d.LastError) src 3 5 false false 0u) bSample sample.Length

checkStreamInvalid "stream zip-bomb deflate" (let d = DeflateDecoder(1024) in streamDecode (fun i io il o oo ol -> d.Decompress(i, io, il, o, oo, ol)) (fun () -> d.IsDone) (fun () -> d.TotalOutput) (fun () -> d.LastError) (deflate zeros100k) 7 32768 false false 0u)
checkStreamInvalid "stream zip-bomb zlib" (let d = ZlibDecoder(1024) in streamDecode (fun i io il o oo ol -> d.Decompress(i, io, il, o, oo, ol)) (fun () -> d.IsDone) (fun () -> d.TotalOutput) (fun () -> d.LastError) (deflateZlib zeros100k) 7 32768 false false 0u)
checkStreamInvalid "stream zip-bomb gzip" (let d = GzipDecoder(1024) in streamDecode (fun i io il o oo ol -> d.Decompress(i, io, il, o, oo, ol)) (fun () -> d.IsDone) (fun () -> d.TotalOutput) (fun () -> d.LastError) (deflateGzip zeros100k) 7 32768 false false 0u)
checkStreamInvalid "stream zip-bomb brotli" (let d = BrotliDecoder(1024) in streamDecode (fun i io il o oo ol -> d.Decompress(i, io, il, o, oo, ol)) (fun () -> d.IsDone) (fun () -> d.TotalOutput) (fun () -> d.LastError) (dotNetBrotli 6 20 zeros100k) 7 32768 false false 0u)

// Streaming corrupt/truncated/invalid header tests
checkStreamInvalid "stream zlib bad CM" (let d = ZlibDecoder(1024) in streamDecode (fun i io il o oo ol -> d.Decompress(i, io, il, o, oo, ol)) (fun () -> d.IsDone) (fun () -> d.TotalOutput) (fun () -> d.LastError) badZlibCm 1 5 false false 0u)
checkStreamInvalid "stream zlib bad CINFO" (let d = ZlibDecoder(1024) in streamDecode (fun i io il o oo ol -> d.Decompress(i, io, il, o, oo, ol)) (fun () -> d.IsDone) (fun () -> d.TotalOutput) (fun () -> d.LastError) badZlibCinfo 1 5 false false 0u)
checkStreamInvalid "stream zlib bad FCHECK" (let d = ZlibDecoder(1024) in streamDecode (fun i io il o oo ol -> d.Decompress(i, io, il, o, oo, ol)) (fun () -> d.IsDone) (fun () -> d.TotalOutput) (fun () -> d.LastError) badZlibFcheck 1 5 false false 0u)
checkStreamInvalid "stream zlib FDICT" (let d = ZlibDecoder(1024) in streamDecode (fun i io il o oo ol -> d.Decompress(i, io, il, o, oo, ol)) (fun () -> d.IsDone) (fun () -> d.TotalOutput) (fun () -> d.LastError) badZlibFdict 1 5 false false 0u)
checkStreamInvalid "stream zlib bad Adler-32" (let d = ZlibDecoder(1024) in streamDecode (fun i io il o oo ol -> d.Decompress(i, io, il, o, oo, ol)) (fun () -> d.IsDone) (fun () -> d.TotalOutput) (fun () -> d.LastError) badZlibAdler 1 5 false false 0u)
checkStreamInvalid "stream zlib truncated" (let d = ZlibDecoder(1024) in streamDecode (fun i io il o oo ol -> d.Decompress(i, io, il, o, oo, ol)) (fun () -> d.IsDone) (fun () -> d.TotalOutput) (fun () -> d.LastError) (Array.sub zSample 0 (zSample.Length - 1)) 1 5 false false 0u)

checkStreamInvalid "stream gzip bad magic" (let d = GzipDecoder(1024) in streamDecode (fun i io il o oo ol -> d.Decompress(i, io, il, o, oo, ol)) (fun () -> d.IsDone) (fun () -> d.TotalOutput) (fun () -> d.LastError) badGzMagic 1 5 false false 0u)
checkStreamInvalid "stream gzip bad FHCRC" (let d = GzipDecoder(1024) in streamDecode (fun i io il o oo ol -> d.Decompress(i, io, il, o, oo, ol)) (fun () -> d.IsDone) (fun () -> d.TotalOutput) (fun () -> d.LastError) badGzHcrc 1 5 false false 0u)
checkStreamInvalid "stream gzip bad CRC-32" (let d = GzipDecoder(1024) in streamDecode (fun i io il o oo ol -> d.Decompress(i, io, il, o, oo, ol)) (fun () -> d.IsDone) (fun () -> d.TotalOutput) (fun () -> d.LastError) badGzCrc 1 5 false false 0u)
checkStreamInvalid "stream gzip bad ISIZE" (let d = GzipDecoder(1024) in streamDecode (fun i io il o oo ol -> d.Decompress(i, io, il, o, oo, ol)) (fun () -> d.IsDone) (fun () -> d.TotalOutput) (fun () -> d.LastError) badGzIsize 1 5 false false 0u)
checkStreamInvalid "stream gzip truncated" (let d = GzipDecoder(1024) in streamDecode (fun i io il o oo ol -> d.Decompress(i, io, il, o, oo, ol)) (fun () -> d.IsDone) (fun () -> d.TotalOutput) (fun () -> d.LastError) (Array.sub gSample 0 (gSample.Length - 1)) 1 5 false false 0u)

checkStreamInvalid "stream deflate reserved block type" (let d = DeflateDecoder(1024) in streamDecode (fun i io il o oo ol -> d.Decompress(i, io, il, o, oo, ol)) (fun () -> d.IsDone) (fun () -> d.TotalOutput) (fun () -> d.LastError) [| 0x07uy |] 1 5 false false 0u)
checkStreamInvalid "stream deflate stored NLEN mismatch" (let d = DeflateDecoder(1024) in streamDecode (fun i io il o oo ol -> d.Decompress(i, io, il, o, oo, ol)) (fun () -> d.IsDone) (fun () -> d.TotalOutput) (fun () -> d.LastError) [| 0x01uy; 0x01uy; 0x00uy; 0x00uy; 0x00uy; 0x41uy |] 1 5 false false 0u)
checkStreamInvalid "stream deflate truncated" (let d = DeflateDecoder(1024) in streamDecode (fun i io il o oo ol -> d.Decompress(i, io, il, o, oo, ol)) (fun () -> d.IsDone) (fun () -> d.TotalOutput) (fun () -> d.LastError) dTrunc 1 5 false false 0u)

checkStreamInvalid "stream brotli invalid wbits" (let d = BrotliDecoder(1024) in streamDecode (fun i io il o oo ol -> d.Decompress(i, io, il, o, oo, ol)) (fun () -> d.IsDone) (fun () -> d.TotalOutput) (fun () -> d.LastError) [| 0x11uy |] 1 5 false false 0u)
checkStreamInvalid "stream brotli truncated" (let d = BrotliDecoder(1024) in streamDecode (fun i io il o oo ol -> d.Decompress(i, io, il, o, oo, ol)) (fun () -> d.IsDone) (fun () -> d.TotalOutput) (fun () -> d.LastError) (Array.sub bSample 0 (bSample.Length - 1)) 1 5 false false 0u)

// Reset() reuse after error
let zlResetTest = ZlibDecoder(1024)
let struct (badSt, _, _) = zlResetTest.Decompress(badZlibAdler, 0, badZlibAdler.Length, Array.zeroCreate<byte> 1024, 0, 1024)
zlResetTest.Reset()
let resetOut = Array.zeroCreate<byte> 1024
let struct (goodSt, goodC, goodW) = zlResetTest.Decompress(zSample, 0, zSample.Length, resetOut, 0, 1024)
check "zlib Reset() after InvalidData" (badSt = InvalidData && goodSt = Done && goodC = zSample.Length && goodW = sample.Length && Array.sub resetOut 0 goodW = sample)

// Every single truncation prefix on small streams returns NeedMoreData (never InvalidData or false Done)
for cut = 0 to zSample.Length - 1 do
    let d = ZlibDecoder(1024)
    let struct (s, _, _) = d.Decompress(zSample, 0, cut, Array.zeroCreate<byte> 1024, 0, 1024)
    check (sprintf "zlib prefix truncation %d" cut) (s = NeedMoreData && not d.IsDone)
for cut = 0 to gSample.Length - 1 do
    let d = GzipDecoder(1024)
    let struct (s, _, _) = d.Decompress(gSample, 0, cut, Array.zeroCreate<byte> 1024, 0, 1024)
    check (sprintf "gzip prefix truncation %d" cut) (s = NeedMoreData && not d.IsDone)
for cut = 0 to bSample.Length - 1 do
    let d = BrotliDecoder(1024)
    let struct (s, _, _) = d.Decompress(bSample, 0, cut, Array.zeroCreate<byte> 1024, 0, 1024)
    check (sprintf "brotli prefix truncation %d" cut) (s = NeedMoreData && not d.IsDone)

// Bounds checking (including int overflow guard)
let oobDec = DeflateDecoder(16)
let struct (oobSt, _, _) = oobDec.Decompress([| 0x03uy; 0x00uy |], Int32.MaxValue, 1, emptyOut, 0, 1)
check "bounds check overflow guard" (oobSt = InvalidData && oobDec.LastError.Length > 0)

printfn "CompressionChecks: %d passed, %d failed" passed failed
if failed > 0 then exit 1
