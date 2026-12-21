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

printfn "CompressionChecks: %d passed, %d failed" passed failed
if failed > 0 then exit 1
