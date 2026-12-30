/// Global function table: maps integer indices to code addresses.
/// Closures store an SMI index into this table instead of raw code pointers.
/// This keeps code addresses off the heap so GC never sees stale pointers.
///
/// Uses mmap with a large virtual reservation (4GB) to make out-of-bounds reads safe.
/// When a non-function value is called as a function, the garbage "funcIdx" can produce
/// an arbitrary 32-bit offset into this table. With a 4GB reservation, any such read
/// returns 0 (demand-zero pages), and the null-check in JsCallIndirect handles it.
/// Only actual entries consume physical memory.
module Js.Runtime.FuncTable

open System.Runtime.InteropServices

// Reserve 4GB of virtual address space — only touched pages use physical memory.
// This covers the full 32-bit offset range from garbage funcIdx values.
let private reservationSize = 4L * 1024L * 1024L * 1024L  // 4GB

[<DllImport("libc", EntryPoint = "mmap", SetLastError = true)>]
extern nativeint private mmap(nativeint addr, unativeint length, int prot, int flags, int fd, int64 offset)

[<DllImport("libc", EntryPoint = "munmap", SetLastError = true)>]
extern int private munmap(nativeint addr, unativeint length)

let private PROT_READ = 1
let private PROT_WRITE = 2
let private MAP_PRIVATE = 0x02
let private MAP_ANONYMOUS = Js.Asm.Memory.Unix.MAP_ANON_FLAG

// Snapshot-stable preferred base: many compiled-builtin closures bake the
// FuncTable base address as an int64 immediate.
[<Literal>]
let private preferredBase = 0x520000000000L

let mutable private tablePtr: nativeint =
    // Fixed placement (MAP_FIXED_NOREPLACE / honoured hint) so addresses survive snapshot reload.
    let p = Js.Asm.Memory.Unix.mmapAtNoReplace (nativeint preferredBase) (unativeint reservationSize) (PROT_READ ||| PROT_WRITE) (MAP_PRIVATE ||| MAP_ANONYMOUS) -1 0L
    let ptr =
        if p <> nativeint -1 && p = nativeint preferredBase then p
        else
            // Compiled code (snapshot code too) embeds the table's address: a table
            // anywhere else would be read through stale addresses. Fail instead.
            failwithf "FATAL: FuncTable cannot be mapped at its fixed address 0x%X (errno %d)" preferredBase (Marshal.GetLastWin32Error())
    if ptr = nativeint -1 then
        failwithf "FuncTable mmap failed: %d" (Marshal.GetLastWin32Error())
    ptr

// Capacity is effectively unlimited (limited by virtual address space)
let mutable private capacity = int (reservationSize / 8L)
let mutable private count = 0
let private tableLock = obj()
let private activationCountPtr = Js.Asm.Memory.StableAlloc.allocFixed Js.Asm.Memory.StableAlloc.FuncTableActivationCountAddress 8

type Snapshot =
    { Count: int
      Bytes: byte[] }

/// Get the base address of the function table (stable — never reallocated)
let baseAddress () : nativeint = tablePtr

let slotCount () = lock tableLock (fun () -> count)

/// Allocate a slot (placeholder), return its index. Address set later via patch.
let allocSlot () : int =
    lock tableLock (fun () ->
        if count >= capacity then
            failwithf "FuncTable exhausted: %d entries (4GB limit)" count
        let idx = count
        // Slot is already 0 (demand-zero from mmap)
        count <- count + 1
        idx)

/// Register a code address, return its index
let register (codeAddr: int64) : int =
    lock tableLock (fun () ->
        if count >= capacity then
            failwithf "FuncTable exhausted: %d entries (4GB limit)" count
        let idx = count
        Marshal.WriteInt64(tablePtr + nativeint (idx * 8), codeAddr)
        System.Threading.Thread.MemoryBarrier()
        count <- count + 1
        idx)

/// Patch slot at index with a real address
let patch (idx: int) (codeAddr: int64) =
    System.Threading.Thread.MemoryBarrier()
    Marshal.WriteInt64(tablePtr + nativeint (idx * 8), codeAddr)

/// Look up a code address by index
let lookup (idx: int) : int64 =
    let v = Marshal.ReadInt64(tablePtr + nativeint (idx * 8))
    System.Threading.Thread.MemoryBarrier()
    v

// ---------------------------------------------------------------------------
// Per-function metadata of page (baseline) functions, indexed by FuncIdx like the
// table above: 16 bytes per slot, [formalLength:int32][sourceLength:int32]
// [sourceAddress:int64]. `formalLength` is the spec `length` (parameters before the
// first default / rest) in its low 16 bits; above them metaNoPrototype /
// metaSloppyOrdinary say which own properties the function has; the source fields are the function's text (UTF-16 code
// units) for Function.prototype.toString (0 / 0 when there is none). Written once when the
// function's slot is allocated (BaselineV4.compileFunctionBody); read by the
// `fn_meta` builtin. Nothing is paid per call or per closure creation.
// ---------------------------------------------------------------------------

[<Literal>]
let private metaPreferredBase = 0x528000000000L
let private metaReservationSize = 8L * 1024L * 1024L * 1024L
let private MAP_NORESERVE = Js.Asm.Memory.Unix.MAP_NORESERVE_FLAG

let private metaPtr: nativeint =
    let p = Js.Asm.Memory.Unix.mmapAtNoReplace (nativeint metaPreferredBase) (unativeint metaReservationSize) (PROT_READ ||| PROT_WRITE) (MAP_PRIVATE ||| MAP_ANONYMOUS ||| MAP_NORESERVE) -1 0L
    if p = nativeint metaPreferredBase then p
    else
        failwithf "FuncTable metadata mmap at 0x%X failed: %d" metaPreferredBase (Marshal.GetLastWin32Error())

/// Fixed address of the metadata table (baked into the `fn_meta` builtin).
let metaBaseAddress : int64 = metaPreferredBase
let private metaCapacity = int (metaReservationSize / 16L)

/// A private, non-callable metadata slot for a tier probe. Its FuncTable entry
/// stays null; no JS function object is ever given this index. Like `fn_meta`
/// these cells have stable addresses, are cleared on reset, and start zero
/// (disabled) in another process. No JS heap address is stored here.
let tierSiteAddress (site: int) = metaBaseAddress + int64 site * 16L

let allocTierSite (remaining: int64) =
    let site = allocSlot ()
    let cell = nativeint (tierSiteAddress site)
    Marshal.WriteInt64(cell, remaining)
    Marshal.WriteInt64(cell + 8n, 0L)
    site

let private clearMeta (idx: int) =
    if idx >= 0 && idx < metaCapacity then
        let p = metaPtr + nativeint (int64 idx * 16L)
        if Marshal.ReadInt64(p) <> 0L then Marshal.WriteInt64(p, 0L)
        if Marshal.ReadInt64(p + 8n) <> 0L then Marshal.WriteInt64(p + 8n, 0L)

/// Script sources retained for Function.prototype.toString. A source is registered
/// by the parser when it meets the first function of a script; its native copy
/// (UTF-16 code units, the engine's string representation, so the builtin copies a
/// span straight into a new string) is made when the first function of that script
/// gets a FuncTable slot. Retained until the engine is reset.
type private SourceEntry =
    { mutable Text: string
      mutable Native: nativeint
      mutable Length: int }

let private sources = System.Collections.Generic.List<SourceEntry>()
let private sourcesLock = obj()

let registerSource (text: string) : int =
    lock sourcesLock (fun () ->
        sources.Add({ Text = text; Native = 0n; Length = text.Length })
        sources.Count - 1)

/// Worker function metadata points into the installed read-only data. Only
/// reserve the source ids here so concurrent parser jobs cannot reuse them.
let reserveSourceIds (length: int) =
    lock sourcesLock (fun () ->
        let first = sources.Count
        for _ = 1 to length do
            sources.Add({ Text = ""; Native = 0n; Length = 0 })
        first)

let private materializeSource (entry: SourceEntry) =
    if entry.Native = 0n then
        let chars = entry.Text.ToCharArray()
        // 4 bytes of padding: the builtin reads code units with 32-bit loads.
        let native = Marshal.AllocHGlobal(chars.Length * 2 + 4)
        Marshal.Copy(chars, 0, native, chars.Length)
        Marshal.WriteInt32(native + nativeint (chars.Length * 2), 0)
        entry.Native <- native
        entry.Text <- null

/// Record the metadata of the function in slot `idx`. `sourceId` < 0: no source text.
/// Bit of the formalLength word: the function has no own `prototype` (an arrow, a
/// method that is not a generator, an async function). Clear in a word no one set.
let metaNoPrototype = 0x10000
/// Bit of the formalLength word: a sloppy ordinary function, with own `arguments`
/// and `caller` (null, non-writable, non-enumerable, non-configurable).
let metaSloppyOrdinary = 0x20000
/// Bit of the formalLength word: the slot holds a page function's metadata. A baseline
/// function object (magic 0x42) always has it; an HL-tier closure (magic 0x43, the
/// runtime's closure layout) is a page function exactly when its slot has this bit
/// (runtime functions' slots stay zero).
let metaPresent = 0x40000
/// [[Construct]] is independent of an own prototype: generators have one too.
let metaConstructor = 0x100000

/// Runtime functions have no page metadata. Reserve the high payload bit of their
/// negative call-metadata Smi (offset 16) for [[Construct]]. It survives snapshots
/// with the closure, independently of both the environment bit and the length.
let runtimeConstructorBit = 0x8000000L

let setMeta (idx: int) (formalLength: int) (sourceId: int) (startChar: int) (endChar: int) =
    if idx >= 0 && idx < metaCapacity then
        let p = metaPtr + nativeint (int64 idx * 16L)
        Marshal.WriteInt32(p, formalLength)
        let mutable written = false
        if sourceId >= 0 then
            lock sourcesLock (fun () ->
                if sourceId < sources.Count then
                    let entry = sources.[sourceId]
                    if startChar >= 0 && endChar > startChar && endChar <= entry.Length then
                        materializeSource entry
                        Marshal.WriteInt32(p + 4n, endChar - startChar)
                        Marshal.WriteInt64(p + 8n, int64 entry.Native + int64 startChar * 2L)
                        written <- true)
        if not written then
            Marshal.WriteInt32(p + 4n, 0)
            Marshal.WriteInt64(p + 8n, 0L)

// ---------------------------------------------------------------------------
// Source positions of compiled code (Error stacks)
// ---------------------------------------------------------------------------
//
// A tier that compiles a function records, per position in its code where a statement
// starts, the statement's source line and column. Nothing of it runs: the table is read
// only when an Error is created (`describeStack`), by scanning the native stack for
// return addresses into recorded code.

/// The URL errors of the script being parsed are reported with ("" none). The host sets
/// it around a script's execution; registerSource records it with the source.
let mutable currentSourceUrl = ""

let private sourceUrls = System.Collections.Generic.Dictionary<int, string>()
let mutable currentSourceImportBase = ""
let private sourceImportBases = System.Collections.Generic.Dictionary<int, string>()

let setSourceImportBase sourceId baseUrl =
    lock sourcesLock (fun () -> sourceImportBases.[sourceId] <- baseUrl)

let sourceImportBase sourceId =
    lock sourcesLock (fun () ->
        match sourceImportBases.TryGetValue sourceId with
        | true, url -> url
        | false, _ -> "")

/// Errors of source `sourceId` name `url`.
let setSourceUrl (sourceId: int) (url: string) =
    lock sourcesLock (fun () -> sourceUrls.[sourceId] <- url)

/// The URL of source `sourceId` ("" none).
let sourceUrl (sourceId: int) =
    lock sourcesLock (fun () ->
        match sourceUrls.TryGetValue sourceId with
        | true, url -> url
        | false, _ -> "")

/// One block of compiled code and its position table: entry i says that from code offset
/// Offsets.[i] on, the code is that of the statement at Lines.[i] / Columns.[i] of source
/// Sources.[i].
type private CodePositions =
    { Start: int64
      Length: int
      Name: string
      Offsets: int[]
      Sources: int[]
      Lines: int[]
      Columns: int[] }

let private codeBlocks = System.Collections.Generic.List<CodePositions>()
let mutable private codeMin = System.Int64.MaxValue
let mutable private codeMax = 0L

/// Record the positions of the code at [start, start + length): `name` is the function's
/// JS-visible name ("" for a script or an anonymous function); `entries` are
/// (code offset, source id, line, column), in increasing code offset.
let registerCodePositions (start: int64) (length: int) (name: string) (entries: struct(int * int * int * int) seq) =
    let entries = Seq.toArray entries
    let block =
        { Start = start; Length = length; Name = name
          Offsets = entries |> Array.map (fun struct(o, _, _, _) -> o)
          Sources = entries |> Array.map (fun struct(_, s, _, _) -> s)
          Lines = entries |> Array.map (fun struct(_, _, l, _) -> l)
          Columns = entries |> Array.map (fun struct(_, _, _, c) -> c) }
    lock codeBlocks (fun () ->
        let mutable lo = 0
        let mutable hi = codeBlocks.Count
        while lo < hi do
            let mid = (lo + hi) / 2
            if codeBlocks.[mid].Start < start then lo <- mid + 1 else hi <- mid
        codeBlocks.Insert(lo, block)
        if start < codeMin then codeMin <- start
        if start + int64 length > codeMax then codeMax <- start + int64 length)

let private clearCodePositions () =
    lock codeBlocks (fun () ->
        codeBlocks.Clear()
        codeMin <- System.Int64.MaxValue
        codeMax <- 0L)

let private blockAt (pc: int64) =
    let mutable lo = 0
    let mutable hi = codeBlocks.Count
    while lo < hi do
        let mid = (lo + hi) / 2
        if codeBlocks.[mid].Start <= pc then lo <- mid + 1 else hi <- mid
    if lo = 0 then ValueNone
    else
        let block = codeBlocks.[lo - 1]
        if pc < block.Start + int64 block.Length then ValueSome block else ValueNone

/// Whether `pc` is a return address into `block`: the bytes before it end in a call
/// instruction (call rel32, call reg, call r8-r15, call [rip+disp32]), or - the baseline
/// tier's words take their operands from the instruction stream and return past them -
/// a `call r11` ends 4 to 16 bytes before it.
let private followsCall (block: CodePositions) (pc: int64) =
    let off = pc - block.Start
    if Js.Asm.Target.isArm64 () then
        if (pc &&& 3L) <> 0L || off < 4L then false
        else
            let w = uint32 (Marshal.ReadInt32(nativeint (pc - 4L)))
            // BL imm26 (0x94000000..0x97FFFFFF) or BLR Xn (0xD63F0000 | Rn<<5)
            (w &&& 0xFC000000u) = 0x94000000u
            || (w &&& 0xFFFFFC1Fu) = 0xD63F0000u
    else
        let b (k: int64) = Marshal.ReadByte(nativeint (pc - k))
        let callR11At (k: int64) = off >= k + 3L && b (k + 3L) = 0x41uy && b (k + 2L) = 0xFFuy && b (k + 1L) = 0xD3uy
        (off >= 5L && b 5L = 0xE8uy)
        || (off >= 2L && b 2L = 0xFFuy && (b 1L &&& 0xF8uy) = 0xD0uy)
        || (off >= 3L && b 3L = 0x41uy && b 2L = 0xFFuy && (b 1L &&& 0xF8uy) = 0xD0uy)
        || (off >= 6L && b 6L = 0xFFuy && b 5L = 0x15uy)
        || callR11At 4L || callR11At 8L || callR11At 12L || callR11At 16L

/// The frames of the JS code that is running, innermost first, at most `limit`, as the
/// lines of an Error's `stack` ("\n    at name (url:line:col)"): every return address into
/// recorded code between `low` and `high` (8-byte aligned stack words, `low` the current
/// stack pointer) is a frame. Code without a table entry (the runtime, the other tier)
/// is left out.
///
/// A word that once held a return address keeps it after the call returned, so beyond
/// the innermost frame a return address counts only while its call is running: a
/// baseline call word (compileCallFromStackWord and its kin) publishes the caller's
/// value-stack root frame right below the return address it keeps (the chain at the
/// context's GcRootSpillBase, [prev, kind BaselineFrame.Kind, frame pointer, value-stack
/// end], then up to 8 bytes of alignment padding, then the return address).
let describeStack (low: int64) (high: int64) (limit: int) : string =
    let text = System.Text.StringBuilder()
    lock codeBlocks (fun () ->
        if codeBlocks.Count > 0 && high > low then
            // Return addresses into recorded code, innermost first: (slot, block, pc).
            let candidates = System.Collections.Generic.List<struct(int64 * CodePositions * int64)>()
            let mutable p = (low + 7L) &&& ~~~7L
            while p + 8L <= high do
                let pc = Marshal.ReadInt64(nativeint p)
                if pc > codeMin && pc < codeMax then
                    match blockAt pc with
                    | ValueSome block when followsCall block pc -> candidates.Add(struct(p, block, pc))
                    | _ -> ()
                p <- p + 8L
            let accepted = System.Collections.Generic.HashSet<int64>()
            if candidates.Count > 0 then
                let struct(first, _, _) = candidates.[0]
                accepted.Add first |> ignore
            let mutable d = Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.GcRootSpillBase)
            let mutable steps = 0
            while d >= low && d + 32L <= high && steps < 100000 do
                if Marshal.ReadInt64(nativeint (d + 8L)) = Js.Runtime.Context.BaselineFrame.Kind then
                    // The return address is the first one above the 32-byte descriptor:
                    // framed call/construct/builtin words may save up to 16 bytes
                    // (e.g. saved R15/evalSp) and FP/LR between the descriptor and the
                    // return address, placing it up to d + 56.
                    let mutable k = 0
                    let mutable hit = false
                    while not hit && k < candidates.Count do
                        let struct(slot, _, _) = candidates.[k]
                        if slot >= d + 32L && slot < d + 64L then
                            accepted.Add slot |> ignore
                            hit <- true
                        k <- k + 1
                let prev = Marshal.ReadInt64(nativeint d)
                d <- if prev > d then prev else 0L
                steps <- steps + 1
            let mutable found = 0
            for struct(slot, block, pc) in candidates do
                if found < limit && accepted.Contains slot then
                        let off = int (pc - block.Start) - 1
                        let mutable i = block.Offsets.Length - 1
                        while i >= 0 && block.Offsets.[i] > off do i <- i - 1
                        if i >= 0 then
                            let url =
                                match sourceUrl block.Sources.[i] with
                                | "" -> "<anonymous>"
                                | url -> url
                            let place = sprintf "%s:%d:%d" url block.Lines.[i] block.Columns.[i]
                            if block.Name = "" then text.Append("\n    at ").Append(place) |> ignore
                            else text.Append("\n    at ").Append(block.Name).Append(" (").Append(place).Append(")") |> ignore
                            found <- found + 1)
    text.ToString()

/// The highest address of the calling thread's stack (0 unknown).
[<AbstractClass; Sealed>]
type private StackTopThread =
    [<System.ThreadStatic; DefaultValue>]
    static val mutable private top: int64
    static member Top
        with get () =
            if StackTopThread.top = 0L then
                StackTopThread.top <- snd (Js.Asm.Memory.ThreadStack.bounds ())
            StackTopThread.top

/// The frames of the running JS code above stack address `low` (the caller's stack
/// pointer), as describeStack gives them: up to the outermost entry into JIT code
/// (`entryFramePointer`, the context's EntryRBP), within the thread's stack.
let describeStackFrom (low: int64) (entryFramePointer: int64) =
    let top = StackTopThread.Top
    let high =
        if entryFramePointer > low && (top = 0L || entryFramePointer < top) then entryFramePointer + 16L
        else top
    if high <= low || high - low > 512L * 1024L * 1024L then ""
    else describeStack low high 10

/// The frames described when the engine last threw one of its pre-built errors (a
/// property read of null / undefined, a missing global): their `stack` getters read them.
let mutable lastEngineErrorFrames = ""

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type EngineErrorFramesCallback = delegate of int64 -> int64

/// Called by the throwers of the pre-built errors with their stack pointer, through
/// the import slot `engineErrorFramesImportKey`.
let private engineErrorFramesCallback =
    EngineErrorFramesCallback(fun low ->
        lastEngineErrorFrames <- describeStackFrom low (Js.Runtime.Context.readCtx64 (int Js.Runtime.Context.ContextOffsets.EntryRBP))
        0L)
let engineErrorFramesImportKey = "error:engine_error_frames"
let engineTypeErrorImportKey = "error:engine_type_error"
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type EngineTypeErrorCallback = delegate of int64 * int64 -> int64
let engineErrorFramesCallbackPtr () =
    int64 (Marshal.GetFunctionPointerForDelegate engineErrorFramesCallback)

let private releaseSources () =
    lock sourcesLock (fun () ->
        for entry in sources do
            if entry.Native <> 0n then Marshal.FreeHGlobal entry.Native
        sources.Clear()
        sourceUrls.Clear()
        sourceImportBases.Clear())
    clearCodePositions ()

let snapshot () =
    lock tableLock (fun () ->
        let bytes = Array.zeroCreate<byte> (count * 8)
        if bytes.Length > 0 then
            Marshal.Copy(tablePtr, bytes, 0, bytes.Length)
        { Count = count; Bytes = bytes })

let restore (image: Snapshot) =
    lock tableLock (fun () ->
        let newCount = max 0 image.Count
        let byteCount = newCount * 8
        if newCount > capacity then
            failwithf "FuncTable snapshot too large: %d entries (capacity %d)" newCount capacity
        if byteCount > 0 then
            Marshal.Copy(image.Bytes, 0, tablePtr, min image.Bytes.Length byteCount)
        if count > newCount then
            for idx = newCount to count - 1 do
                Marshal.WriteInt64(tablePtr + nativeint (idx * 8), 0L)
                clearMeta idx
        count <- newCount
        Marshal.WriteInt64(activationCountPtr, 0L))

/// Stream a zero-relocation FuncTable snapshot directly into tablePtr (shared-image load path).
let restoreFromStream (newCount: int) (byteCount: int) (fs: System.IO.FileStream) =
    lock tableLock (fun () ->
        let newCount = max 0 newCount
        if newCount > capacity then
            failwithf "FuncTable snapshot too large: %d entries (capacity %d)" newCount capacity
        if byteCount < 0 || int64 byteCount > fs.Length - fs.Position then
            failwithf "FuncTable snapshot truncated (len=%d)" byteCount
        let copyBytes = min byteCount (newCount * 8)
        if copyBytes > 0 then
            let span =
                System.Span<byte>(
                    NativeInterop.NativePtr.toVoidPtr (NativeInterop.NativePtr.ofNativeInt<byte> tablePtr),
                    copyBytes)
            fs.ReadExactly(span)
        if byteCount > copyBytes then
            fs.Seek(int64 (byteCount - copyBytes), System.IO.SeekOrigin.Current) |> ignore
        if count > newCount then
            for idx = newCount to count - 1 do
                Marshal.WriteInt64(tablePtr + nativeint (idx * 8), 0L)
                clearMeta idx
        count <- newCount
        Marshal.WriteInt64(activationCountPtr, 0L))

/// Counter used by activation stubs that patch a function-table slot on first call.
let activationCountAddress () : nativeint =
    activationCountPtr

/// Reset (for testing)
let reset () =
    // Keep the virtual reservation stable for the lifetime of the process.
    // Generated code still embeds the FuncTable base in several paths; unmapping
    // and remapping here can make old in-process stubs or snapshot-restored code
    // observe a stale table base during repeated test resets.
    lock tableLock (fun () ->
        if count > 0 then
            for idx = 0 to count - 1 do
                Marshal.WriteInt64(tablePtr + nativeint (idx * 8), 0L)
                clearMeta idx
        releaseSources ()
        count <- 0
        Marshal.WriteInt64(activationCountPtr, 0L))
