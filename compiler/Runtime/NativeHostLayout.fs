/// Layout of a heap for native hosts (AOT images, freestanding kernels, test runtimes)
/// that run compiled code without the JS runtime.
///
/// A native heap is one contiguous range of memory:
///
///   [native host block]  NativeHost.Size bytes, fields at negative offsets from the context
///   [RuntimeContext]     RuntimeContextLayout.ContextSize bytes (unchanged; JitConvention.Context)
///   heapBase (R14) ->
///   [8 bytes]            offset 0 is the null reference: never an object
///   [permanent area]     objects that are never moved or freed (the image's heap literals);
///                        PermStart/PermEnd in the host block
///   [semispace A]        YoungFromBase / YoungToBase in the context
///   [semispace B]
///
/// References are 32-bit offsets from heapBase, so the whole window, both semispaces
/// included, must lie within 4 GiB of heapBase.
///
/// The host block belongs to the native runtime (the collector, the cleaner table and
/// the strong root table) and to the embedder (one raw pointer to a block of its own).
/// None of it is traced except through the tables it describes. The JS runtime never
/// creates one; it lives outside the RuntimeContext so the context layout and size are the
/// same for every host.
module Js.Runtime.NativeHostLayout

/// Fields of the native host block, as offsets from the RuntimeContext address (all
/// negative: the block sits immediately below the context). Every field is 64 bits.
module NativeHost =
    /// Bytes reserved below the context for the host block.
    [<Literal>]
    let Size = 256

    /// NativeHost.MagicValue once the block is initialised.
    [<Literal>]
    let Magic = -8
    /// Nonzero while a collection runs (re-entrancy guard; also read by fault handlers).
    [<Literal>]
    let GcActive = -16
    /// Number of completed collections.
    [<Literal>]
    let GcCount = -24
    /// Bytes copied by the last collection (the live set).
    [<Literal>]
    let LiveBytes = -32
    /// Cleaner table: CleanerCap entries of CleanerEntrySize bytes at CleanerBase
    /// (absolute address, outside the heap). Entry = (u64 reference, u64 cookie); a
    /// reference of 0 is an empty entry. Entries are weak: they do not keep the object alive.
    [<Literal>]
    let CleanerBase = -40
    [<Literal>]
    let CleanerCount = -48
    [<Literal>]
    let CleanerCap = -56
    /// Fired list: cookies of cleaner entries whose object died, FiredCount u64 words at
    /// FiredBase (absolute, outside the heap). The collector appends; the host drains at
    /// a safe point and resets FiredCount. Its capacity is CleanerCap: an entry moves from
    /// the table to the list, so CleanerCount + FiredCount never exceeds CleanerCap.
    [<Literal>]
    let FiredBase = -64
    [<Literal>]
    let FiredCount = -72
    /// Strong root table: RootCount tagged value words (u64) at RootBase (absolute,
    /// outside the heap), traced and updated by every collection. A value of 0 is empty.
    [<Literal>]
    let RootBase = -80
    [<Literal>]
    let RootCount = -88
    /// Permanent area [PermStart, PermEnd) (absolute addresses inside the heap window,
    /// below both semispaces): never moved, never freed, not scanned.
    [<Literal>]
    let PermStart = -96
    [<Literal>]
    let PermEnd = -104
    /// Raw pointer for the embedder (an OS block, for instance). Never traced.
    [<Literal>]
    let EmbedderBlock = -112
    /// Raw boot or host information pointer for the embedder. Never traced.
    [<Literal>]
    let BootInfo = -120
    /// Collector scratch: the to-space free pointer during a collection.
    [<Literal>]
    let GcFree = -128
    /// Heap-exhausted reports: the reason code and the auxiliary word of the last one.
    [<Literal>]
    let OomReason = -136
    [<Literal>]
    let OomAux = -144
    /// Graph copy scratch (rt_copy_graph): the destination context while a copy runs (0 when
    /// none), and its hash table capacity in entries.
    [<Literal>]
    let CopyDst = -152
    [<Literal>]
    let CopyCap = -160
    /// 1 when the last rt_closure_entry call ended in an uncaught exception (the exception is
    /// in Context.ExceptionValue and the call returned 0), else 0.
    [<Literal>]
    let EntryThrew = -168
    /// Graph copy scratch: the module record being copied (a reference of the current heap; 0 when
    /// none) and its slot set (absolute address, 0 = every slot), see rt_copy_graph.
    [<Literal>]
    let CopyModule = -176
    [<Literal>]
    let CopySlots = -184

    /// Bytes per cleaner table entry.
    [<Literal>]
    let CleanerEntrySize = 16

    /// "RBTNHB01"
    [<Literal>]
    let MagicValue = 0x3130424854425252L

    /// Offset of a host field from heapBase.
    let fromHeapBase (field: int) = field - Js.IR.RuntimeContextLayout.ContextSize

/// Heap offset (from heapBase) where the permanent area starts, the same in every heap. An
/// image bakes each heap literal as `PermanentAreaOffset + its offset in the literal blob`,
/// and heap creation copies the blob there.
[<Literal>]
let PermanentAreaOffset = 8L

/// Where the parts of a native heap window go, for a host that lays one out.
type NativeHeapWindow = {
    /// First byte of the window (the native host block).
    Start: int64
    /// RuntimeContext address.
    Context: int64
    /// Heap base (R14): references are offsets from here.
    HeapBase: int64
    /// Permanent area [PermStart, PermEnd).
    PermStart: int64
    PermEnd: int64
    /// The two semispaces, each SemispaceBytes long.
    SpaceA: int64
    SpaceB: int64
    SemispaceBytes: int64
    /// One past the last byte of the window.
    End: int64
}

module NativeHeapWindow =
    let private alignUp (n: int64) (a: int64) = (n + a - 1L) &&& ~~~(a - 1L)

    /// Bytes from the window start to heapBase: host block plus context, rounded so that
    /// heapBase is `baseAlign`-aligned when the window start is.
    let headerBytes (baseAlign: int64) =
        alignUp (int64 (NativeHost.Size + Js.IR.RuntimeContextLayout.ContextSize)) baseAlign

    /// Total bytes of a window with `permBytes` of permanent area and two semispaces of
    /// `semispaceBytes` (both rounded up to 8).
    let totalBytes (baseAlign: int64) (permBytes: int64) (semispaceBytes: int64) =
        headerBytes baseAlign + PermanentAreaOffset + alignUp permBytes 8L + 2L * alignUp semispaceBytes 8L

    /// Lay out a window starting at `start` (aligned to `baseAlign`).
    let layout (start: int64) (baseAlign: int64) (permBytes: int64) (semispaceBytes: int64) : NativeHeapWindow =
        let heapBase = start + headerBytes baseAlign
        let permStart = heapBase + PermanentAreaOffset
        let permEnd = permStart + alignUp permBytes 8L
        let space = alignUp semispaceBytes 8L
        if permEnd + 2L * space - heapBase > 0xFFFF_FFF8L then
            failwithf "NativeHeapWindow: %d bytes do not fit 32-bit references" (permEnd + 2L * space - heapBase)
        { Start = start
          Context = heapBase - int64 Js.IR.RuntimeContextLayout.ContextSize
          HeapBase = heapBase
          PermStart = permStart
          PermEnd = permEnd
          SpaceA = permEnd
          SpaceB = permEnd + space
          SemispaceBytes = space
          End = permEnd + 2L * space }
