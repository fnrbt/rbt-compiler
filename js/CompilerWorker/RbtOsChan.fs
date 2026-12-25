module Js.CompilerWorker.RbtOsChan

open System
open System.Runtime.InteropServices

[<Literal>]
let ShmRightRead = 1u
[<Literal>]
let ShmRightWrite = 2u
[<Literal>]
let ShmRightSeal = 4u
[<Literal>]
let ShmSendFlagMove = 1u

[<Literal>]
let ProtReadOnly = 1u
[<Literal>]
let ProtReadWrite = 2u

[<Literal>]
let ErrNoMem = -12L

#if RBT_OS_WORKER
module Native =
    [<DllImport("__Internal", EntryPoint = "rbt_worker_chan_recv_cap")>]
    extern int64 chanRecvCap(uint64 chanCap, uint32& outTag, nativeint buf, unativeint cap, int64& outShmHandle)

    [<DllImport("__Internal", EntryPoint = "rbt_worker_chan_send_cap")>]
    extern int64 chanSendCap(uint64 chanCap, uint32 tag, nativeint buf, unativeint len, int64 shmHandle, uint32 flags)

    [<DllImport("__Internal", EntryPoint = "rbt_worker_shm_create")>]
    extern int64 shmCreate(unativeint pageCount, uint32 rightsMask)

    [<DllImport("__Internal", EntryPoint = "rbt_worker_shm_map")>]
    extern int shmMap(int64 shmHandle, unativeint offsetPages, unativeint pageCount, uint32 prot, uint64& outVa)

    [<DllImport("__Internal", EntryPoint = "rbt_worker_shm_unmap")>]
    extern int shmUnmap(uint64 va)

    [<DllImport("__Internal", EntryPoint = "rbt_worker_shm_close")>]
    extern int shmClose(int64 shmHandle)

let writeCodeToShm (code: byte[]) (len: int) : Result<int64, string> =
    if len <= 0 || len > code.Length then
        Error "empty or invalid code slice"
    else
        let pages = unativeint ((len + 4095) / 4096)
        let h = Native.shmCreate(pages, ShmRightRead ||| ShmRightWrite ||| ShmRightSeal)
        if h <= 0L then
            Error ("shm_create failed: " + string h)
        else
            let mutable va = 0UL
            let mrc = Native.shmMap(h, 0un, pages, ProtReadWrite, &va)
            if mrc <> 0 || va = 0UL then
                Native.shmClose(h) |> ignore
                Error ("shm_map RW failed: " + string mrc)
            else
                try
                    let src = ReadOnlySpan<byte>(code, 0, len)
                    let dst = Span<byte>(nativeint(int64 va).ToPointer(), len)
                    src.CopyTo(dst)
                finally
                    // Drop RW mapping before handing ShmCap back to ring-0 so Shm.seal passes strict W^X.
                    Native.shmUnmap(va) |> ignore
                Ok h

let writeCodeAndMetaToShm (code: byte[]) (codeLen: int) (meta: byte[]) : Result<int64 * int, string> =
    if codeLen < 0 || codeLen > code.Length || meta.Length <= 0 then
        Error "invalid code or metadata slice"
    else
        let codePages = if codeLen > 0 then (codeLen + 4095) / 4096 else 0
        let metaOff = codePages * 4096
        let metaPages = (meta.Length + 4095) / 4096
        let totalPages = codePages + metaPages
        let h = Native.shmCreate(unativeint totalPages, ShmRightRead ||| ShmRightWrite ||| ShmRightSeal)
        if h <= 0L then
            Error ("shm_create failed: " + string h)
        else
            let mutable va = 0UL
            let mrc = Native.shmMap(h, 0un, unativeint totalPages, ProtReadWrite, &va)
            if mrc <> 0 || va = 0UL then
                Native.shmClose(h) |> ignore
                Error ("shm_map RW failed: " + string mrc)
            else
                try
                    if codeLen > 0 then
                        let codeSrc = ReadOnlySpan<byte>(code, 0, codeLen)
                        let codeDst = Span<byte>(nativeint(int64 va).ToPointer(), codeLen)
                        codeSrc.CopyTo(codeDst)
                    let metaSrc = ReadOnlySpan<byte>(meta, 0, meta.Length)
                    let metaDst = Span<byte>(nativeint(int64 va + int64 metaOff).ToPointer(), meta.Length)
                    metaSrc.CopyTo(metaDst)
                finally
                    // Drop RW mapping before handing ShmCap back to ring-0 so Shm.seal passes strict W^X.
                    Native.shmUnmap(va) |> ignore
                Ok (h, metaOff)
#endif
