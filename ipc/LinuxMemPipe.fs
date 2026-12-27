#nowarn "9"
#nowarn "51"
module Rbt.Ipc.LinuxMemPipe

// ============================================================================
// POSIX / Linux / musl binding for Rbt.Ipc.MemPipe (RMP1).
//
// Zero-copy shared mmap + non-private SYS_futex wait/wake.
// Works unchanged on Linux (memfd_create + fork/exec) AND inside rbt-os ring-3
// musl guests (where rbt_musl_bridge.c intercepts fstat/mmap/SYS_futex on the
// capability MemPipe fd).
// ============================================================================

open System
open System.Runtime.CompilerServices
open System.Runtime.InteropServices
open System.Threading
open Microsoft.FSharp.NativeInterop
open Rbt.Ipc.MemPipe

module private Native =
    [<Literal>]
    let SYS_futex = 202L

    [<Literal>]
    let SYS_memfd_create = 319L

    [<Literal>]
    let FUTEX_WAIT = 0

    [<Literal>]
    let FUTEX_WAKE = 1

    [<Literal>]
    let PROT_READ = 1

    [<Literal>]
    let PROT_WRITE = 2

    [<Literal>]
    let MAP_SHARED = 1

    [<Literal>]
    let F_SETFD = 2

    [<Literal>]
    let EINTR = 4

    [<Literal>]
    let EAGAIN = 11

    [<Literal>]
    let ETIMEDOUT = 110

    [<Struct; StructLayout(LayoutKind.Sequential)>]
    type Timespec =
        val mutable TvSec: int64
        val mutable TvNsec: int64

    [<DllImport("libc", EntryPoint = "syscall", SetLastError = true)>]
    extern int64 syscall_memfd(int64 nr, [<MarshalAs(UnmanagedType.LPUTF8Str)>] string name, uint32 flags)

    [<DllImport("libc", EntryPoint = "syscall", SetLastError = true)>]
    extern int64 syscall_futex(int64 nr, nativeint uaddr, int futexOp, int expectedVal, nativeint timeoutPtr, nativeint uaddr2, int val3)

    [<DllImport("libc", EntryPoint = "ftruncate", SetLastError = true)>]
    extern int ftruncate(int fd, int64 length)

    [<DllImport("libc", EntryPoint = "lseek", SetLastError = true)>]
    extern int64 lseek(int fd, int64 offset, int whence)

    [<DllImport("libc", EntryPoint = "mmap", SetLastError = true)>]
    extern nativeint mmap(nativeint addr, unativeint length, int prot, int flags, int fd, int64 offset)

    [<DllImport("libc", EntryPoint = "munmap", SetLastError = true)>]
    extern int munmap(nativeint addr, unativeint length)

    [<DllImport("libc", EntryPoint = "close", SetLastError = true)>]
    extern int closeFd(int fd)

    [<DllImport("libc", EntryPoint = "dup", SetLastError = true)>]
    extern int dupFd(int fd)

    [<DllImport("libc", EntryPoint = "fcntl", SetLastError = true)>]
    extern int fcntl(int fd, int cmd, int arg)

    let MAP_FAILED = nativeint -1
    let SEEK_END = 2

let private makeBacking (basePtr: nativeint) (totalBytes: int) : MemPipeBacking =
    let inline ptrAt (off: int) : nativeint = basePtr + nativeint off
    {
        TotalBytes = totalBytes
        ReadU32 = fun off -> uint32 (Volatile.Read(&Unsafe.AsRef<int32>((ptrAt off).ToPointer())))
        WriteU32 = fun off v -> Volatile.Write(&Unsafe.AsRef<int32>((ptrAt off).ToPointer()), int32 v)
        ReadI32 = fun off -> Volatile.Read(&Unsafe.AsRef<int32>((ptrAt off).ToPointer()))
        WriteI32 = fun off v -> Volatile.Write(&Unsafe.AsRef<int32>((ptrAt off).ToPointer()), v)
        AddI32 = fun off delta -> Interlocked.Add(&Unsafe.AsRef<int32>((ptrAt off).ToPointer()), delta)
        ReadBytes = fun off dst dstOff count ->
            if count > 0 then
                let src = ReadOnlySpan<byte>((ptrAt off).ToPointer(), count)
                src.CopyTo(Span<byte>(dst, dstOff, count))
        WriteBytes = fun off src srcOff count ->
            if count > 0 then
                let dst = Span<byte>((ptrAt off).ToPointer(), count)
                ReadOnlySpan<byte>(src, srcOff, count).CopyTo(dst)
        MemoryBarrier = fun () -> Thread.MemoryBarrier()
        FutexWait = fun off expected timeoutMs ->
            let uaddr = ptrAt off
            let mutable ts = Native.Timespec()
            let tmoPtr =
                if timeoutMs < 0 then 0n
                else
                    ts.TvSec <- int64 (timeoutMs / 1000)
                    ts.TvNsec <- int64 (timeoutMs % 1000) * 1_000_000L
                    NativePtr.toNativeInt &&ts
            let rc = Native.syscall_futex(Native.SYS_futex, uaddr, Native.FUTEX_WAIT, expected, tmoPtr, 0n, 0)
            if rc = 0L then 0
            else
                let err = Marshal.GetLastPInvokeError()
                if err = Native.EAGAIN || err = Native.EINTR then 1
                elif err = Native.ETIMEDOUT then 2
                else 2
        FutexWake = fun off maxWake ->
            let rc = Native.syscall_futex(Native.SYS_futex, ptrAt off, Native.FUTEX_WAKE, maxWake, 0n, 0n, 0)
            if rc < 0L then 0 else int rc
    }

[<Sealed>]
type LinuxMemPipeHandle(fd: int, basePtr: nativeint, totalBytes: int, endpoint: MemPipeEndpoint, ownsFd: bool) =
    let mutable disposed = false
    member _.Fd = fd
    member _.Endpoint = endpoint
    member _.TotalBytes = totalBytes
    member _.Dispose() =
        if not disposed then
            disposed <- true
            close endpoint
            Native.munmap(basePtr, unativeint totalBytes) |> ignore
            if ownsFd && fd >= 0 then
                Native.closeFd(fd) |> ignore
    interface IDisposable with
        member this.Dispose() = this.Dispose()

/// Create a shared memfd-backed MemPipe pair.
/// Returns (peerAHandle, inheritableChildFd). Caller must close childFd after spawning child.
let createPair (name: string) (chunkSize: int) (chunkCount: int) : Result<LinuxMemPipeHandle * int, string> =
    let totalBytes = computeRegionBytes chunkSize chunkCount
    if totalBytes <= 0 then
        Error "invalid MemPipe geometry"
    else
        // Flags = 0 so the created memfd is inheritable across fork/exec.
        let fd = int (Native.syscall_memfd(Native.SYS_memfd_create, name, 0u))
        if fd < 0 then
            Error ("memfd_create failed errno=" + string (Marshal.GetLastPInvokeError()))
        elif Native.ftruncate(fd, int64 totalBytes) <> 0 then
            let err = Marshal.GetLastPInvokeError()
            Native.closeFd fd |> ignore
            Error ("ftruncate failed errno=" + string err)
        else
            let childFd = Native.dupFd fd
            if childFd < 0 then
                let err = Marshal.GetLastPInvokeError()
                Native.closeFd fd |> ignore
                Error ("dup failed errno=" + string err)
            else
                // Clear FD_CLOEXEC so Process.Start inherits childFd.
                Native.fcntl(childFd, Native.F_SETFD, 0) |> ignore
                let ptr = Native.mmap(0n, unativeint totalBytes, Native.PROT_READ ||| Native.PROT_WRITE, Native.MAP_SHARED, fd, 0L)
                if ptr = Native.MAP_FAILED || ptr = 0n then
                    let err = Marshal.GetLastPInvokeError()
                    Native.closeFd childFd |> ignore
                    Native.closeFd fd |> ignore
                    Error ("mmap failed errno=" + string err)
                else
                    let backing = makeBacking ptr totalBytes
                    match initRegion backing chunkSize chunkCount with
                    | Error e ->
                        Native.munmap(ptr, unativeint totalBytes) |> ignore
                        Native.closeFd childFd |> ignore
                        Native.closeFd fd |> ignore
                        Error e
                    | Ok () ->
                        match attachPeerA backing with
                        | Error e ->
                            Native.munmap(ptr, unativeint totalBytes) |> ignore
                            Native.closeFd childFd |> ignore
                            Native.closeFd fd |> ignore
                            Error e
                        | Ok ep ->
                            Ok (new LinuxMemPipeHandle(fd, ptr, totalBytes, ep, true), childFd)

/// Attach to an existing MemPipe fd (uses lseek(SEEK_END) — works on Linux memfd
/// AND avoids struct stat layout differences across glibc/musl).
let attachFd (fd: int) (isPeerB: bool) (ownsFd: bool) : Result<LinuxMemPipeHandle, string> =
    if fd < 0 then
        Error "invalid MemPipe fd"
    else
        let size64 = Native.lseek(fd, 0L, Native.SEEK_END)
        if size64 <= 0L || size64 > 0x7FFF0000L then
            Error ("MemPipe lseek(SEEK_END) failed size=" + string size64 + " errno=" + string (Marshal.GetLastPInvokeError()))
        else
            let totalBytes = int size64
            let ptr = Native.mmap(0n, unativeint totalBytes, Native.PROT_READ ||| Native.PROT_WRITE, Native.MAP_SHARED, fd, 0L)
            if ptr = Native.MAP_FAILED || ptr = 0n then
                Error ("MemPipe mmap failed errno=" + string (Marshal.GetLastPInvokeError()))
            else
                let backing = makeBacking ptr totalBytes
                let res = if isPeerB then attachPeerB backing else attachPeerA backing
                match res with
                | Error e ->
                    Native.munmap(ptr, unativeint totalBytes) |> ignore
                    Error e
                | Ok ep ->
                    Ok (new LinuxMemPipeHandle(fd, ptr, totalBytes, ep, ownsFd))

let closeChildFd (fd: int) : unit =
    if fd >= 0 then Native.closeFd fd |> ignore
