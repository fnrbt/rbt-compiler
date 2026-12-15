#nowarn "9"
#nowarn "51"
/// Linux x86-64 IPC primitives (memfd, mmap, futex, AF_UNIX SCM_RIGHTS)
module Js.Asm.LinuxIpc

open System
open System.Runtime.InteropServices
open Microsoft.FSharp.NativeInterop

module private Native =
    [<Literal>]
    let MFD_CLOEXEC = 1u

    [<Literal>]
    let F_DUPFD_CLOEXEC = 1030

    [<Literal>]
    let PROT_READ = 1

    [<Literal>]
    let PROT_WRITE = 2

    [<Literal>]
    let MAP_SHARED = 1

    [<Literal>]
    let SYS_futex = 202L

    [<Literal>]
    let FUTEX_WAIT = 0

    [<Literal>]
    let FUTEX_WAKE = 1

    [<Literal>]
    let EINTR = 4

    [<Literal>]
    let EAGAIN = 11

    [<Literal>]
    let ETIMEDOUT = 110

    [<Literal>]
    let AF_UNIX = 1

    [<Literal>]
    let SOCK_SEQPACKET = 5

    [<Literal>]
    let SOCK_CLOEXEC = 0x80000

    [<Literal>]
    let SOL_SOCKET = 1

    [<Literal>]
    let SCM_RIGHTS = 1

    [<Literal>]
    let MSG_NOSIGNAL = 0x4000

    [<Literal>]
    let MSG_CMSG_CLOEXEC = 0x40000000

    [<Struct; StructLayout(LayoutKind.Sequential)>]
    type Timespec =
        val mutable TvSec: int64
        val mutable TvNsec: int64

    [<Struct; StructLayout(LayoutKind.Sequential)>]
    type Iovec =
        val mutable IovBase: nativeint
        val mutable IovLen: unativeint

    [<Struct; StructLayout(LayoutKind.Sequential)>]
    type Msghdr =
        val mutable MsgName: nativeint
        val mutable MsgNameLen: uint32
        val mutable MsgIov: nativeint
        val mutable MsgIovLen: unativeint
        val mutable MsgControl: nativeint
        val mutable MsgControlLen: unativeint
        val mutable MsgFlags: int32

    [<Struct; StructLayout(LayoutKind.Sequential)>]
    type Cmsghdr =
        val mutable CmsgLen: unativeint
        val mutable CmsgLevel: int32
        val mutable CmsgType: int32

    [<DllImport("libc", EntryPoint = "memfd_create", SetLastError = true)>]
    extern int memfd_create(string name, uint32 flags)

    [<DllImport("libc", EntryPoint = "ftruncate", SetLastError = true)>]
    extern int ftruncate(int fd, int64 length)

    [<DllImport("libc", EntryPoint = "fcntl", SetLastError = true)>]
    extern int fcntl(int fd, int cmd, int arg)

    [<DllImport("libc", EntryPoint = "close", SetLastError = true)>]
    extern int close(int fd)

    [<DllImport("libc", EntryPoint = "mmap", SetLastError = true)>]
    extern nativeint mmap(nativeint addr, unativeint length, int prot, int flags, int fd, int64 offset)

    [<DllImport("libc", EntryPoint = "munmap", SetLastError = true)>]
    extern int munmap(nativeint addr, unativeint length)

    [<DllImport("libc", EntryPoint = "syscall", SetLastError = true)>]
    extern int64 syscall6(int64 number, nativeint arg1, int32 arg2, int32 arg3, nativeint arg4, nativeint arg5, int32 arg6)

    [<DllImport("libc", EntryPoint = "socketpair", SetLastError = true)>]
    extern int socketpair(int domain, int sockType, int protocol, nativeint sv)

    [<DllImport("libc", EntryPoint = "sendmsg", SetLastError = true)>]
    extern nativeint sendmsg(int sockFd, nativeint msg, int flags)

    [<Literal>]
    let PR_SET_PDEATHSIG = 1

    [<Literal>]
    let SIGKILL = 9

    [<DllImport("libc", EntryPoint = "recvmsg", SetLastError = true)>]
    extern nativeint recvmsg(int sockFd, nativeint msg, int flags)

    [<DllImport("libc", EntryPoint = "prctl", SetLastError = true)>]
    extern int prctl(int option, unativeint arg2, unativeint arg3, unativeint arg4, unativeint arg5)

let inline private failIpc (op: string) =
    let err = Marshal.GetLastPInvokeError()
    failwithf "%s failed with errno %d" op err

let inline private cmsgAlign (len: int) = (len + 7) &&& ~~~7
let inline private cmsgSpace (payloadBytes: int) = 16 + cmsgAlign payloadBytes

let private zeroAligned8 (ptr: nativeint) (byteLen: int) =
    let words = byteLen >>> 3
    let p = NativePtr.ofNativeInt<int64> ptr
    for i = 0 to words - 1 do
        NativePtr.set p i 0L

/// Create an anonymous shared-memory file descriptor (MFD_CLOEXEC), optionally sized with ftruncate.
let createMemfd (name: string) (size: int64) : int =
    if size < 0L then
        invalidArg (nameof size) "size must be non-negative"
    let fd = Native.memfd_create(name, Native.MFD_CLOEXEC)
    if fd < 0 then
        failIpc "memfd_create"
    if size > 0L && Native.ftruncate(fd, size) < 0 then
        let err = Marshal.GetLastPInvokeError()
        Native.close(fd) |> ignore
        failwithf "ftruncate failed with errno %d" err
    fd

/// Duplicate a file descriptor with F_DUPFD_CLOEXEC.
let dupFd (fd: int) : int =
    let newFd = Native.fcntl(fd, Native.F_DUPFD_CLOEXEC, 0)
    if newFd < 0 then
        failIpc "fcntl(F_DUPFD_CLOEXEC)"
    newFd

/// Close a file descriptor (no-op for negative descriptors).
let closeFd (fd: int) : unit =
    if fd >= 0 then
        Native.close(fd) |> ignore

/// Map a shared read/write view of a file descriptor.
let mmapShared (fd: int) (size: int64) (offset: int64) : nativeint =
    if size <= 0L then
        invalidArg (nameof size) "size must be positive"
    if offset < 0L then
        invalidArg (nameof offset) "offset must be non-negative"
    let ptr = Native.mmap(0n, unativeint size, Native.PROT_READ ||| Native.PROT_WRITE, Native.MAP_SHARED, fd, offset)
    if ptr = nativeint -1 then
        failIpc "mmap"
    ptr

/// Unmap a shared memory mapping.
let munmapShared (ptr: nativeint) (size: int64) : unit =
    if ptr <> 0n && ptr <> nativeint -1 && size > 0L then
        Native.munmap(ptr, unativeint size) |> ignore

/// Wait on a shared-memory futex (FUTEX_WAIT without FUTEX_PRIVATE_FLAG).
/// Returns: 0 = woken, 1 = EAGAIN (value != expected), 2 = ETIMEDOUT, 3 = EINTR.
let futexWait (addr: nativeint) (expected: int32) (timeoutNs: int64) : int =
    if addr = 0n then
        invalidArg (nameof addr) "addr must be non-null"
    let mutable ts = Native.Timespec()
    let tsPtr =
        if timeoutNs < 0L then
            0n
        else
            ts.TvSec <- timeoutNs / 1_000_000_000L
            ts.TvNsec <- timeoutNs % 1_000_000_000L
            NativePtr.toNativeInt &&ts
    let rc = Native.syscall6(Native.SYS_futex, addr, Native.FUTEX_WAIT, expected, tsPtr, 0n, 0)
    if rc = 0L then
        0
    else
        match Marshal.GetLastPInvokeError() with
        | Native.EAGAIN -> 1
        | Native.ETIMEDOUT -> 2
        | Native.EINTR -> 3
        | err -> failwithf "futex(FUTEX_WAIT) failed with errno %d" err

/// Wake up to `count` waiters on a shared-memory futex (FUTEX_WAKE without FUTEX_PRIVATE_FLAG).
let futexWake (addr: nativeint) (count: int32) : int32 =
    if addr = 0n then
        invalidArg (nameof addr) "addr must be non-null"
    let rc = Native.syscall6(Native.SYS_futex, addr, Native.FUTEX_WAKE, count, 0n, 0n, 0)
    if rc < 0L then
        failIpc "futex(FUTEX_WAKE)"
    int32 rc

/// Create a connected AF_UNIX SOCK_SEQPACKET | SOCK_CLOEXEC socket pair.
let socketpairUnix () : int * int =
    let sv = NativePtr.stackalloc<int32> 2
    let rc = Native.socketpair(Native.AF_UNIX, Native.SOCK_SEQPACKET ||| Native.SOCK_CLOEXEC, 0, NativePtr.toNativeInt sv)
    if rc < 0 then
        failIpc "socketpair"
    NativePtr.get sv 0, NativePtr.get sv 1

/// Send message bytes and optional file descriptors via SCM_RIGHTS (MSG_NOSIGNAL).
let sendMsgWithFds (sockFd: int) (data: ReadOnlySpan<byte>) (fds: ReadOnlySpan<int>) : int =
    use pData = fixed &MemoryMarshal.GetReference(data)
    let mutable iov = Native.Iovec()
    iov.IovBase <- if data.IsEmpty then 0n else NativePtr.toNativeInt pData
    iov.IovLen <- unativeint data.Length

    let fdCount = fds.Length
    let ctrlSize = if fdCount > 0 then cmsgSpace (fdCount * 4) else 0
    let mutable heapCtrl = 0n
    let ctrlPtr =
        if ctrlSize = 0 then 0n
        elif ctrlSize <= 2048 then NativePtr.toNativeInt (NativePtr.stackalloc<byte> ctrlSize)
        else
            heapCtrl <- Marshal.AllocHGlobal(ctrlSize)
            heapCtrl

    try
        if ctrlSize > 0 then
            zeroAligned8 ctrlPtr ctrlSize
            let mutable hdr = Native.Cmsghdr()
            hdr.CmsgLen <- unativeint (16 + fdCount * 4)
            hdr.CmsgLevel <- Native.SOL_SOCKET
            hdr.CmsgType <- Native.SCM_RIGHTS
            NativePtr.write (NativePtr.ofNativeInt<Native.Cmsghdr> ctrlPtr) hdr
            let fdDst = NativePtr.ofNativeInt<int32> (ctrlPtr + 16n)
            for i = 0 to fdCount - 1 do
                NativePtr.set fdDst i fds.[i]

        let mutable msg = Native.Msghdr()
        msg.MsgName <- 0n
        msg.MsgNameLen <- 0u
        msg.MsgIov <- NativePtr.toNativeInt &&iov
        msg.MsgIovLen <- 1un
        msg.MsgControl <- ctrlPtr
        msg.MsgControlLen <- unativeint ctrlSize
        msg.MsgFlags <- 0

        let mutable sent = 0n
        let mutable retry = true
        while retry do
            sent <- Native.sendmsg(sockFd, NativePtr.toNativeInt &&msg, Native.MSG_NOSIGNAL)
            if sent >= 0n then
                retry <- false
            else
                let err = Marshal.GetLastPInvokeError()
                if err <> Native.EINTR then
                    failwithf "sendmsg failed with errno %d" err
        int sent
    finally
        if heapCtrl <> 0n then
            Marshal.FreeHGlobal(heapCtrl)

/// Receive message bytes and optional SCM_RIGHTS file descriptors (MSG_CMSG_CLOEXEC).
let recvMsgWithFds (sockFd: int) (data: Span<byte>) (fdsOut: Span<int>) : struct (int * int) =
    use pData = fixed &MemoryMarshal.GetReference(data)
    let mutable iov = Native.Iovec()
    iov.IovBase <- if data.IsEmpty then 0n else NativePtr.toNativeInt pData
    iov.IovLen <- unativeint data.Length

    let maxFds = fdsOut.Length
    let ctrlSize = if maxFds > 0 then cmsgSpace (maxFds * 4) else 0
    let mutable heapCtrl = 0n
    let ctrlPtr =
        if ctrlSize = 0 then 0n
        elif ctrlSize <= 2048 then NativePtr.toNativeInt (NativePtr.stackalloc<byte> ctrlSize)
        else
            heapCtrl <- Marshal.AllocHGlobal(ctrlSize)
            heapCtrl

    try
        if ctrlSize > 0 then
            zeroAligned8 ctrlPtr ctrlSize

        let mutable msg = Native.Msghdr()
        msg.MsgName <- 0n
        msg.MsgNameLen <- 0u
        msg.MsgIov <- NativePtr.toNativeInt &&iov
        msg.MsgIovLen <- 1un
        msg.MsgControl <- ctrlPtr
        msg.MsgControlLen <- unativeint ctrlSize
        msg.MsgFlags <- 0

        let mutable received = 0n
        let mutable retry = true
        while retry do
            received <- Native.recvmsg(sockFd, NativePtr.toNativeInt &&msg, Native.MSG_CMSG_CLOEXEC)
            if received >= 0n then
                retry <- false
            else
                let err = Marshal.GetLastPInvokeError()
                if err <> Native.EINTR then
                    failwithf "recvmsg failed with errno %d" err

        let mutable fdsRead = 0
        if ctrlSize > 0 then
            let actualCtrlLen = int msg.MsgControlLen
            let mutable offset = 0
            let mutable scanning = true
            while scanning && offset + 16 <= actualCtrlLen do
                let hdr = NativePtr.read (NativePtr.ofNativeInt<Native.Cmsghdr> (ctrlPtr + nativeint offset))
                let cmsgLen = int hdr.CmsgLen
                if cmsgLen < 16 || offset + cmsgLen > actualCtrlLen then
                    scanning <- false
                else
                    if hdr.CmsgLevel = Native.SOL_SOCKET && hdr.CmsgType = Native.SCM_RIGHTS then
                        let fdCount = (cmsgLen - 16) / 4
                        let fdSrc = NativePtr.ofNativeInt<int32> (ctrlPtr + nativeint offset + 16n)
                        for i = 0 to fdCount - 1 do
                            let fd = NativePtr.get fdSrc i
                            if fdsRead < maxFds then
                                fdsOut.[fdsRead] <- fd
                                fdsRead <- fdsRead + 1
                            else
                                Native.close(fd) |> ignore
                    offset <- offset + cmsgAlign cmsgLen

        struct (int received, fdsRead)
    finally
        if heapCtrl <> 0n then
            Marshal.FreeHGlobal(heapCtrl)

/// Request SIGKILL from the Linux kernel when this process's parent dies.
let setParentDeathSigKill () : unit =
    if OperatingSystem.IsLinux() then
        Native.prctl(Native.PR_SET_PDEATHSIG, unativeint Native.SIGKILL, 0un, 0un, 0un) |> ignore
