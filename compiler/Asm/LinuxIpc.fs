#nowarn "9"
#nowarn "51"
/// IPC primitives (memfd, mmap, futex, AF_UNIX SCM_RIGHTS). Linux x64/arm64;
/// macOS: memfd -> shm_open (unlinked at once), futex -> os_sync_wait_on_address /
/// os_sync_wake_by_address_* (macOS 14.4+, shared flag), dup -> fcntl(F_DUPFD_CLOEXEC).
/// The AF_UNIX SCM_RIGHTS helpers are Linux-only (macOS has no SOCK_SEQPACKET for
/// AF_UNIX): they fail with a clear error there.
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

    /// futex(2): x86-64 202, arm64 (generic syscall table) 98.
    let SYS_futex = if RuntimeInformation.ProcessArchitecture = Architecture.Arm64 then 98L else 202L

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

    [<Literal>]
    let SOCK_STREAM = 1

    [<Literal>]
    let SHUT_RDWR = 2

    [<Literal>]
    let O_RDWR = 2

    [<Literal>]
    let O_CREAT = 0x40

    [<Literal>]
    let O_EXCL = 0x80

    [<Literal>]
    let O_CLOEXEC = 0x80000

    [<Literal>]
    let SEEK_END = 2

    [<Literal>]
    let SUN_PATH_LEN = 108

    [<DllImport("libc", EntryPoint = "socket", SetLastError = true)>]
    extern int socket(int domain, int sockType, int protocol)

    [<DllImport("libc", EntryPoint = "bind", SetLastError = true)>]
    extern int bind(int sockFd, nativeint addr, uint32 addrLen)

    [<DllImport("libc", EntryPoint = "listen", SetLastError = true)>]
    extern int listen(int sockFd, int backlog)

    [<DllImport("libc", EntryPoint = "accept4", SetLastError = true)>]
    extern int accept4(int sockFd, nativeint addr, nativeint addrLen, int flags)

    [<DllImport("libc", EntryPoint = "connect", SetLastError = true)>]
    extern int connect(int sockFd, nativeint addr, uint32 addrLen)

    [<DllImport("libc", EntryPoint = "send", SetLastError = true)>]
    extern nativeint send(int sockFd, nativeint buf, unativeint len, int flags)

    [<DllImport("libc", EntryPoint = "recv", SetLastError = true)>]
    extern nativeint recv(int sockFd, nativeint buf, unativeint len, int flags)

    [<DllImport("libc", EntryPoint = "shutdown", SetLastError = true)>]
    extern int shutdown(int sockFd, int how)

    [<DllImport("libc", EntryPoint = "chmod", SetLastError = true)>]
    extern int chmod(string path, uint32 mode)

    [<DllImport("libc", EntryPoint = "unlink", SetLastError = true)>]
    extern int unlink(string path)

    [<DllImport("libc", EntryPoint = "open", SetLastError = true)>]
    extern int openFile(string path, int flags, uint32 mode)

    [<DllImport("libc", EntryPoint = "lseek", SetLastError = true)>]
    extern int64 lseek(int fd, int64 offset, int whence)

    [<DllImport("libc", EntryPoint = "prctl", SetLastError = true)>]
    extern int prctl(int option, unativeint arg2, unativeint arg3, unativeint arg4, unativeint arg5)

    // ---- macOS ----
    // shm_open and fcntl are variadic. Apple's arm64 ABI passes variadic arguments
    // on the stack, so the variadic argument is declared as a 9th integer argument
    // after six unused register arguments: x0..x7 carry the fixed arguments and the
    // padding, and the 9th lands in the first 8-byte stack slot, where the callee's
    // va_arg reads it. On macOS x86-64 variadic arguments are passed in registers like
    // fixed ones, so shm_open_mac/fcntl pass it in the 3rd integer argument instead.
    [<DllImport("libc", EntryPoint = "shm_open", SetLastError = true)>]
    extern int shm_open_mac(string name, int oflag, int mode)

    [<DllImport("libc", EntryPoint = "shm_open", SetLastError = true)>]
    extern int shm_open_va(string name, int oflag, int64 p2, int64 p3, int64 p4, int64 p5, int64 p6, int64 p7, int64 mode)

    [<DllImport("libc", EntryPoint = "shm_unlink", SetLastError = true)>]
    extern int shm_unlink(string name)

    [<DllImport("libc", EntryPoint = "fcntl", SetLastError = true)>]
    extern int fcntl_va(int fd, int cmd, int64 p2, int64 p3, int64 p4, int64 p5, int64 p6, int64 p7, int64 arg)

    [<DllImport("libc", EntryPoint = "os_sync_wait_on_address", SetLastError = true)>]
    extern int os_sync_wait_on_address(nativeint addr, uint64 value, unativeint size, uint32 flags)

    [<DllImport("libc", EntryPoint = "os_sync_wait_on_address_with_timeout", SetLastError = true)>]
    extern int os_sync_wait_on_address_with_timeout(nativeint addr, uint64 value, unativeint size, uint32 flags, uint32 clockid, uint64 timeoutNs)

    [<DllImport("libc", EntryPoint = "os_sync_wake_by_address_any", SetLastError = true)>]
    extern int os_sync_wake_by_address_any(nativeint addr, unativeint size, uint32 flags)

    [<DllImport("libc", EntryPoint = "os_sync_wake_by_address_all", SetLastError = true)>]
    extern int os_sync_wake_by_address_all(nativeint addr, unativeint size, uint32 flags)

    let MAC_O_RDWR = 0x2
    let MAC_O_CREAT = 0x200
    let MAC_O_EXCL = 0x800
    let MAC_F_SETFD = 2
    let MAC_FD_CLOEXEC = 1
    let MAC_F_DUPFD_CLOEXEC = 67
    let MAC_EINTR = 4
    let MAC_EAGAIN = 35
    let MAC_ETIMEDOUT = 60
    let MAC_ENOENT = 2
    let MAC_EEXIST = 17
    /// OS_SYNC_WAIT_ON_ADDRESS_SHARED / OS_SYNC_WAKE_BY_ADDRESS_SHARED
    let OS_SYNC_SHARED = 1u
    /// OS_CLOCK_MACH_ABSOLUTE_TIME
    let OS_CLOCK_MACH_ABSOLUTE_TIME = 32u

let private isMacOS = OperatingSystem.IsMacOS()
let private isMacArm64 = isMacOS && RuntimeInformation.ProcessArchitecture = Architecture.Arm64

let private notOnMacOS (what: string) =
    raise (PlatformNotSupportedException(sprintf "%s: AF_UNIX SOCK_SEQPACKET with SCM_RIGHTS is Linux-only (not available on macOS)" what))

let mutable private shmCounter = 0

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
    let fd =
        if isMacOS then
            // shm_open names are limited to 31 characters; unlink at once (the fd keeps it).
            let rec attempt tries =
                let n = Threading.Interlocked.Increment(&shmCounter)
                let shmName = sprintf "/rbt.%d.%d" Environment.ProcessId n
                let fd =
                    if isMacArm64 then
                        Native.shm_open_va(shmName, Native.MAC_O_RDWR ||| Native.MAC_O_CREAT ||| Native.MAC_O_EXCL, 0L, 0L, 0L, 0L, 0L, 0L, 0o600L)
                    else
                        Native.shm_open_mac(shmName, Native.MAC_O_RDWR ||| Native.MAC_O_CREAT ||| Native.MAC_O_EXCL, 0o600)
                if fd >= 0 then
                    Native.shm_unlink(shmName) |> ignore
                    if isMacArm64 then
                        Native.fcntl_va(fd, Native.MAC_F_SETFD, 0L, 0L, 0L, 0L, 0L, 0L, int64 Native.MAC_FD_CLOEXEC) |> ignore
                    else
                        Native.fcntl(fd, Native.MAC_F_SETFD, Native.MAC_FD_CLOEXEC) |> ignore
                    fd
                elif Marshal.GetLastPInvokeError() = Native.MAC_EEXIST && tries < 16 then attempt (tries + 1)
                else fd
            let fd = attempt 0
            if fd < 0 then failIpc (sprintf "shm_open (for %s)" name)
            fd
        else Native.memfd_create(name, Native.MFD_CLOEXEC)
    if fd < 0 then
        failIpc "memfd_create"
    if size > 0L && Native.ftruncate(fd, size) < 0 then
        let err = Marshal.GetLastPInvokeError()
        Native.close(fd) |> ignore
        failwithf "ftruncate failed with errno %d" err
    fd

/// Duplicate a file descriptor with F_DUPFD_CLOEXEC.
let dupFd (fd: int) : int =
    let newFd =
        if isMacArm64 then Native.fcntl_va(fd, Native.MAC_F_DUPFD_CLOEXEC, 0L, 0L, 0L, 0L, 0L, 0L, 0L)
        elif isMacOS then Native.fcntl(fd, Native.MAC_F_DUPFD_CLOEXEC, 0)
        else Native.fcntl(fd, Native.F_DUPFD_CLOEXEC, 0)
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

/// Map a shared read-only view of a file descriptor.
let mmapReadOnly (fd: int) (size: int64) (offset: int64) : nativeint =
    if size <= 0L then
        invalidArg (nameof size) "size must be positive"
    if offset < 0L then
        invalidArg (nameof offset) "offset must be non-negative"
    let ptr = Native.mmap(0n, unativeint size, Native.PROT_READ, Native.MAP_SHARED, fd, offset)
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
    if isMacOS then
        // os_sync_wait_on_address returns at once when the value differs; report
        // that as EAGAIN like futex, checking first (a change in between reads as a wake).
        Threading.Thread.MemoryBarrier()
        if Marshal.ReadInt32 addr <> expected then 1
        else
            let rc =
                if timeoutNs < 0L then
                    Native.os_sync_wait_on_address(addr, uint64 (uint32 expected), 4un, Native.OS_SYNC_SHARED)
                else
                    Native.os_sync_wait_on_address_with_timeout(addr, uint64 (uint32 expected), 4un, Native.OS_SYNC_SHARED,
                                                                Native.OS_CLOCK_MACH_ABSOLUTE_TIME, uint64 (max 1L timeoutNs))
            if rc >= 0 then 0
            else
                match Marshal.GetLastPInvokeError() with
                | e when e = Native.MAC_ETIMEDOUT -> 2
                | e when e = Native.MAC_EINTR -> 3
                | e when e = Native.MAC_EAGAIN -> 1
                | err -> failwithf "os_sync_wait_on_address failed with errno %d" err
    else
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
    if isMacOS then
        // One waiter at a time, so the result counts the woken waiters as futex does.
        if count <= 0 then 0
        else
            let mutable woken = 0
            let mutable go = true
            while go && woken < count do
                let rc = Native.os_sync_wake_by_address_any(addr, 4un, Native.OS_SYNC_SHARED)
                if rc >= 0 then woken <- woken + 1
                elif Marshal.GetLastPInvokeError() = Native.MAC_ENOENT then go <- false
                else failIpc "os_sync_wake_by_address_any"
            woken
    else
    let rc = Native.syscall6(Native.SYS_futex, addr, Native.FUTEX_WAKE, count, 0n, 0n, 0)
    if rc < 0L then
        failIpc "futex(FUTEX_WAKE)"
    int32 rc

/// Create a connected AF_UNIX SOCK_SEQPACKET | SOCK_CLOEXEC socket pair.
let socketpairUnix () : int * int =
    if isMacOS then notOnMacOS "socketpairUnix"
    let sv = NativePtr.stackalloc<int32> 2
    let rc = Native.socketpair(Native.AF_UNIX, Native.SOCK_SEQPACKET ||| Native.SOCK_CLOEXEC, 0, NativePtr.toNativeInt sv)
    if rc < 0 then
        failIpc "socketpair"
    NativePtr.get sv 0, NativePtr.get sv 1

/// Send message bytes and optional file descriptors via SCM_RIGHTS (MSG_NOSIGNAL).
let sendMsgWithFds (sockFd: int) (data: ReadOnlySpan<byte>) (fds: ReadOnlySpan<int>) : int =
    if isMacOS then notOnMacOS "sendMsgWithFds"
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
    if isMacOS then notOnMacOS "recvMsgWithFds"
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

let private ensureLinuxIpc () =
    if not (OperatingSystem.IsLinux()) then
        raise (PlatformNotSupportedException("Raw AF_UNIX/shm helpers are only supported on Linux"))

let private withSockaddrUn (path: string) (f: nativeint -> uint32 -> 'T) : 'T =
    let bytes = System.Text.Encoding.UTF8.GetBytes(path)
    if bytes.Length = 0 || bytes.Length >= Native.SUN_PATH_LEN then
        invalidArg (nameof path) "Unix socket path length must be 1..107 UTF-8 bytes"
    let addr = NativePtr.stackalloc<byte> (2 + Native.SUN_PATH_LEN)
    for i = 0 to 1 + Native.SUN_PATH_LEN do
        NativePtr.set addr i 0uy
    NativePtr.set (NativePtr.ofNativeInt<uint16> (NativePtr.toNativeInt addr)) 0 (uint16 Native.AF_UNIX)
    for i = 0 to bytes.Length - 1 do
        NativePtr.set addr (2 + i) bytes.[i]
    f (NativePtr.toNativeInt addr) (uint32 (2 + bytes.Length + 1))

/// Bind, chmod 0o600, and listen on a Linux AF_UNIX SOCK_STREAM socket.
let unixListen (path: string) (backlog: int) : int =
    ensureLinuxIpc ()
    let fd = Native.socket(Native.AF_UNIX, Native.SOCK_STREAM ||| Native.SOCK_CLOEXEC, 0)
    if fd < 0 then failIpc "socket(AF_UNIX)"
    try
        if withSockaddrUn path (fun addr len -> Native.bind(fd, addr, len)) < 0 then
            failIpc "bind(AF_UNIX)"
        if Native.chmod(path, 0o600u) < 0 then
            failIpc "chmod(AF_UNIX)"
        if Native.listen(fd, backlog) < 0 then
            failIpc "listen(AF_UNIX)"
        fd
    with _ ->
        Native.close(fd) |> ignore
        Native.unlink(path) |> ignore
        reraise ()

/// Accept a client connection from a listening Linux AF_UNIX socket (SOCK_CLOEXEC).
let unixAccept (listenFd: int) : int =
    ensureLinuxIpc ()
    let mutable clientFd = -1
    let mutable retry = true
    while retry do
        clientFd <- Native.accept4(listenFd, 0n, 0n, Native.SOCK_CLOEXEC)
        if clientFd < 0 && Marshal.GetLastPInvokeError() = Native.EINTR then retry <- true
        else retry <- false
    if clientFd < 0 then failIpc "accept4(AF_UNIX)"
    clientFd

/// Connect to a Linux AF_UNIX SOCK_STREAM socket (SOCK_CLOEXEC).
let unixConnect (path: string) : int =
    ensureLinuxIpc ()
    let fd = Native.socket(Native.AF_UNIX, Native.SOCK_STREAM ||| Native.SOCK_CLOEXEC, 0)
    if fd < 0 then failIpc "socket(AF_UNIX)"
    try
        let mutable rc = -1
        let mutable retry = true
        while retry do
            rc <- withSockaddrUn path (fun addr len -> Native.connect(fd, addr, len))
            if rc < 0 && Marshal.GetLastPInvokeError() = Native.EINTR then retry <- true
            else retry <- false
        if rc < 0 then failIpc "connect(AF_UNIX)"
        fd
    with _ ->
        Native.close(fd) |> ignore
        reraise ()

/// Send all bytes on a Linux socket with MSG_NOSIGNAL (retrying EINTR).
let unixSendAll (fd: int) (data: ReadOnlySpan<byte>) : unit =
    ensureLinuxIpc ()
    if data.Length > 0 then
        let mutable offset = 0
        use _pin = fixed &MemoryMarshal.GetReference(data)
        let basePtr = NativePtr.toNativeInt _pin
        while offset < data.Length do
            let sent = Native.send(fd, basePtr + nativeint offset, unativeint (data.Length - offset), Native.MSG_NOSIGNAL)
            if sent < 0n then
                if Marshal.GetLastPInvokeError() = Native.EINTR then ()
                else failIpc "send"
            elif sent = 0n then
                raise (System.IO.IOException("Peer closed socket during send"))
            else
                offset <- offset + int sent

/// Receive bytes from a Linux socket (retrying EINTR). Returns 0 on EOF.
let unixRecv (fd: int) (data: Span<byte>) : int =
    ensureLinuxIpc ()
    if data.Length = 0 then 0
    else
        use _pin = fixed &MemoryMarshal.GetReference(data)
        let basePtr = NativePtr.toNativeInt _pin
        let mutable received = -1n
        let mutable retry = true
        while retry do
            received <- Native.recv(fd, basePtr, unativeint data.Length, 0)
            if received < 0n && Marshal.GetLastPInvokeError() = Native.EINTR then retry <- true
            else retry <- false
        if received < 0n then failIpc "recv"
        int received

/// Shut down both directions of a socket (no-op for negative descriptors).
let shutdownFd (fd: int) : unit =
    if fd >= 0 && OperatingSystem.IsLinux() then
        Native.shutdown(fd, Native.SHUT_RDWR) |> ignore

/// Unlink a filesystem path (ignores errors).
let unlinkPath (path: string) : unit =
    if not (String.IsNullOrEmpty path) && OperatingSystem.IsLinux() then
        Native.unlink(path) |> ignore

/// Open or create a Linux shm file for mmap, returning (fd, byteLength).
let openShmFile (path: string) (create: bool) (size: int64) : int * int64 =
    ensureLinuxIpc ()
    if create then
        let fd = Native.openFile(path, Native.O_RDWR ||| Native.O_CREAT ||| Native.O_EXCL ||| Native.O_CLOEXEC, 0o600u)
        if fd < 0 then failIpc "open(shm, create)"
        if size > 0L && Native.ftruncate(fd, size) < 0 then
            let err = Marshal.GetLastPInvokeError()
            Native.close(fd) |> ignore
            Native.unlink(path) |> ignore
            failwithf "ftruncate(shm) failed with errno %d" err
        fd, size
    else
        let fd = Native.openFile(path, Native.O_RDWR ||| Native.O_CLOEXEC, 0u)
        if fd < 0 then failIpc "open(shm)"
        let len = Native.lseek(fd, 0L, Native.SEEK_END)
        if len < 0L then
            let err = Marshal.GetLastPInvokeError()
            Native.close(fd) |> ignore
            failwithf "lseek(shm) failed with errno %d" err
        fd, len

/// OS services for generated code (which makes no raw system calls): per-OS
/// constants, libc export addresses JIT code may call directly (native C ABI),
/// and native-callable wrappers where the OSes differ in behaviour.
module OsNative =
    let private isLinux = OperatingSystem.IsLinux()

    /// CLOCK_REALTIME (0 on Linux and macOS).
    let ClockRealtime = 0
    /// CLOCK_MONOTONIC: Linux 1, macOS 6.
    let ClockMonotonic = if isMacOS then 6 else 1
    /// MADV_DONTNEED (4 on both; on macOS it does NOT zero the pages: use releaseRangeZeroed).
    let MadvDontneed = 4
    /// mmap flags of the running OS.
    let MapPrivate = 0x02
    let MapFixed = 0x10
    let MapAnon = if isMacOS then 0x1000 else 0x20

    let private libc =
        lazy (NativeLibrary.Load(if isMacOS then "/usr/lib/libSystem.B.dylib" else "libc.so.6"))

    /// Address of a libc export (clock_gettime, madvise, mprotect, mmap, ...).
    let libcExport (name: string) : int64 = int64 (NativeLibrary.GetExport(libc.Force(), name))

    [<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
    type Fn2 = delegate of int64 * int64 -> int64
    [<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
    type Fn3 = delegate of int64 * int64 * int64 -> int64

    /// Give [addr, addr+len) back to the OS and make it read as zero (Linux:
    /// madvise MADV_DONTNEED; macOS: a fresh anonymous MAP_FIXED mapping over it,
    /// since MADV_DONTNEED does not zero there). 0 or -1.
    let releaseRangeZeroed (addr: int64) (len: int64) : int64 =
        if isMacOS then
            let p = Native.mmap(nativeint addr, unativeint len, Native.PROT_READ ||| Native.PROT_WRITE, MapPrivate ||| MapFixed ||| MapAnon, -1, 0L)
            if p = nativeint addr then 0L else -1L
        else
            let f = Marshal.GetDelegateForFunctionPointer<Fn3>(nativeint (libcExport "madvise"))
            f.Invoke(addr, len, int64 MadvDontneed)

    let private releaseDelegate = Fn2(fun a l -> releaseRangeZeroed a l)
    let private futexWaitDelegate = Fn3(fun a e t -> int64 (futexWait (nativeint a) (int32 e) t))
    let private futexWakeDelegate = Fn2(fun a n -> int64 (futexWake (nativeint a) (int32 n)))

    /// Native-callable (C ABI) pointers for generated code.
    /// releaseRangeZeroed(addr, len) -> 0 | -1
    let releaseRangeZeroedPtr : int64 = int64 (Marshal.GetFunctionPointerForDelegate releaseDelegate)
    /// futexWait(addr, expected:int32, timeoutNs (<0: none)) -> 0 woken | 1 not-equal | 2 timed out | 3 EINTR
    let futexWaitPtr : int64 = int64 (Marshal.GetFunctionPointerForDelegate futexWaitDelegate)
    /// futexWake(addr, count) -> number woken
    let futexWakePtr : int64 = int64 (Marshal.GetFunctionPointerForDelegate futexWakeDelegate)

    /// Import-slot keys (Memory.ImportSlots) for the targets above: generated code
    /// that may be saved in a snapshot calls them through the slot, never through an
    /// embedded address (a libc export or delegate pointer is process-local).
    /// `importKey "madvise"` names a libc export; the OsNative helpers have their own.
    let importKey (name: string) = "os:" + name
    let releaseRangeZeroedKey = importKey "@releaseRangeZeroed"
    let futexWaitKey = importKey "@futexWait"
    let futexWakeKey = importKey "@futexWake"

    /// This process's target of an `importKey` key (None: not an OsNative key).
    let tryResolveImportKey (key: string) : int64 option =
        if not (key.StartsWith("os:", StringComparison.Ordinal)) then None
        elif key = releaseRangeZeroedKey then Some releaseRangeZeroedPtr
        elif key = futexWaitKey then Some futexWaitPtr
        elif key = futexWakeKey then Some futexWakePtr
        else
            try Some (libcExport (key.Substring 3)) with _ -> None
