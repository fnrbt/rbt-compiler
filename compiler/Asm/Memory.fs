/// Native memory management for JIT compilation
module Js.Asm.Memory

open System
open System.Runtime.InteropServices

// Platform detection for VM APIs only (VirtualAlloc/mmap/etc.).
// This does not imply or select any calling-convention/register ABI in JIT codegen.
let isWindows = RuntimeInformation.IsOSPlatform(OSPlatform.Windows)
let isLinux = RuntimeInformation.IsOSPlatform(OSPlatform.Linux)
let isMacOS = RuntimeInformation.IsOSPlatform(OSPlatform.OSX)

// Windows imports
module Windows =
    [<Literal>]
    let MEM_COMMIT = 0x1000u
    [<Literal>]
    let MEM_RESERVE = 0x2000u
    [<Literal>]
    let MEM_RELEASE = 0x8000u
    [<Literal>]
    let PAGE_READWRITE = 0x04u
    [<Literal>]
    let PAGE_EXECUTE_READ = 0x20u
    [<Literal>]
    let PAGE_EXECUTE_READWRITE = 0x40u
    [<Literal>]
    let SEC_COMMIT = 0x8000000u
    [<Literal>]
    let FILE_MAP_WRITE = 0x2u
    [<Literal>]
    let FILE_MAP_READ = 0x4u
    [<Literal>]
    let FILE_MAP_EXECUTE = 0x20u
    let INVALID_HANDLE_VALUE = nativeint -1

    [<DllImport("kernel32.dll", SetLastError = true)>]
    extern nativeint VirtualAlloc(nativeint lpAddress, unativeint dwSize, uint32 flAllocationType, uint32 flProtect)

    [<DllImport("kernel32.dll", SetLastError = true)>]
    extern bool VirtualFree(nativeint lpAddress, unativeint dwSize, uint32 dwFreeType)

    [<DllImport("kernel32.dll", SetLastError = true)>]
    extern bool VirtualProtect(nativeint lpAddress, unativeint dwSize, uint32 flNewProtect, uint32& lpflOldProtect)

    [<DllImport("kernel32.dll", SetLastError = true, CharSet = CharSet.Unicode)>]
    extern nativeint CreateFileMappingW(nativeint hFile, nativeint lpAttributes, uint32 flProtect, uint32 dwMaximumSizeHigh, uint32 dwMaximumSizeLow, nativeint lpName)

    [<DllImport("kernel32.dll", SetLastError = true)>]
    extern nativeint MapViewOfFile(nativeint hFileMappingObject, uint32 dwDesiredAccess, uint32 dwFileOffsetHigh, uint32 dwFileOffsetLow, unativeint dwNumberOfBytesToMap)

    [<DllImport("kernel32.dll", SetLastError = true)>]
    extern bool UnmapViewOfFile(nativeint lpBaseAddress)

    [<DllImport("kernel32.dll", SetLastError = true)>]
    extern bool CloseHandle(nativeint hObject)

// Unix imports (Linux/macOS)
module Unix =
    [<Literal>]
    let PROT_NONE = 0
    [<Literal>]
    let PROT_READ = 1
    [<Literal>]
    let PROT_WRITE = 2
    [<Literal>]
    let PROT_EXEC = 4

    [<Literal>]
    let MAP_PRIVATE = 0x02
    [<Literal>]
    let MAP_SHARED = 0x01
    [<Literal>]
    let MAP_ANONYMOUS = 0x20  // Linux
    [<Literal>]
    let MAP_ANON = 0x1000     // macOS
    [<Literal>]
    let MAP_JIT = 0x0800      // macOS ARM64
    [<Literal>]
    let MAP_FIXED = 0x10
    [<Literal>]
    let MAP_FIXED_NOREPLACE = 0x100000  // Linux 4.17+

    [<Literal>]
    let O_RDWR = 2
    [<Literal>]
    let O_CREAT = 64   // Linux
    [<Literal>]
    let O_EXCL = 128   // Linux

    let MAP_ANON_FLAG = if isMacOS then MAP_ANON else MAP_ANONYMOUS

    [<DllImport("libc", EntryPoint = "mmap", SetLastError = true)>]
    extern nativeint mmap(nativeint addr, unativeint length, int prot, int flags, int fd, int64 offset)

    [<DllImport("libc", EntryPoint = "munmap", SetLastError = true)>]
    extern int munmap(nativeint addr, unativeint length)

    [<DllImport("libc", EntryPoint = "mprotect", SetLastError = true)>]
    extern int mprotect(nativeint addr, unativeint length, int prot)

    // For dual mapping on Linux
    [<DllImport("libc", EntryPoint = "memfd_create", SetLastError = true)>]
    extern int memfd_create(string name, uint32 flags)

    [<DllImport("libc", EntryPoint = "ftruncate", SetLastError = true)>]
    extern int ftruncate(int fd, int64 length)

    [<DllImport("libc", EntryPoint = "close", SetLastError = true)>]
    extern int close(int fd)

    // For dual mapping on macOS (shm_open in libSystem)
    [<DllImport("libSystem.B.dylib", EntryPoint = "shm_open", SetLastError = true)>]
    extern int shm_open(string name, int oflag, int mode)

    [<DllImport("libSystem.B.dylib", EntryPoint = "shm_unlink", SetLastError = true)>]
    extern int shm_unlink(string name)

/// Allocate executable memory
let allocateExecutable (size: int) : nativeint =
    if isWindows then
        let ptr = Windows.VirtualAlloc(
            nativeint 0,
            unativeint size,
            Windows.MEM_COMMIT ||| Windows.MEM_RESERVE,
            Windows.PAGE_EXECUTE_READWRITE)
        if ptr = nativeint 0 then
            failwithf "VirtualAlloc failed: %d" (Marshal.GetLastWin32Error())
        ptr
    else
        let prot = Unix.PROT_READ ||| Unix.PROT_WRITE ||| Unix.PROT_EXEC
        let flags = Unix.MAP_PRIVATE ||| Unix.MAP_ANON_FLAG
        let ptr = Unix.mmap(nativeint 0, unativeint size, prot, flags, -1, 0L)
        if ptr = nativeint -1 then
            failwithf "mmap failed: %d" (Marshal.GetLastWin32Error())
        ptr

/// Free executable memory
let freeExecutable (ptr: nativeint) (size: int) =
    if isWindows then
        Windows.VirtualFree(ptr, unativeint 0, Windows.MEM_RELEASE) |> ignore
    else
        Unix.munmap(ptr, unativeint size) |> ignore

/// Make memory executable (if not already)
let makeExecutable (ptr: nativeint) (size: int) =
    if isWindows then
        let mutable oldProtect = 0u
        if not (Windows.VirtualProtect(ptr, unativeint size, Windows.PAGE_EXECUTE_READ, &oldProtect)) then
            failwithf "VirtualProtect failed: %d" (Marshal.GetLastWin32Error())
    else
        let prot = Unix.PROT_READ ||| Unix.PROT_EXEC
        if Unix.mprotect(ptr, unativeint size, prot) <> 0 then
            failwithf "mprotect failed: %d" (Marshal.GetLastWin32Error())

/// Copy code to executable memory
let copyCode (code: byte[]) (dest: nativeint) =
    Marshal.Copy(code, 0, dest, code.Length)

/// Executable code region
type ExecutableRegion(size: int) =
    let ptr = allocateExecutable size
    let mutable position = 0

    member _.Pointer = ptr
    member _.Size = size
    member _.Position = position

    /// Write code and return its address
    member this.Write(code: byte[]) : nativeint =
        if position + code.Length > size then
            failwith "ExecutableRegion overflow"
        let addr = ptr + nativeint position
        copyCode code addr
        position <- position + code.Length
        addr

    /// Get function pointer at offset
    member _.GetFunctionPointer(offset: int) : nativeint =
        ptr + nativeint offset

    interface IDisposable with
        member _.Dispose() = freeExecutable ptr size

/// Create a callable delegate from native code
let inline createDelegate<'TDelegate when 'TDelegate :> Delegate> (ptr: nativeint) : 'TDelegate =
    Marshal.GetDelegateForFunctionPointer<'TDelegate>(ptr)

// ============================================================================
// Dual-mapped region for W^X compliance
// Two views of same physical memory: one RW (write), one RX (execute)
// ============================================================================

/// Dual-mapped memory region: write to WritePtr, execute from ExecPtr
/// A dual-mapped (RW + RX) memory region.
///
/// `desiredExecBase` is an optional preferred virtual address for the
/// executable mapping.  Used by snapshot load to remap segments at their
/// saved addresses so any baked-in absolute pointers (heap function
/// objects → JIT code) stay valid across processes.  Falls back to
/// kernel-chosen addresses if the preferred base is taken or the platform
/// doesn't support `MAP_FIXED_NOREPLACE` (Linux ≥ 4.17).
type DualMappedRegion(size: int, desiredExecBase: nativeint) =
    let mutable writePtr = nativeint 0
    let mutable execPtr = nativeint 0
    let mutable handle = nativeint 0  // Windows: file mapping handle; Unix: fd
    let mutable position = 0

    do
        if isWindows then
            // Windows: CreateFileMapping + two MapViewOfFile calls
            let hMap = Windows.CreateFileMappingW(
                Windows.INVALID_HANDLE_VALUE,
                nativeint 0,
                Windows.PAGE_EXECUTE_READWRITE,
                0u,
                uint32 size,
                nativeint 0)
            if hMap = nativeint 0 then
                failwithf "CreateFileMappingW failed: %d" (Marshal.GetLastWin32Error())
            handle <- hMap

            // Map writable view
            let wPtr = Windows.MapViewOfFile(hMap, Windows.FILE_MAP_WRITE, 0u, 0u, unativeint size)
            if wPtr = nativeint 0 then
                Windows.CloseHandle(hMap) |> ignore
                failwithf "MapViewOfFile (write) failed: %d" (Marshal.GetLastWin32Error())
            writePtr <- wPtr

            // Map executable view
            let xPtr = Windows.MapViewOfFile(hMap, Windows.FILE_MAP_READ ||| Windows.FILE_MAP_EXECUTE, 0u, 0u, unativeint size)
            if xPtr = nativeint 0 then
                Windows.UnmapViewOfFile(wPtr) |> ignore
                Windows.CloseHandle(hMap) |> ignore
                failwithf "MapViewOfFile (exec) failed: %d" (Marshal.GetLastWin32Error())
            execPtr <- xPtr
        else
            // Unix: memfd_create (Linux) or shm_open (macOS) + two mmap calls
            let fd =
                if isLinux then
                    Unix.memfd_create("jit", 0u)
                else
                    // macOS: use shm_open with unique name, then unlink
                    let name = sprintf "/jit_%d_%d" (System.Diagnostics.Process.GetCurrentProcess().Id) (System.DateTime.Now.Ticks)
                    let fd = Unix.shm_open(name, Unix.O_RDWR ||| Unix.O_CREAT ||| Unix.O_EXCL, 0o600)
                    if fd >= 0 then
                        Unix.shm_unlink(name) |> ignore  // Unlink immediately, fd keeps it alive
                    fd

            if fd < 0 then
                failwithf "memfd_create/shm_open failed: %d" (Marshal.GetLastWin32Error())
            handle <- nativeint fd

            // Set size
            if Unix.ftruncate(fd, int64 size) < 0 then
                Unix.close(fd) |> ignore
                failwithf "ftruncate failed: %d" (Marshal.GetLastWin32Error())

            // Map writable view
            let wPtr = Unix.mmap(nativeint 0, unativeint size, Unix.PROT_READ ||| Unix.PROT_WRITE, Unix.MAP_SHARED, fd, 0L)
            if wPtr = nativeint -1 then
                Unix.close(fd) |> ignore
                failwithf "mmap (write) failed: %d" (Marshal.GetLastWin32Error())
            writePtr <- wPtr

            // Map executable view.  If a desired base was supplied, try
            // MAP_FIXED_NOREPLACE first so snapshot loads can keep absolute
            // addresses inside the JIT bytes valid.  If that fails (address
            // taken, kernel too old), fall back to kernel-chosen address.
            let xPtr =
                if isLinux && desiredExecBase <> nativeint 0 then
                    let flags = Unix.MAP_SHARED ||| Unix.MAP_FIXED_NOREPLACE
                    let p = Unix.mmap(desiredExecBase, unativeint size, Unix.PROT_READ ||| Unix.PROT_EXEC, flags, fd, 0L)
                    if p = nativeint -1 || p <> desiredExecBase then
                        // Either the syscall errored or returned a different
                        // address (older kernels treat unknown flags as 0,
                        // giving us a fallback mapping).
                        if p <> nativeint -1 && p <> desiredExecBase then
                            Unix.munmap(p, unativeint size) |> ignore
                        failwithf "MAP_FIXED_NOREPLACE failed at desired base 0x%X" (int64 desiredExecBase)
                    p
                else
                    Unix.mmap(nativeint 0, unativeint size, Unix.PROT_READ ||| Unix.PROT_EXEC, Unix.MAP_SHARED, fd, 0L)
            if xPtr = nativeint -1 then
                Unix.munmap(wPtr, unativeint size) |> ignore
                Unix.close(fd) |> ignore
                failwithf "mmap (exec) failed: %d" (Marshal.GetLastWin32Error())
            execPtr <- xPtr

    /// Alternate constructor without a desired exec base (kernel chooses).
    new(size: int) = new DualMappedRegion(size, nativeint 0)

    /// Pointer for writing code (RW)
    member _.WritePtr = writePtr

    /// Pointer for executing code (RX)
    member _.ExecPtr = execPtr

    member _.Size = size
    member _.Position = position

    /// Write code bytes, return executable address
    member this.Write(code: byte[]) : nativeint =
        if position + code.Length > size then
            failwith "DualMappedRegion overflow"
        let writeAddr = writePtr + nativeint position
        let execAddr = execPtr + nativeint position
        Marshal.Copy(code, 0, writeAddr, code.Length)
        position <- position + code.Length
        execAddr  // Return executable address

    /// Patch bytes at offset (for IC updates, etc.)
    member _.Patch(offset: int, bytes: byte[]) =
        let writeAddr = writePtr + nativeint offset
        Marshal.Copy(bytes, 0, writeAddr, bytes.Length)

    interface IDisposable with
        member _.Dispose() =
            if isWindows then
                if execPtr <> nativeint 0 then Windows.UnmapViewOfFile(execPtr) |> ignore
                if writePtr <> nativeint 0 then Windows.UnmapViewOfFile(writePtr) |> ignore
                if handle <> nativeint 0 then Windows.CloseHandle(handle) |> ignore
            else
                if execPtr <> nativeint 0 && execPtr <> nativeint -1 then
                    Unix.munmap(execPtr, unativeint size) |> ignore
                if writePtr <> nativeint 0 && writePtr <> nativeint -1 then
                    Unix.munmap(writePtr, unativeint size) |> ignore
                if handle <> nativeint 0 then
                    Unix.close(int handle) |> ignore

/// Bump-allocator carved out of a fixed-address mmap'd region.
///
/// Background: the F# CPS pipeline frequently captures the absolute
/// address of a `Marshal.AllocHGlobal(...)` buffer as an `int64` constant
/// in quotations, which the compiler then bakes into compiled-builtin JIT
/// bytes as a `movabs imm64`.  AllocHGlobal addresses are randomized by
/// libc/.NET ASLR, so the snapshot's saved JIT bytes contain stale
/// addresses on reload and crash with SIGSEGV.
///
/// Fix: route every such allocation through this allocator, which carves
/// out a 4 MiB region at a fixed high-canonical virtual address using
/// MAP_FIXED_NOREPLACE.  Falls back to per-call AllocHGlobal if the slot
/// is unavailable (rare; snapshots then won't load, but the process still
/// works).
module StableAlloc =
    [<Literal>]
    let private PreferredBase = 0x500100000000L  // just above heap region at 0x500000000000
    [<Literal>]
    let private RegionSize = 4 * 1024 * 1024  // 4 MiB

    let private mutex = obj()
    let mutable private regionBase : nativeint = nativeint 0
    let mutable private cursor = 0

    let private ensureRegion () =
        if regionBase = nativeint 0 then
            if isLinux then
                let flags = Unix.MAP_PRIVATE ||| Unix.MAP_ANON_FLAG ||| Unix.MAP_FIXED_NOREPLACE
                let p = Unix.mmap(nativeint PreferredBase, unativeint RegionSize, Unix.PROT_READ ||| Unix.PROT_WRITE, flags, -1, 0L)
                if p <> nativeint -1 && p = nativeint PreferredBase then
                    regionBase <- p
                else
                    if p <> nativeint -1 && p <> nativeint PreferredBase then
                        Unix.munmap(p, unativeint RegionSize) |> ignore

    /// Allocate `bytes` from the stable region, 8-byte aligned.  Returns
    /// AllocHGlobal address if the stable region is unavailable.
    let alloc (bytes: int) : nativeint =
        lock mutex (fun () ->
            ensureRegion ()
            let aligned = (bytes + 7) &&& ~~~7
            if regionBase = nativeint 0 || cursor + aligned > RegionSize then
                Marshal.AllocHGlobal(bytes)
            else
                let p = regionBase + nativeint cursor
                cursor <- cursor + aligned
                // Zero out
                for i in 0 .. bytes - 1 do
                    Marshal.WriteByte(p + nativeint i, 0uy)
                p)

    /// Allocate a dedicated buffer at a fixed address. This is for singleton
    /// process-local buffers whose addresses are baked directly into snapshot
    /// JIT code and must not depend on StableAlloc cursor order.
    let allocFixed (preferredBase: int64) (bytes: int) : nativeint =
        lock mutex (fun () ->
            let aligned = (bytes + 4095) &&& ~~~4095
            let mutable p = nativeint 0
            if isLinux then
                let flags = Unix.MAP_PRIVATE ||| Unix.MAP_ANON_FLAG ||| Unix.MAP_FIXED_NOREPLACE
                let mapped = Unix.mmap(nativeint preferredBase, unativeint aligned, Unix.PROT_READ ||| Unix.PROT_WRITE, flags, -1, 0L)
                if mapped <> nativeint -1 && mapped = nativeint preferredBase then
                    p <- mapped
                elif mapped <> nativeint -1 then
                    Unix.munmap(mapped, unativeint aligned) |> ignore
            if p = nativeint 0 then
                p <- Marshal.AllocHGlobal(bytes)
            for i in 0 .. bytes - 1 do
                Marshal.WriteByte(p + nativeint i, 0uy)
            p)
