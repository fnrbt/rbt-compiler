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
    /// O_CREAT / O_EXCL of the running OS (macOS: 0x200 / 0x800).
    let O_CREAT_FLAG = if isMacOS then 0x200 else O_CREAT
    let O_EXCL_FLAG = if isMacOS then 0x800 else O_EXCL

    let MAP_ANON_FLAG = if isMacOS then MAP_ANON else MAP_ANONYMOUS
    /// MAP_NORESERVE of the running OS (Linux 0x4000, macOS 0x40, where it is a no-op).
    let MAP_NORESERVE_FLAG = if isMacOS then 0x40 else 0x4000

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

    /// Map `length` bytes at exactly `address` without replacing an existing
    /// mapping, or return -1. Linux: MAP_FIXED_NOREPLACE. macOS has no such flag:
    /// the address is passed as a hint (honoured when free) and a mapping that
    /// lands elsewhere is unmapped again.
    let mmapAtNoReplace (address: nativeint) (length: unativeint) (prot: int) (flags: int) (fd: int) (offset: int64) : nativeint =
        if isLinux then
            let p = mmap(address, length, prot, flags ||| MAP_FIXED_NOREPLACE, fd, offset)
            if p <> nativeint -1 && p <> address then
                // Kernels before 4.17 ignore the flag and treat the address as a hint.
                munmap(p, length) |> ignore
                nativeint -1
            else p
        else
            let p = mmap(address, length, prot, flags, fd, offset)
            if p <> nativeint -1 && p <> address then
                munmap(p, length) |> ignore
                nativeint -1
            else p

let private isArm64Process = RuntimeInformation.ProcessArchitecture = Architecture.Arm64

/// Bounds of the calling thread's stack (Linux: pthread_getattr_np; macOS:
/// pthread_get_stackaddr_np, which returns the *top*, and pthread_get_stacksize_np).
module ThreadStack =
    [<DllImport("libc", EntryPoint = "pthread_self")>]
    extern nativeint private pthread_self()
    [<DllImport("libc", EntryPoint = "pthread_getattr_np")>]
    extern int private pthread_getattr_np(nativeint thread, nativeint attr)
    [<DllImport("libc", EntryPoint = "pthread_attr_getstack")>]
    extern int private pthread_attr_getstack(nativeint attr, nativeint& stackAddr, unativeint& stackSize)
    [<DllImport("libc", EntryPoint = "pthread_attr_destroy")>]
    extern int private pthread_attr_destroy(nativeint attr)
    [<DllImport("libc", EntryPoint = "pthread_get_stackaddr_np")>]
    extern nativeint private pthread_get_stackaddr_np(nativeint thread)
    [<DllImport("libc", EntryPoint = "pthread_get_stacksize_np")>]
    extern unativeint private pthread_get_stacksize_np(nativeint thread)

    type private CachedBounds () =
        [<System.ThreadStatic; DefaultValue>]
        static val mutable private valid: bool
        [<System.ThreadStatic; DefaultValue>]
        static val mutable private low: int64
        [<System.ThreadStatic; DefaultValue>]
        static val mutable private high: int64
        static member Valid = CachedBounds.valid
        static member Low = CachedBounds.low
        static member High = CachedBounds.high
        static member Set(lo: int64, hi: int64) =
            CachedBounds.low <- lo
            CachedBounds.high <- hi
            CachedBounds.valid <- true

    /// (lowest, highest) address of the calling thread's stack; (0, 0) when unknown.
    let bounds () : int64 * int64 =
        if CachedBounds.Valid then
            (CachedBounds.Low, CachedBounds.High)
        else
            let r =
                if isMacOS then
                    let self = pthread_self ()
                    let top = int64 (pthread_get_stackaddr_np self)
                    let size = int64 (pthread_get_stacksize_np self)
                    if top = 0L || size = 0L then (0L, 0L) else (top - size, top)
                elif isLinux then
                    let attr = Marshal.AllocHGlobal 256
                    try
                        if pthread_getattr_np(pthread_self (), attr) = 0 then
                            let mutable addr = 0n
                            let mutable size = 0un
                            let r =
                                if pthread_attr_getstack(attr, &addr, &size) = 0 then (int64 addr, int64 addr + int64 size)
                                else (0L, 0L)
                            pthread_attr_destroy attr |> ignore
                            r
                        else (0L, 0L)
                    finally Marshal.FreeHGlobal attr
                else (0L, 0L)
            let lo, hi = r
            CachedBounds.Set(lo, hi)
            r

/// Writing code and keeping the instruction cache coherent.
///
/// * x64: plain stores; the I-cache is coherent with data writes.
/// * Linux arm64: code is written through an RW view (or an RWX mapping) and the
///   written range is then cleaned to the point of unification and invalidated
///   from the I-cache (`dc cvau` / `ic ivau`, `flushICache`).
/// * macOS arm64: only MAP_JIT memory can be executable (hardened runtime with
///   com.apple.security.cs.allow-jit; neither a second RX view of shared memory nor
///   a mach_vm_remap alias of MAP_JIT memory may execute, and kernel copies into
///   MAP_JIT pages fail). A MAP_JIT page is writable for a thread only after that
///   thread calls `pthread_jit_write_protect_np(0)`, and while it is, *every* MAP_JIT
///   page is non-executable for that thread, including the code .NET has JIT-compiled.
///   So the toggle cannot be made from managed code (the P/Invoke would return into
///   non-executable code). The toggle, the copy, the toggle back and
///   `sys_icache_invalidate` run inside one native function, `rbt_jit_write`, in a
///   tiny signed dylib embedded below and written to a per-user temp directory on
///   first use. The toggle is per thread: other threads keep executing JIT code
///   (including code being patched) while one thread writes.
module JitWrite =
    /// Executable memory is MAP_JIT and is written only through `copyToCode`.
    let usesMapJit = isMacOS && isArm64Process
    /// Writes to code need an explicit I-cache flush (`flushICache`).
    let needsICacheFlush = isArm64Process

    [<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
    type CopyFn = delegate of nativeint * nativeint * unativeint -> unit

    [<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
    type FlushFn = delegate of nativeint * unativeint -> unit

    /// librbtjitw.dylib (gzip, base64): arm64, ad-hoc (linker) signed, exports
    /// `void rbt_jit_write(uint8_t* dst, const uint8_t* src, size_t n)`. Source:
    ///
    ///     #include <pthread.h>
    ///     #include <stddef.h>
    ///     #include <stdint.h>
    ///     #include <libkern/OSCacheControl.h>
    ///     void rbt_jit_write(uint8_t* dst, const uint8_t* src, size_t n) {
    ///       pthread_jit_write_protect_np(0);
    ///       size_t i = 0;
    ///       while (i < n && ((uintptr_t)(dst + i) & 3)) { dst[i] = src[i]; i++; }
    ///       for (; i + 4 <= n; i += 4) {   /* one 32-bit store per aligned word */
    ///         uint32_t w; __builtin_memcpy(&w, src + i, 4);
    ///         *(volatile uint32_t*)(dst + i) = w;
    ///       }
    ///       for (; i < n; i++) ((volatile uint8_t*)dst)[i] = src[i];
    ///       pthread_jit_write_protect_np(1);
    ///       sys_icache_invalidate(dst, n);
    ///     }
    ///
    /// built with `clang -dynamiclib -O2 -mmacosx-version-min=11.0 -Wl,-dead_strip
    /// -Wl,-x -install_name @rpath/librbtjitw.dylib jitw.c -o librbtjitw.dylib`.
    let private helperDylibGzBase64 =
        String.concat "" [|
            "H4sIAAAAAAACA+3db0wbdRgH8Ofu2loqY93GFKdkbDELcwRQE4XExIKMASNMWCPMf2e7dvZYV2p7DHGLI5kzNBgDOhNe6At94UaZ"
            "b3Au88ViyYwuvtFposk0ZouJgtsSySbJSBg+1/46jltLfKExJt9P+OXud8/dc8/vz8FLvp67erOQSCLm4LaS2zkb0RFyG5foHm6D"
            "HFVV79YuL93Ok7tvF80mLquqHnxZX7zNmq/Enjm6pcW+bM5rowFzV1Xjeq8/njdfuUPkMfXN+ZwiX+GSfGooGI4GYznyeUS+alN/"
            "+fp6I31aJKBqkT09OfJFRb4uU1+m/Ix1GE3naajz1qlP7Gjb6V0y/3mOimjGtLrTz7/Yoy+pM3c+p2k9FdP9Rtmypa6pW3lMgQFL"
            "PQO565Jv1RH2qfH+ff6esBrVY3nzuU19c1130NK+qgZ8us86zsW+e2DpON2WfLnmvymdp7W5bfvWhubsWqYs4xT9F0QySbSsFWIP"
            "lViue2JRnx6qCmv+mF/v1vS+ykA/d2gjj7Ra5DVqdaYW97ShLJWpK8THMjGfRnw4lfn2plKZPXYntyctY8rWtty4v0llvmOre8V7"
            "Pnx017m2+MPbjnWOvvZ6aYvtIcrUkRkbv9W+zvSOa7YHzGsovr8akSuzF1rtxtNVvfGYMRtG29kf14P7KuvFlKRtEnkGxbxsFv1h"
            "Mf+lou+Z5HqW+7DymO08M3Z9hzQ2f0Aemz9MI9cUOfmnIiWvK5TkJel4jOiokwa+/U6hkwmH560EH4/LntpBmWrLOX7IRTO/yORN"
            "OGjVZjvHZY47OO6g2iYjXsRxieMuEZc47uK4i2pDRnw1xyn9fHs6Thwv4ngR1Q5yvGAVjTwurbms8T2/K84kz0HxWHfodKK7/LSL"
            "YwUbaGRKcSWNe5oXFrwh2XV52sgnu4aS3Lav9dRsWUs1TjvNvM/xMs7J39DRi0px8pKyJjl/oJ7HXzc223n2OO+jYt47w27Zc4Pk"
            "9d+nzx2Z83Y+f7CeRv7Y9tlY9dJ7Sm4sLNxNmX1XMsvn94t9cZ+YY/NRFr/zPeJTyv7+tv55UdJ7RuK1lbJ9GwEAAAAAAAAAAAAA"
            "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAPyDusT/WQ44MBcAAAAAAAAAAAAAAAAAAAAA"
            "AAAAAAAAAAAAAAAAAAAA/5VVG6kjffQE+sMBNa73+lW/FgkEY9T+Eg1TjCNqVA/Fgr6A2q3pal9M04NqNNajB3fraiRq3OPke+L9"
            "cVXb7dsdCqpaZL8vrAV8epCDWZIa8+uLGegu46JCo65MOHuUua2UiErsoj7j0fRPRpWl32jpSyKHYjo3lJHl/csPKs9wbpsjmvu5"
            "MMVvKaXFGor5Gr9WLiDZZhRglKBx6xLxFUSTnjKZCv/eCknu7FlY8/MYuN6+Si5E81OicXLDwNDF2YnGhiszx06c8n5V8c6Piast"
            "s/vrxm80dXz50aETE109X0zvSdl+OH9+r7yjy75w8OTBV45cODPUlKg49n+Pf/px25uFxUXhN56P//br5+9t2bT+kacCZ98+3Hbl"
            "TKjmmr31337/u+MXLs21rD51cV1k5unKgg8qbn4y8ao6/dz4rmf2ri/76Vles78AI+EtsGDDAAA=" |]

    let private loadMacHelper () : CopyFn =
        let bytes =
            use input = new IO.MemoryStream(Convert.FromBase64String helperDylibGzBase64)
            use gz = new IO.Compression.GZipStream(input, IO.Compression.CompressionMode.Decompress)
            use out = new IO.MemoryStream()
            gz.CopyTo out
            out.ToArray()
        let hash = Convert.ToHexString(Security.Cryptography.SHA256.HashData bytes).Substring(0, 16).ToLowerInvariant()
        let dir = IO.Path.Combine(IO.Path.GetTempPath(), "rbt-jitw-" + hash)
        IO.Directory.CreateDirectory dir |> ignore
        let path = IO.Path.Combine(dir, "librbtjitw.dylib")
        let current = try (if IO.File.Exists path then IO.File.ReadAllBytes path else null) with _ -> null
        if isNull current || not (ReadOnlySpan(current).SequenceEqual(ReadOnlySpan bytes)) then
            // Never rewrite a file in place (a process that has it mapped would be
            // killed for an invalid code signature): write a new file, rename over.
            let tmp = sprintf "%s.%d.tmp" path Environment.ProcessId
            IO.File.WriteAllBytes(tmp, bytes)
            IO.File.Move(tmp, path, true)
        let lib = NativeLibrary.Load path
        Marshal.GetDelegateForFunctionPointer<CopyFn>(NativeLibrary.GetExport(lib, "rbt_jit_write"))

    /// Linux arm64 I-cache maintenance for [x0, x0+x1) (A64, AAPCS64):
    ///   mrs x3, ctr_el0; ubfx x4, x3, #16, #4; mov x5, #4; lsl x4, x5, x4   (D line)
    ///   and x6, x3, #15; lsl x6, x5, x6                                      (I line)
    ///   add x1, x0, x1; sub x7, x4, #1; bic x2, x0, x7
    ///   1: dc cvau, x2; add x2, x2, x4; cmp x2, x1; b.lo 1b; dsb ish
    ///   sub x7, x6, #1; bic x2, x0, x7
    ///   2: ic ivau, x2; add x2, x2, x6; cmp x2, x1; b.lo 2b; dsb ish; isb; ret
    /// (encodings checked with clang). It lives in its own RX page; the kernel makes
    /// a freshly mapped executable page coherent on first execution.
    let private linuxFlushWords =
        [| 0xd53b0023u; 0xd3504c64u; 0xd2800085u; 0x9ac420a4u; 0x92400c66u; 0x9ac620a6u
           0x8b010001u; 0xd1000487u; 0x8a270002u; 0xd50b7b22u; 0x8b040042u; 0xeb01005fu
           0x54ffffa3u; 0xd5033b9fu; 0xd10004c7u; 0x8a270002u; 0xd50b7522u; 0x8b060042u
           0xeb01005fu; 0x54ffffa3u; 0xd5033b9fu; 0xd5033fdfu; 0xd65f03c0u |]

    let private loadLinuxFlush () : FlushFn =
        let size = 4096
        let p = Unix.mmap(nativeint 0, unativeint size, Unix.PROT_READ ||| Unix.PROT_WRITE, Unix.MAP_PRIVATE ||| Unix.MAP_ANON_FLAG, -1, 0L)
        if p = nativeint -1 then failwithf "mmap (icache flush stub) failed: %d" (Marshal.GetLastWin32Error())
        linuxFlushWords |> Array.iteri (fun i w -> Marshal.WriteInt32(p + nativeint (i * 4), int w))
        if Unix.mprotect(p, unativeint size, Unix.PROT_READ ||| Unix.PROT_EXEC) <> 0 then
            failwithf "mprotect (icache flush stub) failed: %d" (Marshal.GetLastWin32Error())
        Marshal.GetDelegateForFunctionPointer<FlushFn>(p)

    let private macCopy = lazy (loadMacHelper ())
    let private linuxFlush = lazy (loadLinuxFlush ())

    /// Make `length` bytes of code at `execAddr` (already written) visible to
    /// instruction fetch on every core. No-op on x64 and on macOS (whose writes go
    /// through `copyToCode`, which flushes).
    let flushICache (execAddr: nativeint) (length: int) =
        if needsICacheFlush && length > 0 && not usesMapJit then
            if isLinux then linuxFlush.Force().Invoke(execAddr, unativeint length)

    /// Copy `length` bytes of `src` from `srcOffset` into code memory at `dest`.
    /// macOS arm64: through `rbt_jit_write` (MAP_JIT toggle + I-cache invalidate).
    /// Elsewhere `dest` must be writable; the I-cache is flushed for it.
    let copyToCode (src: byte[]) (srcOffset: int) (dest: nativeint) (length: int) =
        if length > 0 then
            if srcOffset < 0 || length < 0 || srcOffset + length > src.Length then
                invalidArg "length" (sprintf "copyToCode: [%d, +%d) outside a %d-byte source" srcOffset length src.Length)
            if usesMapJit then
                let h = GCHandle.Alloc(src, GCHandleType.Pinned)
                try macCopy.Force().Invoke(dest, h.AddrOfPinnedObject() + nativeint srcOffset, unativeint length)
                finally h.Free()
            else
                Marshal.Copy(src, srcOffset, dest, length)
                flushICache dest length

/// Allocate executable memory (RWX; macOS arm64: MAP_JIT, written via JitWrite)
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
        let flags = Unix.MAP_PRIVATE ||| Unix.MAP_ANON_FLAG ||| (if JitWrite.usesMapJit then Unix.MAP_JIT else 0)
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

/// Copy code to executable memory
let copyCode (code: byte[]) (dest: nativeint) =
    JitWrite.copyToCode code 0 dest code.Length

/// Code start alignment: AArch64 instructions are 4-byte words, and code may embed
/// 8-byte literals aligned relative to its start, so blocks start 16-aligned there.
let codeAlignment () = if isArm64Process then 16 else 1

/// Executable code region
type ExecutableRegion(size: int) =
    let ptr = allocateExecutable size
    let mutable position = 0

    member _.Pointer = ptr
    member _.Size = size
    member _.Position = position

    /// Write code and return its address
    member this.Write(code: byte[]) : nativeint =
        let a = codeAlignment ()
        let start = (position + a - 1) &&& ~~~(a - 1)
        if start + code.Length > size then
            failwith "ExecutableRegion overflow"
        let addr = ptr + nativeint start
        copyCode code addr
        position <- start + code.Length
        addr

    /// Get function pointer at offset
    member _.GetFunctionPointer(offset: int) : nativeint =
        ptr + nativeint offset

    interface IDisposable with
        member _.Dispose() = freeExecutable ptr size

// ============================================================================
// Dual-mapped region for W^X compliance
// Two views of same physical memory: one RW (write), one RX (execute)
// ============================================================================

/// A dual-mapped (RW + RX) memory region: write through the RW view, execute
/// from the RX view.
///
/// macOS arm64 cannot execute a second view of shared memory, so there the region
/// is a single MAP_JIT mapping and `WritePtr = ExecPtr`; NEVER store to `WritePtr`
/// directly (it faults): write with `Write`/`WriteSlice`/`WriteAt`/`Patch`, which
/// also keep the I-cache coherent on arm64.
///
/// `desiredExecBase` is an optional preferred virtual address for specialized
/// callers that still require fixed executable placement. Runtime snapshots are
/// no longer supposed to rely on this; they relocate embedded JIT references and
/// let the kernel choose a free executable address.
type DualMappedRegion(size: int, desiredExecBase: nativeint) =
    let mutable writePtr = nativeint 0
    let mutable execPtr = nativeint 0
    let mutable handle = nativeint 0  // Windows: file mapping handle; Unix: fd
    let mutable position = 0
    let singleMapJit = JitWrite.usesMapJit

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
        elif singleMapJit then
            // macOS arm64: one MAP_JIT mapping (RWX, per-thread W^X via JitWrite).
            let prot = Unix.PROT_READ ||| Unix.PROT_WRITE ||| Unix.PROT_EXEC
            let flags = Unix.MAP_PRIVATE ||| Unix.MAP_ANON_FLAG ||| Unix.MAP_JIT
            let p =
                if desiredExecBase <> nativeint 0 then
                    let p = Unix.mmapAtNoReplace desiredExecBase (unativeint size) prot flags -1 0L
                    if p = nativeint -1 then
                        failwithf "MAP_JIT mapping at desired base 0x%X failed" (int64 desiredExecBase)
                    p
                else Unix.mmap(nativeint 0, unativeint size, prot, flags, -1, 0L)
            if p = nativeint -1 then
                failwithf "mmap (MAP_JIT, %d bytes) failed: %d" size (Marshal.GetLastWin32Error())
            writePtr <- p
            execPtr <- p
        else
            // Unix: memfd_create (Linux) or shm_open (macOS) + two mmap calls
            let fd =
                if isLinux then
                    Unix.memfd_create("jit", 0u)
                else
                    // macOS: shm_open with a unique short name (<= 31 chars), then unlink
                    let name = sprintf "/rbtjit.%d.%x" Environment.ProcessId (DateTime.Now.Ticks &&& 0xFFFFFFFFL)
                    let fd = Unix.shm_open(name, Unix.O_RDWR ||| Unix.O_CREAT_FLAG ||| Unix.O_EXCL_FLAG, 0o600)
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

            // Map executable view. If a desired base was supplied, require it;
            // ordinary relocatable JIT/snapshot loads pass zero and let the
            // kernel choose a free address.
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
                        Unix.munmap(wPtr, unativeint size) |> ignore
                        Unix.close(fd) |> ignore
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

    /// Pointer for writing code (RW). macOS arm64: equals ExecPtr and must not be
    /// stored to directly; use the write members.
    member _.WritePtr = writePtr

    /// Pointer for executing code (RX)
    member _.ExecPtr = execPtr

    member _.Size = size
    member _.Position = position

    /// Reserve `length` bytes at the next code-aligned offset (AArch64: 16) and
    /// return that offset. The bytes are written later with `WriteAt`. Not
    /// thread-safe (callers serialize, as for `Write`).
    member _.Reserve(length: int) : int =
        let a = codeAlignment ()
        let start = (position + a - 1) &&& ~~~(a - 1)
        if start + length > size then
            failwith "DualMappedRegion overflow"
        position <- start + length
        start

    /// Write `length` bytes of `code` from `srcOffset` at region offset `offset`
    /// (RW view, or JitWrite on macOS), keeping the I-cache coherent.
    member _.WriteAt(offset: int, code: byte[], srcOffset: int, length: int) =
        if offset < 0 || offset + length > size then
            failwithf "DualMappedRegion write [%d, +%d) outside the %d-byte region" offset length size
        if singleMapJit then
            JitWrite.copyToCode code srcOffset (execPtr + nativeint offset) length
        elif JitWrite.needsICacheFlush && (offset &&& 3) = 0 && (length &&& 3) = 0 then
            let mutable i = 0
            while i < length do
                Marshal.WriteInt32(writePtr + nativeint (offset + i), BitConverter.ToInt32(code, srcOffset + i))
                i <- i + 4
            JitWrite.flushICache (execPtr + nativeint offset) length
        else
            Marshal.Copy(code, srcOffset, writePtr + nativeint offset, length)
            JitWrite.flushICache (execPtr + nativeint offset) length

    /// Write code bytes, return executable address
    member this.Write(code: byte[]) : nativeint =
        this.WriteSlice(code, code.Length)

    /// Write the first `length` bytes of `code`, return executable address
    member this.WriteSlice(code: byte[], length: int) : nativeint =
        let start = this.Reserve length
        this.WriteAt(start, code, 0, length)
        execPtr + nativeint start  // Return executable address

    /// Patch bytes at offset (for IC updates, etc.)
    member this.Patch(offset: int, bytes: byte[]) =
        this.WriteAt(offset, bytes, 0, bytes.Length)

    /// Patch a 32-bit little-endian integer directly at offset.
    member this.PatchInt32(offset: int, value: int32) =
        this.WriteAt(offset, BitConverter.GetBytes value, 0, 4)

    interface IDisposable with
        member _.Dispose() =
            if isWindows then
                if execPtr <> nativeint 0 then Windows.UnmapViewOfFile(execPtr) |> ignore
                if writePtr <> nativeint 0 then Windows.UnmapViewOfFile(writePtr) |> ignore
                if handle <> nativeint 0 then Windows.CloseHandle(handle) |> ignore
            elif singleMapJit then
                if execPtr <> nativeint 0 && execPtr <> nativeint -1 then
                    Unix.munmap(execPtr, unativeint size) |> ignore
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
/// MAP_FIXED_NOREPLACE (macOS: an address hint that must be honoured).  On
/// Linux and macOS a region that cannot be placed at its address is a fatal
/// error: code embeds these addresses (snapshot code, and the fixed cells below
/// directly), and a buffer anywhere else would be corrupted by it (there is no
/// relocation for data addresses). Windows has no fixed placement here; it gets
/// ordinary allocations and cannot use snapshots that embed them.
module StableAlloc =
    [<Literal>]
    let private PreferredBase = 0x500100000000L  // just above heap region at 0x500000000000
    [<Literal>]
    let private RegionSize = 4 * 1024 * 1024  // 4 MiB

    // Fixed single-page cells inside the region's range (the region is no longer
    // mapped as one block). Code embeds these addresses; `alloc`'s addresses
    // depended on the order of the calls, i.e. on module initialization order.
    [<Literal>]
    let TypeErrorDiagAddress = 0x500100000000L
    [<Literal>]
    let TypeErrorDiagCountAddress = 0x500100010000L
    [<Literal>]
    let TypeErrorAbortCountAddress = 0x500100011000L
    [<Literal>]
    let IcAbortFallthroughCountAddress = 0x500100012000L
    [<Literal>]
    let ThrowWithUnwindCountAddress = 0x500100013000L
    [<Literal>]
    let FuncTableActivationCountAddress = 0x500100014000L
    [<Literal>]
    let LazyCompileCounterAddress = 0x500100015000L

    let private mutex = obj()
    /// Pages mapped by `allocFixed` and the cells handed out (large-page systems).
    let private mappedPages = System.Collections.Generic.HashSet<int64>()
    let private fixedCells = ResizeArray<int64 * int64>()
    let mutable private regionBase : nativeint = nativeint 0
    let mutable private cursor = 0

    /// Map `bytes` (page-rounded) read-write at exactly `address`, or fail.
    let private mapFixedOrFail (what: string) (address: int64) (bytes: int) : nativeint =
        let flags = Unix.MAP_PRIVATE ||| Unix.MAP_ANON_FLAG
        let mapped = Unix.mmapAtNoReplace (nativeint address) (unativeint bytes) (Unix.PROT_READ ||| Unix.PROT_WRITE) flags -1 0L
        if mapped = nativeint address then
            mapped
        else
            let errno = Marshal.GetLastWin32Error()
            failwithf
                "FATAL: %s: cannot map %d bytes at the fixed address 0x%X (mmap returned 0x%X, errno %d). Compiled code embeds this address; a buffer elsewhere would be corrupted by it."
                what bytes address (int64 mapped) errno

    let private ensureRegion () =
        if regionBase = nativeint 0 && (isLinux || isMacOS) then
            regionBase <- mapFixedOrFail "StableAlloc region" PreferredBase RegionSize

    /// Allocate `bytes` from the stable region, 8-byte aligned. The address
    /// depends on the order of the calls (module initialization order), so a
    /// buffer whose address code embeds must use `allocFixed` instead.
    let alloc (bytes: int) : nativeint =
        lock mutex (fun () ->
            ensureRegion ()
            let aligned = (bytes + 7) &&& ~~~7
            if regionBase = nativeint 0 then
                Marshal.AllocHGlobal(bytes)
            elif cursor + aligned > RegionSize then
                failwithf "FATAL: StableAlloc region (%d bytes at 0x%X) exhausted by a request of %d bytes" RegionSize PreferredBase bytes
            else
                let p = regionBase + nativeint cursor
                cursor <- cursor + aligned
                // Zero out
                for i in 0 .. bytes - 1 do
                    Marshal.WriteByte(p + nativeint i, 0uy)
                p)

    /// Allocate a dedicated buffer at a fixed address. This is for singleton
    /// process-local buffers whose addresses are baked directly into snapshot
    /// JIT code and must not depend on StableAlloc cursor order. Fails (Linux)
    /// when the address is taken.
    let allocFixed (preferredBase: int64) (bytes: int) : nativeint =
        lock mutex (fun () ->
            let aligned = (bytes + 4095) &&& ~~~4095
            // A fresh anonymous mapping (MAP_FIXED_NOREPLACE: never one that was there) is zero
            // and commits pages on use. Writing zeros a byte at a time cost 0.4 s at every start
            // and committed every page: the DOM ring alone is 128 MiB.
            if isLinux && Environment.SystemPageSize <= 4096 then mapFixedOrFail "StableAlloc.allocFixed" preferredBase aligned
            elif isLinux || isMacOS then
                // Pages larger than 4 KiB (macOS arm64: 16 KiB): several fixed cells
                // share a page. Map each page of the range once; cells must not overlap.
                let pageSize = int64 Environment.SystemPageSize
                let first = preferredBase &&& ~~~(pageSize - 1L)
                let last = (preferredBase + int64 aligned + pageSize - 1L) &&& ~~~(pageSize - 1L)
                for (lo, hi) in fixedCells do
                    if preferredBase < hi && lo < preferredBase + int64 bytes then
                        failwithf "FATAL: StableAlloc.allocFixed: [0x%X, +%d) overlaps the fixed cell [0x%X, 0x%X)" preferredBase bytes lo hi
                let mutable page = first
                while page < last do
                    if not (mappedPages.Contains page) then
                        mapFixedOrFail "StableAlloc.allocFixed" page (int pageSize) |> ignore
                        mappedPages.Add page |> ignore
                    page <- page + pageSize
                fixedCells.Add((preferredBase, preferredBase + int64 bytes))
                nativeint preferredBase
            else
                let p = Marshal.AllocHGlobal(bytes)
                Marshal.Copy(Array.zeroCreate<byte> bytes, 0, p, bytes)
                p)

/// Create a callable delegate from native code
let inline createDelegate<'TDelegate when 'TDelegate :> Delegate> (ptr: nativeint) : 'TDelegate =
    Marshal.GetDelegateForFunctionPointer<'TDelegate>(ptr)

/// The import table of compiled code: one 8-byte slot per process-local call
/// target (a libm export, a managed delegate's entry point, ...), in a data page
/// at a fixed address. Code calls such a target as `mov rax, [slot]; call rax`
/// (REX.W A1 moffs64, then FF D0), so its bytes hold the slot's address, which is
/// the same in every process, never the target's, which is not. The loader of a
/// snapshot restores the key -> slot assignment and fills each slot with the
/// current process's address; a managed callback's slot is filled when the
/// callback is registered.
module ImportSlots =
    [<Literal>]
    let TableBase = 0x530000400000L  // above the exec-interval table (0x530000100000, 1 MiB)
    [<Literal>]
    let Capacity = 8192

    let private mutex = obj()
    let mutable private table : nativeint = nativeint 0
    let private slotByKey = System.Collections.Generic.Dictionary<string, int>(StringComparer.Ordinal)
    let private keyBySlot = System.Collections.Generic.List<string>()

    let private ensureTable () =
        if table = nativeint 0 then
            table <- StableAlloc.allocFixed TableBase (Capacity * 8)

    let private slotAddr (index: int) = int64 table + int64 (index * 8)

    /// The slot of `key`, allocated on first use (value 0 until set).
    let slotAddress (key: string) : int64 =
        lock mutex (fun () ->
            ensureTable ()
            match slotByKey.TryGetValue key with
            | true, index -> slotAddr index
            | _ ->
                let index = keyBySlot.Count
                if index >= Capacity then
                    failwithf "FATAL: import table full (%d slots) at key %s" Capacity key
                slotByKey.[key] <- index
                keyBySlot.Add key
                slotAddr index)

    /// Write the current process's target address into the slot of `key`.
    let set (key: string) (target: int64) =
        let addr = slotAddress key
        Marshal.WriteInt64(nativeint addr, target)

    /// Allocate the slot of `key`, store `target` in it and return the slot address.
    let bind (key: string) (target: int64) : int64 =
        set key target
        slotAddress key

    let get (key: string) : int64 =
        Marshal.ReadInt64(nativeint (slotAddress key))

    let tryFind (key: string) : int64 option =
        lock mutex (fun () ->
            match slotByKey.TryGetValue key with
            | true, index -> Some(slotAddr index)
            | _ -> None)

    /// (key, slot index) in slot order, for a snapshot.
    let entries () : (string * int)[] =
        lock mutex (fun () -> keyBySlot |> Seq.mapi (fun i k -> k, i) |> Seq.toArray)

    /// Re-create a snapshot's slot assignment in this process. Slots this process
    /// already has must agree with it (same key at the same index); anything else is
    /// an error, since the snapshot's code would read another target's slot.
    let restore (saved: (string * int)[]) =
        lock mutex (fun () ->
            ensureTable ()
            for (key, index) in saved |> Array.sortBy snd do
                match slotByKey.TryGetValue key with
                | true, existing when existing = index -> ()
                | true, existing ->
                    failwithf "import slot of %s is %d in this process but %d in the snapshot" key existing index
                | _ ->
                    if index < keyBySlot.Count then
                        failwithf "import slot %d is %s in this process but %s in the snapshot" index keyBySlot.[index] key
                    if index <> keyBySlot.Count then
                        failwithf "import slots of the snapshot are not dense at %d (%s)" index key
                    if index >= Capacity then
                        failwithf "import table full (%d slots) at key %s" Capacity key
                    slotByKey.[key] <- index
                    keyBySlot.Add key)

