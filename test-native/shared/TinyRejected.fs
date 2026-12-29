module TinyRejected

// Valid with a heap; --no-heap must reject each variant.
#if INITIALIZER
let state : int64[] = Array.zeroCreate 16

[<System.Runtime.InteropServices.UnmanagedCallersOnly(EntryPoint="allocates")>]
let allocates (n: int64) : int64 =
    state.[int n &&& 15] <- state.[int n &&& 15] + n
    state.[3]
#else
[<System.Runtime.InteropServices.UnmanagedCallersOnly(EntryPoint="allocates")>]
let allocates (n: int64) : int64 =
    let block : int64[] = Array.zeroCreate (int n)
    for i in 0 .. block.Length - 1 do
        block.[i] <- n + int64 i
    block.[block.Length / 2]
#endif
