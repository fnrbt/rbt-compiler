/// Shared memory access for JS→Browser ring buffer IPC
/// Memory layout matches Browser.SharedMemory
module Js.Dom.SharedMemory

open System

/// Ring buffer constants (must match Browser.SharedMemory)
[<Literal>]
let HEADER_SIZE = 64

[<Literal>]
let DEFAULT_RING_SIZE = 64 * 1024

[<Literal>]
let MSG_HEADER_SIZE = 12

/// Message flags
[<Literal>]
let FLAG_NEEDS_RESPONSE = 0x0001us

/// Shared memory region offsets
type SharedMemoryOffsets = {
    /// Base pointer to shared memory
    BasePtr: nativeint
    /// JS → Browser ring header offset from base
    JsToBrowserHeaderOffset: int
    /// JS → Browser ring data offset from base
    JsToBrowserDataOffset: int
    /// Browser → JS ring header offset from base
    BrowserToJsHeaderOffset: int
    /// Browser → JS ring data offset from base
    BrowserToJsDataOffset: int
    /// Ring capacity
    RingCapacity: int
}

/// Initialize offsets for a shared memory region
let createOffsets (basePtr: nativeint) (ringSize: int) : SharedMemoryOffsets =
    {
        BasePtr = basePtr
        JsToBrowserHeaderOffset = 0
        JsToBrowserDataOffset = HEADER_SIZE
        BrowserToJsHeaderOffset = HEADER_SIZE + ringSize
        BrowserToJsDataOffset = HEADER_SIZE * 2 + ringSize
        RingCapacity = ringSize
    }

/// Global shared memory state (set during initialization)
let mutable sharedMemory : SharedMemoryOffsets option = None

/// Sequence number for request/response matching
let mutable private nextSeqNum = 1u

/// Get next sequence number
let getNextSeqNum () =
    let seq = nextSeqNum
    nextSeqNum <- nextSeqNum + 1u
    seq

/// Initialize the shared memory region
let initialize (basePtr: nativeint) (ringSize: int) =
    sharedMemory <- Some (createOffsets basePtr ringSize)
