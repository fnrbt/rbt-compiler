/// DOM builtins for document.*, element.*, etc.
/// These are the JS-callable functions that use the ring buffer intrinsics
module Js.Dom.DomBuiltins

open System
open System.Runtime.InteropServices
open System.Threading
open Js.Value.Tagged
open Js.Object.JsObject
open Js.Runtime.Heap
open Js.Runtime.Builtins
open Js.Dom.SharedMemory

/// Message types (must match Browser.DomBridge.MsgType)
module MsgType =
    [<Literal>]
    let CreateElement = 0x01us
    [<Literal>]
    let CreateTextNode = 0x02us
    [<Literal>]
    let AppendChild = 0x03us
    [<Literal>]
    let RemoveChild = 0x04us
    [<Literal>]
    let SetAttribute = 0x05us
    [<Literal>]
    let SetTextContent = 0x06us
    [<Literal>]
    let GetElementById = 0x10us
    [<Literal>]
    let QuerySelector = 0x11us
    [<Literal>]
    let GetBoundingRect = 0x12us
    [<Literal>]
    let AddEventListener = 0x20us

/// Event types (must match Browser.DomBridge.EventType)
module EventType =
    [<Literal>]
    let QueryResponse = 0x01us
    [<Literal>]
    let MouseEvent = 0x10us
    [<Literal>]
    let KeyboardEvent = 0x11us
    [<Literal>]
    let FocusEvent = 0x12us

/// Builtin IDs for DOM operations
module DomBuiltinId =
    [<Literal>]
    let DocCreateElement = 100
    [<Literal>]
    let DocCreateTextNode = 101
    [<Literal>]
    let DocGetElementById = 102
    [<Literal>]
    let DocQuerySelector = 103
    [<Literal>]
    let DocBody = 104
    [<Literal>]
    let ElemAppendChild = 110
    [<Literal>]
    let ElemRemoveChild = 111
    [<Literal>]
    let ElemSetAttribute = 112
    [<Literal>]
    let ElemGetAttribute = 113
    [<Literal>]
    let ElemSetTextContent = 114
    [<Literal>]
    let ElemAddEventListener = 115
    [<Literal>]
    let ElemGetBoundingClientRect = 116

/// Write bytes to the JS→Browser ring buffer
let private writeToRing (data: byte[]) : bool =
    match sharedMemory with
    | None -> false
    | Some mem ->
        let basePtr = mem.BasePtr
        let headerPtr = basePtr + nativeint mem.JsToBrowserHeaderOffset
        let dataPtr = basePtr + nativeint mem.JsToBrowserDataOffset
        let capacity = int64 mem.RingCapacity

        // Read head and tail with memory barrier
        Thread.MemoryBarrier()
        let head = Marshal.ReadInt64(headerPtr)
        let tail = Marshal.ReadInt64(headerPtr + 8n)
        let mask = capacity - 1L

        // Check available space
        let available = int ((capacity - 1L) - ((head - tail) &&& mask))
        if data.Length > available then
            false
        else
            // Write data (handle wrap-around)
            let writePos = int (head &&& mask)
            let firstPart = min data.Length (int capacity - writePos)
            Marshal.Copy(data, 0, dataPtr + nativeint writePos, firstPart)
            if firstPart < data.Length then
                Marshal.Copy(data, firstPart, dataPtr, data.Length - firstPart)

            // Update head with memory barrier
            Marshal.WriteInt64(headerPtr, head + int64 data.Length)
            Thread.MemoryBarrier()
            true

/// Read bytes from the Browser→JS ring buffer
let private readFromRing (len: int) : byte[] option =
    match sharedMemory with
    | None -> None
    | Some mem ->
        let basePtr = mem.BasePtr
        let headerPtr = basePtr + nativeint mem.BrowserToJsHeaderOffset
        let dataPtr = basePtr + nativeint mem.BrowserToJsDataOffset
        let capacity = int64 mem.RingCapacity

        // Read head and tail with memory barrier
        Thread.MemoryBarrier()
        let head = Marshal.ReadInt64(headerPtr)
        let tail = Marshal.ReadInt64(headerPtr + 8n)
        let mask = capacity - 1L

        // Check readable bytes
        let readable = int ((head - tail) &&& mask)
        if len > readable then
            None
        else
            // Read data (handle wrap-around)
            let data = Array.zeroCreate<byte> len
            let readPos = int (tail &&& mask)
            let firstPart = min len (int capacity - readPos)
            Marshal.Copy(dataPtr + nativeint readPos, data, 0, firstPart)
            if firstPart < len then
                Marshal.Copy(dataPtr, data, firstPart, len - firstPart)

            // Update tail with memory barrier
            Marshal.WriteInt64(headerPtr + 8n, tail + int64 len)
            Thread.MemoryBarrier()
            Some data

/// Build a message with header
let private buildMessage (msgType: uint16) (needsResponse: bool) (seqNum: uint32) (payload: byte[]) : byte[] =
    let result = Array.zeroCreate<byte> (MSG_HEADER_SIZE + payload.Length)
    // Header: [msgType:2][flags:2][seqNum:4][payloadLen:4]
    result.[0] <- byte msgType
    result.[1] <- byte (msgType >>> 8)
    let flags = if needsResponse then FLAG_NEEDS_RESPONSE else 0us
    result.[2] <- byte flags
    result.[3] <- byte (flags >>> 8)
    result.[4] <- byte seqNum
    result.[5] <- byte (seqNum >>> 8)
    result.[6] <- byte (seqNum >>> 16)
    result.[7] <- byte (seqNum >>> 24)
    let plen = uint32 payload.Length
    result.[8] <- byte plen
    result.[9] <- byte (plen >>> 8)
    result.[10] <- byte (plen >>> 16)
    result.[11] <- byte (plen >>> 24)
    if payload.Length > 0 then
        Array.Copy(payload, 0, result, MSG_HEADER_SIZE, payload.Length)
    result

/// Write a length-prefixed UTF-8 string
let private writeStringToPayload (str: string) : byte[] =
    let strBytes = Text.Encoding.UTF8.GetBytes(str)
    let result = Array.zeroCreate<byte> (2 + strBytes.Length)
    result.[0] <- byte strBytes.Length
    result.[1] <- byte (strBytes.Length >>> 8)
    Array.Copy(strBytes, 0, result, 2, strBytes.Length)
    result

/// Wait for a response with the given sequence number
let private waitForResponse (seqNum: uint32) (timeoutMs: int) : byte[] option =
    let deadline = DateTime.UtcNow.AddMilliseconds(float timeoutMs)

    let rec poll () =
        if DateTime.UtcNow > deadline then
            None
        else
            match sharedMemory with
            | None -> None
            | Some mem ->
                let basePtr = mem.BasePtr
                let headerPtr = basePtr + nativeint mem.BrowserToJsHeaderOffset

                Thread.MemoryBarrier()
                let head = Marshal.ReadInt64(headerPtr)
                let tail = Marshal.ReadInt64(headerPtr + 8n)
                let readable = int ((head - tail) &&& (int64 mem.RingCapacity - 1L))

                if readable >= MSG_HEADER_SIZE then
                    // Peek at header to check seqNum
                    match readFromRing MSG_HEADER_SIZE with
                    | Some headerBytes ->
                        let respSeqNum = BitConverter.ToUInt32(headerBytes, 4)
                        let payloadLen = int (BitConverter.ToUInt32(headerBytes, 8))

                        if respSeqNum = seqNum then
                            // This is our response, read payload
                            if payloadLen > 0 then
                                readFromRing payloadLen
                            else
                                Some [||]
                        else
                            // Not our response, skip it
                            readFromRing payloadLen |> ignore
                            poll ()
                    | None ->
                        Thread.Sleep(1)
                        poll ()
                else
                    Thread.Sleep(1)
                    poll ()

    poll ()

/// document.createElement(tagName) -> Element
let createElement (tagName: string) : JsValue =
    let seqNum = getNextSeqNum()
    let payload = writeStringToPayload tagName
    let msg = buildMessage MsgType.CreateElement true seqNum payload

    if writeToRing msg then
        match waitForResponse seqNum 1000 with
        | Some response when response.Length >= 4 ->
            // Response: [status:2][handle:4]
            let status = BitConverter.ToUInt16(response, 0)
            if status = 0us then
                let handle = BitConverter.ToInt32(response, 2)
                // Create a JS object representing the element
                let elem = allocObject()
                setProperty elem "__nodeHandle" (ofInt32 handle) |> ignore
                setProperty elem "tagName" (allocStringValue tagName) |> ignore
                ofObject elem
            else
                Undefined
        | _ -> Undefined
    else
        Undefined

/// document.createTextNode(text) -> TextNode
let createTextNode (text: string) : JsValue =
    let seqNum = getNextSeqNum()
    let payload = writeStringToPayload text
    let msg = buildMessage MsgType.CreateTextNode true seqNum payload

    if writeToRing msg then
        match waitForResponse seqNum 1000 with
        | Some response when response.Length >= 4 ->
            let status = BitConverter.ToUInt16(response, 0)
            if status = 0us then
                let handle = BitConverter.ToInt32(response, 2)
                let node = allocObject()
                setProperty node "__nodeHandle" (ofInt32 handle) |> ignore
                setProperty node "nodeType" (ofInt32 3) |> ignore  // TEXT_NODE
                ofObject node
            else
                Undefined
        | _ -> Undefined
    else
        Undefined

/// element.appendChild(child) -> child
let appendChild (parent: JsValue) (child: JsValue) : JsValue =
    if parent.IsObject && child.IsObject then
        let parentHandle = getProperty (parent.ToPointer()) "__nodeHandle"
        let childHandle = getProperty (child.ToPointer()) "__nodeHandle"

        if parentHandle.IsInt32 && childHandle.IsInt32 then
            let payload = Array.zeroCreate<byte> 8
            let ph = parentHandle.ToInt32()
            let ch = childHandle.ToInt32()
            payload.[0] <- byte ph
            payload.[1] <- byte (ph >>> 8)
            payload.[2] <- byte (ph >>> 16)
            payload.[3] <- byte (ph >>> 24)
            payload.[4] <- byte ch
            payload.[5] <- byte (ch >>> 8)
            payload.[6] <- byte (ch >>> 16)
            payload.[7] <- byte (ch >>> 24)

            let msg = buildMessage MsgType.AppendChild false 0u payload
            if writeToRing msg then
                child
            else
                Undefined
        else
            Undefined
    else
        Undefined

/// element.setAttribute(name, value)
let setAttribute (elem: JsValue) (name: string) (value: string) : JsValue =
    if elem.IsObject then
        let handleProp = getProperty (elem.ToPointer()) "__nodeHandle"
        if handleProp.IsInt32 then
            let handle = handleProp.ToInt32()
            let nameBytes = writeStringToPayload name
            let valueBytes = writeStringToPayload value
            let payload = Array.zeroCreate<byte> (4 + nameBytes.Length + valueBytes.Length)
            payload.[0] <- byte handle
            payload.[1] <- byte (handle >>> 8)
            payload.[2] <- byte (handle >>> 16)
            payload.[3] <- byte (handle >>> 24)
            Array.Copy(nameBytes, 0, payload, 4, nameBytes.Length)
            Array.Copy(valueBytes, 0, payload, 4 + nameBytes.Length, valueBytes.Length)

            let msg = buildMessage MsgType.SetAttribute false 0u payload
            writeToRing msg |> ignore
            Undefined
        else
            Undefined
    else
        Undefined

/// document.getElementById(id) -> Element | null
let getElementById (id: string) : JsValue =
    let seqNum = getNextSeqNum()
    let payload = writeStringToPayload id
    let msg = buildMessage MsgType.GetElementById true seqNum payload

    if writeToRing msg then
        match waitForResponse seqNum 1000 with
        | Some response when response.Length >= 4 ->
            let status = BitConverter.ToUInt16(response, 0)
            if status = 0us then
                let handle = BitConverter.ToInt32(response, 2)
                if handle = 0 then
                    Null
                else
                    let elem = allocObject()
                    setProperty elem "__nodeHandle" (ofInt32 handle) |> ignore
                    ofObject elem
            else
                Null
        | _ -> Null
    else
        Null

/// Dispatch a DOM builtin call
let dispatch (builtinId: int) (args: JsValue[]) : JsValue =
    match builtinId with
    | DomBuiltinId.DocCreateElement when args.Length >= 1 ->
        if args.[0].IsString then
            let tagName = valueToString args.[0]
            createElement tagName
        else
            Undefined

    | DomBuiltinId.DocCreateTextNode when args.Length >= 1 ->
        if args.[0].IsString then
            let text = valueToString args.[0]
            createTextNode text
        else
            Undefined

    | DomBuiltinId.DocGetElementById when args.Length >= 1 ->
        if args.[0].IsString then
            let id = valueToString args.[0]
            getElementById id
        else
            Null

    | DomBuiltinId.ElemAppendChild when args.Length >= 2 ->
        appendChild args.[0] args.[1]

    | DomBuiltinId.ElemSetAttribute when args.Length >= 3 ->
        if args.[1].IsString && args.[2].IsString then
            let name = valueToString args.[1]
            let value = valueToString args.[2]
            setAttribute args.[0] name value
        else
            Undefined

    | _ ->
        Undefined
