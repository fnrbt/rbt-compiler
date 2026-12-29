module Shared

type NativeExportAttribute(name: string, abi: string) =
    inherit System.Attribute()

type NativeCallableAttribute() =
    inherit System.Attribute()

type CompilerIntrinsicAttribute(name: string) =
    inherit System.Attribute()

[<CompilerIntrinsic("nativeFunctionPointer")>]
let nativeFunctionPointer (fn: 'T) : nativeint = failwith "intrinsic"

let state : int[] = Array.zeroCreate 16

[<System.Runtime.InteropServices.UnmanagedCallersOnly(EntryPoint="add")>]
let managedAdd (a: int) (b: int) : int = a + b

// Distinct weights, so any swapped or misplaced argument changes the result.
let weigh (i1: int) (d1: float) (i2: int) (d2: float) (i3: int) (d3: float)
          (i4: int) (d4: float) (i5: int) (d5: float) (i6: int) (d6: float)
          (i7: int) (d7: float) (i8: int) (d8: float) (d9: float) (d10: float) : float =
    float i1 * 1.0 + d1 * 2.0 + float i2 * 3.0 + d2 * 4.0 + float i3 * 5.0 + d3 * 6.0
    + float i4 * 7.0 + d4 * 8.0 + float i5 * 9.0 + d5 * 10.0 + float i6 * 11.0 + d6 * 12.0
    + float i7 * 13.0 + d7 * 14.0 + float i8 * 15.0 + d8 * 16.0 + d9 * 17.0 + d10 * 18.0

[<System.Runtime.InteropServices.UnmanagedCallersOnly(EntryPoint="mixed")>]
let managedMixed (i1: int) (d1: float) (i2: int) (d2: float) (i3: int) (d3: float)
                 (i4: int) (d4: float) (i5: int) (d5: float) (i6: int) (d6: float)
                 (i7: int) (d7: float) (i8: int) (d8: float) (d9: float) (d10: float) : float =
    weigh i1 d1 i2 d2 i3 d3 i4 d4 i5 d5 i6 d6 i7 d7 i8 d8 d9 d10

[<NativeExport("via_sysv", "sysv")>]
let managedSysv (i1: int) (d1: float) (i2: int) (d2: float) (i3: int) (d3: float)
                (i4: int) (d4: float) (i5: int) (d5: float) (i6: int) (d6: float)
                (i7: int) (d7: float) (i8: int) (d8: float) (d9: float) (d10: float) : float =
    1000.0 + weigh i1 d1 i2 d2 i3 d3 i4 d4 i5 d5 i6 d6 i7 d7 i8 d8 d9 d10

[<NativeExport("via_win64", "win64")>]
let managedWin64 (i1: int) (d1: float) (i2: int) (d2: float) (i3: int) (d3: float)
                 (i4: int) (d4: float) (i5: int) (d5: float) (i6: int) (d6: float)
                 (i7: int) (d7: float) (i8: int) (d8: float) (d9: float) (d10: float) : float =
    2000.0 + weigh i1 d1 i2 d2 i3 d3 i4 d4 i5 d5 i6 d6 i7 d7 i8 d8 d9 d10

// The fifth argument is on the stack under win64.
[<System.Runtime.InteropServices.UnmanagedCallersOnly(EntryPoint="pick_f32")>]
let managedPickSingle (a: float32) (index: int) (b: float32) (c: float32) (d: float32) : float32 =
    if index = 0 then a elif index = 1 then b elif index = 2 then c else d

[<System.Runtime.InteropServices.UnmanagedCallersOnly(EntryPoint="narrow")>]
let managedNarrow (a: sbyte) (b: byte) (c: int16) (d: uint16) (e: int) (f: uint32) : int64 =
    int64 a + int64 b * 3L + int64 c * 5L + int64 d * 7L + int64 e * 11L + int64 f * 13L

[<System.Runtime.InteropServices.UnmanagedCallersOnly(EntryPoint="next_i8")>]
let managedNextSByte (x: sbyte) : sbyte = x + 1y

[<System.Runtime.InteropServices.UnmanagedCallersOnly(EntryPoint="next_u16")>]
let managedNextUInt16 (x: uint16) : uint16 = x + 1us

[<NativeCallable>]
let callback (x: int) : int = x * 3 + 1

[<System.Runtime.InteropServices.UnmanagedCallersOnly(EntryPoint="get_callback")>]
let managedGetCallback () : nativeint = nativeFunctionPointer callback

// Allocates about 4 KB per round; state must survive collections and calls.
[<System.Runtime.InteropServices.UnmanagedCallersOnly(EntryPoint="churn")>]
let managedChurn (rounds: int) : int =
    for i in 1 .. rounds do
        let block : int[] = Array.zeroCreate 1024
        block.[i % 1024] <- i
        state.[i % 16] <- state.[i % 16] + block.[i % 1024] + block.[(i + 1) % 1024]
    let mutable total = 0
    for i in 0 .. 15 do
        total <- total + state.[i]
    total
