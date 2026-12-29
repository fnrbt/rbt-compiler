module Tiny

type CompilerIntrinsicAttribute(name: string) =
    inherit System.Attribute()

type NativeCallableAttribute() =
    inherit System.Attribute()

[<CompilerIntrinsic("nativeFunctionPointer")>]
let nativeFunctionPointer (fn: 'T) : nativeint = failwith "intrinsic"

[<CompilerIntrinsic("ptr_read64")>]
let ptrRead64 (address: int64) : int64 = failwith "intrinsic"

[<CompilerIntrinsic("ptr_write64")>]
let ptrWrite64 (address: int64) (value: int64) : unit = failwith "intrinsic"

// Win64 functions in tiny_glue.c. Arguments after the fourth are on the stack.
[<CompilerIntrinsic("win64:glue_mix5")>]
let glueMix5 (a: int64) (b: int64) (c: int64) (d: int64) (e: int64) : int64 = failwith "intrinsic"

[<CompilerIntrinsic("win64:glue_mix8")>]
let glueMix8 (a: int64) (b: int64) (c: int64) (d: int64)
             (e: int64) (f: int64) (g: int64) (h: int64) : int64 = failwith "intrinsic"

[<CompilerIntrinsic("win64:glue_via_export")>]
let glueViaExport (a: int64) (b: int64) (c: int64) (d: int64) (e: int64) (f: int64) : int64 = failwith "intrinsic"

[<CompilerIntrinsic("win64:glue_reenter")>]
let glueReenter (self: int64) (depth: int64) (x: int64) (a: int64) (b: int64) (c: int64) : int64 = failwith "intrinsic"

[<CompilerIntrinsic("win64:glue_call_hook")>]
let glueCallHook (hook: int64) (arg: int64) : int64 = failwith "intrinsic"

// Field offsets of struct Tiny in tiny.h; the vtable pointer is at offset 0.
let factorOf (self: int64) : int64 = ptrRead64 (self + 8L)

let countEntry (self: int64) : int64 =
    let entries = ptrRead64 (self + 16L) + 1L
    ptrWrite64 (self + 16L) entries
    entries

[<NativeCallable>]
let scaleMethod (self: int64) (x: int64) : int64 =
    countEntry self + x * factorOf self

// Every parameter and `entries` is live across the call that reenters this function.
[<NativeCallable>]
let nestMethod (self: int64) (depth: int64) (x: int64) (a: int64) (b: int64) (c: int64) : int64 =
    let entries = countEntry self
    if depth = 0L then
        x + a - b * 2L + c * 4L
    else
        let inner = glueReenter self (depth - 1L) (x * 3L + entries) b c a
        inner * 2L + depth * 7L + x - a + b * 3L - c * 5L + entries

let meetWith (self: int64) (hook: int64) (arg: int64) (a: int64) (b: int64) (c: int64) : int64 =
    let before = a * 3L + b * 5L - c
    let met = glueCallHook hook arg
    met * 1000L + before + factorOf self

[<NativeCallable>]
let meetMethod (self: int64) (hook: int64) (arg: int64) (a: int64) (b: int64) (c: int64) : int64 =
    meetWith self hook arg a b c + 1L

[<System.Runtime.InteropServices.UnmanagedCallersOnly(EntryPoint="tiny_meet")>]
let meet (self: int64) (hook: int64) (arg: int64) (a: int64) (b: int64) (c: int64) : int64 =
    meetWith self hook arg a b c

// Slot order is that of struct TinyVtbl in tiny.h.
[<System.Runtime.InteropServices.UnmanagedCallersOnly(EntryPoint="tiny_fill_vtable")>]
let fillVtable (vtable: int64) : unit =
    ptrWrite64 vtable (int64 (nativeFunctionPointer scaleMethod))
    ptrWrite64 (vtable + 8L) (int64 (nativeFunctionPointer nestMethod))
    ptrWrite64 (vtable + 16L) (int64 (nativeFunctionPointer meetMethod))

[<System.Runtime.InteropServices.UnmanagedCallersOnly(EntryPoint="tiny_mix5")>]
let mix5 (a: int64) (b: int64) (c: int64) (d: int64) (e: int64) : int64 =
    let first = glueMix5 a b c d e
    first * 3L + glueMix5 e d c b a + a - e

[<System.Runtime.InteropServices.UnmanagedCallersOnly(EntryPoint="tiny_mix8")>]
let mix8 (a: int64) (b: int64) (c: int64) (d: int64) (e: int64) (f: int64) (g: int64) (h: int64) : int64 =
    let first = glueMix8 a b c d e f g h
    first * 3L + glueMix8 h g f e d c b a + a - h

// Also called directly by glue_via_export.
[<System.Runtime.InteropServices.UnmanagedCallersOnly(EntryPoint="tiny_weigh")>]
let weigh (x: int64) (y: int64) : int64 = x * 5L - y

[<System.Runtime.InteropServices.UnmanagedCallersOnly(EntryPoint="tiny_via_export")>]
let viaExport (a: int64) (b: int64) (c: int64) (d: int64) (e: int64) (f: int64) : int64 =
    glueViaExport a b c d e f * 2L + a - f
