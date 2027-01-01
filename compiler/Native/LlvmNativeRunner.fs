namespace Js.Native
#nowarn "9"

// =============================================================================
// Js.Native.LlvmNativeRunner — Host W^X JIT Loader & Executor for Rbt.Compiler.Llvm
// =============================================================================
// Loads a compiled Rbt.Compiler.Llvm AotModule into Js.Asm.Jit.JitCompiler
// (W^X dual-mapped executable memory) + native .rodata/.data buffers, patches
// all text & data relocations, and exposes typed delegates / direct invocation
// for both `rbtc --llvm-bc --run` and differential testing against clang/clang++.
// =============================================================================

open System
open System.Collections.Generic
open System.Runtime.InteropServices
open Js.Asm
open Js.Asm.AotObject
open Js.Asm.Jit
open Rbt.Compiler.Llvm

type LoadedLlvmModule internal (
    jit: JitCompiler,
    roPtr: nativeint,
    dataPtr: nativeint,
    symbols: Dictionary<string, int64>,
    aot: AotModule,
    lowered: LoweredModule) =

    member _.Aot = aot
    member _.Lowered = lowered
    member _.Symbols : IReadOnlyDictionary<string, int64> = symbols :> _

    member _.TryGetAddress(name: string) : nativeint option =
        match symbols.TryGetValue name with
        | true, addr -> Some (nativeint addr)
        | _ -> None

    member this.GetDelegate<'TDelegate when 'TDelegate :> Delegate>(name: string) : 'TDelegate =
        match this.TryGetAddress name with
        | Some addr -> Marshal.GetDelegateForFunctionPointer<'TDelegate>(addr)
        | None ->
            let avail = String.concat ", " (symbols.Keys)
            failwithf "LlvmNativeRunner: symbol '%s' not found (available: %s)" name avail

    interface IDisposable with
        member _.Dispose() =
            (jit :> IDisposable).Dispose()
            if roPtr <> nativeint 0 then NativeMemory.Free(roPtr.ToPointer())
            if dataPtr <> nativeint 0 then NativeMemory.Free(dataPtr.ToPointer())

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private Fn0I64 = delegate of unit -> int64
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private Fn1I64 = delegate of int64 -> int64
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private Fn2I64 = delegate of int64 * int64 -> int64
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private Fn3I64 = delegate of int64 * int64 * int64 -> int64
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private Fn4I64 = delegate of int64 * int64 * int64 * int64 -> int64
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private Fn5I64 = delegate of int64 * int64 * int64 * int64 * int64 -> int64
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private Fn6I64 = delegate of int64 * int64 * int64 * int64 * int64 * int64 -> int64
[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private Fn8I64 = delegate of int64 * int64 * int64 * int64 * int64 * int64 * int64 * int64 -> int64

module LlvmNativeRunner =

    let private libcHandle =
        lazy
            let mutable h = nativeint 0
            if NativeLibrary.TryLoad("libc.so.6", &h) then Some h
            elif NativeLibrary.TryLoad("libSystem.B.dylib", &h) then Some h
            else None

    let private libmHandle =
        lazy
            let mutable h = nativeint 0
            if NativeLibrary.TryLoad("libm.so.6", &h) then Some h
            else None

    let private libstdcppHandle =
        lazy
            let mutable h = nativeint 0
            if NativeLibrary.TryLoad("libstdc++.so.6", &h) then Some h
            elif NativeLibrary.TryLoad("libc++.so.1", &h) then Some h
            elif NativeLibrary.TryLoad("libc++.1.dylib", &h) then Some h
            else None

    let private tryResolveExternal (extraExterns: IDictionary<string, int64>) (sym: string) : int64 option =
        match extraExterns.TryGetValue sym with
        | true, addr -> Some addr
        | _ ->
            let tryLib (hOpt: nativeint option) =
                match hOpt with
                | Some h ->
                    let mutable p = nativeint 0
                    if NativeLibrary.TryGetExport(h, sym, &p) then Some (int64 p)
                    else None
                | None -> None
            match tryLib libcHandle.Value with
            | Some a -> Some a
            | None ->
                match tryLib libmHandle.Value with
                | Some a -> Some a
                | None -> tryLib libstdcppHandle.Value

    /// Load a compiled `AotModule` into W^X executable memory and patch all relocations.
    let loadAotWithExterns
        (aot: AotModule)
        (lowered: LoweredModule)
        (extraExterns: (string * int64) list) : LoadedLlvmModule =
        let externMap = Dictionary<string, int64>(StringComparer.Ordinal)
        for (k, v) in extraExterns do externMap.[k] <- v

        let jitSize = max (1 <<< 20) (aot.Text.Length * 2 + 65536)
        let jit = new JitCompiler(jitSize)
        let roPtr =
            if aot.Rodata.Length > 0 then
                let p = NativeInterop.NativePtr.toNativeInt (NativeInterop.NativePtr.ofVoidPtr<byte> (NativeMemory.AllocZeroed(unativeint aot.Rodata.Length)))
                Marshal.Copy(aot.Rodata, 0, p, aot.Rodata.Length)
                p
            else nativeint 0
        let dataPtr =
            if aot.Data.Length > 0 then
                let p = NativeInterop.NativePtr.toNativeInt (NativeInterop.NativePtr.ofVoidPtr<byte> (NativeMemory.AllocZeroed(unativeint aot.Data.Length)))
                Marshal.Copy(aot.Data, 0, p, aot.Data.Length)
                p
            else nativeint 0

        try
            let textExec =
                if aot.Text.Length > 0 then jit.WriteCode(aot.Text)
                else nativeint 0

            let symbols = Dictionary<string, int64>(StringComparer.Ordinal)
            for s in aot.Symbols do
                let baseAddr =
                    match s.Section with
                    | ".text" -> int64 textExec
                    | ".rodata" -> int64 roPtr
                    | ".data" -> int64 dataPtr
                    | other -> failwithf "LlvmNativeRunner: unsupported section '%s'" other
                symbols.[s.Name] <- baseAddr + int64 s.Offset

            let resolveSym (sym: string) : int64 =
                match symbols.TryGetValue sym with
                | true, addr -> addr
                | _ ->
                    match tryResolveExternal externMap sym with
                    | Some addr -> addr
                    | None -> failwithf "LlvmNativeRunner: unresolved external symbol '%s'" sym

            // Patch .rodata and .data absolute pointer relocations
            for dr in aot.DataRelocations do
                let secPtr =
                    match dr.Section with
                    | ".rodata" -> roPtr
                    | ".data" -> dataPtr
                    | other -> failwithf "LlvmNativeRunner: unsupported data reloc section '%s'" other
                let target = resolveSym dr.Symbol + dr.Addend
                Marshal.WriteInt64(secPtr + nativeint dr.Offset, target)

            // Patch .text relocations (via JitCompiler.PatchLiveCode so out-of-range CallRels get veneers!)
            if aot.Relocations.Length > 0 && aot.Text.Length > 0 then
                let sites =
                    [ for r in aot.Relocations ->
                        let target = resolveSym r.Symbol + r.Addend
                        ({ Site = r.Site; Target = target } : Masm.ExternalSite) ]
                jit.PatchLiveCode(int64 textExec, aot.Text, sites)

            new LoadedLlvmModule(jit, roPtr, dataPtr, symbols, aot, lowered)
        with _ ->
            (jit :> IDisposable).Dispose()
            if roPtr <> nativeint 0 then NativeMemory.Free(roPtr.ToPointer())
            if dataPtr <> nativeint 0 then NativeMemory.Free(dataPtr.ToPointer())
            reraise ()

    /// Compile LLVM bitcode bytes -> Rbt.Compiler.Core Optimizer -> native W^X JIT module.
    let loadBitcode (runOpt: bool) (bcBytes: byte[]) : LoadedLlvmModule =
        match LlvmCodeGen.compileBitcode runOpt bcBytes with
        | Error e -> failwithf "LlvmNativeRunner: %s" e
        | Ok (aot, lowered) -> loadAotWithExterns aot lowered []

    /// Invoke an integer-returning entry point with 0..6 (or 8) int64 arguments.
    let invokeInt64 (loaded: LoadedLlvmModule) (entry: string) (args: int64 list) : int64 =
        match args with
        | [] -> loaded.GetDelegate<Fn0I64>(entry).Invoke()
        | [ a0 ] -> loaded.GetDelegate<Fn1I64>(entry).Invoke(a0)
        | [ a0; a1 ] -> loaded.GetDelegate<Fn2I64>(entry).Invoke(a0, a1)
        | [ a0; a1; a2 ] -> loaded.GetDelegate<Fn3I64>(entry).Invoke(a0, a1, a2)
        | [ a0; a1; a2; a3 ] -> loaded.GetDelegate<Fn4I64>(entry).Invoke(a0, a1, a2, a3)
        | [ a0; a1; a2; a3; a4 ] -> loaded.GetDelegate<Fn5I64>(entry).Invoke(a0, a1, a2, a3, a4)
        | [ a0; a1; a2; a3; a4; a5 ] -> loaded.GetDelegate<Fn6I64>(entry).Invoke(a0, a1, a2, a3, a4, a5)
        | [ a0; a1; a2; a3; a4; a5; a6; a7 ] -> loaded.GetDelegate<Fn8I64>(entry).Invoke(a0, a1, a2, a3, a4, a5, a6, a7)
        | _ -> invalidArg "args" (sprintf "LlvmNativeRunner.invokeInt64 supports 0..6 or 8 args, got %d" args.Length)
