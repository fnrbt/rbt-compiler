/// JIT compiler runtime
module Js.Asm.Jit

open System
open System.Runtime.InteropServices
open Js.Asm.Encoding
open Js.Asm.Memory

/// Simple JIT compiler (W^X compliant via dual mapping)
type JitCompiler(regionSize: int) =
    let region = new DualMappedRegion(regionSize)

    /// Write code bytes and return the executable address
    member _.WriteCode(code: byte[]) : nativeint =
        region.Write(code)

    /// Write code bytes with address patches (for direct calls)
    /// Patches are applied after loading: rel32 = target - (rip_after_call)
    member this.WriteCodeWithPatches(code: byte[], patches: Js.Asm.StructuredAsm.AddrPatch list) : nativeint =
        let execAddr = region.Write(code)
        // Calculate base offset for this code block
        let baseOffset = region.Position - code.Length
        // Apply patches - patch through write view, addresses relative to exec view
        for patch in patches do
            let callSite = int64 execAddr + int64 patch.Offset - int64 code.Length + int64 code.Length
            let callSiteActual = int64 execAddr - int64 code.Length + int64 patch.Offset + int64 code.Length
            // Simpler: execAddr points to start of this code block
            let callSiteRip = int64 execAddr + int64 patch.Offset + 4L  // RIP after the call instruction
            let rel32 = patch.Target - callSiteRip
            if rel32 < int64 System.Int32.MinValue || rel32 > int64 System.Int32.MaxValue then
                failwithf "Direct call target too far: offset %d exceeds ±2GB" rel32
            // Patch through the write pointer
            region.Patch(baseOffset + patch.Offset, BitConverter.GetBytes(int32 rel32))
        execAddr

    /// Compile code bytes and return a callable function
    member _.CompileRaw<'TDelegate when 'TDelegate :> Delegate>(code: byte[]) : 'TDelegate =
        let addr = region.Write(code)
        createDelegate<'TDelegate> addr

    /// Compile using a CodeBuffer builder
    member this.Compile<'TDelegate when 'TDelegate :> Delegate>(builder: CodeBuffer -> unit) : 'TDelegate =
        let buf = CodeBuffer()
        builder buf
        this.CompileRaw<'TDelegate>(buf.ToArray())

    interface IDisposable with
        member _.Dispose() = (region :> IDisposable).Dispose()

