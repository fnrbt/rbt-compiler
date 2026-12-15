/// Target-neutral patching of emitted code.
///
/// Emitters must never compute byte offsets *inside* an instruction or write
/// operand bytes themselves: on AArch64 the operand is a bitfield of a 32-bit
/// word, not a little-endian int32 at a fixed offset. Use these instead.
///
/// The "rel32 site" convention (docs/AARCH64-PORT.md, "Branches and patch
/// sites"): every branch / call / jump emitted in its long form ends with the
/// instruction that carries the displacement, and the *site* is the position
/// of its last 4 bytes. `rel` keeps the x64 meaning, target - (site + 4), i.e.
/// relative to the end of the sequence, on both targets. So existing x64 code
/// of the form `let site = buf.Position - 4 ... patch site (target - (site + 4))`
/// stays correct; only the write itself must go through `patchRel32`.
module Js.Asm.CodePatch

open System
open System.Buffers.Binary
open Js.Asm

/// Retarget the branch/call/jump whose rel32 site is `site`.
let patchRel32 (code: byte[]) (site: int) (rel: int) =
    if Target.isArm64 () then Arm64Asm.patchPcRel code site (rel + 4)
    else BinaryPrimitives.WriteInt32LittleEndian(code.AsSpan(site, 4), rel)

/// Read back the rel32 value (x64 meaning) of the branch at `site`.
let readRel32 (code: byte[]) (site: int) : int =
    if Target.isArm64 () then Arm64Asm.getPcRelOffset (Arm64Asm.readWord code site) - 4
    else BinaryPrimitives.ReadInt32LittleEndian(ReadOnlySpan(code, site, 4))

/// The 4 bytes to write at a rel32 site to retarget it, given the bytes now
/// there (for patching live code through a write view: compute, then copy).
let rel32SiteBytes (current: byte[]) (rel: int) : byte[] =
    let copy = Array.copy current
    patchRel32 copy 0 rel
    copy

/// Size in bytes of a patchable 64-bit immediate load (`X64.movImm64`,
/// `CodeBuffer.MovImm64`): x64 movabs = 10, AArch64 MOVZ+3×MOVK = 16.
let movImm64Size () = if Target.isArm64 () then Arm64Asm.MovImm64FixedSize else 10

/// Rewrite the value of the patchable imm64 load that *starts* at `instrStart`.
let patchImm64 (code: byte[]) (instrStart: int) (value: uint64) =
    if Target.isArm64 () then Arm64Asm.patchMovImm64Fixed code instrStart value
    else BinaryPrimitives.WriteUInt64LittleEndian(code.AsSpan(instrStart + 2, 8), value)

/// Read the value of the patchable imm64 load that starts at `instrStart`.
let readImm64 (code: byte[]) (instrStart: int) : uint64 =
    if Target.isArm64 () then Arm64Asm.readMovImm64Fixed code instrStart
    else BinaryPrimitives.ReadUInt64LittleEndian(ReadOnlySpan(code, instrStart + 2, 8))
