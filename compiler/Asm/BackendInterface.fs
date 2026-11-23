/// Backend interface and shared types for multiarch support
module Js.Asm.BackendInterface

open Js.Asm.Encoding

/// Portable condition (shared between StructuredAsm and backends)
type Cond =
    /// Branch on flags already produced by an instruction in the same block.
    | CFlagsBelowEqual
    | CZero of Reg          // reg == 0?
    | CNotZero of Reg       // reg != 0?
    | CEqual of Reg * Reg   // reg1 == reg2?
    | CNotEqual of Reg * Reg
    | CLess of Reg * Reg    // reg1 < reg2 (signed)
    | CGreater of Reg * Reg
    | CBelow of Reg * Reg   // reg1 < reg2 (unsigned)
    | CAbove of Reg * Reg   // reg1 > reg2 (unsigned)
    | CEqual32 of Reg * Reg
    | CNotEqual32 of Reg * Reg
    | CLess32 of Reg * Reg
    | CGreater32 of Reg * Reg
    | CBelow32 of Reg * Reg
    | CAbove32 of Reg * Reg
    | CEqualImm32 of Reg * int32
    | CNotEqualImm32 of Reg * int32
    | CLessImm32 of Reg * int32
    | CGreaterImm32 of Reg * int32
    | CBelowImm32 of Reg * int32
    | CAboveImm32 of Reg * int32

/// Backend for a specific architecture
/// Only handles control flow encoding - instruction bytes come from caller
type IBackend =
    /// Name of the backend (e.g., "x86-64", "ARM64")
    abstract member Name : string

    /// Encode condition test (TEST or CMP instruction)
    abstract member EncodeCondTest : Cond -> byte[]

    /// Encode conditional jump with rel32 offset
    abstract member EncodeJccRel32 : Cond -> int32 -> byte[]

    /// Encode conditional jump with rel8 offset
    abstract member EncodeJccRel8 : Cond -> int8 -> byte[]

    /// Encode unconditional jump with rel32 offset
    abstract member EncodeJmpRel32 : int32 -> byte[]

    /// Encode unconditional jump with rel8 offset
    abstract member EncodeJmpRel8 : int8 -> byte[]

    /// Encode return instruction
    abstract member EncodeRet : unit -> byte[]

    /// Size of Jcc rel32 instruction (for patching)
    abstract member JccRel32Size : int

    /// Size of Jcc rel8 instruction (for patching)
    abstract member JccRel8Size : int

    /// Size of Jmp rel32 instruction (for patching)
    abstract member JmpRel32Size : int

    /// Size of Jmp rel8 instruction (for patching)
    abstract member JmpRel8Size : int
