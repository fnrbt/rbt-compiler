/// Registers of the hand-written LowIR programs of these tests, with the kinds the tests state.
module TestRegs

open Js.IR.Types
open Js.IR.LowIR

/// Register `n`, a JS value (a root wherever it is live across a safepoint).
let r (n: int) : VReg = VReg.stated n ValueKind.Value
/// Register `n`, an integer (never a root).
let ri (n: int) : VReg = VReg.stated n ValueKind.Int
/// Register `n`, a derived address (never a root).
let ra (n: int) : VReg = VReg.stated n ValueKind.RawAddr
/// Registers with these numbers (JS values).
let rs (ns: int list) : VReg list = List.map r ns
/// The parameter registers of an `n`-parameter function: 0 .. n-1 (JS values).
let ps (n: int) : VReg list = List.init n r
/// The numbers of a set of registers (to compare an analysis result with expected numbers).
let ids (regs: Set<VReg>) : Set<int> = regs |> Set.map (fun v -> v.Id)
