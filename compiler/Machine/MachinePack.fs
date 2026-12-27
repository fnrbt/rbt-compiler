/// The machine-intrinsics language pack: raw memory, port I/O and x86-64 CPU instructions as
/// inline builtins (MachineIntrinsics.fs), for freestanding native code.
///
/// Install it next to a front-end pack, before the first compilation:
///   Js.IR.Backend.install Js.MachineBackend.Pack.pack
/// The JS engine never installs it; nothing in the generic backend references it.
module Js.MachineBackend.Pack

open Js.IR
open Js.IR.BuiltinMetadata

/// Every builtin is a machine operation with raw (never traced) arguments and a raw integer
/// result. None is CSE-able or removable: a read may be a device register access.
let facts : (string * PackBuiltinFacts) list =
    [ for entry in Intrinsics.entries ->
        entry.Name,
        { packBuiltinFactsOf SemanticDomains.MachineSemantics with
            Result = ResultIsNonRoot
            DummyResult = entry.Effect.IsSome
            RawMemory = entry.RawMemory } ]

let pack : Backend.LanguagePack =
    { Backend.generic with
        Name = "machine-x64"
        SourceInputs = [ "compiler/Machine" ]
        BuiltinFacts = facts
        InlineBuiltins = Intrinsics.inlineBuiltins }
