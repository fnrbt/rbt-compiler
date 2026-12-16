/// Intrinsic stubs: an F# function carrying `[<CompilerIntrinsic("name")>]` compiles to the language-pack
/// builtin `name`, not to its body. A small test pack supplies three inline builtins; the F# source declares
/// its own attribute class (any namespace works: the attribute is matched by its simple name).
module TestNative.IntrinsicStubTests

open Js.IR
open Js.IR.LowCodeGen
open Js.IR.BuiltinMetadata
open Js.Asm
open Js.Asm.StructuredAsm
module M = Js.Asm.Machine

let private inl name (emit: InlineEmitArgs -> S) : InlineBuiltin =
    { Name = name; IsPrefix = false
      Emit = (fun a -> Some (emit a)); EmitEffectOnly = (fun a -> Some (emit a))
      EmitBranch = (fun _ _ -> None); IsInlineOnly = (fun _ -> true)
      ReturnsScalarBool = false; AsciiPredicate = None; StringLitPredicate = None
      NeverSafepoints = true; Allocates = false; CallSafepoint = (fun _ _ -> Some false) }

let private regs = [ M.Reg.R0; M.Reg.R1; M.Reg.R2 ]
let private argsIn (a: InlineEmitArgs) =
    List.zip a.Args (List.truncate a.Args.Length regs) |> List.map (fun (atom, r) -> loadAtomTo a.Ctx atom r) |> seqList

let private builtins =
    [ // a * b + c
      inl "test_mul_add" (fun a ->
          seqList [ argsIn a
                    Instr(Masm.alu M.Mul M.W64 M.Reg.R0 M.Reg.R0 (M.Rg M.Reg.R1))
                    Instr(Masm.alu M.Add M.W64 M.Reg.R0 M.Reg.R0 (M.Rg M.Reg.R2)) ])
      // A raw 64-bit result whose low bits differ by declared result type.
      inl "test_pattern" (fun _ -> Instr(Masm.movImm M.W64 M.Reg.R0 0x1_8000_0005L))
      // An effect with a unit result.
      inl "test_sink" (fun a -> seqList [ argsIn a; Instr(Masm.movImm M.W64 M.Reg.R0 0L) ]) ]

let pack : Backend.LanguagePack =
    { Backend.generic with
        Name = "intrinsic-stub-test"
        BuiltinFacts =
            [ for b in builtins -> b.Name, { packBuiltinFactsOf SemanticDomains.MachineSemantics with Result = ResultIsNonRoot } ]
        InlineBuiltins = builtins }

let private source =
    String.concat "\n"
        [ "namespace Some.Where"
          "type CompilerIntrinsicAttribute(name: string) ="
          "    inherit System.Attribute()"
          "module I1 ="
          "    // The body is never lowered: File.Exists has no lowering."
          "    [<CompilerIntrinsic(\"test_mul_add\")>]"
          "    let mulAdd (a: int64) (b: int64) (c: int64) : int64 = if System.IO.File.Exists \"x\" then 1L else 0L"
          "    [<CompilerIntrinsic(\"test_pattern\")>]"
          "    let pattern () : int = 0"
          "    [<CompilerIntrinsic(\"test_pattern\")>]"
          "    let patternByte () : byte = 0uy"
          "    [<CompilerIntrinsic(\"test_pattern\")>]"
          "    let patternU32 () : uint32 = 0u"
          "    // 32-bit arguments reach the builtin as the 64-bit value of their declared type."
          "    [<CompilerIntrinsic(\"test_mul_add\")>]"
          "    let mulAddI (a: int) (b: int) (c: int) : int64 = 0L"
          "    [<CompilerIntrinsic(\"test_mul_add\")>]"
          "    let mulAddU (a: uint32) (b: uint32) (c: uint32) : int64 = 0L"
          "    [<CompilerIntrinsic(\"test_sink\")>]"
          "    let sink (x: int64) : unit = ()"
          "    let twice f (x: int64) : int64 = f (f x)"
          "    let main (x: int64) : int64 ="
          "        sink x"
          "        let p = pattern ()"
          "        let viaValue = twice (fun v -> mulAdd v 2L 1L) x"
          "        // Wraps through Int32.MinValue at run time (x >>> 62 = 0), so it cannot be folded."
          "        let k = int (x >>> 62) + 0x7FFFFFFF + 9"
          "        let widened = if mulAddI k 1 0 = -2147483640L && mulAddU (uint32 k) 1u 0u = 2147483656L then 0L else 1000000L"
          "        mulAdd x 3L 4L + int64 p + int64 (patternByte ()) + int64 (patternU32 ()) + viaValue + widened"
          "" ]

let runAll () : int =
    printfn "\n  Intrinsic stubs -> pack builtins"
    Backend.install pack
    // x = 10: 34 + (int 0x80000005 = -2147483643) + 5 + 0x80000005 + ((10*2+1)*2+1 = 43)
    let expected = 34L - 2147483643L + 5L + 0x8000_0005L + 43L
    try
        let got = FrontendNativeTests.runSource "intrinsic-stubs" source 10L
        if got = expected then
            printfn "  PASS: intrinsic stubs (main 10 = %d)" got
            0
        else
            printfn "  FAIL: intrinsic stubs: main 10 = %d, expected %d" got expected
            1
    with ex ->
        printfn "  FAIL: intrinsic stubs: %s" (ex.Message.Split('\n').[0])
        1
