open Js.Lang.Parser
open Js.IR.ANF
open Js.IR.CpsConvert

let source = "var sum = 0; var i = 1; while (i < 5) { sum = sum + i; i = i + 1; } sum"
let ast = parse source
printfn "AST: %A" ast

let prog = Js.Compile.JsToIR.compileProgramToIR ast
printfn "\nHL Main (first 2000 chars): %s" (Js.IR.HighLang.prettyPrint prog.Main |> fun s -> if s.Length > 2000 then s.Substring(0,2000) + "..." else s)

let anfProg = anfModule prog
printfn "\nANF Main:\n%s" (prettyExpr anfProg.Main)

let cpsProg = convertModule anfProg
printfn "\nCPS Main:\n%s" (prettyProgram cpsProg)
