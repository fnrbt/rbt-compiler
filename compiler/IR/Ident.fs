/// Namespaced identifiers: (name, namespace)
/// Namespace 0 = source (user JS), namespace 1+ = compiler-generated.
/// Makes collision between user names and compiler temporaries structurally impossible.
module Js.IR.Ident

type Ident = string * int

[<Literal>]
let Source = 0
[<Literal>]
let Gen = 1

let src (name: string) : Ident = (name, Source)
let gen (name: string) : Ident = (name, Gen)
let name ((n, _): Ident) : string = n
let ns ((_, ns): Ident) : int = ns
let isSource ((_, ns): Ident) : bool = ns = Source
let toLabel ((n, ns): Ident) : string =
    if ns = Source then n else n + "$" + string ns

/// The calling-convention roles of a function's leading parameters.
///
/// This is DATA carried on every function definition, set by whoever creates
/// the function (a front-end, or a pass that introduces a parameter) and
/// copied by every pass that rebuilds one. Nothing may derive either fact from
/// an identifier's text: names are opaque.
///
/// Layout rule, the same in every IR below HighLang:
///     Params = [this]? @ [env]? @ ordinary parameters
/// so `HasThis` says Params[0] is the receiver and `HasEnv` says the closure
/// environment is the parameter right after it (Params[0] when there is no
/// receiver).
type FunConv =
    { HasThis: bool
      HasEnv: bool }

[<CompilationRepresentation(CompilationRepresentationFlags.ModuleSuffix)>]
module FunConv =
    /// Ordinary parameters only.
    let plain : FunConv = { HasThis = false; HasEnv = false }
    /// A receiver followed by ordinary parameters.
    let withThis : FunConv = { HasThis = true; HasEnv = false }

    /// Position of the env parameter (meaningful when `HasEnv`), which is also
    /// where one is inserted.
    let envIndex (conv: FunConv) : int = if conv.HasThis then 1 else 0

    /// Number of leading role parameters (receiver and env).
    let roleCount (conv: FunConv) : int =
        (if conv.HasThis then 1 else 0) + (if conv.HasEnv then 1 else 0)

    let private fail what (conv: FunConv) (pars: Ident list) =
        failwithf "FunConv: %s, but the function has %d parameter(s) (this=%b env=%b)" what pars.Length conv.HasThis conv.HasEnv

    /// The receiver parameter, when the function takes one.
    let thisParam (conv: FunConv) (pars: Ident list) : Ident option =
        if not conv.HasThis then None
        else
            match pars with
            | first :: _ -> Some first
            | [] -> fail "declared a receiver" conv pars

    /// The env parameter, when the function takes one.
    let envParam (conv: FunConv) (pars: Ident list) : Ident option =
        if not conv.HasEnv then None
        else
            match List.tryItem (envIndex conv) pars with
            | Some env -> Some env
            | None -> fail "declared an env parameter" conv pars

    /// Give a function that has no env parameter one, in its conventional slot.
    let addEnv (env: Ident) (conv: FunConv) (pars: Ident list) : FunConv * Ident list =
        if conv.HasEnv then fail "asked to add a second env parameter" conv pars
        let pars' =
            if conv.HasThis then
                match pars with
                | first :: rest -> first :: env :: rest
                | [] -> fail "declared a receiver" conv pars
            else env :: pars
        { conv with HasEnv = true }, pars'

    /// Insert the env ARGUMENT of a call to a function with convention `conv`
    /// (stated before the env parameter was added) at the matching position.
    /// A call that supplies no receiver gets the env first, as the callee's
    /// parameter loading expects for a short call.
    let addEnvArg (env: 'a) (conv: FunConv) (args: 'a list) : 'a list =
        if conv.HasThis then
            match args with
            | first :: rest -> first :: env :: rest
            | [] -> [env]
        else env :: args

/// The variable that holds the closure environment inside a closure-converted
/// function. Closure conversion binds it as the function's env parameter (and
/// says so in the function's `FunConv`); a function lambda-lifted out of such
/// a body receives it as an ordinary capture parameter. `EEnvGet`/`CpsLetEnvGet`
/// read a slot of this variable. It is one shared identifier, referred to by
/// value: whether a function HAS an env parameter is never decided by
/// comparing a parameter against it.
let closureEnv : Ident = gen "env"
