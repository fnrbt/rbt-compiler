/// Namespaced identifiers: (name, namespace)
/// Namespace 0 = source (user JS), namespace 1+ = compiler-generated.
/// Makes collision between user names and compiler temporaries structurally impossible.
module Js.IR.Ident

open Js.IR.Types

/// An identifier: its name and namespace, and - where it binds a variable or names a function
/// definition - the kind of value it holds (a variable) or returns (a function), as the
/// identifier's creator states it. The kind travels with the binder through every pass that
/// copies or renames it (`renamed`); a reference to a variable need not carry it.
///
/// Equality, hashing and ordering are by name and namespace alone (in that order, ordinal), so
/// an identifier is the same key whatever kind a particular occurrence carries.
[<Struct; CustomEquality; CustomComparison>]
type Ident =
    val Name: string
    val Ns: int
    /// What the binder holds (a variable) or returns (a function definition), when stated.
    val Kind: ValueKind voption
    /// On a function definition's name: the function's JS-visible `name`, as the front-end
    /// states it (null: none stated). Like Kind, it travels with the binder through renaming
    /// (a pass that renames a function's identifier does not lose its name).
    val FunctionName: string
    /// On a function definition's name: the words the front-end states for the function
    /// object's runtime metadata (null: none). Opaque to the compiler: the lowering hands
    /// them, with the function's table slot, to the front-end's hook
    /// (LowerToLowIR.funcTableSetMeta). It travels with the binder like FunctionName.
    val FunctionMeta: int64[]
    new(name, ns, kind) = { Name = name; Ns = ns; Kind = kind; FunctionName = null; FunctionMeta = null }
    new(name, ns, kind, functionName) = { Name = name; Ns = ns; Kind = kind; FunctionName = functionName; FunctionMeta = null }
    new(name, ns, kind, functionName, functionMeta) =
        { Name = name; Ns = ns; Kind = kind; FunctionName = functionName; FunctionMeta = functionMeta }
    override this.Equals(other: obj) =
        match other with
        | :? Ident as v -> v.Ns = this.Ns && System.String.Equals(v.Name, this.Name)
        | _ -> false
    override this.GetHashCode() = System.HashCode.Combine(this.Name, this.Ns)
    override this.ToString() = sprintf "(%s, %d)" this.Name this.Ns
    interface System.IEquatable<Ident> with
        member this.Equals(v: Ident) = v.Ns = this.Ns && System.String.Equals(v.Name, this.Name)
    interface System.IComparable<Ident> with
        member this.CompareTo(v: Ident) =
            let c = System.String.CompareOrdinal(this.Name, v.Name)
            if c <> 0 then c else compare this.Ns v.Ns
    interface System.IComparable with
        member this.CompareTo(other: obj) =
            match other with
            | :? Ident as v ->
                let c = System.String.CompareOrdinal(this.Name, v.Name)
                if c <> 0 then c else compare this.Ns v.Ns
            | _ -> invalidArg "other" "not an Ident"

[<Literal>]
let Source = 0
[<Literal>]
let Gen = 1

let make (name: string) (ns: int) : Ident = Ident(name, ns, ValueNone)
let src (name: string) : Ident = Ident(name, Source, ValueNone)
let gen (name: string) : Ident = Ident(name, Gen, ValueNone)
/// A compiler-generated identifier whose binder holds (or, naming a function, returns) `kind`.
let genStated (name: string) (kind: ValueKind) : Ident = Ident(name, Gen, ValueSome kind)
let name (id: Ident) : string = id.Name
let ns (id: Ident) : int = id.Ns
let kind (id: Ident) : ValueKind voption = id.Kind
let isSource (id: Ident) : bool = id.Ns = Source
let toLabel (id: Ident) : string =
    if id.Ns = Source then id.Name else id.Name + "$" + string id.Ns
/// `id` stating `kind`.
let withKind (kind: ValueKind) (id: Ident) : Ident = Ident(id.Name, id.Ns, ValueSome kind, id.FunctionName, id.FunctionMeta)
/// `id` naming a function whose JS-visible name is `functionName`.
let withFunctionName (functionName: string) (id: Ident) : Ident = Ident(id.Name, id.Ns, id.Kind, functionName, id.FunctionMeta)
/// `id` naming a function whose object's metadata words are `meta` (see Ident.FunctionMeta).
let withFunctionMeta (meta: int64[]) (id: Ident) : Ident = Ident(id.Name, id.Ns, id.Kind, id.FunctionName, meta)
/// The metadata words stated on a function definition's identifier, if any.
let functionMeta (id: Ident) : int64[] voption =
    if isNull id.FunctionMeta then ValueNone else ValueSome id.FunctionMeta
/// The JS-visible name stated on a function definition's identifier, if any.
let functionName (id: Ident) : string voption =
    if isNull id.FunctionName then ValueNone else ValueSome id.FunctionName
/// A new identifier `(name, ns)` renaming `old`: its binder holds what `old`'s holds.
let renamed (old: Ident) (name: string) (ns: int) : Ident = Ident(name, ns, old.Kind, old.FunctionName, old.FunctionMeta)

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
/// comparing a parameter against it. It holds the closure object: a reference (also where a
/// lambda-lifted function receives it as a capture parameter).
let closureEnv : Ident = genStated "env" ValueKind.Ref
