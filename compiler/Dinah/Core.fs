module Dinah.Core

open Dinah.Literal

type Expr =
    | Located of string * Expr
    | Literal of Literal
    | Ident of string
    | Call of Expr * Expr list * Expr option
    | CallSpecial of string * Expr list
    | Lambda of FunArgs * Expr
    | If of Expr * Expr * Expr
    | Equals of Expr * Expr
    | NotEquals of Expr * Expr
    | Send of Expr * string * Expr list * Expr option
    | SendSetter of Expr * string * Expr
    | Assign of string * Expr
    | Let of string * Expr * Expr
    | LetRec of (string * FunArgs * Expr) list * Expr
    | Seq of Expr * Expr
    | Object of receiver: string * Expr list * Expr option * Method list * Setter list * Expr option
    | Escape of string * Expr
    | For of (string * Expr) list * Expr
    | Throw of location: string * value: Expr
    | Try of Expr * (string * string option * Expr) list
    | Yield of Expr
    | Resume of string
    | Defer of Expr * Expr
and Method = string * FunArgs * Expr
and Setter = string * FunArgs * Expr
and FunArgs = string list * string option
