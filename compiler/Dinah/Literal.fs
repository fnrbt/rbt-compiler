module Dinah.Literal

/// Represents a language-level literal value.
type Literal =
    | Int of bigint
    | Float of float
    | Bool of bool
    | Char of char
    | String of string
    | Symbol of string
    | Null
    | Void
