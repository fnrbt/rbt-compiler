namespace Js.QuoteLang

/// A tagged JS value in its 32-bit form (a Smi, an immediate or a heap reference: 3-bit tag). Its
/// own type, so that the type of every variable states what it holds: QuoteLang states a `Val` a
/// JS value (a GC root). The conversions are explicit and free: `int32 v` / `int64 v` are its bits
/// (`int32 v &&& 7` is a tag test: F# has no mixed operators on a struct), `Val bits` states that
/// the bits are a JS value. No arithmetic or ordering is defined on a Val. QuoteLang compiles the
/// conversions as the integer operations they are; managed code can use them as they are.
[<Struct; NoComparison>]
type Val =
    val Bits: int32
    new (bits: int32) = { Bits = bits }
    static member op_Explicit (v: Val) : int32 = v.Bits
    static member op_Explicit (v: Val) : int64 = int64 v.Bits
    static member op_Explicit (v: Val) : uint32 = uint32 v.Bits
    override v.ToString() = string v.Bits
