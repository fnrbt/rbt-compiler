# Proper CPS IR Design

## What is CPS?

In CPS, **no operation returns**. Every operation takes a continuation and invokes it with the result.

```
-- NOT CPS (ANF):
let x = add(a, b) in body     -- add "returns" a value

-- CPS:
letcont k(x) = body in        -- define where result goes
  add(a, b, k)                -- add invokes k with result
```

## Core CPS IR

```fsharp
/// Values (atomic, appear in operand position)
type Value =
  | Var of VarId
  | Lit of int64
  | Label of ContId      // continuation as value (for passing)

/// CPS Terms - none of these "return"
type Term =
  // Continuation application (goto with values)
  | AppCont of ContId * Value list

  // Function call - function receives return continuation
  | AppFun of FuncId * Value list * ContId

  // Primitive - invokes continuation with result
  // add(a, b, k) invokes k(a+b)
  | Prim of PrimOp * Value list * ContId

  // Conditional - jumps to one continuation or the other
  | If of Value * ContId * ContId

  // Program termination
  | Halt of Value

/// CPS Expressions - bind things then continue to Term
type Expr =
  // Define local continuation, then expr which uses it
  | LetCont of ContId * VarId list * Expr * Expr

  // Bind a value (no computation, just naming)
  | LetVal of VarId * Value * Expr

  // Terminal
  | Term of Term

/// Top-level function (takes args + return continuation)
type FunDef = {
  Name: FuncId
  Params: VarId list
  ReturnCont: ContId        // k to invoke with result
  Body: Expr
}
```

## Examples

**Simple binding:**
```
// Source: let x = 1 + 2 in x * 3
// CPS:
letcont k1(x) =
  letcont k2(r) =
    halt(r)
  in mul(x, 3, k2)
in add(1, 2, k1)
```

**Conditional:**
```
// Source: if c then a else b
// CPS:
letcont join(r) = <rest> in
letcont then_() =
  <eval a, jump to join with result>
in
letcont else_() =
  <eval b, jump to join with result>
in
if c then_ else_
```

**Function call:**
```
// Source: let x = f(1, 2) in x + 1
// CPS:
letcont k(x) =
  letcont k2(r) =
    halt(r)
  in add(x, 1, k2)
in call f(1, 2, k)       // pass k as return continuation
```

## Linearity

Each `VarId` is:
- Bound exactly once (in LetVal, as continuation param, as function param)
- Used exactly once (in a Value position)

For multiple uses: explicit `Dup` primitive
For zero uses: explicit `Drop` primitive

```fsharp
| Dup of VarId * VarId * Value * Expr    // (a, b) = dup(x); ...
| Drop of Value * Expr                    // drop(x); ...
```

## Higher-Order CPS Transform

The continuation is a **compile-time function** that inspects the shape of what it receives:

```fsharp
type Shape =
  | Atomic of Value                        // already a value
  | Trivial of (ContId -> Term)            // needs one continuation
  | Complex of (ContId -> Expr)            // needs continuation + bindings

/// Transform HighLang → CPS
/// k is a compile-time function that consumes the result
let rec transform (e: HL.Expr) (k: Shape -> Expr) : Expr =
  match e with
  | HL.Lit n ->
      k (Atomic (Lit n))

  | HL.Var x ->
      k (Atomic (Var x))

  | HL.Op(op, [a; b]) ->
      transform a (fun aShape ->
        transform b (fun bShape ->
          let aVal = forceValue aShape
          let bVal = forceValue bShape
          // Result needs a continuation to receive it
          k (Trivial (fun kResult -> Prim(op, [aVal; bVal], kResult)))))

  | HL.Let([x], rhs, body) ->
      transform rhs (fun rhsShape ->
        match rhsShape with
        | Atomic v ->
            // RHS is already a value, just bind it
            LetVal(x, v, transform body k)
        | Trivial mkTerm ->
            // RHS needs a continuation - make one that binds x
            let kx = freshCont()
            LetCont(kx, [x], transform body k,
              Term(mkTerm kx))
        | Complex mkExpr ->
            // RHS needs bindings + continuation
            let kx = freshCont()
            LetCont(kx, [x], transform body k,
              mkExpr kx))

  | HL.IfJsBool(cond, thn, els) ->
      transform cond (fun condShape ->
        let condVal = forceValue condShape
        let kJoin = freshCont()
        let result = freshVar()
        let kThen = freshCont()
        let kElse = freshCont()
        LetCont(kJoin, [result], k (Atomic (Var result)),
          LetCont(kThen, [], transformTail thn kJoin,
            LetCont(kElse, [], transformTail els kJoin,
              Term(If(condVal, kThen, kElse))))))
```

## Why This Matters

1. **Explicit control flow** - every jump is visible
2. **Tail calls are obvious** - `AppFun(f, args, k)` where k is caller's return cont
3. **Continuations are values** - can be passed, stored (for exceptions/coroutines)
4. **No implicit returns** - codegen is straightforward
5. **Linearity is natural** - each value flows to exactly one place

## Implementation Order

1. [ ] `CPS.fs` - new types (this file)
2. [ ] `LinearityCheck.fs` - verify use-once discipline
3. [ ] `Transform.fs` - HighLang → CPS with higher-order k
4. [ ] `Simplify.fs` - beta-reduce trivial continuations
5. [ ] `CodeGen.fs` - CPS → machine code
6. [ ] Delete old `LinearCps.fs`, update callers

## Comparison

| What | ANF | Our current "CPS" | Proper CPS |
|------|-----|-------------------|------------|
| `let x = a+b in body` | LetPrim(x, Add, [a,b], body) | LetPrim(x, Add, [a,b], body) | LetCont(k,[x],body, Add(a,b,k)) |
| Primitives | Return values | Return values | Invoke continuations |
| Control flow | Implicit | Mixed | All explicit |
| Tail calls | Not obvious | Not obvious | AppFun with same k |
