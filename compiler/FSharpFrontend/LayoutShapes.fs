/// The ValueShape lattice of the typed FCS front-end (TypedLower.fs) and its emitters.
module Rbt.Compiler.FSharpFrontend.LayoutShapes

open Js.IR.Types

type IntSign =
    | Signed
    | Unsigned

type ValueShape =
    | UnknownValue
    | RecordValue of string
    | GenericRecordValue of string * string list
    | AnonRecordValue of (string * ValueShape) list
    | UnionValue of string
    | EnumValue of string
    | IntValue of Width * IntSign
    | CharValue
    // Tagged JS/F# number value. Raw F# float64 bits use RawFloat64Value.
    | FloatValue
    | RawFloat64Value
    | StringValue
    | OptionValue of ValueShape
    | ValueOptionValue of ValueShape
    | ResultValue of ValueShape * ValueShape
    | ChoiceValue of ValueShape list
    | LazyValue of ValueShape
    | TupleValue of ValueShape list
    | ArrayValue of ValueShape
    | Array2DValue of ValueShape
    | SpanValue of ValueShape
    | ReadOnlySpanValue of ValueShape
    | MemoryValue of ValueShape
    | ReadOnlyMemoryValue of ValueShape
    | JsArrayValue of ValueShape
    | ResizeArrayValue of ValueShape
    | DictionaryValue of ValueShape * ValueShape
    | HashSetValue of ValueShape
    | StackValue of ValueShape
    | StringBuilderValue
    | AssemblyValue
    | MemoryStreamValue
    | CompressionStreamValue
    | ResourceStreamValue
    | ClassValue of string * ValueShape list
    | ArrayBackedListValue of ValueShape
    | ListValue of ValueShape
    | MapValue
    | TypedMapValue of ValueShape * ValueShape
    | TypedSetValue of ValueShape
    | StaticStringMapValue of helperName: string * valueShape: ValueShape
    | FunctionValue of ValueShape list * ValueShape
    | RegexMatchCollectionValue
    | RegexGroupCollectionValue
    | RegexMatchValue
    | RegexGroupValue

/// A shallow header contains all the nonrecursive metadata. Its ordinary
/// equality/hash never enters another shape. Child counts delimit variable-
/// arity nodes (including the parameter vector of a function).
let private shapeParts shape =
    match shape with
    | OptionValue x -> struct (OptionValue UnknownValue, [x])
    | ValueOptionValue x -> struct (ValueOptionValue UnknownValue, [x])
    | LazyValue x -> struct (LazyValue UnknownValue, [x])
    | ArrayValue x -> struct (ArrayValue UnknownValue, [x])
    | Array2DValue x -> struct (Array2DValue UnknownValue, [x])
    | SpanValue x -> struct (SpanValue UnknownValue, [x])
    | ReadOnlySpanValue x -> struct (ReadOnlySpanValue UnknownValue, [x])
    | MemoryValue x -> struct (MemoryValue UnknownValue, [x])
    | ReadOnlyMemoryValue x -> struct (ReadOnlyMemoryValue UnknownValue, [x])
    | JsArrayValue x -> struct (JsArrayValue UnknownValue, [x])
    | ResizeArrayValue x -> struct (ResizeArrayValue UnknownValue, [x])
    | HashSetValue x -> struct (HashSetValue UnknownValue, [x])
    | StackValue x -> struct (StackValue UnknownValue, [x])
    | ArrayBackedListValue x -> struct (ArrayBackedListValue UnknownValue, [x])
    | ListValue x -> struct (ListValue UnknownValue, [x])
    | TypedSetValue x -> struct (TypedSetValue UnknownValue, [x])
    | ResultValue(x, y) -> struct (ResultValue(UnknownValue, UnknownValue), [x; y])
    | DictionaryValue(x, y) -> struct (DictionaryValue(UnknownValue, UnknownValue), [x; y])
    | TypedMapValue(x, y) -> struct (TypedMapValue(UnknownValue, UnknownValue), [x; y])
    | TupleValue xs -> struct (TupleValue [], xs)
    | ChoiceValue xs -> struct (ChoiceValue [], xs)
    | ClassValue(n, xs) -> struct (ClassValue(n, []), xs)
    | AnonRecordValue fields -> struct (AnonRecordValue(List.map (fun (n, _) -> n, UnknownValue) fields), List.map snd fields)
    | StaticStringMapValue(n, x) -> struct (StaticStringMapValue(n, UnknownValue), [x])
    | FunctionValue(xs, r) -> struct (FunctionValue([], UnknownValue), r :: xs)
    | UnknownValue | RecordValue _ | GenericRecordValue _ | UnionValue _ | EnumValue _ | IntValue _
    | CharValue | FloatValue | RawFloat64Value | StringValue | StringBuilderValue | AssemblyValue
    | MemoryStreamValue | CompressionStreamValue | ResourceStreamValue | MapValue | RegexMatchCollectionValue
    | RegexGroupCollectionValue | RegexMatchValue | RegexGroupValue -> struct (shape, [])

let private equalHeaders left right =
    match left, right with
    | AnonRecordValue xs, AnonRecordValue ys ->
        xs.Length = ys.Length && List.forall2 (fun (n, _) (m, _) -> n = m) xs ys
    | GenericRecordValue(n, xs), GenericRecordValue(m, ys) ->
        n = m && xs.Length = ys.Length && List.forall2 (=) xs ys
    | _ -> left = right

let private hashHeader = function
    | AnonRecordValue xs -> List.fold (fun h (n, _) -> System.HashCode.Combine(h, n)) (hash (AnonRecordValue [])) xs
    | GenericRecordValue(n, xs) -> List.fold (fun h s -> System.HashCode.Combine(h, s)) (hash n) xs
    | header -> hash header

let internal shapePairIdentity : System.Collections.Generic.IEqualityComparer<struct (ValueShape * ValueShape)> =
    HashIdentity.FromFunctions
        (fun pair ->
            let struct (a, b) = pair
            System.HashCode.Combine(System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode a,
                                    System.Runtime.CompilerServices.RuntimeHelpers.GetHashCode b))
        (fun first second ->
            let struct (a, b), struct (c, d) = first, second
            obj.ReferenceEquals(a, c) && obj.ReferenceEquals(b, d))

let equalValueShapes left right =
    if obj.ReferenceEquals(left, right) then true else
    let struct (leftHeader, first) = shapeParts left
    let struct (rightHeader, second) = shapeParts right
    if not (equalHeaders leftHeader rightHeader) || first.Length <> second.Length then false
    elif first.IsEmpty then true
    else
        let mutable pending = []
        // A unary path cannot revisit a node. Start remembering *pairs* once
        // we have siblings: both operands can share descendants independently.
        let mutable seen: System.Collections.Generic.HashSet<struct (ValueShape * ValueShape)> = null
        let push xs ys =
            match xs with
            | _ :: _ :: _ when isNull seen -> seen <- System.Collections.Generic.HashSet<_>(shapePairIdentity)
            | _ -> ()
            List.iter2 (fun a b -> pending <- struct (a, b) :: pending) xs ys
        push first second
        let mutable equal = true
        while equal && not pending.IsEmpty do
            let pair = pending.Head
            pending <- pending.Tail
            let struct (a, b) = pair
            if not (obj.ReferenceEquals(a, b)) && (isNull seen || seen.Add pair) then
                let struct (ha, xs) = shapeParts a
                let struct (hb, ys) = shapeParts b
                equal <- equalHeaders ha hb && xs.Length = ys.Length
                if equal then push xs ys
        equal

/// Memoize child hashes by identity. Looking up every suffix of a deep shape
/// while generating structural helpers must not re-hash all those suffixes.
let private shapeHashes = System.Runtime.CompilerServices.ConditionalWeakTable<ValueShape, System.Runtime.CompilerServices.StrongBox<int>>()
let private cachedHash shape =
    match shapeHashes.TryGetValue shape with
    | true, value -> value.Value
    | _ -> invalidOp "shape hash: child was not finished"
let private shapeHash root =
    match shapeHashes.TryGetValue root with
    | true, hash -> hash.Value
    | _ ->
        let work = System.Collections.Generic.Stack<Choice<ValueShape, ValueShape * int * ValueShape list>>()
        work.Push(Choice1Of2 root)
        while work.Count <> 0 do
            match work.Pop() with
            | Choice1Of2 node ->
                if not (shapeHashes.TryGetValue(node) |> fst) then
                    let struct (head, children) = shapeParts node
                    work.Push(Choice2Of2(node, hashHeader head, children))
                    for child in children do work.Push(Choice1Of2 child)
            | Choice2Of2(node, headerHash, children) ->
                let mutable code = headerHash
                for child in children do code <- System.HashCode.Combine(code, cachedHash child)
                shapeHashes.AddOrUpdate(node, System.Runtime.CompilerServices.StrongBox<int>(code))
        cachedHash root

let shapeComparer = HashIdentity.FromFunctions shapeHash equalValueShapes
let internal shapePairComparer =
    HashIdentity.FromFunctions (fun (a, b) -> System.HashCode.Combine(shapeHash a, shapeHash b))
        (fun (a, b) (c, d) -> equalValueShapes a c && equalValueShapes b d)

/// The typed lowerer may ask for another expression while building an intrinsic's
/// loop body. Both entry and delivery are steps: neither a chain of tail calls nor
/// a chain of waiting parents runs on the host stack. No task, thread or ambient
/// scheduler is involved. Only an outer entry runs the driver.
[<Struct; NoEquality; NoComparison>]
type private LowerStep = Finished | ContinueWith of (unit -> LowerStep)

[<Struct; NoEquality; NoComparison>]
type Lowering<'a> = private | Ready of value: 'a | Deferred of resume: (('a -> LowerStep) -> LowerStep)

module Lowering =
    // A completed leaf needs neither a frame nor a thunk. Every deferred entry
    // and every bind's return edge bounces before running the next computation.
    let result value = Ready value
    let private start action finish =
        match action with
        | Ready value -> finish value
        | Deferred resume -> ContinueWith(fun () -> resume finish)
    let internal delay make = Deferred(fun finish -> start (make ()) finish)
    let bind f action = Deferred(fun finish -> start action (fun x -> ContinueWith(fun () -> start (f x) finish)))
    let map f action = bind (f >> result) action
    let mapList f xs =
        let rec loop acc = function
            | [] -> result (List.rev acc)
            | head :: tail -> bind (fun x -> loop (x :: acc) tail) (f head)
        delay (fun () -> loop [] xs)
    let map2List f xs ys =
        let rec loop acc xs ys =
            match xs, ys with
            | [], [] -> result (List.rev acc)
            | x :: xr, y :: yr -> bind (fun v -> loop (v :: acc) xr yr) (f x y)
            | _ -> invalidArg "ys" "The lists had different lengths."
        delay (fun () -> loop [] xs ys)
    let run action =
        let mutable result = Unchecked.defaultof<_>
        let mutable step = start action (fun value -> result <- value; Finished)
        let mutable running = true
        while running do
            match step with
            | Finished -> running <- false
            | ContinueWith resume -> step <- resume ()
        result

type internal LoweringBuilder() =
    member _.Return value = Lowering.result value
    member _.ReturnFrom(action: Lowering<'a>) = action
    member _.Bind(action, f) = Lowering.bind f action
    member _.Delay f = Lowering.delay f
    member _.Zero() = Lowering.result ()
    member _.Combine(first, second) = Lowering.bind (fun () -> second) first
    member _.While(test, body) =
        let rec loop () = if test () then Lowering.bind loop body else Lowering.result ()
        Lowering.delay loop
    member _.For(xs: 'a list, body) =
        let rec loop = function
            | [] -> Lowering.result ()
            | x :: rest -> Lowering.bind (fun () -> loop rest) (body x)
        Lowering.delay (fun () -> loop xs)

let internal lowering = LoweringBuilder()
