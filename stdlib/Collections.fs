namespace Rbt.Stdlib

module Array =
    let fill (array: 'T[]) start count value =
        if isNull array then raise (System.ArgumentNullException("array"))
        if start < 0 then invalidArg "start" "Negative start index."
        if count < 0 || count > array.Length - start then invalidArg "count" "Invalid range."
        for i = start to start + count - 1 do
            array.[i] <- value

module List =
    let last items =
        match items with
        | [] -> invalidArg "list" "The input list was empty."
        | head :: tail ->
            let mutable value = head
            let mutable rest = tail
            while not (List.isEmpty rest) do
                value <- List.head rest
                rest <- List.tail rest
            value

    let findIndex predicate items =
        let mutable rest = items
        let mutable index = 0
        while not (List.isEmpty rest) && not (predicate (List.head rest)) do
            rest <- List.tail rest
            index <- index + 1
        if List.isEmpty rest then raise (System.Collections.Generic.KeyNotFoundException())
        index

    let pairwise items =
        match items with
        | [] -> []
        | head :: tail ->
            let mutable previous = head
            tail |> List.map (fun item ->
                let pair = previous, item
                previous <- item
                pair)

module ResizeArray =
    // As in Double.CompareTo, NaNs precede all numbers.
    let private less (x: float) (y: float) =
        x < y || (System.Double.IsNaN x && not (System.Double.IsNaN y))

    let private siftDown (key: 'T -> float) (xs: ResizeArray<'T>) root size value =
        let k = key value
        let mutable i = root
        let mutable moving = true
        while moving && i < size / 2 do
            let left = i * 2 + 1
            let child =
                if left + 1 < size && less (key xs.[left]) (key xs.[left + 1]) then left + 1
                else left
            if less k (key xs.[child]) then
                xs.[i] <- xs.[child]
                i <- child
            else moving <- false
        xs.[i] <- value

    /// Sort a mutable buffer by a floating-point key without copying its contents.
    /// Insertion sort for short runs, heapsort for bounded worst-case time and space.
    let sortInPlaceBy (key: 'T -> float) (xs: ResizeArray<'T>) =
        let n = xs.Count
        if n <= 16 then
            for i = 1 to n - 1 do
                let value = xs.[i]
                let k = key value
                let mutable j = i
                while j > 0 && less k (key xs.[j - 1]) do
                    xs.[j] <- xs.[j - 1]
                    j <- j - 1
                if j <> i then xs.[j] <- value
        else
            for i = n / 2 - 1 downto 0 do
                siftDown key xs i n xs.[i]
            for i = n - 1 downto 1 do
                let value = xs.[i]
                xs.[i] <- xs.[0]
                siftDown key xs 0 i value
