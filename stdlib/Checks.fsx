#load "BitConverter.fs"
#load "Checks.fs"

module B = Rbt.Stdlib.BitConverter

let equal expected actual =
    if expected <> actual then failwithf "expected %A, got %A" expected actual

let outcome f =
    try Ok (f ()) with :? System.ArgumentException as ex -> Error (ex.GetType(), ex.ParamName)

equal System.BitConverter.IsLittleEndian B.IsLittleEndian
for seed in [0; 1; -1; 0x12345678; System.Int32.MinValue; System.Int32.MaxValue] do
    equal 42 (Checks.main seed)
    for size = 0 to 10 do
        let expected = Array.create size 0xA5uy
        let actual = Array.copy expected
        equal (System.BitConverter.TryWriteBytes(System.Span<byte>(expected), seed)) (B.TryWriteBytes(actual, seed))
        equal expected actual
        for data in [actual; null] do
            for i in [-1; 0; 1; size; System.Int32.MaxValue] do
                equal (outcome (fun () -> System.BitConverter.ToInt32(data, i))) (outcome (fun () -> B.ToInt32(data, i)))
                equal (outcome (fun () -> System.BitConverter.ToInt64(data, i))) (outcome (fun () -> B.ToInt64(data, i)))
                equal (outcome (fun () -> System.BitConverter.ToUInt32(data, i))) (outcome (fun () -> B.ToUInt32(data, i)))
                equal (outcome (fun () -> System.BitConverter.ToUInt64(data, i))) (outcome (fun () -> B.ToUInt64(data, i)))
printfn "PASS: BitConverter against .NET"
