#load "Pipe.fs"
#load "PipeChecks.fs"

let st = Rbt.Pipe.Checks.runAll ()
printfn "Rbt.Pipe checks: %d passed, %d failed (firstFail=%d)" st.Passed st.Failed st.FirstFailCode
printfn "  BytesCopied=%d ActiveLeases=%d ZeroCopyBytes=%d SensitiveBytesZeroed=%d AllSensitiveWiped=%b"
    st.TotalBytesCopied st.TotalActiveLeases st.TotalZeroCopyBytes st.TotalSensitiveBytesZeroed st.AllSensitiveWiped
printfn "  InPlaceTransforms=%d FanOutShares=%d BackpressureStalls=%d BatchDoorbells=%d"
    st.TotalInPlaceTransforms st.TotalFanOutShares st.TotalBackpressureStalls st.BatchDoorbells

if st.Failed <> 0 then
    failwithf "Rbt.Pipe checks failed (firstFailCode=%d)" st.FirstFailCode
if st.TotalBytesCopied <> 0L then
    failwithf "Expected BytesCopied = 0, got %d" st.TotalBytesCopied
if st.TotalActiveLeases <> 0L then
    failwithf "Expected ActiveLeases = 0, got %d" st.TotalActiveLeases
if not st.AllSensitiveWiped || st.TotalSensitiveBytesZeroed <= 0L then
    failwith "Expected 100% Sensitive buffer wipe"

printfn "PASS: Rbt.Pipe (%d assertions, BytesCopied=0, ActiveLeases=0, 100%% Sensitive wipe)" st.Passed
