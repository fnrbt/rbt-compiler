# The VM boundary

The rendering engine and the JS engine live in the VM, on one heap and one collector. The rendering engine is compiled
through the FCS path (`experiments/fcs-renderer`: F# Compiler Service, TypedLower, HighLang, the shared backend).
The purpose is to avoid data transfer: what shares object graphs goes in the VM, what only passes bulk bytes stays out.

| In the VM | In .NET / native |
|---|---|
| JS engine, page JS | network, TLS, disk |
| HTML parser, DOM | image decoding, font file loading |
| CSS parsing, cascade, computed style | GPU raster and compositing (rbt-renderer) |
| layout, text shaping, line breaking | windowing, input |
| paint, up to the display list | the shell (Wisp) |

Crossing the boundary: byte buffers (by handle) and input events in; one flat display list per frame out, plus requests
such as fetches. Font tables are read-only buffers.

## Where this stands

The destination is not reached. The browser still runs the .NET build of `engine/`; the FCS build runs only in the
experiment's harness. The .NET build is a development build and a correctness oracle until cutover, not the product.

## FCS and JS share only the backend and the collector

The two began very connected, on the same IRs, and are being separated because they turned out to need it. In the VM
they share a heap, a collector and a backend that includes the CPS pipeline; the language front-ends and their IRs should not be shared. This is
about half done: the language pack exists (`compiler/FSharp`, `js/FSharpRuntime`), but `compiler/IR` still has about
1,090 F#-related mentions (BuiltinMetadata 616, HighLang 150, LowIROptimize 120, HLToCore 56) and 441 JS-related ones,
and LowCodeGen 83 F#-related ones (grep counts, not an audit). The CPS pipeline is the standout feature and is shared: the shared backend runs from the CPS IR and its optimizer down to x64. Each language lowers into it from its own front-end; language-specific passes plug in from the language's pack.
Do not add language-specific code to shared IR or backend files, and do not treat a shared IR as intended to stay.

## Rules until cutover

- A change to `engine/` must compile on the typed front-end and give the same result as .NET. A layout fix adds a sweep row.
- DOM, style and layout move together, behind a switch, with the .NET build as the check. Moving the DOM alone would make
  layout cross the bridge for every node.
- Performance work on the engine is measured on both builds.
- The engine ships as a precompiled image with the runtime snapshot; FCS does not run at start-up.

## Order

1. Collector measurement: pause times with a realistic DOM and layout tree on the heap. The collector copies the live set,
   so this decides whether generations or an old space are required first.
2. FCS text throughput: a hashing `Dictionary`, Unicode table lookups, why the full-stack row is at 2.4% of .NET.
3. Audit and finish the FCS / JS separation: decide what happens to HighLang and Core above the CPS IR, then move
   language-specific code out of the shared pipeline.
4. Rendering fixes under the rules above (lobste.rs inline layout, the CSS layout failures, react.dev layout time; the
   WOFF2 gap is in rbt-renderer).
5. Move DOM, style and layout behind the switch.

Risk taken on knowingly: a JIT or collector bug takes rendering down with the page. A process per tab contains it.
