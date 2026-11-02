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

### Codecs: no foreign binaries

Outside the VM does not mean foreign code. Decoders are F# we own: images come from `Rbt.Image` (PNG, JPEG, GIF, BMP,
ICO, WebP; repo rbt-image), shared with rbt-pdf. The Zig helpers (stb_image, libwebp, libavif/dav1d; and ffmpeg for
video), their prebuilt binary and their memfd/socket protocol are removed (decided 2026-11-02). A format we don't decode
is unsupported, as in a browser without that codec: AVIF images fall back through `<picture>`/srcset or show as broken;
`<video>` reports MEDIA_ERR_SRC_NOT_SUPPORTED. The ways back, in order: hardware video decode through VA-API; codecs too
large to rewrite (dav1d for AVIF, later JPEG XL) compiled to wasm and run in our own wasm runtime, which sandboxes them by
construction.

## The split in `engine/`

`engine/Engine.fsproj` is the VM corpus: the files of the left column above, the only project the FCS harness
compiles. It references the text packages (compiled in the VM from their package sources) and nothing on the host
side: not Rbt.Renderer, not the platform, not the network. What paint asks of the host (font metrics and shaping,
decoded images, SVG text, iframe documents, canvas and video pixels) goes through `engine/PaintHost.fs`, a record of
functions the host installs; with nothing installed every query fails loudly. An image in the display list is
`DrawOp.ImageBitmap`: its size and an opaque handle for its pixels, which paint never reads.

`engine/host/Engine.Host.fsproj` is the .NET host. `Browser.EngineHost.install ()` installs its answers to PaintHost and the
layout measurer; every .NET entry point (the app, the engine's own executable, the X11 app) calls it once at start-up.

Moved from `engine/` to `engine/host/` (host side):

- `UrlResolver.fs`: URL resolution for fetches.
- `HttpFetch.fs`: the network.
- `AdblockFilter.fs`, `AdblockParser.fs`, `AdblockNetwork.fs`, `AdblockCosmetic.fs`, `AdblockEngine.fs`: request filtering (.NET `Regex`).
- `FontCache.fs`: font files and shaping through Rbt.Renderer.Text; its types are PaintHost's.
- `ImageLoader.fs`: image decoding (platform decoders) and the SVG text cache.
- `IframeLoader.fs`: fetching and parsing iframe documents; `IframeDocument` is PaintHost's.
- `RendererBackend.fs`: the display list translated to Rbt.Renderer commands.
- `BrowserServices.fs`: the services the app shell calls.
- `WasmHost.fs`: the WebAssembly host.
- `Program.fs`, `ProgramWindow.fs`, `InteractiveWindow.fs`: the engine's own executables.

New: `engine/PaintHost.fs` (VM side, the queries and their types), `engine/host/ImageHandles.fs` (the framebuffer behind an
`ImageBitmap`; the canvas and video frames per node, which moved out of `Paint.fs`), `engine/host/EngineHost.fs`
(`install`).

The FCS resolver keeps a package that a package without sources depends on as an assembly (their types would differ
from the source build's) and warns when it does; the engine corpus no longer triggers it.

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

### Plan for the separation

One pipeline from HighLang to x64; the differences between languages are plug-ins. JS becomes a pack like F#: the shared
compiler knows neither language.

| Layer | Now | Target |
|---|---|---|
| HighLang, Core | Control flow and closures, plus `FSharpOp`, `fsharp_string_*` and other language ops | Shared; the ops move out |
| CPS and optimizer | Generic: CpsOptimize holds no JS knowledge (its language names were traversal arms of IR nodes) | Shared; the arms go when the nodes go |
| LowIR | Machine-level ops, plus JS ops and `LetFSharpPackedAggregate` | Machine-level only |
| LowCodeGen | F# aggregate emitters, JS slow paths | Generic emission; language parts through hooks |
| Builtin metadata | Fixed F# tables in the shared file | Registered by each pack |

Real counts, findings and the remaining order: `docs/FCS-JS-SEPARATION-AUDIT.md`; `tools/lang-name-gate.py` is the gate.

1. Do not fork HighLang. Its structure is shared control flow; the problem is its op sets. Separate IRs would duplicate
   HLToCore and CPS conversion for no gain.
2. Replace language op cases with one generic form: `SemanticBuiltin`, which already runs from HighLang to code generation, extended with static operands. Each pack describes its ops: purity,
   effects, whether they can collect, folding rules, lowering. The CPS optimizer reads only those descriptions.
3. Make JS a pack.
4. Generalize data shapes rather than moving them: `LetFSharpPackedAggregate` is a heap record with a root mask. Layout
   boxes and style records will live on the same heap as JS objects, so this form is shared.
5. Header tags, root masks and allocation are what the collector needs and stay shared. What objects mean (shapes,
   prototypes) belongs to the JS pack.

How to do it:

- Start after the legacy F# front-end is deleted.
- One op family per commit.
- Each mechanical step produces byte-identical compiled output.
- A gate fails if `compiler/IR` or `compiler/CodeGen` references a pack, or if the count of language names there rises.

Risk: the F# rewrites inside the LowIR CSE walk (about 170 lines) depend on that walk's state and need a hook; the JS
operator slow paths and inline caches in LowCodeGen carry the GC guarantees and move last.

### Heap layouts belong to the backend

No two object layouts may do the same thing without a stated reason. Storage (a raw byte block the collector never
scans, a slot block it scans by a reference mask, and so on) is a backend/collector primitive with one allocator, which is
checked and collects. Languages add semantics on top: JS typed-array views and detach, JS array growth and holes, F#
fixed-length arrays. Today F# `byte[]` (packed) and the JS ArrayBuffer store (a raw-marked JS array, 4 bytes per byte)
are two encodings of one thing, with separate allocators and scan cases. The audit and the unification are in
`docs/HEAP-LAYOUTS.md` (to be written).

## Rules until cutover

- A change to `engine/` must compile on the typed front-end and give the same result as .NET. A layout fix adds a sweep row.
- DOM, style and layout move together, behind a switch, with the .NET build as the check. Moving the DOM alone would make
  layout cross the bridge for every node.
- Performance work on the engine is measured on both builds.
- The engine ships as a precompiled image with the runtime snapshot; FCS does not run at start-up.

## Roadmap

1. Collector measurement: pause times with a realistic DOM and layout tree on the heap. The collector copies the live set,
   so this decides whether generations or an old space are required first.
   Done: `docs/GC-RENDERING-MEASUREMENT.md`. A nursery plus old space is required before step 5.
   Built on branch `gc-generational` (same doc, "The generational collector"): churn pauses 0.6 ms p99 with 500 MiB old.
   Still open for step 5: promotion cost per MiB, full collections of a large old space.
2. FCS text throughput: a hashing `Dictionary`, Unicode table lookups, why the full-stack row is at 2.4% of .NET.
3. FCS / JS separation, per the plan above: HighLang and Core stay shared, language ops and JS knowledge move into packs.
4. Rendering fixes under the rules above (lobste.rs inline layout, the CSS layout failures, react.dev layout time).
   `Regex` leaves Cascade.fs and Paint.fs for small hand-written parsers: code in the VM does not call a regex engine.
   If it ever must, the JS backtracking engine becomes a neutral runtime piece. Adblock and image code stay in .NET
   and keep .NET `Regex`.
5. Move DOM, style and layout behind the switch.

Risk taken on knowingly: a JIT or collector bug takes rendering down with the page. A process per tab contains it.
