# The VM boundary

The rendering engine and the JS engine live in the VM, on one heap and one collector. The rendering engine is compiled
through the FCS path (`experiments/fcs-renderer`: F# Compiler Service, TypedLower, HighLang, the shared backend).
The purpose is to avoid data transfer: what shares object graphs goes in the VM, what only passes bulk bytes stays out.

| In the VM | In .NET / native |
|---|---|
| JS engine, page JS | network, TLS, disk |
| HTML parser, DOM | image decoding, font discovery and font files |
| CSS parsing, cascade, computed style | GPU raster and compositing (rbt-renderer) |
| layout, font selection, text measurement and shaping, line breaking | glyph raster, windowing, input |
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
side: not Rbt.Renderer, not the platform, not the network. Paint asks the host nothing: text is measured and
shaped in the engine (`engine/Fonts.fs`, on font bytes the host delivers; see "Fonts and text cross as bytes and
glyph runs" below), and with no fonts installed (the oracle) text is estimated and painted as `FillText`. Images, SVG documents, iframe documents and canvas and video frames are not
queries: they arrive as completions in `engine/ResourceStore.fs` (see "Resources cross as completions" below). An image in the display list is
`DrawOp.ImageBitmap`: its size and an opaque handle for its pixels, which paint never reads.

`engine/host/Engine.Host.fsproj` is the .NET host. `Browser.EngineHost.install ()` installs the engine's font store with
its catalog delivered; every .NET entry point (the app, the engine's own executable, the X11 app) calls it once at start-up.

Moved from `engine/` to `engine/host/` (host side):

- `UrlResolver.fs`: URL resolution for fetches.
- `HttpFetch.fs`: the network.
- `AdblockFilter.fs`, `AdblockParser.fs`, `AdblockNetwork.fs`, `AdblockCosmetic.fs`, `AdblockEngine.fs`: request filtering (.NET `Regex`).
- `FontCache.fs`: system font discovery (fontconfig), the face registry (a handle per font file or web font, its
  bytes, the Rbt.Renderer face raster uses) and the delivery of fonts into the engine's store. No measuring or shaping.
- `ImageLoader.fs`: image decoding (platform decoders) and the SVG text cache.
- `IframeLoader.fs`: fetching and parsing iframe documents; `IframeDocument` is ResourceStore's.
- `RendererBackend.fs`: the display list translated to Rbt.Renderer commands.
- `BrowserServices.fs`: the services the app shell calls.
- `WasmHost.fs`: the WebAssembly host.
- `Program.fs`, `ProgramWindow.fs`, `InteractiveWindow.fs`: the engine's own executables.

New: `engine/Fonts.fs` (VM side: font selection, measurement, metrics, glyph positions, shaping),
`engine/host/ImageHandles.fs` (the framebuffer behind an
`ImageBitmap`; the canvas and video frames per node, which moved out of `Paint.fs`), `engine/host/EngineHost.fs`
(`install`).

The FCS resolver keeps a package that a package without sources depends on as an assembly (their types would differ
from the source build's) and warns when it does; the engine corpus no longer triggers it.

## Where this stands

The destination is not reached. The default browser still runs the .NET build of `engine/`,
while `--engine=vm` runs the FCS-compiled document engine with shared JS/DOM objects and
VM-owned scheduling. The .NET build remains the correctness oracle pending verified cutover.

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
5. Move DOM, style and layout behind the switch. Plan below; no code before the engine split (`fcs-renderer-split`,
   PaintHost) is on master.

Risk taken on knowingly: a JIT or collector bug takes rendering down with the page. A process per tab contains it.

## Plan for item 5: the engine in the VM

The target is the document world of `experiments/fcs-renderer/DOCUMENT-WORLD-DESIGN.md` and the one-object DOM node of
`SHARED-HEAP-DOM.md`. This section is the route there, in steps that each ship behind `--engine=vm` while the .NET build
of `engine/` stays the default and the oracle.

### The seam

VM mode hosts a document world: one VM heap containing the JS runtime and the document's
DOM, style, layout and paint state. The compiled `engine-document-dispatch` entry services
open, turn, frame, input and disposal operations. The default .NET path still flushes DOM
commands and runs layout/paint in managed code; the VM path does not. Its shell transports:

| In (host to VM) | Out (VM to host) |
|---|---|
| input events, through a ring (records of plain integers) | the display list: one flat byte buffer per frame |
| response bytes, font tables, decoded images: buffer chains by handle | resource requests and scalar wake hints |
| viewport size, scale, scroll, the clock | page state: title, URL, cursor, scroll extents |
| fonts: the catalog (the default face), system font answers (a face handle and families), face bytes by handle, web font bytes with their handle | font requests (pending system lookups and faces), at settle points only |
| | text as glyph runs: glyph ids, absolute positions and the face's handle (`DrawGlyphs`); raster stays on the host |
| resource completions: decoded images by handle and size, undecoded bytes, iframe HTML; canvas and video frames | resource requests (pending images and documents) |

- The display list is serialized in the VM by F# code that both builds compile (tagged records, a string table, image
  handles), into a raw byte block the collector never scans. The host decodes it into Rbt.Renderer commands. No VM
  reference leaves the VM: the host holds integers and handles only.
- Nothing in layout or paint calls out of the VM. Text measurement, metrics, glyph positions and shaping run in the
  engine (`engine/Fonts.fs`) on fonts delivered at the settle points, like the resources below. PaintHost is gone.
- The DOM bridge remains on the default .NET path: JS wrappers address managed DOM nodes
  through handles and commands. VM pages instead use the actual shared mutable node:
  F# reads its hidden slots and JS uses its prototypes. DOM mutation and layout queries
  execute within that world, not through the managed DOM command ring. Native resource,
  input and display transport remains; removing the DOM bridge does not remove those services.

### Resources cross as completions (2026-11-17)

(Superseded for text by the next section: PaintHost is gone.) `PaintHost.Services` held only the four text functions (`MeasureTextForStyle`, `MetricsForStyle`,
`GlyphsForStyle`, `ShapeForRendering`). Gone: `GetImageSizeForLayout`, `LoadImage`, `IsSvgUrl`, `LoadSvgContent`,
`LoadIframeDocument`, `CanvasFrame`, `VideoFrame`, and IncrementalLayout's `imageSizeLookup` hook. Layout and paint
read `engine/ResourceStore.fs` only; both builds run the same code.

- **Request.** Looking up a URL the store does not know (layout's intrinsic size, paint's image, an iframe's
  document, a JS `img.complete`) records it as pending. Nothing leaves layout or paint.
- **Defined points.** The host settles the store before layout and after paint: it loads every pending URL and
  delivers what has completed; when something arrived the frame is laid out and painted again, at most four times
  (`EngineResources.renderSettled` in .NET, `DocumentRuntime.frame` in the VM). A load that completes at once
  (cache, replay, synchronous headless mode) is therefore in the first frame; one still in flight arrives in a later
  frame, and its size marks the image dirty at the next layout (IncrementalLayout's images awaiting a size; an
  image whose width comes from its natural size now registers there too, not only one whose height does). Before
  the size arrives layout uses the width/height attributes or CSS, as before. The VM also settles at a document
  checkpoint (image load events).
- **Images.** The host fetches and decodes (Rbt.Image, `ImageLoader.tryLoadImageResource`). Its completion is a
  decoded image (an opaque handle and the intrinsic size: `DrawOp.ImageBitmap`), or a failure, or, when the decoder
  rejects the response, the response's content type and bytes. The engine decides from those whether it is SVG
  (`ResourceStore.isSvgResponse`) and parses it with Svg.fs; its intrinsic size comes from the root `<svg>`
  (`svgIntrinsicSize`, a scanner instead of the host's regex). No URL test decides "is SVG". Paint emits the handle
  and never reads pixels. In the VM the completion crosses on the existing host-query path: query 7 is now a poll
  (12 = loading; 7 = handle, width, height; 10 = a body chain with the content type; 2 = failure), made by
  `settle` only; query 8 (image size) is gone, and the JS image state reads the store.
  On VM pages, `img.src` reflects the authored fallback resolved against the document base.
  `img.currentSrc` reads the resolved URL of the image's current request on its shared node
  (empty when there is no current request). Reading it does not select a candidate or query the host.
- **Iframes.** .NET: the host fetches the HTML (`IframeLoader.tryLoadText`; in the background, or at once in
  synchronous mode and replay) and the engine parses it (`ResourceStore.deliverDocument`: DOM, `<style>` text,
  no quirks, as IframeLoader did). VM: the document prepares its frames itself (`VmDocument.refreshResources`,
  unchanged) and `settle` delivers them into the store; a frame still loading stays pending.
- **Canvas and video.** The host sets the current frame handles per node as state before paint
  (`ImageHandles.setCanvasFramebuffers` / `setVideoFramebuffers` write `ResourceStore.setCanvasFrames` /
  `setVideoFrames`); paint references them. The VM has none.
- **Oracle.** `StaticRender.installOracleHost` installs an offline store: every image and iframe fails at once
  ("oracle host: no resources"), which paints as before.
- **Behaviour changes.** An image, an SVG image or an iframe that is not available at once now draws first as
  pending (an image placeholder, nothing for a background, a blank iframe) and appears in a later frame; SVG images
  and .NET iframes used to be fetched synchronously inside paint. A VM iframe still loading used to paint as failed.
  An SVG whose `width`/`height` the old regex read from another attribute (`stroke-width`) now gets its own.

### Fonts and text cross as bytes and glyph runs (2026-11-18)

PaintHost (`MeasureTextForStyle`, `MetricsForStyle`, `GlyphsForStyle`, `ShapeForRendering`: about 40 host round trips
per relayout in the VM) is deleted, with its install points (`EngineHost.install`'s answers, `installLayoutMeasurer`)
and the VM host queries 3 to 6. Both builds run the same text code: `engine/Fonts.fs`, on Rbt.Shaper.Core,
Rbt.Text.Engine and Rbt.Bidi.Core (0.1.6, the versions the host already ran),
with the semantics of the host's former `FontCache` over `Rbt.Renderer.Text` 0.1.4: family resolution (exact face,
nearest registered web font weight, the system answer, the next family, sans-serif, the default face), synthetic
bold, web font subset chains with per-glyph fallback, bidi runs, monospace advance rounding.

| What | How it crosses |
|---|---|
| The catalog | At document start: the default face (`NotoSans-Regular.ttf` next to the binary, or the first of the search paths). A new store also asks for the system answers of the generic families and of the user-agent stylesheet's families in four styles, delivered with it. |
| A system font lookup | A completion: an unknown spec (`family[:bold][:italic]`) is recorded as pending; at the next settle point the host runs fontconfig (`fc-match`, cached) and answers with a face handle (or none) and the families of the face it picked (whether a family is installed). Query 19 in the VM. |
| Face bytes | A face named by an answer and not yet in the store is pending; the host delivers its file bytes by handle (query 20 in the VM, in pieces of 4 MB, so a 17 MB CJK face fits the worker transport), and the engine parses them. |
| Web fonts | `@font-face` bytes, unwrapped from WOFF/WOFF2 by the host (decoding: Rbt.OpenType's WOFF and WOFF2 decoders use System.IO.Compression streams, which the VM does not have; they threw there): .NET loads them in the background and queues them (`FontCache.queueWebFont`), the next settle registers them; the VM document fetches them while it processes its sheets (query 9 now answers with the bytes and the handle) and registers them in its own store. Which faces and in which order is one function for both (`Cascade.webFontLoads`: the first decodable URL, a weight range at its bounds and 400/700, one face per family/weight/style and unicode-range, basic Latin first); each face registers at its rank, so the order background loads finish in does not change which face is a family's first. |
| Text in the display list | `DrawGlyphs` and `DrawTextShadowGlyphs` carry the face's host handle (instead of a family name the host resolved again), glyph ids and absolute positions. Text that one face cannot shape becomes one `DrawGlyphs` per face of the fallback chain, decided in the engine (it was `FillText`, shaped on the host). `FillText` remains only without fonts (the oracle) and is drawn with the default face. |
| Raster | The host maps the handle to the same bytes (`FontCache.fontData`) and rasterizes with Rbt.Renderer. A variable face with a weight axis is measured and drawn at the requested weight clamped to the axis (`Fonts.weightCoordinate`; `DrawGlyphs` carries the weight it was measured at): the engine adds the HVAR advance deltas, the host fills the glyph outlines at that coordinate (`FontCache.instanceOutline`; Rbt.Renderer 0.1.4 draws only a face's default instance, Thin for Noto Sans JP). Both normalize with the avar maps `Fonts.avarMaps` reads (Rbt.OpenType 0.1.6 misreads them). |
| Text order | Layout reorders a text node to display order before it breaks lines (`TextLayout.toVisualOrder`); `Fonts` takes text in display order and shapes each right-to-left run reversed back to logical order (it used to reorder again, which drew Hebrew backwards). Text that does not come through layout (form values, labels, alt text) is put in display order before it is painted. Runs are shaped in font units and cached per store, so a width does not depend on the sizes measured before it. |

- Settle points are those of resources: `EngineResources.settle` (.NET) and `DocumentRuntime.settle` (VM), plus the
  VM's layout for a script (`prepareLayout`). Until an answer arrives its family is passed over (the next family,
  sans-serif or the default face stands in); every delivery
  changes `Fonts.generation`, which a layout cache entry records, so nothing laid out under the old fonts is reused.
  A system font first named by a script's style and measured by that script before the next settle point is measured
  with the stand-in.
- The store is per document in the VM (web fonts no longer leak between documents through the host) and per process
  in .NET, as before. Parsing happens at settle points, never inside layout or paint.
- Stays on the host: fontconfig, the file system and the default font search paths, the face registry, glyph raster.
  A bitmap (PCF) face has no handle (the engine shapes outline fonts only).
- Fixed on the way: a text shadow drawn from glyph runs used the default face with another face's glyph ids.

### Order

DOM, style and layout move together. The steps are cut by page lifecycle, not by engine layer, so no step makes data cross
the boundary per node.

1. **Snapshot and build step.** The FCS layout compiler runs at build time and the engine's compiled code joins the
   runtime snapshot (below). Nothing user-visible yet; it is required before any of the steps below can ship.
   Original milestone (branch `engine-vm-snapshot`; historical figures):
   - `dotnet build app/App.fsproj -p:EngineSnapshot=true` writes `js-runtime-blv4.fsharp+javascript.snap` next to
     the binaries. It holds the runtime and the 14 installers under both packs, plus `engine/vm/VmEntry.fs`'s
     `renderStaticOracle` (HTML to the canonical display list through `engine/StaticRender.fs`).
   - The step is opt-in while it is slow: about 6 minutes in Debug (FCS front-end about 85 s, backend the rest),
     and 26 MB. Its key sees `App.dll`, so any change to the app reruns it.
   - The FCS layout compiler builds its own runtime snapshot (target `RuntimeSnapshot`).
   - Entry inputs and outputs are host buffer chains (shared ABI). The input is a reserved chain id
     (`SharedMemory.EngineInputChainId`) until a runtime-context slot exists for it; that layout lives in
     `compiler/IR`.
   - `App --engine-diff <file|url> [w h] [--out dir]` runs both engines from the same bytes under
     `StaticRender.installOracleHost` (estimated text metrics, no fonts or images) and diffs the canonical text.
     A small document gives 0 differences. Wikipedia's Flexbox page gave 152 of 10,675 ops, all text x positions
     (ASCII-only `Char.IsUpper` / `IsLower` / `IsWhiteSpace` in the typed front-end); since bc51d7db it gives 0.
   - Found on the way: the runtime's arrays hold at most 65,534 elements (a 16-bit length). The entry reads its input
     in pieces; the rest of the engine did not hit the limit on Wikipedia, but larger pages and data tables can, so
     it is a step 2 risk.
   - The oracle gates: `tools/heavy.sh -t 3600 -m 2 tools/engine-oracle-gate.sh` builds
     the VM engine's snapshot, writes the sim suite's documents as cases and compares them (`--engine-diff-batch`,
     each case in its own process), then the recorded corpus (`App --engine-record <url> <dir>`, at
     `~/Dev/engine-corpus`, checked against `tests/engine-oracle/corpus.sha256`). Allowlists in `tests/engine-oracle/`,
     a reason for every line. 2026-11-04: sim 82 of 82 cases equal; corpus: BBC, lobste.rs, MDN and Wikipedia equal
     (VM/.NET time over two runs on a shared machine: 0.75-1.10, 0.58-0.60, 0.63-2.56, 0.67-0.85, the .NET engine
     cold in each process), react.dev 2,627 of 12,337 ops differ (1.00-1.78), GitHub and the Python docs fail loudly at the array limit (6.5 MB of CSS past 65,534 tokens; a
     display list past 65,534 ops).
   - The subsequent verified integration `b9b4c3ad` fixes `String.Split(string[], options)`, strict float parsing
     (`Double.TryParse "100%"` must fail), and `Math.Round(x, MidpointRounding.AwayFromZero)`. Their three
     regressions in `experiments/fcs-renderer/src/FSharpRenderFixesBench.fs` now run in the sweep and match .NET.
     React's 2,627 differences are now zero and its allowance is removed. Oracle sim remains 82/82; five corpus
     cases match exactly, while GitHub and Python docs retain their explicit array-capacity refusals.
   - Capacity errors (an array past the limit raises `System.OutOfMemoryException` in the VM) are not swallowed: every
     catch-all in the engine corpus rethrows it, so a page past a limit fails instead of rendering with less (the CSS
     parser's catch-all used to return an empty stylesheet). `List.init` past the limit fails too (it builds an array).
2. **Static documents.** `--engine=vm` uses the build-time `engine-document-dispatch` entry.
   Open parses HTML/CSS once into VM-owned DOM, stylesheets, iframe documents and layout state.
   Subsequent ticks reuse that state for viewport/zoom changes and resource completion, emitting
   lossless drawing operations through byte chains. Font bytes and decoded images come from the
   host; text is measured and shaped in the VM; the shell keeps no managed DOM/layout mirror for a VM document.
   Each document owns a checkpointed heap world; switching documents or returning to .NET JS
   preserves its traced state and indexed native roots without replacing the navigation base image.
   The original static-only milestone fell back for executable content. Top-level scripts,
   event attributes and JavaScript URLs now run in the VM (steps 4–5). Scripted iframes and
   `srcdoc` still require iframe VM worlds and remain unsupported there; missing/stale engine
   images retain explicit fallback. There is no scripts-off flag.
   Verification and current image figures are recorded in `ENGINE-CONTINUATION-PLAN.md`.
3. **Interaction without JS.** The shell sends viewport-CSS-coordinate pointer events, focus keys and copy requests
   through the document's byte-chain dispatch. Hit testing, hover/active ancestors, focus traversal, selection,
   fragment targets and layout invalidation live with the VM document. Results request shell navigation,
   scrolling and process-local clipboard updates; no managed DOM/layout mirror is introduced.
   Layout and its cache-pass epoch persist together across dispatches. Paint scopes selection state to the
   active document. Fixed positioning, transforms and rectangular overflow clipping participate in hit testing;
   rounded hit clips, per-element scrolling and editable controls remain limitations of this path.
   The shared cascade still ignores custom `transform-origin`; hit testing follows the painted center origin.
4. **JS in the same world.** Implemented: JS and F# operate on the same mutable DOM nodes
   (`SHARED-HEAP-DOM.md`), without a managed DOM mirror or per-mutation command transport.
   Production pointer-input checks preserve node identity and synchronous nested execution
   while JS changes the rendered node. The legacy .NET bridge is not the VM document model.
5. **The document driver in the VM.** Implemented: compiled `DocumentJs.drive`/`turn` own
   parser progress and task dispatch; timer selection and microtask checkpoints run in the VM.
   Native code supplies resource completions, clock/input data and shell wakeups rather than
   choosing callbacks. Lifecycle checks pass normally, under GC stress and on a 4 MiB heap;
   deterministic recorded-input replay now passes normally, under GC stress, and with
   a fresh 4 MiB image under GC stress, trap-mode poisoning and heap verification.
6. **Cutover.** `--engine=vm` becomes the default; the .NET engine remains in the test build as the oracle, then leaves
   the app.

### The oracle

- Both engines run on the same input: the same response bytes from a recorded resource cache (no network), the same
  viewport, fonts and clock. From step 4 on, JS runs deterministically (fixed clock, seeded `Math.random`, timers in
  virtual time).
- Both serialize their display list with the same F# serializer. Both are canonicalized (floats rounded to 1/64 px) and
  diffed per op, with a readable report (`--engine-diff <url>`).
- Gates:
  - **Sim suite:** each sim test also produces a VM display list, which must equal the .NET one (zero diffs).
  - **Real pages:** a recorded corpus of Wikipedia, MDN, BBC, GitHub, react.dev, lobste.rs and the Python docs, plus
    the pages of each rendering batch. The diff count per page is tracked against an allowlist that may only shrink.
    A step ships when its pages have no unexplained diff.
  - **FCS sweep:** stays at 0 WRONG.
  - **GC gates:** the stress, trap and small-heap gates get a `--engine=vm` leg.

### Snapshot

The engine runs from compiled code in the runtime snapshot, as the JS runtime and the browser installers do since
`snapshot-at-build`. FCS never runs at start-up.

- The app build gets a second step after `RuntimeSnapshot`: `FSharpLayoutCompiler --into-snapshot <app output dir>`.
  It installs the F# pack beside the JS pack, compiles the engine corpus (`engine/Engine.fsproj`), and writes one
  snapshot: one heap, one image. That snapshot holds the code, the engine's image (UA stylesheet, interned names,
  prototypes) and the browser installers.
- Its key is the app directory's assemblies, as now, plus the FCS compiler's own assemblies. The key function takes the
  directory instead of `AppContext.BaseDirectory`, because the writer is a different executable.
- Missing or stale: `--engine=vm` falls back to the .NET engine and warns, rather than compiling at start-up.
- The FCS layout compiler gets its own build step for its harness runs, the same mechanism.

- Build-time publication is one transaction across initialization, installers, and any engine entry compilation
  (`Js.Program.buildRuntimeSnapshotAtomically`). Intermediate images stay in a uniquely named file beside the
  destination; the old published file is not deleted. Before rename, a streaming validator checks the staged file's
  format, build/heap key, runtime extension, and required thunk labels/code locations without loading another JIT.
  The engine's deterministic self-test must match the .NET oracle before the transaction publishes.
- Build-time save/validation/self-test failures fail the producer and the build. Targets never touch an old image
  after failure. Ordinary exception cleanup removes only the current attempt's files; an abrupt kill may leave an
  orphan stage, which later attempts never load or reuse. Normal opportunistic runtime cache writes remain best-effort.
- To measure first: the build step's time (FCS type check of the corpus plus the backend), the snapshot's size and load
  time.

### Performance

Measured on both engines, on the page corpus and the sim suite, before each step ships and tracked in this file:

- first launch to first page frame, headed, from a fresh build (`firstframe.sh` from the snapshot work: Wikipedia
  5.6 s on the .NET engine today);
- relayout time: a resize, a scroll that changes layout, and a JS style change (from step 4 on);
- time per frame when nothing is dirty, and GC pauses during relayout;
- heap after load.

Cutover target: the VM engine at no more than 1.25 times the .NET engine on first frame and relayout. Roadmap item 2
(FCS text throughput) is a prerequisite: text is most of a real page.

### Risks

- **GC rooting at the hand-off.** The collector moves everything. The host keeps no VM reference across a call: handles
  and integers only, with `Roots.withRoots` where a value must be held. Font answers and face bytes are copied in through checked
  allocations at settle points (byte arrays read from host buffer chains). The display list goes out as unscanned bytes. The GC gates'
  `--engine=vm` legs and trap mode check this.
- **Thread model.** A world is used from one thread. The JIT context and the heap are not thread-safe. Layout and JS
  already share the UI thread today, so nothing is lost. Image decoding and font loading stay on .NET threads and hand
  over handles only, so nothing calls into the VM from another thread. A process per tab later isolates worlds.
- **Memory.** DOM, style and layout boxes move onto the VM heap, so the old space grows with the page. Item 1's open
  measurements (promotion cost per MiB, full collections of a large old space) are taken with real pages before step 4.
  Oracle runs hold both engines and are test-only. The snapshot grows by the engine's code, and its load time is measured
  (step 1).
- **Typed front-end coverage.** An engine change that FCS cannot compile blocks the VM build. That is the existing rule
  (a change to `engine/` must compile on the typed front-end), enforced by the sweep.
