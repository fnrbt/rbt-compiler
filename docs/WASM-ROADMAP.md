# Browser Wasm: from native exports to a real decoder

**A page can run native Wasm; it cannot run the pinned AVIF decoder.** The goal is the unmodified `@jsquash/avif` 2.1.1 decoder and its JS glue running inside a browser page. Native `<img>` decoding is a different feature. This is a workload roadmap, not a claim of WebAssembly conformance.

## What works, and how we know

| Surface | Evidence | Boundary of the result |
|---|---|---|
| Standalone native | `wasm/Program.fs:testExecution` exercises checked arithmetic, bounded structured control, independent instances, recoverable traps and fixed private indirect calls. | Trusted parser cases in the same suite do not establish page support. |
| Managed and typed-VM browsers | `tests/compat/test_wasm_page.html` reached `WASM PASS` in managed browse and on the rendered typed-worker page with the native bridge (`9dd2c3008d`). | Exercises actual module/instance construction, signed i32 results, buffer snapshots, malformed input and promise settlement; not imports or codec execution. |
| Managed and typed-worker memory | `test_wasm_memory.html` printed `WASM MEMORY PASS` on both: two instances, an out-of-bounds load in a callee, no subsequent caller store, successful next call. | Private fixed memory only. |
| Managed and typed-worker control and state | `test_wasm_control.html` and `test_wasm_state.html` printed `WASM CONTROL PASS` and `WASM STATE PASS` on both. | Loops, branches and i32 division run natively; private globals and active data initialize independently per instance. Neither fixture exposes native memory to JS. |
| Managed and typed-worker indirect calls and wide values | Both printed `WASM TABLE PASS`, `WASM I64 PASS` and `WASM FLOAT PASS`. | Fixed private tables and checked dispatch; integer and float arguments/results inside Wasm. Exported functions still have i32-only signatures. |
| Typed-worker binary fetch | `--engine-vm-replay-test` delivers recorded `.wasm` bytes to `fetch`, runs `response.arrayBuffer()` → `WebAssembly.instantiate`, and checks the page title `sum:42` after the export returns. | Tests binary response delivery and execution, not codec initialization or decoding. |
| Real decoder | Node decoded `app/assets/test-images/kimono.avif`. The binary hash and import/export descriptors were checked again for this review. | Node is the pixel oracle, not evidence the browser decoded anything. |

The export fixture also passed in managed browse with `JS_GC_STRESS=16384 JS_GC_POISON=1`. Engine replay, interaction and lifecycle gates passed on the native-bridge build; those general gates do not specifically exercise Wasm imports, exported memory views or reentry.

The browser path is `app/src/WebAssembly.js` → `BrowserWasm.Realm` → `Validation.validate` → `Compile.CompiledModule` → `WasmToIR` → `Pipeline.compile` → linearization → `LowerToLowIR` → `LowCodeGen` (x64). `Instantiate()` binds the compiled code to private state. Page JS can run on BaselineV4 without changing the Wasm path. Do not route page bytes into `WasmParser.parse`/`engine/host/WasmHost.fs`, implement a JS interpreter, or teach generic codegen to recognize decoder names.

## What this decoder actually needs

Reproduce the pixel oracle with `tools/heavy.sh -t 60 -m 2 node tools/wasm-avif-oracle.mjs /path/to/extracted/package`. Supply `@jsquash/avif@2.1.1` outside the checkout. The gate checks the source image and decoder hashes, uses the package's own loader, and compares all output bytes by hash; it does not test the browser.

Static census of the pinned 1,170,930-byte binary (`SHA-256 5c35dde23dfd862088a49a6b8a9fe81f9f9a1a46aaa27de7efd7baa7611c4b47`), not an execution trace:

| Dimension | Current validated path | Decoder |
|---|---:|---:|
| Input size | 65,536 bytes/module | 1,170,930 bytes |
| Defined functions | 64 | 898 |
| Largest function | 128 body instructions (policy) | 38,984 encoded instructions including structural markers |
| Locals | 64 including parameters | up to 410 declared locals before parameters |
| Initial memory | up to 4 private pages | 256 pages (16 MiB), exported |

The code section has 406,348 instructions including structural markers, 136 distinct primary opcodes, 1,713 loops, 201 `br_table`s and 635 indirect call sites. The separate bounded FSI census using the legacy AST reader timed out at 60 s; those counts come from scanning code bodies and immediates directly. Neither parser throughput nor successful validation proves correct lowering. There are 31 function imports, 11 exports, a 648-entry table and 374 data segments. SIMD, threads and streaming compilation are not prerequisites established by this binary.

After building `wasm/Wasm.fsproj`, run `tools/heavy.sh -t 60 -m 2 dotnet fsi tools/wasm-avif-inventory.fsx /path/to/package/codec/dec/avif_dec.wasm`. The inventory refuses a different hash and reports imported signatures, export indices, limits and instruction frequencies. With linear-time instruction list construction it finished in 1.74 s including FSI startup. The AST omits `else`/`end` markers: 394,656 nodes, largest body 37,251, with the same loop, `br_table` and indirect-call counts as the binary census.

The direct-call census reaches only 15 of 898 definitions from function exports alone. Taking the element functions as additional roots reaches all 898, including a direct self-edge at function 192. This is a static graph, not evidence of the depth reached while decoding the image.

The loader is part of the contract: `decode.js:init(module)` accepts a precompiled module; `utils.js` instantiates with real imports. `avif_dec.js` reads exported memory `F`, creates eight heap views, takes table `K`, and schedules initializer `G`. Embind uses table callables to register `module.decode`. There is no plain two-integer `exports.decode` entry. The default loader has a non-streaming byte fallback. Use those names to describe this fixture, never to implement engine behavior.

## Implementation order and merge gates

1. **Make the target and both browser paths durable gates.** Pin the package version and hashes outside the source tree; add a repeatable inventory for sections, signatures, instruction families and per-function size. Preserve the current standalone and page gates. Automate checking the page's own result on both installers, including the memory page on a fresh matching engine snapshot; a successful browse exit alone does not pass. Track compile time, peak memory, executable bytes and instantiation time separately. **Exit:** clean baseline and reproducible Node pixels plus inventory. Do not raise limits as a substitute for this work.

2. **Separate one compiled module from its instances.** `CompiledModule` owns native code and typed descriptors; `Instantiate()` allocates private state, not more code. The native gate disposes the module and a sibling and calls the surviving instance. `2a61bb55b5` replaces page byte-string marshaling with one bounded binary snapshot using private view offsets and lengths. Managed page tests cover DataView, typed slices and subarrays, shadowed view properties and mutation immediately after `compile`. Remaining: per-activation state for reentrant imports, separate accounting for input/work/code/live storage, and responsiveness measurements before raising limits.

3. **Validate and lower structured control on the checked path.** Blocks, conditionals, loops, branches, function returns and unreachable code are checked against typed stack floors. The native gate now runs direct and indirect recursion. Each invocation permits 32 simultaneous Wasm frames; independent 100,000-unit budgets limit function entries plus loop iterations, and the sum of entered function weights (body instructions, locals and parameters). A branching call tree can exhaust work without approaching the frame limit. Traps return to the caller; the next invocation starts with fresh budgets. Multi-value block signatures remain unsupported.

4. **Implement the measured numeric and memory families, with Wasm trap semantics.** Reuse the widened address + unsigned offset + width check for *every* admitted load/store. The legacy i64/float paths and narrow signed loads cannot simply be whitelisted. Evaluate trapping instructions even when the result is dropped. Distinguish division from remainder on signed minimum/−1; implement the target's float comparisons, conversions, NaNs and signed zeros against a reference engine. Keep pack-specific semantics in the Wasm front end; extend shared IR only for a demonstrated missing primitive, preserving JS/F# behavior. **Exit:** results, traps and state after traps agree per admitted family, including high-bit values, unaligned accesses and final legal byte. Compile target-sized bodies under measured budgets: avoid recursive per-instruction walks or indexed list traversal that only works at the toy caps.

   Landed: `072daeb95e` implements checked i32 arithmetic, signed narrow loads and recoverable division; `f6717421e5` adds internal i64. `f6aa293124` and `6d0446fe29` add the decoder's f32/f64 instruction families, not the entire float specification. Native tests cover signed truncation boundaries, NaN payloads, unsigned i64 conversion, discarded traps and the floor fallback with SSE4.1 disabled. Node and the managed page printed `WASM FLOAT PASS`. Page-level function signatures still accept only i32.

5. **Instantiate real state and expose live memory.** Validate globals, segments and indices; initialize per-instance state in Wasm order, with no partially usable exports after failure. Export a genuine `Memory.buffer` shared by native instructions and JS typed arrays/DataView. Ordinary JS raw arrays store Smi bytes; a copied buffer cannot stand in for mutable native memory. Define backing-store ownership, bulk reads/writes, growth, failure and old-view detachment. Retained views must keep their storage alive. **Exit:** JS writes visible to Wasm and vice versa, data segments visible on first call, independent instances, successful and failed growth, correct refreshed views, release on close. Raise budgets only against these ownership and capacity gates.

   Landed: `647e1d67c1` validates private i32 globals and active data. Globals retain writes across calls; overlapping segments apply in declaration order. Out-of-bounds data fails instantiation, not module compilation. Exported live memory and growth remain separate work.

6. **Link imports and tables; prove reentry.** Resolve declared module/name properties and validate signatures and export kinds. Initialize element segments; table lookup must distinguish null, out-of-range and type mismatch before dispatch, and support `Table.get` on internal functions. Preserve imported JS closures in GC roots belonging to the owning world. Wasm→JS→Wasm must not overwrite outer call arguments/results or trap state. Propagate JS exceptions without unwinding managed exceptions through native frames. **Exit:** positive and negative linking, structurally compatible signatures, indirect calls, callbacks through GC, reentry on the same instance, thrown JS values and subsequent successful calls. No zero-return import stubs. Once the compiler can handle the measured target, validate/compile the **entire** pinned module within explicit limits; record costs and any remaining rejected feature rather than silently accepting it.

   Landed: `8d1150d15e` compiles checked private indirect calls. Only final initialized slots with structurally matching signatures are callable. The native gate covers segment overwrites, bounded indirect self-recursion and successful calls after traps. This does not provide JS `Table.get`, imports or reentry.

   Do not expose the pinned table shared by sibling instances as a mutable JS table. Public writes invalidate the current proof that indirect calls can only reach the final element initializers. Before `Table.set` or imported tables, use instance-owned slots and enforce call depth and fuel for dynamically installed targets, including cross-instance calls. Test that a mutation in one instance does not affect another. Import linkage also needs typed results: the pinned `a.B` takes four i32s and returns f64; an i32-only callback bridge would silently lose information.

7. **Run the package, not a replacement driver.** First use the package's precompiled-module hook with unmodified glue; verify initialization registers callable `module.decode`, live heap views and table callbacks. Then run default same-origin loading, exercising module-relative URLs, `fetch().arrayBuffer()`, promise completion, `ImageData` and `Uint8ClampedArray` in the page realm. Only implement streaming separately if needed. **Done:** managed and typed-VM pages decode `kimono.avif` to **722 × 1024**, **2,957,312 RGBA bytes**, SHA-256 `5e58eb117a175dea0945589e952abd9ccc807a5cc9993306d43acf51d36bb1d6`. Repeat after world replacement; invalid image input must fail without killing the worker. No host decoder, Node polyfill or precomputed pixels in the tested path.

Run dotnet and engine gates in the background via `tools/heavy.sh` with time and memory limits. Keep each admitted family independently committable and tested; the realistic stopping point is matching pixels from the actual page, not a larger opcode count.
