# RBT-OS Native F# Compiler Benchmark Suite (`benchmarks/os-bench`)

Fast, self-contained, host-runnable native F# benchmark suite exercising RBT-OS's hottest kernel, actor, IPC, graphics, buffer, and DBT code patterns directly under `rbtc` (zero QEMU required).

Specifically built to measure the impact of:
- **Unboxed tuples** (eliminating heap allocations for multi-value returns)
- **Unboxed `(tag, value)` discriminated unions** (`Option`, `Result`, `ActorStep`, `PollOutcome`, `CapReply`, `DbtInstr`)
- **Whole-program optimizations** & `[<InlineIfLambda>]` HOF inlining
- **Loop & codegen quality** (`x64` and `arm64` `.text` size + `cycles/op`)

## Usage

```bash
# Run benchmark (median of 5 runs) and compare against Wave 31E baseline:
python3 benchmarks/os-bench/run.py --runs 5 --compare benchmarks/os-bench/baseline_wave31e.json

# Save a new JSON report:
python3 benchmarks/os-bench/run.py --runs 5 --json benchmarks/os-bench/wave31f.json
```

Every run asserts bit-exact deterministic checksums across all 6 kernels and reports `cycles/op`, `allocB/op`, `GCs`, and `x64`/`arm64` `.text` sizes.
