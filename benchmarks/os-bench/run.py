#!/usr/bin/env python3
"""RBT-OS Native F# Compiler Benchmark Runner.

Compiles and executes benchmarks/os-bench/OsBench.fs with rbtc and reports:
  - cycles/op (hardware RDTSC)
  - heap bytes allocated/op (tracks tuple & DU unboxing -> 0 B/op!)
  - GC collections during timed region
  - x64 & arm64 .rbo native .text code size & compile time (ms)
  - deterministic checksums (verifies bit-exact correctness across compiler waves)
"""

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
BENCH_FS = Path(__file__).resolve().parent / "OsBench.fs"
DEFAULT_RBTC = ROOT / "rbtc/bin/Release/net10.0/rbtc"

BENCHES = [
    ("actor_cml_du",         "iters",  "CML ActorStep DU + Option poll + state tuple"),
    ("cap_rpc_result",       "iters",  "Typed CapRpc Result<int64*int,int> + CapReply DU"),
    ("sync_poll_hof",        "iters",  "[<InlineIfLambda>] lock bracket + PollOutcome DU"),
    ("ownedbuf_sg_crc",      "bytes",  "Scatter-gather OwnedBuf chunk cursor + Adler32/CRC32"),
    ("compositor_blend_rect","pixels", "Dirty-rect tuple intersect + 2D XRGB alpha blend"),
    ("dbt_decode_dispatch",  "iters",  "10-case DbtInstr DU + (word,len) tuple dispatch"),
]


def git_head() -> str:
    try:
        return subprocess.check_output(
            ["git", "-C", str(ROOT), "rev-parse", "--short", "HEAD"], text=True
        ).strip()
    except Exception:
        return "unknown"


def compile_rbo(rbtc: Path, target: str, tmpdir: Path, extra_flags: list[str]) -> dict:
    out_rbo = tmpdir / f"os_bench_{target}.rbo"
    p = subprocess.run(
        [str(rbtc), *extra_flags, "--target", target, "--entry", "benchMain", "-o", str(out_rbo), str(BENCH_FS)],
        capture_output=True, text=True, check=True,
    )
    line = (p.stdout + "\n" + p.stderr).strip()
    m_text = re.search(r"text=(\d+)", line)
    m_ro = re.search(r"rodata=(\d+)", line)
    m_ms = re.search(r"\((\d+)\s*ms\)", line)
    return {
        "target": target,
        "text_bytes": int(m_text.group(1)) if m_text else 0,
        "rodata_bytes": int(m_ro.group(1)) if m_ro else 0,
        "compile_ms": int(m_ms.group(1)) if m_ms else 0,
        "rbo_bytes": out_rbo.stat().st_size if out_rbo.exists() else 0,
    }


def run_once(rbtc: Path, extra_flags: list[str]) -> dict:
    p = subprocess.run(
        [str(rbtc), *extra_flags, "--run", "--buffer", "65536", "--dump", "28", "--entry", "benchMain", str(BENCH_FS)],
        capture_output=True, text=True, check=True,
    )
    words = {}
    for line in p.stdout.splitlines():
        m = re.match(r"^w(\d+)\s+(-?\d+)$", line.strip())
        if m:
            words[int(m.group(1))] = int(m.group(2))
    assert len(words) >= 27, f"Incomplete dump from rbtc --run:\n{p.stdout}\n{p.stderr}"
    ops_map = {
        "iters": words[24],
        "bytes": words[25],
        "pixels": words[26],
    }
    res = {}
    for idx, (name, unit, desc) in enumerate(BENCHES):
        cycles = words[idx * 4 + 0]
        alloc_b = words[idx * 4 + 1]
        gcs = words[idx * 4 + 2]
        chk = words[idx * 4 + 3]
        ops = max(1, ops_map[unit])
        res[name] = {
            "unit": unit,
            "ops": ops,
            "cycles": cycles,
            "cycles_per_op": round(cycles / ops, 2),
            "alloc_bytes": alloc_b,
            "alloc_bytes_per_op": round(alloc_b / ops, 2),
            "gc_collections": gcs,
            "checksum": chk,
            "desc": desc,
        }
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--rbtc", type=Path, default=DEFAULT_RBTC)
    ap.add_argument("--runs", type=int, default=3, help="Number of timed runs (takes median cycles/op)")
    ap.add_argument("--json", type=Path, default=None, help="Optional path to write JSON report")
    ap.add_argument("--compare", type=Path, default=None, help="Optional baseline JSON to compare against")
    ap.add_argument("--whole-program", action="store_true", help="Pass --whole-program to rbtc (Wave 31F)")
    args = ap.parse_args()
    extra_flags = ["--whole-program"] if args.whole_program else []

    if not args.rbtc.exists():
        sys.exit(f"ERROR: rbtc not found at {args.rbtc}")

    tmp_base = os.environ.get("TMPDIR", "/srv/rbt/dev/tmp")
    os.makedirs(tmp_base, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=tmp_base, prefix="os-bench-") as td:
        td_path = Path(td)
        x64_info = compile_rbo(args.rbtc, "x64", td_path, extra_flags)
        arm64_info = compile_rbo(args.rbtc, "arm64", td_path, extra_flags)

    samples = [run_once(args.rbtc, extra_flags) for _ in range(max(1, args.runs))]
    merged = {}
    for name, _, _ in BENCHES:
        chks = {s[name]["checksum"] for s in samples}
        assert len(chks) == 1, f"Non-deterministic checksum for {name}: {chks}"
        by_cyc = sorted(samples, key=lambda s: s[name]["cycles"])
        merged[name] = by_cyc[len(by_cyc) // 2][name]

    report = {
        "commit": git_head(),
        "runs": args.runs,
        "codegen": {"x64": x64_info, "arm64": arm64_info},
        "benchmarks": merged,
    }

    baseline = json.loads(args.compare.read_text()) if args.compare and args.compare.exists() else None

    print(f"=== RBT-OS Compiler Benchmark (commit={report['commit']}, median of {args.runs} runs) ===")
    print(f"  x64   .text={x64_info['text_bytes']:6d} B  rodata={x64_info['rodata_bytes']:5d} B  compile={x64_info['compile_ms']} ms")
    print(f"  arm64 .text={arm64_info['text_bytes']:6d} B  rodata={arm64_info['rodata_bytes']:5d} B  compile={arm64_info['compile_ms']} ms")
    print()
    hdr = f"{'benchmark':<24} {'cyc/op':>9} {'allocB/op':>10} {'GCs':>5} {'checksum':>18}"
    if baseline:
        hdr += f" {'speedup':>9} {'alloc_delta':>12}"
    print(hdr)
    print("-" * len(hdr))
    for name, _, _ in BENCHES:
        r = merged[name]
        row = f"{name:<24} {r['cycles_per_op']:9.2f} {r['alloc_bytes_per_op']:10.2f} {r['gc_collections']:5d} {r['checksum']:18d}"
        if baseline and name in baseline.get("benchmarks", {}):
            b = baseline["benchmarks"][name]
            sp = b["cycles_per_op"] / max(0.01, r["cycles_per_op"])
            ad = r["alloc_bytes_per_op"] - b["alloc_bytes_per_op"]
            row += f" {sp:8.2f}x {ad:+11.2f}B"
            assert r["checksum"] == b["checksum"], f"CHECKSUM MISMATCH on {name}: got {r['checksum']} vs baseline {b['checksum']}"
        print(row)

    if args.json:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(json.dumps(report, indent=2) + "\n")
        print(f"\nSaved JSON report -> {args.json}")


if __name__ == "__main__":
    main()
