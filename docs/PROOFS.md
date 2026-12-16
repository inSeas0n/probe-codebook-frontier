# Formal Proofs, Zero-Float `sm_89` CUDA Oracle & Multi-Stage Reproduction (`probe-codebook-frontier`)

Offloaded Pillar I Lean 4.36.0 theorem audit, Pillar II zero-float `sm_89` CUDA exact-integer engine audit, and multi-stage reproduction commands companion to [`../README.md`](../README.md). See [`FRONTIER.md`](FRONTIER.md) for the complete 9-instance frontier table and [`BENCHMARKS.md`](BENCHMARKS.md) for Pillar III physical benchmarks.

---

## Pillar I (Tier 1a) — Pure `Init`-Only Lean 4.36.0 Suite (`224` Public Theorems, `6` Failing Negative Controls)

- **Kernel Hygiene:** `12/12` production files pass strict `lean -D warningAsError=true -D warn.sorry=true` with `axioms_union = ['Quot.sound', 'propext']` (`0` Mathlib, `0` `Classical.choice`, `0` `sorry`, `0` `native_decide`, `0` `grind`), paired with **`6/6` failing negative controls** (`lean/neg/neg_*.lean`, all exiting `rc = 1`).
- **Core Theory ([`lean/P70Core.lean`](../lean/P70Core.lean)):**
  - Complementary-Set Parseval Energy Identity;
  - Odd-$`K`$/odd-$`N`$ complementary-set non-existence and sharp parity energy floor $`E \ge 10 N^2 + (N - 1) / 2`$;
  - Gaussian-norm mod-4 and sum-of-two-squares (`S2S`) peak obstructions;
  - Exact `1,920×` canonical symmetry group invariance and exact kernel equivalence `fastScore5_eq`.
- **Bounds & Record Certificates ([`lean/P70LevenshteinBounds.lean`](../lean/P70LevenshteinBounds.lean), [`lean/certs/`](../lean/certs/)):**
  - Exact rational Gram diagonal inequality and rational Welch–Levenshtein `S2S` peak lower bounds across all 9 benchmark lengths $`N \in \{9, 13, 17, 21, 25, 29, 33, 37, 73\}`$;
  - Independent `N = 9` global optimality proof (`M <= 9` UNSAT across `1,342` canonical 16-symmetry orbits in [`Cert_P70_N9_Optimal.lean`](../lean/certs/Cert_P70_N9_Optimal.lean));
  - Balanced $`O(\log N)`$ `Q4Tree` exact-integer Lean certificates for all `9/9` certified frontier records (`Cert_P70_N*.lean`).

---

## Pillar II (Tier 2) — Zero-Header, Zero-Float `sm_89` CUDA Exact-Integer Engine

- **Static Wall:** `0` `#include` directives and `0` floating-point tokens in [`cuda/p70_smem_sm89.cu`](../cuda/p70_smem_sm89.cu) (verified mechanically on every CI run).
- **Differential Oracle Parity:** **`0 / 10,000` differential mismatches** vs. independent pure-Python exact BigInt scorer across `N ∈ {9, 33, 73}` (`artifacts/frontier/cuda_oracle_10k.json`).
- **Throughput & Discovery:** Shared-memory `int16` Gibbs Parallel Tempering (`~350M steps/s` on RTX 4070 Ti SUPER) strictly improving **`4/7` open live MinMax Arena records** (`N = 21, 25, 29, 37`) and matching exact peak `M` on `8/9` instances.

---

## Reproducing Individual Stages

```powershell
# Phase 0/3: Pure Init-only Lean 4.36.0 audit (12 prod files, 224 public theorems, 6 neg controls)
$env:CUDA_VISIBLE_DEVICES='-1'
$env:PYTHONUTF8='1'
uv run --no-sync python scripts/audit_lean_suite.py --no-write

# Full read-only CPU-only verification gate (add --compile-pdf when tectonic is installed)
uv run --no-sync python scripts/verify_all.py --compile-pdf

# Phase 1 (RTX 4070 Ti SUPER / sm_89): 10,000-move oracle + blind calibration + anytime discovery
uv run --no-sync python scripts/run_phase1_oracle_and_cal.py
uv run --no-sync python scripts/run_phase1_campaign.py --n-replicas 1024 --wall-budget-sec 600

# Phase 2 (Strictly CPU-only, 0 B GPU): Pillar III physical MIMO/Doppler/multipath benchmarks
$env:CUDA_VISIBLE_DEVICES='-1'
uv run --no-sync python -m p70_codebook.pillar3_bench

# Phase 3: Offline reproducible 8-page monograph compilation (CC-BY-4.0)
Set-Location paper
$env:SOURCE_DATE_EPOCH='1797292800'
tectonic.exe -X compile --only-cached probe_codebook_frontier.tex --keep-logs
```
