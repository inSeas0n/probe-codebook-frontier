<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg" />
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg" />
    <img alt="Four-Phase MIMO Radar Probe Codebook Frontier (P70) Hero Banner" src="assets/hero-light.svg" width="100%" />
  </picture>
</p>

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25265044.svg)](https://doi.org/10.5281/zenodo.25265044)
[![CI](https://github.com/inSeas0n/probe-codebook-frontier/actions/workflows/ci.yml/badge.svg)](https://github.com/inSeas0n/probe-codebook-frontier/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/Code-MIT-1a73e8.svg)](LICENSE)
[![Data: CC0-1.0](https://img.shields.io/badge/Proofs%20%26%20Data-CC0--1.0-188038.svg)](LICENSE-DATA-CC0)
[![Monograph: CC-BY-4.0](https://img.shields.io/badge/Monograph-CC--BY--4.0-7c3aed.svg)](LICENSE-DOCS-CC-BY-4.0)
[![Showcase](https://img.shields.io/badge/Showcase-jordanendres.com-01ad57.svg)](https://jordanendres.com/records#probe-codebook)

# Four-Phase MIMO Radar Probe Codebook Frontier (`P70`, $`\mathbb{Z}[i]`$)

Formally audited algebraic theory, pure `Init`-only Lean 4.36.0 certificates, zero-header `sm_89` CUDA exact-integer engine, and strictly CPU-only physical MIMO radar, Range-Doppler, and asynchronous 6G/UWB pilot benchmarks for **MinMax Arena Problem `P70` (`probe-codebook`)** across all nine benchmark lengths `N ∈ {9, 13, 17, 21, 25, 29, 33, 37, 73}` ($`K = 5`$ four-phase QPSK sequences minimizing exact lexicographic `(M, C, E)` across $`25N - 15`$ aperiodic sidelobe alignments).

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/frontier-chart-dark.svg" />
    <source media="(prefers-color-scheme: light)" srcset="assets/frontier-chart-light.svg" />
    <img alt="Probe Codebook P70 Certified Frontier and Physical MIMO Benchmarks" src="assets/frontier-chart-light.svg" width="100%" />
  </picture>
</p>

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, or Alphabet Inc. Any references to Gemini or Google products denote third-party tools used or evaluated; all trademarks belong to their respective owners.

---

## Verified Frontier Summary (Pinned vs. `2026-12-15` Live MinMax Arena)

- **Pillar I (Tier 1a — Pure `Init`-Only Lean 4.36.0):** `12/12` production files, **`224` public theorems**, `axioms_union = ['Quot.sound', 'propext']` (`0` Mathlib, `0` `Classical.choice`, `0` `sorry`, `0` `native_decide`, `0` `grind`), plus **`6/6` failing negative controls** (`lean/neg/neg_*.lean`, all exiting `rc = 1`).
- **Pillar II (Tier 2 — Zero-Header `sm_89` CUDA Exact-Integer Engine):** `0` `#include` directives, `0` float tokens in `cuda/p70_smem_sm89.cu`; **`0 / 10,000` differential mismatches** vs. independent pure-Python exact BigInt scorer (`N ∈ {9, 33, 73}`); **`4/7` open MinMax Arena records strictly improved** (`N = 21, 25, 29, 37`), **`8/9` exact peak `M` matched**, plus `52`-point scaling sweep (`K ∈ {3..6}`, `N ∈ [9..129]`).
- **Pillar III (Tier 3 — Strictly CPU-Only Physical Benchmarks):** `0 B` GPU VRAM (`CUDA_VISIBLE_DEVICES=-1`), `500` paired clusters, `n_boot = 5,000`; `2.6×–8.9×` higher weak-target detection $`P_d`$ ($`P_{fa} = 10^{-3}`$, `p = 0.0002`), transparent Range-Doppler phase boundary (`+3.45` to `+4.16 dB` PSLR erosion over $`\nu N \in [0, 0.30]`$), and `-22.2%` asynchronous 5-user multipath pilot LS MSE at `N = 33` (`p = 0.0002`, exact `0.00 dB` PAPR); degenerate coherent negative control rejected across all three suites at `p = 0.0002 < 0.001`.
- **Live MinMax Arena `P70` Acceptances (`4/4` `HTTP 201`, `newRecord=True`):** All four strictly improved open records (`p70-n21-v1`, `p70-n25-v1`, `p70-n29-v1`, `p70-n37-v1`) were accepted live with provenance notes linking `DOI 10.5281/zenodo.25265044` (receipts archived in [`artifacts/submissions/p70_live_receipts.json`](artifacts/submissions/p70_live_receipts.json); dry-run staging bundles preserved in `artifacts/submissions/p70_dry_run_packets/`).

| `N` | Instance ID | Status | Live `2026-12-15` | Certified `(M · C · E)` | `M/N` | $`\Delta E_{\text{gap}}`$ | Lev `S2S` | Delta $`(\Delta M, \Delta C, \Delta E)`$ | Lean Certificate |
| :---: | :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **9** | `p70-n9-v1` | Proven optimal (blind) | `10 · 2 · 846` | **`10 · 2 · 846`** | `1.111` | `+32` | `>= 5` | `(0, 0, 0)` | `Cert_P70_N9.lean` + `N9_Optimal` |
| **13** | `p70-n13-v1` | Blind peak-`M` match | `16 · 1 · 1734` | `16 · 17 · 1766` | `1.231` | `+70` | `>= 8` | `(0, +16, +32)` | `Cert_P70_N13.lean` |
| **17** | `p70-n17-v1` | Matched peak `M` | `20 · 4 · 3102` | `20 · 15 · 3044` | `1.176` | `+146` | `>= 9` | `(0, +11, -58)` | `Cert_P70_N17.lean` |
| **21** | `p70-n21-v1` | **Strictly Improved** | `26 · 8 · 4694` | **`26 · 7 · 4672`** | `1.238` | `+252` | `>= 13` | **`(0, -1, -22)`** | `Cert_P70_N21.lean` |
| **25** | `p70-n25-v1` | **Strictly Improved** | `34 · 11 · 6604` | **`34 · 10 · 6504`** | `1.360` | `+242` | `>= 13` | **`(0, -1, -100)`** | `Cert_P70_N25.lean` |
| **29** | `p70-n29-v1` | **Strictly Improved** | `40 · 8 · 9010` | **`40 · 5 · 9070`** | `1.379` | `+646` | `>= 16` | **`(0, -3, +60)`** | `Cert_P70_N29.lean` |
| **33** | `p70-n33-v1` | Matched peak `M` | `49 · 1 · 11476` | `49 · 2 · 11648` | `1.485` | `+742` | `>= 17` | `(0, +1, +172)` | `Cert_P70_N33.lean` |
| **37** | `p70-n37-v1` | **Strictly Improved** | `52 · 10 · 14406` | **`52 · 7 · 14334`** | `1.405` | `+626` | `>= 20` | **`(0, -3, -72)`** | `Cert_P70_N37.lean` |
| **73** | `p70-n73-v1` | Open frontier | `101 · 12 · 56584` | `116 · 2 · 56644` | `1.589` | `+3318` | `>= 37` | `(+15, -10, +60)` | `Cert_P70_N73.lean` |

---

## Repository Structure

```text
probe-codebook-frontier/
├── cuda/
│   └── p70_smem_sm89.cu                # Zero-#include, zero-float sm_89 CUDA SMEM exact-integer kernels
├── lean/
│   ├── lakefile.toml                   # Lean 4.36.0 pure Init-only project
│   ├── P70Core.lean                    # T1-T4: Parseval identity, parity floors, S2S obstructions, 1,920x group, fastScore5_eq
│   ├── P70LevenshteinBounds.lean       # Exact rational Gram diagonal inequality & 9/9 S2S peak floors
│   ├── certs/                          # Cert_P70_N9_Optimal.lean + 9/9 Cert_P70_N*.lean record certs
│   └── neg/                            # 6 mandatory failing negative controls (all exit rc=1)
├── src/p70_codebook/
│   ├── verifier.py                     # Pure-Python exact BigInt scorer, 1,920x canonicalizer, exact Levenshtein bounds
│   ├── exact_bb.py                     # Exhaustive N=9 M<=9 1,342-orbit UNSAT proof + N=17 B&B feasibility probe
│   ├── warmstarts.py                   # Stage A algebraic (Golay-4+1, ZC, Alltop, Weil, Z4-Kerdock) & FFT Lp-MM
│   ├── cuda_sm89.py                    # Dynamic NVRTC sm_89 loader, static wall auditor, Gibbs-PT & Lex-Gibbs-PT driver
│   └── pillar3_bench.py                # Strictly CPU-only (0 B GPU) MIMO radar, Doppler & async multipath pilot suites
├── scripts/
│   ├── snapshot_baselines.py           # Live MinMax Arena P70 baseline archiver
│   ├── audit_lean_suite.py             # Strict Lean 4.36.0 compile + #print axioms + negative-control auditor
│   ├── run_phase1_oracle_and_cal.py    # 10,000-move CUDA-vs-BigInt oracle + blind N=9/N=13 calibration
│   ├── run_phase1_campaign.py          # Anytime-budgeted (--stop-file, rc=3) Phase 1 GPU discovery campaign
│   ├── run_scaling_sweep.py            # 52-point asymptotic scaling sweep (K=3..6, N=9..129)
│   ├── gen_record_certs.py             # Balanced O(log N) Q4Tree Lean 4.36.0 certificate emitter
│   ├── stage_submissions.py            # Dry-run MinMax Arena packet stager (external_submission_executed: false)
│   └── verify_all.py                   # Single-command read-only CPU-only end-to-end verification gate
├── artifacts/                          # Verified baselines, frontier records, oracle/cal receipts, scaling, Pillar III, dry-run packets
├── paper/                              # CC-BY-4.0 monograph LaTeX source (probe_codebook_frontier.tex + jdendres-report.sty)
├── tests/                              # pytest unit & property test suite (BigInt verifier, symmetries, Pillar III)
└── SHA256SUMS.txt                      # LF-normalized SHA-256 release integrity manifest
```

---

## Reproducing Verification (Strictly CPU-Only, Read-Only)

```powershell
$env:CUDA_VISIBLE_DEVICES='-1'
$env:PYTHONUTF8='1'

# Full read-only verification gate (CUDA static wall, ruff, ty, pytest, 12-file Lean 4.36.0 audit + 6 neg controls,
# BigInt zero-drift check on all 9 records & dry-run packets, Pillar III check, monograph check, SHA256SUMS):
uv run --no-sync python scripts/verify_all.py --compile-pdf
```

To re-run individual stages:

```powershell
# Phase 0/3: Pure Init-only Lean 4.36.0 audit (12 prod files, 224 public theorems, 6 neg controls)
uv run --no-sync python scripts/audit_lean_suite.py --no-write

# Phase 1 (RTX 4070 Ti SUPER / sm_89): 10,000-move oracle + blind calibration + anytime discovery
uv run --no-sync python scripts/run_phase1_oracle_and_cal.py
uv run --no-sync python scripts/run_phase1_campaign.py --n-replicas 1024 --wall-budget-sec 600

# Phase 2 (Strictly CPU-only, 0 B GPU): Pillar III physical MIMO/Doppler/multipath benchmarks
$env:CUDA_VISIBLE_DEVICES='-1'
uv run --no-sync python -m p70_codebook.pillar3_bench

# Phase 3: Offline reproducible monograph compilation (CC-BY-4.0)
Set-Location paper
$env:SOURCE_DATE_EPOCH='1797292800'
tectonic.exe -X compile --only-cached probe_codebook_frontier.tex --keep-logs
```

---

## Licensing & Attribution

- **Author:** Jordan D. Endres (`Independent Researcher`, ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X), [`jordanendres.com`](https://jordanendres.com))
- **Archival DOIs:** Version `v1.0.0` [`10.5281/zenodo.25265044`](https://doi.org/10.5281/zenodo.25265044) · Concept (all versions) [`10.5281/zenodo.25265043`](https://doi.org/10.5281/zenodo.25265043) · Monograph PDF on [v1.0.0 Release](https://github.com/inSeas0n/probe-codebook-frontier/releases/tag/v1.0.0)
- **AI Assistance:** Assisted by Gemini 4 Neon xHigh for code scaffolding, Lean proof engineering, and experiment orchestration; all formal proofs are machine-checked by Lean 4.36.0, all integer records are independently re-verified by pure-Python BigInt arithmetic, and all published claims are audited by Jordan D. Endres.
- **Hybrid Licensing:**
  - Source code (`src/`, `cuda/`, `scripts/`, `tests/`, `lean/`): **MIT** ([`LICENSE`](LICENSE))
  - Verified codebook witnesses, benchmark datasets, and artifacts (`artifacts/`): **CC0-1.0** ([`LICENSE-DATA-CC0`](LICENSE-DATA-CC0))
  - Technical monograph (`paper/`): **CC-BY-4.0** ([`LICENSE-DOCS-CC-BY-4.0`](LICENSE-DOCS-CC-BY-4.0))
