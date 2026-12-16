# Certified `P70` Frontier Table, Live Acceptances & Repository Layout (`probe-codebook-frontier`)

Offloaded complete 9-instance certified frontier table, live MinMax Arena acceptance provenance, scaling sweep summary, and repository structure companion to [`../README.md`](../README.md). See [`PROOFS.md`](PROOFS.md) for the 224-theorem Lean 4.36.0 suite and multi-stage reproduction commands, and [`BENCHMARKS.md`](BENCHMARKS.md) for Pillar III physical MIMO/Doppler/pilot suites.

---

## Verified 9-Instance Frontier Table (Pinned vs. `2026-12-15` Live MinMax Arena)

Minimizes the exact integer lexicographic triple `(M, C, E)` across all $`25N - 15`$ aperiodic auto- and cross-correlation sidelobe alignments for $`K = 5`$ four-phase QPSK sequences over $`\mathbb{Z}[i]`$.

| `N` | Instance ID | Status | Live `2026-12-15` | Certified `(M · C · E)` | `M/N` | $`\Delta E_{\text{gap}}`$ | Lev `S2S` | Delta $`(\Delta M, \Delta C, \Delta E)`$ | Lean Certificate |
| :---: | :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **9** | `p70-n9-v1` | Proven optimal (blind) | `10 · 2 · 846` | **`10 · 2 · 846`** | `1.111` | `+32` | `>= 5` | `(0, 0, 0)` | [`Cert_P70_N9.lean`](../lean/certs/Cert_P70_N9.lean) + [`Cert_P70_N9_Optimal.lean`](../lean/certs/Cert_P70_N9_Optimal.lean) |
| **13** | `p70-n13-v1` | Blind peak-`M` match | `16 · 1 · 1734` | `16 · 17 · 1766` | `1.231` | `+70` | `>= 8` | `(0, +16, +32)` | [`Cert_P70_N13.lean`](../lean/certs/Cert_P70_N13.lean) |
| **17** | `p70-n17-v1` | Matched peak `M` | `20 · 4 · 3102` | `20 · 15 · 3044` | `1.176` | `+146` | `>= 9` | `(0, +11, -58)` | [`Cert_P70_N17.lean`](../lean/certs/Cert_P70_N17.lean) |
| **21** | `p70-n21-v1` | **Strictly Improved** | `26 · 8 · 4694` | **`26 · 7 · 4672`** | `1.238` | `+252` | `>= 13` | **`(0, -1, -22)`** | [`Cert_P70_N21.lean`](../lean/certs/Cert_P70_N21.lean) |
| **25** | `p70-n25-v1` | **Strictly Improved** | `34 · 11 · 6604` | **`34 · 10 · 6504`** | `1.360` | `+242` | `>= 13` | **`(0, -1, -100)`** | [`Cert_P70_N25.lean`](../lean/certs/Cert_P70_N25.lean) |
| **29** | `p70-n29-v1` | **Strictly Improved** | `40 · 8 · 9010` | **`40 · 5 · 9070`** | `1.379` | `+646` | `>= 16` | **`(0, -3, +60)`** | [`Cert_P70_N29.lean`](../lean/certs/Cert_P70_N29.lean) |
| **33** | `p70-n33-v1` | Matched peak `M` | `49 · 1 · 11476` | `49 · 2 · 11648` | `1.485` | `+742` | `>= 17` | `(0, +1, +172)` | [`Cert_P70_N33.lean`](../lean/certs/Cert_P70_N33.lean) |
| **37** | `p70-n37-v1` | **Strictly Improved** | `52 · 10 · 14406` | **`52 · 7 · 14334`** | `1.405` | `+626` | `>= 20` | **`(0, -3, -72)`** | [`Cert_P70_N37.lean`](../lean/certs/Cert_P70_N37.lean) |
| **73** | `p70-n73-v1` | Open frontier | `101 · 12 · 56584` | `116 · 2 · 56644` | `1.589` | `+3318` | `>= 37` | `(+15, -10, +60)` | [`Cert_P70_N73.lean`](../lean/certs/Cert_P70_N73.lean) |

- **Live MinMax Arena `P70` Acceptances (`4/4` `HTTP 201`, `newRecord=True`):** All four strictly improved open records (`p70-n21-v1`, `p70-n25-v1`, `p70-n29-v1`, `p70-n37-v1`) were accepted live with provenance notes linking `DOI 10.5281/zenodo.25265044` (receipts archived in [`artifacts/submissions/p70_live_receipts.json`](../artifacts/submissions/p70_live_receipts.json); dry-run staging bundles preserved in [`artifacts/submissions/p70_dry_run_packets/`](../artifacts/submissions/p70_dry_run_packets/)).
- **Honest Scope & Asymptotic Scaling Sweep:** On `N = 73`, the 600 s GPU discovery budget reaches `M = 116` vs. the live `M = 101` leaderboard record, and `N = 13, 17, 33` match exact peak `M` without lowering secondary tie multiplicity `C`. A `52`-point scaling sweep across $`K \in \{3..6\}`$ and $`N \in [9..129]`$ is archived in [`artifacts/scaling/scaling_sweep.json`](../artifacts/scaling/scaling_sweep.json).

---

## Repository Structure

```text
probe-codebook-frontier/
├── assets/
│   ├── hero-{light,dark}.svg           # Dual-theme GitHub README hero banner
│   └── frontier-chart-{light,dark}.svg # Dual-theme certified P70 frontier & MIMO chart
├── cuda/
│   └── p70_smem_sm89.cu                # Zero-#include, zero-float sm_89 CUDA SMEM exact-integer kernels
├── lean/
│   ├── lakefile.toml                   # Lean 4.36.0 pure Init-only project
│   ├── P70Core.lean                    # T1-T4: Parseval identity, parity floors, S2S obstructions, 1,920x group, fastScore5_eq
│   ├── P70LevenshteinBounds.lean       # Exact rational Gram diagonal inequality & 9/9 S2S peak floors
│   ├── certs/                          # Cert_P70_N9_Optimal.lean + 9/9 Cert_P70_N*.lean record certs
│   └── neg/                            # 6 mandatory failing negative controls (all exit rc = 1)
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
├── docs/
│   ├── FRONTIER.md                     # 9-instance certified frontier table, live receipts & repo tree
│   ├── PROOFS.md                       # 224 Lean 4.36.0 proofs, sm_89 CUDA oracle & multi-stage commands
│   └── BENCHMARKS.md                   # Pillar III CPU-only MIMO, Range-Doppler & 6G/UWB pilot suites
├── artifacts/                          # Verified baselines, frontier records, oracle/cal receipts, scaling, Pillar III, packets
├── paper/                              # 8-page CC-BY-4.0 monograph LaTeX source (probe_codebook_frontier.tex)
├── tests/                              # pytest unit & property test suite (BigInt verifier, symmetries, Pillar III)
├── llms.txt / AGENTS.md                # Machine discovery card & agent verification invariants
└── SHA256SUMS.txt                      # LF-normalized SHA-256 release integrity manifest
```
