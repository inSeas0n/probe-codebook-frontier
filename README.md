<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="Four-Phase MIMO Radar Probe Codebook Frontier (P70) — 224 Init-Only Lean 4.36.0 Proofs, 4/7 Open Beats &amp; Physical MIMO Suites" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<p align="center">
  <a href="https://github.com/inSeas0n/probe-codebook-frontier/releases/tag/v1.0.0"><img src="https://img.shields.io/badge/Release-v1.0.0-1a73e8?style=flat-square" alt="Release v1.0.0"></a>
  <a href="https://doi.org/10.5281/zenodo.25265044"><img src="https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25265044-0f9d58?style=flat-square" alt="Zenodo DOI"></a>
  <a href="https://github.com/inSeas0n/probe-codebook-frontier/actions/workflows/ci.yml"><img src="https://img.shields.io/github/actions/workflow/status/inSeas0n/probe-codebook-frontier/ci.yml?branch=main&amp;style=flat-square&amp;label=CI" alt="CI"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/License-MIT_%7C_CC0--1.0_%7C_CC--BY--4.0-5f6368?style=flat-square" alt="Hybrid License"></a>
  <a href="https://jordanendres.com/records#probe-codebook"><img src="https://img.shields.io/badge/Showcase-jordanendres.com-7c3aed?style=flat-square" alt="Showcase"></a>
  <a href="https://jordanendres.com/papers/probe-codebook-frontier.pdf"><img src="https://img.shields.io/badge/Preprint-8_pp_PDF-d93025?style=flat-square" alt="Preprint PDF"></a>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar I · Geometry](https://jordanendres.com/records) · Related: [`deletion-labs-frontier`](https://github.com/inSeas0n/deletion-labs-frontier) · [`complex-projective-frontier`](https://github.com/inSeas0n/complex-projective-frontier) · [`erasure-frames-frontier`](https://github.com/inSeas0n/erasure-frames-frontier) · [Agent Index](llms.txt) · [All 16 Repos](https://github.com/inSeas0n/inSeas0n/blob/main/docs/CATALOG.md)
<!-- fleet:constellation:end -->

# Four-Phase MIMO Radar Probe Codebook Frontier (`P70`, $`\mathbb{Z}[i]`$)

Formally audited algebraic theory, pure `Init`-only Lean 4.36.0 certificates, zero-float `sm_89` CUDA exact-integer search, and CPU-only physical radar/6G benchmarks for **MinMax Arena Problem `P70` (`probe-codebook`)** across all nine lengths $`N \in \{9, 13, 17, 21, 25, 29, 33, 37, 73\}`$ ($`K = 5`$ QPSK sequences minimizing exact lexicographic `(M, C, E)` across $`25N - 15`$ aperiodic alignments). Pairs `224` zero-sorry Lean theorems (`0 Classical.choice`), `0/10,000` CUDA-vs-BigInt drift, `4/4` live `HTTP 201` MinMax Arena record acceptances (`N = 21, 25, 29, 37`), and `2.6×–8.9×` higher weak-target MIMO detection $`P_d`$.

| Domain / Instance | Epistemic Tier | Verified Result | Primary Artifact |
| :--- | :--- | :--- | :--- |
| **Init-Only Lean 4.36.0** | `LEAN_KERNEL` (Tier 1a) | **224** public theorems (`12/12` files) + **6/6** failing neg controls (`N=9` UNSAT + `9/9` certs) | [`lean/P70Core.lean`](lean/P70Core.lean) |
| **Zero-Float `sm_89` Engine** | `EXACT_INTEGER` (Tier 2) | `0` `#include`, `0` float tokens, **`0/10,000`** BigInt drift (`~350M steps/s`) | [`cuda/p70_smem_sm89.cu`](cuda/p70_smem_sm89.cu) |
| **Live Record `p70-n21-v1`** | `EXACT_INTEGER` (Tier 2) | **`26 · 7 · 4672`** vs. `26 · 8 · 4694` (`Δ = (0, -1, -22)`, `HTTP 201`) | [`lean/certs/Cert_P70_N21.lean`](lean/certs/Cert_P70_N21.lean) |
| **Live Record `p70-n25-v1`** | `EXACT_INTEGER` (Tier 2) | **`34 · 10 · 6504`** vs. `34 · 11 · 6604` (`Δ = (0, -1, -100)`, `HTTP 201`) | [`lean/certs/Cert_P70_N25.lean`](lean/certs/Cert_P70_N25.lean) |
| **Live Record `p70-n29-v1`** | `EXACT_INTEGER` (Tier 2) | **`40 · 5 · 9070`** vs. `40 · 8 · 9010` (`Δ = (0, -3, +60)`, `HTTP 201`) | [`lean/certs/Cert_P70_N29.lean`](lean/certs/Cert_P70_N29.lean) |
| **Live Record `p70-n37-v1`** | `EXACT_INTEGER` (Tier 2) | **`52 · 7 · 14334`** vs. `52 · 10 · 14406` (`Δ = (0, -3, -72)`, `HTTP 201`) | [`lean/certs/Cert_P70_N37.lean`](lean/certs/Cert_P70_N37.lean) |
| **Physical MIMO & Pilot** | `EMPIRICAL_BENCH` (Tier 3) | `0 B` GPU (`n_boot=5,000`): **`2.6×–8.9×`** MIMO $`P_d`$, **`-22.2%`** pilot MSE (`0.00 dB` PAPR) | [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md) |

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/frontier-chart-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/frontier-chart-light.svg">
    <img alt="Probe Codebook P70 Certified Frontier and Physical MIMO Benchmarks" src="assets/frontier-chart-light.svg" width="100%">
  </picture>
</p>

---

## 60-Second CPU Verification

Run the read-only CPU-only end-to-end verification gate (`0 B` GPU: CUDA static wall, `ruff`/`ty`/`pytest`, 12-file / 224-theorem Lean 4.36.0 + 6 negative controls, BigInt zero-drift audit on all 9 records & dry-run packets, Pillar III check, monograph audit, and LF `SHA256SUMS.txt`):

```bash
CUDA_VISIBLE_DEVICES=-1 uv run --no-sync python scripts/verify_all.py
# Add --compile-pdf when tectonic is installed to verify offline 8-page monograph compilation.
```

---

## Deep-Dive Documentation & Citation

- **Full 9-Instance `P70` Frontier Table, Live `HTTP 201` Receipts & Repo Tree:** [`docs/FRONTIER.md`](docs/FRONTIER.md)
- **224 Lean 4.36.0 Theorems, Zero-Float `sm_89` Oracle & Multi-Stage Commands:** [`docs/PROOFS.md`](docs/PROOFS.md)
- **Pillar III CPU-Only (`0 B` GPU) MIMO Radar, Range-Doppler & 6G/UWB Pilot Suites:** [`docs/BENCHMARKS.md`](docs/BENCHMARKS.md)
- **Machine Index & Agent Invariants:** [`llms.txt`](llms.txt) · [`AGENTS.md`](AGENTS.md) · [`SHA256SUMS.txt`](SHA256SUMS.txt)
- **Monograph (`CC-BY-4.0`):** [`paper/probe_codebook_frontier.tex`](paper/probe_codebook_frontier.tex) · [8-page Open-Access PDF (`jordanendres.com`)](https://jordanendres.com/papers/probe-codebook-frontier.pdf)

<details>
<summary>BibTeX Citation (v1.0.0 · Zenodo DOI 10.5281/zenodo.25265044)</summary>

```bibtex
@software{endres2026probecodebook,
  author       = {Jordan D. Endres},
  title        = {Four-Phase MIMO Radar Probe Codebook Frontier (P70): Complementary-Set Parseval Theory, Init-Only Lean 4.36.0 Certificates, SMEM sm_89 CUDA Exact-Integer Engine, and Physical MIMO/Doppler/Pilot Benchmarks},
  year         = {2026},
  month        = dec,
  version      = {1.0.0},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25265044},
  url          = {https://doi.org/10.5281/zenodo.25265044}
}
```

</details>

- **Author & Archival Identity:** Jordan D. Endres (`Independent Researcher`, [ORCID `0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X), [`jordanendres.com`](https://jordanendres.com)) · Concept DOI [`10.5281/zenodo.25265043`](https://doi.org/10.5281/zenodo.25265043) · Live receipts: [`artifacts/submissions/p70_live_receipts.json`](artifacts/submissions/p70_live_receipts.json)
- **Hybrid Licensing:** Source code & Lean proofs (`src/`, `cuda/`, `scripts/`, `tests/`, `lean/`) — **MIT** ([`LICENSE`](LICENSE)) · Verified codebook witnesses & datasets (`artifacts/`) — **CC0-1.0** ([`LICENSE-DATA-CC0`](LICENSE-DATA-CC0)) · Monograph (`paper/`) & docs (`docs/`) — **CC-BY-4.0** ([`LICENSE-DOCS-CC-BY-4.0`](LICENSE-DOCS-CC-BY-4.0))

---

*AI Assistance Disclosure: Research tooling, formalization scripts, and manuscript drafts are developed with AI assistance (Gemini 4 Neon xHigh); all mathematical statements, Lean 4 / Z3 proofs, and empirical benchmarks are independently machine-verified and human-reviewed.*

*Affiliation Disclaimer: This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, or Alphabet Inc. Any references to Gemini or Google products denote third-party tools used or evaluated; all trademarks belong to their respective owners.*
