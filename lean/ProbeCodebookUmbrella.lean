import P70Core
import P70LevenshteinBounds
import certs.Cert_P70_N9_Optimal
import certs.Cert_P70_N9
import certs.Cert_P70_N13
import certs.Cert_P70_N17
import certs.Cert_P70_N21
import certs.Cert_P70_N25
import certs.Cert_P70_N29
import certs.Cert_P70_N33
import certs.Cert_P70_N37
import certs.Cert_P70_N73

/-!
# ProbeCodebookUmbrella: Root Umbrella Module for `probe-codebook-frontier` (`P70`)

Aggregates all 12 Pure `Init`-only Lean 4.36.0 proof modules for Four-Phase (`QPSK`, `Z[i]`)
`K = 5` MIMO Radar Probe Codebooks across all 9 live MinMax Arena `P70` instances
(`N ∈ {9, 13, 17, 21, 25, 29, 33, 37, 73}`):
- `P70Core`: Theorems T1–T4 (Complementary-Set Parseval Energy Identity, odd-`K`/odd-`N`
  non-existence & sharp parity floor, Gaussian-norm lag parity & S2S obstructions, planar binary
  decomposition, 1,920x symmetry invariance, and `O(log N)` balanced kernel score evaluator).
- `P70LevenshteinBounds`: Weighted Welch–Levenshtein peak lower bound and all 9 exact S2S lifts.
- `certs.Cert_P70_N9_Optimal`: Exact `N = 9` optimality (`M*(5, 9) = 10`) via `K_5` clique
  reduction, 3-core peeling, and 3-coloring exclusion across all 5 surviving 3-cores.
- `certs.Cert_P70_N{9,13,17,21,25,29,33,37,73}`: Exact-integer kernel-checked frontier record
  certificates (including 4 strictly beaten open live records at `N ∈ {21, 25, 29, 37}`).
-/
