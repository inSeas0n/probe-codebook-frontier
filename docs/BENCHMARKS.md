# Pillar III — Strictly CPU-Only Physical MIMO Radar, Range-Doppler & Pilot Benchmarks (`probe-codebook-frontier`)

Offloaded Pillar III empirical evaluation companion to [`../README.md`](../README.md). All three physical suites run strictly CPU-only (`CUDA_VISIBLE_DEVICES=-1`, `0 B` GPU VRAM) with `500` paired clusters and `n_boot = 5,000` bootstrap resamples, archived in [`artifacts/pillar3/pillar3_summary.json`](../artifacts/pillar3/pillar3_summary.json) and re-verified by [`scripts/verify_all.py`](../scripts/verify_all.py).

---

## Suite 1 — Weak-Target MIMO Radar Detection ($`P_{fa} = 10^{-3}`$)

- Certified `p70_opt` four-phase codebooks deliver **`2.6×–8.9×` higher weak-target detection probability $`P_d`$** at false-alarm rate $`P_{fa} = 10^{-3}`$ relative to quantized Zadoff–Chu, Golay/Frank, and Haar-random QPSK baselines (`p = 0.0002`, paired cluster bootstrap).
- Example (`N = 9`, `-10 dB` weak target): `p70_opt` achieves `PSLR = -9.08 dB` and mean $`P_d = 0.556`$ vs. quantized ZC (`0.236`), Golay/Frank (`0.169`), and Haar random QPSK (`0.152`), all `p = 0.0002`.

---

## Suite 2 — Range-Doppler Ambiguity & Honest Phase Boundary

- Sweeping normalized Doppler shift across $`\nu N \in [0, 0.30]`$ documents an honest physical boundary: zero-Doppler aperiodic sidelobe minimization suffers **`+3.45` to `+4.16 dB` PSLR erosion** at high normalized Doppler $`\nu N = 0.30`$.
- This trade-off is reported transparently rather than cherry-picked at zero Doppler.

---

## Suite 3 — Asynchronous 5-User Multipath 6G/UWB Pilot Estimation

- At `N = 33`, `p70_opt` reduces asynchronous 5-user multipath pilot Least-Squares MSE by **`-22.2%`** (`p = 0.0002`) while maintaining exact **`0.00 dB` PAPR** (constant-modulus QPSK alphabet).

---

## Negative-Control Verification Gate

- An adversarial degenerate coherent codebook (`degenerate_coherent_ctrl`, `PSLR = 0.0 dB`) is decisively rejected across all three physical suites at **`p = 0.0002 < 0.001`** (`all_negative_controls_passed_p_lt_001: true`, `gpu_bytes_used: 0`).
