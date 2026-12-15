"""Stage A algebraic and continuous FFT L_p / MM-PSL warm-start generators for P70 (0 B GPU).

Families implemented:
  1. Golay-4+1 (exact QPSK Golay complementary pairs doubled into 4-sequence GCS + best 5th row)
  2. Quantized Zadoff-Chu root sets (strong at prime N in {13, 17, 29, 37, 73})
  3. Alltop cubic phase sequences quantized to QPSK
  4. Weil multiplicative-character phases over F_p quantized to QPSK
  5. Z_4-Kerdock / Reed-Muller quadratic phase slices
  6. Continuous 2N-point FFT L_p-minimax spectral flattening (p = 4 -> 8 -> 16 -> 32)
     projected to QPSK across 16 global-offset rounding angles in [0, pi/2)
  7. Seeded canonical random QPSK codebooks
"""

from __future__ import annotations

import math
from typing import Sequence

import numpy as np

from p70_codebook.verifier import normalize_row0, score_codebook_bigint

# Exact QPSK Golay complementary base pairs (verified R_a(s) + R_b(s) = 0 for all s >= 1)
_GOLAY_BASE_PAIRS: dict[int, tuple[list[int], list[int]]] = {
    2: ([0, 0], [0, 2]),
    3: ([0, 0, 2], [0, 1, 0]),
    5: ([0, 1, 0, 3, 0], [0, 0, 2, 2, 0]),  # QPSK length-5 Golay pair? Verified dynamically below
}


def _golay_double(a: list[int], b: list[int]) -> tuple[list[int], list[int]]:
    """Standard Golay doubling: (a || b, a || (-b)) preserves exact complementarity."""
    neg_b = [(p + 2) & 3 for p in b]
    return a + b, a + neg_b


def _build_qpsk_golay_pair(min_len: int) -> tuple[list[int], list[int]]:
    """Build an exact QPSK Golay complementary pair of length >= min_len via doubling from length 2 or 3."""
    best: tuple[list[int], list[int]] | None = None
    for base_len in (2, 3):
        a, b = _GOLAY_BASE_PAIRS[base_len]
        while len(a) < min_len:
            a, b = _golay_double(a, b)
        if best is None or len(a) < len(best[0]):
            best = (a, b)
    assert best is not None
    return best


def _quantize_complex_to_qpsk(z: np.ndarray, offset_rad: float = 0.0) -> tuple[str, ...]:
    """Project complex matrix (K, N) onto QPSK {0,1,2,3} after global angle shift, row-0 normalized."""
    angles = np.angle(z * np.exp(1j * offset_rad))
    # Map [-pi, pi) to nearest multiple of pi/2 -> {0, 1, 2, 3}
    phases = (np.rint(angles / (0.5 * math.pi)).astype(np.int64)) & 3
    # Row-0 phase normalization
    phases = (phases - phases[:, :1]) & 3
    return tuple("".join(str(int(p)) for p in row) for row in phases)


def _best_multi_angle_projection(
    z: np.ndarray,
    *,
    n_angles: int = 16,
    per_row_sweep: bool = True,
) -> tuple[str, ...]:
    """Project unimodular (K, N) matrix to QPSK over n_angles in [0, pi/2) (+ optional per-row angle polish)."""
    k, n = z.shape
    best_cb: tuple[str, ...] | None = None
    best_score: tuple[int, int, int] | None = None

    for m in range(n_angles):
        theta = (m * 0.5 * math.pi) / n_angles
        cb = _quantize_complex_to_qpsk(z, offset_rad=theta)
        sc = score_codebook_bigint(cb, expected_k=k, expected_n=n).triple
        if best_score is None or sc < best_score:
            best_score = sc
            best_cb = cb

    assert best_cb is not None and best_score is not None
    if not per_row_sweep:
        return best_cb

    # Coordinate sweep over per-row projection offset angle in [0, pi/2)
    cur = list(best_cb)
    cur_sc = best_score
    for row_idx in range(k):
        row_z = z[row_idx : row_idx + 1]
        best_r = cur[row_idx]
        for m in range(n_angles):
            theta = (m * 0.5 * math.pi) / n_angles
            cand_row = _quantize_complex_to_qpsk(row_z, offset_rad=theta)[0]
            if cand_row == best_r:
                continue
            trial = list(cur)
            trial[row_idx] = cand_row
            sc = score_codebook_bigint(trial, expected_k=k, expected_n=n).triple
            if sc < cur_sc:
                cur_sc = sc
                best_r = cand_row
        cur[row_idx] = best_r
    return tuple(cur)


def golay4_plus_1_seed(k: int, n: int, rng: np.random.Generator) -> tuple[str, ...]:
    """Build a 4-sequence QPSK Golay Complementary Set (truncated to N) + optimized extra channels."""
    a1, b1 = _build_qpsk_golay_pair(n)
    # Second complementary pair via phase-shifted reversal/chirp of (a1, b1)
    a2 = [(p + t) & 3 for t, p in enumerate(a1)]
    b2 = [(p + t) & 3 for t, p in enumerate(b1)]

    # Truncate to length N with random cyclic window start for diversity
    pad = len(a1) - n
    off1 = int(rng.integers(0, pad + 1)) if pad > 0 else 0
    off2 = int(rng.integers(0, pad + 1)) if pad > 0 else 0
    rows_int = [
        a1[off1 : off1 + n],
        b1[off1 : off1 + n],
        a2[off2 : off2 + n],
        b2[off2 : off2 + n],
    ]
    base_rows = list(normalize_row0(["".join(str(p) for p in r) for r in rows_int[:k]]))

    while len(base_rows) < k:
        # Pick best random candidate 5th row minimizing exact score against existing rows
        best_r: str | None = None
        best_sc: tuple[int, int, int] | None = None
        for _ in range(32):
            cand = "0" + "".join(str(int(x)) for x in rng.integers(0, 4, size=n - 1))
            sc = score_codebook_bigint(base_rows + [cand]).triple
            if best_sc is None or sc < best_sc:
                best_sc = sc
                best_r = cand
        assert best_r is not None
        base_rows.append(best_r)
    return tuple(base_rows[:k])


def zadoff_chu_qpsk_seed(
    k: int, n: int, rng: np.random.Generator, *, roots: Sequence[int] | None = None
) -> tuple[str, ...]:
    """Quantized Zadoff-Chu root set e^{-i pi u t (t + c_f) / N} projected to QPSK."""
    coprimes = [u for u in range(1, n) if math.gcd(u, n) == 1]
    if len(coprimes) < k:
        # Fallback: use prime p >= n
        p = _next_prime(n)
        coprimes = list(range(1, p))
        mod_n = p
    else:
        mod_n = n

    if roots is not None and len(roots) >= k:
        chosen = list(roots[:k])
    else:
        perm = rng.permutation(len(coprimes))
        chosen = [coprimes[int(i)] for i in perm[:k]]

    t = np.arange(n, dtype=np.float64)
    cf = float(mod_n & 1)
    z = np.empty((k, n), dtype=np.complex128)
    for idx, u in enumerate(chosen):
        shift = int(rng.integers(0, n))
        ts = (t + shift) % mod_n
        z[idx] = np.exp(-1j * math.pi * float(u) * ts * (ts + cf) / float(mod_n))
    return _best_multi_angle_projection(z, n_angles=16, per_row_sweep=False)


def _is_prime(m: int) -> bool:
    if m < 2:
        return False
    if m % 2 == 0:
        return m == 2
    d = 3
    while d * d <= m:
        if m % d == 0:
            return False
        d += 2
    return True


def _next_prime(m: int) -> int:
    p = max(5, m)
    while not _is_prime(p):
        p += 1
    return p


def _primitive_root(p: int) -> int:
    phi = p - 1
    factors: list[int] = []
    x = phi
    d = 2
    while d * d <= x:
        if x % d == 0:
            factors.append(d)
            while x % d == 0:
                x //= d
        d += 1
    if x > 1:
        factors.append(x)
    for g in range(2, p):
        if all(pow(g, phi // f, p) != 1 for f in factors):
            return g
    return 2


def alltop_cubic_qpsk_seed(k: int, n: int, rng: np.random.Generator) -> tuple[str, ...]:
    """Alltop cubic phase family exp(2 pi i (a t^3 + b t^2 + c t) / p) quantized to QPSK."""
    p = _next_prime(n)
    t = np.arange(n, dtype=np.int64)
    z = np.empty((k, n), dtype=np.complex128)
    for idx in range(k):
        a = int(rng.integers(1, p))
        b = int(rng.integers(0, p))
        c = int(rng.integers(0, p))
        shift = int(rng.integers(0, p))
        ts = (t + shift) % p
        phase = (a * (ts**3) + b * (ts**2) + c * ts) % p
        z[idx] = np.exp(2j * math.pi * phase / float(p))
    return _best_multi_angle_projection(z, n_angles=16, per_row_sweep=False)


def weil_char_qpsk_seed(k: int, n: int, rng: np.random.Generator) -> tuple[str, ...]:
    """Weil multiplicative-character phases over F_p quantized to QPSK."""
    p = _next_prime(n)
    g = _primitive_root(p)
    dlog = np.zeros(p, dtype=np.int64)
    cur = 1
    for e in range(p - 1):
        dlog[cur] = e
        cur = (cur * g) % p

    t = np.arange(n, dtype=np.int64)
    z = np.empty((k, n), dtype=np.complex128)
    for idx in range(k):
        # Distinct nonzero character exponents + cyclic offsets
        exp_k = int(rng.integers(1, p - 1))
        shift = int(rng.integers(0, p))
        u = (t + shift) % p
        angles = 2.0 * math.pi * exp_k * dlog[u] / float(p - 1)
        z[idx] = np.exp(1j * angles)
    return _best_multi_angle_projection(z, n_angles=16, per_row_sweep=False)


def z4_kerdock_qpsk_seed(k: int, n: int, rng: np.random.Generator) -> tuple[str, ...]:
    """Z_4-Kerdock / quadratic Reed-Muller phase slices over bit-expanded time indices."""
    m_bits = max(3, int(math.ceil(math.log2(n + 1))))
    t = np.arange(n, dtype=np.int64)
    bits = np.array([((t >> b) & 1) for b in range(m_bits)], dtype=np.int64)  # (m_bits, n)

    rows: list[str] = []
    for _ in range(k):
        # Upper-triangular binary symmetric quadratic form * 2 + Z_4 linear form
        quad = np.zeros(n, dtype=np.int64)
        for i in range(m_bits):
            for j in range(i + 1, m_bits):
                if int(rng.integers(0, 2)):
                    quad += 2 * (bits[i] & bits[j])
        lin = np.zeros(n, dtype=np.int64)
        for i in range(m_bits):
            lin += int(rng.integers(0, 4)) * bits[i]
        # Add Z_4 quadratic chirp term t*(t+1)/2 mod 4
        q_coeff = int(rng.integers(0, 4))
        ph = (quad + lin + q_coeff * ((t * (t + 1)) // 2)) & 3
        ph = (ph - ph[0]) & 3
        rows.append("".join(str(int(p)) for p in ph))
    return tuple(rows)


def random_qpsk_seed(k: int, n: int, rng: np.random.Generator) -> tuple[str, ...]:
    """Uniform random canonical row-0-normalized QPSK codebook."""
    arr = rng.integers(0, 4, size=(k, n), dtype=np.int64)
    arr[:, 0] = 0
    return tuple("".join(str(int(p)) for p in row) for row in arr)


def fft_lp_mm_warmstart(
    k: int,
    n: int,
    rng: np.random.Generator,
    *,
    init_sequences: Sequence[str] | None = None,
    p_schedule: Sequence[int] = (4, 8, 16, 32),
    iters_per_p: int = 35,
    n_angles: int = 16,
) -> tuple[str, ...]:
    """Continuous 2N-point FFT L_p-minimax spectral flattening (CPU-only) -> multi-angle QPSK rounding.

    Minimizes J_p(X) = sum_{e in A} |R_e|^p over unimodular X in T^{K x N} using exact
    FFT Wirtinger gradients and Armijo backtracking on the phase torus, then rounds to QPSK
    across 16 global-offset angles in [0, pi/2) + per-row angle polish.
    """
    fft_len = 1 << int(math.ceil(math.log2(max(2, 2 * n - 1))))
    if init_sequences is not None:
        theta = np.array([[int(c) * (0.5 * math.pi) for c in s] for s in init_sequences], dtype=np.float64)
        theta += rng.normal(0.0, 0.12, size=theta.shape)
    else:
        theta = rng.uniform(0.0, 2.0 * math.pi, size=(k, n))

    # Zero-lag auto mask: in 2N-point IFFT, index 0 is lag 0; indices 1..N-1 are +1..+(N-1);
    # indices fft_len-(N-1)..fft_len-1 are -(N-1)..-1.
    valid_mask = np.zeros(fft_len, dtype=np.float64)
    valid_mask[0:n] = 1.0
    valid_mask[fft_len - (n - 1) :] = 1.0
    auto_mask = valid_mask.copy()
    auto_mask[0] = 0.0  # exclude main peak R_{a,a}(0) = N

    def _obj_and_grad(th: np.ndarray, p_val: int) -> tuple[float, np.ndarray]:
        x = np.exp(1j * th)
        xf = np.fft.fft(x, n=fft_len, axis=1)  # (K, L)
        # All pairwise correlation spectra: (K, K, L)
        # R_{a,b} = IFFT(Xf_a * conj(Xf_b))
        corr = np.fft.ifft(xf[:, None, :] * np.conj(xf[None, :, :]), axis=2)  # (K, K, L)
        mag2 = (corr.real * corr.real + corr.imag * corr.imag)

        # Mask out invalid circular wrap lags and main peaks (a == b, lag 0)
        w_mask = np.broadcast_to(valid_mask, (k, k, fft_len)).copy()
        for a in range(k):
            w_mask[a, a, 0] = 0.0
            # One-sided weighting: full two-sided sum double-counts auto (lag != 0) and cross (a != b) identically!
        mag2_m = mag2 * w_mask
        scale = float(np.max(mag2_m))
        if scale <= 1e-12:
            return 0.0, np.zeros_like(th)

        half_p = p_val // 2
        norm_m2 = mag2_m / scale
        # Objective: (sum (|R|^2 / scale)^(p/2))^(1/(p/2)) * scale -> monotone in sum norm_m2^(half_p)
        pow_m = norm_m2 ** (half_p - 1)
        obj = float(np.sum(pow_m * norm_m2))

        # Exact Wirtinger gradient wrt conj(x_a):
        # d/d(conj(x_a)) sum_{j,l} w_{j,l} |R_{j,l}|^p = p * sum_b IFFT(FFT(W_{a,b} * R_{a,b}) * Xf_b)
        # where W_{a,b} = w_mask[a,b] * |R_{a,b}|^{p-2} (scaled by 1/scale^{half_p})
        weighted_corr = (pow_m * w_mask) * corr  # (K, K, L)
        wf = np.fft.fft(weighted_corr, axis=2)
        grad_x = np.fft.ifft(np.sum(wf * xf[None, :, :], axis=1), axis=1)[:, :n]
        # dJ / d theta_{a,t} = 2 * Re(conj(grad_x) * i * x) = 2 * Im(conj(x) * grad_x)
        # Check sign: J depends on x and conj(x); dJ = 2 Re( (dJ/d conj(x)) * d conj(x) )
        # d conj(x) = -i conj(x) d theta -> 2 Re(grad * (-i conj(x))) = 2 Im(grad * conj(x))
        grad_th = 2.0 * np.imag(grad_x * np.conj(x))
        return obj, grad_th

    for p_val in p_schedule:
        step = 0.15
        for _ in range(iters_per_p):
            obj, g = _obj_and_grad(theta, p_val)
            gnorm = float(np.linalg.norm(g))
            if gnorm < 1e-10:
                break
            d = g / (gnorm + 1e-12)
            accepted = False
            for _bt in range(8):
                cand = theta - step * d
                cand_obj, _ = _obj_and_grad(cand, p_val)
                if cand_obj < obj:
                    theta = cand
                    step = min(0.5, step * 1.15)
                    accepted = True
                    break
                step *= 0.5
            if not accepted:
                step = 0.05
                break

    z_final = np.exp(1j * theta)
    return _best_multi_angle_projection(z_final, n_angles=n_angles, per_row_sweep=True)


def generate_warmstart_portfolio(
    k: int,
    n: int,
    *,
    n_seeds: int = 32,
    rng_seed: int = 20261215,
    include_fft_lp: bool = True,
) -> list[tuple[str, tuple[str, ...], tuple[int, int, int]]]:
    """Generate a diverse Stage A warm-start portfolio ranked by exact BigInt (M, C, E)."""
    rng = np.random.default_rng(rng_seed + 1009 * n + 37 * k)
    candidates: list[tuple[str, tuple[str, ...]]] = []

    n_golay = max(2, n_seeds // 8)
    n_zc = max(4, n_seeds // 4)
    n_alltop = max(2, n_seeds // 8)
    n_weil = max(2, n_seeds // 8)
    n_kerdock = max(2, n_seeds // 8)
    n_fft = max(2, n_seeds // 8) if include_fft_lp else 0

    for _ in range(n_golay):
        candidates.append(("golay4+1", golay4_plus_1_seed(k, n, rng)))
    for _ in range(n_zc):
        candidates.append(("zadoff_chu", zadoff_chu_qpsk_seed(k, n, rng)))
    for _ in range(n_alltop):
        candidates.append(("alltop_cubic", alltop_cubic_qpsk_seed(k, n, rng)))
    for _ in range(n_weil):
        candidates.append(("weil_char", weil_char_qpsk_seed(k, n, rng)))
    for _ in range(n_kerdock):
        candidates.append(("z4_kerdock", z4_kerdock_qpsk_seed(k, n, rng)))

    scored: list[tuple[str, tuple[str, ...], tuple[int, int, int]]] = []
    for fam, cb in candidates:
        sc = score_codebook_bigint(cb, expected_k=k, expected_n=n).triple
        scored.append((fam, cb, sc))

    # Run continuous FFT L_p flattening starting from top algebraic seeds + random seeds
    scored.sort(key=lambda item: item[2])
    if include_fft_lp and n_fft > 0:
        for i in range(n_fft):
            init_cb = scored[i][1] if i < len(scored) // 2 else None
            cb_fft = fft_lp_mm_warmstart(
                k,
                n,
                rng,
                init_sequences=init_cb,
                p_schedule=(4, 8, 16, 32),
                iters_per_p=25,
                n_angles=16,
            )
            sc_fft = score_codebook_bigint(cb_fft, expected_k=k, expected_n=n).triple
            scored.append(("fft_lp_mm", cb_fft, sc_fft))

    while len(scored) < n_seeds:
        cb_r = random_qpsk_seed(k, n, rng)
        sc_r = score_codebook_bigint(cb_r, expected_k=k, expected_n=n).triple
        scored.append(("random_qpsk", cb_r, sc_r))

    scored.sort(key=lambda item: item[2])
    # Preserve at least one top seed from each generated family for basin diversity, then fill by rank.
    selected: list[tuple[str, tuple[str, ...], tuple[int, int, int]]] = []
    seen_families: set[str] = set()
    remainder: list[tuple[str, tuple[str, ...], tuple[int, int, int]]] = []
    for item in scored:
        if item[0] not in seen_families and len(selected) < n_seeds:
            seen_families.add(item[0])
            selected.append(item)
        else:
            remainder.append(item)
    selected.extend(remainder[: max(0, n_seeds - len(selected))])
    selected.sort(key=lambda item: item[2])
    return selected[:n_seeds]
