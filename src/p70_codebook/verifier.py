"""Pure-Python exact BigInt verifier, 1,920x canonicalizer, and algebraic invariants for P70.

Zero floating-point correlation accumulation: all (M, C, E) scores, Parseval energy
identities, planar binary decompositions, and Welch-Levenshtein bounds use exact
Python arbitrary-precision integers and Fractions.
"""

from __future__ import annotations

import itertools
import math
from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence

# QPSK phase alphabet: '0' -> 1, '1' -> i, '2' -> -1, '3' -> -i
PHASE_RE: tuple[int, int, int, int] = (1, 0, -1, 0)
PHASE_IM: tuple[int, int, int, int] = (0, 1, 0, -1)

# 45-degree rotated planar binary digits: (1 + i) * i^p = u + i * v, u, v in {-1, +1}
PLANAR_U: tuple[int, int, int, int] = (1, -1, -1, 1)
PLANAR_V: tuple[int, int, int, int] = (1, 1, -1, -1)

P70_LENGTHS: tuple[int, ...] = (9, 13, 17, 21, 25, 29, 33, 37, 73)


@dataclass(frozen=True)
class ScoreResult:
    """Exact BigInt score breakdown for a four-phase probe codebook."""

    k: int
    n: int
    num_events: int
    M: int
    C: int
    E: int
    parseval_E: int
    energy_floor: int
    energy_gap: int
    auto_sums: tuple[tuple[int, int], ...]
    peak_events: tuple[tuple[str, int, int, int, int, int], ...]

    @property
    def triple(self) -> tuple[int, int, int]:
        return (self.M, self.C, self.E)

    @property
    def display(self) -> str:
        return f"{self.M} · {self.C} · {self.E}"


def parse_sequences(
    sequences: Sequence[str],
    *,
    expected_k: int | None = None,
    expected_n: int | None = None,
    require_row0_zero: bool = True,
) -> tuple[tuple[int, ...], ...]:
    """Validate and parse QPSK sequence strings into tuples of ints in {0, 1, 2, 3}."""
    if not sequences:
        raise ValueError("Codebook must contain at least one sequence")
    k = len(sequences)
    if expected_k is not None and k != expected_k:
        raise ValueError(f"Expected K={expected_k} sequences, got {k}")
    n = len(sequences[0])
    if n <= 0:
        raise ValueError("Sequence length N must be positive")
    if expected_n is not None and n != expected_n:
        raise ValueError(f"Expected length N={expected_n}, got {n}")

    rows: list[tuple[int, ...]] = []
    for idx, seq in enumerate(sequences):
        if not isinstance(seq, str):
            raise TypeError(f"Sequence {idx} must be a str, got {type(seq).__name__}")
        if len(seq) != n:
            raise ValueError(f"Sequence {idx} has length {len(seq)}, expected {n}")
        if require_row0_zero and seq[0] != "0":
            raise ValueError(f"Sequence {idx} must start with '0' (got {seq[0]!r})")
        row: list[int] = []
        for pos, ch in enumerate(seq):
            if ch not in ("0", "1", "2", "3"):
                raise ValueError(f"Invalid QPSK symbol {ch!r} at row {idx}, pos {pos}")
            row.append(ord(ch) - 48)
        rows.append(tuple(row))
    return tuple(rows)


def format_sequences(rows: Sequence[Sequence[int]]) -> tuple[str, ...]:
    """Format integer phase rows (0..3) back into canonical QPSK strings."""
    return tuple("".join(str(p & 3) for p in row) for row in rows)


def aperiodic_corr(row_a: Sequence[int], row_b: Sequence[int], shift: int) -> tuple[int, int]:
    """Exact Gaussian-integer correlation R(a, b, shift) = sum_t x_{a, t+shift} * conj(x_{b, t})."""
    n = len(row_a)
    t_start = max(0, -shift)
    t_end = min(n, n - shift)
    re = 0
    im = 0
    for t in range(t_start, t_end):
        diff = (row_a[t + shift] - row_b[t]) & 3
        re += PHASE_RE[diff]
        im += PHASE_IM[diff]
    return re, im


def parseval_energy_floor(k: int, n: int) -> int:
    """Exact Parseval parity lower bound on one-sided sidelobe energy E."""
    base = (k * (k - 1) // 2) * n * n
    if (k & 1) == 1 and (n & 1) == 1:
        return base + (n - 1) // 2
    return base


def score_codebook_bigint(
    sequences: Sequence[str],
    *,
    expected_k: int | None = None,
    expected_n: int | None = None,
    require_row0_zero: bool = True,
) -> ScoreResult:
    """Compute exact BigInt (M, C, E) score and assert Complementary-Set Parseval identity."""
    rows = parse_sequences(
        sequences,
        expected_k=expected_k,
        expected_n=expected_n,
        require_row0_zero=require_row0_zero,
    )
    k = len(rows)
    n = len(rows[0])

    max_sq = -1
    tie_count = 0
    total_e = 0
    num_events = 0
    peak_events: list[tuple[str, int, int, int, int, int]] = []

    auto_sums_re = [0] * (n - 1)
    auto_sums_im = [0] * (n - 1)

    # 1. Autocorrelation events: a in [0, K), shift in [1, N-1]
    for a in range(k):
        ra = rows[a]
        for s in range(1, n):
            re, im = aperiodic_corr(ra, ra, s)
            auto_sums_re[s - 1] += re
            auto_sums_im[s - 1] += im
            sq = re * re + im * im
            num_events += 1
            total_e += sq
            if sq > max_sq:
                max_sq = sq
                tie_count = 1
                peak_events = [("auto", a, a, s, re, im)]
            elif sq == max_sq:
                tie_count += 1
                peak_events.append(("auto", a, a, s, re, im))

    # 2. Cross-correlation events: 0 <= a < b < K, shift in [-(N-1), N-1]
    for a in range(k):
        ra = rows[a]
        for b in range(a + 1, k):
            rb = rows[b]
            for s in range(-(n - 1), n):
                re, im = aperiodic_corr(ra, rb, s)
                sq = re * re + im * im
                num_events += 1
                total_e += sq
                if sq > max_sq:
                    max_sq = sq
                    tie_count = 1
                    peak_events = [("cross", a, b, s, re, im)]
                elif sq == max_sq:
                    tie_count += 1
                    peak_events.append(("cross", a, b, s, re, im))

    expected_events = k * (n - 1) + (k * (k - 1) // 2) * (2 * n - 1)
    if num_events != expected_events:
        raise AssertionError(f"Event count mismatch: {num_events} != {expected_events}")

    # Exact Complementary-Set Parseval Energy Identity check
    sum_sq_s = sum(auto_sums_re[i] ** 2 + auto_sums_im[i] ** 2 for i in range(n - 1))
    parseval_e = (k * (k - 1) // 2) * n * n + sum_sq_s
    if total_e != parseval_e:
        raise AssertionError(f"Parseval identity failed: direct E={total_e} != Parseval E={parseval_e}")

    e_floor = parseval_energy_floor(k, n)
    if total_e < e_floor:
        raise AssertionError(f"Parseval energy floor violated: E={total_e} < {e_floor}")

    return ScoreResult(
        k=k,
        n=n,
        num_events=num_events,
        M=max_sq if num_events > 0 else 0,
        C=tie_count,
        E=total_e,
        parseval_E=parseval_e,
        energy_floor=e_floor,
        energy_gap=total_e - e_floor,
        auto_sums=tuple(zip(auto_sums_re, auto_sums_im, strict=True)),
        peak_events=tuple(peak_events),
    )


def normalize_row0(sequences: Sequence[str]) -> tuple[str, ...]:
    """Apply per-row global phase normalization so every row begins with '0'."""
    rows = parse_sequences(sequences, require_row0_zero=False)
    norm = [tuple((p - row[0]) & 3 for p in row) for row in rows]
    return format_sequences(norm)


def apply_symmetry_transform(
    rows: Sequence[Sequence[int]],
    *,
    chirp: int = 0,
    conjugate: bool = False,
    reverse: bool = False,
) -> tuple[str, ...]:
    """Apply (chirp in Z_4, conjugate in Z_2, reverse in Z_2) with row-0 normalization."""
    out: list[str] = []
    for row in rows:
        seq = list(reversed(row)) if reverse else list(row)
        if conjugate:
            seq = [(-p) & 3 for p in seq]
        if chirp & 3:
            seq = [(p + chirp * t) & 3 for t, p in enumerate(seq)]
        p0 = seq[0]
        seq = [(p - p0) & 3 for p in seq]
        out.append("".join(str(p) for p in seq))
    return tuple(out)


def canonicalize_codebook(sequences: Sequence[str]) -> tuple[str, ...]:
    """Return exact lexicographically minimal representative under the K! * 16 symmetry group.

    For K = 5 this quotients by 5! * 4 * 2 * 2 = 1,920 exact score-preserving symmetries
    (after per-row phase fixing x_{k,0} = 1). Note: sorting the rows within each of the
    16 (chirp, conjugate, reverse) images automatically finds the unique minimum across all
    K! channel permutations in O(16 * K log K) instead of enumerating K! permutations!
    """
    rows = parse_sequences(sequences, require_row0_zero=False)
    best: tuple[str, ...] | None = None
    for reverse in (False, True):
        for conjugate in (False, True):
            for chirp in range(4):
                transformed = tuple(
                    sorted(
                        apply_symmetry_transform(
                            rows, chirp=chirp, conjugate=conjugate, reverse=reverse
                        )
                    )
                )
                if best is None or transformed < best:
                    best = transformed
    assert best is not None
    return best


def enumerate_symmetry_orbit_size(sequences: Sequence[str]) -> int:
    """Explicitly enumerate the full K! * 16 orbit (for K <= 5 verification/testing)."""
    rows = parse_sequences(sequences, require_row0_zero=False)
    k = len(rows)
    if k > 6:
        raise ValueError("Explicit K! enumeration restricted to K <= 6")
    seen: set[tuple[str, ...]] = set()
    for reverse in (False, True):
        for conjugate in (False, True):
            for chirp in range(4):
                base = apply_symmetry_transform(
                    rows, chirp=chirp, conjugate=conjugate, reverse=reverse
                )
                for perm in itertools.permutations(base):
                    seen.add(perm)
    return len(seen)


def is_sum_of_two_squares(m: int) -> bool:
    """Exact arithmetic test: m = a^2 + b^2 in Z iff no prime p == 3 (mod 4) has odd exponent."""
    if m < 0:
        return False
    if m == 0:
        return True
    x = m
    while (x & 1) == 0:
        x >>= 1
    p = 3
    while p * p <= x:
        if x % p == 0:
            exp = 0
            while x % p == 0:
                x //= p
                exp += 1
            if (p & 3) == 3 and (exp & 1) == 1:
                return False
        p += 2
    if x > 1 and (x & 3) == 3:
        return False
    return True


def next_s2s_ge(val: int) -> int:
    """Smallest integer >= val representable as a^2 + b^2."""
    m = max(0, val)
    while not is_sum_of_two_squares(m):
        m += 1
    return m


def s2s_ladder_below(m_strict_upper: int, m_min: int = 1) -> list[int]:
    """Descending list of all valid sum-of-two-squares peaks strictly below m_strict_upper."""
    return [m for m in range(m_strict_upper - 1, max(0, m_min) - 1, -1) if is_sum_of_two_squares(m)]


def planar_binary_decomposition(
    sequences: Sequence[str],
) -> tuple[tuple[tuple[int, ...], ...], tuple[tuple[int, ...], ...]]:
    """Exact 45-degree planar binary lift (1+i)*x_k = u_k + i*v_k with u_k, v_k in {-1, +1}^N."""
    rows = parse_sequences(sequences, require_row0_zero=False)
    u_rows = tuple(tuple(PLANAR_U[p] for p in row) for row in rows)
    v_rows = tuple(tuple(PLANAR_V[p] for p in row) for row in rows)
    return u_rows, v_rows


def binary_corr(u: Sequence[int], v: Sequence[int], shift: int) -> int:
    """Exact real aperiodic correlation sum_t u[t+shift] * v[t]."""
    n = len(u)
    t_start = max(0, -shift)
    t_end = min(n, n - shift)
    return sum(u[t + shift] * v[t] for t in range(t_start, t_end))


def levenshtein_sine_weights(m: int, scale: int = 10_000) -> list[int]:
    """Positive integer sine-window weights w_s = round(scale * sin(pi*(s+1)/(m+1)))."""
    if m <= 0:
        raise ValueError("Window length m must be positive")
    return [max(1, round(scale * math.sin(math.pi * (s + 1) / (m + 1)))) for s in range(m)]


def levenshtein_exact_bound(
    k: int,
    n: int,
    weights: Sequence[int],
    *,
    subtract_boundary: bool = False,
) -> tuple[int, int, Fraction, int]:
    """Compute exact division-free integer Welch-Levenshtein bound M * den >= num.

    Returns (num, den, Fraction(num, den), s2s_ceil_bound).
    """
    m = len(weights)
    if m <= 0 or any(w < 0 for w in weights):
        raise ValueError("Weights must be a non-empty sequence of non-negative integers")
    total_w = sum(weights)
    if total_w <= 0:
        raise ValueError("At least one weight must be positive")
    w2 = sum(w * w for w in weights)

    # Diagonal profiles c_l(w) = sum_{s = max(0, l - n + 1)}^{min(m - 1, l)} w_s
    sum_c_sq = 0
    for ell in range(n + m - 1):
        lo = max(0, ell - n + 1)
        hi = min(m - 1, ell)
        c_ell = sum(weights[lo : hi + 1])
        sum_c_sq += c_ell * c_ell

    # Zero-overlap pairs |s - t| >= n always have R = 0
    zero_overlap_q = 0
    for d in range(n, m):
        zero_overlap_q += sum(weights[s] * weights[s + d] for s in range(m - d))

    # Boundary overlap pairs |s - t| = n - 1 always have |R|^2 = 1 identically
    boundary_q = 0
    if subtract_boundary and m >= n:
        d = n - 1
        boundary_q = sum(weights[s] * weights[s + d] for s in range(m - d))

    den = k * total_w * total_w - w2 - 2 * k * (zero_overlap_q + boundary_q)
    num = k * sum_c_sq - n * n * w2 - 2 * k * boundary_q
    if den <= 0:
        raise ValueError(f"Non-positive Levenshtein denominator {den} for k={k}, n={n}, m={m}")

    frac = Fraction(num, den)
    ceil_int = (num + den - 1) // den if num > 0 else 0
    return num, den, frac, next_s2s_ge(ceil_int)


def is_lex_better(a: tuple[int, int, int], b: tuple[int, int, int]) -> bool:
    """Return True iff score triple a = (M, C, E) strictly beats b = (M, C, E)."""
    return a < b
